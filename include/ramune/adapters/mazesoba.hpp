#pragma once

#include <functional>
#include <memory_resource>

#include <mazesoba/order_book.hpp>
#include <ramune/detail/bytes.hpp>

namespace ramune {

struct ignore_trades {
    void operator()(log_index, const auto&) const noexcept {}
};

// One instrument per state machine. Logical formats are independent of
// pool layout, price index policy, and the ABI of std::variant.
template <class Book, class Sink = ignore_trades>
    requires std::is_nothrow_invocable_v<Sink&, log_index, const typename Book::trade&>
class book_machine {
    using order = typename Book::limit_order;
    using item = typename Book::command;
    using price = typename Book::price_rep;
    using quantity = typename Book::quantity_rep;
    static constexpr std::size_t order_size = 9 + sizeof(price) + sizeof(quantity);
    static constexpr std::uint32_t format = 1;
    typename Book::config cfg_;
    std::pmr::memory_resource* resource_;
    std::unique_ptr<Book> book_, staged_;
    [[no_unique_address]] Sink sink_;

    static void write_order(detail::encoder& w, const order& value) {
        w.integer(value.id.value);
        w.byte(std::to_underlying(value.direction));
        w.integer(value.limit.value);
        w.integer(value.amount.value);
    }

    static order read_order(detail::decoder& r) {
        return {{r.word()},
                static_cast<mazesoba::side>(r.byte()),
                {r.integer<price>()},
                {r.integer<quantity>()}};
    }

    static void write_result(output& out, const typename Book::apply_result& v) noexcept {
        detail::encoder e(out.data);
        e.byte(std::to_underlying(v.code));
        e.integer(v.filled.value);
        e.integer(v.remaining.value);
        out.size = static_cast<std::uint16_t>(e.size());
    }

    mazesoba::snapshot_header read_header(detail::decoder& r) const {
        if (r.integer<std::uint32_t>() != format) {
            throw detail::bad_encoding{};
        }
        mazesoba::snapshot_header h{r.integer<std::uint32_t>(),
                                    r.byte(),
                                    r.byte(),
                                    r.byte(),
                                    r.byte(),
                                    r.integer<std::uint32_t>(),
                                    r.integer<std::uint32_t>()};
        auto expected = book_->metadata();
        expected.order_count = h.order_count;
        if (h != expected || h.order_count > h.max_orders ||
            r.left() != std::size_t(h.order_count) * order_size) {
            throw detail::bad_encoding{};
        }
        return h;
    }

    std::unique_ptr<Book> load(bytes src) const {
        try {
            detail::decoder r(src);
            auto h = read_header(r);
            std::vector<order> records;
            records.reserve(h.order_count);
            while (r.left()) {
                records.push_back(read_order(r));
            }
            auto target = std::make_unique<Book>(cfg_, resource_);
            if (target->restore(h, records) != mazesoba::snapshot_error::none) {
                return {};
            }
            return target;
        } catch (const detail::bad_encoding&) {
            return {};
        }
    }

public:
    using command_type = typename Book::command;
    using result_type = typename Book::apply_result;
    using checkpoint_format = Book;

    explicit book_machine(typename Book::config cfg, Sink sink = {},
                          std::pmr::memory_resource* resource = std::pmr::get_default_resource())
        : cfg_(cfg), resource_(resource), book_(std::make_unique<Book>(cfg, resource)),
          sink_(std::move(sink)) {}

    [[nodiscard]] const Book& book() const noexcept { return *book_; }

    [[nodiscard]] static command encode(const item& v) {
        command c;
        detail::encoder w(c.data);
        if (auto* o = std::get_if<order>(&v)) {
            w.byte(1);
            write_order(w, *o);
        } else {
            w.byte(2);
            w.integer(std::get<mazesoba::cancel_order>(v).id.value);
        }
        c.size = static_cast<std::uint16_t>(w.size());
        return c;
    }

    [[nodiscard]] static bool accepts(const command& c) noexcept {
        return (c.size == order_size + 1 && c.data[0] == std::byte{1}) ||
               (c.size == 9 && c.data[0] == std::byte{2});
    }

    [[nodiscard]] static item decode(const command& c) {
        if (!accepts(c)) {
            throw detail::bad_encoding{};
        }
        detail::decoder r(c.view());
        if (r.byte() == 1) {
            return read_order(r);
        }
        return mazesoba::cancel_order{{r.word()}};
    }

    [[nodiscard]] static result_type decode_result(const output& o) {
        if (o.size != 1 + sizeof(quantity) * 2) {
            throw detail::bad_encoding{};
        }
        detail::decoder r(o.view());
        return {static_cast<mazesoba::status>(r.byte()),
                {r.integer<quantity>()},
                {r.integer<quantity>()}};
    }

    void apply(number first, entries batch, std::span<output> results) {
        if (batch.size() != results.size()) {
            throw std::invalid_argument("result count mismatch");
        }
        std::array<item, 64> ready;
        std::size_t pos = 0;
        auto trade = [&](const auto& fill) noexcept {
            std::invoke(sink_, log_index{first + pos}, fill);
        };
        auto finish = [&](const auto& v) noexcept {
            write_result(results[pos++], v);
        };
        while (pos < batch.size()) {
            auto n = std::min(ready.size(), batch.size() - pos);
            if (n == 1) {
                auto value = book_->apply(decode(batch[pos].value), trade);
                finish(value);
            } else {
                for (std::size_t i = 0; i < n; ++i) {
                    ready[i] = decode(batch[pos + i].value);
                }
                book_->apply_ready(std::span(ready).first(n), finish, trade);
            }
        }
    }

    [[nodiscard]] std::vector<std::byte> save() const {
        auto h = book_->metadata();
        std::vector<std::byte> data(20 + order_size * h.order_count);
        detail::encoder w(data);
        w.integer(format);
        w.integer(h.version);
        w.byte(h.price_precision);
        w.byte(h.quantity_precision);
        w.byte(h.price_bits);
        w.byte(h.quantity_bits);
        w.integer(h.max_orders);
        w.integer(h.order_count);
        book_->visit_orders([&](const order& o) { write_order(w, o); });
        return data;
    }

    bool compatible(bytes src) const {
        try {
            detail::decoder r(src);
            (void)read_header(r);
            return true;
        } catch (const detail::bad_encoding&) {
            return false;
        }
    }

    bool validate(bytes src) const { return bool(load(src)); }

    bool prepare_restore(bytes src) {
        staged_ = load(src);
        return bool(staged_);
    }

    bool activate_restore() noexcept {
        if (!staged_) {
            return false;
        }
        book_ = std::move(staged_);
        return true;
    }

    bool restore(bytes src) { return prepare_restore(src) && activate_restore(); }
};
} // namespace ramune
