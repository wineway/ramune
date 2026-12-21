#pragma once

#include <ramune/detail/driver.hpp>

namespace ramune {

// One replica on its owning shard. The transport, storage and machine outlive
// the group. Drain the group before releasing them.
template <message_transport Net, log_storage Store, state_machine Machine,
          clock_source Time = monotonic_clock>
class group {
    using codec = detail::application_codec<Machine>;
    using driver_type = detail::driver<Net, Store, Machine, Time>;

public:
    using command_type = typename codec::command_type;
    using reply_type = typename codec::reply_type;
    using checkpoint_type = prepared_checkpoint<checkpoint_format_t<Machine>>;

    group(options options, Net& net, Store& store, Machine& machine, Time clock = {},
          timing schedule = {})
        : driver_(options, net, store, machine, std::move(clock), schedule) {}

    // Lazy child task. Own the command even if the caller saves the task for
    // later. Both the reply and the registration live in this coroutine.
    [[nodiscard]] rt::task<reply_type> apply(command_type input, deadline until = no_deadline) {
        reply_type reply{};
        typename driver_type::scoped_results request({&reply, 1});
        const auto code = driver_.start({&input, 1}, request, until);
        if (code != status::ok) {
            co_return codec::decode(result{code});
        }
        co_await request.completion();
        co_return std::move(reply);
    }

    // Borrow both spans through completion. Admission is all-or-none. Once
    // admitted, each output reports its own outcome in input order.
    [[nodiscard]] rt::task<status> apply_batch(std::span<const command_type> input,
                                               std::span<reply_type> replies,
                                               deadline until = no_deadline) {
        if (input.empty() || input.size() != replies.size()) {
            co_return status::invalid;
        }
        typename driver_type::scoped_results request(replies);
        const auto code = driver_.start(input, request, until);
        if (code != status::ok) {
            co_return code;
        }
        co_await request.completion();
        co_return status::ok;
    }

    // Starts now. The command is consumed before returning and the future
    // may be moved to another shard or discarded without cancelling the write.
    [[nodiscard]] rt::future<reply_type> submit(const command_type& input,
                                                deadline until = no_deadline) {
        return driver_.submit(input, until);
    }

    // Capture the cancellation key during admission. A rejection clears it.
    [[nodiscard]] rt::future<reply_type> submit(const command_type& input, log_position& position,
                                                deadline until = no_deadline) {
        position = {};
        return driver_.submit(input, until, &position);
    }

    // The byte API also exposes commit-only acknowledgement.
    [[nodiscard]] rt::future<result>
    propose(const command& value, wait_for mode = wait_for::applied, deadline until = no_deadline) {
        return driver_.propose(value, mode, until);
    }

    // Direct bulk path. Each borrowed sink must remain alive until its single
    // call. It must not suspend, block or re-enter the group.
    template <result_sink Sink, std::size_t Extent>
    [[nodiscard]] status
    propose_batch(std::span<const command> values, std::span<Sink, Extent> sinks,
                  wait_for mode = wait_for::applied, deadline until = no_deadline) {
        return driver_.propose_batch(values, std::span<Sink>{sinks}, mode, until);
    }

    [[nodiscard]] status propose_batch(std::span<const command> values,
                                       deadline until = no_deadline) {
        return driver_.propose_batch(values, until);
    }

    [[nodiscard]] rt::future<result> read_index(deadline until = no_deadline) {
        return driver_.read_index(until);
    }

    [[nodiscard]] rt::future<result> reconfigure(members target, deadline until = no_deadline) {
        return driver_.reconfigure(target, until);
    }

    [[nodiscard]] rt::future<result> checkpoint(const checkpoint_type& prepared,
                                                deadline until = no_deadline) {
        return driver_.checkpoint(prepared, until);
    }

    [[nodiscard]] bool cancel(log_position position) { return driver_.cancel(position); }

    [[nodiscard]] progress inspect() const noexcept { return driver_.inspect(); }

    [[nodiscard]] const core& protocol() const noexcept { return driver_.protocol(); }

    [[nodiscard]] const group_stats& stats() const noexcept { return driver_.stats(); }

    [[nodiscard]] status campaign() { return driver_.campaign(); }

    status receive(const message& packet) { return driver_.receive(packet); }

    bool poll(std::size_t budget = 16) { return driver_.poll(budget); }

    void stop() { driver_.stop(); }

    [[nodiscard]] rt::future<void> close() { return driver_.close(); }

    [[nodiscard]] bool drained() const noexcept { return driver_.drained(); }

private:
    driver_type driver_;
};

} // namespace ramune
