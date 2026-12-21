#pragma once
#include <chrono>
#include <concepts>
#include <optional>
#include <ramune/core.hpp>
#include <ramune/storage/memory.hpp>
#include <type_traits>

namespace ramune {

// Backend ownership is local to a shard. Returning false from send is a
// packet loss. Returning false from submit is a fatal durability failure.
template <class T>
concept message_transport = requires(T& net, const message& m) {
    { net.send(m) } -> std::same_as<bool>;
};

template <class T>
concept pollable_transport = message_transport<T> && requires(T& net, std::size_t budget) {
    {
        net.poll(budget, [](const message&) {})
    } -> std::same_as<bool>;
    { net.stop() } -> std::same_as<void>;
    { net.idle() } -> std::same_as<bool>;
};

template <class S>
concept log_storage = requires(S& disk, const write& w) {
    { disk.opened() } -> std::same_as<const recovery&>;
    { disk.submit(w) } -> std::same_as<bool>;
    { disk.poll() } -> std::same_as<std::optional<persisted>>;
    { disk.idle() } -> std::same_as<bool>;
};

template <class M>
concept state_machine =
    requires(M& machine, number first, entries batch, std::span<output> results, bytes src) {
        { machine.apply(first, batch, results) } -> std::same_as<void>;
        { machine.save() } -> std::same_as<std::vector<std::byte>>;
        { machine.validate(src) } -> std::same_as<bool>;
        { machine.restore(src) } -> std::same_as<bool>;
    };

// The codec is optional. A machine without it accepts opaque commands and
// returns ramune::result directly.
template <class M>
concept typed_state_machine =
    state_machine<M> && requires(const typename M::command_type& input, const output& data) {
        { M::encode(input) } -> std::same_as<command>;
        { M::decode_result(data) } -> std::same_as<typename M::result_type>;
    };

template <class Sink>
concept result_sink = std::is_object_v<Sink> && !std::is_volatile_v<Sink> &&
                      std::is_nothrow_invocable_v<Sink&, const result&>;

using deadline = std::chrono::steady_clock::time_point;
inline constexpr deadline no_deadline = deadline::max();

template <class C>
concept clock_source = requires(C& time) {
    { time() } -> std::convertible_to<deadline>;
};

struct monotonic_clock {
    [[nodiscard]] deadline operator()() const noexcept { return std::chrono::steady_clock::now(); }
};

struct timing {
    std::chrono::microseconds heartbeat{40'000};
    std::chrono::microseconds election{250'000};
    number seed{}; // Use a nonzero value for deterministic tests.
};

struct group_stats {
    number admitted{}, rejected{}, sends{}, dropped{}, writes{}, applied{}, timeouts{},
        applied_before_local{};
};

struct null_machine {
    void apply(number, entries, std::span<output> results) noexcept {
        for (auto& value : results) {
            value.size = 0;
        }
    }

    std::vector<std::byte> save() const { return {}; }

    bool validate(bytes data) const noexcept { return data.empty(); }

    bool restore(bytes data) noexcept { return validate(data); }
};

} // namespace ramune
