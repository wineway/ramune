#pragma once

#include <ramune/services.hpp>

namespace ramune::detail {

// The public input and reply types are selected once per machine. The
// protocol, transport and storage always see the same canonical bytes.
template <state_machine Machine>
struct application_codec {
    using command_type = command;
    using reply_type = result;

    [[nodiscard]] static constexpr const command& encode(const command& input) noexcept {
        return input;
    }

    [[nodiscard]] static constexpr result decode(const result& raw) noexcept { return raw; }
};

template <typed_state_machine Machine>
struct application_codec<Machine> {
    using command_type = typename Machine::command_type;
    using reply_type = application_reply<typename Machine::result_type>;

    [[nodiscard]] static command encode(const command_type& input) {
        return Machine::encode(input);
    }

    [[nodiscard]] static reply_type decode(const result& raw) {
        if (raw.code != status::ok) {
            return {raw.position(), std::unexpected(raw.code)};
        }
        return {raw.position(), Machine::decode_result(raw.value)};
    }
};

} // namespace ramune::detail
