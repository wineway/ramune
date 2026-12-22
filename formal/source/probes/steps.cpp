#include <ramune/core.hpp>
#include <type_traits>

// Check both the production and extraction compilers against the scalar
// interpretation in Memory.v and the size of the occupied payload buffer.
static_assert(std::is_same_v<ramune::number, std::uint64_t>);
static_assert(std::is_same_v<ramune::members, std::uint64_t>);
static_assert(std::is_same_v<ramune::node_id, std::uint8_t>);
static_assert(std::is_same_v<ramune::command, ramune::inline_bytes<256>>);
static_assert(ramune::command::capacity == 256);
static_assert(sizeof(ramune::command::data) == ramune::command::capacity);
static_assert(std::is_same_v<decltype(ramune::command::size), std::uint16_t>);
static_assert(std::numeric_limits<std::size_t>::digits == 64);
static_assert(std::numeric_limits<int>::digits == 31);
static_assert(std::dynamic_extent == UINT64_MAX);
static_assert(ramune::detail::log_limit == (UINT64_MAX / 2));

namespace ramune {
template status core::step(const pump&, effects&);
template status core::step(const proposals&, effects&);
template status core::step(const persisted&, effects&);
template status core::step(const executed&, effects&);
template status core::step(const pre_election&, effects&);
template status core::step(const campaign&, effects&);
template status core::step(const pulse&, effects&);
template status core::step(const message&, effects&);
template status core::step(const reconfigure&, effects&);
template status core::step(const read_request&, effects&);
template status core::step(const checkpoint&, effects&);
template status core::step(const abort_read&, effects&);
} // namespace ramune
