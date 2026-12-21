#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace comparison {
inline void require(bool ok) {
    if (!ok)
        throw std::runtime_error("comparison fixture failed");
}
using timer = std::chrono::steady_clock;
// Same shape in all three binaries: one pinned thread, three replicas,
// one outstanding four-byte command, in-memory stores, drive to quiescence.
template <class F>
void measure(int argc, char** argv, const char* label, F operation) {
    auto count = argc > 1 ? std::stoi(argv[1]) : 50000;
    if (count < 1000 || count > 500000)
        throw std::invalid_argument("invalid sample count");
    std::vector<std::uint64_t> duration(static_cast<std::size_t>(count));
    for (int i = 1; i <= 1000; ++i)
        operation(i);
    const auto begin = timer::now();
    for (int i = 0; i < count; ++i) {
        auto start = timer::now();
        operation(i + 1001);
        duration[static_cast<std::size_t>(i)] = static_cast<std::uint64_t>(
            std::chrono::duration_cast<std::chrono::nanoseconds>(timer::now() - start).count());
    }
    auto seconds = std::chrono::duration<double>(timer::now() - begin).count();
    std::ranges::sort(duration);
    auto p = [&](std::size_t n) {
        return duration[(duration.size() * n + 999) / 1000 - 1];
    };
    std::cout << label << ',' << count << ',' << double(count) / seconds << ',' << p(500) << ','
              << p(990) << ',' << p(999) << '\n';
}
} // namespace comparison
