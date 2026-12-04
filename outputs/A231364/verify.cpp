// Exact finite computation for OEIS A231364. Build with a C++17 compiler.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Entry = std::pair<U, unsigned>;
constexpr unsigned N = 29886160, limit = N + 63, block = 65536, overlap = 51;

int main() {
    // Every positive divisor contributes once, to each of its multiples.
    std::vector<unsigned> sigma(limit + 1, 0);
    for (unsigned d = 1; d <= limit; ++d)
        for (unsigned k = d; k <= limit; k += d)
            sigma[k] += d;

    for (unsigned lo = 1; lo <= limit; lo += block) {
        const unsigned hi = std::min(limit, lo + block - 1);
        const unsigned start = lo > overlap ? lo - overlap : 1;
        std::vector<Entry> entries;
        for (unsigned k = start; k <= hi; ++k)
            entries.emplace_back(U(k) * (k + 1) / 2 - sigma[k], k);
        std::sort(entries.begin(), entries.end());
        for (std::size_t i = 0; i < entries.size(); ++i) {
            const auto [value, n] = entries[i];
            if (n > N) continue;
            for (auto j = i + 1; j < entries.size() && entries[j].first == value; ++j) {
                const unsigned k = entries[j].second;
                if (k >= lo) std::cout << n << ' ' << k << ' ' << value << '\n';
            }
        }
    }
}
