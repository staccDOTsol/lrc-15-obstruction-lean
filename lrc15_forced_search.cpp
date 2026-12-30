// Exact zero-float C++17 counterexample search for LRC(15) (n=16, k=15)
// using formally verified forced-divisor pruning (LRC15Obstruction.lean):
//   Every counterexample v for n=16 MUST contain a multiple of every d in 2..16.
//   In addition, every counterexample fails every rational time a / q (q <= 64).
//
// Zero floating point anywhere. Solo attribution: @staccoverflow.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <vector>

static constexpr int N = 16;
static constexpr int K = 15;

static inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline int dist_mod(int m, int x) {
    int r = x % m;
    int s = m - r;
    return r < s ? r : s;
}

// Compute forbid mask of speeds v in 1..M at rational time t = a / q
// (bit v-1 set iff N * dist_mod(q, a * v) < q).
static uint64_t make_forbid_mask(int M, int q, int a) {
    uint64_t f = 0;
    for (int v = 1; v <= M; ++v) {
        int d = dist_mod(q, a * v);
        if (N * d < q) {
            f |= (uint64_t{1} << (v - 1));
        }
    }
    return f;
}

// Check if S has an exact rational witness (boundary point of some v in S).
struct ExactChecker {
    int M;
    std::vector<uint64_t> fast_forbids;
    std::vector<uint64_t> all_forbids;
    std::vector<std::vector<uint32_t>> by_owner;

    explicit ExactChecker(int M_) : M(M_), by_owner(M_) {
        // Fast global witness filters: a / q for q in 16..40 (coprime a <= q/2).
        for (int q = 16; q <= 40; ++q) {
            for (int a = 1; a <= q / 2; ++a) {
                if (gcd_u64(a, q) != 1) continue;
                uint64_t f = make_forbid_mask(M, q, a);
                // Keep only masks that forbid strictly fewer than 16 speeds? No, any good filter helps.
                if (__builtin_popcountll(f) <= M - 2) {
                    fast_forbids.push_back(f);
                }
            }
        }
        // Sort fast_forbids by smallest popcount (highest probability of certifying loneliness).
        std::sort(fast_forbids.begin(), fast_forbids.end(),
                  [](uint64_t a, uint64_t b) {
                      return __builtin_popcountll(a) < __builtin_popcountll(b);
                  });
        if (fast_forbids.size() > 64) fast_forbids.resize(64);

        // Full exact boundary-point table: t = (m * N + 1) / (N * v) for v in 1..M, 0 <= m < v.
        for (int v = 1; v <= M; ++v) {
            for (int m = 0; m < v; ++m) {
                int num = m * N + 1;
                int den = N * v;
                int g = static_cast<int>(gcd_u64(num, den));
                int a = num / g;
                int q = den / g;
                uint64_t f = make_forbid_mask(M, q, a);
                uint32_t idx = static_cast<uint32_t>(all_forbids.size());
                all_forbids.push_back(f);
                by_owner[v - 1].push_back(idx);
            }
        }
    }

    bool has_witness(uint64_t S) const {
        for (uint64_t f : fast_forbids) {
            if ((f & S) == 0) return true;
        }
        // Fallback: exact boundary points of speeds in S.
        uint64_t rem = S;
        while (rem) {
            int i = __builtin_ctzll(rem);
            rem &= rem - 1;
            for (uint32_t idx : by_owner[i]) {
                if ((all_forbids[idx] & S) == 0) return true;
            }
        }
        return false;
    }
};

static void print_mask(uint64_t mask) {
    bool first = true;
    std::cout << "[";
    for (int i = 0; i < 64; ++i) {
        if ((mask >> i) & 1ULL) {
            if (!first) std::cout << ",";
            std::cout << (i + 1);
            first = false;
        }
    }
    std::cout << "]";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <M> [max_counterex]\n";
        return 1;
    }
    int M = std::atoi(argv[1]);
    if (M < K || M > 64) {
        std::cerr << "Error: M must be in [15, 64]\n";
        return 1;
    }
    int max_ce = (argc >= 3) ? std::atoi(argv[2]) : 20;

    auto t0 = std::chrono::steady_clock::now();
    ExactChecker checker(M);

    // Precompute forced divisor masks for d in 2..16 (bit v-1 set iff d | v).
    // From LRC15Obstruction.lean: lrc16_forced_div_all.
    std::array<uint64_t, 17> div_mask{};
    for (int d = 2; d <= 16; ++d) {
        uint64_t dm = 0;
        for (int v = d; v <= M; v += d) {
            dm |= (uint64_t{1} << (v - 1));
        }
        div_mask[d] = dm;
    }

    // Also precompute forced prime-power/large-d masks for exact lookahead pruning.
    // We check all d in [2..16] at every node (branchless loop).
    // Suffix masks: bit v-1 set iff v >= start+1 and v <= M.
    std::vector<uint64_t> suf_mask(M + 1, 0);
    for (int i = M - 1; i >= 0; --i) {
        suf_mask[i] = suf_mask[i + 1] | (uint64_t{1} << i);
    }

    // Additional O(1) prune: pick an order where forced divisors are satisfied early,
    // OR standard lex DFS with instant divisor-feasibility pruning:
    //   1) for each d in 16..2, ((mask | suf_mask[start]) & div_mask[d]) != 0
    //   2) count of STILL-uncovered mutually-disjoint elements cannot exceed `left`.
    // Specifically, build the greedy suffix list of elements from start..M-1 that are
    // forced solely as the *unique* remaining multiple of some d in 2..16!
    uint64_t checked = 0;
    uint64_t counterex = 0;
    uint64_t pruned_div = 0;
    uint64_t pruned_uniq = 0;

    auto dfs = [&](auto&& self, int start, int left, uint64_t mask) -> void {
        if (left == 0) {
            ++checked;
            if (!checker.has_witness(mask)) {
                ++counterex;
                if (static_cast<int>(counterex) <= max_ce) {
                    std::cout << "COUNTEREXAMPLE: ";
                    print_mask(mask);
                    std::cout << std::endl;
                }
            }
            return;
        }
        if (M - start < left) return;

        // Check all forced divisors d in 16..2 against available mask | suf_mask[start].
        uint64_t avail = mask | suf_mask[start];
        uint64_t must_pick = 0;
        for (int d = 16; d >= 2; --d) {
            uint64_t hit = avail & div_mask[d];
            if (hit == 0) {
                ++pruned_div;
                return;
            }
            // If d is NOT yet satisfied by mask, and only 1 element in suf_mask[start] is a multiple of d,
            // that element is FORCED into our set!
            if ((mask & div_mask[d]) == 0 && (hit & (hit - 1)) == 0) {
                must_pick |= hit;
            }
        }
        if (__builtin_popcountll(must_pick) > left) {
            ++pruned_uniq;
            return;
        }

        // If `start` itself is forced by `must_pick`, we only take the include branch!
        uint64_t bit = uint64_t{1} << start;
        if (must_pick & bit) {
            self(self, start + 1, left - 1, mask | bit);
            return;
        }

        // Include branch
        self(self, start + 1, left - 1, mask | bit);
        // Exclude branch (only if enough elements remain)
        if (M - (start + 1) >= left) {
            self(self, start + 1, left, mask);
        }
    };

    dfs(dfs, 0, K, 0);

    auto t1 = std::chrono::steady_clock::now();
    double dt = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "FORCED_RESULT k=15 n=16 M=" << M
              << " checked=" << checked
              << " pruned_div=" << pruned_div
              << " pruned_uniq=" << pruned_uniq
              << " counterexamples=" << counterex
              << " time=" << std::fixed << std::setprecision(4) << dt << "s"
              << std::endl;
    return 0;
}
