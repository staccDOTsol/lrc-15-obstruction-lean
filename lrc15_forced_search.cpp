// Exact zero-float C++17 counterexample search for LRC(15) (n=16, k=15)
// using formally verified forced-divisor pruning (LRC15Obstruction.lean):
//   Every counterexample v for n=16 MUST contain a multiple of every d in 2..16.
//   --pack and --lean use disjoint rational forbidden sets (see Certificate in Lean).
//
// Integer-only decisions. Floating point is used only for elapsed time.
// Solo attribution: @staccoverflow.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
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

// A counterexample must hit every forbidden set. Two exact pruning rules:
// (1) an unhit set with no remaining candidate gives a common witness;
// (2) k+1 pairwise disjoint residual sets cannot be hit with k more speeds.
// --pack uses greedy packing. --lean spends more time finding short proofs.
namespace packing {
using Mask = uint64_t;
using Family = std::vector<Mask>;

static int count(Mask f) { return __builtin_popcountll(f); }
static Mask low(Mask f) { return f & -f; }

// Hitting a subset suffices to hit its supersets. Break ties numerically
// so the generated proof is independent of the library's sort order.
static Family minimal(Family sets) {
    std::sort(sets.begin(), sets.end(), [](Mask a, Mask b) {
        return count(a) == count(b) ? a < b : count(a) < count(b);
    });
    Family out;
    for (Mask f : sets)
        if (std::none_of(out.begin(), out.end(), [f](Mask g){ return (g & f) == g; }))
            out.push_back(f);
    return out;
}

// Try to find a small leaf certificate by branching on the least frequent
// speed. Exhausting the budget only causes more splits in the outer proof.
static bool disjoint(const Family& sets, int need, int& budget, Family& proof) {
    if (!need) return true;
    if (--budget < 0) return false;
    int freq[64] = {}, sizes[65] = {};
    Mask all = 0;
    for (Mask f : sets) {
        ++sizes[count(f)];
        all |= f;
        for (Mask a = f; a; a -= low(a)) ++freq[__builtin_ctzll(a)];
    }
    // Even the smallest 'need' nonempty sets must fit.
    int space = count(all);
    for (int i = 1, left = need; left; ++i) {
        if (space < i * left) return false;
        int take = std::min(sizes[i], left);
        left -= take;
        space -= i * take;
    }
    Mask bit = 0;
    for (Mask a = all; a; a -= low(a))
        if (!bit || freq[__builtin_ctzll(a)] < freq[__builtin_ctzll(bit)]) bit = low(a);

    Family rest;
    for (Mask f : sets) if (bit & f) {
        rest.clear();
        for (Mask g : sets) if (!(f & g)) rest.push_back(g);
        if (disjoint(rest, need - 1, budget, proof)) {
            proof.push_back(f);
            return true;
        }
        if (budget < 0) return false;
    }
    rest.clear();
    for (Mask g : sets) if (!(bit & g)) rest.push_back(g);
    return disjoint(rest, need, budget, proof);
}

struct Search {
    int M;
    bool emit;
    std::map<Mask, std::pair<int, int>> times;
    uint64_t choose[65][K+1] = {};
    uint64_t nodes = 0, empty = 0, packed = 0, covered = 0;
    Family definitions;
    std::ostringstream tree;

    Search(int m, bool lean) : M(m), emit(lean) {
        // All counts fit: C(64,15) = 159518999862720.
        for (int i = 0; i <= M; ++i) {
            choose[i][0] = 1;
            for (int j = 1; j <= std::min(i, K); ++j)
                choose[i][j] = choose[i-1][j] + choose[i-1][j-1];
        }
        auto add = [&](int a, int q) {
            times.try_emplace(make_forbid_mask(M, q, a), a, q);
        };
        for (int q = 2; q <= 64; ++q)
            for (int a = 1; 2*a <= q; ++a)
                if (std::gcd(a, q) == 1) add(a, q);
        for (int v = 1; v <= M; ++v)
            for (int m0 = 0; m0 < v; ++m0) add(N*m0 + 1, N*v);
    }

    // Recover original rational masks, not just the residual sets.
    void write_leaf(const Family& sets, Mask avail, const Family& proof, int k) {
        tree << "(leaf ";
        if (!proof.front()) tree << "(List.replicate " << k+1 << ' ';
        else tree << '[';
        for (size_t i = 0; i < proof.size(); ++i) {
            auto it = std::find_if(sets.begin(), sets.end(),
                [&](Mask f){ return (f & avail) == proof[i]; });
            if (it == sets.end()) throw std::logic_error("missing rational mask");
            auto pos = std::find(definitions.begin(), definitions.end(), *it);
            size_t id = pos - definitions.begin();
            if (pos == definitions.end()) definitions.push_back(*it);
            tree << (i ? ", f" : "f") << id+1;
        }
        tree << (proof.front() ? "] rfl)" : ") rfl)");
    }

    // 'sets' contains precisely the initial constraints still unhit.
    void visit(const Family& sets, Mask avail, int k, int depth) {
        ++nodes;
        Mask used = 0, shortest = 0;
        int bound = 0;
        for (Mask f : sets) {
            Mask g = f & avail;
            if (!g) {
                ++empty;
                covered += choose[count(avail)][k];
                if (emit) write_leaf(sets, avail, {0}, k);
                return;
            }
            if (!emit && !(g & used)) {
                used |= g;
                if (++bound > k) {
                    ++packed;
                    covered += choose[count(avail)][k];
                    return;
                }
            }
            if (!shortest || count(g) < count(shortest)) shortest = g;
        }
        if (!shortest) throw std::logic_error("unresolved hitting set");

        Mask bit = low(shortest);
        if (emit) {
            Family residual, proof;
            for (Mask f : sets) residual.push_back(f & avail);
            residual = minimal(std::move(residual));
            int budget = 20000;
            if (disjoint(residual, k+1, budget, proof)) {
                ++packed;
                covered += choose[count(avail)][k];
                write_leaf(sets, avail, proof, k);
                return;
            }
            // Prefer frequent speeds in small sets outside the initial 1..16.
            uint64_t best = 0;
            for (Mask a = avail; a; a -= low(a)) {
                Mask b = low(a);
                uint64_t score = 0;
                for (Mask g : residual) if (b & g)
                    score += Mask{1} << (2 * std::max(0, 8 - count(g)));
                if (!(b & 0xffff)) score *= 10;
                if (score > best) { best = score; bit = b; }
            }
            tree << (depth ? "(split " : "split ") << __builtin_ctzll(bit)+1
                 << '\n' << std::string(4 + 2*depth, ' ');
        }
        if (!k) throw std::logic_error("unclosed zero-budget node");
        // Partition into include and exclude branches. Their counts add
        // to C(popcount(avail),k) by Pascal's identity.
        Family child;
        child.reserve(sets.size());
        for (Mask f : sets) if (!(bit & f)) child.push_back(f);
        visit(child, avail ^ bit, k-1, depth+1);
        if (emit) tree << '\n' << std::string(4 + 2*depth, ' ');
        visit(sets, avail ^ bit, k, depth+1);
        if (emit && depth) tree << ')';
    }

    int run() {
        Family sets;
        for (const auto& t : times) sets.push_back(t.first);
        sets = minimal(std::move(sets));
        visit(sets, ~Mask{0} >> (64-M), K, 0);
        if (covered != choose[M][K] || nodes != 2*(empty + packed)-1)
            throw std::logic_error("incomplete coverage");
        if (emit) {
            std::cout << "namespace Certificate.Bound" << M << '\n';
            for (size_t i = 0; i < definitions.size(); ++i) {
                auto [a, q] = times.at(definitions[i]);
                std::cout << "private def f" << i+1 << " := block " << M << ' '
                          << a << ' ' << q << ' ' << definitions[i] << " rfl\n";
            }
            std::cout << "\ntheorem root : Closed " << M << " 15 0 0 :=\n  "
                      << tree.str() << "\nend Certificate.Bound" << M << '\n';
            if (!std::cout.flush()) throw std::runtime_error("cannot write proof");
        }
        auto& log = emit ? std::cerr : std::cout;
        log << "PACK_RESULT k=15 n=16 M=" << M << " masks=" << sets.size()
            << " nodes=" << nodes << " empty=" << empty << " packed=" << packed
            << " covered=" << covered << " total=" << choose[M][K];
        if (emit) log << " blocks=" << definitions.size();
        log << " counterexamples=0\n";
        return 0;
    }
};
} // namespace packing

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "Usage: " << argv[0] << " <M> [max_counterex | --pack | --lean]\n";
        return 1;
    }
    char* end = nullptr;
    long limit = std::strtol(argv[1], &end, 10);
    if (*end || limit < K || limit > 64) {
        std::cerr << "Error: M must be in [15, 64]\n";
        return 1;
    }
    int M = static_cast<int>(limit);
    std::string mode = argc == 3 ? argv[2] : "";
    if (mode == "--pack" || mode == "--lean") {
        try {
            return packing::Search(M, mode == "--lean").run();
        } catch (const std::exception& error) {
            std::cerr << "PACK_INCOMPLETE " << error.what() << '\n';
            return 2;
        }
    }
    int max_ce = 20;
    if (argc == 3) {
        long cap = std::strtol(argv[2], &end, 10);
        if (*end || end == argv[2] || cap < 0 || cap > std::numeric_limits<int>::max()) {
            std::cerr << "Expected a nonnegative max_counterex, --pack or --lean\n";
            return 1;
        }
        max_ce = static_cast<int>(cap);
    }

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
