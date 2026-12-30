> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# lrc-15-obstruction-lean

Standalone zero-Mathlib **Lean 4 (v4.37.1)** formalization of exact modular obstructions and Korkine-Zolotarev Flag Bound ratio certificates for the **Lonely Runner Conjecture at `n = 16` total runners (`k = 15` moving runners)**, together with a C++17 verifier using integer arithmetic for all search decisions.

## State of the Art and Honest Scope

**Lean proves a rational witness for every list of at most 15 speeds in `1..50`.** The separate C++17 search covers all **159,518,999,862,720** subsets of 15 speeds in `1..64` with zero counterexamples. The unrestricted conjecture at `n = 16` remains outside these bounds.

Prior milestones on arXiv (as of Dec 2026):
- `n = 8` (`k = 7`): M. Rosenfeld, *Mathematics of Computation* (2026), `arXiv:2509.14111`.
- `n = 9, 10` (`k = 8, 9`): T. Trakulthongchai, *EJC* 33(2):P2.46 (2026), `arXiv:2511.22427`; M. Rosenfeld, `arXiv:2512.01912`.
- `n = 11, 12, 13` (`k = 10, 11, 12`): T. Sungkawichai and T. Trakulthongchai, *Mathematics of Computation* (2026), `arXiv:2604.23906`.
- `n = 14, 15` (`k = 13, 14`): J. Allikvere, *Fourteen and fifteen lonely runners*, `arXiv:2609.02604v2` (Sep 2026).

Hence `n = 16` (`k = 15` moving runners) is the first open case on arXiv.

## Formally Proved in `LRC15Obstruction.lean`

Lean 4.37.1 checks the file with `-DautoImplicit=false`, no imports, no option overrides and no warnings. Of 28 theorems, 7 use no axioms, 1 uses only `propext` and 20 use exactly `[propext, Classical.choice, Quot.sound]`.

1. **`lrc_forced_divisor`** (universal): for any `n`, any `2 <= d <= n`, and any speed list `v` with no rational loneliness witness (`HasWitness n v`), some `x ∈ v` satisfies `d ∣ x`.
2. **`lrc16_forced_div_all`, `lrc16_q16_forced`, `lrc16_prod_dvd_720720`**: every `n = 16` counterexample contains a multiple of every `d ∈ {2, ..., 16}`, hence `16 ∣ x` for some `x ∈ v`, and `lcm(2..16) = 720,720 ∣ listProd v`.
3. **`lrc16_q32_obstruction`**: every `n = 16` counterexample either contains a multiple of `32`, or else contains an element `x ≡ 16 (mod 32)` and covers every odd folded residue class at times `a / 32` (`a ∈ {1, 3, 5, 7, 9, 11, 13, 15}`) via `distMod 32 (a * y) = 1`.
4. **`lrc16_p31_covers_all`**: if no speed in an `n = 16` counterexample `v` is divisible by `31`, then for every `a ∈ {1, ..., 15}`, some `x ∈ v` satisfies `distMod 31 (a * x) = 1`.
5. **Exact rational Korkine-Zolotarev Flag Bound ratio certificates (all ZERO axioms):**
   - `kz16_all_gt_4_3`: `c(16, r + 1) / c(16, r) > 4 / 3` for all `1 <= r <= 13`.
   - `kz16_min_ratio_ge` & `kz16_min_ratio_attained_at_6`: exact minimum `3751 / 2349` (`~1.59685`) attained at `r = 6`.
   - `kz_all_k_4_to_25_gt_4_3`: holds for every `k ∈ {4, ..., 25}` (`n ∈ {5, ..., 26}`).
   - `kz26_ratio_exact_at_10` & `kz26_fails_4_3`: sharp cutoff at `k = 26` (`n = 27`), where `c(27, 11) / c(27, 10) = 3123 / 2368` (`~1.31883 < 4 / 3`).
6. **`lrc16_few_exception_params`** (ZERO axioms): exact `max_e = floor((d - 1) / ceil(2d / 16))` values for `d ∈ {2, 3, 5, 7, 11, 13}`.
7. **`lrc_forced_folded_unit`** proves that for any `2 ≤ q ≤ 2*n`, a witness-free list without a multiple of `q` must represent every folded residue coprime to `q`. **`lrc16_p31_folded_perm`** proves that in a witness-free list of 15 entries with no multiple of 31, the folded speeds must be a permutation of `1..15`.
8. **`lrc16_bounded_50`** proves `HasWitness 16 v` for lists of length at most 15 with every speed between 1 and 50. Repetitions are allowed. Lean checks all 296 rational masks and all 201 leaves by kernel reduction.

## Exact C++17 search

At time `a/q`, a speed blocks the witness exactly when `16 * distMod q (a*x) < q`. Equality is safe. A counterexample must hit every such forbidden set. After including or excluding speeds, a branch closes if any unhit set is empty or if more pairwise disjoint unhit sets remain than available picks.

`--pack` uses greedy packing. `--lean` searches for smaller proof trees and prints Lean declarations to stdout with counts on stderr. Both modes reject unresolved branches and check the sum of the subset counts at the leaves against `C(M,15)`. The C++ search through 64 is separate from the Lean proof through 50.

| Mode | M | Subsets covered | Search nodes | Counterexamples |
| --- | ---: | ---: | ---: | ---: |
| `--lean` | 50 | 2,250,829,575,120 | 401 | 0 |
| `--pack` | 50 | 2,250,829,575,120 | 24,871 | 0 |
| `--pack` | 64 | 159,518,999,862,720 | 669,107 | 0 |

The original numeric invocation still runs the forced-divisor search with exact boundary checks. Its historical results follow.

| `M` | Total `C(M, 15)` | Forced-divisor sets checked | `pruned_uniq` | Counterexamples | Time |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `30` | `155,117,520` | `16,265,825` | `2,180,195` | `0` | `1.5723s` |
| `32` | `565,722,720` | `62,619,246` | `10,566,083` | `0` | `4.2375s` |
| `34` | `1,855,967,520` | `150,660,740` | `22,652,860` | `0` | `8.3019s` |
| `36` | `5,567,902,560` | `605,778,116` | `58,204,961` | `0` | `28.5900s` |

## Reproduce

```bash
lean -DautoImplicit=false LRC15Obstruction.lean
work=$(mktemp -d)
g++ -O3 -std=c++17 lrc15_forced_search.cpp -o "$work/search"
"$work/search" 64 --pack
"$work/search" 50 --lean > "$work/Bound50.lean"
sed -n '/^namespace Certificate\.Bound50$/,/^end Certificate\.Bound50$/p' LRC15Obstruction.lean | cmp - "$work/Bound50.lean"
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`)

License: MIT
