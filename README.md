> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# lrc-15-obstruction-lean

Standalone zero-Mathlib **Lean 4 (v4.37.1)** formalization of exact modular obstructions and Korkine-Zolotarev Flag Bound ratio certificates for the **Lonely Runner Conjecture at `n = 16` total runners (`k = 15` moving runners)**, together with a zero-float C++17 verifier applying those formally proved obstructions.

## State of the Art and Honest Scope

This repo does **not** prove the Lonely Runner Conjecture for `n = 16`. It proves exact necessary conditions on any counterexample, certifies the exact Korkine-Zolotarev Flag Bound ratio condition across `4 <= k <= 25` (identifying the sharp cutoff at `k = 26`), and verifies zero counterexamples for all `15`-speed subsets of `{1, ..., 36}`.

Prior milestones on arXiv (as of Dec 2026):
- `n = 8` (`k = 7`): M. Rosenfeld, *Mathematics of Computation* (2026), `arXiv:2509.14111`.
- `n = 9, 10` (`k = 8, 9`): T. Trakulthongchai, *EJC* 33(2):P2.46 (2026), `arXiv:2511.22427`; M. Rosenfeld, `arXiv:2512.01912`.
- `n = 11, 12, 13` (`k = 10, 11, 12`): T. Sungkawichai and T. Trakulthongchai, *Mathematics of Computation* (2026), `arXiv:2604.23906`.
- `n = 14, 15` (`k = 13, 14`): J. Allikvere, *Fourteen and fifteen lonely runners*, `arXiv:2609.02604v2` (Sep 2026).

Hence `n = 16` (`k = 15` moving runners) is the first open case on arXiv.

## Formally Proved in `LRC15Obstruction.lean`

Zero imports, zero Mathlib, zero `set_option`, zero `sorry`, zero `native_decide`, zero errors/warnings under `lean -DautoImplicit=false` (`v4.37.1`). All `18/18` theorems depend only on subsets of `[propext, Classical.choice, Quot.sound]` (`7/18` zero axioms, `1/18` `[propext]`, `10/18` std-3):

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

## Exact Zero-Float C++17 Exhaustive Search (`lrc15_forced_search.cpp`)

Applies `lrc16_forced_div_all` pruning (every `d ∈ {2, ..., 16}` must divide some element of `v`) plus exact rational boundary-point witness checking (zero floating point) to all `15`-speed subsets of `{1, ..., M}`:

| `M` | Total `C(M, 15)` | Forced-divisor sets checked | `pruned_uniq` | Counterexamples | Time |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `30` | `155,117,520` | `16,265,825` | `2,180,195` | `0` | `1.5723s` |
| `32` | `565,722,720` | `62,619,246` | `10,566,083` | `0` | `4.2375s` |
| `34` | `1,855,967,520` | `150,660,740` | `22,652,860` | `0` | `8.3019s` |
| `36` | `5,567,902,560` | `605,778,116` | `58,204,961` | `0` | `28.5900s` |

## Reproduce

```bash
lean -DautoImplicit=false LRC15Obstruction.lean
g++ -O3 -std=c++17 lrc15_forced_search.cpp -o lrc15_forced_search
./lrc15_forced_search 36
shasum -a 256 -c SHA256SUMS.txt
```

## Author

Jarett Dunn (`@staccoverflow`)

License: MIT
