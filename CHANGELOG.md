# Changelog

All notable updates to `lrc-15-obstruction-lean` (solo `@staccoverflow`, standalone core Lean 4 `v4.37.1`).

## 2026-12-30T01:18:00Z - Initial release: `LRC15Obstruction.lean` + `lrc15_forced_search.cpp`

- **Summary:** Initial standalone release of `LRC15Obstruction.lean` (`255L`, `11,245B`, SHA-256 `273a6b0e343eaae30d5931a56c9d3d9f6e2664a0b26c10beabd5e457924e05ea`) proving exact modular obstructions for the Lonely Runner Conjecture at `n = 16` (`k = 15` moving runners, first open arXiv case) and exact rational Korkine-Zolotarev Flag Bound ratio certificates (`4 <= k <= 25`, sharp failure at `k = 26`), paired with exact zero-float C++17 forced-divisor search `lrc15_forced_search.cpp` verifying zero counterexamples across all `C(36, 15) = 5,567,902,560` subsets (`M <= 36`).
- **Files:** `LRC15Obstruction.lean`, `lrc15_forced_search.cpp`, `README.md`, `CHANGELOG.md`, `LICENSE`, `.github/FUNDING.yml`, `SHA256SUMS.txt`.
- **Verification:** `lean -DautoImplicit=false LRC15Obstruction.lean` exits `0`, `0` errors, `0` warnings, `18/18` theorems strictly subsets of `[propext, Classical.choice, Quot.sound]` (`7/18` zero axioms, `1/18` `[propext]`, `10/18` std-3); `lrc15_forced_search` verified `M = 30, 32, 34, 36` with `0` counterexamples.
