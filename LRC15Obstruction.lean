/-
  LRC15Obstruction.lean

  Standalone zero-Mathlib Lean 4 (v4.37.1) formalization of exact modular
  obstructions and Korkine-Zolotarev Flag Bound ratio certificates for the
  Lonely Runner Conjecture at n = 16 total runners (k = 15 moving runners),
  the first open case on arXiv (as of Dec 2026; n <= 15 is proved in
  arXiv:2509.14111, arXiv:2511.22427, arXiv:2604.23906, arXiv:2609.02604v2).

  Note: The exact rational Flag Bound ratio c(n, r+1)/c(n, r) > 4/3 is proved
  for n = 16 (k = 15, minimum 3751/2349 at r = 6) and shown to hold for every
  k in {4, ..., 25} (n in {5, ..., 26}) and fail sharply at k = 26 (n = 27,
  ratio 3123/2368 < 4/3 at r = 10).

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace LRC15Obstruction

/-- Distance of `x` to the nearest multiple of `m`, in `Nat`. -/
def distMod (m x : Nat) : Nat :=
  let r := x % m
  Nat.min r (m - r)

/-- Exact rational-time loneliness witness: there exists `t = a / m` in `[0, 1)`
    such that every speed `x ∈ v` has circular distance `>= 1 / n` from `0`. -/
def HasWitness (n : Nat) (v : List Nat) : Prop :=
  ∃ m a : Nat, 0 < m ∧ a < m ∧ ∀ x ∈ v, m ≤ n * distMod m (a * x)

theorem distMod_pos_of_mod_ne_zero {m x : Nat} (hm : 0 < m) (h : x % m ≠ 0) :
    1 ≤ distMod m x := by
  unfold distMod
  have hlt : x % m < m := Nat.mod_lt x hm
  have h1 : 1 ≤ x % m := Nat.pos_of_ne_zero h
  have h2 : 1 ≤ m - x % m := by omega
  simp only [Nat.min_def]
  split <;> omega

theorem distMod_eq_zero_iff {m x : Nat} (hm : 0 < m) :
    distMod m x = 0 ↔ x % m = 0 := by
  unfold distMod
  have hlt : x % m < m := Nat.mod_lt x hm
  simp only [Nat.min_def]
  split <;> omega

theorem distMod_one_mul_eq_zero_iff_dvd {m x : Nat} (hm : 0 < m) :
    distMod m (1 * x) = 0 ↔ m ∣ x := by
  rw [Nat.one_mul, distMod_eq_zero_iff hm]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

/-- Universal forced-divisor theorem: if a speed list `v` has no rational
    loneliness witness at threshold `1 / n`, then for every integer `d` with
    `2 <= d <= n`, some speed in `v` must be divisible by `d`. -/
theorem lrc_forced_divisor {n d : Nat} {v : List Nat}
    (hd2 : 2 ≤ d) (hdn : d ≤ n) (hno : ¬ HasWitness n v) :
    ∃ x ∈ v, d ∣ x := by
  have hdpos : 0 < d := by omega
  by_cases h : ∃ x ∈ v, d ∣ x
  · exact h
  · exfalso
    apply hno
    refine ⟨d, 1, hdpos, by omega, ?_⟩
    intro x hx
    have hndvd : ¬ d ∣ x := fun hdvd => h ⟨x, hx, hdvd⟩
    have hmod_ne : (1 * x) % d ≠ 0 := by
      rw [Nat.one_mul]
      intro hm0
      exact hndvd (Nat.dvd_of_mod_eq_zero hm0)
    have hpos : 1 ≤ distMod d (1 * x) := distMod_pos_of_mod_ne_zero hdpos hmod_ne
    calc
      d ≤ n := hdn
      _ = n * 1 := by rw [Nat.mul_one]
      _ ≤ n * distMod d (1 * x) := Nat.mul_le_mul_left n hpos

/-- Product of all speeds in a list. -/
def listProd (v : List Nat) : Nat :=
  v.foldr (· * ·) 1

theorem dvd_listProd_of_mem {d x : Nat} {v : List Nat} (hx : x ∈ v) (hd : d ∣ x) :
    d ∣ listProd v := by
  induction v with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listProd, List.foldr_cons]
    cases hx with
    | head => exact Nat.dvd_trans hd (Nat.dvd_mul_right x _)
    | tail _ hmem => exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left _ y)

theorem coprime_dvd_mul {a b x : Nat} (hcop : Nat.Coprime a b) (ha : a ∣ x) (hb : b ∣ x) :
    a * b ∣ x :=
  hcop.mul_dvd_of_dvd_of_dvd ha hb

/-- Every `n = 16` (`k = 15`) counterexample contains a multiple of every
    integer `d` in `{2, ..., 16}`. -/
theorem lrc16_forced_div_all {v : List Nat} (hno : ¬ HasWitness 16 v)
    {d : Nat} (hd2 : 2 ≤ d) (hd16 : d ≤ 16) :
    ∃ x ∈ v, d ∣ x :=
  lrc_forced_divisor hd2 hd16 hno

/-- Every `n = 16` (`k = 15`) counterexample has some speed divisible by `16`. -/
theorem lrc16_q16_forced {v : List Nat} (hno : ¬ HasWitness 16 v) :
    ∃ x ∈ v, 16 ∣ x :=
  lrc16_forced_div_all hno (by omega) (by omega)

/-- Every `n = 16` (`k = 15`) counterexample has `lcm(2..16) = 720720` dividing
    the product of its speeds. -/
theorem lrc16_prod_dvd_720720 {v : List Nat} (hno : ¬ HasWitness 16 v) :
    720720 ∣ listProd v := by
  have h16 : 16 ∣ listProd v := by
    obtain ⟨x, hx, hd⟩ := lrc16_forced_div_all hno (d := 16) (by omega) (by omega)
    exact dvd_listProd_of_mem hx hd
  have h9 : 9 ∣ listProd v := by
    obtain ⟨x, hx, hd⟩ := lrc16_forced_div_all hno (d := 9) (by omega) (by omega)
    exact dvd_listProd_of_mem hx hd
  have h5 : 5 ∣ listProd v := by
    obtain ⟨x, hx, hd⟩ := lrc16_forced_div_all hno (d := 5) (by omega) (by omega)
    exact dvd_listProd_of_mem hx hd
  have h7 : 7 ∣ listProd v := by
    obtain ⟨x, hx, hd⟩ := lrc16_forced_div_all hno (d := 7) (by omega) (by omega)
    exact dvd_listProd_of_mem hx hd
  have h11 : 11 ∣ listProd v := by
    obtain ⟨x, hx, hd⟩ := lrc16_forced_div_all hno (d := 11) (by omega) (by omega)
    exact dvd_listProd_of_mem hx hd
  have h13 : 13 ∣ listProd v := by
    obtain ⟨x, hx, hd⟩ := lrc16_forced_div_all hno (d := 13) (by omega) (by omega)
    exact dvd_listProd_of_mem hx hd
  have h144 : 16 * 9 ∣ listProd v := coprime_dvd_mul (by decide) h16 h9
  have h720 : 144 * 5 ∣ listProd v := coprime_dvd_mul (by decide) h144 h5
  have h5040 : 720 * 7 ∣ listProd v := coprime_dvd_mul (by decide) h720 h7
  have h55440 : 5040 * 11 ∣ listProd v := coprime_dvd_mul (by decide) h5040 h11
  have hall : 55440 * 13 ∣ listProd v := coprime_dvd_mul (by decide) h55440 h13
  exact hall

/-- Binary-power obstruction at `q = 32` for `n = 16` (`k = 15`):
    every counterexample either contains a multiple of `32`, or else contains
    an element `≡ 16 (mod 32)` and covers every odd folded residue class at
    times `a / 32` for `a ∈ {1, 3, 5, 7, 9, 11, 13, 15}` via `distMod 32 (a * y) = 1`. -/
theorem lrc16_q32_obstruction {v : List Nat} (hno : ¬ HasWitness 16 v) :
    (∃ x ∈ v, 32 ∣ x) ∨
      ((∃ x ∈ v, x % 32 = 16) ∧
       ∀ a : Nat, a < 16 → a % 2 = 1 → ∃ y ∈ v, distMod 32 (a * y) = 1) := by
  by_cases h32 : ∃ x ∈ v, 32 ∣ x
  · exact Or.inl h32
  · right
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx, h16⟩ := lrc16_q16_forced hno
      have hn32 : ¬ 32 ∣ x := fun hd => h32 ⟨x, hx, hd⟩
      refine ⟨x, hx, ?_⟩
      omega
    · intro a ha _hodd
      by_cases hex : ∃ y ∈ v, distMod 32 (a * y) = 1
      · exact hex
      · exfalso
        apply hno
        refine ⟨32, a, by omega, by omega, ?_⟩
        intro y hy
        have hne1 : distMod 32 (a * y) ≠ 1 := fun heq => hex ⟨y, hy, heq⟩
        have hne0 : distMod 32 (a * y) ≠ 0 := by
          intro h0
          rw [distMod_eq_zero_iff (by omega)] at h0
          have hcop : Nat.Coprime a 32 := by
            have : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hdvd32 : 32 ∣ a * y := Nat.dvd_of_mod_eq_zero h0
          have hdy : 32 ∣ y := hcop.symm.dvd_of_dvd_mul_left hdvd32
          exact h32 ⟨y, hy, hdy⟩
        omega

/-- Prime-gate `p = 31` obstruction for `n = 16` (`k = 15`):
    if no speed in `v` is divisible by `31`, then for every folded time class
    `a ∈ {1, ..., 15}`, some speed `x ∈ v` must satisfy `distMod 31 (a * x) = 1`.
    In particular, for a list of length `15`, the folded residues mod `31` must
    cover all of `{1, ..., 15}` bijectively. -/
theorem lrc16_p31_covers_all {v : List Nat} (hno : ¬ HasWitness 16 v)
    (hndvd : ∀ x ∈ v, ¬ 31 ∣ x)
    {a : Nat} (ha1 : 1 ≤ a) (ha15 : a ≤ 15) :
    ∃ x ∈ v, distMod 31 (a * x) = 1 := by
  by_cases hex : ∃ x ∈ v, distMod 31 (a * x) = 1
  · exact hex
  · exfalso
    apply hno
    refine ⟨31, a, by omega, by omega, ?_⟩
    intro x hx
    have hne1 : distMod 31 (a * x) ≠ 1 := fun heq => hex ⟨x, hx, heq⟩
    have hne0 : distMod 31 (a * x) ≠ 0 := by
      intro h0
      rw [distMod_eq_zero_iff (by omega)] at h0
      have hcop : Nat.Coprime a 31 := by
        have h31 : Nat.gcd a 31 = 1 := by
          have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
                 a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact h31
      have hdvd : 31 ∣ a * x := Nat.dvd_of_mod_eq_zero h0
      exact hndvd x hx (hcop.symm.dvd_of_dvd_mul_left hdvd)
    omega

/-- Unnormalized prefix increment of the Allikvere Flag Bound
    `B(n, r) = (2r / (n(n - r)))^2`:
    `c(n, r) = 4 * cDelta(n, r) / (n^2 * (n - r)^2 * (n - r + 1)^2)`. -/
def cDelta (n r : Nat) : Nat :=
  r * r * (n - r + 1) * (n - r + 1) - (r - 1) * (r - 1) * (n - r) * (n - r)

/-- Exact cross-multiplied test for `c(n, r + 1) / c(n, r) > 4 / 3`
    (the strict Korkine-Zolotarev Flag Bound ratio condition). -/
def kzGt43 (n r : Nat) : Bool :=
  decide (3 * cDelta n (r + 1) * (n - r + 1) * (n - r + 1) >
          4 * cDelta n r * (n - r - 1) * (n - r - 1))

/-- Exact cross-multiplied test for `c(n, r + 1) / c(n, r) >= num / den`. -/
def kzGeRatio (n r num den : Nat) : Bool :=
  decide (den * cDelta n (r + 1) * (n - r + 1) * (n - r + 1) ≥
          num * cDelta n r * (n - r - 1) * (n - r - 1))

def checkKzRange (n : Nat) : Bool :=
  (List.range (n - 3)).all (fun i => kzGt43 n (i + 1))

/-- At `n = 16` (`k = 15`, first open arXiv case), EVERY Flag Bound prefix
    increment ratio `c(16, r + 1) / c(16, r)` for `1 <= r <= 13` is strictly
    greater than `4 / 3`. -/
theorem kz16_all_gt_4_3 : checkKzRange 16 = true := by decide

/-- At `n = 16` (`k = 15`), the exact global minimum of `c(16, r + 1) / c(16, r)`
    over `1 <= r <= 13` is `3751 / 2349` (`~1.59685 > 4/3`), attained at `r = 6`. -/
theorem kz16_min_ratio_ge :
    (List.range 13).all (fun i => kzGeRatio 16 (i + 1) 3751 2349) = true := by decide

theorem kz16_min_ratio_attained_at_6 :
    2349 * cDelta 16 7 * 11 * 11 = 3751 * cDelta 16 6 * 9 * 9 := by decide

/-- The Korkine-Zolotarev Flag Bound ratio condition `c(n, r + 1) / c(n, r) > 4 / 3`
    holds for ALL `k` in `{4, ..., 25}` (i.e. ALL `n` in `{5, ..., 26}`). -/
theorem kz_all_k_4_to_25_gt_4_3 :
    (List.range 22).all (fun j => checkKzRange (j + 5)) = true := by decide

/-- Sharp cutoff: at `k = 26` (`n = 27`), the ratio at `r = 10` equals
    `3123 / 2368` (`~1.31883`), which strictly FAILS `> 4 / 3`. -/
theorem kz26_ratio_exact_at_10 :
    2368 * cDelta 27 11 * 18 * 18 = 3123 * cDelta 27 10 * 16 * 16 := by decide

theorem kz26_fails_4_3 : kzGt43 27 10 = false := by decide

/-- Few-exception shift-lemma parameter check for `n = 16` (`k = 15`):
    `m_d = ceil(2d / 16)` and `max_e = floor((d - 1) / m_d)`. -/
def ceilDiv16 (x : Nat) : Nat := (x + 15) / 16

theorem lrc16_few_exception_params :
    (let m := fun d => ceilDiv16 (2 * d)
     let maxE := fun d => (d - 1) / m d
     maxE 2 = 1 ∧ maxE 3 = 2 ∧ maxE 5 = 4 ∧ maxE 7 = 6 ∧
     maxE 11 = 5 ∧ maxE 13 = 6) := by decide

end LRC15Obstruction
