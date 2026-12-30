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

/-- Choose the representative in `[0,q)` of the inverse given by Bézout. -/
theorem unit_inverse_mod {r q : Nat} (hq : 1 < q) (hu : Nat.Coprime r q) :
    ∃ a < q, (r * a) % q = 1 := by
  let b := (Nat.extendedGcd r q).coeffA
  have hb := Int.emod_nonneg b (show (q : Int) ≠ 0 by omega)
  have hlt := Int.emod_lt_of_pos b (show (0 : Int) < q by omega)
  refine ⟨(b % q).toNat, by omega, ?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg hb, Int.mul_emod,
      Int.emod_emod, ← Int.mul_emod]
  have he := Nat.extendedGcd_bezout r q
  rw [hu.gcd_eq_one] at he
  rw [← Int.add_mul_emod_self_left _ _ (Nat.extendedGcd r q).coeffB, ← he]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- For any denominator `2 ≤ q ≤ 2*n` with no multiple in `v`, every folded
    unit residue must occur among the speeds. Try the time `r⁻¹ / q`:
    only the classes `0`, `r`, and `-r` could block it. -/
theorem lrc_forced_folded_unit {n q r : Nat} {v : List Nat}
    (hno : ¬ HasWitness n v) (hq : q ≤ 2 * n) (hndvd : ∀ x ∈ v, ¬ q ∣ x)
    (hr : 1 ≤ r) (hhalf : 2 * r ≤ q) (hu : Nat.Coprime r q) :
    ∃ x ∈ v, distMod q x = r := by
  obtain ⟨a, ha, hinv⟩ := unit_inverse_mod (by omega) hu
  apply Classical.byContradiction
  intro hmiss
  apply hno
  refine ⟨q, a, by omega, ha, ?_⟩
  intro x hx
  have hmul : (r * ((a * x) % q)) % q = x % q := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, hinv, Nat.one_mul]
  have hne : distMod q x ≠ r := fun he => hmiss ⟨x, hx, he⟩
  simp only [distMod, Nat.min_def] at hne
  have hzero : (a * x) % q ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero, Nat.zero_mod] at hmul
    exact hndvd x hx (Nat.dvd_of_mod_eq_zero hmul.symm)
  have hone : (a * x) % q ≠ 1 := by
    intro h
    rw [h, Nat.mul_one, Nat.mod_eq_of_lt (show r < q by omega)] at hmul
    split at hne <;> omega
  have hneg : (a * x) % q ≠ q - 1 := by
    intro h
    have he : x % q = q - r := by
      rw [← hmul, Nat.mod_eq_sub_iff hr (by omega), ← Nat.mul_succ,
          show ((a * x) % q).succ = q by omega]
      exact Nat.dvd_mul_left q r
    split at hne <;> omega
  have hdist : 2 ≤ distMod q (a * x) := by
    have hlt := Nat.mod_lt (a * x) (show 0 < q by omega)
    simp only [distMod, Nat.min_def]
    split <;> omega
  rw [Nat.mul_comm] at hq
  exact Nat.le_trans hq (Nat.mul_le_mul_left n hdist)

/-- A list covering a duplicate-free list of equal length is a permutation. -/
theorem perm_of_nodup_cover {u w : List Nat} (hn : u.Nodup) (hs : u ⊆ w)
    (hl : u.length = w.length) : w.Perm u := by
  apply List.Perm.symm
  induction u generalizing w with
  | nil =>
    exact List.nil_perm.mpr (List.eq_nil_of_length_eq_zero hl.symm)
  | cons a t ih =>
    have ha : a ∈ w := hs List.mem_cons_self
    rw [List.nodup_cons] at hn
    refine List.cons_perm_iff_perm_erase.mpr ⟨ha, ih hn.2 ?_ ?_⟩
    · intro x hx
      have hxa : x ≠ a := fun e => hn.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hs (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem ha, ← hl, List.length_cons]
      omega

/-- Without a multiple of 31, the 15 folded speeds are exactly 1 through 15,
    each occurring once. No distinctness assumption on the input is needed. -/
theorem lrc16_p31_folded_perm {v : List Nat} (hno : ¬ HasWitness 16 v)
    (hndvd : ∀ x ∈ v, ¬ 31 ∣ x) (hlen : v.length = 15) :
    (v.map (distMod 31)).Perm (List.range' 1 15) := by
  apply perm_of_nodup_cover (List.nodup_range' 1) _ (by simp [hlen])
  intro r hr
  have hcop : (List.range' 1 15).all (fun i => decide (Nat.Coprime i 31)) = true := by
    decide
  have hu := of_decide_eq_true (List.all_eq_true.mp hcop r hr)
  rw [List.mem_range'_1] at hr
  exact List.mem_map.mpr (lrc_forced_folded_unit hno (by decide) hndvd hr.1 (by omega) hu)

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

namespace Certificate

/-- A set of speeds that every witness-free list in [1,M] must hit.
    Internally bit x denotes speed x. -/
structure Block (M : Nat) where
  bits : Nat
  hit : ∀ v : List Nat, (∀ x ∈ v, 1 ≤ x ∧ x ≤ M) → ¬ HasWitness 16 v →
    ∃ x ∈ v, bits.testBit x = true

/-- Check one rational time and its entire forbidden set by kernel reduction.
    C++ numbers bits from speed 1, so shift once before indexing by speed. -/
def block (M a q mask : Nat) (ok : (decide (a < q) &&
    (List.range M).all (fun i => (2 * mask).testBit (i+1) ==
      decide (16 * distMod q (a * (i+1)) < q))) = true) : Block M where
  bits := 2 * mask
  hit := by
    intro v hv hno
    apply Classical.byContradiction
    intro h
    obtain ⟨ha, hall⟩ := (Bool.and_eq_true _ _).mp ok
    have hlt := of_decide_eq_true ha
    apply hno
    refine ⟨q, a, by omega, hlt, ?_⟩
    intro x hx
    obtain ⟨h1, hM⟩ := hv x hx
    cases x with
    | zero => omega
    | succ i =>
      have hi := List.all_eq_true.mp hall i (List.mem_range.mpr (by omega))
      apply Nat.le_of_not_gt
      intro hbad
      apply h
      exact ⟨_, hx, (beq_iff_eq.mp hi).trans (decide_eq_true hbad)⟩

/-- The remaining speeds must meet every block missed so far. -/
def Needs (M s : Nat) (v : List Nat) : Prop :=
  ∀ f : Block M, (∀ i, s.testBit i = true → f.bits.testBit i = false) →
    ∃ x ∈ v, f.bits.testBit x = true

/-- Erasing one speed is safe once its bit is included in the used mask. -/
theorem consume {M s x b : Nat} {v : List Nat} (h : Needs M s v)
    (hb : b.testBit x = true) : Needs M (s ||| b) (v.erase x) := by
  intro f hf
  obtain ⟨y, hy, hfy⟩ := h f (fun i hi => hf i (by simp [hi]))
  have hne : y ≠ x := by
    intro he
    subst y
    have := hf x (by simp [hb])
    simp [hfy] at this
  exact ⟨y, (List.mem_erase_of_ne hne).mpr hy, hfy⟩

/-- At a leaf, take pairwise disjoint blocks after stripping excluded bits.
    A block with no available bits may be repeated. -/
def pack {M : Nat} (s e : Nat) : List (Block M) → Bool
  | [] => true
  | f :: fs =>
    let b := f.bits ^^^ (f.bits &&& e)
    (s &&& f.bits == 0) && pack (s ||| b) e fs

/-- No list of at most k remaining speeds avoids e and still hits
    every block disjoint from the used speeds s. -/
def Closed (M k s e : Nat) : Prop :=
  ∀ v : List Nat, v.length ≤ k → Needs M s v → (∀ i ∈ v, e.testBit i = false) → False

/-- Each disjoint block consumes a separate entry, even with duplicates. -/
theorem leaf {M k s e : Nat} (fs : List (Block M))
    (ok : (decide (k < fs.length) && pack s e fs) = true) : Closed M k s e := by
  intro v hv hn he
  obtain ⟨hl, hp⟩ := (Bool.and_eq_true _ _).mp ok
  have hlen := Nat.lt_of_le_of_lt hv (of_decide_eq_true hl)
  clear hv hl ok
  induction fs generalizing s v with
  | nil => simp at hlen
  | cons f fs ih =>
    simp only [pack, Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨x, hx, hfx⟩ := hn f (by
      intro i hi
      have hh := congrArg (fun m : Nat => m.testBit i) hp.1
      simpa [hi] using hh)
    have hb : (f.bits ^^^ (f.bits &&& e)).testBit x = true := by simp [hfx, he x hx]
    have hpos := List.length_pos_of_mem hx
    refine ih (v.erase x) (consume hn hb) ?_ hp.2 ?_
    · exact fun i hi => he i (List.mem_of_mem_erase hi)
    · rw [List.length_erase_of_mem hx]
      simp only [List.length_cons] at hlen
      omega

/-- Partition according to whether speed x occurs in the remaining list. -/
theorem split {M k s e : Nat} (x : Nat)
    (yes : Closed M (k-1) (s ||| 2^x) e) (no : Closed M k s (e ||| 2^x)) :
    Closed M k s e := by
  intro v hv hn he
  by_cases hx : x ∈ v
  · exact yes (v.erase x) (by rw [List.length_erase_of_mem hx]; omega)
      (consume hn Nat.testBit_two_pow_self) (fun i hi => he i (List.mem_of_mem_erase hi))
  · refine no v hv hn ?_
    intro i hi
    have hne : x ≠ i := fun h => hx (h ▸ hi)
    simp [he i hi, hne]

/-- At the root, a witness-free list would have to hit every block. -/
theorem sound {M k : Nat} (cert : Closed M k 0 0) {v : List Nat}
    (hl : v.length ≤ k) (hv : ∀ x ∈ v, 1 ≤ x ∧ x ≤ M) : HasWitness 16 v := by
  apply Classical.byContradiction
  intro hno
  exact cert v hl (fun f _ => f.hit v hv hno) (fun _ _ => Nat.zero_testBit _)

end Certificate

/- Regenerate this namespace with ./lrc15_forced_search 50 --lean.
   Every mask and leaf carries an equality proof checked by the kernel. -/
namespace Certificate.Bound50
private def f1 := block 50 12 61 35184372105744 rfl
private def f2 := block 50 3 64 6597072912385 rfl
private def f3 := block 50 4 47 70385936631808 rfl
private def f4 := block 50 11 45 300235393859720 rfl
private def f5 := block 50 23 64 563224848114688 rfl
private def f6 := block 50 65 432 554051309632 rfl
private def f7 := block 50 25 53 42950000642 rfl
private def f8 := block 50 20 61 292 rfl
private def f9 := block 50 25 62 70368744194576 rfl
private def f10 := block 50 1 12 140771856484352 rfl
private def f11 := block 50 21 44 46179493609474 rfl
private def f12 := block 50 3 52 25770000385 rfl
private def f13 := block 50 22 59 4415234801792 rfl
private def f14 := block 50 1 11 8800390087680 rfl
private def f15 := block 50 7 48 141845589925952 rfl
private def f16 := block 50 16 61 2336466665480 rfl
private def f17 := block 50 26 55 171799019522 rfl
private def f18 := block 50 5 63 563087409158144 rfl
private def f19 := block 50 81 400 541200 rfl
private def f20 := block 50 3 56 206158823425 rfl
private def f21 := block 50 16 43 4415293522048 rfl
private def f22 := block 50 14 59 2336463323144 rfl
private def f23 := block 50 241 464 562950041501698 rfl
private def f24 := block 50 4 27 70377401745472 rfl
private def f25 := block 50 2 27 1649334562816 rfl
private def f26 := block 50 25 63 140737488372240 rfl
private def f27 := block 50 81 480 8521760 rfl
private def f28 := block 50 1 54 7 rfl
private def f29 := block 50 7 64 35253158805760 rfl
private def f30 := block 50 3 55 103079608321 rfl
private def f31 := block 50 1 9 17626613022976 rfl
private def f32 := block 50 17 60 35459251052608 rfl
private def f33 := block 50 11 47 70377871052800 rfl
private def f34 := block 50 385 496 282059159503104 rfl
private def f35 := block 50 23 63 1104345564160 rfl
private def f36 := block 50 16 47 643214302248996 rfl
private def f37 := block 50 19 43 4406653354240 rfl
private def f38 := block 50 257 592 35184913186880 rfl
private def f39 := block 50 16 63 2184 rfl
private def f40 := block 50 3 62 3298536456193 rfl
private def f41 := block 50 561 576 1030792151043 rfl
private def f42 := block 50 11 46 600333366591496 rfl
private def f43 := block 50 19 44 8865349378112 rfl
private def f44 := block 50 22 63 4947807043588 rfl
private def f45 := block 50 8 27 8864879673856 rfl
private def f46 := block 50 28 57 42 rfl
private def f47 := block 50 11 58 2267743813648 rfl
private def f48 := block 50 625 720 137980035200 rfl
private def f49 := block 50 13 60 35253095768320 rfl
private def f50 := block 50 13 30 69260542016 rfl
private def f51 := block 50 417 464 282300147827200 rfl
private def f52 := block 50 7 30 74767327629312 rfl
private def f53 := block 50 4 45 17600782271488 rfl
private def f54 := block 50 81 384 141734191120 rfl
private def f55 := block 50 7 62 8813340131584 rfl
private def f56 := block 50 1 15 17592722931712 rfl
private def f57 := block 50 15 41 1100050859008 rfl
private def f58 := block 50 5 41 282578800115840 rfl
private def f59 := block 50 17 59 17729626054720 rfl
private def f60 := block 50 1 10 563500246630912 rfl
private def f61 := block 50 1 43 34084860461059 rfl
private def f62 := block 50 25 64 36283888042000 rfl
private def f63 := block 50 27 61 4406703685888 rfl
private def f64 := block 50 9 46 36318243455504 rfl
private def f65 := block 50 8 63 70643630506112 rfl
private def f66 := block 50 20 57 618475880452 rfl
private def f67 := block 50 161 560 135274560 rfl
private def f68 := block 50 23 62 4415293751424 rfl
private def f69 := block 50 5 46 35253225914624 rfl
private def f70 := block 50 11 30 282575025472512 rfl
private def f71 := block 50 209 656 79164856336388 rfl
private def f72 := block 50 17 288 562962838421505 rfl
private def f73 := block 50 11 60 281616779838464 rfl
private def f74 := block 50 10 63 8933549015072 rfl
private def f75 := block 50 17 54 154619117572 rfl
private def f76 := block 50 3 58 412317646849 rfl
private def f77 := block 50 13 62 4535494115344 rfl
private def f78 := block 50 8 45 17600910263296 rfl
private def f79 := block 50 13 64 281474976727568 rfl
private def f80 := block 50 337 496 562950106513412 rfl
private def f81 := block 50 5 47 70506317611264 rfl
private def f82 := block 50 3 61 1649269014529 rfl
private def f83 := block 50 2 47 246290617204737 rfl
private def f84 := block 50 25 61 9070973091856 rfl
private def f85 := block 50 49 560 35192966220800 rfl
private def f86 := block 50 18 59 316693712736768 rfl
private def f87 := block 50 10 27 35201619329152 rfl
private def f88 := block 50 3 28 70437598134528 rfl
private def f89 := block 50 401 576 35188671255040 rfl
private def f90 := block 50 11 61 563229262611456 rfl
private def f91 := block 50 11 28 4433379344 rfl
private def f92 := block 50 7 47 70918567624768 rfl
private def f93 := block 50 177 464 2207614242944 rfl
private def f94 := block 50 1 14 2199157481472 rfl
private def f95 := block 50 9 61 1108169195584 rfl
private def f96 := block 50 10 61 285873023354912 rfl
private def f97 := block 50 19 48 145272973820432 rfl
private def f98 := block 50 7 39 563224967709696 rfl
private def f99 := block 50 29 61 2748780380162 rfl
private def f100 := block 50 19 54 77310001156 rfl
private def f101 := block 50 23 56 283470004240 rfl
private def f102 := block 50 13 44 8804750131712 rfl
private def f103 := block 50 17 58 1108110016576 rfl
private def f104 := block 50 113 496 8813274992896 rfl
private def f105 := block 50 5 28 17867198235648 rfl
private def f106 := block 50 23 48 738871834836994 rfl
private def f107 := block 50 449 608 37383466909704 rfl
private def f108 := block 50 321 528 35184510631952 rfl
private def f109 := block 50 8 61 35321815253120 rfl
private def f110 := block 50 10 57 558350008352 rfl
private def f111 := block 50 13 43 4402346197504 rfl
private def f112 := block 50 15 46 321607151124516 rfl
private def f113 := block 50 161 464 316659387072516 rfl
private def f114 := block 50 9 64 567348000989248 rfl
private def f115 := block 50 49 624 137489291264 rfl
private def f116 := block 50 23 61 17660913942656 rfl
private def f117 := block 50 5 44 8813306577152 rfl
private def f118 := block 50 17 432 562950012141569 rfl
private def f119 := block 50 13 48 140806243484672 rfl
private def f120 := block 50 18 47 70377368719360 rfl
private def f121 := block 50 417 640 39582456872964 rfl
private def f122 := block 50 25 59 554084597824 rfl
private def f123 := block 50 19 47 72636486910480 rfl
private def f124 := block 50 19 41 1099679420416 rfl
private def f125 := block 50 7 59 2207630033024 rfl
private def f126 := block 50 3 26 4415260000512 rfl
private def f127 := block 50 11 26 17596514828352 rfl
private def f128 := block 50 23 59 1133875691536 rfl
private def f129 := block 50 9 47 72567802036240 rfl
private def f130 := block 50 1 26 117440513 rfl
private def f131 := block 50 129 496 598134397075464 rfl
private def f132 := block 50 3 40 549856489472 rfl
private def f133 := block 50 1 27 234881025 rfl
private def f134 := block 50 113 512 564083892027648 rfl
private def f135 := block 50 1 13 274911465472 rfl
private def f136 := block 50 17 63 140806241403904 rfl
private def f137 := block 50 9 44 290554537574928 rfl
private def f138 := block 50 10 59 71468255938592 rfl
private def f139 := block 50 241 496 365072220170 rfl
private def f140 := block 50 3 53 51539804161 rfl
private def f141 := block 50 20 47 70922794967104 rfl
private def f142 := block 50 7 26 1168264676352 rfl
private def f143 := block 50 12 47 75041668595848 rfl
private def f144 := block 50 5 43 4406670065920 rfl
private def f145 := block 50 20 63 9895607009284 rfl
private def f146 := block 50 27 62 35459254222912 rfl
private def f147 := block 50 3 59 824634507265 rfl
private def f148 := block 50 28 59 687196078082 rfl
private def f149 := block 50 17 46 35321878413440 rfl
private def f150 := block 50 19 45 17729658814528 rfl
private def f151 := block 50 7 57 282578791727232 rfl
private def f152 := block 50 97 368 146029166600 rfl
private def f153 := block 50 7 61 8813306511616 rfl
private def f154 := block 50 23 47 373833953443850 rfl
private def f155 := block 50 11 41 1100082070528 rfl
private def f156 := block 50 19 60 1236952940548 rfl
private def f157 := block 50 241 672 275028911104 rfl
private def f158 := block 50 5 27 4535552607232 rfl
private def f159 := block 50 14 47 70437531288064 rfl
private def f160 := block 50 8 29 70918768559104 rfl
private def f161 := block 50 6 43 567382628114496 rfl
private def f162 := block 50 13 29 281612684624128 rfl
private def f163 := block 50 113 544 140737765441552 rfl
private def f164 := block 50 577 592 2061584302083 rfl
private def f165 := block 50 13 47 70403372483584 rfl
private def f166 := block 50 13 42 2199325282304 rfl
private def f167 := block 50 497 560 8830520000768 rfl
private def f168 := block 50 337 624 563018714846208 rfl
private def f169 := block 50 5 48 140875196006912 rfl
private def f170 := block 50 19 46 35193230526464 rfl
private def f171 := block 50 6 29 8866758672 rfl
private def f172 := block 50 3 29 141012634960384 rfl
private def f173 := block 50 25 58 8864813555776 rfl
private def f174 := block 50 97 560 35184644784160 rfl
private def f175 := block 50 11 29 563018942382208 rfl
private def f176 := block 50 5 29 17452498976 rfl
private def f177 := block 50 9 62 141837001039936 rfl
private def f178 := block 50 4 39 281750123840000 rfl
private def f179 := block 50 17 62 554321314816 rfl
private def f180 := block 50 21 47 70506451697920 rfl
private def f181 := block 50 12 29 36284152219648 rfl
private def f182 := block 50 11 40 550026478592 rfl
private def f183 := block 50 3 44 8796898353152 rfl
private def f184 := block 50 9 29 19791477772288 rfl
private def f185 := block 50 4 29 34630271040 rfl
private def f186 := block 50 9 26 281475282894852 rfl
private def f187 := block 50 2 29 13194407993344 rfl
private def f188 := block 50 7 29 4580179976 rfl
private def f189 := block 50 13 27 352321538 rfl
private def f190 := block 50 3 43 4398449188864 rfl
private def f191 := block 50 1 28 469762049 rfl
private def f192 := block 50 241 544 4432473489664 rfl
private def f193 := block 50 401 528 562950239682568 rfl
private def f194 := block 50 1 29 939524097 rfl
private def f195 := block 50 20 43 4398717620224 rfl
private def f196 := block 50 6 59 281750660448768 rfl
private def f197 := block 50 10 43 4398617006080 rfl
private def f198 := block 50 497 576 8796363571264 rfl
private def f199 := block 50 17 45 17661173989504 rfl
private def f200 := block 50 305 640 10995121782786 rfl
private def f201 := block 50 257 688 551911719040 rfl
private def f202 := block 50 3 32 4400195044352 rfl
private def f203 := block 50 9 32 277042167872 rfl
private def f204 := block 50 13 55 146030002184 rfl
private def f205 := block 50 10 47 70373173633024 rfl
private def f206 := block 50 337 400 139586703392 rfl
private def f207 := block 50 417 608 19327647748 rfl
private def f208 := block 50 545 672 70868041744 rfl
private def f209 := block 50 21 46 35201562444800 rfl
private def f210 := block 50 5 32 17594333794304 rfl
private def f211 := block 50 7 25 567350164324416 rfl
private def f212 := block 50 433 624 281509374202368 rfl
private def f213 := block 50 129 592 35186523775232 rfl
private def f214 := block 50 15 32 351845868453888 rfl
private def f215 := block 50 321 736 277029617728 rfl
private def f216 := block 50 513 528 128849018883 rfl
private def f217 := block 50 8 47 71485435676704 rfl
private def f218 := block 50 7 32 1101663305984 rfl
private def f219 := block 50 11 27 281477193400336 rfl
private def f220 := block 50 3 41 1099712966656 rfl
private def f221 := block 50 449 496 2201171789312 rfl
private def f222 := block 50 305 464 1256277934116 rfl
private def f223 := block 50 8 43 4400261137408 rfl
private def f224 := block 50 19 63 4402878874112 rfl
private def f225 := block 50 209 560 4400202416256 rfl
private def f226 := block 50 7 38 281612484903936 rfl
private def f227 := block 50 13 32 70934069264 rfl
private def f228 := block 50 545 624 70370900082816 rfl
private def f229 := block 50 19 64 70437530829312 rfl
private def f230 := block 50 161 496 5025111736356 rfl
private def f231 := block 50 13 46 35461397487680 rfl
private def f232 := block 50 5 62 844493666392064 rfl
private def f233 := block 50 5 61 281578081093632 rfl
private def f234 := block 50 641 672 13194146873345 rfl
private def f235 := block 50 529 544 257698037763 rfl
private def f236 := block 50 13 59 564051679772928 rfl
private def f237 := block 50 1 16 140739635871744 rfl
private def f238 := block 50 145 672 68857897216 rfl
private def f239 := block 50 11 63 35734132162592 rfl
private def f240 := block 50 7 46 35188701138944 rfl
private def f241 := block 50 15 47 642114809495556 rfl
private def f242 := block 50 1 48 1090715534753795 rfl
private def f243 := block 50 113 464 18764712116360 rfl
private def f244 := block 50 8 59 8864814612544 rfl
private def f245 := block 50 11 48 140754703880192 rfl
private def f246 := block 50 7 58 564053776859264 rfl
private def f247 := block 50 705 736 211106261893121 rfl
private def f248 := block 50 369 592 17594341949568 rfl
private def f249 := block 50 17 41 1099788519424 rfl
private def f250 := block 50 14 45 17594602000384 rfl
private def f251 := block 50 337 544 565149246165120 rfl
private def f252 := block 50 305 384 9079829299728 rfl
private def f253 := block 50 11 32 19595788292 rfl
private def f254 := block 50 10 29 2449473540 rfl
private def f255 := block 50 273 560 5841155522570 rfl
private def f256 := block 50 17 47 70403122791424 rfl
private def f257 := block 50 12 31 290272143609856 rfl
private def f258 := block 50 6 31 35467034640 rfl
private def f259 := block 50 3 31 1100586418688 rfl
private def f260 := block 50 6 47 70644695859328 rfl
private def f261 := block 50 17 48 140747152105472 rfl
private def f262 := block 50 9 31 138521083968 rfl
private def f263 := block 50 14 31 2200097522688 rfl
private def f264 := block 50 7 31 550831653120 rfl
private def f265 := block 50 8 31 18320719880 rfl
private def f266 := block 50 13 31 567349073938432 rfl
private def f267 := block 50 5 31 69809995808 rfl
private def f268 := block 50 4 31 275955843200 rfl
private def f269 := block 50 3 46 35185982750720 rfl
private def f270 := block 50 16 45 17593394077696 rfl
private def f271 := block 50 209 464 550830081280 rfl
private def f272 := block 50 10 31 9797894148 rfl
private def f273 := block 50 9 28 1224736772 rfl
private def f274 := block 50 225 464 91268055050 rfl
private def f275 := block 50 7 27 562951098466312 rfl
private def f276 := block 50 18 43 4399128905728 rfl
private def f277 := block 50 17 44 8797200453632 rfl
private def f278 := block 50 2 31 105554190057472 rfl
private def f279 := block 50 6 61 1101122765312 rfl
private def f280 := block 50 177 608 140738570551360 rfl
private def f281 := block 50 3 25 565153288487040 rfl
private def f282 := block 50 545 560 515396075523 rfl
private def f283 := block 50 1 32 7516192769 rfl
private def f284 := block 50 11 31 158330748215296 rfl
private def f285 := block 50 3 47 70371965452288 rfl
private def f286 := block 50 1 31 3758096385 rfl
private def f287 := block 50 22 47 70371428614144 rfl
private def f288 := block 50 5 26 70369852522512 rfl
private def f289 := block 50 29 64 2204394062848 rfl
private def f290 := block 50 7 43 285942816442400 rfl
private def f291 := block 50 13 45 17730698747968 rfl
private def f292 := block 50 529 608 35185450041472 rfl
private def f293 := block 50 1 30 1879048193 rfl
private def f294 := block 50 15 31 5637144578 rfl
private def f295 := block 50 14 29 1409286146 rfl
private def f296 := block 50 145 368 4539914650128 rfl

theorem root : Closed 50 15 0 0 :=
  split 31
    (split 32
      (split 29
        (split 26
          (split 28
            (split 30
              (split 27
                (split 38
                  (leaf [f1, f2, f3, f4, f5, f6, f7, f8] rfl)
                  (split 19
                    (leaf [f9, f4, f10, f11, f5, f6, f12, f8] rfl)
                    (leaf [f13, f14, f15, f16, f17, f18, f19, f20, f8] rfl)))
                (split 18
                  (leaf [f21, f14, f22, f23, f24, f25, f10, f1, f8] rfl)
                  (split 36
                    (leaf [f26, f27, f21, f14, f22, f28, f24, f25, f29] rfl)
                    (leaf [f14, f21, f23, f30, f22, f10, f24, f25, f1, f31] rfl))))
              (split 45
                (split 37
                  (split 41
                    (leaf [f32, f13, f33, f16, f34, f14, f26, f28] rfl)
                    (leaf [f35, f36, f17, f37, f38, f39, f40, f25, f26] rfl))
                  (split 23
                    (leaf [f35, f21, f41, f8, f42, f33, f43, f10, f19] rfl)
                    (leaf [f44, f45, f3, f35, f30, f46, f47, f48, f49, f50] rfl)))
                (split 37
                  (split 41
                    (leaf [f51, f42, f52, f53, f54, f55, f10, f28, f56] rfl)
                    (leaf [f33, f57, f58, f59, f10, f60, f61, f62, f8, f56] rfl))
                  (split 23
                    (leaf [f35, f51, f43, f42, f21, f20, f8, f33, f10, f56] rfl)
                    (leaf [f4, f14, f23, f44, f33, f47, f20, f10, f49, f56, f50] rfl)))))
            (split 42
              (split 23
                (split 19
                  (leaf [f63, f14, f64, f65, f18, f46, f66, f56, f67] rfl)
                  (split 38
                    (leaf [f68, f69, f10, f46, f70, f19, f71, f72, f67] rfl)
                    (leaf [f73, f74, f75, f17, f76, f69, f56, f77, f39, f67] rfl)))
                (split 33
                  (split 46
                    (leaf [f78, f79, f80, f81, f21, f46, f10, f50, f82] rfl)
                    (leaf [f83, f84, f85, f86, f69, f87, f44, f46, f56, f67] rfl))
                  (leaf [f88, f44, f12, f10, f58, f89, f90, f46, f56, f67, f91] rfl)))
              (split 23
                (split 17
                  (split 43
                    (leaf [f35, f79, f92, f69, f10, f46, f75, f93, f94] rfl)
                    (leaf [f13, f95, f88, f28, f96, f14, f97, f56, f42, f94] rfl))
                  (split 34
                    (leaf [f21, f88, f27, f64, f98, f28, f56, f22, f6, f94] rfl)
                    (leaf [f37, f72, f99, f100, f101, f78, f102, f33, f39, f103, f94] rfl)))
                (split 33
                  (split 46
                    (leaf [f26, f16, f23, f96, f78, f40, f65, f104, f50, f94] rfl)
                    (leaf [f3, f105, f106, f107, f40, f8, f108, f86, f38, f109, f94] rfl))
                  (split 46
                    (leaf [f90, f16, f110, f28, f58, f111, f50, f55, f10, f94, f91] rfl)
                    (leaf [f112, f69, f3, f105, f107, f106, f40, f89, f38, f109, f94, f91] rfl))))))
          (split 39
            (split 27
              (split 30
                (split 28
                  (split 19
                    (leaf [f9, f12, f113, f114, f14, f115, f46, f116] rfl)
                    (leaf [f117, f118, f17, f119, f120, f79, f39, f121, f122] rfl))
                  (split 42
                    (leaf [f1, f104, f20, f10, f58, f78, f44, f67, f46] rfl)
                    (leaf [f123, f124, f10, f117, f2, f113, f46, f125, f122, f94] rfl)))
                (split 45
                  (leaf [f35, f117, f118, f17, f50, f120, f94, f19, f112, f39] rfl)
                  (split 19
                    (leaf [f94, f35, f118, f38, f120, f66, f117, f46, f97, f56] rfl)
                    (leaf [f119, f126, f120, f127, f94, f39, f128, f74, f28, f60, f56] rfl))))
              (split 28
                (leaf [f56, f73, f45, f95, f129, f130, f131, f21, f10, f8, f132] rfl)
                (split 42
                  (leaf [f124, f78, f29, f21, f10, f91, f71, f60, f46, f67, f133] rfl)
                  (leaf [f102, f113, f21, f122, f134, f56, f119, f115, f129, f46, f94, f133] rfl))))
            (split 28
              (split 19
                (split 37
                  (split 25
                    (leaf [f27, f126, f15, f28, f129, f14, f109, f60, f135] rfl)
                    (leaf [f117, f130, f10, f32, f44, f46, f58, f101, f56, f135] rfl))
                  (split 30
                    (split 17
                      (leaf [f32, f44, f136, f137, f130, f138, f116, f139, f135] rfl)
                      (leaf [f106, f22, f8, f140, f116, f101, f45, f141, f142, f135] rfl))
                    (leaf [f56, f51, f143, f35, f43, f23, f47, f8, f12, f10, f135] rfl)))
                (split 38
                  (split 40
                    (split 27
                      (leaf [f144, f3, f30, f127, f5, f79, f145, f46, f135] rfl)
                      (leaf [f56, f14, f130, f146, f68, f10, f129, f100, f46, f135] rfl))
                    (leaf [f87, f144, f147, f122, f46, f145, f56, f47, f10, f5, f135] rfl))
                  (leaf [f16, f148, f74, f149, f144, f75, f57, f150, f54, f20, f10, f135] rfl)))
              (split 27
                (split 42
                  (split 17
                    (leaf [f147, f97, f56, f151, f80, f85, f46, f117, f67, f135] rfl)
                    (split 45
                      (leaf [f119, f91, f60, f28, f152, f153, f96, f65, f67, f135] rfl)
                      (leaf [f76, f116, f154, f110, f153, f80, f64, f56, f67, f135, f105] rfl)))
                  (split 17
                    (leaf [f117, f85, f65, f80, f46, f97, f40, f56, f122, f94, f135] rfl)
                    (split 45
                      (leaf [f153, f113, f2, f10, f46, f125, f123, f155, f122, f94, f135] rfl)
                      (leaf [f153, f2, f113, f46, f10, f125, f123, f127, f56, f94, f135, f105] rfl))))
                (split 42
                  (leaf [f92, f156, f102, f56, f157, f91, f21, f46, f29, f10, f135, f133] rfl)
                  (split 17
                    (split 47
                      (leaf [f56, f91, f158, f99, f80, f95, f117, f39, f94, f135, f133] rfl)
                      (leaf [f122, f159, f56, f158, f80, f129, f46, f117, f10, f94, f135, f133] rfl))
                    (leaf [f56, f98, f122, f45, f113, f125, f129, f46, f126, f10, f94, f135, f133] rfl)))))))
        (split 28
          (split 25
            (split 22
              (split 23
                (split 24
                  (leaf [f160, f161, f56, f135, f102, f162, f47, f28, f39] rfl)
                  (split 34
                    (leaf [f163, f164, f114, f56, f45, f165, f166, f8, f39] rfl)
                    (leaf [f167, f56, f13, f168, f141, f169, f40, f46, f170, f171] rfl)))
                (split 35
                  (leaf [f172, f162, f165, f173, f56, f171, f166, f28, f174, f39] rfl)
                  (leaf [f153, f111, f175, f146, f25, f171, f165, f16, f56, f28, f176] rfl)))
              (split 36
                (split 44
                  (leaf [f177, f171, f178, f179, f56, f166, f176, f28, f39, f180] rfl)
                  (split 33
                    (leaf [f176, f181, f182, f171, f172, f162, f28, f166, f183, f175] rfl)
                    (leaf [f181, f171, f172, f162, f176, f141, f56, f28, f166, f175, f14] rfl)))
                (split 18
                  (leaf [f176, f181, f171, f172, f175, f184, f179, f28, f162, f183, f185] rfl)
                  (split 47
                    (leaf [f182, f171, f156, f140, f111, f166, f46, f175, f31, f183, f185] rfl)
                    (split 38
                      (leaf [f31, f46, f140, f44, f64, f166, f175, f10, f183, f165, f185] rfl)
                      (leaf [f184, f143, f138, f171, f140, f186, f148, f159, f183, f165, f180, f185] rfl))))))
            (split 27
              (leaf [f187, f185, f175, f166, f176, f181, f171, f160, f172, f188, f28, f162] rfl)
              (leaf [f176, f181, f160, f171, f185, f130, f162, f172, f183, f175, f188, f184, f189] rfl)))
          (split 30
            (split 27
              (leaf [f188, f175, f181, f171, f176, f166, f160, f162, f28, f172, f185, f190] rfl)
              (split 25
                (split 42
                  (leaf [f190, f14, f92, f31, f135, f181, f171, f75, f46, f175, f191] rfl)
                  (leaf [f181, f192, f92, f171, f172, f14, f184, f186, f46, f175, f94, f191] rfl))
                (leaf [f79, f10, f80, f74, f29, f135, f92, f21, f188, f94, f78, f189, f191] rfl)))
            (split 45
              (split 23
                (split 42
                  (leaf [f183, f135, f160, f181, f171, f185, f169, f8, f21, f193, f194] rfl)
                  (split 22
                    (leaf [f175, f195, f181, f8, f165, f171, f196, f189, f122, f94, f194] rfl)
                    (leaf [f87, f197, f180, f179, f198, f10, f196, f80, f47, f46, f94, f194] rfl)))
                (split 33
                  (leaf [f57, f108, f10, f102, f135, f176, f44, f50, f48, f193, f94, f194] rfl)
                  (leaf [f35, f102, f44, f88, f94, f38, f188, f176, f48, f10, f135, f91, f194] rfl)))
              (split 42
                (split 23
                  (split 17
                    (leaf [f35, f74, f154, f135, f60, f199, f171, f31, f67, f56, f194] rfl)
                    (leaf [f197, f181, f105, f199, f171, f71, f60, f46, f31, f67, f56, f194] rfl))
                  (leaf [f78, f145, f135, f180, f176, f10, f91, f60, f199, f189, f67, f56, f194] rfl))
                (split 17
                  (split 23
                    (leaf [f196, f179, f36, f69, f171, f150, f184, f39, f189, f56, f94, f194] rfl)
                    (leaf [f184, f60, f50, f91, f85, f31, f143, f186, f200, f176, f56, f94, f194] rfl))
                  (split 34
                    (leaf [f70, f22, f199, f189, f52, f91, f60, f153, f27, f185, f56, f94, f194] rfl)
                    (leaf [f125, f184, f55, f170, f154, f171, f110, f100, f185, f169, f56, f94, f78, f194] rfl))))))))
      (split 29
        (split 48
          (split 27
            (split 23
              (split 19
                (split 39
                  (leaf [f201, f18, f202, f117, f46, f56, f94, f100, f64] rfl)
                  (leaf [f201, f56, f203, f14, f94, f135, f204, f96, f28, f64] rfl))
                (split 45
                  (leaf [f205, f144, f203, f99, f30, f39, f206, f207, f57, f1] rfl)
                  (leaf [f17, f37, f127, f56, f147, f94, f208, f36, f209, f39, f210] rfl)))
              (split 41
                (split 39
                  (leaf [f3, f110, f211, f212, f28, f56, f14, f213, f208, f16] rfl)
                  (split 25
                    (leaf [f214, f60, f14, f94, f215, f216, f135, f8, f77, f39] rfl)
                    (leaf [f214, f37, f135, f39, f74, f209, f28, f60, f208, f94, f203] rfl)))
                (split 30
                  (leaf [f94, f203, f204, f210, f142, f28, f111, f128, f217, f201, f218] rfl)
                  (leaf [f201, f57, f56, f217, f28, f204, f135, f94, f50, f111, f128, f218] rfl))))
            (split 37
              (split 43
                (split 26
                  (leaf [f149, f72, f219, f203, f220, f221, f167, f56, f46, f3] rfl)
                  (split 28
                    (leaf [f135, f92, f130, f7, f222, f213, f219, f56, f221, f39] rfl)
                    (leaf [f92, f102, f219, f135, f155, f94, f31, f23, f207, f39, f133] rfl)))
                (split 21
                  (leaf [f102, f219, f135, f218, f223, f92, f56, f94, f28, f68, f27] rfl)
                  (split 26
                    (leaf [f94, f203, f204, f210, f224, f219, f28, f218, f21, f27, f202] rfl)
                    (split 28
                      (leaf [f99, f222, f192, f84, f111, f120, f56, f130, f114, f39, f202] rfl)
                      (leaf [f121, f122, f56, f102, f192, f46, f219, f94, f115, f225, f202, f133] rfl)))))
              (split 43
                (split 47
                  (leaf [f135, f94, f95, f56, f226, f39, f23, f30, f8, f45, f227] rfl)
                  (leaf [f94, f120, f203, f131, f167, f56, f28, f217, f73, f228, f229, f227] rfl))
                (split 21
                  (split 18
                    (leaf [f230, f218, f17, f14, f56, f133, f231, f159, f232, f225, f227] rfl)
                    (leaf [f192, f12, f211, f135, f224, f94, f109, f154, f145, f27, f223, f227] rfl))
                  (split 17
                    (leaf [f111, f135, f67, f56, f148, f2, f36, f63, f233, f21, f202, f227] rfl)
                    (leaf [f203, f220, f229, f66, f234, f126, f56, f22, f7, f96, f225, f202, f227] rfl))))))
          (split 26
            (split 23
              (split 19
                (split 21
                  (leaf [f235, f33, f14, f236, f26, f203, f94, f112, f39, f237] rfl)
                  (split 43
                    (leaf [f29, f94, f203, f10, f26, f33, f14, f82, f46, f237] rfl)
                    (leaf [f55, f82, f93, f80, f32, f56, f97, f46, f10, f237, f202] rfl)))
                (leaf [f214, f210, f60, f145, f203, f202, f94, f20, f87, f46, f10, f237] rfl))
              (split 41
                (split 46
                  (leaf [f221, f203, f44, f219, f238, f210, f48, f12, f10, f46, f237] rfl)
                  (split 28
                    (leaf [f210, f109, f42, f50, f10, f213, f219, f111, f239, f28, f237] rfl)
                    (leaf [f210, f109, f85, f239, f83, f11, f108, f111, f50, f80, f213, f237] rfl)))
                (split 46
                  (leaf [f14, f82, f94, f210, f214, f50, f23, f128, f222, f39, f237, f218] rfl)
                  (leaf [f83, f106, f89, f95, f94, f202, f62, f156, f56, f239, f39, f237, f218] rfl))))
            (split 39
              (split 27
                (split 37
                  (leaf [f94, f202, f26, f150, f240, f218, f12, f241, f10, f46, f237] rfl)
                  (split 22
                    (leaf [f10, f202, f242, f206, f117, f100, f94, f50, f26, f243, f237] rfl)
                    (split 35
                      (leaf [f94, f244, f224, f118, f62, f17, f120, f39, f8, f237, f119] rfl)
                      (leaf [f56, f241, f122, f218, f94, f46, f12, f97, f10, f237, f245, f119] rfl))))
                (leaf [f130, f94, f92, f245, f236, f202, f10, f46, f149, f56, f102, f227, f237] rfl))
              (split 25
                (split 37
                  (split 28
                    (leaf [f219, f231, f56, f221, f28, f110, f117, f10, f143, f237, f135] rfl)
                    (leaf [f122, f94, f97, f56, f133, f113, f46, f117, f10, f98, f237, f135] rfl))
                  (split 27
                    (split 22
                      (leaf [f127, f62, f94, f153, f136, f143, f10, f28, f60, f237, f135] rfl)
                      (leaf [f117, f214, f231, f2, f10, f91, f46, f156, f60, f237, f135, f119] rfl))
                    (leaf [f24, f112, f218, f45, f139, f56, f94, f119, f20, f10, f237, f135, f227] rfl)))
                (split 27
                  (split 23
                    (leaf [f56, f119, f246, f147, f46, f97, f117, f10, f94, f237, f135, f203] rfl)
                    (split 41
                      (leaf [f94, f119, f56, f113, f97, f117, f7, f247, f39, f237, f135, f203] rfl)
                      (leaf [f156, f110, f128, f106, f247, f39, f56, f111, f157, f237, f135, f218, f203] rfl)))
                  (leaf [f56, f227, f102, f44, f73, f46, f94, f87, f236, f10, f237, f135, f203, f130] rfl))))))
        (split 26
          (split 35
            (split 48
              (split 28
                (leaf [f227, f248, f218, f160, f185, f187, f196, f170, f188, f206, f28] rfl)
                (split 27
                  (leaf [f214, f199, f171, f185, f218, f60, f202, f94, f188, f206, f28] rfl)
                  (leaf [f249, f94, f250, f152, f175, f91, f189, f185, f196, f160, f8, f191] rfl)))
              (split 19
                (split 28
                  (leaf [f15, f251, f227, f162, f182, f188, f56, f10, f174, f28, f237] rfl)
                  (split 27
                    (leaf [f162, f160, f185, f188, f175, f94, f252, f56, f174, f28, f237] rfl)
                    (leaf [f56, f185, f162, f36, f89, f171, f39, f202, f94, f189, f237, f191] rfl)))
                (leaf [f160, f185, f187, f210, f172, f194, f189, f16, f175, f8, f170, f163, f237] rfl)))
            (split 23
              (split 48
                (split 27
                  (leaf [f94, f14, f203, f82, f79, f180, f210, f225, f170, f46, f253] rfl)
                  (leaf [f219, f159, f183, f203, f202, f236, f210, f191, f201, f170, f46, f253] rfl))
                (split 19
                  (split 27
                    (leaf [f170, f94, f203, f160, f175, f104, f97, f56, f46, f237, f253] rfl)
                    (leaf [f25, f203, f45, f191, f202, f10, f219, f180, f56, f46, f237, f253] rfl))
                  (leaf [f40, f88, f169, f203, f179, f183, f68, f163, f170, f210, f46, f237, f253] rfl)))
              (leaf [f94, f218, f12, f227, f185, f202, f196, f188, f109, f210, f237, f3, f176, f253] rfl)))
          (split 39
            (split 48
              (split 27
                (leaf [f160, f185, f187, f194, f175, f210, f162, f171, f188, f181, f176, f254] rfl)
                (leaf [f56, f94, f236, f185, f223, f148, f130, f45, f240, f171, f39, f176, f254] rfl))
              (split 27
                (leaf [f162, f160, f185, f187, f210, f194, f175, f188, f181, f171, f176, f237, f254] rfl)
                (leaf [f56, f149, f92, f102, f227, f245, f10, f130, f236, f202, f94, f46, f237, f254] rfl)))
            (split 25
              (split 48
                (split 23
                  (leaf [f223, f180, f185, f147, f56, f175, f94, f252, f249, f46, f135, f254] rfl)
                  (split 41
                    (leaf [f180, f133, f178, f56, f11, f179, f215, f171, f39, f176, f135, f254] rfl)
                    (leaf [f56, f255, f165, f82, f149, f94, f252, f215, f249, f176, f135, f218, f254] rfl)))
                (split 19
                  (leaf [f94, f185, f202, f164, f159, f56, f117, f171, f174, f39, f237, f135, f254] rfl)
                  (leaf [f170, f218, f165, f219, f76, f122, f56, f175, f94, f46, f237, f135, f172, f254] rfl)))
              (split 27
                (leaf [f178, f237, f164, f175, f56, f171, f188, f94, f256, f117, f174, f135, f203, f254] rfl)
                (leaf [f74, f181, f193, f94, f171, f179, f192, f237, f159, f56, f135, f203, f254, f189, f130] rfl)))))))
    (split 29
      (split 32
        (split 28
          (leaf [f257, f258, f259, f260, f56, f261, f262, f263, f264, f265, f266, f267, f28] rfl)
          (split 42
            (split 25
              (split 34
                (leaf [f268, f269, f88, f270, f14, f262, f265, f258, f28, f96, f259] rfl)
                (leaf [f257, f91, f271, f261, f133, f56, f259, f262, f260, f266, f46, f272] rfl))
              (split 37
                (leaf [f266, f262, f257, f271, f91, f130, f261, f260, f56, f259, f46, f273] rfl)
                (split 23
                  (leaf [f266, f262, f56, f260, f261, f274, f257, f271, f258, f259, f267, f273] rfl)
                  (leaf [f268, f275, f276, f235, f78, f277, f278, f91, f279, f264, f67, f267, f273] rfl))))
            (split 25
              (leaf [f259, f263, f56, f91, f257, f133, f264, f260, f262, f272, f46, f266, f94] rfl)
              (split 37
                (leaf [f263, f260, f130, f266, f280, f91, f257, f264, f56, f259, f46, f94, f273] rfl)
                (split 26
                  (leaf [f278, f263, f259, f281, f264, f50, f257, f265, f282, f276, f94, f267, f273] rfl)
                  (split 27
                    (leaf [f278, f259, f258, f274, f125, f276, f50, f263, f264, f277, f94, f267, f273] rfl)
                    (leaf [f265, f149, f56, f263, f259, f23, f280, f258, f277, f264, f94, f267, f273, f130] rfl)))))))
        (split 30
          (leaf [f266, f267, f257, f262, f258, f283, f284, f272, f264, f263, f259, f265, f268, f285] rfl)
          (split 45
            (split 23
              (split 48
                (split 47
                  (leaf [f227, f153, f51, f35, f269, f262, f93, f266, f273, f46, f286] rfl)
                  (leaf [f277, f227, f266, f228, f272, f264, f231, f259, f263, f287, f46, f286] rfl))
                (split 17
                  (split 41
                    (leaf [f87, f264, f10, f202, f43, f135, f26, f273, f46, f237, f286] rfl)
                    (split 21
                      (leaf [f135, f15, f26, f10, f273, f264, f68, f46, f263, f237, f286] rfl)
                      (leaf [f257, f288, f10, f273, f264, f177, f149, f274, f263, f237, f259, f286] rfl)))
                  (leaf [f227, f264, f263, f135, f280, f261, f259, f266, f273, f287, f46, f237, f286] rfl)))
              (split 41
                (leaf [f237, f50, f276, f60, f287, f268, f258, f257, f273, f213, f289, f46, f286] rfl)
                (leaf [f48, f110, f11, f265, f276, f237, f50, f273, f135, f35, f279, f128, f218, f286] rfl)))
            (split 19
              (split 48
                (split 28
                  (split 23
                    (leaf [f289, f259, f55, f258, f231, f248, f18, f100, f46, f56, f286] rfl)
                    (leaf [f277, f259, f215, f227, f53, f281, f3, f213, f44, f46, f56, f286] rfl))
                  (split 17
                    (leaf [f108, f259, f135, f290, f265, f273, f264, f263, f291, f248, f56, f286] rfl)
                    (split 34
                      (leaf [f31, f84, f263, f259, f52, f273, f46, f50, f248, f56, f270, f286] rfl)
                      (leaf [f96, f33, f153, f279, f248, f23, f204, f101, f56, f270, f78, f272, f286] rfl))))
                (leaf [f257, f258, f279, f202, f264, f284, f265, f268, f272, f267, f262, f237, f56, f286] rfl))
              (split 41
                (split 28
                  (leaf [f265, f266, f51, f267, f289, f7, f288, f213, f262, f237, f56, f210, f286] rfl)
                  (leaf [f102, f263, f205, f268, f266, f46, f273, f264, f258, f262, f237, f56, f210, f286] rfl))
                (leaf [f218, f265, f266, f267, f260, f262, f258, f284, f99, f272, f279, f57, f56, f210, f286] rfl))))))
      (split 27
        (split 33
          (split 30
            (split 32
              (leaf [f170, f262, f172, f190, f258, f257, f176, f264, f28, f263, f193, f199] rfl)
              (split 26
                (leaf [f257, f266, f203, f46, f259, f237, f292, f171, f270, f253, f264, f263] rfl)
                (leaf [f237, f268, f118, f150, f258, f170, f277, f46, f259, f190, f264, f263, f254] rfl)))
            (split 45
              (leaf [f237, f259, f258, f268, f33, f262, f46, f266, f183, f273, f264, f263, f293] rfl)
              (split 32
                (leaf [f266, f262, f284, f259, f258, f257, f273, f264, f263, f46, f199, f56, f293] rfl)
                (split 26
                  (leaf [f270, f185, f171, f172, f11, f160, f267, f162, f253, f39, f250, f56, f293] rfl)
                  (leaf [f202, f203, f94, f237, f171, f39, f17, f277, f176, f264, f279, f56, f254, f293] rfl)))))
          (split 32
            (leaf [f259, f263, f293, f264, f266, f262, f257, f258, f272, f284, f278, f268, f188, f294] rfl)
            (leaf [f56, f268, f262, f237, f205, f170, f257, f264, f253, f258, f259, f263, f188, f294, f283] rfl)))
        (split 28
          (split 32
            (leaf [f266, f267, f257, f262, f258, f264, f263, f278, f259, f293, f265, f268, f284, f295] rfl)
            (leaf [f237, f291, f268, f287, f257, f171, f264, f259, f283, f263, f265, f266, f267, f254, f295] rfl))
          (split 34
            (split 35
              (leaf [f257, f258, f56, f94, f237, f259, f88, f90, f262, f39, f174, f273, f295, f191] rfl)
              (split 32
                (leaf [f257, f258, f169, f176, f249, f273, f260, f264, f263, f56, f67, f265, f295, f191] rfl)
                (split 23
                  (leaf [f267, f249, f237, f56, f87, f264, f135, f296, f263, f67, f265, f253, f295, f191] rfl)
                  (leaf [f237, f56, f276, f229, f277, f91, f268, f264, f263, f67, f176, f265, f253, f295, f191] rfl))))
            (leaf [f264, f257, f56, f258, f205, f262, f268, f237, f170, f265, f263, f259, f267, f272, f295, f191] rfl)))))
end Certificate.Bound50

/-- At most 15 speeds from 1 through 50 always have a rational witness at
    distance at least 1/16. No distinctness or coprimality is required. -/
theorem lrc16_bounded_50 {v : List Nat} (hl : v.length ≤ 15)
    (hv : ∀ x ∈ v, 1 ≤ x ∧ x ≤ 50) : HasWitness 16 v :=
  Certificate.sound Certificate.Bound50.root hl hv

end LRC15Obstruction
