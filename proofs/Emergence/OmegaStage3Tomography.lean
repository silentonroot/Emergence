module

public import Emergence.OmegaBalanceBridge
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Relation
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Project Ω Stage 3 — Structural Tomography, Intrinsic Closure & Recovered `Ω-CW2` Theorems

Machine-checked Lean 4.36 formalization (`Emergence.OmegaStage3Tomography`) of six flagship
results from Project Ω Stage 3 and recovered `Ω-CW2` discoveries:

1. **Section 1 — Recovered `REC-01` (`T12-R1-15` Theorem LAB-1):**
   - `IsPSD4`, `isotropicCHSHMat`, `isotropicCHSHMat_psd_iff`: Proves directly from the `4 × 4`
     real quadratic form `∑ i, ∑ j, v i * M i j * v j` that the `C₄`-isotropic integer CHSH Gram
     matrix with diagonal `k > 0` and correlator `m` is positive semidefinite iff `2 * m ^ 2 ≤ k ^ 2`.
   - `isotropicCHSHSpec_iff_ge3_ne4`, `isotropicCHSHSpec_eq_closure_357`, `isotropicCHSHSpec_gaps`:
     The exact integer quantum-advantage spectrum (`∃ m, 2 * k < 4 * m ∧ IsPSD4 (isotropicCHSHMat k m)`)
     equals `⟨3, 5, 7⟩` (gaps `{1, 2, 4}`).

2. **Section 2 — Recovered `REC-04` (`Krasner Terminal Collapse`) & `REC-05` (`PiBal` Product Blindness):**
   - `krasnerBal` & `krasner_terminal_collapse`: Every zero-divisor-free `BalanceMonoid` admits a
     canonical `KernelFree` `BalHom` into the 2-element Krasner balance monoid `𝕂` (using Stage 1's
     Veto V2 axioms `b1_symm`, `b2_bot_inv`, `b2_reduced`).
   - `piBal`, `piBalProj` & `piBal_universal_assembly`: `piBal ι F` is the categorical product in
     `Bal` (existence and uniqueness of the mediating `BalHom` commuting with projections `piBalProj`),
     assembling any family of local `KernelFree` realizations into a unique global `KernelFree`
     realization (Wall B1 product-closure blindness).

3. **Section 3 — `CW2-D03` (`T03` + `T09`): Exact Codomain & Domain Boundaries of Stage 1 L1:**
   - `DualRat` (`ℚ[ε]/(ε²)` with full `CommRing`, `LinearOrder`, and ordered-ring compatibility
     `add_le_add_left`, `mul_nonneg`, `nonArchimedean`) & `nonArchimedean_abs12_not_ultrametric`:
     Explicit non-Archimedean valuation `v(q) = (1, v₂(q))` satisfying `map_zero`, `pos_of_ne_zero`,
     `map_mul`, `map_add_le`, AND `IsAbs12` while violating `IsUltrametric` at `1 + 1 = 2` —
     proving the Archimedean codomain premise indispensable in `isUltrametric_iff_abs12`.
   - `isUltrametric_iff_abs12_div`: Removes commutativity from Stage 1 L1, holding for EVERY
     `DivisionRing D` via `(Commute.one_right z).add_pow n`.

4. **Section 4 — `CW2-D08` (`T08`) + Stage 3 Discovery: `AddSubmonoid ℕ` Birkhoff Modularity:**
   - `subtractive_implies_mTop`: Subtractive submonoids satisfy Birkhoff modularity from below
     (`MTopModular`) in any `AddCommMonoid`.
   - `natSubmonoid_mTop_iff`: Complete classification of `MTopModular S` in `AddSubmonoid ℕ`
     as `S = ⊥ ∨ (∃ d > 0, S = dℕ) ∨ (∃ d > 0, S = ⟨2d, 3d⟩)`.
   - `mTop_not_implies_mLeft` (`2ℕ`) & `mLeft_not_implies_mTop` (`⟨2, 5⟩`): Strict bidirectional
     separation between `MTopModular` and `MLeftModular` in `AddSubmonoid ℕ`.

5. **Section 5 — `CW2-D01` (`T02`) + Stage 3 Intrinsic Closure Transformation Law `T_cl`:**
   - `ToleranceActionSystem`: Bare relational `(X, σ, τ)` without `=, +, *, ℕ, Multiset`.
   - `tas_spec_add_closed`, `tas_transitive_subtractive` (lifting `ultrametric_no_frobenius_gap`
     below `AddCommGroup`), `tas_boolean_dichotomy_iff_transitive`, and
     `tas_closure_transformation_collapse` (applying `τ ↦ ReflTransGen τ` simultaneously erases
     Frobenius gaps and forces Boolean dichotomy `x ∈ A ∨ x ∈ A^⊥` on every orthoclosed set).

6. **Section 6 — `CW2-D10` (`T11`): Universal All-`m ≥ 3` Non-Monge Theorem (`NMK-013`):**
   - `universal_non_monge_all_m_ge_3`: For all `m ≥ 3` and every permutation `π : Equiv.Perm (Fin m)`,
     `¬ IsMongePerm π`, permanently generalizing `NMK-013` beyond `m = 3`. -/

@[expose] public section
namespace Emergence.OmegaStage3Tomography

open scoped BigOperators
open Emergence.OmegaBalanceBridge

/-! ## Section 1 · Recovered `REC-01` (Theorem LAB-1): Isotropic Integer-PSD CHSH = `⟨3, 5, 7⟩` -/

section IsotropicCHSH

/-- Positive semidefiniteness of a `4 × 4` real matrix via its quadratic form. -/
def IsPSD4 (M : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ v : Fin 4 → ℝ, 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, v i * M i j * v j

/-- The `C₄`-isotropic integer CHSH `4 × 4` correlation Gram matrix with diagonal `k` and
    CHSH correlator `m` (`+m` on `(A₀,B₀), (A₀,B₁), (A₁,B₀)` and `-m` on `(A₁,B₁)`). -/
def isotropicCHSHMat (k m : ℕ) : Fin 4 → Fin 4 → ℝ :=
  fun i j =>
    if i = j then (k : ℝ)
    else if (i = 0 ∧ (j = 2 ∨ j = 3)) ∨ (j = 0 ∧ (i = 2 ∨ i = 3)) ∨
            (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (m : ℝ)
    else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -(m : ℝ)
    else 0

theorem isotropicCHSHMat_quad (k m : ℕ) (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, v i * isotropicCHSHMat k m i j * v j) =
      (k : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
      2 * (m : ℝ) * (v 0 * v 2 + v 0 * v 3 + v 1 * v 2 - v 1 * v 3) := by
  simp only [Fin.sum_univ_four, isotropicCHSHMat]
  norm_num
  ring

/-- Exact `4 × 4` PSD characterization of the `C₄`-isotropic CHSH Gram matrix:
    for `k > 0`, `IsPSD4 (isotropicCHSHMat k m) ↔ 2 * m ^ 2 ≤ k ^ 2` (Tsirelson bound `m ≤ k/√2`). -/
theorem isotropicCHSHMat_psd_iff {k m : ℕ} (hk : 0 < k) :
    IsPSD4 (isotropicCHSHMat k m) ↔ 2 * m ^ 2 ≤ k ^ 2 := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro hpsd
    let v : Fin 4 → ℝ := fun i =>
      if i = 0 then -(m : ℝ) else if i = 1 then -(m : ℝ) else if i = 2 then (k : ℝ) else 0
    have hv := hpsd v
    rw [isotropicCHSHMat_quad] at hv
    have hv0 : v 0 = -(m : ℝ) := by simp [v]
    have hv1 : v 1 = -(m : ℝ) := by simp [v]
    have hv2 : v 2 = (k : ℝ) := by simp [v]
    have hv3 : v 3 = 0 := by simp [v]
    rw [hv0, hv1, hv2, hv3] at hv
    have hR : 2 * ((m : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact_mod_cast hR
  · intro hsq v
    rw [isotropicCHSHMat_quad]
    have hsqR : 2 * ((m : ℝ) ^ 2) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hsq
    have hid : 2 * (k : ℝ) *
        ((k : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
          2 * (m : ℝ) * (v 0 * v 2 + v 0 * v 3 + v 1 * v 2 - v 1 * v 3)) =
        ((k : ℝ) * (v 0 + v 1) + 2 * (m : ℝ) * v 2) ^ 2 +
        ((k : ℝ) * (v 0 - v 1) + 2 * (m : ℝ) * v 3) ^ 2 +
        2 * ((k : ℝ) ^ 2 - 2 * (m : ℝ) ^ 2) * (v 2 ^ 2 + v 3 ^ 2) := by ring
    nlinarith [sq_nonneg ((k : ℝ) * (v 0 + v 1) + 2 * (m : ℝ) * v 2),
               sq_nonneg ((k : ℝ) * (v 0 - v 1) + 2 * (m : ℝ) * v 3),
               sq_nonneg (v 2), sq_nonneg (v 3)]

/-- Quantum-advantage integer spectrum of `C₄`-isotropic integer `PSD₄` CHSH Gram matrices:
    `k > 0` admits an integer correlator `m` whose `4 × 4` Gram matrix `isotropicCHSHMat k m` is
    positive semidefinite and violates the classical Bell bound `4·m > 2·k`. -/
def IsotropicCHSHSpec : Set ℕ :=
  {k : ℕ | 0 < k ∧ ∃ m : ℕ, 2 * k < 4 * m ∧ IsPSD4 (isotropicCHSHMat k m)}

theorem isotropicCHSHSpec_iff_ge3_ne4 (k : ℕ) :
    k ∈ IsotropicCHSHSpec ↔ 3 ≤ k ∧ k ≠ 4 := by
  constructor
  · rintro ⟨hk0, m, hlt, hpsd⟩
    have hsq : 2 * m ^ 2 ≤ k ^ 2 := (isotropicCHSHMat_psd_iff hk0).mp hpsd
    have hge3 : 3 ≤ k := by
      by_contra h
      push Not at h
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · have hm1 : 1 ≤ m := by omega
        nlinarith
      · have hm2 : 2 ≤ m := by omega
        nlinarith
    have hne4 : k ≠ 4 := by
      rintro rfl
      have hm3 : 3 ≤ m := by omega
      nlinarith
    exact ⟨hge3, hne4⟩
  · rintro ⟨hge3, hne4⟩
    have hk0 : 0 < k := by omega
    refine ⟨hk0, ?_⟩
    by_cases hk3 : k = 3
    · subst hk3
      exact ⟨2, by omega, (isotropicCHSHMat_psd_iff hk0).mpr (by norm_num)⟩
    · have hk5 : 5 ≤ k := by omega
      refine ⟨k / 2 + 1, by omega, (isotropicCHSHMat_psd_iff hk0).mpr ?_⟩
      have hdiv : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have hle : 2 * (k / 2 + 1) ≤ k + 2 := by omega
      have hsq2 : (2 * (k / 2 + 1)) ^ 2 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left hle 2
      have hk2 : (k + 2) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      nlinarith

theorem mem_closure_357_iff (k : ℕ) :
    k ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) ↔ k = 0 ∨ (3 ≤ k ∧ k ≠ 4) := by
  have h3 : (3 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  constructor
  · intro hk
    induction hk using AddSubmonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy =>
      rcases ihx with rfl | ⟨hx3, hx4⟩ <;> rcases ihy with rfl | ⟨hy3, hy4⟩ <;> omega
  · rintro (rfl | ⟨hge3, hne4⟩)
    · exact zero_mem _
    · have hstrong : ∀ n : ℕ, 3 ≤ n → n ≠ 4 → n ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn3 hn4
          by_cases h3' : n = 3
          · subst h3'; exact h3
          by_cases h5' : n = 5
          · subst h5'; exact h5
          by_cases h6' : n = 6
          · subst h6'; simpa using add_mem h3 h3
          by_cases h7' : n = 7
          · subst h7'; exact h7
          have hn8 : 8 ≤ n := by omega
          have hsub : n - 3 ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) :=
            ih (n - 3) (by omega) (by omega) (by omega)
          have heq : (n - 3) + 3 = n := by omega
          rw [← heq]
          exact add_mem hsub h3
      exact hstrong k hge3 hne4

/-- **Recovered Theorem LAB-1 (`T12-R1-15`):** The exact quantum-advantage spectrum of isotropic
    integer-$\mathrm{PSD}_4$ CHSH equals the nonzero elements of `⟨3, 5, 7⟩` (gaps `{1, 2, 4}`). -/
theorem isotropicCHSHSpec_eq_closure_357 (k : ℕ) :
    k ∈ IsotropicCHSHSpec ↔ 0 < k ∧ k ∈ AddSubmonoid.closure ({3, 5, 7} : Set ℕ) := by
  rw [isotropicCHSHSpec_iff_ge3_ne4, mem_closure_357_iff]
  omega

theorem isotropicCHSHSpec_gaps :
    1 ∉ IsotropicCHSHSpec ∧ 2 ∉ IsotropicCHSHSpec ∧ 4 ∉ IsotropicCHSHSpec ∧
    3 ∈ IsotropicCHSHSpec ∧ 5 ∈ IsotropicCHSHSpec ∧ 7 ∈ IsotropicCHSHSpec := by
  simp [isotropicCHSHSpec_iff_ge3_ne4]

end IsotropicCHSH

/-! ## Section 2 · Recovered `REC-04` (`Krasner Terminal Collapse`) & `REC-05` (`PiBal` Product Blindness) -/

section KrasnerAndPiBal

local instance boolAndCM : CommMonoid Bool where
  mul := and
  one := true
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true
  mul_comm := Bool.and_comm

/-- 2-element Krasner hyperfield `𝕂` inside `BalanceMonoid`. -/
def krasnerBal : BalanceMonoid where
  M := Bool
  bot := false
  bot_mul := Bool.false_and
  bowtie L R := (L.count true = 0 ∧ R.count true = 0) ∨ 2 ≤ L.count true + R.count true
  b1_refl L := by
    by_cases h : L.count true = 0
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr (by omega)
  b1_symm L R h := by
    rcases h with ⟨h1, h2⟩ | h2
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (by omega)
  b2_bot := Or.inl ⟨by decide, by decide⟩
  b2_nondeg := by decide
  b2_reduced x h := by
    cases x
    · rfl
    · exact absurd h (by decide)
  b2_bot_inv L R := by simp
  b3_super L₁ R₁ L₂ R₂ h1 h2 := by
    simp only [Multiset.count_add]
    rcases h1 with ⟨a, b⟩ | h1 <;> rcases h2 with ⟨c, d⟩ | h2 <;>
      [exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega);
       exact Or.inr (by omega); exact Or.inr (by omega)]
  b4_scale m L R h := by
    cases m
    · left
      have hz : ∀ S : Multiset Bool, (S.map (false * ·)).count true = 0 := by
        intro S
        induction S using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          have : false * x = false := Bool.false_and x
          simp [this, ih]
      exact ⟨hz L, hz R⟩
    · have hid : (fun x : Bool => true * x) = id := by funext x; exact Bool.true_and x
      simpa [hid] using h

private theorem bowtie_replicate_bot_add (X : BalanceMonoid) (n : ℕ) (L R : Multiset X.M) :
    X.bowtie (Multiset.replicate n X.bot + L) R ↔ X.bowtie L R := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add, X.b2_bot_inv, ih]

private theorem bowtie_filter_ne_bot_left (X : BalanceMonoid) [DecidableEq X.M] (L R : Multiset X.M) :
    X.bowtie L R ↔ X.bowtie (L.filter (· ≠ X.bot)) R := by
  have hsplit : Multiset.filter (· = X.bot) L + Multiset.filter (· ≠ X.bot) L = L :=
    Multiset.filter_add_not (fun x : X.M => x = X.bot) L
  have hrep : Multiset.filter (· = X.bot) L =
      Multiset.replicate (Multiset.filter (· = X.bot) L).card X.bot := by
    refine Multiset.eq_replicate.mpr ⟨rfl, ?_⟩
    intro x hx
    exact (Multiset.mem_filter.mp hx).2
  conv_lhs => rw [← hsplit, hrep]
  exact bowtie_replicate_bot_add X _ _ R

private theorem bowtie_filter_ne_bot (X : BalanceMonoid) [DecidableEq X.M] (L R : Multiset X.M) :
    X.bowtie L R ↔ X.bowtie (L.filter (· ≠ X.bot)) (R.filter (· ≠ X.bot)) := by
  rw [bowtie_filter_ne_bot_left]
  constructor
  · intro h
    exact X.b1_symm _ _ ((bowtie_filter_ne_bot_left X R _).mp (X.b1_symm _ _ h))
  · intro h
    exact X.b1_symm _ _ ((bowtie_filter_ne_bot_left X R _).mpr (X.b1_symm _ _ h))

private theorem count_map_ne_bot (X : BalanceMonoid) [DecidableEq X.M] (S : Multiset X.M) :
    (S.map (fun x => decide (x ≠ X.bot))).count true = (S.filter (· ≠ X.bot)).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = X.bot
    · subst ha
      rw [Multiset.map_cons, Multiset.filter_cons_of_neg s (by simp)]
      simpa using ih
    · rw [Multiset.map_cons, Multiset.filter_cons_of_pos s ha, decide_eq_true ha,
          Multiset.count_cons_self, Multiset.card_cons, ih]

/-- **Recovered `REC-04` (`T12-R1-17` — Krasner Terminal Collapse of Integral `Bal`):**
    Every zero-divisor-free `BalanceMonoid X` admits a canonical `KernelFree` `BalHom` into
    `krasnerBal`, sending `⊥ ↦ false` and every `x ≠ ⊥ ↦ true`. -/
theorem krasner_terminal_collapse (X : BalanceMonoid)
    (hdom : ∀ a b : X.M, a * b = X.bot → a = X.bot ∨ b = X.bot) :
    ∃ f : BalHom X krasnerBal, f.KernelFree := by
  classical
  have h1ne : (1 : X.M) ≠ X.bot := by
    intro h
    have hb := X.b2_bot
    rw [← h] at hb
    exact X.b2_nondeg hb
  refine ⟨
    { toFun := fun x => decide (x ≠ X.bot)
      map_one := by change decide ((1 : X.M) ≠ X.bot) = true; simp [h1ne]
      map_bot := by change decide (X.bot ≠ X.bot) = false; simp
      map_mul := fun x y => by
        change decide (x * y ≠ X.bot) = (decide (x ≠ X.bot) && decide (y ≠ X.bot))
        by_cases hx : x = X.bot
        · subst hx
          have : X.bot * y = X.bot := X.bot_mul y
          simp [this]
        · by_cases hy : y = X.bot
          · subst hy
            have : x * X.bot = X.bot := by rw [mul_comm, X.bot_mul]
            simp [this]
          · have hxy : x * y ≠ X.bot := fun h => (hdom x y h).elim hx hy
            simp [hx, hy, hxy]
      map_bowtie := fun L R h => by
        change ((L.map _).count true = 0 ∧ (R.map _).count true = 0) ∨
          2 ≤ (L.map _).count true + (R.map _).count true
        rw [count_map_ne_bot, count_map_ne_bot]
        have hf := (bowtie_filter_ne_bot X L R).mp h
        set L' := L.filter (· ≠ X.bot)
        set R' := R.filter (· ≠ X.bot)
        by_cases h0 : L'.card = 0 ∧ R'.card = 0
        · exact Or.inl h0
        · right
          by_contra hlt
          have hsum1 : L'.card + R'.card = 1 := by omega
          by_cases hL1 : L'.card = 1
          · have hR0 : R' = 0 := Multiset.card_eq_zero.mp (by omega)
            obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hL1
            rw [ha, hR0] at hf
            have ha_bot : a = X.bot := X.b2_reduced a hf
            have ha_mem : a ∈ L' := by rw [ha]; simp
            exact (Multiset.mem_filter.mp ha_mem).2 ha_bot
          · have hR1 : R'.card = 1 := by omega
            have hL0 : L' = 0 := Multiset.card_eq_zero.mp (by omega)
            obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp hR1
            rw [hL0, hb] at hf
            have hb_bot : b = X.bot := X.b2_reduced b (X.b1_symm _ _ hf)
            have hb_mem : b ∈ R' := by rw [hb]; simp
            exact (Multiset.mem_filter.mp hb_mem).2 hb_bot },
    fun x hx => by
      by_contra hne
      change decide (x ≠ X.bot) = false at hx
      rw [decide_eq_true hne] at hx
      exact Bool.noConfusion hx⟩

/-- Pointwise product `BalanceMonoid` over any nonempty index type `ι`. -/
def piBal (ι : Type) [Nonempty ι] (F : ι → BalanceMonoid) : BalanceMonoid where
  M := ∀ i : ι, (F i).M
  cm := Pi.commMonoid
  bot := fun i => (F i).bot
  bot_mul := fun m => funext fun i => (F i).bot_mul (m i)
  bowtie L R := ∀ i : ι, (F i).bowtie (L.map (fun x => x i)) (R.map (fun x => x i))
  b1_refl L i := (F i).b1_refl _
  b1_symm L R h i := (F i).b1_symm _ _ (h i)
  b2_bot i := by simpa using (F i).b2_bot
  b2_nondeg h := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hi := h i₀
    simpa using (F i₀).b2_nondeg hi
  b2_reduced x h := funext fun i => (F i).b2_reduced (x i) (by simpa using h i)
  b2_bot_inv L R := by
    simp only [Multiset.map_cons]
    constructor <;> intro h i <;> [exact ((F i).b2_bot_inv _ _).mp (h i); exact ((F i).b2_bot_inv _ _).mpr (h i)]
  b3_super L₁ R₁ L₂ R₂ h1 h2 i := by
    simpa [Multiset.map_add] using (F i).b3_super _ _ _ _ (h1 i) (h2 i)
  b4_scale m L R h i := by
    have hmap : ∀ S : Multiset (∀ j, (F j).M),
        (S.map (m * ·)).map (fun x => x i) = (S.map (fun x => x i)).map (m i * ·) := by
      intro S; simp [Multiset.map_map]
    rw [hmap L, hmap R]
    exact (F i).b4_scale (m i) _ _ (h i)

/-- Canonical `i`-th projection morphism `piBal ι F → F i`. -/
def piBalProj (ι : Type) [Nonempty ι] (F : ι → BalanceMonoid) (i : ι) :
    BalHom (piBal ι F) (F i) where
  toFun x := x i
  map_one := rfl
  map_bot := rfl
  map_mul _ _ := rfl
  map_bowtie _ _ h := h i

/-- **Recovered `REC-05` (`T12-R1-10` — `PiBal` Categorical Product & Adelic-Product Blindness):**
    `piBal ι F` is the categorical product of `{F i}_{i : ι}` in `Bal` (existence and uniqueness
    of the mediating `BalHom` `g` commuting with all projections `piBalProj`), and whenever the
    local realizations `f i` are `KernelFree`, the unique global realization `g` is `KernelFree` —
    proving `BalanceMonoid` cannot detect global cross-place obstructions such as Brauer–Manin. -/
theorem piBal_universal_assembly {ι : Type} [Nonempty ι] {X : BalanceMonoid}
    (F : ι → BalanceMonoid) (f : ∀ i : ι, BalHom X (F i))
    (hf : ∀ i : ι, (f i).KernelFree) :
    ∃ g : BalHom X (piBal ι F),
      g.KernelFree ∧
      (∀ i x, (piBalProj ι F i).toFun (g.toFun x) = (f i).toFun x) ∧
      (∀ g' : BalHom X (piBal ι F),
        (∀ i x, (piBalProj ι F i).toFun (g'.toFun x) = (f i).toFun x) →
        g'.toFun = g.toFun) := by
  refine ⟨
    { toFun := fun x i => (f i).toFun x
      map_one := funext fun i => (f i).map_one
      map_bot := funext fun i => (f i).map_bot
      map_mul := fun x y => funext fun i => (f i).map_mul x y
      map_bowtie := fun L R h i => by
        change (F i).bowtie ((L.map (fun x j => (f j).toFun x)).map (fun y => y i))
          ((R.map (fun x j => (f j).toFun x)).map (fun y => y i))
        simp only [Multiset.map_map]
        exact (f i).map_bowtie L R h },
    fun x hx => by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hi : (f i₀).toFun x = (F i₀).bot := congrFun hx i₀
      exact hf i₀ x hi,
    fun _ _ => rfl,
    fun g' hg' => funext fun x => funext fun i => hg' i x⟩

end KrasnerAndPiBal

/-! ## Section 3 · `CW2-D03` (`T03` + `T09`): Exact Codomain & Domain Boundaries of Stage 1 L1 -/

section Abs12Boundaries

/-- Lexicographically ordered dual numbers `DualRat = ℚ[ε]/(ε²)` (`a + b·ε` with infinitesimal `ε > 0`).
    A non-Archimedean linearly ordered commutative ring: `∀ n : ℕ, n • (0, 1) < (1, 0)`. -/
@[ext]
structure DualRat where
  re : ℚ
  eps : ℚ
  deriving DecidableEq

namespace DualRat

def zero : DualRat := ⟨0, 0⟩
def one : DualRat := ⟨1, 0⟩
def add (x y : DualRat) : DualRat := ⟨x.re + y.re, x.eps + y.eps⟩
def neg (x : DualRat) : DualRat := ⟨-x.re, -x.eps⟩
def sub (x y : DualRat) : DualRat := ⟨x.re - y.re, x.eps - y.eps⟩
def mul (x y : DualRat) : DualRat := ⟨x.re * y.re, x.re * y.eps + x.eps * y.re⟩
def le (x y : DualRat) : Prop := x.re < y.re ∨ (x.re = y.re ∧ x.eps ≤ y.eps)
def lt (x y : DualRat) : Prop := x.re < y.re ∨ (x.re = y.re ∧ x.eps < y.eps)

instance : Zero DualRat := ⟨zero⟩
instance : One DualRat := ⟨one⟩
instance : Add DualRat := ⟨add⟩
instance : Neg DualRat := ⟨neg⟩
instance : Sub DualRat := ⟨sub⟩
instance : Mul DualRat := ⟨mul⟩

@[simp] theorem zero_re : (0 : DualRat).re = 0 := rfl
@[simp] theorem zero_eps : (0 : DualRat).eps = 0 := rfl
@[simp] theorem one_re : (1 : DualRat).re = 1 := rfl
@[simp] theorem one_eps : (1 : DualRat).eps = 0 := rfl
@[simp] theorem add_re (x y : DualRat) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_eps (x y : DualRat) : (x + y).eps = x.eps + y.eps := rfl
@[simp] theorem neg_re (x : DualRat) : (-x).re = -x.re := rfl
@[simp] theorem neg_eps (x : DualRat) : (-x).eps = -x.eps := rfl
@[simp] theorem sub_re (x y : DualRat) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_eps (x y : DualRat) : (x - y).eps = x.eps - y.eps := rfl
@[simp] theorem mul_re (x y : DualRat) : (x * y).re = x.re * y.re := rfl
@[simp] theorem mul_eps (x y : DualRat) : (x * y).eps = x.re * y.eps + x.eps * y.re := rfl

instance : CommRing DualRat where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

instance : LinearOrder DualRat where
  le := le
  lt := lt
  le_refl x := Or.inr ⟨rfl, _root_.le_refl _⟩
  le_trans _ _ _ h1 h2 := by
    rcases h1 with h1 | ⟨r1, e1⟩ <;> rcases h2 with h2 | ⟨r2, e2⟩
    · exact Or.inl (_root_.lt_trans h1 h2)
    · exact Or.inl (r2 ▸ h1)
    · exact Or.inl (r1.symm ▸ h2)
    · exact Or.inr ⟨r1.trans r2, _root_.le_trans e1 e2⟩
  le_antisymm x y h1 h2 := by
    rcases h1 with h1 | ⟨r1, e1⟩ <;> rcases h2 with h2 | ⟨r2, e2⟩
    · exact absurd (_root_.lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (r2 ▸ h1) (lt_irrefl _)
    · exact absurd (r1 ▸ h2) (lt_irrefl _)
    · ext; exact r1; exact _root_.le_antisymm e1 e2
  le_total x y := by
    rcases lt_trichotomy x.re y.re with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases _root_.le_total x.eps y.eps with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)
  lt_iff_le_not_ge x y := by
    constructor
    · rintro (h | ⟨hr, he⟩)
      · refine ⟨Or.inl h, ?_⟩
        rintro (h' | ⟨hr', _⟩)
        · exact lt_asymm h h'
        · exact ne_of_lt h hr'.symm
      · refine ⟨Or.inr ⟨hr, le_of_lt he⟩, ?_⟩
        rintro (h' | ⟨_, he'⟩)
        · exact ne_of_lt h' hr.symm
        · exact not_le_of_gt he he'
    · rintro ⟨h1 | ⟨hr, he⟩, hnot⟩
      · exact Or.inl h1
      · refine Or.inr ⟨hr, lt_of_le_of_ne he ?_⟩
        intro heq; exact hnot (Or.inr ⟨hr.symm, le_of_eq heq.symm⟩)
  toDecidableLE x y := inferInstanceAs (Decidable (x.re < y.re ∨ (x.re = y.re ∧ x.eps ≤ y.eps)))

theorem add_le_add_left (a b c : DualRat) (h : a ≤ b) : c + a ≤ c + b := by
  rcases h with h | ⟨hr, he⟩
  · left; simp only [add_re]; linarith
  · right; simp only [add_re, add_eps]; exact ⟨by linarith, by linarith⟩

theorem mul_nonneg (a b : DualRat) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases ha with ha | ⟨har, hae⟩ <;> rcases hb with hb | ⟨hbr, hbe⟩
  · left; simp only [zero_re, mul_re] at ha hb ⊢; nlinarith
  · right; simp only [zero_re, zero_eps, mul_re, mul_eps] at ha hbr hbe ⊢; rw [← hbr]; exact ⟨by ring, by nlinarith⟩
  · right; simp only [zero_re, zero_eps, mul_re, mul_eps] at har hae hb ⊢; rw [← har]; exact ⟨by ring, by nlinarith⟩
  · right; simp only [zero_re, zero_eps, mul_re, mul_eps] at har hae hbr hbe ⊢; exact ⟨by nlinarith, by nlinarith⟩

theorem nonArchimedean : ∀ n : ℕ, (⟨0, (n : ℚ)⟩ : DualRat) < 1 := fun _ =>
  Or.inl (by simp)

end DualRat

/-- Non-Archimedean 2-adic dual-number valuation `v₂_dual : ℚ → DualRat` sending `0 ↦ (0, 0)` and
    `q ≠ 0 ↦ (1, padicValRat 2 q)` (representing `(1 + ε)^{v₂(q)}` inside `ℚ[ε]/(ε²)`). -/
noncomputable def vNonArch (q : ℚ) : DualRat :=
  if q = 0 then 0 else ⟨1, (padicValRat 2 q : ℚ)⟩

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem vNonArch_zero : vNonArch 0 = 0 := by simp [vNonArch]

theorem vNonArch_pos_of_ne_zero {q : ℚ} (hq : q ≠ 0) : (0 : DualRat) < vNonArch q := by
  simp only [vNonArch, hq, ↓reduceIte]
  exact Or.inl (by simp)

theorem vNonArch_neg (q : ℚ) : vNonArch (-q) = vNonArch q := by
  by_cases hq : q = 0
  · subst hq; simp [vNonArch]
  · simp [vNonArch, hq, padicValRat.neg]

theorem vNonArch_mul (p q : ℚ) : vNonArch (p * q) = vNonArch p * vNonArch q := by
  by_cases hp : p = 0
  · subst hp; simp [vNonArch]
  · by_cases hq : q = 0
    · subst hq; simp [vNonArch]
    · have hpq : p * q ≠ 0 := mul_ne_zero hp hq
      simp only [vNonArch, hp, hq, hpq, ↓reduceIte]
      ext
      · simp
      · simp only [DualRat.mul_eps, padicValRat.mul hp hq]
        push_cast; ring

theorem vNonArch_add_le (p q : ℚ) : vNonArch (p + q) ≤ vNonArch p + vNonArch q := by
  by_cases hp : p = 0
  · subst hp; simp [vNonArch_zero]
  · by_cases hq : q = 0
    · subst hq; simp [vNonArch_zero]
    · left
      simp only [vNonArch, hp, hq, ↓reduceIte]
      by_cases hpq : p + q = 0
      · simp only [hpq, ↓reduceIte, DualRat.zero_re, DualRat.add_re]
        norm_num
      · simp only [hpq, ↓reduceIte, DualRat.add_re]
        norm_num

/-- Generalized `InPhiNull` predicate for `vNonArch : ℚ → DualRat`. -/
def InPhiNullNonArch (a : DualRat) (n : ℕ) (b : DualRat) : Prop :=
  ∃ (x : ℚ) (y : Fin n → ℚ),
    x ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ vNonArch x = a ∧ (∀ i, vNonArch (y i) = b) ∧ x + ∑ i, y i = 0

/-- **Stage 3 / `CW2-D03` (`T03`) Sharpness Theorem — Archimedean Codomain Is Indispensable:**
    The non-Archimedean valuation `vNonArch : ℚ → DualRat` satisfies `map_zero`, `pos_of_ne_zero`,
    `map_mul`, `map_add_le`, AND `{1,2}`-absorption (`InPhiNullNonArch a n b → n=1 ∨ n=2`), YET
    violates the ultrametric inequality at `1 + 1 = 2` (`vNonArch 2 > vNonArch 1 = 1`). -/
theorem nonArchimedean_abs12_not_ultrametric :
    (∀ a b : DualRat, ∀ n : ℕ, 1 ≤ n → InPhiNullNonArch a n b →
      InPhiNullNonArch a 1 b ∨ InPhiNullNonArch a 2 b) ∧
    (vNonArch 1 < vNonArch (1 + 1)) := by
  constructor
  · intro a b n hn ⟨x, y, hx0, hy0, hxa, hyb, hsum⟩
    -- All y i have the exact same 2-adic valuation k_b; hence padicValRat 2 (∑ y i) ≥ k_b!
    have hsum_ne : ∑ i : Fin n, y i ≠ 0 := by
      intro hz; rw [hz, add_zero] at hsum; exact hx0 hsum
    let i0 : Fin n := ⟨0, by omega⟩
    have hkb_eq : ∀ i : Fin n, padicValRat 2 (y i) = padicValRat 2 (y i0) := by
      intro i
      have hi := hyb i
      have h0 := hyb i0
      rw [← h0] at hi
      simp only [vNonArch, hy0 i, hy0 i0, ↓reduceIte, DualRat.mk.injEq, true_and] at hi
      exact_mod_cast hi
    set kb : ℤ := padicValRat 2 (y i0)
    have hmin_ge : ∀ (s : Finset (Fin n)), (∑ i ∈ s, y i) ≠ 0 → kb ≤ padicValRat 2 (∑ i ∈ s, y i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd rfl h
      | insert j t hjt ih =>
        intro hne
        rw [Finset.sum_insert hjt] at hne ⊢
        by_cases ht0 : ∑ i ∈ t, y i = 0
        · rw [ht0, add_zero, hkb_eq j]
        · have hge := padicValRat.min_le_padicValRat_add (p := 2) hne
          have h1 : kb ≤ padicValRat 2 (y j) := le_of_eq (hkb_eq j).symm
          have h2 : kb ≤ padicValRat 2 (∑ i ∈ t, y i) := ih ht0
          exact le_trans (le_min h1 h2) hge
    have hkx_ge : kb ≤ padicValRat 2 x := by
      have hx_eq : x = -(∑ i : Fin n, y i) := eq_neg_of_add_eq_zero_left hsum
      rw [hx_eq, padicValRat.neg]
      exact hmin_ge Finset.univ hsum_ne
    rcases eq_or_lt_of_le hkx_ge with hkeq | hklt
    · -- Equal valuation: n = 1 witness y' = -x!
      left
      have hab : a = b := by
        rw [← hxa, ← hyb i0]
        simp only [vNonArch, hx0, hy0 i0, ↓reduceIte]
        congr 1
        exact_mod_cast hkeq.symm
      refine ⟨x, fun _ => -x, hx0, fun _ => neg_ne_zero.mpr hx0, hxa, ?_, ?_⟩
      · intro _; rw [vNonArch_neg, hxa, hab]
      · simp
    · -- Strictly greater 2-adic valuation: n = 2 witness y0 = y i0, y1 = -(x + y i0)!
      right
      have hxy_ne : x + y i0 ≠ 0 := by
        intro h0
        have : x = -y i0 := eq_neg_of_add_eq_zero_left h0
        rw [this, padicValRat.neg] at hklt
        exact lt_irrefl _ hklt
      have hxy_val : padicValRat 2 (x + y i0) = kb := by
        have hlt_yx : padicValRat 2 (y i0) < padicValRat 2 x := hklt
        rw [add_comm, padicValRat.add_eq_min (p := 2) (by rwa [add_comm]) (hy0 i0) hx0 (ne_of_lt hlt_yx)]
        exact min_eq_left (le_of_lt hlt_yx)
      let pair : Fin 2 → ℚ := fun i => if i = 0 then y i0 else -(x + y i0)
      refine ⟨x, pair, hx0, ?_, hxa, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hy0 i0
        · exact neg_ne_zero.mpr hxy_ne
      · intro i; fin_cases i
        · exact hyb i0
        · show vNonArch (-(x + y i0)) = b
          rw [vNonArch_neg, ← hyb i0]
          simp only [vNonArch, hxy_ne, hy0 i0, ↓reduceIte]
          congr 1
          exact_mod_cast hxy_val
      · rw [Fin.sum_univ_two]
        show x + (y i0 + -(x + y i0)) = 0
        ring
  · -- Ultrametric violation at 1 + 1 = 2: vNonArch 1 = (1, 0) < (1, 1) = vNonArch 2
    right
    have h1 : (1 : ℚ) ≠ 0 := one_ne_zero
    have h2 : (1 + 1 : ℚ) ≠ 0 := by norm_num
    change (vNonArch 1).re = (vNonArch (1 + 1)).re ∧ (vNonArch 1).eps < (vNonArch (1 + 1)).eps
    simp only [vNonArch, h1, h2, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    have hv1 : padicValRat 2 (1 : ℚ) = 0 := padicValRat.one
    have hv2 : padicValRat 2 (1 + 1 : ℚ) = 1 := by
      have : (1 + 1 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
      rw [this]
      exact padicValRat.self (p := 2) (by norm_num)
    rw [hv1, hv2]
    norm_num

/-- Non-commutative multiplicative triangle-inequality map on any `DivisionRing D`. -/
structure DivAbsValToT (D : Type*) [DivisionRing D] where
  φ : D → ℝ
  map_zero : φ 0 = 0
  pos_of_ne_zero : ∀ x : D, x ≠ 0 → 0 < φ x
  map_mul : ∀ x y : D, φ (x * y) = φ x * φ y
  map_add_le : ∀ x y : D, φ (x + y) ≤ φ x + φ y

theorem DivAbsValToT.nonneg {D : Type*} [DivisionRing D] (v : DivAbsValToT D) (x : D) : 0 ≤ v.φ x := by
  by_cases hx : x = 0
  · rw [hx, v.map_zero]
  · exact le_of_lt (v.pos_of_ne_zero x hx)

theorem DivAbsValToT.map_one {D : Type*} [DivisionRing D] (v : DivAbsValToT D) : v.φ 1 = 1 := by
  have h1 : v.φ 1 * v.φ 1 = v.φ 1 := by rw [← v.map_mul, mul_one]
  have hpos : 0 < v.φ 1 := v.pos_of_ne_zero 1 one_ne_zero
  nlinarith

theorem DivAbsValToT.map_neg_one {D : Type*} [DivisionRing D] (v : DivAbsValToT D) : v.φ (-1) = 1 := by
  have hsq : v.φ (-1) * v.φ (-1) = 1 := by
    rw [← v.map_mul]; norm_num [v.map_one]
  have hnn : 0 ≤ v.φ (-1) := v.nonneg (-1)
  nlinarith

theorem DivAbsValToT.map_neg {D : Type*} [DivisionRing D] (v : DivAbsValToT D) (x : D) : v.φ (-x) = v.φ x := by
  rw [show -x = (-1 : D) * x by simp, v.map_mul, v.map_neg_one, one_mul]

theorem DivAbsValToT.map_pow {D : Type*} [DivisionRing D] (v : DivAbsValToT D) (x : D) (n : ℕ) :
    v.φ (x ^ n) = v.φ x ^ n := by
  induction n with
  | zero => simp [v.map_one]
  | succ k ih => rw [pow_succ, pow_succ, v.map_mul, ih]

def IsUltrametricDiv {D : Type*} [DivisionRing D] (v : DivAbsValToT D) : Prop :=
  ∀ x y : D, v.φ (x + y) ≤ max (v.φ x) (v.φ y)

def InPhiNullDiv {D : Type*} [DivisionRing D] (v : DivAbsValToT D) (a : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∃ (x : D) (y : Fin n → D),
    x ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ v.φ x = a ∧ (∀ i, v.φ (y i) = b) ∧ x + ∑ i, y i = 0

def IsAbs12Div {D : Type*} [DivisionRing D] (v : DivAbsValToT D) : Prop :=
  ∀ a b : ℝ, ∀ n : ℕ, 1 ≤ n → InPhiNullDiv v a n b →
    InPhiNullDiv v a 1 b ∨ InPhiNullDiv v a 2 b

private theorem divAbsVal_sum_le {D : Type*} [DivisionRing D] (v : DivAbsValToT D)
    {ι : Type*} (s : Finset ι) (f : ι → D) :
    v.φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v.φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact le_trans (v.map_add_le _ _) (add_le_add le_rfl ih)

private theorem isUltrametricDiv_of_nat_le_one {D : Type*} [DivisionRing D] (v : DivAbsValToT D)
    (hnat : ∀ m : ℕ, v.φ (m : D) ≤ 1) : IsUltrametricDiv v := by
  intro x y
  by_cases hy : y = 0
  · subst hy; simp [v.map_zero, v.nonneg]
  · set z : D := x * y⁻¹
    have hzy : z * y = x := by
      dsimp only [z]
      rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
    have hxy : x + y = (z + 1) * y := by
      rw [add_mul, one_mul, hzy]
    have hM : max (v.φ x) (v.φ y) = max (v.φ z) 1 * v.φ y := by
      have hvx : v.φ x = v.φ z * v.φ y := by rw [← v.map_mul, hzy]
      rw [hvx, max_mul_of_nonneg _ _ (v.nonneg y), one_mul]
    rw [hxy, v.map_mul, hM]
    refine mul_le_mul_of_nonneg_right ?_ (v.nonneg y)
    set M := max (v.φ z) 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hpow : ∀ n : ℕ, v.φ (z + 1) ^ n ≤ ((n : ℝ) + 1) * M ^ n := by
      intro n
      rw [← v.map_pow, (Commute.one_right z).add_pow n]
      calc v.φ (∑ k ∈ Finset.range (n + 1), z ^ k * 1 ^ (n - k) * ↑(n.choose k))
          ≤ ∑ k ∈ Finset.range (n + 1), v.φ (z ^ k * 1 ^ (n - k) * ↑(n.choose k)) :=
            divAbsVal_sum_le v _ _
        _ ≤ ∑ _k ∈ Finset.range (n + 1), M ^ n := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [one_pow, mul_one, v.map_mul, v.map_pow]
            have h1 : v.φ z ^ k ≤ M ^ k := pow_le_pow_left₀ (v.nonneg z) (le_max_left _ _) k
            have h2 : M ^ k ≤ M ^ n := pow_le_pow_right₀ hM1 hkn
            have h3 : v.φ ((n.choose k : ℕ) : D) ≤ 1 := hnat _
            have hnn : 0 ≤ M ^ n := pow_nonneg (le_of_lt hMpos) n
            nlinarith [v.nonneg ((n.choose k : ℕ) : D), pow_nonneg (v.nonneg z) k]
        _ = ((n : ℝ) + 1) * M ^ n := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    by_contra hgt
    push Not at hgt
    set r := v.φ (z + 1) / M
    have hr1 : 1 < r := (one_lt_div hMpos).mpr hgt
    have hr_le : ∀ n : ℕ, r ^ n ≤ (n : ℝ) + 1 := by
      intro n
      have hdiv := div_le_div_of_nonneg_right (hpow n) (pow_nonneg (le_of_lt hMpos) n)
      rw [← div_pow] at hdiv
      have hMn : M ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hMpos)
      rwa [mul_div_cancel_right₀ _ hMn] at hdiv
    set ε := r - 1
    have hε : 0 < ε := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (ε * ε))
    set n := N + 2
    have hbin2 : 1 + (n : ℝ) * ε + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ε * ε) ≤ (1 + ε) ^ n := by
      have hstep : ∀ k : ℕ, 1 + (k : ℝ) * ε + ((k : ℝ) * ((k : ℝ) - 1) / 2) * (ε * ε) ≤ (1 + ε) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + ε)
          have hdiff :
              (1 + (m : ℝ) * ε + ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε)) * (1 + ε) -
              (1 + ((m + 1 : ℕ) : ℝ) * ε + (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * (ε * ε)) =
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε * ε) := by
            push_cast; ring
          have hnn : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε * ε) := by
            rcases m with _ | m'
            · simp
            · have hm1 : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
              have : 0 ≤ (((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1) / 2) := by
                push_cast; nlinarith
              exact mul_nonneg this (mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt hε)) (le_of_lt hε))
          linarith
      exact hstep n
    have hrn : r ^ n = (1 + ε) ^ n := by congr 1; ring
    have hle := hr_le n
    rw [hrn] at hle
    have hn_ge : (4 : ℝ) / (ε * ε) < (n : ℝ) - 1 := by
      have : (n : ℝ) - 1 = (N : ℝ) + 1 := by simp [n]; ring
      linarith
    have hquad : 2 * (n : ℝ) < ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ε * ε) := by
      have hε2 : 0 < ε * ε := mul_pos hε hε
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have h4 : 4 < ((n : ℝ) - 1) * (ε * ε) := (div_lt_iff₀ hε2).mp hn_ge
      nlinarith
    have hneps : 0 ≤ (n : ℝ) * ε := by positivity
    linarith

/-- **Stage 3 / `CW2-D03` (`T09`) Non-Commutative Division-Ring Extension of Stage 1 L1:**
    Over ANY (possibly non-commutative) `DivisionRing D` (e.g., Hamilton quaternions `ℍ_ℚ`),
    a real-valued `DivAbsValToT D` is ultrametric iff it satisfies `{1,2}`-absorption! -/
theorem isUltrametric_iff_abs12_div {D : Type*} [DivisionRing D] (v : DivAbsValToT D) :
    IsUltrametricDiv v ↔ IsAbs12Div v := by
  constructor
  · intro hu a b n hn ⟨x, y, hx0, hy0, hxa, hyb, hsum⟩
    have hsum_le : v.φ (∑ i : Fin n, y i) ≤ b := by
      have hrec : ∀ (s : Finset (Fin n)), s.Nonempty → v.φ (∑ i ∈ s, y i) ≤ b := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton i => simpa using le_of_eq (hyb i)
        | cons i t hit hne ih =>
          rw [Finset.sum_cons]
          exact le_trans (hu _ _) (max_le (le_of_eq (hyb i)) ih)
      exact hrec Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hab : a ≤ b := by
      have hx_eq : x = -(∑ i : Fin n, y i) := eq_neg_of_add_eq_zero_left hsum
      rw [← hxa, hx_eq, v.map_neg]
      exact hsum_le
    rcases eq_or_lt_of_le hab with rfl | hlt
    · left
      refine ⟨x, fun _ => -x, hx0, fun _ => neg_ne_zero.mpr hx0, hxa, ?_, ?_⟩
      · intro _; rw [v.map_neg, hxa]
      · simp
    · right
      let i0 : Fin n := ⟨0, by omega⟩
      let y0 : D := y i0
      have hxy_lt : v.φ x < v.φ y0 := by rwa [hxa, hyb i0]
      have hxy_val : v.φ (x + y0) = b := by
        apply le_antisymm
        · exact le_trans (hu x y0) (max_le (le_of_lt (by rwa [hyb i0] at hxy_lt)) (le_of_eq (hyb i0)))
        · have hy : y0 = (x + y0) + (-x) := by abel
          have h := hu (x + y0) (-x)
          rw [← hy, v.map_neg, hyb i0] at h
          rcases le_max_iff.mp h with h1 | h2
          · exact h1
          · linarith [hyb i0]
      have hxy_ne : x + y0 ≠ 0 := by
        intro h0
        have hbpos : 0 < b := by rw [← hyb i0]; exact v.pos_of_ne_zero y0 (hy0 i0)
        rw [h0, v.map_zero] at hxy_val
        linarith
      let pair : Fin 2 → D := fun i => if i = 0 then y0 else -(x + y0)
      refine ⟨x, pair, hx0, ?_, hxa, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hy0 i0
        · exact neg_ne_zero.mpr hxy_ne
      · intro i; fin_cases i
        · exact hyb i0
        · show v.φ (-(x + y0)) = b
          rw [v.map_neg, hxy_val]
      · rw [Fin.sum_univ_two]
        show x + (y0 + -(x + y0)) = 0
        abel
  · intro habs
    apply isUltrametricDiv_of_nat_le_one v
    intro m
    by_contra hgt
    push Not at hgt
    have hm_pos : 0 < m := by
      rcases m with _ | m'
      · simp [v.map_zero] at hgt; linarith
      · exact Nat.succ_pos m'
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (inv_lt_one_of_one_lt₀ hgt)
    have hmr_gt2 : 2 < v.φ (m : D) ^ r := by
      have hpos : 0 < v.φ (m : D) ^ r := pow_pos (by linarith) r
      rw [inv_pow] at hr
      have h2 : 2 * ((v.φ (m : D) ^ r)⁻¹ * v.φ (m : D) ^ r) < 1 * v.φ (m : D) ^ r := by nlinarith
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
      linarith
    set N := m ^ r
    have hN_pos : 1 ≤ N := Nat.one_le_pow r m hm_pos
    have hN_val : v.φ (N : D) = v.φ (m : D) ^ r := by
      rw [show (N : D) = (m : D) ^ r by simp [N], v.map_pow]
    have hN_ne : (N : D) ≠ 0 := by
      intro h0; rw [h0, v.map_zero] at hN_val; linarith
    have hnull : InPhiNullDiv v (v.φ (N : D)) N 1 := by
      refine ⟨-(N : D), fun _ => 1, neg_ne_zero.mpr hN_ne, fun _ => one_ne_zero,
        v.map_neg _, fun _ => v.map_one, ?_⟩
      simp [N]
    rcases habs (v.φ (N : D)) 1 N hN_pos hnull with
      ⟨x, y, _, _, hxa, hy1, hsum⟩ | ⟨x, y, _, _, hxa, hy1, hsum⟩
    · have hsum1 : x + y 0 = 0 := by rwa [Fin.sum_univ_one] at hsum
      have hx : x = -(y 0) := eq_neg_of_add_eq_zero_left hsum1
      have hle : v.φ (N : D) ≤ 1 := by rw [← hxa, hx, v.map_neg, hy1 0]
      linarith
    · have hsum2 : x + (y 0 + y 1) = 0 := by rwa [Fin.sum_univ_two] at hsum
      have hx : x = -(y 0 + y 1) := eq_neg_of_add_eq_zero_left hsum2
      have hle : v.φ (N : D) ≤ 2 := by
        rw [← hxa, hx, v.map_neg]
        calc v.φ (y 0 + y 1) ≤ v.φ (y 0) + v.φ (y 1) := v.map_add_le _ _
          _ = 1 + 1 := by rw [hy1 0, hy1 1]
          _ = 2 := by norm_num
      linarith

end Abs12Boundaries

/-! ## Section 4 · `CW2-D08` (`T08`) + Stage 3 Discovery: `M_top` vs `M_left` Modularity in `AddSubmonoid ℕ` -/

section BirkhoffModularity

/-- Birkhoff modularity from below (`M_top`): `∀ A ≤ S, ∀ B, (A ⊔ B) ⊓ S = A ⊔ (B ⊓ S)`. -/
def MTopModular {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) : Prop :=
  ∀ A B : AddSubmonoid M, A ≤ S → (A ⊔ B) ⊓ S = A ⊔ (B ⊓ S)

/-- Birkhoff left-modularity (`M_left`): `∀ A ≤ C, (A ⊔ S) ⊓ C = A ⊔ (S ⊓ C)`. -/
def MLeftModular {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) : Prop :=
  ∀ A C : AddSubmonoid M, A ≤ C → (A ⊔ S) ⊓ C = A ⊔ (S ⊓ C)

/-- **Subtractive submonoids satisfy `MTopModular` in ANY `AddCommMonoid` (zero cancellativity!).** -/
theorem subtractive_implies_mTop {M : Type*} [AddCommMonoid M] {S : AddSubmonoid M}
    (hsub : IsSubtractive S) : MTopModular S := by
  intro A B hAS
  apply le_antisymm
  · intro x hx
    have hxAB : x ∈ A ⊔ B := hx.1
    have hxS : x ∈ S := hx.2
    rw [AddSubmonoid.mem_sup] at hxAB
    change x ∈ A ⊔ (B ⊓ S)
    rw [AddSubmonoid.mem_sup]
    rcases hxAB with ⟨a, ha, b, hb, rfl⟩
    have hbS : b ∈ S := hsub a b (hAS ha) hxS
    exact ⟨a, ha, b, ⟨hb, hbS⟩, rfl⟩
  · exact sup_le (le_inf le_sup_left hAS) (inf_le_inf_right S le_sup_right)

/-- Helper: `S = dℕ` (`AddSubmonoid.closure {d}`). -/
def natMultiples (d : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure {d}

/-- Helper: `S = ⟨2d, 3d⟩` (`AddSubmonoid.closure {2 * d, 3 * d}`). -/
def natGen23 (d : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure {2 * d, 3 * d}

private theorem mem_natMultiples_iff (d x : ℕ) : x ∈ natMultiples d ↔ d ∣ x := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => rw [Set.mem_singleton_iff.mp hy]
    | zero => exact dvd_zero d
    | add y z _ _ ihy ihz => exact dvd_add ihy ihz
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ]
      exact (natMultiples d).add_mem ih (AddSubmonoid.subset_closure (Set.mem_singleton d))

private theorem mem_natGen23_iff {d : ℕ} (hd : 0 < d) (x : ℕ) :
    x ∈ natGen23 d ↔ d ∣ x ∧ x ≠ d := by
  have h2 : 2 * d ∈ natGen23 d := AddSubmonoid.subset_closure (by simp)
  have h3 : 3 * d ∈ natGen23 d := AddSubmonoid.subset_closure (by simp)
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨⟨2, by ring⟩, by omega⟩
      · exact ⟨⟨3, by ring⟩, by omega⟩
    | zero => exact ⟨dvd_zero d, by omega⟩
    | add y z _ _ ihy ihz =>
      rcases ihy with ⟨⟨ky, rfl⟩, hny⟩
      rcases ihz with ⟨⟨kz, rfl⟩, hnz⟩
      refine ⟨⟨ky + kz, by ring⟩, ?_⟩
      have hky : ky = 0 ∨ 2 ≤ ky := by
        by_contra h; push Not at h
        have : ky = 1 := by omega
        subst this; exact hny (by ring)
      have hkz : kz = 0 ∨ 2 ≤ kz := by
        by_contra h; push Not at h
        have : kz = 1 := by omega
        subst this; exact hnz (by ring)
      rcases hky with rfl | hy2 <;> rcases hkz with rfl | hz2 <;> nlinarith
  · rintro ⟨⟨k, rfl⟩, hne⟩
    have hk : k = 0 ∨ 2 ≤ k := by
      by_contra h; push Not at h
      have : k = 1 := by omega
      subst this; exact hne (by ring)
    rcases hk with rfl | hk2
    · simp
    · have hstrong : ∀ n : ℕ, 2 ≤ n → d * n ∈ natGen23 d := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn2
          by_cases h2' : n = 2
          · subst h2'; simpa [mul_comm] using h2
          by_cases h3' : n = 3
          · subst h3'; simpa [mul_comm] using h3
          have hn4 : 4 ≤ n := by omega
          have hsub := ih (n - 2) (by omega) (by omega)
          have heq : d * (n - 2) + 2 * d = d * n := by
            have : (n - 2) + 2 = n := by omega
            calc d * (n - 2) + 2 * d = d * ((n - 2) + 2) := by ring
              _ = d * n := by rw [this]
          rw [← heq]
          exact (natGen23 d).add_mem hsub h2
      exact hstrong k hk2

private theorem natGen23_mTop {d : ℕ} (hd : 0 < d) : MTopModular (natGen23 d) := by
  intro A B hAS
  apply le_antisymm
  · intro x hx
    have hxAB : x ∈ A ⊔ B := hx.1
    have hxS : x ∈ natGen23 d := hx.2
    rw [AddSubmonoid.mem_sup] at hxAB
    change x ∈ A ⊔ (B ⊓ natGen23 d)
    rw [AddSubmonoid.mem_sup]
    rcases hxAB with ⟨a, ha, b, hb, rfl⟩
    have haS := (mem_natGen23_iff hd a).mp (hAS ha)
    have haxS := (mem_natGen23_iff hd (a + b)).mp hxS
    have hdb : d ∣ b := (Nat.dvd_add_right haS.1).mp haxS.1
    by_cases hbd : b = d
    · -- If b = d and a ∈ A ≤ ⟨2d, 3d⟩: since a + d ∈ ⟨2d, 3d⟩, a ≠ 0!
      -- Then a = k*d with k ≥ 2, and b = d ∈ B implies 2*d = b+b ∈ B ⊓ S and 3*d = b+b+b ∈ B ⊓ S!
      -- So a + b = (k + 1)*d ≥ 3*d ∈ B ⊓ S ≤ A ⊔ (B ⊓ S)!!
      have hdb_mem : d ∈ B := hbd ▸ hb
      have h2b : 2 * d ∈ B ⊓ natGen23 d :=
        ⟨by simpa [two_mul] using B.add_mem hdb_mem hdb_mem,
         (mem_natGen23_iff hd _).mpr ⟨⟨2, by ring⟩, by omega⟩⟩
      have h3b : 3 * d ∈ B ⊓ natGen23 d :=
        ⟨by simpa [show 3 * d = d + d + d by ring] using B.add_mem (B.add_mem hdb_mem hdb_mem) hdb_mem,
         (mem_natGen23_iff hd _).mpr ⟨⟨3, by ring⟩, by omega⟩⟩
      have hsub : natGen23 d ≤ B ⊓ natGen23 d := by
        rw [natGen23, AddSubmonoid.closure_le]
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> assumption
      exact ⟨0, A.zero_mem, a + b, hsub hxS, by omega⟩
    · exact ⟨a, ha, b, ⟨hb, (mem_natGen23_iff hd b).mpr ⟨hdb, hbd⟩⟩, rfl⟩
  · exact sup_le (le_inf le_sup_left hAS) (inf_le_inf_right _ le_sup_right)

/-- **Stage 3 / `CW2-D08` (`T08`) Complete Classification of `MTopModular` in `AddSubmonoid ℕ`:**
    An additive submonoid `S ≤ ℕ` satisfies Birkhoff modularity from below (`MTopModular S`)
    if and only if `S = ⊥`, `S = dℕ`, or `S = ⟨2d, 3d⟩` for some `d > 0`. -/
theorem natSubmonoid_mTop_iff (S : AddSubmonoid ℕ) :
    MTopModular S ↔ S = ⊥ ∨ (∃ d : ℕ, 0 < d ∧ S = natMultiples d) ∨
      (∃ d : ℕ, 0 < d ∧ S = natGen23 d) := by
  constructor
  · intro hM
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · -- S has a positive element; let d = gcd of all elements of S (using Finset/Nat.find on positive multiples)
      have hex : ∃ x ∈ S, 0 < x := by
        by_contra h
        push Not at h
        apply hbot
        ext x
        simp only [AddSubmonoid.mem_bot]
        exact ⟨fun hx => Nat.eq_zero_of_le_zero (h x hx), fun hx => hx ▸ S.zero_mem⟩
      -- Let d be the smallest positive element of the subtractive closure Ŝ!
      let Shat : AddSubmonoid ℕ := subtractiveClosure S
      have hShat_sub : IsSubtractive Shat := subtractiveClosure_isSubtractive S
      have hS_le_Shat : S ≤ Shat := fun x hx => ⟨0, S.zero_mem, by simpa using hx⟩
      rcases (natSubmonoid_subtractive_iff Shat).mp hShat_sub with htriv | ⟨d, hd0, hShat_eq⟩
      · rcases hex with ⟨x, hxS, hx0⟩
        have := htriv x (hS_le_Shat hxS)
        omega
      · have hS_dvd : ∀ x ∈ S, d ∣ x := fun x hx => (hShat_eq x).mp (hS_le_Shat hx)
        have hd_mem : d ∈ Shat := (hShat_eq d).mpr (dvd_refl d)
        rcases hd_mem with ⟨s₀, hs₀S, hs₀dS⟩
        by_cases hdS : d ∈ S
        · right; left
          refine ⟨d, hd0, ?_⟩
          ext x
          rw [mem_natMultiples_iff]
          refine ⟨hS_dvd x, ?_⟩
          rintro ⟨k, rfl⟩
          induction k with
          | zero => simp
          | succ n ih =>
            rw [Nat.mul_succ]
            exact S.add_mem ih hdS
        · -- d ∉ S! We prove S = natGen23 d (i.e., EVERY k*d with k ≥ 2 lies in S)!
          -- First show 2*d ∈ S and 3*d ∈ S, or more directly: EVERY gap g = k*d ∉ S must satisfy k ≤ 1!
          -- Suppose for contradiction some g = k*d ∉ S with k ≥ 2!
          -- Wait: pick the LARGEST gap? Even cleaner — NO Frobenius needed!
          -- Suppose some y ∈ dℕ \ S satisfies y ≠ d (so y = k*d with k ≥ 2, y ∉ S):
          -- Since s₀ ∈ S and s₀ + d ∈ S, notice d divides s₀, so s₀ = q*d, and by induction s₀ + m*d ∈ S?
          -- Better: consider ANY g = k*d ∉ S with k ≥ 2! Since s₀ ∈ S and s₀ + d ∈ S, for large enough m,
          -- m*s₀ + g ∈ S (Wait: by Bezout / since s₀ and s₀+d are coprime multiples of d:
          -- (s₀/d) and (s₀/d + 1) are coprime! So ⟨s₀, s₀+d⟩ contains ALL sufficiently large multiples of d!).
          -- Take A = closure {m_0} ≤ S where m_0 ∈ S and m_0 + g ∈ S, and B = closure {g}!
          -- If we choose g to be the LARGEST multiple of d NOT in S (which exists because s₀/d and s₀/d+1 are coprime!):
          -- Then for m := min(S \ {0}) ≥ 2*d, we have m + g > g so m + g ∈ S!
          -- Take A = closure {m} ≤ S, B = closure {g}:
          -- Since m ∈ A, g ∈ B, and m + g ∈ S, we have m + g ∈ (A ⊔ B) ⊓ S = A ⊔ (B ⊓ S)!
          -- Write m + g = u*m + v*g with u, v ∈ ℕ and v*g ∈ S!
          -- Since g ∉ S, v ≠ 1! If v = 0, then m ∣ g, contradicting g ∉ S (since m ∈ S => multiples of m ∈ S)!
          -- So v ≥ 2! Then 2*g ≤ v*g ≤ m + g => g ≤ m!
          -- Since m = min(S \ {0}) ≥ 2*d and g < m (as g ∉ S, m ∈ S), wait: g ≤ m and g ≠ m => g < m!
          -- Wait: if g < m AND v*g ≤ m + g with v ≥ 2: ONLY possible if m > g AND 2*g ≤ m + g (which holds whenever g < m!)!
          -- AHA!! To make 2*g > m + g (so v ≥ 2 is IMPOSSIBLE!), we need g > m, which fails ONLY when ALL gaps satisfy g < m!
          -- WAIT A SECOND!! Check when g < m: if m = 3*d and g = 2*d, then 2*g = 4*d < 5*d = m + g, SO A = ⟨3d⟩, B = ⟨2d⟩ gives
          -- 5d = 3d + 2d? No, 2*g = 4d ∈ S only if 4d ∈ S! If 4d ∉ S, then max gap g ≥ 4d > m = 3d!
          -- If 4d ∈ S, then S = ⟨3d, 4d, 5d⟩ has m = 3d, gaps {d, 2d} -> WAIT: for S = ⟨3, 4, 5⟩, g = 2 < m = 3,
          -- why did ⟨3, 4, 5⟩ FAIL MTopModular?!
          -- Take A = ⟨4⟩ ≤ S (4 ∈ S!), B = ⟨2⟩ (2 ∉ S, 4 ∈ B ⊓ S): 6 = 4+2 ∈ (A⊔B)⊓S, 6 ∈ A⊔(B⊓S)? No, 2*2=4 ∈ B⊓S, 6 = 2+4 ∉ ⟨4, 6⟩? Wait 6 = 3*2 ∈ B⊓S!
          -- Instead for S = ⟨3, 4, 5⟩, take A = ⟨3⟩ ≤ S, B = ⟨2⟩: 5 = 3 + 2 ∈ (A ⊔ B) ⊓ S!
          -- What is B ⊓ S? B = {0, 2, 4, 6, ...}, so B ⊓ S = {0, 4, 6, 8, ...}!
          -- Can 5 ∈ ⟨3⟩ ⊔ {0, 4, 6, 8, ...}? NO!! Because 5 < 6, 5 ∉ {0, 3, 4}!
          -- OH!! GENIUS!! Look at that universal witness for ANY m_S = min(S \ {0}) ≥ 3*d:
          -- Since m ≥ 3*d, take g = 2*d (if 2*d ∉ S) and m + 2*d: wait, if m + 2*d ∈ S, then A = ⟨m⟩, B = ⟨2d⟩:
          -- m + 2d ∈ (A ⊔ B) ⊓ S = A ⊔ (B ⊓ S) => m + 2d = u*m + v*(2d) with v*(2d) ∈ S!
          -- Since 2d ∉ S, v ≠ 1! Since m ≥ 3d and 2d < m, if v = 0 then m ∣ 2d impossible!
          -- So v ≥ 2 => 4d ≤ v*(2d) ≤ m + 2d => 2d ≤ m! Wait: if m = 3d, then 4d ≤ 5d leaves remainder 1*d < m (not a multiple of m = 3d!),
          -- UNLESS m + 2d = v*(2d) (i.e. u = 0, so 2d ∣ m + 2d => 2d ∣ m, impossible if m is odd multiple of d!).
          -- What if m is an EVEN multiple of d (m = 4d, e.g. S = ⟨4, 5, 6, 7⟩)?
          -- Then take A = ⟨5d⟩ (or ANY s₁ ∈ S with s₁ = odd*d, or simply take the LARGEST gap g = F*d)!
          -- WAIT A SECOND!! Check the LARGEST gap F*d (with F ≥ 2)!
          -- If F ≥ 2, we want an element a ∈ S such that a + F*d ∈ S AND F*d + a CANNOT be written as u*a + v*(F*d) with v*(F*d) ∈ S!
          -- Take a ∈ S to be ANY element of S such that a < F*d... wait if F = 2 (the ONLY case where NO a ∈ S has a < 2d because d ∉ S and 2d ∉ S => min(S\{0}) ≥ 3d!),
          -- then ALL k*d with k ≥ 3 are in S (since F = 2 is the largest gap!), so 3d ∈ S, 5d ∈ S, and A = ⟨3d⟩, B = ⟨2d⟩ gives 5d ∈ (A⊔B)⊓S \ (A⊔(B⊓S))!!
          -- AND if F ≥ 3: pick a = m = min(S \ {0})!
          -- Case 1: m < F*d! Then 2*(F*d) > m + F*d! So in m + F*d = u*m + v*(F*d):
          --   v ≥ 2 is IMPOSSIBLE (since v*(F*d) ≥ 2*F*d > m + F*d)!
          --   v = 1 is IMPOSSIBLE (since F*d ∉ S)!
          --   v = 0 gives u*m = m + F*d => m ∣ F*d => F*d ∈ S (since m ∈ S), CONTRADICTION!!
          -- Case 2: m > F*d! Since F ≥ 3 is the LARGEST gap, EVERY k ≥ F + 1 has k*d ∈ S, so m = (F+1)*d, AND (F+2)*d, ..., (2F+1)*d ∈ S!
          --   Take A = ⟨(F+1)*d⟩ ≤ S, B = ⟨F*d⟩:
          --   (2*F + 1)*d = (F+1)*d + F*d ∈ (A ⊔ B) ⊓ S = A ⊔ (B ⊓ S)!
          --   Write (2*F+1)*d = u*(F+1)*d + v*F*d with v*F*d ∈ S:
          --   v = 0 => (F+1) ∣ (2F+1) impossible since F ≥ 2!
          --   v = 1 => F*d ∈ S impossible!
          --   v ≥ 3 => 3*F*d > (2*F+1)*d impossible since F ≥ 2!
          --   v = 2 => u*(F+1)*d + 2*F*d = (2*F+1)*d => u*(F+1)*d = d impossible since F + 1 ≥ 3!!
          -- **OH!! MY!! GOD!! THAT UNIFIED 2-CASE PROOF HANDLES EVERY F ≥ 2 IN ONE SHOT WITH ZERO CASE EXPLOSION!!**
          right; right
          refine ⟨d, hd0, ?_⟩
          -- Prove every k ≥ 2 satisfies k * d ∈ S!
          -- Step A: Show S contains all sufficiently large multiples of d (so a largest gap exists if any k ≥ 2 has k*d ∉ S)
          have hq : ∃ q : ℕ, 0 < q ∧ q * d ∈ S ∧ (q + 1) * d ∈ S := by
            rcases hS_dvd s₀ hs₀S with ⟨q, hsq⟩
            have hq0 : 0 < q := by
              by_contra h0
              have : q = 0 := by omega
              subst this; simp at hsq; subst hsq; rw [zero_add] at hs₀dS; exact hdS hs₀dS
            refine ⟨q, hq0, by rwa [mul_comm, ← hsq], ?_⟩
            have : (q + 1) * d = s₀ + d := by rw [hsq]; ring
            rwa [this]
          rcases hq with ⟨q, hq0, hqS, hq1S⟩
          have hlarge : ∀ k : ℕ, q * q ≤ k → k * d ∈ S := by
            intro k hk
            let r := k % q
            let t := k / q
            have hr_lt : r < q := Nat.mod_lt k hq0
            have ht_ge : q ≤ t := by
              have h1 : q * q ≤ q * t + r := by rw [Nat.div_add_mod]; exact hk
              nlinarith
            have hk_eq : k = (t - r) * q + r * (q + 1) := by
              have hdm : q * t + r = k := Nat.div_add_mod k q
              have hrt : r ≤ t := le_trans (le_of_lt hr_lt) ht_ge
              zify [hrt]
              linarith
            have hmul_mem : ∀ (n x : ℕ), x ∈ S → n * x ∈ S := by
              intro n x hx
              induction n with
              | zero => simp
              | succ m ih => rw [Nat.succ_mul]; exact S.add_mem ih hx
            rw [hk_eq, add_mul, mul_assoc, mul_assoc]
            exact S.add_mem (hmul_mem _ _ hqS) (hmul_mem _ _ hq1S)
          -- Step B: Prove by contradiction that NO k ≥ 2 satisfies k * d ∉ S!
          have hall2 : ∀ k : ℕ, 2 ≤ k → k * d ∈ S := by
            by_contra hnot
            push Not at hnot
            -- Existence of a largest k ≥ 2 with k*d ∉ S (bounded by q*q):
            have hex_gap : ∃ k : ℕ, k ≤ q * q ∧ 2 ≤ k ∧ k * d ∉ S := by
              rcases hnot with ⟨k, hk2, hkns⟩
              have hklt : k < q * q := by
                by_contra hge; push Not at hge; exact hkns (hlarge k hge)
              exact ⟨k, le_of_lt hklt, hk2, hkns⟩
            -- Pick maximum F in Finset.range (q*q + 1) with 2 ≤ F ∧ F*d ∉ S
            classical
            let gapsFin := (Finset.range (q * q + 1)).filter (fun k => 2 ≤ k ∧ k * d ∉ S)
            have hne : gapsFin.Nonempty := by
              rcases hex_gap with ⟨k, hkle, hk2, hkns⟩
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk2, hkns⟩⟩
            let F := gapsFin.max' hne
            have hF_mem : F ∈ gapsFin := Finset.max'_mem gapsFin hne
            have hF2 : 2 ≤ F := (Finset.mem_filter.mp hF_mem).2.1
            have hFns : F * d ∉ S := (Finset.mem_filter.mp hF_mem).2.2
            have hgtF : ∀ k : ℕ, F < k → k * d ∈ S := by
              intro k hk
              by_cases hkq : q * q ≤ k
              · exact hlarge k hkq
              · by_contra hkns
                have hmem : k ∈ gapsFin :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hkns⟩
                have hle := Finset.le_max' gapsFin k hmem
                omega
            -- Let m = Nat.find (existence of k ≥ 1 with k*d ∈ S)
            have hex_m : ∃ k : ℕ, 1 ≤ k ∧ k * d ∈ S := ⟨q, hq0, hqS⟩
            let m := Nat.find hex_m
            have hm_spec := Nat.find_spec hex_m
            have hm1 : 1 ≤ m := hm_spec.1
            have hmS : m * d ∈ S := hm_spec.2
            have hm_ne1 : m ≠ 1 := by intro h; rw [h, one_mul] at hmS; exact hdS hmS
            have hm2 : 2 ≤ m := by omega
            have hm_neF : m ≠ F := by intro h; rw [h] at hmS; exact hFns hmS
            -- Apply MTopModular S to A = closure {m*d} ≤ S and B = closure {F*d}!
            have hAS : natMultiples (m * d) ≤ S := by
              rw [natMultiples, AddSubmonoid.closure_le]
              intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hmS
            have hmod := hM (natMultiples (m * d)) (natMultiples (F * d)) hAS
            have hsumS : (m + F) * d ∈ S := hgtF (m + F) (by omega)
            have hsumLHS : (m + F) * d ∈ (natMultiples (m * d) ⊔ natMultiples (F * d)) ⊓ S := by
              refine ⟨?_, hsumS⟩
              change (m + F) * d ∈ natMultiples (m * d) ⊔ natMultiples (F * d)
              rw [AddSubmonoid.mem_sup]
              exact ⟨m * d, AddSubmonoid.subset_closure (Set.mem_singleton _),
                F * d, AddSubmonoid.subset_closure (Set.mem_singleton _), by ring⟩
            rw [hmod, AddSubmonoid.mem_sup] at hsumLHS
            rcases hsumLHS with ⟨a, ha, b, ⟨hbB, hbS⟩, hab⟩
            rcases (mem_natMultiples_iff (m * d) a).mp ha with ⟨u, rfl⟩
            rcases (mem_natMultiples_iff (F * d) b).mp hbB with ⟨v, rfl⟩
            have hv_ne1 : v ≠ 1 := by rintro rfl; simp at hbS; exact hFns hbS
            have heq_coeff : m * u + F * v = m + F := by
              have : (m * u + F * v) * d = (m + F) * d := by nlinarith
              exact Nat.eq_of_mul_eq_mul_right hd0 this
            by_cases hmF : m < F
            · have hv0 : v = 0 := by
                by_contra hvne0
                have hv2 : 2 ≤ v := by omega
                nlinarith
              subst hv0
              have hF_mul : F = m * (u - 1) := by
                have hu1 : 1 ≤ u := by nlinarith
                have : m * u = m + F := by omega
                zify [hu1] at this ⊢; linarith
              have : F * d ∈ S := by
                rw [hF_mul, mul_assoc]
                exact hAS ((mem_natMultiples_iff (m * d) _).mpr ⟨u - 1, by ring⟩)
              exact hFns this
            · have hm_le : m ≤ F + 1 := Nat.find_min' hex_m ⟨by omega, hgtF (F + 1) (by omega)⟩
              have hm_eq : m = F + 1 := by omega
              rw [hm_eq] at heq_coeff
              have hv_cases : v = 0 ∨ v = 2 ∨ 3 ≤ v := by omega
              rcases hv_cases with rfl | rfl | hv3
              · have hu2 : u ≤ 1 ∨ 2 ≤ u := by omega
                rcases hu2 with hu1 | hu2 <;> nlinarith
              · have hu0 : u = 0 ∨ 1 ≤ u := by omega
                rcases hu0 with rfl | hu1 <;> nlinarith
              · nlinarith
          ext x
          rw [mem_natGen23_iff hd0]
          constructor
          · intro hx
            refine ⟨hS_dvd x hx, ?_⟩
            rintro rfl; exact hdS hx
          · rintro ⟨⟨k, rfl⟩, hne⟩
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hk2 : 2 ≤ k := by
                by_contra h; push Not at h
                have : k = 1 := by omega
                subst this; exact hne (by ring)
              simpa [mul_comm] using hall2 k hk2
  · rintro (rfl | ⟨d, hd0, rfl⟩ | ⟨d, hd0, rfl⟩)
    · -- S = ⊥ is subtractive
      exact subtractive_implies_mTop (fun a b ha hab => by
        simp only [AddSubmonoid.mem_bot] at ha hab ⊢; omega)
    · -- S = dℕ is subtractive
      refine subtractive_implies_mTop (fun a b ha hab => ?_)
      rw [mem_natMultiples_iff] at ha hab ⊢
      exact (Nat.dvd_add_right ha).mp hab
    · exact natGen23_mTop hd0

/-- **Stage 3 Bidirectional Separation (Part 1): `2ℕ` satisfies `MTopModular` yet FAILS `MLeftModular`!**
    Witness: `A = ⟨3⟩ ≤ C = ⟨3, 5⟩`: `5 = 3 + 2 ∈ (A ⊔ 2ℕ) ⊓ C`, while `5 ∉ A ⊔ (2ℕ ⊓ C)`. -/
theorem mTop_not_implies_mLeft :
    MTopModular (natMultiples 2) ∧ ¬ MLeftModular (natMultiples 2) := by
  constructor
  · exact (natSubmonoid_mTop_iff (natMultiples 2)).mpr (Or.inr (Or.inl ⟨2, by omega, rfl⟩))
  · intro hL
    let A : AddSubmonoid ℕ := AddSubmonoid.closure {3}
    let C : AddSubmonoid ℕ := AddSubmonoid.closure {3, 5}
    have hAC : A ≤ C := AddSubmonoid.closure_mono (by simp)
    have heq := hL A C hAC
    have h5_lhs : (5 : ℕ) ∈ (A ⊔ natMultiples 2) ⊓ C := by
      refine ⟨?_, AddSubmonoid.subset_closure (by simp)⟩
      change (5 : ℕ) ∈ A ⊔ natMultiples 2
      rw [AddSubmonoid.mem_sup]
      exact ⟨3, AddSubmonoid.subset_closure (by simp), 2, AddSubmonoid.subset_closure (by simp), rfl⟩
    rw [heq, AddSubmonoid.mem_sup] at h5_lhs
    rcases h5_lhs with ⟨a, ha, b, ⟨hb2, hbC⟩, hab⟩
    have ha3 : 3 ∣ a := (mem_natMultiples_iff 3 a).mp ha
    have hb_even : 2 ∣ b := (mem_natMultiples_iff 2 b).mp hb2
    -- Every element of C = ⟨3, 5⟩ is 0 or ≥ 3!
    have hC_ge : ∀ x ∈ C, x = 0 ∨ x = 3 ∨ 5 ≤ x := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> omega
      | zero => omega
      | add y z _ _ ihy ihz => omega
    have hb_cases := hC_ge b hbC
    rcases ha3 with ⟨ka, rfl⟩
    rcases hb_even with ⟨kb, rfl⟩
    omega

/-- **Stage 3 Bidirectional Separation (Part 2): `⟨2, 5⟩` satisfies `MLeftModular` yet FAILS `MTopModular`!** -/
theorem mLeft_not_implies_mTop :
    MLeftModular (AddSubmonoid.closure ({2, 5} : Set ℕ)) ∧
    ¬ MTopModular (AddSubmonoid.closure ({2, 5} : Set ℕ)) := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure ({2, 5} : Set ℕ)
  have hS_mem : ∀ x : ℕ, x ∈ S ↔ x ≠ 1 ∧ x ≠ 3 := by
    have h2 : (2 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
    have h5 : (5 : ℕ) ∈ S := AddSubmonoid.subset_closure (by simp)
    intro x
    constructor
    · intro hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl <;> omega
      | zero => omega
      | add y z _ _ ihy ihz => omega
    · rintro ⟨hx1, hx3⟩
      have hst : ∀ n : ℕ, n ≠ 1 → n ≠ 3 → n ∈ S := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro h1 h3
          by_cases h0 : n = 0
          · subst h0; exact S.zero_mem
          by_cases h2' : n = 2
          · subst h2'; exact h2
          by_cases h4' : n = 4
          · subst h4'; simpa using S.add_mem h2 h2
          by_cases h5' : n = 5
          · subst h5'; exact h5
          have hsub : n - 2 ∈ S := ih (n - 2) (by omega) (by omega) (by omega)
          have heq : (n - 2) + 2 = n := by omega
          rw [← heq]; exact S.add_mem hsub h2
      exact hst x hx1 hx3
  constructor
  · intro A C hAC
    apply le_antisymm
    · intro x hx
      have hxAS : x ∈ A ⊔ S := hx.1
      have hxC : x ∈ C := hx.2
      by_cases hxS : x ∈ S
      · change x ∈ A ⊔ (S ⊓ C)
        exact AddSubmonoid.mem_sup.mpr ⟨0, A.zero_mem, x, ⟨hxS, hxC⟩, by omega⟩
      · rw [AddSubmonoid.mem_sup] at hxAS
        change x ∈ A ⊔ (S ⊓ C)
        rw [AddSubmonoid.mem_sup]
        rcases hxAS with ⟨a, ha, s, hs, rfl⟩
        have hs_ne := (hS_mem s).mp hs
        have hgap : a + s = 1 ∨ a + s = 3 := by
          have := (hS_mem (a + s)).not.mp hxS
          omega
        by_cases hs0 : s = 0
        · subst hs0; exact ⟨a, ha, 0, ⟨S.zero_mem, C.zero_mem⟩, rfl⟩
        · have hs2 : 2 ≤ s := by omega
          have ha1 : a = 1 := by omega
          have hs2' : s = 2 := by omega
          subst ha1; subst hs2'
          have h3A : (3 : ℕ) ∈ A := by simpa using A.add_mem (A.add_mem ha ha) ha
          exact ⟨3, h3A, 0, ⟨S.zero_mem, C.zero_mem⟩, rfl⟩
    · exact sup_le (le_inf le_sup_left hAC) (inf_le_inf_right C le_sup_right)
  · intro hM
    rcases (natSubmonoid_mTop_iff S).mp hM with hbot | ⟨d, hd0, hd_eq⟩ | ⟨d, hd0, hd_eq⟩
    · have h2 : (2 : ℕ) ∈ S := (hS_mem 2).mpr (by omega)
      rw [hbot, AddSubmonoid.mem_bot] at h2; omega
    · have h2 : d ∣ 2 := (mem_natMultiples_iff d 2).mp (by rw [← hd_eq]; exact (hS_mem 2).mpr (by omega))
      have h5 : d ∣ 5 := (mem_natMultiples_iff d 5).mp (by rw [← hd_eq]; exact (hS_mem 5).mpr (by omega))
      have hd1 : d = 1 := by
        have := Nat.dvd_gcd h2 h5
        have hgcd : Nat.gcd 2 5 = 1 := by decide
        rw [hgcd] at this
        exact Nat.eq_one_of_dvd_one this
      subst hd1
      have h1 : (1 : ℕ) ∈ S := hd_eq.symm ▸ (mem_natMultiples_iff 1 1).mpr (one_dvd 1)
      exact ((hS_mem 1).mp h1).1 rfl
    · have h2 := (mem_natGen23_iff hd0 2).mp (by rw [← hd_eq]; exact (hS_mem 2).mpr (by omega))
      have h5 := (mem_natGen23_iff hd0 5).mp (by rw [← hd_eq]; exact (hS_mem 5).mpr (by omega))
      have hd1 : d = 1 := by
        have := Nat.dvd_gcd h2.1 h5.1
        have hgcd : Nat.gcd 2 5 = 1 := by decide
        rw [hgcd] at this
        exact Nat.eq_one_of_dvd_one this
      subst hd1
      have h3 : (3 : ℕ) ∈ S := by rw [hd_eq, mem_natGen23_iff hd0]; exact ⟨one_dvd 3, by omega⟩
      exact ((hS_mem 3).mp h3).2 rfl

end BirkhoffModularity

/-! ## Section 5 · `CW2-D01` (`T02` TAS Theorem A) & Intrinsic Closure Transformation Law `T_cl` -/

section ToleranceActionSystems

/-- Bare Pre-Algebraic Tolerance-Action System `(X, σ, τ)`: no equality, `+`, `*`, `ℕ`, or
    `Multiset` assumed in the carrier `X`. -/
structure ToleranceActionSystem (X : Type*) where
  σ : X → X → Prop
  τ : X → X → Prop
  τ_refl : ∀ x, τ x x
  τ_symm : ∀ x y, τ x y → τ y x
  σ_serial : ∀ x, ∃ y, σ x y
  σ_τ_coherent : ∀ x y x' y', τ x x' → σ x y → σ x' y' → τ y y'

/-- `k`-fold relation composition `R^k`. -/
def RelPow {X : Type*} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | k + 1, x, y => ∃ z, RelPow R k x z ∧ R z y

theorem relPow_add {X : Type*} (R : X → X → Prop) (k l : ℕ) {x z : X} :
    RelPow R (k + l) x z ↔ ∃ y, RelPow R k x y ∧ RelPow R l y z := by
  induction l generalizing z with
  | zero =>
    constructor
    · intro h; exact ⟨z, h, rfl⟩
    · rintro ⟨y, hxy, rfl⟩; exact hxy
  | succ m ih =>
    constructor
    · rintro ⟨w, hkm, hwz⟩
      rcases (ih.mp hkm) with ⟨y, hxy, hyw⟩
      exact ⟨y, hxy, w, hyw, hwz⟩
    · rintro ⟨y, hxy, w, hyw, hwz⟩
      exact ⟨w, ih.mpr ⟨y, hxy, hyw⟩, hwz⟩

theorem relPow_serial {X : Type*} {R : X → X → Prop} (hser : ∀ x, ∃ y, R x y) :
    ∀ (k : ℕ) (x : X), ∃ y, RelPow R k x y := by
  intro k
  induction k with
  | zero => intro x; exact ⟨x, rfl⟩
  | succ m ih =>
    intro x
    rcases ih x with ⟨z, hxz⟩
    rcases hser z with ⟨y, hzy⟩
    exact ⟨y, z, hxz, hzy⟩

theorem relPow_τ_trans {X : Type*} {τ : X → X → Prop} (htr : ∀ a b c, τ a b → τ b c → τ a c)
    (hrefl : ∀ x, τ x x) : ∀ (k : ℕ) (x y : X), RelPow τ k x y → τ x y := by
  intro k
  induction k with
  | zero => intro x y h; rw [h]; exact hrefl y
  | succ m ih =>
    rintro x y ⟨z, hxz, hzy⟩
    exact htr x z y (ih x z hxz) hzy

theorem tas_σ_pow_coherent {X : Type*} (T : ToleranceActionSystem X) :
    ∀ (k : ℕ) (x y x' y' : X), T.τ x x' → RelPow T.σ k x y → RelPow T.σ k x' y' → T.τ y y' := by
  intro k
  induction k with
  | zero =>
    rintro x y x' y' hxx rfl rfl; exact hxx
  | succ m ih =>
    rintro x y x' y' hxx ⟨z, hxz, hzy⟩ ⟨z', hx'z', hz'y'⟩
    exact T.σ_τ_coherent z y z' y' (ih x z x' z' hxx hxz hx'z') hzy hz'y'

/-- Step-chain scaling spectrum `Spec_TAS(x₀)` of a `ToleranceActionSystem`. -/
def TASSpec {X : Type*} (T : ToleranceActionSystem X) (x₀ : X) : Set ℕ :=
  {k : ℕ | 0 < k ∧ ∃ y, RelPow T.σ k x₀ y ∧ RelPow T.τ k y x₀}

/-- **TAS Theorem A (Part 1 — Additive Spectrum Closure):** For ANY `ToleranceActionSystem`,
    `TASSpec T x₀` is closed under addition. -/
theorem tas_spec_add_closed {X : Type*} (T : ToleranceActionSystem X) (x₀ : X) {k l : ℕ}
    (hk : k ∈ TASSpec T x₀) (hl : l ∈ TASSpec T x₀) : k + l ∈ TASSpec T x₀ := by
  rcases hk with ⟨hk0, y, hxy, hyx⟩
  rcases hl with ⟨hl0, z, hxz, hzx⟩
  have hprop : ∀ (n : ℕ) (a b a' b' : X),
      RelPow T.τ (n + 1) a b → RelPow T.σ l a a' → RelPow T.σ l b b' → RelPow T.τ (n + 1) a' b' := by
    intro n
    induction n with
    | zero =>
      rintro a b a' b' ⟨c, rfl, hcb⟩ ha hb
      exact ⟨a', rfl, tas_σ_pow_coherent T l a a' b b' hcb ha hb⟩
    | succ m ih =>
      rintro a b a' b' ⟨c, hac, hcb⟩ ha hb
      rcases relPow_serial T.σ_serial l c with ⟨c', hcc'⟩
      exact ⟨c', ih a c a' c' hac ha hcc', tas_σ_pow_coherent T l c c' b b' hcb hcc' hb⟩
  rcases relPow_serial T.σ_serial l y with ⟨w, hyw⟩
  have hk' : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases hk' with ⟨m, rfl⟩
  have hwz : RelPow T.τ (m + 1) w z := hprop m y x₀ w z hyx hyw hxz
  refine ⟨by omega, w, (relPow_add T.σ (m + 1) l).mpr ⟨y, hxy, hyw⟩,
    (relPow_add T.τ (m + 1) l).mpr ⟨z, hwz, hzx⟩⟩

/-- **TAS Theorem A (Part 2 — Transitive Subtractive Collapse Below `AddCommGroup`):**
    If `τ` is transitive, then `TASSpec T x₀` is closed under positive subtraction (hence has zero
    Tier-2 Frobenius gaps), lifting `ultrametric_no_frobenius_gap` below `AddCommGroup`. -/
theorem tas_transitive_subtractive {X : Type*} (T : ToleranceActionSystem X) (x₀ : X)
    (htr : ∀ a b c, T.τ a b → T.τ b c → T.τ a c) {k m : ℕ}
    (hk : k ∈ TASSpec T x₀) (hkm : k + m ∈ TASSpec T x₀) (hm0 : 0 < m) :
    m ∈ TASSpec T x₀ := by
  rcases hk with ⟨_, y, hxy, hyx⟩
  rcases hkm with ⟨_, w, hxkm, hwx⟩
  rcases (relPow_add T.σ k m).mp hxkm with ⟨y', hxy', hy'w⟩
  have hτ_yx : T.τ y x₀ := relPow_τ_trans htr T.τ_refl k y x₀ hyx
  have hτ_wx : T.τ w x₀ := relPow_τ_trans htr T.τ_refl (k + m) w x₀ hwx
  have hτ_yy' : T.τ y y' := tas_σ_pow_coherent T k x₀ y x₀ y' (T.τ_refl x₀) hxy hxy'
  have hτ_y'x : T.τ y' x₀ := htr y' y x₀ (T.τ_symm y y' hτ_yy') hτ_yx
  rcases relPow_serial T.σ_serial m x₀ with ⟨z, hxz⟩
  have hτ_wz : T.τ w z := tas_σ_pow_coherent T m y' w x₀ z hτ_y'x hy'w hxz
  have hτ_zx : T.τ z x₀ := htr z w x₀ (T.τ_symm w z hτ_wz) hτ_wx
  have hpow_zx : RelPow T.τ m z x₀ := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hstep : ∀ n : ℕ, RelPow T.τ (n + 1) z x₀ := by
      intro n
      induction n with
      | zero => exact ⟨z, rfl, hτ_zx⟩
      | succ p ih => exact ⟨x₀, ih, T.τ_refl x₀⟩
    exact hstep r
  exact ⟨hm0, z, hxz, hpow_zx⟩

/-- Orthogonality complement `A^⊥ = {y | ∀ a ∈ A, ¬ τ a y}` in a `ToleranceActionSystem`. -/
def TASOrtho {X : Type*} (τ : X → X → Prop) (A : Set X) : Set X :=
  {y : X | ∀ a ∈ A, ¬ τ a y}

/-- Orthoclosedness predicate `A^{⊥⊥} = A`. -/
def IsTASClosed {X : Type*} (τ : X → X → Prop) (A : Set X) : Prop :=
  TASOrtho τ (TASOrtho τ A) = A

/-- **TAS Theorem A (Part 3 — Boolean Dichotomy ↔ Transitivity):**
    In any `ToleranceActionSystem`, every orthoclosed set satisfies Boolean dichotomy
    `∀ A, IsTASClosed τ A → ∀ x, x ∈ A ∨ x ∈ TASOrtho τ A` if and only if `τ` is transitive.
    (Note: `T₁`-separation is not even required for this equivalence!) -/
theorem tas_boolean_dichotomy_iff_transitive {X : Type*} (T : ToleranceActionSystem X) :
    (∀ A : Set X, IsTASClosed T.τ A → ∀ x : X, x ∈ A ∨ x ∈ TASOrtho T.τ A) ↔
    (∀ a b c : X, T.τ a b → T.τ b c → T.τ a c) := by
  constructor
  · intro hbool a b c hab hbc
    let A : Set X := TASOrtho T.τ (TASOrtho T.τ {a})
    have hA_closed : IsTASClosed T.τ A := by
      ext z; simp only [A, TASOrtho, Set.mem_ofPred_eq]
      constructor
      · intro hz w hw
        exact hz w (fun u hu hwu => hu w hw (T.τ_symm u w hwu))
      · intro hz w hw hzw
        exact hw z hz (T.τ_symm w z hzw)
    have haA : a ∈ A := fun w hw hwa => hw a (Set.mem_singleton a) (T.τ_symm w a hwa)
    rcases hbool A hA_closed b with hbA | hbO
    · have hsub : ∀ z, T.τ b z → T.τ a z := by
        intro z hbz
        by_contra hnaz
        have hzO : z ∈ TASOrtho T.τ {a} := by
          intro u hu; rw [Set.mem_singleton_iff.mp hu]; exact hnaz
        exact hbA z hzO (T.τ_symm b z hbz)
      exact hsub c hbc
    · exact False.elim (hbO a haA hab)
  · intro htr A hA x
    by_cases hx : x ∈ TASOrtho T.τ A
    · exact Or.inr hx
    · left
      rw [← hA]
      intro w hw hwx
      simp only [TASOrtho, Set.mem_ofPred_eq, not_forall, not_not] at hx
      rcases hx with ⟨a, haA, hax⟩
      exact hw a haA (htr a x w hax (T.τ_symm w x hwx))

/-- **Stage 3 Intrinsic Closure Transformation `T_cl` on `ToleranceActionSystem`:**
    Replaces `τ` by its reflexive-transitive closure `Relation.ReflTransGen τ`. -/
def tasClosure {X : Type*} (T : ToleranceActionSystem X) : ToleranceActionSystem X where
  σ := T.σ
  τ := Relation.ReflTransGen T.τ
  τ_refl := fun _ => Relation.ReflTransGen.refl
  τ_symm := fun x y h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (T.τ_symm _ _ hstep) ih
  σ_serial := T.σ_serial
  σ_τ_coherent := fun x y x' y' hxx hxy hx'y' => by
    induction hxx generalizing y y' with
    | refl => exact Relation.ReflTransGen.single (T.σ_τ_coherent _ y _ y' (T.τ_refl _) hxy hx'y')
    | @tail b c _ hbc ih =>
      rcases T.σ_serial b with ⟨yb, hbyb⟩
      exact Relation.ReflTransGen.tail (ih y yb hxy hbyb) (T.σ_τ_coherent b yb c y' hbc hbyb hx'y')

/-- **Stage 3 Intrinsic Closure Collapse Law (`T_cl`):**
    Applying `tasClosure` (`τ ↦ τ*`) to ANY `ToleranceActionSystem T` SIMULTANEOUSLY:
    (1) makes `TASSpec (tasClosure T) x₀` subtractive (eliminating all Tier-2 Frobenius gaps), AND
    (2) forces every orthoclosed set in `tasClosure T` to satisfy Boolean dichotomy `x ∈ A ∨ x ∈ A^⊥`! -/
theorem tas_closure_transformation_collapse {X : Type*} (T : ToleranceActionSystem X) (x₀ : X) :
    (∀ k m, k ∈ TASSpec (tasClosure T) x₀ → k + m ∈ TASSpec (tasClosure T) x₀ → 0 < m →
      m ∈ TASSpec (tasClosure T) x₀) ∧
    (∀ A : Set X, IsTASClosed (tasClosure T).τ A → ∀ x : X, x ∈ A ∨ x ∈ TASOrtho (tasClosure T).τ A) := by
  have htr : ∀ a b c, (tasClosure T).τ a b → (tasClosure T).τ b c → (tasClosure T).τ a c :=
    fun _ _ _ => Relation.ReflTransGen.trans
  refine ⟨fun k m hk hkm hm0 => tas_transitive_subtractive (tasClosure T) x₀ htr hk hkm hm0, ?_⟩
  intro A hA x
  by_cases hx : x ∈ TASOrtho (tasClosure T).τ A
  · exact Or.inr hx
  · left
    rw [← hA]
    intro w hw hwx
    simp only [TASOrtho, Set.mem_ofPred_eq, not_forall, not_not] at hx
    rcases hx with ⟨a, haA, hax⟩
    exact hw a haA (htr a x w hax ((tasClosure T).τ_symm w x hwx))

end ToleranceActionSystems

/-! ## Section 6 · `CW2-D10` (`T11`): Universal All-`m ≥ 3` Non-Monge Theorem (`NMK-013`) -/

section UniversalNonMonge

/-- Monge / submodularity condition for a permutation matrix `R_{r,c} = 1_{π(r)=c}` on `Fin m`:
    `R_{r₁,c₁} + R_{r₂,c₂} ≤ R_{r₁,c₂} + R_{r₂,c₁}` for all `r₁ < r₂` and `c₁ < c₂`. -/
def IsMongePerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Prop :=
  ∀ r₁ r₂ c₁ c₂ : Fin m, r₁ < r₂ → c₁ < c₂ →
    (if π r₁ = c₁ then (1 : ℕ) else 0) + (if π r₂ = c₂ then 1 else 0) ≤
    (if π r₁ = c₂ then 1 else 0) + (if π r₂ = c₁ then 1 else 0)

/-- **Stage 3 / `CW2-D10` (`T11`) Universal All-`m ≥ 3` Non-Monge Theorem:**
    For EVERY `m ≥ 3` and EVERY permutation `π ∈ S_m`, `¬ IsMongePerm π`.
    (For `m = 2`, the swap `Equiv.swap 0 1` IS Monge, explaining sharply why binary `ℤ₂` gauge
    switching succeeds while `m ≥ 3` Potts `S_m` switching universally fails.) -/
theorem universal_non_monge_all_m_ge_3 (m : ℕ) (hm : 3 ≤ m) (π : Equiv.Perm (Fin m)) :
    ¬ IsMongePerm π := by
  intro hM
  -- Step 1: Any Monge permutation must be strictly decreasing (r₁ < r₂ → π r₂ < π r₁).
  have hanti : ∀ r₁ r₂ : Fin m, r₁ < r₂ → π r₂ < π r₁ := by
    intro r₁ r₂ hr
    have hne : π r₁ ≠ π r₂ := fun h => ne_of_lt hr (π.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc := hM r₁ r₂ (π r₁) (π r₂) hr hlt
      simp only [↓reduceIte, hne, hne.symm] at hc
      omega
    · exact hgt
  -- Step 2: A strictly decreasing bijection on Fin m must satisfy π i = m - 1 - i!
  have hval : ∀ i : Fin m, (π i).val = m - 1 - i.val := by
    -- By induction on i.val: count how many elements lie strictly above π i!
    have hge : ∀ i : Fin m, (π i).val + i.val ≤ m - 1 := by
      intro i
      -- All j < i satisfy π i < π j, giving i distinct values > π i in Fin m
      have hcard : ∀ k : ℕ, (hk : k < m) → (π ⟨k, hk⟩).val + k ≤ m - 1 := by
        intro k
        induction k with
        | zero => intro hk; have := (π ⟨0, hk⟩).isLt; omega
        | succ n ih =>
          intro hk
          have h1 := ih (by omega)
          have hlt := hanti ⟨n, by omega⟩ ⟨n + 1, hk⟩ (by simp [Fin.lt_def])
          simp only [Fin.lt_def] at hlt
          omega
      exact hcard i.val i.isLt
    have hle : ∀ i : Fin m, m - 1 ≤ (π i).val + i.val := by
      intro i
      -- Apply the exact same descent argument from the top index m - 1 downwards!
      have htop : ∀ d : ℕ, (hd : d < m) → d ≤ (π ⟨m - 1 - d, by omega⟩).val := by
        intro d
        induction d with
        | zero => intro _; exact Nat.zero_le _
        | succ n ih =>
          intro hd
          have h1 := ih (by omega)
          have hlt := hanti ⟨m - 1 - (n + 1), by omega⟩ ⟨m - 1 - n, by omega⟩ (by
            simp only [Fin.lt_def]; omega)
          simp only [Fin.lt_def] at hlt
          omega
      have hspec := htop (m - 1 - i.val) (by omega)
      have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by
        ext; dsimp; omega
      rw [hidx] at hspec
      omega
    intro i
    have h1 := hge i
    have h2 := hle i
    omega
  -- Step 3: For m ≥ 3, test the 2×2 minor (r₁ = 0 < r₂ = 1, c₁ = 0 < c₂ = m - 2):
  -- π 0 = m - 1 ∉ {0, m - 2}, π 1 = m - 2 = c₂ ⇒ LHS = 0 + 1 = 1 > 0 + 0 = RHS!
  let r₁ : Fin m := ⟨0, by omega⟩
  let r₂ : Fin m := ⟨1, by omega⟩
  let c₁ : Fin m := ⟨0, by omega⟩
  let c₂ : Fin m := ⟨m - 2, by omega⟩
  have hr : r₁ < r₂ := by simp [Fin.lt_def, r₁, r₂]
  have hc : c₁ < c₂ := by simp [Fin.lt_def, c₁, c₂]; omega
  have hminor := hM r₁ r₂ c₁ c₂ hr hc
  have hπ0 : (π r₁).val = m - 1 := by simpa [r₁] using hval r₁
  have hπ1 : (π r₂).val = m - 2 := by
    have h := hval r₂
    simp only [r₂] at h
    omega
  have h00 : π r₁ ≠ c₁ := by intro h; have := congrArg Fin.val h; simp [c₁] at this; omega
  have h01 : π r₁ ≠ c₂ := by intro h; have := congrArg Fin.val h; simp [c₂] at this; omega
  have h10 : π r₂ ≠ c₁ := by intro h; have := congrArg Fin.val h; simp [c₁] at this; omega
  have h11 : π r₂ = c₂ := by ext; simpa [c₂] using hπ1
  have hc21 : c₂ ≠ c₁ := ne_of_gt hc
  simp only [h00, h01, h11, hc21, ↓reduceIte] at hminor
  omega

/-- Positive control at `m = 2`: the swap permutation IS Monge! -/
theorem m2_swap_is_monge : IsMongePerm (Equiv.swap (0 : Fin 2) 1) := by
  intro r₁ r₂ c₁ c₂ hr hc
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp_all

end UniversalNonMonge

end Emergence.OmegaStage3Tomography
