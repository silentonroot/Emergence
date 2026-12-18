module

public import Emergence.F7Equivariant
public import Emergence.R3GlobalObstruction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # All-`R` Star-Hadamard Lift `B_R`, Zero-Trust `SymFlatTree`, and Unrestricted `F_7` `ustar` Cuts (`Emergence.SymFlatTreeAndStarHadamard`)

Machine-checked Lean 4 formalization of Captain Wave `CW-20261210-P37` Ranks 3 and 4 (incorporating
all adversarial red-team corrections: NO unchecked parity-skipping in `SymFlatTree`; explicit
`C_3`/`S_3` domain-invariance hypotheses on `F_7` symmetry-breaking cuts):

1. **All-`R` Star-Hadamard Lift `B_R` (`starHadamardRow`, `starHadamardMulQ`,
   `starHadamard_spans_sign_rows`, `starHadamard_integral_iff_half_DR`,
   `l1_torsion_radius_parity_upper`, `l1_torsion_radius_sharp`):**
   For every `R ≥ 1`, `B_R` has row `0 = (1, …, 1)` and row `i ≥ 1` equal to `-1` at col `i` and
   `+1` elsewhere.
   - Its `R` rows span all `2^R` sign vectors `{±1}^R` over `ℤ` (`starHadamard_spans_sign_rows`).
   - A rational vector `x : Fin R → ℚ` has `B_R x ∈ ℤ^R` iff `x ∈ (1/2) D_R`, i.e.,
     `∃ y : Fin R → ℤ, (∀ j, x j = y j / 2) ∧ Even (∑ j, y j)` (`starHadamard_integral_iff_half_DR`).
   - For every `R ≥ 2`, the exact `ℓ₁` torsion rounding radius of `Λ_R = (1/2) D_R` to both `ℤ^R`
     and `D_R^π` (prescribed sum parity `π`) is `⌊R / 2⌋` (`R / 2` in `Nat`), attained sharply by
     the vector with `2 * (R / 2)` entries equal to `1 / 2` and remaining entry (if `R` odd) `0`.
2. **Zero-Trust `SymFlatTree` Refutation Calculus (`SymFlatTree`, `symFlatTree_sound`,
   `reynolds_emptySlab_leaf`):**
   Inductive integer-infeasibility tree over arbitrary finite families `G` of maps preserving `S`
   (and `ℤ^d` by construction), with four sound rules: `infeasible`, `emptySlab`, `split`, and
   `weylBreak` (explicit orbit preservation + fundamental-domain cover; ZERO unchecked parity
   skipping).
3. **Unrestricted `F_7` `ustar` Exact Cuts & Lossless `C_3` / `S_3` `WeylBreak`
   (`f7_ustar_exact_values`, `f7_ustar_sum_678_eq_4k`, `f7_scale1_wlog_x8_eq_two`,
   `f7_scale1_wlog_x8_eq_two_and_x7_le_x6`):**
   - For ANY unrestricted scale-`k` `Counts.Cert` on any domain `D` containing `F7.ustar` (ZERO
     equivariance!), `C.value ustar 6 + C.value ustar 7 + C.value ustar 8 = 4 * k`,
     `C.value ustar 15 = C.value ustar 16 = C.value ustar 17 = k`, `C.value ustar 18 = 3 * k`,
     `C.value ustar 23 = 2 * k`, and all other 16 coordinates vanish identically.
   - Under explicit `C_3`-invariance of `D` (`∀ x, D x → D (F7.rot x)`), any scale-1 `Counts.Cert`
     on `D` transforms losslessly into one with `value ustar 8 = 2` (and `value ustar 6 + value ustar 7 = 2`).
   - Under explicit `S_3`-invariance of `D` (also invariant under `F7.rotT`), any scale-1 `Counts.Cert`
     transforms losslessly into one with `value ustar 8 = 2 ∧ value ustar 7 ≤ value ustar 6`. -/

@[expose] public section
namespace Emergence.SymFlatTreeAndStarHadamard

open Weighted Counts
open scoped BigOperators

/-! ## Section 1 · All-`R` Star-Hadamard Lift `B_R` and Exact `⌊R / 2⌋` Torsion Radius -/

section StarHadamard

/-- Entry `(i, j)` of the `R × R` Star-Hadamard matrix `B_R`: row `0` is all `+1`; row `i ≥ 1`
has `-1` at column `i` and `+1` elsewhere. -/
def starHadamardRow (R : Nat) (i j : Fin R) : Int :=
  if i.val = 0 then 1 else if i = j then -1 else 1

/-- Rational matrix-vector product `(B_R x)_i = ∑ j, B_R(i, j) * x_j`. -/
def starHadamardMulQ (R : Nat) (x : Fin R → ℚ) (i : Fin R) : ℚ :=
  ∑ j : Fin R, (starHadamardRow R i j : ℚ) * x j

/-- Every sign vector `s ∈ {±1}^R` is an exact integer linear combination of the `R` rows of `B_R`. -/
theorem starHadamard_spans_sign_rows {R : Nat} (hR : 1 ≤ R)
    (s : Fin R → Int) (hs : ∀ j : Fin R, s j = 1 ∨ s j = -1) :
    ∃ c : Fin R → Int, ∀ j : Fin R, (∑ i : Fin R, c i * starHadamardRow R i j) = s j := by
  let i0 : Fin R := ⟨0, by omega⟩
  -- Sign-normalize so `s0 = s i0 ∈ {1, -1}` and `t j = s0 * s j` has `t i0 = 1`.
  let s0 : Int := s i0
  let t : Fin R → Int := fun j => s0 * s j
  have hs0_sq : s0 * s0 = 1 := by rcases hs i0 with h | h <;> simp [s0, h]
  have ht0 : t i0 = 1 := by simp [t, s0, hs0_sq]
  have ht_sign : ∀ j : Fin R, t j = 1 ∨ t j = -1 := by
    intro j
    rcases hs i0 with h0 | h0 <;> rcases hs j with hj | hj <;> simp [t, s0, h0, hj]
  let ind : Fin R → Int := fun i => if i = i0 then 0 else if t i = -1 then 1 else 0
  let S : Int := ∑ i : Fin R, ind i
  let c : Fin R → Int := fun i => s0 * (if i = i0 then 1 - S else ind i)
  refine ⟨c, fun j => ?_⟩
  have hrow0 : ∀ r : Fin R, starHadamardRow R i0 r = 1 := fun r => by simp [starHadamardRow, i0]
  have hrow_ne : ∀ i r : Fin R, i ≠ i0 → starHadamardRow R i r = if i = r then -1 else 1 := by
    intro i r hne
    have hval : i.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [starHadamardRow, hval]
  have hsum_t : (∑ i : Fin R, (if i = i0 then 1 - S else ind i) * starHadamardRow R i j) = t j := by
    by_cases hj0 : j = i0
    · subst hj0
      have hterm : ∀ i : Fin R,
          (if i = i0 then 1 - S else ind i) * starHadamardRow R i i0 =
            if i = i0 then 1 - S else ind i := by
        intro i
        by_cases hi : i = i0
        · subst hi; simp [hrow0]
        · rw [hrow_ne i i0 hi]; simp [hi]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      rw [Finset.sum_ite, Finset.sum_const, Finset.filter_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ i0) h)]
      simp only [Finset.card_singleton, one_smul]
      have hSsplit : S = ind i0 + ∑ i ∈ Finset.univ.filter (fun i => ¬ i = i0), ind i := by
        unfold S
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        congr 1
        apply Finset.sum_congr
        · ext i; simp [Finset.mem_erase, Finset.mem_filter]
        · intro _ _; rfl
      have hind0 : ind i0 = 0 := by simp [ind]
      rw [hind0, zero_add] at hSsplit
      rw [← hSsplit, ht0]; ring
    · have hterm : ∀ i : Fin R,
          (if i = i0 then 1 - S else ind i) * starHadamardRow R i j =
            (if i = i0 then 1 - S else ind i) - (if i = j then 2 * ind j else 0) := by
        intro i
        by_cases hi0 : i = i0
        · subst hi0; simp [hrow0, Ne.symm hj0]
        · rw [hrow_ne i j hi0]
          by_cases hij : i = j
          · subst hij; simp [hi0]; ring
          · simp [hi0, hij]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin R, if i = i0 then 1 - S else ind i) = 1 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.filter_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ i0) h)]
        simp only [Finset.card_singleton, one_smul]
        have hSsplit : S = ind i0 + ∑ i ∈ Finset.univ.filter (fun i => ¬ i = i0), ind i := by
          unfold S
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          congr 1
          apply Finset.sum_congr
          · ext i; simp [Finset.mem_erase, Finset.mem_filter]
          · intro _ _; rfl
        have hind0 : ind i0 = 0 := by simp [ind]
        rw [hind0, zero_add] at hSsplit
        rw [← hSsplit]; ring
      have h2 : (∑ i : Fin R, if i = j then 2 * ind j else 0) = 2 * ind j := by simp
      rw [h1, h2]
      rcases ht_sign j with htj | htj
      · simp [ind, hj0, htj]
      · simp [ind, hj0, htj]
  calc (∑ i : Fin R, c i * starHadamardRow R i j)
      = ∑ i : Fin R, s0 * ((if i = i0 then 1 - S else ind i) * starHadamardRow R i j) := by
        apply Finset.sum_congr rfl; intro i _; dsimp only [c]; rw [mul_assoc]
    _ = s0 * ∑ i : Fin R, (if i = i0 then 1 - S else ind i) * starHadamardRow R i j := by
        rw [← Finset.mul_sum]
    _ = s0 * t j := by rw [hsum_t]
    _ = s j := by simp only [t, ← mul_assoc, hs0_sq, one_mul]

/-- Exact algebraic characterization of `Λ_R = B_R⁻¹(ℤ^R) = (1/2) D_R` for all `R ≥ 1`. -/
theorem starHadamard_integral_iff_half_DR {R : Nat} (hR : 1 ≤ R) (x : Fin R → ℚ) :
    (∀ i : Fin R, ∃ z : ℤ, starHadamardMulQ R x i = z) ↔
    (∃ y : Fin R → ℤ, (∀ j : Fin R, x j = (y j : ℚ) / 2) ∧ Even (∑ j : Fin R, y j)) := by
  let i0 : Fin R := ⟨0, by omega⟩
  have hrow0 : starHadamardMulQ R x i0 = ∑ j : Fin R, x j := by
    unfold starHadamardMulQ
    apply Finset.sum_congr rfl; intro j _
    simp [starHadamardRow, i0]
  have hrow_pos : ∀ i : Fin R, i ≠ i0 →
      starHadamardMulQ R x i = (∑ j : Fin R, x j) - 2 * x i := by
    intro i hi
    unfold starHadamardMulQ
    have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hdiff : (∑ j : Fin R, (starHadamardRow R i j : ℚ) * x j) =
        ∑ j : Fin R, (x j - if i = j then 2 * x j else 0) := by
      apply Finset.sum_congr rfl; intro j _
      by_cases hij : i = j
      · subst hij; simp [starHadamardRow, hval]; ring
      · simp [starHadamardRow, hval, hij]
    rw [hdiff, Finset.sum_sub_distrib]
    simp
  constructor
  · intro hint
    choose z hz using hint
    let y : Fin R → ℤ := fun j =>
      if j = i0 then 2 * z i0 - ∑ r ∈ Finset.univ.erase i0, (z i0 - z r)
      else z i0 - z j
    have hy_ne : ∀ j : Fin R, j ≠ i0 → x j = (y j : ℚ) / 2 := by
      intro j hj
      have h0 := hz i0
      have hi := hz j
      rw [hrow0] at h0
      rw [hrow_pos j hj] at hi
      simp only [y, hj, ↓reduceIte, Int.cast_sub]
      linarith
    have hy_sum : (∑ j : Fin R, y j) = 2 * z i0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : (∑ r ∈ Finset.univ.erase i0, y r) =
          ∑ r ∈ Finset.univ.erase i0, (z i0 - z r) := by
        apply Finset.sum_congr rfl; intro r hr
        have hne : r ≠ i0 := (Finset.mem_erase.mp hr).1
        simp [y, hne]
      rw [hrest]
      simp [y]
    refine ⟨y, ?_, ⟨z i0, by rw [hy_sum]; ring⟩⟩
    intro j
    by_cases hj : j = i0
    · subst hj
      have h0 := hz i0
      rw [hrow0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h0
      have hrestQ : (∑ r ∈ Finset.univ.erase i0, x r) =
          (∑ r ∈ Finset.univ.erase i0, ((z i0 - z r : ℤ) : ℚ)) / 2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro r hr
        have hne : r ≠ i0 := (Finset.mem_erase.mp hr).1
        have := hy_ne r hne
        simp only [y, hne, ↓reduceIte, div_eq_mul_inv] at this
        exact this
      rw [hrestQ] at h0
      simp only [Int.cast_sub] at h0
      simp only [y, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      linarith
    · exact hy_ne j hj
  · rintro ⟨y, hxy, ⟨m, hm⟩⟩
    have hsumQ : (∑ j : Fin R, x j) = (m : ℚ) := by
      have h1 : (∑ j : Fin R, x j) = (∑ j : Fin R, (y j : ℚ)) / 2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by rw [hxy j, div_eq_mul_inv]
      rw [h1, ← Int.cast_sum, hm, Int.cast_add]
      ring
    intro i
    by_cases hi : i = i0
    · subst hi; exact ⟨m, by rw [hrow0, hsumQ]⟩
    · refine ⟨m - y i, ?_⟩
      rw [hrow_pos i hi, hsumQ, hxy i, Int.cast_sub]
      ring

/-- **Exact `ℓ₁` Torsion Rounding Upper Bound (`ℤ^R` and `D_R^π`, `R ≥ 2`):**
Every `x ∈ Λ_R = (1/2) D_R` lies within `ℓ₁` distance `⌊R / 2⌋` of an integer vector `u ∈ ℤ^R`
of ANY prescribed coordinate-sum parity `π ∈ {0, 1}`! -/
theorem l1_torsion_radius_parity_upper {R : Nat} (hR : 2 ≤ R) (π : ℤ)
    {x : Fin R → ℚ} (hx : ∀ i : Fin R, ∃ z : ℤ, starHadamardMulQ R x i = z) :
    ∃ u : Fin R → ℤ, (∑ j : Fin R, u j) % 2 = π % 2 ∧
      (∑ j : Fin R, |x j - (u j : ℚ)|) ≤ ((R / 2 : Nat) : ℚ) := by
  obtain ⟨y, hxy, ⟨m, hm⟩⟩ := (starHadamard_integral_iff_half_DR (by omega) x).mp hx
  let oddSet : Finset (Fin R) := Finset.univ.filter fun j => y j % 2 ≠ 0
  -- Parity of `oddSet.card` equals `(∑ j, y j) % 2 = 0`, so `oddSet.card` is even!
  have hodd_even : oddSet.card % 2 = 0 := by
    have hmod : (∑ j : Fin R, y j) % 2 = (oddSet.card : ℤ) % 2 := by
      have hcard : (oddSet.card : ℤ) = ∑ j : Fin R, if y j % 2 ≠ 0 then (1 : ℤ) else 0 := by
        simp [oddSet]
      rw [hcard]
      have haux : ∀ s : Finset (Fin R),
          (∑ j ∈ s, y j) % 2 = (∑ j ∈ s, if y j % 2 ≠ 0 then (1 : ℤ) else 0) % 2 := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          split_ifs with h <;> omega
      exact haux Finset.univ
    omega
  have hodd_le : oddSet.card ≤ 2 * (R / 2) := by
    have hleR : oddSet.card ≤ R := by
      simpa using Finset.card_le_univ oddSet
    omega
  let u0 : Fin R → ℤ := fun j => y j / 2
  have hdist0 : ∀ j : Fin R, |x j - (u0 j : ℚ)| = if y j % 2 = 0 then 0 else (1 : ℚ) / 2 := by
    intro j
    rw [hxy j]
    by_cases he : y j % 2 = 0
    · have hy : (y j : ℚ) = 2 * ((y j / 2 : ℤ) : ℚ) := by
        exact_mod_cast (by omega : y j = 2 * (y j / 2))
      simp only [u0, he, ↓reduceIte]; rw [hy]; norm_num
    · have hy : (y j : ℚ) = 2 * ((y j / 2 : ℤ) : ℚ) + 1 := by
        exact_mod_cast (by omega : y j = 2 * (y j / 2) + 1)
      simp only [u0, he, ↓reduceIte]; rw [hy]
      have hsub : (2 * ((y j / 2 : ℤ) : ℚ) + 1) / 2 - ((y j / 2 : ℤ) : ℚ) = 1 / 2 := by ring
      rw [hsub]; norm_num
  have hsum0 : (∑ j : Fin R, |x j - (u0 j : ℚ)|) = (oddSet.card : ℚ) / 2 := by
    rw [Finset.sum_congr rfl fun j _ => hdist0 j]
    have : (∑ j : Fin R, if y j % 2 = 0 then (0 : ℚ) else 1 / 2) =
        ∑ j : Fin R, if y j % 2 ≠ 0 then (1 : ℚ) / 2 else 0 := by
      apply Finset.sum_congr rfl; intro j _
      by_cases h : y j % 2 = 0 <;> simp [h]
    rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change (oddSet.card : ℚ) * (1 / 2) = (oddSet.card : ℚ) / 2
    ring
  by_cases hpar : (∑ j : Fin R, u0 j) % 2 = π % 2
  · refine ⟨u0, hpar, ?_⟩
    rw [hsum0]
    have hleQ : (oddSet.card : ℚ) ≤ 2 * ((R / 2 : Nat) : ℚ) := by exact_mod_cast hodd_le
    linarith
  · by_cases hne : oddSet.Nonempty
    · -- Flip ONE half-integer coordinate `j0 ∈ oddSet` (`u0 j0 ↦ u0 j0 + 1`): distance unchanged, parity flips!
      obtain ⟨j0, hj0⟩ := hne
      have hj0_odd : y j0 % 2 ≠ 0 := (Finset.mem_filter.mp hj0).2
      let u : Fin R → ℤ := Function.update u0 j0 (u0 j0 + 1)
      have hsum_u : (∑ j : Fin R, u j) = (∑ j : Fin R, u0 j) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : (∑ j ∈ Finset.univ.erase j0, u j) = ∑ j ∈ Finset.univ.erase j0, u0 j := by
          apply Finset.sum_congr rfl; intro j hj
          simp [u, (Finset.mem_erase.mp hj).1]
        rw [hrest]; simp [u]; ring
      have hdist_u : ∀ j : Fin R, |x j - (u j : ℚ)| = |x j - (u0 j : ℚ)| := by
        intro j
        by_cases hj : j = j0
        · rcases hj with rfl
          simp only [hdist0 j, hj0_odd, ↓reduceIte]
          rw [hxy j]
          have hy : (y j : ℚ) = 2 * ((y j / 2 : ℤ) : ℚ) + 1 := by
            exact_mod_cast (by omega : y j = 2 * (y j / 2) + 1)
          simp only [u, Function.update_self, u0, Int.cast_add, Int.cast_one]
          rw [hy]
          have hsub : (2 * ((y j / 2 : ℤ) : ℚ) + 1) / 2 - (((y j / 2 : ℤ) : ℚ) + 1) = -(1 / 2) := by ring
          rw [hsub]; norm_num
        · simp [u, hj]
      refine ⟨u, by omega, ?_⟩
      rw [Finset.sum_congr rfl fun j _ => hdist_u j, hsum0]
      have hleQ : (oddSet.card : ℚ) ≤ 2 * ((R / 2 : Nat) : ℚ) := by exact_mod_cast hodd_le
      linarith
    · -- `oddSet = ∅` (`x` is already integral, distance `0`): flip coord `0` by `+1` → distance `1 ≤ R / 2` (since `R ≥ 2`)!
      let j0 : Fin R := ⟨0, by omega⟩
      have hj0_even : y j0 % 2 = 0 := by
        by_contra hodd
        exact hne ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩
      let u : Fin R → ℤ := Function.update u0 j0 (u0 j0 + 1)
      have hsum_u : (∑ j : Fin R, u j) = (∑ j : Fin R, u0 j) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hrest : (∑ j ∈ Finset.univ.erase j0, u j) = ∑ j ∈ Finset.univ.erase j0, u0 j := by
          apply Finset.sum_congr rfl; intro j hj
          simp [u, (Finset.mem_erase.mp hj).1]
        rw [hrest]; simp [u]; ring
      have hdist_u : (∑ j : Fin R, |x j - (u j : ℚ)|) = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have h0 : |x j0 - (u j0 : ℚ)| = 1 := by
          rw [hxy j0]
          have hy : (y j0 : ℚ) = 2 * ((y j0 / 2 : ℤ) : ℚ) := by
            exact_mod_cast (by omega : y j0 = 2 * (y j0 / 2))
          simp only [u, Function.update_self, u0, Int.cast_add, Int.cast_one]
          rw [hy]
          have hsub : 2 * ((y j0 / 2 : ℤ) : ℚ) / 2 - (((y j0 / 2 : ℤ) : ℚ) + 1) = -1 := by ring
          rw [hsub]; norm_num
        have hrest : (∑ j ∈ Finset.univ.erase j0, |x j - (u j : ℚ)|) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hne0 : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hev : y j % 2 = 0 := by
            by_contra hodd
            exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩⟩
          simp only [u, Function.update_of_ne hne0]
          simp [hdist0 j, hev]
        rw [h0, hrest, add_zero]
      refine ⟨u, by omega, ?_⟩
      rw [hdist_u]
      have h1 : (1 : Nat) ≤ R / 2 := by omega
      exact_mod_cast h1

/-- **Sharpness of the `⌊R / 2⌋` Torsion Radius for ALL `R ≥ 2`:**
There exists `x ∈ Λ_R = B_R⁻¹(ℤ^R)` whose `ℓ₁` distance to EVERY integer vector `u ∈ ℤ^R` is
at least `⌊R / 2⌋`. -/
theorem l1_torsion_radius_sharp {R : Nat} (hR : 2 ≤ R) :
    ∃ x : Fin R → ℚ,
      (∀ i : Fin R, ∃ z : ℤ, starHadamardMulQ R x i = z) ∧
      (∀ u : Fin R → ℤ, ((R / 2 : Nat) : ℚ) ≤ ∑ j : Fin R, |x j - (u j : ℚ)|) := by
  let y : Fin R → ℤ := fun j => if j.val < 2 * (R / 2) then 1 else 0
  let x : Fin R → ℚ := fun j => (y j : ℚ) / 2
  have hcard : (Finset.univ.filter fun j : Fin R => j.val < 2 * (R / 2)).card = 2 * (R / 2) := by
    have hle : 2 * (R / 2) ≤ R := by omega
    have hbij : (Finset.univ.filter fun j : Fin R => j.val < 2 * (R / 2)).card =
        (Finset.univ : Finset (Fin (2 * (R / 2)))).card := by
      refine Finset.card_bij (fun (j : Fin R) hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (2 * (R / 2)))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h
        have hv : a.val = b.val := congrArg (Fin.val : Fin (2 * (R / 2)) → Nat) h
        exact Fin.ext hv
      · intro b _
        refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hle⟩, ?_, Fin.ext rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsum_y : (∑ j : Fin R, y j) = ((2 * (R / 2) : Nat) : ℤ) := by
    simp only [y, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard]
    ring
  have hx_int : ∀ i : Fin R, ∃ z : ℤ, starHadamardMulQ R x i = z :=
    (starHadamard_integral_iff_half_DR (by omega) x).mpr
      ⟨y, fun _ => rfl, ⟨((R / 2 : Nat) : ℤ), by rw [hsum_y]; push_cast; ring⟩⟩
  refine ⟨x, hx_int, fun u => ?_⟩
  have hterm : ∀ j : Fin R,
      (if j.val < 2 * (R / 2) then (1 : ℚ) / 2 else 0) ≤ |x j - (u j : ℚ)| := by
    intro j
    split_ifs with hj
    · have hxj : x j = 1 / 2 := by simp [x, y, hj]
      rw [hxj]
      by_cases hu : u j ≤ 0
      · have huQ : (u j : ℚ) ≤ 0 := by exact_mod_cast hu
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hu1 : 1 ≤ u j := by omega
        have huQ : (1 : ℚ) ≤ (u j : ℚ) := by exact_mod_cast hu1
        rw [abs_of_nonpos (by linarith)]; linarith
    · exact abs_nonneg _
  calc ((R / 2 : Nat) : ℚ)
      = ((2 * (R / 2) : Nat) : ℚ) * (1 / 2) := by push_cast; ring
    _ = ∑ j : Fin R, if j.val < 2 * (R / 2) then (1 : ℚ) / 2 else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ j : Fin R, |x j - (u j : ℚ)| := Finset.sum_le_sum fun j _ => hterm j

end StarHadamard

/-! ## Section 2 · Zero-Trust `SymFlatTree` Refutation Calculus -/

section SymFlatTreeCalc

/-- Integer dot product `∑ i, c i * x i`. -/
def dotZ {d : Nat} (c x : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, c i * x i

/-- **Zero-Trust `SymFlatTree` Inductive Refutation Tree:**
Certifies that an integer lattice set `S : (Fin d → ℤ) → Prop` is empty using four sound rules:
- `infeasible`: direct proof of `∀ x, ¬ S x`;
- `emptySlab`: strict open integer slab `(k, k + 1)` on `dotZ c x`;
- `split`: exhaustive integer branching on `dotZ c x ∈ [lo, hi]`;
- `weylBreak`: orbit-preserving finite family `G` on `ℤ^d` (preserving `S` AND `ℤ^d` by type!)
  with an explicit fundamental-domain cover `Pcut`.
Note: NO unchecked parity-skipping constructor is permitted. -/
inductive SymFlatTree {d : Nat} : ((Fin d → ℤ) → Prop) → Prop where
  | infeasible {S : (Fin d → ℤ) → Prop}
      (h : ∀ x, ¬ S x) : SymFlatTree S
  | emptySlab {S : (Fin d → ℤ) → Prop} (c : Fin d → ℤ) (k : ℤ)
      (hlo : ∀ x, S x → (k : ℚ) < ((dotZ c x : ℤ) : ℚ))
      (hhi : ∀ x, S x → ((dotZ c x : ℤ) : ℚ) < ((k + 1 : ℤ) : ℚ)) : SymFlatTree S
  | split {S : (Fin d → ℤ) → Prop} (c : Fin d → ℤ) (lo hi : ℤ)
      (hlo : ∀ x, S x → lo ≤ dotZ c x)
      (hhi : ∀ x, S x → dotZ c x ≤ hi)
      (children : ∀ t : ℤ, lo ≤ t → t ≤ hi → SymFlatTree (fun x => S x ∧ dotZ c x = t)) :
      SymFlatTree S
  | weylBreak {S : (Fin d → ℤ) → Prop}
      (G : List ((Fin d → ℤ) → (Fin d → ℤ)))
      (Pcut : (Fin d → ℤ) → Prop)
      (hpres : ∀ g ∈ G, ∀ x, S x → S (g x))
      (hcover : ∀ x, S x → ∃ g ∈ G, Pcut (g x))
      (child : SymFlatTree (fun x => S x ∧ Pcut x)) :
      SymFlatTree S

/-- **Zero-Trust Soundness of `SymFlatTree`:**
Every valid `SymFlatTree S` unconditionally certifies `∀ x : Fin d → ℤ, ¬ S x`. -/
theorem symFlatTree_sound {d : Nat} {S : (Fin d → ℤ) → Prop} (T : SymFlatTree S) :
    ∀ x : Fin d → ℤ, ¬ S x := by
  induction T with
  | infeasible h => exact h
  | emptySlab c k hlo hhi =>
    intro x hx
    have h1 : k < dotZ c x := by exact_mod_cast hlo x hx
    have h2 : dotZ c x < k + 1 := by exact_mod_cast hhi x hx
    omega
  | split c lo hi hlo hhi _ ih =>
    intro x hx
    exact ih (dotZ c x) (hlo x hx) (hhi x hx) x ⟨hx, rfl⟩
  | weylBreak G Pcut hpres hcover _ ih =>
    intro x hx
    obtain ⟨g, hg, hcut⟩ := hcover x hx
    exact ih (g x) ⟨hpres g hg x hx, hcut⟩

/-- **Integer Reynolds Empty-Slab Leaf Helper:**
If a nonempty list `G` of `S`-preserving maps leaves `dotZ c` invariant and every `G`-average lies
in `(k, k + 1)`, then `SymFlatTree.emptySlab` discharges `S`. -/
theorem reynolds_emptySlab_leaf {d : Nat} {S : (Fin d → ℤ) → Prop}
    (G : List ((Fin d → ℤ) → (Fin d → ℤ))) (hG : G ≠ [])
    (c : Fin d → ℤ) (k : ℤ)
    (hinv : ∀ g ∈ G, ∀ x, S x → dotZ c (g x) = dotZ c x)
    (havg_lo : ∀ x, S x → (k : ℚ) < (G.map fun g => ((dotZ c (g x) : ℤ) : ℚ)).sum / (G.length : ℚ))
    (havg_hi : ∀ x, S x → (G.map fun g => ((dotZ c (g x) : ℤ) : ℚ)).sum / (G.length : ℚ) < ((k + 1 : ℤ) : ℚ)) :
    SymFlatTree S := by
  have hlen_pos : (0 : ℚ) < (G.length : ℚ) := by
    exact_mod_cast List.length_pos_of_ne_nil hG
  have hlen_ne : (G.length : ℚ) ≠ 0 := ne_of_gt hlen_pos
  have havg_eq : ∀ x, S x →
      (G.map fun g => ((dotZ c (g x) : ℤ) : ℚ)).sum / (G.length : ℚ) = ((dotZ c x : ℤ) : ℚ) := by
    intro x hx
    have hsum : ∀ (L : List ((Fin d → ℤ) → (Fin d → ℤ))),
        (∀ g ∈ L, dotZ c (g x) = dotZ c x) →
        (L.map fun g => ((dotZ c (g x) : ℤ) : ℚ)).sum = (L.length : ℚ) * ((dotZ c x : ℤ) : ℚ) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g gs ih =>
        intro hall
        have hg := hall g (by simp)
        have hgs := ih (fun g' hg' => hall g' (by simp [hg']))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          hg, hgs]
        ring
    rw [hsum G (fun g hg => hinv g hg x hx), mul_div_cancel_left₀ _ hlen_ne]
  exact SymFlatTree.emptySlab c k
    (fun x hx => by rw [← havg_eq x hx]; exact havg_lo x hx)
    (fun x hx => by rw [← havg_eq x hx]; exact havg_hi x hx)

end SymFlatTreeCalc

/-! ## Section 3 · Unrestricted `F_7` `ustar` Cuts & Lossless `C_3` / `S_3` `WeylBreak` -/

section F7UstarCuts

open Emergence.F7

private lemma ustar_geodesics_EG :
    distance alpha (pin L 0) ustar + distance alpha ustar (pin L 4) =
        distance alpha (pin L 0) (pin L 4) ∧
    distance alpha (pin L 0) ustar + distance alpha ustar (pin L 6) =
        distance alpha (pin L 0) (pin L 6) ∧
    distance alpha ustar (pin L 4) = 20 ∧
    distance alpha ustar (pin L 6) = 20 := by
  decide

private lemma f7_pinE_values :
    (pv 4 0 = 0 ∧ pv 4 1 = 0 ∧ pv 4 2 = 0 ∧ pv 4 3 = 2 ∧ pv 4 4 = 0 ∧ pv 4 5 = 0 ∧
     pv 4 6 = 0 ∧ pv 4 7 = 0 ∧ pv 4 8 = 0 ∧ pv 4 9 = 3 ∧ pv 4 10 = 0 ∧ pv 4 11 = 0 ∧
     pv 4 12 = 0 ∧ pv 4 13 = 0 ∧ pv 4 14 = 3 ∧ pv 4 15 = 0 ∧ pv 4 16 = 1 ∧ pv 4 17 = 0 ∧
     pv 4 18 = 3 ∧ pv 4 19 = 1 ∧ pv 4 20 = 0 ∧ pv 4 21 = 1 ∧ pv 4 22 = 4 ∧ pv 4 23 = 2) := by
  decide

private lemma f7_pinG_values :
    (pv 6 0 = 0 ∧ pv 6 1 = 0 ∧ pv 6 2 = 0 ∧ pv 6 3 = 0 ∧ pv 6 4 = 0 ∧ pv 6 5 = 2 ∧
     pv 6 6 = 0 ∧ pv 6 7 = 0 ∧ pv 6 8 = 0 ∧ pv 6 9 = 0 ∧ pv 6 10 = 3 ∧ pv 6 11 = 0 ∧
     pv 6 12 = 0 ∧ pv 6 13 = 3 ∧ pv 6 14 = 0 ∧ pv 6 15 = 1 ∧ pv 6 16 = 0 ∧ pv 6 17 = 0 ∧
     pv 6 18 = 3 ∧ pv 6 19 = 0 ∧ pv 6 20 = 1 ∧ pv 6 21 = 1 ∧ pv 6 22 = 4 ∧ pv 6 23 = 2) := by
  decide

private lemma f7_pinA_values :
    (pv 0 0 = 0 ∧ pv 0 1 = 0 ∧ pv 0 2 = 0 ∧ pv 0 3 = 0 ∧ pv 0 4 = 0 ∧ pv 0 5 = 0 ∧
     pv 0 6 = 2 ∧ pv 0 7 = 2 ∧ pv 0 8 = 2 ∧ pv 0 9 = 0 ∧ pv 0 10 = 0 ∧ pv 0 11 = 0 ∧
     pv 0 12 = 0 ∧ pv 0 13 = 0 ∧ pv 0 14 = 0 ∧ pv 0 15 = 1 ∧ pv 0 16 = 1 ∧ pv 0 17 = 1 ∧
     pv 0 18 = 3 ∧ pv 0 19 = 0 ∧ pv 0 20 = 0 ∧ pv 0 21 = 0 ∧ pv 0 22 = 0 ∧ pv 0 23 = 2) := by
  decide

private lemma f7_pinC_values :
    (pv 2 0 = 0 ∧ pv 2 1 = 2 ∧ pv 2 2 = 0 ∧ pv 2 3 = 0 ∧ pv 2 4 = 0 ∧ pv 2 5 = 0 ∧
     pv 2 6 = 0 ∧ pv 2 7 = 0 ∧ pv 2 8 = 0 ∧ pv 2 9 = 0 ∧ pv 2 10 = 0 ∧ pv 2 11 = 3 ∧
     pv 2 12 = 3 ∧ pv 2 13 = 0 ∧ pv 2 14 = 0 ∧ pv 2 15 = 0 ∧ pv 2 16 = 0 ∧ pv 2 17 = 1 ∧
     pv 2 18 = 3 ∧ pv 2 19 = 1 ∧ pv 2 20 = 1 ∧ pv 2 21 = 0 ∧ pv 2 22 = 4 ∧ pv 2 23 = 2) := by
  decide

private lemma f7_pinO_values : ∀ j : Fin 24, pv 7 j = 0 := by decide

private lemma f7_beta_core :
    beta 6 = 2 ∧ beta 7 = 2 ∧ beta 8 = 2 ∧
    beta 15 = 1 ∧ beta 16 = 1 ∧ beta 17 = 1 ∧ beta 18 = 3 ∧ beta 23 = 2 := by
  decide

/-- Pure-arithmetic core of the unrestricted `F_7` `ustar` exact coordinate equations (ZERO
equivariance hypotheses!). -/
private lemma ustar_unrestricted_arith {k : Nat}
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 : Nat}
    (b6 : x6 ≤ k * 2) (b7 : x7 ≤ k * 2) (b8 : x8 ≤ k * 2)
    (b15 : x15 ≤ k * 1) (b16 : x16 ≤ k * 1) (b17 : x17 ≤ k * 1) (b18 : x18 ≤ k * 3) (b23 : x23 ≤ k * 2)
    (hA : x0 + x1 + x2 + x3 + x4 + x5 +
          (k * 2 - x6) + (k * 2 - x7) + (k * 2 - x8) +
          x9 + x10 + x11 + x12 + x13 + x14 +
          (k * 1 - x15) + (k * 1 - x16) + (k * 1 - x17) + (k * 3 - x18) +
          x19 + x20 + x21 + x22 + (k * 2 - x23) = k * 2)
    (hO : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 +
          x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 +
          x19 + x20 + x21 + x22 + x23 = k * 12)
    (hC : x0 + (k * 2 - x1) + x2 + x3 + x4 + x5 + x6 + x7 + x8 +
          x9 + x10 + (k * 3 - x11) + (k * 3 - x12) + x13 + x14 +
          x15 + x16 + (k * 1 - x17) + (k * 3 - x18) +
          (k * 1 - x19) + (k * 1 - x20) + x21 + (k * 4 - x22) + (k * 2 - x23) = k * 20)
    (hE : x0 + x1 + x2 + (k * 2 - x3) + x4 + x5 + x6 + x7 + x8 +
          (k * 3 - x9) + x10 + x11 + x12 + x13 + (k * 3 - x14) +
          x15 + (k * 1 - x16) + x17 + (k * 3 - x18) +
          (k * 1 - x19) + x20 + (k * 1 - x21) + (k * 4 - x22) + (k * 2 - x23) = k * 20)
    (hG : x0 + x1 + x2 + x3 + x4 + (k * 2 - x5) + x6 + x7 + x8 +
          x9 + (k * 3 - x10) + x11 + x12 + (k * 3 - x13) + x14 +
          (k * 1 - x15) + x16 + x17 + (k * 3 - x18) +
          x19 + (k * 1 - x20) + (k * 1 - x21) + (k * 4 - x22) + (k * 2 - x23) = k * 20) :
    x6 + x7 + x8 = 4 * k ∧
    x15 = k ∧ x16 = k ∧ x17 = k ∧ x18 = 3 * k ∧ x23 = 2 * k ∧
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧
    x9 = 0 ∧ x10 = 0 ∧ x11 = 0 ∧ x12 = 0 ∧ x13 = 0 ∧ x14 = 0 ∧
    x19 = 0 ∧ x20 = 0 ∧ x21 = 0 ∧ x22 = 0 := by
  have hz : x0 + x1 + x2 + x3 + x4 + x5 + x9 + x10 + x11 + x12 + x13 + x14 + x19 + x20 + x21 + x22 = 0 := by
    clear hC hE hG; omega
  have hx0  : x0  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx1  : x1  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx2  : x2  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx3  : x3  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx4  : x4  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx5  : x5  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx9  : x9  = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx10 : x10 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx11 : x11 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx12 : x12 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx13 : x13 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx14 : x14 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx19 : x19 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx20 : x20 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx21 : x21 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  have hx22 : x22 = 0 := by clear hA hO hC hE hG b6 b7 b8 b15 b16 b17 b18 b23; omega
  subst hx0 hx1 hx2 hx3 hx4 hx5 hx9 hx10 hx11 hx12 hx13 hx14 hx19 hx20 hx21 hx22
  simp only [Nat.sub_zero, zero_add, add_zero] at hA hO hC hE hG
  have h17_18_23 : x17 = k ∧ x18 = 3 * k ∧ x23 = 2 * k := by clear hA hE hG; omega
  have h16 : x16 = k := by clear hA hC hG; omega
  have h15 : x15 = k := by clear hA hC hE; omega
  refine ⟨by clear hA hC hE hG; omega, h15, h16, h17_18_23.1, h17_18_23.2.1, h17_18_23.2.2,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma nat_dist_of_le {a b : Nat} (h : a ≤ b) : Nat.dist a b = b - a := by
  unfold Nat.dist; omega

private lemma nat_dist_zero_r (a : Nat) : Nat.dist a 0 = a := by
  simp [Nat.dist]

private lemma nat_dist_zero_l (a : Nat) : Nat.dist 0 a = a := by
  simp [Nat.dist]

/-- **Unrestricted `F_7` `ustar` Exact Coordinate Theorem (`f7_ustar_exact_values`):**
For ANY unrestricted scale-`k` `Counts.Cert` on ANY domain `D` containing `F7.ustar` (NO
equivariance assumed!), `x6 + x7 + x8 = 4 * k`, `x15 = x16 = x17 = k`, `x18 = 3 * k`,
`x23 = 2 * k`, and all 16 other coordinates vanish identically. -/
theorem f7_ustar_exact_values {D : X → Prop} {k : Nat}
    (C : Cert L R alpha beta D k) (hu : D ustar) :
    C.value ustar 6 + C.value ustar 7 + C.value ustar 8 = 4 * k ∧
    C.value ustar 15 = k ∧ C.value ustar 16 = k ∧ C.value ustar 17 = k ∧
    C.value ustar 18 = 3 * k ∧ C.value ustar 23 = 2 * k ∧
    (∀ j : Fin 24, j ∉ ({6, 7, 8, 15, 16, 17, 18, 23} : Finset (Fin 24)) → C.value ustar j = 0) := by
  obtain ⟨g1, g2, dA, dO, dC⟩ := ustar_geodesics
  obtain ⟨gE, gG, dE, dG⟩ := ustar_geodesics_EG
  obtain ⟨hA, hO⟩ := box_forced C 0 7 hu g1
  obtain ⟨-, hC⟩ := box_forced C 0 2 hu g2
  obtain ⟨-, hE⟩ := box_forced C 0 4 hu gE
  obtain ⟨-, hG⟩ := box_forced C 0 6 hu gG
  rw [dA] at hA; rw [dO] at hO; rw [dC] at hC; rw [dE] at hE; rw [dG] at hG
  have hb : ∀ j : Fin 24, C.value ustar j ≤ k * beta j := fun j => C.bound ustar hu j
  have hle_pv : ∀ c : Fin 8, ∀ j : Fin 24, pv c j ≠ 0 → C.value ustar j ≤ k * pv c j := by
    intro c j hnz
    have hEq : pv c j = beta j := by
      unfold pv at hnz ⊢; split_ifs at hnz ⊢ with h; rfl; exact absurd rfl hnz
    rw [hEq]; exact hb j
  -- Rewrite each `l1` into the 24-term sum with `k * pv c j - n j` or `n j`.
  have h_l1_pin_r : ∀ (c : Fin 8),
      l1 (C.value ustar) (C.value (pin L c)) =
        ∑ j : Fin 24, if pv c j = 0 then C.value ustar j else k * pv c j - C.value ustar j := by
    intro c; unfold l1
    apply Finset.sum_congr rfl; intro j _
    rw [pin_value C c j]
    split_ifs with hz
    · rw [hz, Nat.mul_zero, nat_dist_zero_r]
    · exact nat_dist_of_le (hle_pv c j hz)
  have h_l1_pin_l : ∀ (c : Fin 8),
      l1 (C.value (pin L c)) (C.value ustar) =
        ∑ j : Fin 24, if pv c j = 0 then C.value ustar j else k * pv c j - C.value ustar j := by
    intro c; unfold l1
    apply Finset.sum_congr rfl; intro j _
    rw [pin_value C c j]
    split_ifs with hz
    · rw [hz, Nat.mul_zero, nat_dist_zero_l]
    · rw [Nat.dist_comm]; exact nat_dist_of_le (hle_pv c j hz)
  rw [h_l1_pin_l 0, sum24] at hA
  rw [h_l1_pin_r 7, sum24] at hO
  rw [h_l1_pin_r 2, sum24] at hC
  rw [h_l1_pin_r 4, sum24] at hE
  rw [h_l1_pin_r 6, sum24] at hG
  have hpA := f7_pinA_values
  have hpC := f7_pinC_values
  have hpE := f7_pinE_values
  have hpG := f7_pinG_values
  have hpO := f7_pinO_values
  have hbc := f7_beta_core
  simp only [hpA.1, hpA.2.1, hpA.2.2.1, hpA.2.2.2.1, hpA.2.2.2.2.1, hpA.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, OfNat.ofNat_ne_zero] at hA
  simp only [hpO, ↓reduceIte] at hO
  simp only [hpC.1, hpC.2.1, hpC.2.2.1, hpC.2.2.2.1, hpC.2.2.2.2.1, hpC.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, OfNat.ofNat_ne_zero] at hC
  simp only [hpE.1, hpE.2.1, hpE.2.2.1, hpE.2.2.2.1, hpE.2.2.2.2.1, hpE.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, OfNat.ofNat_ne_zero] at hE
  simp only [hpG.1, hpG.2.1, hpG.2.2.1, hpG.2.2.2.1, hpG.2.2.2.2.1, hpG.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hpG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, OfNat.ofNat_ne_zero] at hG
  have b6  : C.value ustar 6  ≤ k * 2 := by simpa [hbc.1] using hb 6
  have b7  : C.value ustar 7  ≤ k * 2 := by simpa [hbc.2.1] using hb 7
  have b8  : C.value ustar 8  ≤ k * 2 := by simpa [hbc.2.2.1] using hb 8
  have b15 : C.value ustar 15 ≤ k * 1 := by simpa [hbc.2.2.2.1] using hb 15
  have b16 : C.value ustar 16 ≤ k * 1 := by simpa [hbc.2.2.2.2.1] using hb 16
  have b17 : C.value ustar 17 ≤ k * 1 := by simpa [hbc.2.2.2.2.2.1] using hb 17
  have b18 : C.value ustar 18 ≤ k * 3 := by simpa [hbc.2.2.2.2.2.2.1] using hb 18
  have b23 : C.value ustar 23 ≤ k * 2 := by simpa [hbc.2.2.2.2.2.2.2] using hb 23
  have hres := ustar_unrestricted_arith b6 b7 b8 b15 b16 b17 b18 b23 hA hO hC hE hG
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1, ?_⟩
  intro j hj
  rcases hres with ⟨_, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h9, h10, h11, h12, h13, h14, h19, h20, h21, h22⟩
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact absurd (by decide) hj
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact absurd (by decide) hj

/-- **Unrestricted `F_7` `ustar` Orbit-Sum Identity:**
`C.value ustar 6 + C.value ustar 7 + C.value ustar 8 = 4 * k` for ANY unrestricted `Counts.Cert`
on any domain containing `ustar`. -/
theorem f7_ustar_sum_678_eq_4k {D : X → Prop} {k : Nat}
    (C : Cert L R alpha beta D k) (hu : D ustar) :
    C.value ustar 6 + C.value ustar 7 + C.value ustar 8 = 4 * k :=
  (f7_ustar_exact_values C hu).1

private lemma rotT_ustar : rotT ustar = ustar := by
  funext i; revert i; decide

private lemma rho_bij : Function.Bijective rho := by
  refine ⟨?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | (revert hab; decide)
  · intro b; fin_cases b <;> first
      | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩
      | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩
      | exact ⟨8, by decide⟩ | exact ⟨9, by decide⟩ | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩
      | exact ⟨12, by decide⟩ | exact ⟨13, by decide⟩ | exact ⟨14, by decide⟩ | exact ⟨15, by decide⟩
      | exact ⟨16, by decide⟩ | exact ⟨17, by decide⟩ | exact ⟨18, by decide⟩ | exact ⟨19, by decide⟩
      | exact ⟨20, by decide⟩ | exact ⟨21, by decide⟩ | exact ⟨22, by decide⟩ | exact ⟨23, by decide⟩

private lemma rhoTau_bij : Function.Bijective rhoTau := by
  have hinv : ∀ j : Fin 24, rhoTau (rhoTau j) = j := by decide
  exact ⟨fun a b h => by have := congrArg rhoTau h; rwa [hinv, hinv] at this,
         fun b => ⟨rhoTau b, hinv b⟩⟩

private lemma piInv_bij : Function.Bijective piInv := by
  have h1 : ∀ i : Fin 20, piT (piInv i) = i := by decide
  have h2 : ∀ i : Fin 20, piInv (piT i) = i := by decide
  exact ⟨fun a b h => by have := congrArg piT h; rwa [h1, h1] at this,
         fun b => ⟨piT b, h2 b⟩⟩

private lemma piTau_bij : Function.Bijective piTau := by
  have hinv : ∀ i : Fin 20, piTau (piTau i) = i := by decide
  exact ⟨fun a b h => by have := congrArg piTau h; rwa [hinv, hinv] at this,
         fun b => ⟨piTau b, hinv b⟩⟩

private lemma pin_rho_iff (c : Fin 8) (j : Fin 24) :
    pin R (sigma c) (rho j) = pin R c j := by
  revert c j; decide

private lemma pin_rhoTau_iff (c : Fin 8) (j : Fin 24) :
    pin R (tauC c) (rhoTau j) = pin R c j := by
  revert c j; decide

/-- Transport an `F_7` certificate along the `C_3` rotation `(rot, rho)` on any `C_3`-invariant domain `D`. -/
def certRot {D : X → Prop} {k : Nat} (hD : ∀ x, D x → D (rot x))
    (C : Cert L R alpha beta D k) : Cert L R alpha beta D k where
  value x j := C.value (rot x) (rho j)
  pin_mem := C.pin_mem
  bound x hx j := by
    have hbeta : beta (rho j) = beta j := by revert j; decide
    rw [← hbeta]
    exact C.bound (rot x) (hD x hx) (rho j)
  boundary c j := by
    have hrotp : rot (pin L c) = pin L (sigma c) := rotation_symmetry.2.2.2.2.2.2.2.2 c
    have hbeta : beta (rho j) = beta j := by revert j; decide
    rw [hrotp, C.boundary (sigma c) (rho j), pin_rho_iff c j, hbeta]
  contracts x hx y hy := by
    have hl1 : l1 (fun j => C.value (rot x) (rho j)) (fun j => C.value (rot y) (rho j)) =
        l1 (C.value (rot x)) (C.value (rot y)) := by
      unfold l1
      exact Fintype.sum_bijective rho rho_bij _ _ (fun _ => rfl)
    have hd : distance alpha (rot x) (rot y) = distance alpha x y := by
      unfold distance rot
      refine Fintype.sum_bijective piInv piInv_bij _ _ fun i => ?_
      have halpha : alpha (piInv i) = alpha i := by revert i; decide
      rw [halpha]
    rw [hl1, ← hd]
    exact C.contracts (rot x) (hD x hx) (rot y) (hD y hy)

/-- Transport an `F_7` certificate along the involution `(rotT, rhoTau)` on any `rotT`-invariant domain `D`. -/
def certRotT {D : X → Prop} {k : Nat} (hD : ∀ x, D x → D (rotT x))
    (C : Cert L R alpha beta D k) : Cert L R alpha beta D k where
  value x j := C.value (rotT x) (rhoTau j)
  pin_mem := C.pin_mem
  bound x hx j := by
    have hbeta : beta (rhoTau j) = beta j := by revert j; decide
    rw [← hbeta]
    exact C.bound (rotT x) (hD x hx) (rhoTau j)
  boundary c j := by
    have hrotp : rotT (pin L c) = pin L (tauC c) :=
      involution_symmetry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c
    have hbeta : beta (rhoTau j) = beta j := by revert j; decide
    rw [hrotp, C.boundary (tauC c) (rhoTau j), pin_rhoTau_iff c j, hbeta]
  contracts x hx y hy := by
    have hl1 : l1 (fun j => C.value (rotT x) (rhoTau j)) (fun j => C.value (rotT y) (rhoTau j)) =
        l1 (C.value (rotT x)) (C.value (rotT y)) := by
      unfold l1
      exact Fintype.sum_bijective rhoTau rhoTau_bij _ _ (fun _ => rfl)
    have hd : distance alpha (rotT x) (rotT y) = distance alpha x y := by
      unfold distance rotT
      refine Fintype.sum_bijective piTau piTau_bij _ _ fun i => ?_
      have halpha : alpha (piTau i) = alpha i := by revert i; decide
      rw [halpha]
    rw [hl1, ← hd]
    exact C.contracts (rotT x) (hD x hx) (rotT y) (hD y hy)

/-- **Lossless `C_3` `WeylBreak` for Unrestricted Scale-1 `F_7` (`f7_scale1_wlog_x8_eq_two`):**
On ANY `C_3`-invariant domain `D` (`∀ x, D x → D (F7.rot x)`) containing `F7.ustar`, if a
scale-1 `Counts.Cert` exists, then one exists with `C'.value ustar 8 = 2` (and
`C'.value ustar 6 + C'.value ustar 7 = 2`). -/
theorem f7_scale1_wlog_x8_eq_two {D : X → Prop}
    (hu : D ustar) (hD_rot : ∀ x, D x → D (rot x))
    (C : Cert L R alpha beta D 1) :
    ∃ C' : Cert L R alpha beta D 1,
      C'.value ustar 8 = 2 ∧ C'.value ustar 6 + C'.value ustar 7 = 2 := by
  have hsum := f7_ustar_sum_678_eq_4k C hu
  have b6 : C.value ustar 6 ≤ 2 := by simpa [f7_beta_core.1] using C.bound ustar hu 6
  have b7 : C.value ustar 7 ≤ 2 := by simpa [f7_beta_core.2.1] using C.bound ustar hu 7
  have b8 : C.value ustar 8 ≤ 2 := by simpa [f7_beta_core.2.2.1] using C.bound ustar hu 8
  have hrho6 : rho 6 = 7 := by decide
  have hrho7 : rho 7 = 8 := by decide
  have hrho8 : rho 8 = 6 := by decide
  by_cases h8 : C.value ustar 8 = 2
  · exact ⟨C, h8, by omega⟩
  · by_cases h6 : C.value ustar 6 = 2
    · refine ⟨certRot hD_rot C, ?_, ?_⟩
      · simp only [certRot, rot_ustar, hrho8]; exact h6
      · simp only [certRot, rot_ustar, hrho6, hrho7]; omega
    · have h7 : C.value ustar 7 = 2 := by omega
      refine ⟨certRot hD_rot (certRot hD_rot C), ?_, ?_⟩
      · simp only [certRot, rot_ustar, hrho8, hrho6]; exact h7
      · simp only [certRot, rot_ustar, hrho6, hrho7, hrho8]; omega

/-- **Lossless `S_3` `WeylBreak` for Unrestricted Scale-1 `F_7`:**
On ANY `S_3`-invariant domain `D` (invariant under `F7.rot` and `F7.rotT`) containing `F7.ustar`,
if a scale-1 `Counts.Cert` exists, then one exists with `value ustar 8 = 2` and
`value ustar 7 ≤ value ustar 6`. -/
theorem f7_scale1_wlog_x8_eq_two_and_x7_le_x6 {D : X → Prop}
    (hu : D ustar)
    (hD_rot : ∀ x, D x → D (rot x))
    (hD_rotT : ∀ x, D x → D (rotT x))
    (C : Cert L R alpha beta D 1) :
    ∃ C' : Cert L R alpha beta D 1,
      C'.value ustar 8 = 2 ∧
      C'.value ustar 6 + C'.value ustar 7 = 2 ∧
      C'.value ustar 7 ≤ C'.value ustar 6 := by
  obtain ⟨C1, h8, h67⟩ := f7_scale1_wlog_x8_eq_two hu hD_rot C
  by_cases hle : C1.value ustar 7 ≤ C1.value ustar 6
  · exact ⟨C1, h8, h67, hle⟩
  · have ht6 : rhoTau 6 = 7 := by decide
    have ht7 : rhoTau 7 = 6 := by decide
    have ht8 : rhoTau 8 = 8 := by decide
    refine ⟨certRotT hD_rotT C1, ?_, ?_, ?_⟩
    · simp only [certRotT, rotT_ustar, ht8]; exact h8
    · simp only [certRotT, rotT_ustar, ht6, ht7]; omega
    · simp only [certRotT, rotT_ustar, ht6, ht7]; omega

end F7UstarCuts

end Emergence.SymFlatTreeAndStarHadamard
