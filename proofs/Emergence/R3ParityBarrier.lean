module

public import Emergence.ParityKirszbraun
public import Emergence.FractionalContraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The `R = 3` Parity Extension Barrier & Sharp `R = 4` Rounding Threshold (`Emergence.R3ParityBarrier`)

Machine-checked Lean 4 formalization of Phase XXXIV P4, mapping the exact dimensional staircase
`R ≤ 2 → R = 3 → R = 4` for `Mod2Balanced` contraction maps:

1. **4-Corner Average-Distance-`3/2` Pigeonhole Lemma (`r3_parity_corner_dist_lt_two`):**
   For ANY non-degenerate integer box `∏ j : Fin 3, [0, M j]` (`1 ≤ M 0 + M 1 + M 2`), ANY parity
   `π`, and ANY real point `y ∈ ∏ j, [0, M j]`, there exists an integer lattice point `c` in the
   box with `(c 0 + c 1 + c 2) % 2 = π % 2` and `∑ j : Fin 3, |y j - c j| < 2`.
2. **Exact 1-Point Real-to-Integer Parity Rounding in `ℝ³` (`r3_parity_real_to_int_step`):**
   Whenever a real point `y ∈ ∏ j : Fin 3, [0, M j]` lies inside a family of `ℓ₁` balls
   `∑ j, |y j - p j| ≤ r p` centered at parity-compatible integer points `p`
   (`(p 0 + p 1 + p 2 + r p) % 2 = π % 2`), there exists a parity-`π` integer point `c` in the
   box satisfying `l1 c p ≤ r p` for ALL `p` simultaneously.
3. **HEI 1-Point Real-to-Counts Extension at `R = 3` (`r3_mod2Balanced_one_step_real_to_counts`):**
   For ANY `Mod2Balanced` `R = 3` HEI (`1 ≤ k * (b' 0 + b' 1 + b' 2)`), any checkerboard-locked
   `Counts.Cert` on domain `D` that admits a real scale-`k` contraction extension to a new word `x`
   admits a checkerboard-locked integer `Counts.Cert` on `D ∪ {x}`.
4. **Sharpness of `ParityKirszbraun` at `R = 3` (`r3_pinLipschitz_not_sufficient_for_realCert`):**
   Unlike `R ≤ 2` (`ParityKirszbraun.r2_mod2Balanced_pinLipschitz_k1`), `Mod2Balanced` +
   `PinLipschitz` (even superbalanced!) no longer implies `RealCert` at `R = 3`: the explicit
   4-party reverse-MMI star (`L = ({0},{1},{2},{0,1,2})`, `R = ({0,1},{0,2},{1,2})`, `a = b' = 1`)
   is superbalanced and `Mod2Balanced`, yet admits NO `RealCert` and NO scale-`k` `Counts.Cert`.
5. **Sharpness of 1-Point Real-to-Integer Rounding at `R = 4` (`r4_one_point_real_to_int_fails`):**
   The `R ≤ 3` rounding theorem fails strictly at `R = 4`: the 8 even-parity corners of `{0,1}⁴`
   with radii `r_p = 2` are satisfied over `ℝ` by `(1/2, 1/2, 1/2, 1/2)`, yet admit NO integer
   point `c : Fin 4 → Nat` with `l1 c p ≤ 2` for all 8 even-parity corners. -/

@[expose] public section
namespace Emergence.R3ParityBarrier

open Weighted Counts ParityLocking Fractional
open scoped BigOperators

/-! ## Section 1 · 1D Cell Decomposition & 4-Corner Average-Distance-`3/2` Lemma -/

private lemma unit_cell_of_mem_box (M : Nat) (y : ℝ) (h0 : 0 ≤ y) (hM : y ≤ (M : ℝ)) :
    ∃ n u : Nat,
      u ≤ 1 ∧
      (M = 0 → u = 0) ∧
      (0 < M → u = 1) ∧
      n + u ≤ M ∧
      (n : ℝ) ≤ y ∧
      y ≤ ((n + u : Nat) : ℝ) := by
  by_cases hMz : M = 0
  · refine ⟨0, 0, by omega, fun _ => rfl, fun h => by omega, by omega, ?_, ?_⟩
    · simpa using h0
    · simpa [hMz] using hM
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hMz
    by_cases hlt : y < (M : ℝ)
    · refine ⟨⌊y⌋₊, 1, le_rfl, fun h => by omega, fun _ => rfl, ?_, ?_, ?_⟩
      · have h1 : ⌊y⌋₊ < M := (Nat.floor_lt h0).mpr hlt
        omega
      · exact Nat.floor_le h0
      · push_cast; exact le_of_lt (Nat.lt_floor_add_one y)
    · have heq : y = (M : ℝ) := le_antisymm hM (not_lt.mp hlt)
      refine ⟨M - 1, 1, le_rfl, fun h => by omega, fun _ => rfl, by omega, ?_, ?_⟩
      · rw [heq]; exact_mod_cast (by omega : M - 1 ≤ M)
      · rw [heq]; exact_mod_cast (by omega : M ≤ M - 1 + 1)

private lemma abs_sub_cell_zero {n : Nat} {y : ℝ} (hlo : (n : ℝ) ≤ y) :
    |y - ((n + 0 : Nat) : ℝ)| = y - (n : ℝ) := by
  simp only [Nat.add_zero]; exact abs_of_nonneg (by linarith)

private lemma abs_sub_cell_one {n : Nat} {y : ℝ} (hhi : y ≤ ((n + 1 : Nat) : ℝ)) :
    |y - ((n + 1 : Nat) : ℝ)| = ((n + 1 : Nat) : ℝ) - y := by
  rw [abs_of_nonpos (by linarith)]; ring

/-- **4-Corner Average-Distance-`3/2` Pigeonhole Lemma (`r3_parity_corner_dist_lt_two`):**
Inside any non-degenerate box `∏ j : Fin 3, [0, M j]` (`1 ≤ M 0 + M 1 + M 2`), every real point `y`
lies at `ℓ₁`-distance strictly less than `2` from some lattice point `c` in the box of prescribed
coordinate-sum parity `π`. -/
theorem r3_parity_corner_dist_lt_two
    (M : Fin 3 → Nat) (hM_pos : 1 ≤ M 0 + M 1 + M 2) (π : Nat)
    (y : Fin 3 → ℝ) (hy : ∀ j : Fin 3, 0 ≤ y j ∧ y j ≤ (M j : ℝ)) :
    ∃ c : Fin 3 → Nat,
      (∀ j : Fin 3, c j ≤ M j) ∧
      (c 0 + c 1 + c 2) % 2 = π % 2 ∧
      |y 0 - (c 0 : ℝ)| + |y 1 - (c 1 : ℝ)| + |y 2 - (c 2 : ℝ)| < 2 := by
  obtain ⟨n0, u0, hu0_le, hu0_z, hu0_p, h0_box, h0_lo, h0_hi⟩ :=
    unit_cell_of_mem_box (M 0) (y 0) (hy 0).1 (hy 0).2
  obtain ⟨n1, u1, hu1_le, hu1_z, hu1_p, h1_box, h1_lo, h1_hi⟩ :=
    unit_cell_of_mem_box (M 1) (y 1) (hy 1).1 (hy 1).2
  obtain ⟨n2, u2, hu2_le, hu2_z, hu2_p, h2_box, h2_lo, h2_hi⟩ :=
    unit_cell_of_mem_box (M 2) (y 2) (hy 2).1 (hy 2).2
  have hu_pos : 1 ≤ u0 + u1 + u2 := by
    by_contra h
    have hz0 : M 0 = 0 := by by_contra hm; have := hu0_p (Nat.pos_of_ne_zero hm); omega
    have hz1 : M 1 = 0 := by by_contra hm; have := hu1_p (Nat.pos_of_ne_zero hm); omega
    have hz2 : M 2 = 0 := by by_contra hm; have := hu2_p (Nat.pos_of_ne_zero hm); omega
    omega
  -- Helper: evaluate a corner `![n0 + d0, n1 + d1, n2 + d2]` with `d_j ≤ u_j`
  have mk_corner : ∀ d0 d1 d2 : Nat, d0 ≤ u0 → d1 ≤ u1 → d2 ≤ u2 →
      (n0 + d0 + (n1 + d1) + (n2 + d2)) % 2 = π % 2 →
      |y 0 - ((n0 + d0 : Nat) : ℝ)| + |y 1 - ((n1 + d1 : Nat) : ℝ)| + |y 2 - ((n2 + d2 : Nat) : ℝ)| < 2 →
      ∃ c : Fin 3 → Nat, (∀ j, c j ≤ M j) ∧ (c 0 + c 1 + c 2) % 2 = π % 2 ∧
        |y 0 - (c 0 : ℝ)| + |y 1 - (c 1 : ℝ)| + |y 2 - (c 2 : ℝ)| < 2 := by
    intro d0 d1 d2 hd0 hd1 hd2 hpar hdist
    refine ⟨![n0 + d0, n1 + d1, n2 + d2], ?_, by simpa using hpar, by simpa using hdist⟩
    intro j; fin_cases j <;> simp <;> omega
  -- Case split on `(u0, u1, u2) ∈ {0, 1}³ \ {(0,0,0)}` and parity of `n0 + n1 + n2` vs `π`
  have hu0_cases : u0 = 0 ∨ u0 = 1 := by omega
  have hu1_cases : u1 = 0 ∨ u1 = 1 := by omega
  have hu2_cases : u2 = 0 ∨ u2 = 1 := by omega
  have hpar_cases : (n0 + n1 + n2) % 2 = π % 2 ∨ (n0 + n1 + n2 + 1) % 2 = π % 2 := by omega
  rcases hu0_cases with rfl | rfl <;> rcases hu1_cases with rfl | rfl <;> rcases hu2_cases with rfl | rfl
  · omega -- (0,0,0) impossible since `1 ≤ u0 + u1 + u2`
  · -- (0, 0, 1): y0 = n0, y1 = n1, y2 ∈ [n2, n2+1]
    have hy0 : y 0 = (n0 : ℝ) := le_antisymm (by simpa using h0_hi) h0_lo
    have hy1 : y 1 = (n1 : ℝ) := le_antisymm (by simpa using h1_hi) h1_lo
    rcases hpar_cases with hp | hp
    · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [hy0, hy1, abs_sub_cell_zero h2_lo]; simp; push_cast at h2_hi; linarith
    · apply mk_corner 0 0 1 (by omega) (by omega) (by omega) (by omega)
      rw [hy0, hy1, abs_sub_cell_one h2_hi]; simp; linarith
  · -- (0, 1, 0)
    have hy0 : y 0 = (n0 : ℝ) := le_antisymm (by simpa using h0_hi) h0_lo
    have hy2 : y 2 = (n2 : ℝ) := le_antisymm (by simpa using h2_hi) h2_lo
    rcases hpar_cases with hp | hp
    · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [hy0, hy2, abs_sub_cell_zero h1_lo]; simp; push_cast at h1_hi; linarith
    · apply mk_corner 0 1 0 (by omega) (by omega) (by omega) (by omega)
      rw [hy0, hy2, abs_sub_cell_one h1_hi]; simp; linarith
  · -- (0, 1, 1): 2 matching corners, distance sum = 2 => min ≤ 1 < 2
    have hy0 : y 0 = (n0 : ℝ) := le_antisymm (by simpa using h0_hi) h0_lo
    push_cast at h1_hi h2_hi
    rcases hpar_cases with hp | hp
    · by_cases hlt : (y 1 - (n1 : ℝ)) + (y 2 - (n2 : ℝ)) < 2
      · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy0, abs_sub_cell_zero h1_lo, abs_sub_cell_zero h2_lo]; simp; linarith
      · apply mk_corner 0 1 1 (by omega) (by omega) (by omega) (by omega)
        rw [hy0, abs_sub_cell_one (by push_cast; linarith), abs_sub_cell_one (by push_cast; linarith)]
        simp; linarith
    · by_cases hlt : ((n1 : ℝ) + 1 - y 1) + (y 2 - (n2 : ℝ)) < 2
      · apply mk_corner 0 1 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy0, abs_sub_cell_one (by push_cast; linarith), abs_sub_cell_zero h2_lo]
        simp; linarith
      · apply mk_corner 0 0 1 (by omega) (by omega) (by omega) (by omega)
        rw [hy0, abs_sub_cell_zero h1_lo, abs_sub_cell_one (by push_cast; linarith)]
        simp; linarith
  · -- (1, 0, 0)
    have hy1 : y 1 = (n1 : ℝ) := le_antisymm (by simpa using h1_hi) h1_lo
    have hy2 : y 2 = (n2 : ℝ) := le_antisymm (by simpa using h2_hi) h2_lo
    rcases hpar_cases with hp | hp
    · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [hy1, hy2, abs_sub_cell_zero h0_lo]; simp; push_cast at h0_hi; linarith
    · apply mk_corner 1 0 0 (by omega) (by omega) (by omega) (by omega)
      rw [hy1, hy2, abs_sub_cell_one h0_hi]; simp; linarith
  · -- (1, 0, 1)
    have hy1 : y 1 = (n1 : ℝ) := le_antisymm (by simpa using h1_hi) h1_lo
    push_cast at h0_hi h2_hi
    rcases hpar_cases with hp | hp
    · by_cases hlt : (y 0 - (n0 : ℝ)) + (y 2 - (n2 : ℝ)) < 2
      · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy1, abs_sub_cell_zero h0_lo, abs_sub_cell_zero h2_lo]; simp; linarith
      · apply mk_corner 1 0 1 (by omega) (by omega) (by omega) (by omega)
        rw [hy1, abs_sub_cell_one (by push_cast; linarith), abs_sub_cell_one (by push_cast; linarith)]
        simp; linarith
    · by_cases hlt : ((n0 : ℝ) + 1 - y 0) + (y 2 - (n2 : ℝ)) < 2
      · apply mk_corner 1 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy1, abs_sub_cell_one (by push_cast; linarith), abs_sub_cell_zero h2_lo]
        simp; linarith
      · apply mk_corner 0 0 1 (by omega) (by omega) (by omega) (by omega)
        rw [hy1, abs_sub_cell_zero h0_lo, abs_sub_cell_one (by push_cast; linarith)]
        simp; linarith
  · -- (1, 1, 0)
    have hy2 : y 2 = (n2 : ℝ) := le_antisymm (by simpa using h2_hi) h2_lo
    push_cast at h0_hi h1_hi
    rcases hpar_cases with hp | hp
    · by_cases hlt : (y 0 - (n0 : ℝ)) + (y 1 - (n1 : ℝ)) < 2
      · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy2, abs_sub_cell_zero h0_lo, abs_sub_cell_zero h1_lo]; simp; linarith
      · apply mk_corner 1 1 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy2, abs_sub_cell_one (by push_cast; linarith), abs_sub_cell_one (by push_cast; linarith)]
        simp; linarith
    · by_cases hlt : ((n0 : ℝ) + 1 - y 0) + (y 1 - (n1 : ℝ)) < 2
      · apply mk_corner 1 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy2, abs_sub_cell_one (by push_cast; linarith), abs_sub_cell_zero h1_lo]
        simp; linarith
      · apply mk_corner 0 1 0 (by omega) (by omega) (by omega) (by omega)
        rw [hy2, abs_sub_cell_zero h0_lo, abs_sub_cell_one (by push_cast; linarith)]
        simp; linarith
  · -- (1, 1, 1): 4 matching corners, distance sum = 6 => min ≤ 3/2 < 2!
    set f0 : ℝ := y 0 - (n0 : ℝ)
    set f1 : ℝ := y 1 - (n1 : ℝ)
    set f2 : ℝ := y 2 - (n2 : ℝ)
    have h0_hi' : y 0 ≤ ((n0 + 1 : Nat) : ℝ) := h0_hi
    have h1_hi' : y 1 ≤ ((n1 + 1 : Nat) : ℝ) := h1_hi
    have h2_hi' : y 2 ≤ ((n2 + 1 : Nat) : ℝ) := h2_hi
    rcases hpar_cases with hp | hp
    · by_cases h1 : f0 + f1 + f2 < 2
      · apply mk_corner 0 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [abs_sub_cell_zero h0_lo, abs_sub_cell_zero h1_lo, abs_sub_cell_zero h2_lo]
        simpa [f0, f1, f2] using h1
      · by_cases h2 : (1 - f0) + (1 - f1) + f2 < 2
        · apply mk_corner 1 1 0 (by omega) (by omega) (by omega) (by omega)
          rw [abs_sub_cell_one h0_hi', abs_sub_cell_one h1_hi', abs_sub_cell_zero h2_lo]
          push_cast; linarith
        · by_cases h3 : (1 - f0) + f1 + (1 - f2) < 2
          · apply mk_corner 1 0 1 (by omega) (by omega) (by omega) (by omega)
            rw [abs_sub_cell_one h0_hi', abs_sub_cell_zero h1_lo, abs_sub_cell_one h2_hi']
            push_cast; linarith
          · apply mk_corner 0 1 1 (by omega) (by omega) (by omega) (by omega)
            rw [abs_sub_cell_zero h0_lo, abs_sub_cell_one h1_hi', abs_sub_cell_one h2_hi']
            push_cast; linarith
    · by_cases h1 : (1 - f0) + f1 + f2 < 2
      · apply mk_corner 1 0 0 (by omega) (by omega) (by omega) (by omega)
        rw [abs_sub_cell_one h0_hi', abs_sub_cell_zero h1_lo, abs_sub_cell_zero h2_lo]
        push_cast; linarith
      · by_cases h2 : f0 + (1 - f1) + f2 < 2
        · apply mk_corner 0 1 0 (by omega) (by omega) (by omega) (by omega)
          rw [abs_sub_cell_zero h0_lo, abs_sub_cell_one h1_hi', abs_sub_cell_zero h2_lo]
          push_cast; linarith
        · by_cases h3 : f0 + f1 + (1 - f2) < 2
          · apply mk_corner 0 0 1 (by omega) (by omega) (by omega) (by omega)
            rw [abs_sub_cell_zero h0_lo, abs_sub_cell_zero h1_lo, abs_sub_cell_one h2_hi']
            push_cast; linarith
          · apply mk_corner 1 1 1 (by omega) (by omega) (by omega) (by omega)
            rw [abs_sub_cell_one h0_hi', abs_sub_cell_one h1_hi', abs_sub_cell_one h2_hi']
            push_cast; linarith

/-! ## Section 2 · Exact 1-Point Real-to-Integer Parity Rounding in `ℝ³` -/

private lemma nat_dist_real_eq (a b : Nat) : (Nat.dist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold Nat.dist
  by_cases h : b ≤ a
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    have : a - b + (b - a) = a - b := by omega
    rw [this, Nat.cast_sub h]
  · have hlt : a ≤ b := by omega
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlt)), neg_sub]
    have : a - b + (b - a) = b - a := by omega
    rw [this, Nat.cast_sub hlt]

private lemma nat_dist_mod_two (a b : Nat) : Nat.dist a b % 2 = (a + b) % 2 := by
  unfold Nat.dist; omega

private lemma l1_fin3_mod_two (c p : Fin 3 → Nat) :
    l1 c p % 2 = (c 0 + c 1 + c 2 + (p 0 + p 1 + p 2)) % 2 := by
  unfold l1
  rw [Fin.sum_univ_three]
  have h0 := nat_dist_mod_two (c 0) (p 0)
  have h1 := nat_dist_mod_two (c 1) (p 1)
  have h2 := nat_dist_mod_two (c 2) (p 2)
  omega

/-- **Exact 1-Point Real-to-Integer Parity Rounding in `ℝ³` (`r3_parity_real_to_int_step`):**
If a real point `y` in the non-degenerate box `∏ j : Fin 3, [0, M j]` lies inside a family of
`ℓ₁`-balls around parity-compatible integer centers `p`, then there exists a parity-`π` integer
point `c` in the box inside EVERY ball simultaneously. -/
theorem r3_parity_real_to_int_step
    {ι : Type} (M : Fin 3 → Nat) (hM_pos : 1 ≤ M 0 + M 1 + M 2) (π : Nat)
    (y : Fin 3 → ℝ) (hy : ∀ j : Fin 3, 0 ≤ y j ∧ y j ≤ (M j : ℝ))
    (p : ι → Fin 3 → Nat) (r : ι → Nat)
    (hpar : ∀ s : ι, (p s 0 + p s 1 + p s 2 + r s) % 2 = π % 2)
    (hball : ∀ s : ι, |y 0 - (p s 0 : ℝ)| + |y 1 - (p s 1 : ℝ)| + |y 2 - (p s 2 : ℝ)| ≤ (r s : ℝ)) :
    ∃ c : Fin 3 → Nat,
      (∀ j : Fin 3, c j ≤ M j) ∧
      (c 0 + c 1 + c 2) % 2 = π % 2 ∧
      ∀ s : ι, l1 c (p s) ≤ r s := by
  obtain ⟨c, hc_box, hc_par, hc_dist⟩ := r3_parity_corner_dist_lt_two M hM_pos π y hy
  refine ⟨c, hc_box, hc_par, fun s => ?_⟩
  have htri : (l1 c (p s) : ℝ) < (r s : ℝ) + 2 := by
    have hl1 : (l1 c (p s) : ℝ) =
        |(c 0 : ℝ) - (p s 0 : ℝ)| + |(c 1 : ℝ) - (p s 1 : ℝ)| + |(c 2 : ℝ) - (p s 2 : ℝ)| := by
      unfold l1; rw [Fin.sum_univ_three]; push_cast
      rw [nat_dist_real_eq, nat_dist_real_eq, nat_dist_real_eq]
    have t0 : |(c 0 : ℝ) - (p s 0 : ℝ)| ≤ |y 0 - (c 0 : ℝ)| + |y 0 - (p s 0 : ℝ)| := by
      have := abs_sub_le (c 0 : ℝ) (y 0) (p s 0 : ℝ)
      rw [abs_sub_comm (c 0 : ℝ) (y 0)] at this; exact this
    have t1 : |(c 1 : ℝ) - (p s 1 : ℝ)| ≤ |y 1 - (c 1 : ℝ)| + |y 1 - (p s 1 : ℝ)| := by
      have := abs_sub_le (c 1 : ℝ) (y 1) (p s 1 : ℝ)
      rw [abs_sub_comm (c 1 : ℝ) (y 1)] at this; exact this
    have t2 : |(c 2 : ℝ) - (p s 2 : ℝ)| ≤ |y 2 - (c 2 : ℝ)| + |y 2 - (p s 2 : ℝ)| := by
      have := abs_sub_le (c 2 : ℝ) (y 2) (p s 2 : ℝ)
      rw [abs_sub_comm (c 2 : ℝ) (y 2)] at this; exact this
    have hb := hball s
    linarith
  have hlt_nat : l1 c (p s) < r s + 2 := by exact_mod_cast htri
  have hmod : l1 c (p s) % 2 = r s % 2 := by
    rw [l1_fin3_mod_two]
    have hp := hpar s
    omega
  omega

/-- **HEI 1-Point Real-to-Counts Extension at `R = 3` (`r3_mod2Balanced_one_step_real_to_counts`):**
For ANY `Mod2Balanced` `R = 3` HEI with `1 ≤ k * (b' 0 + b' 1 + b' 2)`, any parity-locked
`Counts.Cert` on domain `D` that admits a real scale-`k` extension `y` at a single new word `x`
admits a parity-locked integer `Counts.Cert` on `fun w => D w ∨ w = x`. -/
theorem r3_mod2Balanced_one_step_real_to_counts
    {I : Type} [Fintype I] {p : Nat}
    {L : I → Finset (Fin p)} {R : Fin 3 → Finset (Fin p)}
    {a : I → Nat} {b' : Fin 3 → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k)
    (hcb : ∀ z, D z → (C.value z 0 + C.value z 1 + C.value z 2 + k * wordWt a z) % 2 = 0)
    (hb_pos : 1 ≤ k * b' 0 + k * b' 1 + k * b' 2)
    (x : I → Bool)
    (y : Fin 3 → ℝ)
    (hy_box : ∀ j : Fin 3, 0 ≤ y j ∧ y j ≤ ((k * b' j : Nat) : ℝ))
    (hy_ball : ∀ z, D z →
      |y 0 - (C.value z 0 : ℝ)| + |y 1 - (C.value z 1 : ℝ)| + |y 2 - (C.value z 2 : ℝ)| ≤
        ((k * distance a x z : Nat) : ℝ)) :
    ∃ C' : Cert L R a b' (fun w => D w ∨ w = x) k,
      (∀ w, D w → C'.value w = C.value w) ∧
      (∀ w, (D w ∨ w = x) → (C'.value w 0 + C'.value w 1 + C'.value w 2 + k * wordWt a w) % 2 = 0) := by
  by_cases hxD : D x
  · refine ⟨{
      value := C.value
      bound := fun w hw => C.bound w (hw.elim id (fun h => h ▸ hxD))
      pin_mem := fun c => Or.inl (C.pin_mem c)
      boundary := C.boundary
      contracts := fun u hu v hv =>
        C.contracts u (hu.elim id (fun h => h ▸ hxD)) v (hv.elim id (fun h => h ▸ hxD))
    }, fun _ _ => rfl, fun w hw => hcb w (hw.elim id (fun h => h ▸ hxD))⟩
  · -- Apply exact 1-point parity rounding to `S = {z // D z}`
    have hpar_s : ∀ s : {z // D z},
        (C.value s.1 0 + C.value s.1 1 + C.value s.1 2 + k * distance a x s.1) % 2 =
        (k * wordWt a x) % 2 := by
      intro s
      have hs := hcb s.1 s.2
      have hd := distance_mod_two a x s.1
      have hmul : (k * distance a x s.1) % 2 = (k * (wordWt a x + wordWt a s.1)) % 2 := by
        rw [Nat.mul_mod, hd, ← Nat.mul_mod]
      have hmul' : (k * (wordWt a x + wordWt a s.1)) = k * wordWt a x + k * wordWt a s.1 :=
        Nat.mul_add k _ _
      rw [hmul'] at hmul
      omega
    obtain ⟨c, hc_box, hc_par, hc_ball⟩ :=
      r3_parity_real_to_int_step (fun j => k * b' j) hb_pos (k * wordWt a x) y hy_box
        (fun s : {z // D z} => C.value s.1) (fun s : {z // D z} => k * distance a x s.1)
        hpar_s (fun s => hy_ball s.1 s.2)
    have hl1_comm : ∀ u v : Fin 3 → Nat, l1 u v = l1 v u := fun u v => by
      unfold l1; apply Finset.sum_congr rfl; intro j _; exact Nat.dist_comm _ _
    have hdist_comm : ∀ u v : I → Bool, distance a u v = distance a v u := fun u v => by
      unfold distance; apply Finset.sum_congr rfl; intro i _; by_cases h : u i = v i <;> simp [h, eq_comm]
    classical
    let val' : (I → Bool) → Fin 3 → Nat := fun w => if w = x then c else C.value w
    refine ⟨{
      value := val'
      bound := fun w hw j => by
        dsimp [val']
        split_ifs with hwx
        · exact hc_box j
        · exact C.bound w (hw.resolve_right hwx) j
      pin_mem := fun col => Or.inl (C.pin_mem col)
      boundary := fun col j => by
        dsimp [val']
        have hne : pin L col ≠ x := fun h => hxD (h ▸ C.pin_mem col)
        simp [hne, C.boundary col j]
      contracts := fun u hu v hv => by
        dsimp [val']
        split_ifs with hux hvx hvx
        · rw [hux, hvx]; simp [l1, distance]
        · have hvD : D v := hv.resolve_right hvx
          rw [hux]; exact hc_ball ⟨v, hvD⟩
        · have huD : D u := hu.resolve_right hux
          rw [hvx, hl1_comm, hdist_comm]; exact hc_ball ⟨u, huD⟩
        · exact C.contracts u (hu.resolve_right hux) v (hv.resolve_right hvx)
    }, fun w hw => by dsimp [val']; simp [show w ≠ x from fun h => hxD (h ▸ hw)], fun w hw => by
      dsimp [val']
      split_ifs with hwx
      · rw [hwx]; omega
      · exact hcb w (hw.resolve_right hwx)⟩

/-! ## Section 3 · Sharpness of `ParityKirszbraun` at `R = 3` (`PinLipschitz` ⇏ `RealCert`) -/

def revMMI_L : Fin 4 → Finset (Fin 4) := ![{0}, {1}, {2}, {0, 1, 2}]
def revMMI_R : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {1, 2}]
def revMMI_a : Fin 4 → Nat := fun _ => 1
def revMMI_b : Fin 3 → Nat := fun _ => 1

theorem revMMI_superbalanced (c d : Fin 4) :
    distance revMMI_a (pin revMMI_L c) (pin revMMI_L d) =
    distance revMMI_b (pin revMMI_R c) (pin revMMI_R d) := by
  revert c d; decide

theorem revMMI_mod2Balanced : Mod2Balanced revMMI_L revMMI_R revMMI_a revMMI_b := by
  intro c; fin_cases c <;> decide

/-- **Sharpness of `ParityKirszbraun` at `R = 3` (`r3_pinLipschitz_not_sufficient_for_realCert`):**
The 4-party reverse-MMI star (`L = 4, R = 3`) is superbalanced (hence `PinLipschitz` and
`Mod2Balanced`), yet admits NO `RealCert` (and therefore no scale-`k` `Counts.Cert` for any `k ≥ 1`). -/
theorem r3_pinLipschitz_not_sufficient_for_realCert :
    ¬ Nonempty (RealCert revMMI_L revMMI_R (fun i => (revMMI_a i : NNReal)) (fun j => (revMMI_b j : NNReal))) := by
  rintro ⟨C⟩
  -- Evaluate `C` at the center word `z = ![false, false, false, true]` (distance 1 from all 4 pins!)
  let z : Fin 4 → Bool := ![false, false, false, true]
  have hz3 : realDistance (fun i => (revMMI_a i : NNReal)) z (pin revMMI_L 3) = 1 := by
    unfold realDistance distance pin revMMI_L revMMI_a z
    rw [Fin.sum_univ_four]; simp
  have hz0 : realDistance (fun i => (revMMI_a i : NNReal)) z (pin revMMI_L 0) = 1 := by
    unfold realDistance distance pin revMMI_L revMMI_a z
    rw [Fin.sum_univ_four]; simp
  have hz1 : realDistance (fun i => (revMMI_a i : NNReal)) z (pin revMMI_L 1) = 1 := by
    unfold realDistance distance pin revMMI_L revMMI_a z
    rw [Fin.sum_univ_four]; simp
  have hz2 : realDistance (fun i => (revMMI_a i : NNReal)) z (pin revMMI_L 2) = 1 := by
    unfold realDistance distance pin revMMI_L revMMI_a z
    rw [Fin.sum_univ_four]; simp
  have hc3 := C.contracts z (pin revMMI_L 3); rw [hz3, Fin.sum_univ_three] at hc3
  have hc0 := C.contracts z (pin revMMI_L 0); rw [hz0, Fin.sum_univ_three] at hc0
  have hc1 := C.contracts z (pin revMMI_L 1); rw [hz1, Fin.sum_univ_three] at hc1
  have hc2 := C.contracts z (pin revMMI_L 2); rw [hz2, Fin.sum_univ_three] at hc2
  -- Plug in exact pin boundary values for colours 0, 1, 2, 3
  have bp : ∀ c j, C.value (pin revMMI_L c) j = if c ∈ revMMI_R j then (1 : ℝ) else 0 := by
    intro c j; simpa [revMMI_b, pin] using C.boundary c j
  simp only [bp] at hc3 hc0 hc1 hc2
  have hr : ∀ (x : ℝ), |x - 0| + |x - 0| + |x - 1| + |x - 1| ≥ 2 := by
    intro x
    have h1 : (1 : ℝ) ≤ |x| + |x - 1| := by
      have := abs_sub_le (0 : ℝ) x 1
      rw [abs_sub_comm (0 : ℝ) x] at this
      norm_num at this; linarith
    simp only [sub_zero]; linarith
  have s0 := hr (C.value z 0)
  have s1 := hr (C.value z 1)
  have s2 := hr (C.value z 2)
  -- Evaluate memberships `c ∈ revMMI_R j`
  have m00 : (0 : Fin 4) ∈ revMMI_R 0 := by decide
  have m01 : (0 : Fin 4) ∈ revMMI_R 1 := by decide
  have m02 : (0 : Fin 4) ∉ revMMI_R 2 := by decide
  have m10 : (1 : Fin 4) ∈ revMMI_R 0 := by decide
  have m11 : (1 : Fin 4) ∉ revMMI_R 1 := by decide
  have m12 : (1 : Fin 4) ∈ revMMI_R 2 := by decide
  have m20 : (2 : Fin 4) ∉ revMMI_R 0 := by decide
  have m21 : (2 : Fin 4) ∈ revMMI_R 1 := by decide
  have m22 : (2 : Fin 4) ∈ revMMI_R 2 := by decide
  have m30 : (3 : Fin 4) ∉ revMMI_R 0 := by decide
  have m31 : (3 : Fin 4) ∉ revMMI_R 1 := by decide
  have m32 : (3 : Fin 4) ∉ revMMI_R 2 := by decide
  simp only [m00, m01, m02, m10, m11, m12, m20, m21, m22, m30, m31, m32, ite_true, ite_false] at hc3 hc0 hc1 hc2
  linarith

/-! ## Section 4 · Sharpness of 1-Point Real-to-Integer Rounding at `R = 4` -/

def evenCorners4 : Fin 8 → Fin 4 → Nat :=
  ![ ![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1],
     ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1], ![1, 1, 1, 1] ]

/-- **Sharpness of `R = 3` 1-Point Real-to-Integer Rounding at `R = 4` (`r4_one_point_real_to_int_fails`):**
The 8 even-parity corners of `{0,1}⁴` with radii `r_p = 2` (all parity-compatible with `π = 0`)
admit the exact real midpoint `y = (1/2, 1/2, 1/2, 1/2) ∈ [0,1]⁴` with `∑_j |y j - p j| = 2 ≤ 2`,
yet admit NO integer point `c : Fin 4 → Nat` with `l1 c p ≤ 2` for all 8 corners. -/
theorem r4_one_point_real_to_int_fails :
    (∀ s : Fin 8, (evenCorners4 s 0 + evenCorners4 s 1 + evenCorners4 s 2 + evenCorners4 s 3 + 2) % 2 = 0) ∧
    (∃ y : Fin 4 → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
      ∀ s : Fin 8, (∑ j : Fin 4, |y j - (evenCorners4 s j : ℝ)|) ≤ 2) ∧
    (¬ ∃ c : Fin 4 → Nat, ∀ s : Fin 8, l1 c (evenCorners4 s) ≤ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; fin_cases s <;> decide
  · refine ⟨fun _ => (1 : ℝ) / 2, fun _ => by norm_num, fun s => ?_⟩
    fin_cases s <;> (rw [Fin.sum_univ_four]; simp [evenCorners4]; norm_num)
  · rintro ⟨c, hc⟩
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
    simp [l1, Fin.sum_univ_four, evenCorners4, Nat.dist] at h0 h1 h2 h3 h4 h5 h6 h7
    omega

end Emergence.R3ParityBarrier
