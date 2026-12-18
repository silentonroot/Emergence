module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact Benders Farkas Seam-Cut Soundness (`Phase XVI Obj 3 / EI-081`)

Formalizes the unconditional validity of exact rational Benders Farkas seam cuts learned during
conflict-driven multi-face gluing:

* `benders_seam_cut_sound`: For any linear system `∑ j, A_free i j * x j + ∑ s, A_seam i s * y s ≤ b0 i`
  and any nonnegative multiplier vector `u ≥ 0` annihilating all free columns
  (`∀ j, ∑ i, u i * A_free i j = 0`), every feasible `(x, y)` satisfies the seam cut
  `(- ∑ i, u i * b0 i) ≤ ∑ s, (- ∑ i, u i * A_seam i s) * y s`.
* `benders_seam_cut_refutes_point`: If a candidate seam assignment `ŷ` strictly violates the cut,
  no free-variable completion `x` exists for `ŷ`.
* `benders_unrestricted_infeasible`: If the induced seam coefficient vector is identically zero
  and `0 < - ∑ i, u i * b0 i`, the system is unconditionally infeasible for all `(x, y)`.
-/

@[expose] public section

namespace Emergence.BendersCutSound

open Finset

/-- Induced seam-cut coefficient `a_s := - ∑ i, u_i * A_seam i s`. -/
def seamCoef {M S : ℕ} (u : Fin M → ℚ) (A_seam : Fin M → Fin S → ℚ) (s : Fin S) : ℚ :=
  -(∑ i : Fin M, u i * A_seam i s)

/-- Induced seam-cut right-hand side `β_cut := - ∑ i, u_i * b0 i`. -/
def seamRhs {M : ℕ} (u : Fin M → ℚ) (b0 : Fin M → ℚ) : ℚ :=
  -(∑ i : Fin M, u i * b0 i)

/-- **Unconditional Benders Seam-Cut Soundness:** Every solution `(x, y)` of
`A_free x + A_seam y ≤ b0` satisfies `seamRhs u b0 ≤ ∑ s, seamCoef u A_seam s * y s`
whenever `u ≥ 0` and `u^T A_free = 0`. -/
theorem benders_seam_cut_sound {M F S : ℕ}
    (A_free : Fin M → Fin F → ℚ) (A_seam : Fin M → Fin S → ℚ) (b0 : Fin M → ℚ)
    (u : Fin M → ℚ) (x : Fin F → ℚ) (y : Fin S → ℚ)
    (hu : ∀ i : Fin M, 0 ≤ u i)
    (hfree : ∀ j : Fin F, ∑ i : Fin M, u i * A_free i j = 0)
    (hfeas : ∀ i : Fin M, (∑ j : Fin F, A_free i j * x j) + (∑ s : Fin S, A_seam i s * y s) ≤ b0 i) :
    seamRhs u b0 ≤ ∑ s : Fin S, seamCoef u A_seam s * y s := by
  have hcomb :
      ∑ i : Fin M, u i * ((∑ j : Fin F, A_free i j * x j) + (∑ s : Fin S, A_seam i s * y s)) ≤
      ∑ i : Fin M, u i * b0 i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfeas i) (hu i)
  have hsplit :
      ∑ i : Fin M, u i * ((∑ j : Fin F, A_free i j * x j) + (∑ s : Fin S, A_seam i s * y s)) =
      (∑ i : Fin M, u i * ∑ j : Fin F, A_free i j * x j) +
      (∑ i : Fin M, u i * ∑ s : Fin S, A_seam i s * y s) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  have hzero : ∑ i : Fin M, u i * ∑ j : Fin F, A_free i j * x j = 0 := by
    calc
      ∑ i : Fin M, u i * ∑ j : Fin F, A_free i j * x j
          = ∑ i : Fin M, ∑ j : Fin F, u i * A_free i j * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin F, ∑ i : Fin M, u i * A_free i j * x j := Finset.sum_comm
      _ = ∑ j : Fin F, (∑ i : Fin M, u i * A_free i j) * x j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin F, 0 * x j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hfree j]
      _ = 0 := by simp
  have hseam :
      ∑ i : Fin M, u i * ∑ s : Fin S, A_seam i s * y s =
      -(∑ s : Fin S, seamCoef u A_seam s * y s) := by
    unfold seamCoef
    calc
      ∑ i : Fin M, u i * ∑ s : Fin S, A_seam i s * y s
          = ∑ i : Fin M, ∑ s : Fin S, u i * A_seam i s * y s := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : Fin S, ∑ i : Fin M, u i * A_seam i s * y s := Finset.sum_comm
      _ = ∑ s : Fin S, (∑ i : Fin M, u i * A_seam i s) * y s := by
            refine Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      _ = -(∑ s : Fin S, -(∑ i : Fin M, u i * A_seam i s) * y s) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun s _ => by ring
  unfold seamRhs
  linarith

/-- **Strict-Separation Corollary:** If a seam point `ŷ` strictly violates a sound Benders cut,
then no free-variable assignment `x` can complete `ŷ`. -/
theorem benders_seam_cut_refutes_point {M F S : ℕ}
    (A_free : Fin M → Fin F → ℚ) (A_seam : Fin M → Fin S → ℚ) (b0 : Fin M → ℚ)
    (u : Fin M → ℚ) (y_hat : Fin S → ℚ)
    (hu : ∀ i : Fin M, 0 ≤ u i)
    (hfree : ∀ j : Fin F, ∑ i : Fin M, u i * A_free i j = 0)
    (hsep : ∑ s : Fin S, seamCoef u A_seam s * y_hat s < seamRhs u b0) :
    ¬ ∃ x : Fin F → ℚ, ∀ i : Fin M,
      (∑ j : Fin F, A_free i j * x j) + (∑ s : Fin S, A_seam i s * y_hat s) ≤ b0 i := by
  rintro ⟨x, hx⟩
  have hle := benders_seam_cut_sound A_free A_seam b0 u x y_hat hu hfree hx
  linarith

/-- **Unrestricted Obstruction Corollary (Safeguard 2):** When the seam support vanishes
(`∀ s, seamCoef u A_seam s = 0`) and `0 < seamRhs u b0`, no global `(x, y)` exists. -/
theorem benders_unrestricted_infeasible {M F S : ℕ}
    (A_free : Fin M → Fin F → ℚ) (A_seam : Fin M → Fin S → ℚ) (b0 : Fin M → ℚ)
    (u : Fin M → ℚ)
    (hu : ∀ i : Fin M, 0 ≤ u i)
    (hfree : ∀ j : Fin F, ∑ i : Fin M, u i * A_free i j = 0)
    (hzero_s : ∀ s : Fin S, seamCoef u A_seam s = 0)
    (hpos : 0 < seamRhs u b0) :
    ¬ ∃ (x : Fin F → ℚ) (y : Fin S → ℚ), ∀ i : Fin M,
      (∑ j : Fin F, A_free i j * x j) + (∑ s : Fin S, A_seam i s * y s) ≤ b0 i := by
  rintro ⟨x, y, hxy⟩
  have hle := benders_seam_cut_sound A_free A_seam b0 u x y hu hfree hxy
  have hz : ∑ s : Fin S, seamCoef u A_seam s * y s = 0 := by
    simp [hzero_s]
  linarith

end Emergence.BendersCutSound
