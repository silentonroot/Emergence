module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
@[expose] public section
/-!
# Complementary slack of donor sums

For count maps `f g : W → R → ℤ` the slack of an edge at scale `k` is `k * a - ‖f x - f y‖₁`.
The slack of `f + g` at scale `kf + kg` is the sum of the two slacks plus the cancellation
`c = ‖u‖₁ + ‖v‖₁ - ‖u + v‖₁ ≥ 0`. Consequently a failing edge of `f + g` fails for `f` or for `g`,
and summing feasible maps (pins, boxes, edges) gives a feasible map at the summed scale.
-/
namespace Emergence.DonorSlack
open Finset

variable {R : Type} [Fintype R]

/-- The L1 norm of an integer vector. -/
def l1 (u : R → ℤ) : ℤ := ∑ j, |u j|

theorem cancel_nonneg (u v : R → ℤ) : 0 ≤ l1 u + l1 v - l1 (u + v) := by
  unfold l1
  have h : ∑ j, |(u + v) j| ≤ ∑ j, (|u j| + |v j|) :=
    sum_le_sum fun j _ => abs_add_le (u j) (v j)
  rw [sum_add_distrib] at h
  linarith

theorem identity (kf kg a : ℤ) (u v : R → ℤ) :
    (kf + kg) * a - l1 (u + v) =
      (kf * a - l1 u) + (kg * a - l1 v) + (l1 u + l1 v - l1 (u + v)) := by
  ring

variable {W : Type}

/-- A failing edge of a donor sum fails for one of the donors. -/
theorem fail_sum (f g : W → R → ℤ) (kf kg a : ℤ) (x y : W)
    (h : (kf + kg) * a < l1 ((f + g) x - (f + g) y)) :
    kf * a < l1 (f x - f y) ∨ kg * a < l1 (g x - g y) := by
  have e : (f + g) x - (f + g) y = (f x - f y) + (g x - g y) := by
    funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [e] at h
  have c := cancel_nonneg (f x - f y) (g x - g y)
  by_contra hn
  push Not at hn
  linarith [hn.1, hn.2]

/-- Feasibility at scale `k`: pins, boxes and the weighted edge bounds. -/
def Feasible (d : W → W → ℤ) (β : R → ℤ) (P : W → Prop) (p : W → R → ℤ) (k : ℤ)
    (f : W → R → ℤ) : Prop :=
  (∀ w r, P w → f w r = k * p w r) ∧ (∀ w r, 0 ≤ f w r ∧ f w r ≤ k * β r) ∧
    ∀ x y, l1 (f x - f y) ≤ k * d x y

theorem feasible_add (d : W → W → ℤ) (β : R → ℤ) (P : W → Prop) (p : W → R → ℤ)
    (f g : W → R → ℤ) (kf kg : ℤ) (hf : Feasible d β P p kf f) (hg : Feasible d β P p kg g) :
    Feasible d β P p (kf + kg) (f + g) := by
  refine ⟨fun w r hw => ?_, fun w r => ?_, fun x y => ?_⟩
  · simp only [Pi.add_apply]; rw [hf.1 w r hw, hg.1 w r hw]; ring
  · have a := hf.2.1 w r; have b := hg.2.1 w r
    simp only [Pi.add_apply]; constructor <;> nlinarith [a.1, a.2, b.1, b.2]
  · by_contra hn
    push Not at hn
    rcases fail_sum f g kf kg (d x y) x y hn with h | h
    · exact absurd (hf.2.2 x y) (not_le.mpr h)
    · exact absurd (hg.2.2 x y) (not_le.mpr h)

end Emergence.DonorSlack
