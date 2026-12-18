module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

/-! # Finite cost domination

Nonnegative tests of a finite family of cost vectors detect whether its convex
hull meets a given coordinatewise upper bound. -/

@[expose] public section

namespace Emergence.Fractional

open Set

/-- A cost combination below the cap exists when every nonnegative price vector
can be met by at least one pure choice. Both index sets may be empty. -/
theorem finite_domination {A E : Type*} [Fintype A] [Fintype E]
    (cost : A → E → ℝ) (cap : E → ℝ)
    (priced : ∀ w : E → ℝ, (∀ e, 0 ≤ w e) →
      ∃ a, ∑ e, w e * cost a e ≤ ∑ e, w e * cap e) :
    ∃ μ : A → ℝ, (∀ a, 0 ≤ μ a) ∧ (∑ a, μ a = 1) ∧
      ∀ e, ∑ a, μ a * cost a e ≤ cap e := by
  classical
  have meet : ∃ x ∈ convexHull ℝ (range cost), x ≤ cap := by
    by_contra hn
    have disj : Disjoint (Iic cap) (convexHull ℝ (range cost)) :=
      Set.disjoint_left.mpr fun {x} hx hxc => hn ⟨x, hxc, hx⟩
    obtain ⟨f, u, v, lower, gap, upper⟩ :=
      geometric_hahn_banach_closed_compact (convex_Iic cap) isClosed_Iic
        (convex_convexHull ℝ _) ((finite_range cost).isCompact_convexHull ℝ) disj
    let basis (e : E) : E → ℝ := fun j => if e = j then 1 else 0
    let w (e : E) := f (basis e)
    have hcap : f cap < u := lower cap (Set.mem_Iic.mpr (show cap ≤ cap from fun _ => le_rfl))
    have hw (e : E) : 0 ≤ w e := by
      by_contra! neg
      let t := (u - f cap) / -(w e)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hcap.le) (neg_nonneg.mpr neg.le)
      have hlow : cap - t • basis e ≤ cap := by
        intro j
        change cap j - t * (if e = j then 1 else 0) ≤ cap j
        exact sub_le_self _ (mul_nonneg ht (by split <;> norm_num))
      have h := lower _ hlow
      have hprod : t * -(w e) = u - f cap :=
        div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr neg))
      rw [map_sub, map_smul, smul_eq_mul] at h
      change f cap - t * w e < u at h
      rw [sub_eq_add_neg, ← mul_neg, hprod] at h
      exact (lt_irrefl u) (by simpa only [add_sub_cancel] using h)
    have eval (x : E → ℝ) : ∑ e, w e * x e = f x := by
      simpa only [w, basis, smul_eq_mul, ContinuousLinearMap.coe_coe, mul_comm] using
        (f.toLinearMap.pi_apply_eq_sum_univ x).symm
    obtain ⟨a, ha⟩ := priced w hw
    rw [eval, eval] at ha
    have hcost := upper _ (subset_convexHull ℝ (range cost) (mem_range_self a))
    exact (not_lt_of_ge ha) (hcap.trans (gap.trans hcost))
  obtain ⟨x, hx, hxc⟩ := meet
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw, hsum, hcombo⟩ := hx
  let μ := (s : Set A).indicator w
  have htotal : ∑ a, μ a = 1 := by
    simpa only [μ, Finset.sum_indicator_subset w s.subset_univ] using hsum
  refine ⟨μ, ?_, htotal, ?_⟩
  · intro a
    by_cases ha : a ∈ s
    · simpa only [μ, Set.indicator_of_mem ha] using hw a ha
    · simp [μ, ha]
  · have hfull : Finset.univ.affineCombination ℝ cost μ = x :=
      (Finset.affineCombination_indicator_subset w cost s.subset_univ).symm.trans hcombo
    rw [Finset.affineCombination_eq_linear_combination _ _ _ htotal] at hfull
    intro e
    have he := congrFun hfull e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    exact he.le.trans (hxc e)

end Emergence.Fractional
