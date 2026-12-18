module

public import Emergence.Counts

@[expose] public section
namespace Emergence.Counts
open Weighted

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

theorem l1_triangle (u v z : J → Nat) : l1 u z ≤ l1 u v + l1 v z := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => Nat.dist.triangle_inequality _ _ _

/-- On the full cube, flipping each differing coordinate once gives a shortest path. -/
theorem edges_suffice (f : (I → Bool) → J → Nat) (a : I → Nat) (k : Nat)
    (edges : ∀ x i, l1 (f x) (f (Function.update x i (!(x i)))) ≤ k * a i)
    (x y : I → Bool) : l1 (f x) (f y) ≤ k * distance a x y := by
  let mix (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have path (s : Finset I) : l1 (f x) (f (mix s)) ≤
      k * ∑ i ∈ s, (if x i = y i then 0 else a i) := by
    induction s using Finset.induction_on with
    | empty => simp [mix, l1]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Nat.mul_add]
      by_cases he : x i = y i
      · have same : mix (insert i s) = mix s := by
          funext j
          by_cases hj : j = i <;> simp_all [mix]
        simpa [same, he] using ih
      · have diff : y i = !(x i) := by cases h : x i <;> cases h' : y i <;> simp_all
        have step : mix (insert i s) = Function.update (mix s) i (!(mix s i)) := by
          funext j
          by_cases hj : j = i <;> simp_all [mix, Function.update]
        rw [ite_eq_right he, Nat.add_comm, step]
        exact (l1_triangle _ _ _).trans (Nat.add_le_add ih (edges (mix s) i))
  simpa [mix, distance] using path Finset.univ

end Emergence.Counts
