module
public import Emergence.ActiveHeight
@[expose] public section

/-!
# Targeted facial reduction

For finitely many additive integer slack rows, the active set of a sum of feasible points is the
intersection of their active sets. Hence a feasible `v` with positive slack on every row that a
direction `z` violates at `u` makes `z` an admissible direction at `u + v`. In the native contraction
system, an admissible direction of height one forces the arithmetic period to be one.
-/

namespace Emergence.TargetedFacialReduction
open Slack Emergence.Active
variable {G I : Type} [AddCommGroup G] (s : I → G →+ ℤ)

theorem active_add (u v : G) (hu : feasible s u) (hv : feasible s v) (i : I) :
    s i (u + v) = 0 ↔ s i u = 0 ∧ s i v = 0 := by
  have a := hu i
  have b := hv i
  rw [map_add]
  omega

/-- Reference refinement: rows violated by `z` at `u` that carry slack in `v` leave the active set. -/
theorem refine (u v z : G) (hu : feasible s u) (hv : feasible s v)
    (hb : ∀ i, s i u = 0 → s i z < 0 → 0 < s i v) : dir s (u + v) z := by
  intro i hi
  obtain ⟨a, b⟩ := (active_add s u v hu hv i).mp hi
  by_contra n
  have := hb i a (lt_of_not_ge n)
  omega

/-- Separate slack witnesses combine: a sum of feasible points keeps every positive slack. -/
theorem combine {ι : Type} [DecidableEq ι] (t : Finset ι) (v : ι → G) (hv : ∀ k ∈ t, feasible s (v k))
    (i : I) (k : ι) (hk : k ∈ t) (pos : 0 < s i (v k)) :
    feasible s (∑ j ∈ t, v j) ∧ 0 < s i (∑ j ∈ t, v j) := by
  have sumnn : ∀ r : Finset ι, r ⊆ t → feasible s (∑ j ∈ r, v j) := by
    intro r
    induction r using Finset.induction_on with
    | empty => intro _ i; simp
    | insert x r hx ih =>
      intro hr
      rw [Finset.sum_insert hx]
      exact Slack.add (hv x (hr (Finset.mem_insert_self x r)))
        (ih ((Finset.subset_insert x r).trans hr))
  refine ⟨sumnn t le_rfl, ?_⟩
  rw [map_sum, ← Finset.add_sum_erase t _ hk]
  have rest : 0 ≤ ∑ j ∈ t.erase k, s i (v j) := by
    rw [← map_sum]
    exact sumnn (t.erase k) (Finset.erase_subset k t) i
  omega

variable [Fintype I]

/-- A height-one admissible direction after refinement gives consecutive feasible heights. -/
theorem consecutive (u v z : G) (hu : feasible s u) (hv : feasible s v)
    (hb : ∀ i, s i u = 0 → s i z < 0 → 0 < s i v) :
    ∃ n : ℕ, feasible s (n • (u + v)) ∧ feasible s (n • (u + v) + z) := by
  obtain ⟨n, hn⟩ := (repair s (u + v) (Slack.add hu hv) z).mp (refine s u v z hu hv hb)
  exact ⟨n, times s _ (Slack.add hu hv) n, hn⟩

theorem period_one (h : G →+ ℤ) (nn : ∀ x, feasible s x → 0 ≤ h x)
    (u v z : G) (hu : feasible s u) (hv : feasible s v) (hp : 0 < h (u + v)) (hz : h z = 1)
    (hb : ∀ i, s i u = 0 → s i z < 0 → 0 < s i v) :
    ∃ q : ℕ, q = 1 ∧ (∀ n : ℕ, (∃ w, flat s w ∧ h w = n) ↔ q ∣ n) := by
  obtain ⟨q, _, _, e, r⟩ := height s h nn (u + v) (Slack.add hu hv) hp
  have d : (q:ℤ) ∣ 1 := (r 1).mp ⟨z, refine s u v z hu hv hb, hz⟩
  have : q = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg q) d
  exact ⟨q, this, e⟩

end Emergence.TargetedFacialReduction

namespace Emergence.NativeFacial
open NativeTail NativeMinor Weighted Counts Slack Emergence.NativeActive
open scoped Classical
variable {I : Type} [Fintype I] {p d : ℕ}
variable (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p)) (a : I → ℕ) (b : Fin d → ℕ)

/-- Native specialization: refinement by a feasible reference that unblocks a height-one direction
determines the native arithmetic period as one. -/
theorem period_one (u v z : Lift I d) (hu : feasible (sys L R a b) u) (hv : feasible (sys L R a b) v)
    (hp : 0 < height (u + v)) (hz : height z = 1)
    (hb : ∀ i, sys L R a b i u = 0 → sys L R a b i z < 0 → 0 < sys L R a b i v) :
    criterion L R a b (u + v) 1 := by
  obtain ⟨q, k⟩ := classify L R a b (u + v) (Slack.add hu hv) hp
  have d : (q:ℤ) ∣ 1 :=
    (k.2.2.2.1 1).mp ⟨z, TargetedFacialReduction.refine _ u v z hu hv hb, hz⟩
  have : q = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg q) d
  exact this ▸ k

end Emergence.NativeFacial
