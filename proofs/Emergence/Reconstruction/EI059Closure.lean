module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Emergence.Reconstruction

/-!
# EI-059: soundness of the lattice-closure rule and of SA terminal-edge elimination (cycle 15)

Self-contained (Mathlib only). Namespace `EI059Closure`. Abstract: no target data.

* `cut w U` : weight of (directed) edges leaving `U`, weights `w x y ≥ 0` (a symmetric `w` gives the undirected cut).
* `cut_submodular` : `cut (U ∪ V) + cut (U ∩ V) ≤ cut U + cut V`.
* `cut_compl` : for symmetric `w`, `cut Uᶜ = cut U` (complement rule).
* `lattice_closure` (Lemma EI-059.1): with terminals `T`, any function `r` bounded by the cut
  (`∀ U, r (U ∩ T) ≤ cut w U`, i.e. `r` is the min-cut function or below it), tight sets for `Z₁`, `Z₂` and the
  saturation `r Z₁ + r Z₂ = r (Z₁ ∪ Z₂) + r (Z₁ ∩ Z₂)`, the union and intersection are tight.
* `sa_edge_zero` (Lemma EI-059.2, arithmetic core): if the edge-deleted cut function satisfies subadditivity on
  `c, d` and the edge contributes `l` to `S(c)`, `S(d)` and nothing to `S(cd)`, then `I_S(c:d) = 0` forces `l = 0`.
-/

namespace EI059Closure

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weight of edges leaving `U`. -/
def cut (w : V → V → ℚ) (U : Finset V) : ℚ :=
  ∑ x, ∑ y, if x ∈ U ∧ y ∉ U then w x y else 0

lemma ind_submod (w : ℚ) (hw : 0 ≤ w) (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] :
    ((if (a ∨ b) ∧ ¬(c ∨ d) then w else 0) + (if (a ∧ b) ∧ ¬(c ∧ d) then w else 0) : ℚ) ≤
      (if a ∧ ¬c then w else 0) + (if b ∧ ¬d then w else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha, hb, hc, hd, hw]

theorem cut_submodular (w : V → V → ℚ) (hw : ∀ x y, 0 ≤ w x y) (U W : Finset V) :
    cut w (U ∪ W) + cut w (U ∩ W) ≤ cut w U + cut w W := by
  unfold cut
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro x _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro y _
  have := ind_submod (w x y) (hw x y) (x ∈ U) (x ∈ W) (y ∈ U) (y ∈ W)
  simpa [Finset.mem_union, Finset.mem_inter] using this

theorem cut_compl (w : V → V → ℚ) (hs : ∀ x y, w x y = w y x) (U : Finset V) :
    cut w Uᶜ = cut w U := by
  unfold cut
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy, hs]

/-- `U` is tight for the colour (terminal) set `Z`. -/
def Tight (w : V → V → ℚ) (T : Finset V) (r : Finset V → ℚ) (U Z : Finset V) : Prop :=
  U ∩ T = Z ∧ cut w U = r Z

theorem lattice_closure (w : V → V → ℚ) (hw : ∀ x y, 0 ≤ w x y) (T : Finset V) (r : Finset V → ℚ)
    (hmin : ∀ U, r (U ∩ T) ≤ cut w U) {U W Z₁ Z₂ : Finset V}
    (h₁ : Tight w T r U Z₁) (h₂ : Tight w T r W Z₂)
    (hsat : r Z₁ + r Z₂ = r (Z₁ ∪ Z₂) + r (Z₁ ∩ Z₂)) :
    Tight w T r (U ∪ W) (Z₁ ∪ Z₂) ∧ Tight w T r (U ∩ W) (Z₁ ∩ Z₂) := by
  obtain ⟨hU, cU⟩ := h₁; obtain ⟨hW, cW⟩ := h₂
  have eu : (U ∪ W) ∩ T = Z₁ ∪ Z₂ := by rw [Finset.union_inter_distrib_right, hU, hW]
  have ei : (U ∩ W) ∩ T = Z₁ ∩ Z₂ := by
    rw [← hU, ← hW]; ext x; simp only [Finset.mem_inter]; tauto
  have sm := cut_submodular w hw U W
  have m1 := hmin (U ∪ W); have m2 := hmin (U ∩ W)
  rw [eu] at m1; rw [ei] at m2
  refine ⟨⟨eu, ?_⟩, ⟨ei, ?_⟩⟩ <;> linarith

/-- Lemma EI-059.2, arithmetic core. `S' = S - l·δ_cd` is the cut function of the graph without the edge. -/
theorem sa_edge_zero (Sc Sd Scd S'c S'd S'cd l : ℚ) (hl : 0 ≤ l)
    (hc : Sc = S'c + l) (hd : Sd = S'd + l) (hcd : Scd = S'cd) (hsa : S'cd ≤ S'c + S'd)
    (hI : Sc + Sd - Scd = 0) : l = 0 := by
  linarith

/-! Controls. -/

-- Negative control: without saturation the conclusion can fail; the hypothesis is used (`linarith` needs it).
example : ¬ (∀ a b c d : ℚ, a + b ≤ c + d → c + d ≤ a + b) := by
  intro h; have := h 0 0 1 1 (by norm_num); norm_num at this

-- Positive control: a 2-vertex path with weight 1 has cut 1 for the set {0}.
example : cut (fun x y : Fin 2 => if x ≠ y then (1 : ℚ) else 0) {0} = 1 := by
  simp [cut, Fin.sum_univ_two]


end EI059Closure

end Emergence.Reconstruction
