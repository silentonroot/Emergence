module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Emergence.Reconstruction

/-!
# EI-042A: anchoring reduction for two-interior-vertex graph models (cycle 11)

Self-contained (Mathlib imports only). Namespace `EI042Anchor`.

## STATEMENT AUDIT

* terminals `Fin T`; partition ↔ labelling `f : Fin T → Fin m` (blocks = fibres, empty labels allowed),
  `[NeZero m]` (i.e. `m ≥ 1`) wherever a minimum is taken.
* placement of the interior vertices `(A, B) : Fin m × Fin m`.
* terminal-edge weight `lam : Fin T → Fin T → ℝ`; ONLY entries `lam i j` with `i < j` are used:
  `cut lam f = ∑ i, ∑ j, if i < j ∧ f i ≠ f j then lam i j else 0`.
* leg sum `leg w f A = ∑ t, if f t ≠ A then w t else 0`.
* `cost lam p q b f A B = cut lam f + leg p f A + leg q f B + (if A ≠ B then b else 0)`.
* `M lam p q b f = univ.inf' _ (fun AB => cost lam p q b f AB.1 AB.2)` (min over all placements).
* one-vertex model: `cost1 lam' s f B = cut lam' f + leg s f B`, `M1 lam' s f = univ.inf' _ (cost1 lam' s f)`.
* contraction of v₁ into terminal `a`:
  `contractLeg q b a t = q t + (if t = a then b else 0)` (s' = q + b·1_a),
  `contractLam lam p a i j = lam i j + (if i = a then p j else 0) + (if j = a then p i else 0)`
  (only `i < j` matters; `p a` never contributes because `a < a` is false).
* No sign assumptions anywhere.

Main results: `cost_identity`, `M_le_M1`, `M1_eq_M_iff`, `anchor_iff` (v₁), the v₂ versions
`cost_identity₂`, `M_le_M1₂`, `anchor_iff₂`, and the negative control `control_ne`,
`control_not_anchored`.
-/

open Finset

namespace EI042Anchor

variable {T m : ℕ}

noncomputable def cut (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin m) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ f i ≠ f j then lam i j else 0

noncomputable def leg (w : Fin T → ℝ) (f : Fin T → Fin m) (A : Fin m) : ℝ :=
  ∑ t, if f t ≠ A then w t else 0

noncomputable def cost (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (f : Fin T → Fin m) (A B : Fin m) : ℝ :=
  cut lam f + leg p f A + leg q f B + (if A ≠ B then b else 0)

noncomputable def M [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (fun AB : Fin m × Fin m => cost lam p q b f AB.1 AB.2)

noncomputable def cost1 (lam : Fin T → Fin T → ℝ) (s : Fin T → ℝ) (f : Fin T → Fin m)
    (B : Fin m) : ℝ :=
  cut lam f + leg s f B

noncomputable def M1 [NeZero m] (lam : Fin T → Fin T → ℝ) (s : Fin T → ℝ)
    (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (cost1 lam s f)

def contractLeg (q : Fin T → ℝ) (b : ℝ) (a : Fin T) : Fin T → ℝ :=
  fun t => q t + (if t = a then b else 0)

def contractLam (lam : Fin T → Fin T → ℝ) (p : Fin T → ℝ) (a : Fin T) : Fin T → Fin T → ℝ :=
  fun i j => lam i j + (if i = a then p j else 0) + (if j = a then p i else 0)

theorem cut_contract (lam : Fin T → Fin T → ℝ) (p : Fin T → ℝ) (a : Fin T)
    (f : Fin T → Fin m) :
    cut (contractLam lam p a) f = cut lam f + leg p f (f a) := by
  unfold cut contractLam leg
  have h1 : ∀ i j, (if i < j ∧ f i ≠ f j then
        lam i j + (if i = a then p j else 0) + (if j = a then p i else 0) else 0) =
      (if i < j ∧ f i ≠ f j then lam i j else 0) +
        (if i = a then (if a < j ∧ f a ≠ f j then p j else 0) else 0) +
        (if j = a then (if i < a ∧ f i ≠ f a then p i else 0) else 0) := by
    intro i j
    by_cases hc : i < j ∧ f i ≠ f j
    · by_cases hi : i = a
      · subst hi
        have hj : j ≠ i := fun h => lt_irrefl i (h ▸ hc.1)
        simp [hc, hj]
      · by_cases hj : j = a
        · subst hj
          simp [hc, hi]
        · simp [hi, hj, hc]
    · by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · subst hj; simp
        · simp [hc, hj]
      · by_cases hj : j = a
        · subst hj
          simp [hc, hi]
        · simp [hi, hj, hc]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp only [Finset.sum_add_distrib]
  have hr : (∑ i : Fin T, ∑ j : Fin T,
      (if i = a then (if a < j ∧ f a ≠ f j then p j else 0) else 0)) =
      ∑ j : Fin T, (if a < j ∧ f a ≠ f j then p j else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcl : (∑ i : Fin T, ∑ j : Fin T,
      (if j = a then (if i < a ∧ f i ≠ f a then p i else 0) else 0)) =
      ∑ i : Fin T, (if i < a ∧ f i ≠ f a then p i else 0) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hr, hcl, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hf : f t = f a
  · simp [hf]
  · have hf' : f a ≠ f t := fun h => hf h.symm
    have hta : t ≠ a := fun h => hf (by rw [h])
    rcases lt_or_gt_of_ne hta with h | h
    · simp [hf, hf', h, not_lt.mpr h.le]
    · simp [hf, hf', h, not_lt.mpr h.le]

theorem leg_contract (q : Fin T → ℝ) (b : ℝ) (a : Fin T) (f : Fin T → Fin m) (B : Fin m) :
    leg (contractLeg q b a) f B = leg q f B + (if f a ≠ B then b else 0) := by
  unfold leg contractLeg
  have h1 : ∀ t, (if f t ≠ B then q t + (if t = a then b else 0) else 0) =
      (if f t ≠ B then q t else 0) + (if t = a then (if f a ≠ B then b else 0) else 0) := by
    intro t
    by_cases ht : t = a
    · subst ht
      by_cases hB : f t = B <;> simp [hB]
    · simp [ht]
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Theorem 1 (cost identity, v₁ contracted into terminal `a`). -/
theorem cost_identity (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ) (a : Fin T)
    (f : Fin T → Fin m) (B : Fin m) :
    cost1 (contractLam lam p a) (contractLeg q b a) f B = cost lam p q b f (f a) B := by
  unfold cost1 cost
  rw [cut_contract, leg_contract]
  ring

/-- Theorem 2a: the contracted one-vertex model never undercuts the two-vertex model. -/
theorem M_le_M1 [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ) (a : Fin T)
    (f : Fin T → Fin m) :
    M lam p q b f ≤ M1 (contractLam lam p a) (contractLeg q b a) f := by
  unfold M1
  refine Finset.le_inf' _ _ fun B _ => ?_
  rw [cost_identity]
  exact Finset.inf'_le (fun AB : Fin m × Fin m => cost lam p q b f AB.1 AB.2)
    (Finset.mem_univ (f a, B))

/-- Theorem 2b (pointwise): equality at `f` iff some optimal placement puts v₁ on block `f a`. -/
theorem M1_eq_M_iff [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (a : Fin T) (f : Fin T → Fin m) :
    M1 (contractLam lam p a) (contractLeg q b a) f = M lam p q b f ↔
      ∃ B, cost lam p q b f (f a) B = M lam p q b f := by
  constructor
  · intro h
    obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m))
      (cost1 (contractLam lam p a) (contractLeg q b a) f)
    refine ⟨B, ?_⟩
    rw [← cost_identity, ← h]
    exact hB.symm
  · rintro ⟨B, hB⟩
    refine le_antisymm ?_ (M_le_M1 lam p q b a f)
    calc M1 (contractLam lam p a) (contractLeg q b a) f
        ≤ cost1 (contractLam lam p a) (contractLeg q b a) f B :=
          Finset.inf'_le _ (Finset.mem_univ B)
      _ = M lam p q b f := by rw [cost_identity, hB]

/-- Theorem 2 (v₁): the contracted data agree with the two-vertex model on every partition
(labelling into `Fin m`, `m ≥ 1`) iff v₁ is anchored at `a`. -/
theorem anchor_iff [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (a : Fin T) :
    (∀ f : Fin T → Fin m, M1 (contractLam lam p a) (contractLeg q b a) f = M lam p q b f) ↔
      ∀ f : Fin T → Fin m, ∃ B, cost lam p q b f (f a) B = M lam p q b f :=
  forall_congr' fun f => M1_eq_M_iff lam p q b a f

/-! ### Symmetric statements: v₂ contracted into terminal `a`. -/

theorem cost_identity₂ (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ) (a : Fin T)
    (f : Fin T → Fin m) (A : Fin m) :
    cost1 (contractLam lam q a) (contractLeg p b a) f A = cost lam p q b f A (f a) := by
  unfold cost1 cost
  rw [cut_contract, leg_contract]
  have e : (if f a ≠ A then b else 0) = (if A ≠ f a then b else 0) := by
    by_cases h : f a = A
    · simp [h]
    · simp [h, Ne.symm h]
  rw [e]
  ring

theorem M_le_M1₂ [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ) (a : Fin T)
    (f : Fin T → Fin m) :
    M lam p q b f ≤ M1 (contractLam lam q a) (contractLeg p b a) f := by
  unfold M1
  refine Finset.le_inf' _ _ fun A _ => ?_
  rw [cost_identity₂]
  exact Finset.inf'_le (fun AB : Fin m × Fin m => cost lam p q b f AB.1 AB.2)
    (Finset.mem_univ (A, f a))

theorem M1_eq_M_iff₂ [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (a : Fin T) (f : Fin T → Fin m) :
    M1 (contractLam lam q a) (contractLeg p b a) f = M lam p q b f ↔
      ∃ A, cost lam p q b f A (f a) = M lam p q b f := by
  constructor
  · intro h
    obtain ⟨A, _, hA⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin m))
      (cost1 (contractLam lam q a) (contractLeg p b a) f)
    refine ⟨A, ?_⟩
    rw [← cost_identity₂, ← h]
    exact hA.symm
  · rintro ⟨A, hA⟩
    refine le_antisymm ?_ (M_le_M1₂ lam p q b a f)
    calc M1 (contractLam lam q a) (contractLeg p b a) f
        ≤ cost1 (contractLam lam q a) (contractLeg p b a) f A :=
          Finset.inf'_le _ (Finset.mem_univ A)
      _ = M lam p q b f := by rw [cost_identity₂, hA]

theorem anchor_iff₂ [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (a : Fin T) :
    (∀ f : Fin T → Fin m, M1 (contractLam lam q a) (contractLeg p b a) f = M lam p q b f) ↔
      ∀ f : Fin T → Fin m, ∃ A, cost lam p q b f A (f a) = M lam p q b f :=
  forall_congr' fun f => M1_eq_M_iff₂ lam p q b a f

/-! ### Negative control: T = m = 2, a = 0, lam = 0, p = (0, 10), q = 0, b = 0, f = id.
v₁ prefers block 1 (cost 0) but contraction pins it to block `f 0 = 0` (cost 10). -/

def cLam : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
def cP : Fin 2 → ℝ := ![0, 10]
def cQ : Fin 2 → ℝ := fun _ => 0
def cF : Fin 2 → Fin 2 := fun t => t

theorem control_cost1 (B : Fin 2) :
    cost1 (contractLam cLam cP 0) (contractLeg cQ 0 0) cF B = 10 := by
  fin_cases B <;>
    simp [cost1, cut, leg, contractLam, contractLeg, cLam, cP, cQ, cF, Fin.sum_univ_two]

theorem control_M_le : M cLam cP cQ 0 cF ≤ 0 := by
  have h : cost cLam cP cQ 0 cF 1 0 = 0 := by
    simp [cost, cut, leg, cLam, cP, cQ, cF, Fin.sum_univ_two]
  refine le_trans ?_ h.le
  exact Finset.inf'_le (fun AB : Fin 2 × Fin 2 => cost cLam cP cQ 0 cF AB.1 AB.2)
    (Finset.mem_univ ((1 : Fin 2), (0 : Fin 2)))

theorem control_M1 : M1 (contractLam cLam cP 0) (contractLeg cQ 0 0) cF = 10 := by
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := Fin 2))
    (cost1 (contractLam cLam cP 0) (contractLeg cQ 0 0) cF)
  unfold M1
  rw [hB, control_cost1]

/-- Negative control: contraction changes the min-cut value for some partition. -/
theorem control_ne : M1 (contractLam cLam cP 0) (contractLeg cQ 0 0) cF ≠ M cLam cP cQ 0 cF := by
  rw [control_M1]
  have := control_M_le
  intro h
  linarith

/-- In the control, v₁ is not anchored at terminal 0 (for `f = cF`). -/
theorem control_not_anchored : ¬ ∃ B, cost cLam cP cQ 0 cF (cF 0) B = M cLam cP cQ 0 cF := by
  rintro ⟨B, hB⟩
  rw [← cost_identity, control_cost1] at hB
  have := control_M_le
  linarith

/-- The control falsifies the left side of `anchor_iff` (with `m = 2`). -/
theorem control_anchor_fails :
    ¬ ∀ f : Fin 2 → Fin 2, M1 (contractLam cLam cP 0) (contractLeg cQ 0 0) f = M cLam cP cQ 0 f :=
  fun h => control_ne (h cF)

end EI042Anchor

end Emergence.Reconstruction
