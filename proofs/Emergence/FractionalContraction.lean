module

public import Emergence.GraphPrices
public import Emergence.FiniteDomination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Average the output cuts against one distribution that works for all vertex pairs.
Extra bulk copies of the terminal words identify their means at zero input distance. -/
@[expose] public section

namespace Emergence.Fractional
open Weighted

variable {I J : Type} [Fintype I] [Fintype J] {p b : Nat}

structure RealCert (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (β : J → NNReal) where
  value : (I → Bool) → J → ℝ
  bounds : ∀ x j, 0 ≤ value x j ∧ value x j ≤ β j
  boundary : ∀ c j, value (pin L c) j = if pin R c j then (β j : ℝ) else 0
  contracts : ∀ x y, ∑ j, |value x j - value y j| ≤ (realDistance a x y)

private def amount (β : NNReal) (v : Bool) : ℝ := if v then β else 0

private theorem amount_diff (β : NNReal) (x y : Bool) :
    |amount β x - amount β y| = if x = y then 0 else (β : ℝ) := by
  cases x <;> cases y <;> simp [amount, abs_of_nonneg β.coe_nonneg]

private theorem mean_l1 {A : Type} [Fintype A] (μ : A → ℝ) (hn : ∀ t, 0 ≤ μ t)
    (β : J → NNReal) (x y : A → J → Bool) :
    ∑ j, |(∑ t, μ t * amount (β j) (x t j)) - ∑ t, μ t * amount (β j) (y t j)| ≤
    ∑ t, μ t * (realDistance β (x t) (y t)) := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ j, ∑ t, |μ t * (amount (β j) (x t j) - amount (β j) (y t j))| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      simp only [abs_mul, abs_of_nonneg (hn t), amount_diff, realDistance, distance, NNReal.coe_sum,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp

/-- A distribution on all output cut families with a simultaneous bound for every vertex pair. -/
theorem common_cuts [DecidableEq J] (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (β : J → NNReal) (valid : GraphValid L R a β) (s : I → Finset (Fin b)) :
    ∃ μ : (J → Finset (Fin b)) → ℝ, (∀ t, 0 ≤ μ t) ∧ (∑ t, μ t = 1) ∧
      ∀ u v : Vertex p b,
        ∑ t, μ t * (realDistance β (labels R t u) (labels R t v)) ≤
          (realDistance a (labels L s u) (labels L s v)) := by
  classical
  let cost (t : J → Finset (Fin b)) (e : Vertex p b × Vertex p b) :=
    (realDistance β (labels R t e.1) (labels R t e.2))
  let cap (e : Vertex p b × Vertex p b) :=
    (realDistance a (labels L s e.1) (labels L s e.2))
  obtain ⟨μ, hn, hsum, h⟩ := finite_domination cost cap (priced_cuts L R a β valid s)
  exact ⟨μ, hn, hsum, fun u v => h (u, v)⟩

/-- Graph validity on all finite static terminal graphs gives a full-cube real contraction. -/
theorem graph_valid_real (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (β : J → NNReal) (valid : GraphValid L R a β) :
    Nonempty (RealCert L R a β) := by
  classical
  let n := Fintype.card (I → Bool)
  let idx : (I → Bool) ≃ Fin n := Fintype.equivFin _
  let s (i : I) := Finset.univ.filter fun k : Fin n => idx.symm k i = true
  let bulk (x : I → Bool) : Vertex p n := .inr (idx x)
  have input (x : I → Bool) : labels L s (bulk x) = x := by
    funext i
    simp [labels, s, bulk]
  obtain ⟨μ, hn, hsum, h⟩ := common_cuts L R a β valid s
  let mean (v : Vertex p n) (j : J) := ∑ t, μ t * amount (β j) (labels R t v j)
  have lip (u v : Vertex p n) :
      ∑ j, |mean u j - mean v j| ≤ (realDistance a (labels L s u) (labels L s v)) :=
    (mean_l1 μ hn β (fun t => labels R t u) (fun t => labels R t v)).trans (h u v)
  refine ⟨⟨fun x => mean (bulk x), ?_, ?_, ?_⟩⟩
  · intro x j
    constructor
    · exact Finset.sum_nonneg fun t _ => mul_nonneg (hn t) (by
        unfold amount
        split <;> positivity)
    · calc
        _ ≤ ∑ t, μ t * (β j : ℝ) := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (by unfold amount; split <;> first | exact le_rfl | exact (β j).coe_nonneg) (hn t)
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  · intro c j
    have H := lip (bulk (pin L c)) (.inl c)
    rw [input] at H
    change _ ≤ (realDistance a (pin L c) (pin L c)) at H
    simp only [realDistance, distance, ite_true, Finset.sum_const_zero, NNReal.coe_zero] at H
    have hj := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
      abs_nonneg (mean (bulk (pin L c)) k - mean (.inl c) k)) (Finset.mem_univ j)
    have eq := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hj.trans H) (abs_nonneg _)))
    rw [eq]
    change (∑ t, μ t * amount (β j) (pin R c j)) = _
    rw [← Finset.sum_mul, hsum, one_mul]
    rfl
  · intro x y
    simpa only [input] using lip (bulk x) (bulk y)

end Emergence.Fractional
