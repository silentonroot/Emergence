module

public import Emergence.IshikawaRepair
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Level-Set Convexity Decomposition Theorem for 1D Multi-Label Shift-Expansion

This module formalizes the exact theoretical boundary of 1D multi-label convex shift-expansion
(`Emergence.IshikawaRepair`):

* `convex_pos_step_le` and `convex_neg_step_le`: For any discretely convex `g : ℤ → ℤ`
  (`∀ t, 2 * g t ≤ g (t + 1) + g (t - 1)`), `n * (g 1 - g 0) ≤ g n - g 0` and
  `n * (g (-1) - g 0) ≤ g (-n) - g 0` for every `n : ℕ`.
* `levelSet_edge_bound`: For any discretely convex `g : ℤ → ℤ`, any bound `M : ℕ`, and any
  integers `a, b ∈ [-M, M]`, the sum of binary level-set energy differences across all positive
  thresholds `m ∈ {1..M}` (`1[· ≥ m]`) and negative thresholds `m ∈ {1..M}` (`-1[· ≤ -m]`)
  lower-bounds the multi-label energy difference `g (a - b) - g 0`.
* `graph_levelSet_decomp`: Summing over any finite weighted edge set with `∀ e ∈ edges, 0 ≤ w e`,
  `∑ m ∈ Icc 1 M, ΔE(+posLevel k m) + ∑ m ∈ Icc 1 M, ΔE(-negLevel k m) ≤ ΔE(k)`.
* `binary_local_min_implies_multilabel_local_min`: For any interval-closed per-vertex
  feasibility predicate `F : V → ℤ → Prop` containing `0` (such as coordinate boxes and `L1`
  pin balls by `IshikawaRepair.box_feasible_between` and `l1Ball_feasible_between`), if `base`
  is a binary `{0, 1}` local minimum along both `+δ` and `-δ`, then NO bounded integer shift
  field `k : V → ℤ` along `δ` can strictly decrease total weighted contraction excess.
-/

@[expose] public section

namespace Emergence.LevelSetDecomposition

open Finset
open Emergence.IshikawaRepair

/-! ### Discrete Convexity Slope Monotonicity -/

private lemma convex_fwd_mono {g : ℤ → ℤ}
    (hconv : ∀ t : ℤ, 2 * g t ≤ g (t + 1) + g (t - 1)) :
    ∀ n : ℕ, g 1 - g 0 ≤ g ((n : ℤ) + 1) - g (n : ℤ) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hc := hconv ((k : ℤ) + 1)
    have hstep : g ((k : ℤ) + 1) - g (k : ℤ) ≤ g ((k : ℤ) + 1 + 1) - g ((k : ℤ) + 1) := by
      have : ((k : ℤ) + 1) - 1 = (k : ℤ) := by ring
      rw [this] at hc
      linarith
    push_cast
    linarith

private lemma convex_bwd_mono {g : ℤ → ℤ}
    (hconv : ∀ t : ℤ, 2 * g t ≤ g (t + 1) + g (t - 1)) :
    ∀ n : ℕ, g (-1) - g 0 ≤ g (-((n : ℤ) + 1)) - g (-(n : ℤ)) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hc := hconv (-((k : ℤ) + 1))
    have h1 : -((k : ℤ) + 1) + 1 = -(k : ℤ) := by ring
    have h2 : -((k : ℤ) + 1) - 1 = -(((k : ℤ) + 1) + 1) := by ring
    rw [h1, h2] at hc
    push_cast
    linarith

/-- For discretely convex `g : ℤ → ℤ` and any `n : ℕ`, `n * (g 1 - g 0) ≤ g n - g 0`. -/
theorem convex_pos_step_le {g : ℤ → ℤ}
    (hconv : ∀ t : ℤ, 2 * g t ≤ g (t + 1) + g (t - 1)) (n : ℕ) :
    (n : ℤ) * (g 1 - g 0) ≤ g (n : ℤ) - g 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hm := convex_fwd_mono hconv k
    push_cast
    linarith

/-- For discretely convex `g : ℤ → ℤ` and any `n : ℕ`, `n * (g (-1) - g 0) ≤ g (-n) - g 0`. -/
theorem convex_neg_step_le {g : ℤ → ℤ}
    (hconv : ∀ t : ℤ, 2 * g t ≤ g (t + 1) + g (t - 1)) (n : ℕ) :
    (n : ℤ) * (g (-1) - g 0) ≤ g (-(n : ℤ)) - g 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hm := convex_bwd_mono hconv k
    push_cast
    linarith

/-! ### Level-Set Decomposition on Single Edges -/

/-- Binary indicator `1` if `p` holds, else `0`. -/
def ind (p : Bool) : ℤ :=
  if p then 1 else 0

/-- Positive level-set indicator `1[k v ≥ m]` for threshold `m : ℕ`. -/
def posLevel {V : Type} (k : V → ℤ) (m : ℕ) (v : V) : Bool :=
  decide ((m : ℤ) ≤ k v)

/-- Negative level-set indicator `1[k v ≤ -m]` for threshold `m : ℕ`. -/
def negLevel {V : Type} (k : V → ℤ) (m : ℕ) (v : V) : Bool :=
  decide (k v ≤ -(m : ℤ))

private lemma sum_pos_ind (M : ℕ) (a : ℤ) (ha : a ≤ M) :
    (∑ m ∈ Icc 1 M, ind (decide ((m : ℤ) ≤ a))) = max 0 a := by
  induction M generalizing a with
  | zero =>
    simp only [Nat.cast_zero] at ha
    have : Icc 1 0 = ∅ := by decide
    rw [this, Finset.sum_empty]
    omega
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    by_cases htop : ((k + 1 : ℕ) : ℤ) ≤ a
    · have haeq : a = ((k + 1 : ℕ) : ℤ) := by omega
      subst haeq
      have hsub : ∀ m ∈ Icc 1 k, ind (decide ((m : ℤ) ≤ ((k + 1 : ℕ) : ℤ))) = ind (decide ((m : ℤ) ≤ (k : ℤ))) := by
        intro m hm
        simp only [mem_Icc] at hm
        have h1 : (m : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        have h2 : (m : ℤ) ≤ (k : ℤ) := by omega
        rw [ind, ind, decide_eq_true h1, decide_eq_true h2]
      rw [Finset.sum_congr rfl hsub, ih (k : ℤ) (le_refl _)]
      have hself : ((k + 1 : ℕ) : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := le_refl _
      rw [ind, decide_eq_true hself]
      simp only [↓reduceIte]
      omega
    · have hak : a ≤ (k : ℤ) := by omega
      rw [ih a hak]
      rw [ind, decide_eq_false htop]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]

private lemma sum_neg_ind (M : ℕ) (a : ℤ) (ha : -(M : ℤ) ≤ a) :
    (∑ m ∈ Icc 1 M, ind (decide (a ≤ -(m : ℤ)))) = max 0 (-a) := by
  have hconv : ∀ m ∈ Icc 1 M, ind (decide (a ≤ -(m : ℤ))) = ind (decide ((m : ℤ) ≤ -a)) := by
    intro m _
    have hiff : a ≤ -(m : ℤ) ↔ (m : ℤ) ≤ -a := by omega
    simp [ind, hiff]
  rw [Finset.sum_congr rfl hconv]
  exact sum_pos_ind M (-a) (by omega)

/-- **Single-Edge Level-Set Inequality:**
For any discretely convex `g : ℤ → ℤ`, bound `M : ℕ`, and integers `a, b ∈ [-M, M]`,
the sum of positive and negative level-set excess changes lower-bounds `g (a - b) - g 0`. -/
theorem levelSet_edge_bound {g : ℤ → ℤ}
    (hconv : ∀ t : ℤ, 2 * g t ≤ g (t + 1) + g (t - 1))
    (M : ℕ) {a b : ℤ} (haL : -(M : ℤ) ≤ a) (haU : a ≤ M)
    (hbL : -(M : ℤ) ≤ b) (hbU : b ≤ M) :
    (∑ m ∈ Icc 1 M, (g (ind (decide ((m : ℤ) ≤ a)) - ind (decide ((m : ℤ) ≤ b))) - g 0)) +
    (∑ m ∈ Icc 1 M, (g (ind (decide (b ≤ -(m : ℤ))) - ind (decide (a ≤ -(m : ℤ)))) - g 0)) ≤
    g (a - b) - g 0 := by
  rcases le_total b a with hba | hab
  · -- Case a ≥ b: every level-set difference is 0 or +1
    have hpos : ∀ m ∈ Icc 1 M,
        g (ind (decide ((m : ℤ) ≤ a)) - ind (decide ((m : ℤ) ≤ b))) - g 0 =
        (ind (decide ((m : ℤ) ≤ a)) - ind (decide ((m : ℤ) ≤ b))) * (g 1 - g 0) := by
      intro m _
      unfold ind
      by_cases h1 : (m : ℤ) ≤ a <;> by_cases h2 : (m : ℤ) ≤ b <;> simp [h1, h2]; omega
    have hneg : ∀ m ∈ Icc 1 M,
        g (ind (decide (b ≤ -(m : ℤ))) - ind (decide (a ≤ -(m : ℤ)))) - g 0 =
        (ind (decide (b ≤ -(m : ℤ))) - ind (decide (a ≤ -(m : ℤ)))) * (g 1 - g 0) := by
      intro m _
      unfold ind
      by_cases h1 : b ≤ -(m : ℤ) <;> by_cases h2 : a ≤ -(m : ℤ) <;> simp [h1, h2]; omega
    rw [Finset.sum_congr rfl hpos, Finset.sum_congr rfl hneg,
        ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        sum_pos_ind M a haU, sum_pos_ind M b hbU,
        sum_neg_ind M b hbL, sum_neg_ind M a haL]
    have hcnt : (max 0 a - max 0 b) + (max 0 (-b) - max 0 (-a)) = ((a - b).toNat : ℤ) := by omega
    rw [hcnt]
    have hle := convex_pos_step_le hconv (a - b).toNat
    have heq : ((a - b).toNat : ℤ) = a - b := by omega
    rw [heq]
    simpa [heq] using hle
  · -- Case a ≤ b: every level-set difference is 0 or -1
    have hpos : ∀ m ∈ Icc 1 M,
        g (ind (decide ((m : ℤ) ≤ a)) - ind (decide ((m : ℤ) ≤ b))) - g 0 =
        (ind (decide ((m : ℤ) ≤ b)) - ind (decide ((m : ℤ) ≤ a))) * (g (-1) - g 0) := by
      intro m _
      unfold ind
      by_cases h1 : (m : ℤ) ≤ a <;> by_cases h2 : (m : ℤ) ≤ b <;> simp [h1, h2]; omega
    have hneg : ∀ m ∈ Icc 1 M,
        g (ind (decide (b ≤ -(m : ℤ))) - ind (decide (a ≤ -(m : ℤ)))) - g 0 =
        (ind (decide (a ≤ -(m : ℤ))) - ind (decide (b ≤ -(m : ℤ)))) * (g (-1) - g 0) := by
      intro m _
      unfold ind
      by_cases h1 : b ≤ -(m : ℤ) <;> by_cases h2 : a ≤ -(m : ℤ) <;> simp [h1, h2]; omega
    rw [Finset.sum_congr rfl hpos, Finset.sum_congr rfl hneg,
        ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        sum_pos_ind M b hbU, sum_pos_ind M a haU,
        sum_neg_ind M a haL, sum_neg_ind M b hbL]
    have hcnt : (max 0 b - max 0 a) + (max 0 (-a) - max 0 (-b)) = ((b - a).toNat : ℤ) := by omega
    rw [hcnt]
    have hle := convex_neg_step_le hconv (b - a).toNat
    have heq : -((b - a).toNat : ℤ) = a - b := by omega
    rw [heq] at hle
    exact hle

/-! ### Global Graph Level-Set Convexity Decomposition & Local-to-Global Corollary -/

/-- Total weighted contraction excess change `ΔE(k) = ∑_e (g_e(k(u) - k(v)) - g_e(0))`. -/
def graphEnergyDelta {V E J : Type} [Fintype J]
    (edges : Finset E) (src dst : E → V) (w cap : E → ℤ)
    (base : V → J → ℤ) (δ : J → ℤ) (k : V → ℤ) : ℤ :=
  ∑ e ∈ edges,
    (w e * edgeExcess (cap e)
        (intShift (base (src e)) δ (k (src e)))
        (intShift (base (dst e)) δ (k (dst e)))
      - intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ 0)

/-- **Global Level-Set Convexity Decomposition Theorem:**
For any finite weighted edge set with `∀ e ∈ edges, 0 ≤ w e`, any single direction `δ`, and any
bounded integer shift field `k : V → ℤ` (`|k v| ≤ M`), the sum of all positive and negative
binary level-set energy changes lower-bounds `graphEnergyDelta ... k`. -/
theorem graph_levelSet_decomp {V E J : Type} [Fintype J]
    (edges : Finset E) (src dst : E → V) (w cap : E → ℤ)
    (hw : ∀ e ∈ edges, 0 ≤ w e) (base : V → J → ℤ) (δ : J → ℤ)
    (M : ℕ) (k : V → ℤ) (hbd : ∀ v, -(M : ℤ) ≤ k v ∧ k v ≤ M) :
    (∑ m ∈ Icc 1 M, graphEnergyDelta edges src dst w cap base δ (fun v => ind (posLevel k m v))) +
    (∑ m ∈ Icc 1 M, graphEnergyDelta edges src dst w cap base δ (fun v => -ind (negLevel k m v))) ≤
    graphEnergyDelta edges src dst w cap base δ k := by
  unfold graphEnergyDelta
  rw [Finset.sum_comm, Finset.sum_comm (s := Icc 1 M), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hconv := intShiftExcess_convex (hw e he) (cap e) (base (src e)) (base (dst e)) δ
  have h1 : ∀ m ∈ Icc 1 M,
      w e * edgeExcess (cap e)
          (intShift (base (src e)) δ (ind (posLevel k m (src e))))
          (intShift (base (dst e)) δ (ind (posLevel k m (dst e))))
        - intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ 0
      = intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ
          (ind (decide ((m : ℤ) ≤ k (src e))) - ind (decide ((m : ℤ) ≤ k (dst e))))
        - intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ 0 := by
    intro m _
    rw [intShiftExcess_diff]
    rfl
  have h2 : ∀ m ∈ Icc 1 M,
      w e * edgeExcess (cap e)
          (intShift (base (src e)) δ (-ind (negLevel k m (src e))))
          (intShift (base (dst e)) δ (-ind (negLevel k m (dst e))))
        - intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ 0
      = intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ
          (ind (decide (k (dst e) ≤ -(m : ℤ))) - ind (decide (k (src e) ≤ -(m : ℤ))))
        - intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ 0 := by
    intro m _
    rw [intShiftExcess_diff]
    have hsub : -ind (negLevel k m (src e)) - -ind (negLevel k m (dst e)) =
        ind (decide (k (dst e) ≤ -(m : ℤ))) - ind (decide (k (src e) ≤ -(m : ℤ))) := by
      unfold negLevel; ring
    rw [hsub]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, intShiftExcess_diff]
  exact levelSet_edge_bound hconv M (hbd (src e)).1 (hbd (src e)).2 (hbd (dst e)).1 (hbd (dst e)).2

/-- **Local-to-Global 1D Optimality Corollary:**
Let `F : V → ℤ → Prop` be any per-vertex feasibility predicate containing `0` and closed under
integer intervals (such as coordinate boxes + `L1` pin balls). If `base` is a binary `{0, 1}`
local minimum along both `+δ` and `-δ`, then NO bounded feasible integer shift field `k : V → ℤ`
along `δ` can strictly decrease total weighted contraction excess (`0 ≤ ΔE(k)`). -/
theorem binary_local_min_implies_multilabel_local_min {V E J : Type} [Fintype J]
    (edges : Finset E) (src dst : E → V) (w cap : E → ℤ)
    (hw : ∀ e ∈ edges, 0 ≤ w e) (base : V → J → ℤ) (δ : J → ℤ)
    (F : V → ℤ → Prop) (hF0 : ∀ v, F v 0)
    (hFint : ∀ v a b c, a ≤ b → b ≤ c → F v a → F v c → F v b)
    (hmin_pos : ∀ x : V → Bool, (∀ v, F v (ind (x v))) →
      0 ≤ graphEnergyDelta edges src dst w cap base δ (fun v => ind (x v)))
    (hmin_neg : ∀ y : V → Bool, (∀ v, F v (-ind (y v))) →
      0 ≤ graphEnergyDelta edges src dst w cap base δ (fun v => -ind (y v)))
    (M : ℕ) (k : V → ℤ) (hbd : ∀ v, -(M : ℤ) ≤ k v ∧ k v ≤ M) (hFk : ∀ v, F v (k v)) :
    0 ≤ graphEnergyDelta edges src dst w cap base δ k := by
  have hdecomp := graph_levelSet_decomp edges src dst w cap hw base δ M k hbd
  have hpos_nn : 0 ≤ ∑ m ∈ Icc 1 M,
      graphEnergyDelta edges src dst w cap base δ (fun v => ind (posLevel k m v)) := by
    refine Finset.sum_nonneg fun m hm => hmin_pos (posLevel k m) fun v => ?_
    simp only [mem_Icc] at hm
    unfold posLevel ind
    by_cases h : (m : ℤ) ≤ k v
    · simp only [decide_eq_true h, ↓reduceIte]
      exact hFint v 0 1 (k v) (by omega) (by omega) (hF0 v) (hFk v)
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact hF0 v
  have hneg_nn : 0 ≤ ∑ m ∈ Icc 1 M,
      graphEnergyDelta edges src dst w cap base δ (fun v => -ind (negLevel k m v)) := by
    refine Finset.sum_nonneg fun m hm => hmin_neg (negLevel k m) fun v => ?_
    simp only [mem_Icc] at hm
    unfold negLevel ind
    by_cases h : k v ≤ -(m : ℤ)
    · simp only [decide_eq_true h, ↓reduceIte]
      exact hFint v (k v) (-1) 0 (by omega) (by omega) (hFk v) (hF0 v)
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, neg_zero]
      exact hF0 v
  linarith

end Emergence.LevelSetDecomposition
