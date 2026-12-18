module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multi-Label (5-Label) Ishikawa Convex Shift-Expansion Repair Principle

This module generalizes `Emergence.SubmodularRepair` from binary shifts `k ∈ {0, 1}` to
exact 5-label Ishikawa shift-expansion `k ∈ {-2, -1, 0, +1, +2}` (underlying `f7_ishikawa.c`):

* `intShiftExcess_convex`: For any finite index type `J`, `w ≥ 0`, `cap : ℤ`, base vectors
  `u, v : J → ℤ`, and uniform shift `δ : J → ℤ`, the integer-step excess
    `g(t) = w * max 0 (‖(u - v) + t • δ‖₁ - cap)`
  is convex on `ℤ`: `2 * g t ≤ g (t + 1) + g (t - 1)` for all `t : ℤ`.
* `box_feasible_between` and `l1Ball_feasible_between`: Along any line `x + t • δ`, both
  coordinate box bounds `[lo, hi]` and `L1` pin balls `‖x + t • δ - p‖₁ ≤ rad` are convex
  (interval-closed on `ℤ`), proving that the feasible subset of `{-2, -1, 0, 1, 2}` at
  every vertex is always a contiguous interval `[k_min, k_max]` enforceably represented by
  monotone threshold fixing.
* `ishikawa5EdgeCut_caps_nonneg`, `ishikawa5EdgeOffset_zero_of_clean`,
  `ishikawa5EdgeCut_exact`, and `ishikawa5GraphEnergy_exact`: Exact zero-offset 4-layer
  Ishikawa `s`-`t` cut representation for all 5-label assignments `k : V → Fin 5` (encoding
  `k(v) - 2 ∈ {-2, -1, 0, 1, 2}`), with every arc capacity non-negative and zero unary
  arcs on every clean edge (`g 0 = 0`).
-/

@[expose] public section

namespace Emergence.IshikawaRepair

open Finset

/-! ### Core Definitions -/

/-- `L1` distance between two integer vectors indexed by a finite type `J`. -/
def l1Dist {J : Type} [Fintype J] (a b : J → ℤ) : ℤ :=
  ∑ j : J, |a j - b j|

/-- Contraction excess `max 0 (‖a - b‖₁ - cap)`. -/
def edgeExcess {J : Type} [Fintype J] (cap : ℤ) (a b : J → ℤ) : ℤ :=
  max 0 (l1Dist a b - cap)

/-- Integer-scaled shifted vector `u + t • δ`. -/
def intShift {J : Type} (u δ : J → ℤ) (t : ℤ) : J → ℤ :=
  fun j => u j + t * δ j

/-- Weighted integer-step edge excess `g(t) = w * max 0 (‖(u + t • δ) - v‖₁ - cap)`. -/
def intShiftExcess {J : Type} [Fintype J] (w cap : ℤ) (u v δ : J → ℤ) (t : ℤ) : ℤ :=
  w * edgeExcess cap (intShift u δ t) v

/-- Non-negativity of `intShiftExcess` for `w ≥ 0`. -/
theorem intShiftExcess_nonneg {J : Type} [Fintype J]
    {w : ℤ} (hw : 0 ≤ w) (cap : ℤ) (u v δ : J → ℤ) (t : ℤ) :
    0 ≤ intShiftExcess w cap u v δ t := by
  unfold intShiftExcess edgeExcess
  exact mul_nonneg hw (le_max_left 0 _)

/-! ### Discrete Convexity of `intShiftExcess` on `ℤ` -/

private lemma abs_intShift_convex (a d t : ℤ) :
    2 * |a + t * d| ≤ |a + (t + 1) * d| + |a + (t - 1) * d| := by
  have h := abs_add_le (a + (t + 1) * d) (a + (t - 1) * d)
  have hsum : (a + (t + 1) * d) + (a + (t - 1) * d) = 2 * (a + t * d) := by ring
  rw [hsum, abs_mul] at h
  have h2 : |(2 : ℤ)| = 2 := by decide
  rw [h2] at h
  exact h

/-- **Discrete Convexity on `ℤ`:** For any finite `J`, `w ≥ 0`, `cap`, `u`, `v`, `δ`, and `t : ℤ`,
`2 * g(t) ≤ g(t + 1) + g(t - 1)`. -/
theorem intShiftExcess_convex {J : Type} [Fintype J]
    {w : ℤ} (hw : 0 ≤ w) (cap : ℤ) (u v δ : J → ℤ) (t : ℤ) :
    2 * intShiftExcess w cap u v δ t ≤
      intShiftExcess w cap u v δ (t + 1) + intShiftExcess w cap u v δ (t - 1) := by
  unfold intShiftExcess edgeExcess l1Dist intShift
  have hdist : 2 * ∑ j : J, |u j + t * δ j - v j| ≤
      (∑ j : J, |u j + (t + 1) * δ j - v j|) + (∑ j : J, |u j + (t - 1) * δ j - v j|) := by
    rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := abs_intShift_convex (u j - v j) (δ j) t
    have h0 : u j + t * δ j - v j = (u j - v j) + t * δ j := by ring
    have h1 : u j + (t + 1) * δ j - v j = (u j - v j) + (t + 1) * δ j := by ring
    have h2 : u j + (t - 1) * δ j - v j = (u j - v j) + (t - 1) * δ j := by ring
    rw [h0, h1, h2]
    linarith
  have hmax : 2 * max 0 ((∑ j : J, |u j + t * δ j - v j|) - cap) ≤
      max 0 ((∑ j : J, |u j + (t + 1) * δ j - v j|) - cap) +
      max 0 ((∑ j : J, |u j + (t - 1) * δ j - v j|) - cap) := by
    have h0a := le_max_left (0 : ℤ) ((∑ j : J, |u j + (t + 1) * δ j - v j|) - cap)
    have h0b := le_max_left (0 : ℤ) ((∑ j : J, |u j + (t - 1) * δ j - v j|) - cap)
    have h1a := le_max_right (0 : ℤ) ((∑ j : J, |u j + (t + 1) * δ j - v j|) - cap)
    have h1b := le_max_right (0 : ℤ) ((∑ j : J, |u j + (t - 1) * δ j - v j|) - cap)
    rcases max_cases (0 : ℤ) ((∑ j : J, |u j + t * δ j - v j|) - cap) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      linarith
  nlinarith

/-- Translation invariance: shifting `u` by `ku • δ` and `v` by `kv • δ` depends only on `ku - kv`. -/
theorem intShiftExcess_diff {J : Type} [Fintype J]
    (w cap : ℤ) (u v δ : J → ℤ) (ku kv : ℤ) :
    w * edgeExcess cap (intShift u δ ku) (intShift v δ kv) =
      intShiftExcess w cap u v δ (ku - kv) := by
  unfold intShiftExcess edgeExcess l1Dist intShift
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (u j + ku * δ j) - (v j + kv * δ j) = (u j + (ku - kv) * δ j) - v j := by ring
  rw [h]

/-! ### Interval Feasibility of Coordinate Boxes and `L1` Pin Balls Along Any Shift Line -/

/-- Coordinate-box feasibility along any shift line `x + t • δ` is interval-closed on `ℤ`. -/
theorem box_feasible_between {J : Type} (x δ lo hi : J → ℤ) {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (ha : ∀ j, lo j ≤ intShift x δ a j ∧ intShift x δ a j ≤ hi j)
    (hc : ∀ j, lo j ≤ intShift x δ c j ∧ intShift x δ c j ≤ hi j) :
    ∀ j, lo j ≤ intShift x δ b j ∧ intShift x δ b j ≤ hi j := by
  intro j
  unfold intShift at *
  have ⟨hal, hah⟩ := ha j
  have ⟨hcl, hch⟩ := hc j
  rcases le_or_gt (δ j) 0 with hd | hd <;> constructor <;> nlinarith

private lemma abs_between_weighted (z d a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (c - a) * |z + b * d| ≤ (c - b) * |z + a * d| + (b - a) * |z + c * d| := by
  have hca : 0 ≤ c - a := by omega
  have hcb : 0 ≤ c - b := by omega
  have hba : 0 ≤ b - a := by omega
  have h1 : (c - a) * |z + b * d| = |(c - a) * (z + b * d)| := by
    rw [abs_mul, abs_of_nonneg hca]
  have h2 : (c - b) * |z + a * d| = |(c - b) * (z + a * d)| := by
    rw [abs_mul, abs_of_nonneg hcb]
  have h3 : (b - a) * |z + c * d| = |(b - a) * (z + c * d)| := by
    rw [abs_mul, abs_of_nonneg hba]
  rw [h1, h2, h3]
  have hlin : (c - a) * (z + b * d) = (c - b) * (z + a * d) + (b - a) * (z + c * d) := by ring
  rw [hlin]
  exact abs_add_le _ _

/-- **`L1` Pin-Ball Interval Feasibility:** If `x + a • δ` and `x + c • δ` both lie in an
`L1` ball `‖· - p‖₁ ≤ rad`, then every integer `b` with `a ≤ b ≤ c` also lies in the ball. -/
theorem l1Ball_feasible_between {J : Type} [Fintype J] (x δ p : J → ℤ) (rad : ℤ)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : l1Dist (intShift x δ a) p ≤ rad)
    (hc : l1Dist (intShift x δ c) p ≤ rad) :
    l1Dist (intShift x δ b) p ≤ rad := by
  rcases eq_or_lt_of_le (le_trans hab hbc) with heq | hlt
  · have : b = a := by omega
    subst this; exact ha
  · have hca_pos : 0 < c - a := by omega
    have hweighted : (c - a) * l1Dist (intShift x δ b) p ≤
        (c - b) * l1Dist (intShift x δ a) p + (b - a) * l1Dist (intShift x δ c) p := by
      unfold l1Dist intShift
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := abs_between_weighted (x j - p j) (δ j) a b c hab hbc
      have e1 : x j + b * δ j - p j = (x j - p j) + b * δ j := by ring
      have e2 : x j + a * δ j - p j = (x j - p j) + a * δ j := by ring
      have e3 : x j + c * δ j - p j = (x j - p j) + c * δ j := by ring
      rw [e1, e2, e3]
      exact h
    have hrhs : (c - b) * l1Dist (intShift x δ a) p + (b - a) * l1Dist (intShift x δ c) p ≤
        (c - a) * rad := by
      nlinarith
    nlinarith

/-! ### Exact Zero-Offset 5-Label Ishikawa `s`-`t` Cut Construction -/

/-- Directed `s`-`t` cut indicator: `1` iff `a = true` (`s`-side) and `b = false` (`t`-side). -/
def cutInd (a b : Bool) : ℤ :=
  if a && !b then 1 else 0

/-- Monotone 4-threshold encoding of `a : Fin 5` (`k = a - 2 ∈ {-2, -1, 0, 1, 2}`):
`thresh a i = true` iff `i < a`. -/
def thresh (a : Fin 5) (i : Fin 4) : Bool :=
  decide (i.val < a.val)

/-- Second discrete difference `Δ²g(d) = g(d + 1) - 2 * g(d) + g(d - 1)`. -/
def d2 (g : ℤ → ℤ) (d : ℤ) : ℤ :=
  g (d + 1) - 2 * g d + g (d - 1)

/-- Off-diagonal Ishikawa cross-layer arcs `(u, i) → (v, j)` for `i > j` and
`(v, j) → (u, i)` for `j > i`, with weights `Δ²g(|i - j|)` / `Δ²g(-|i - j|)`. -/
def ishikawa5OffDiag (g : ℤ → ℤ) (a b : Fin 5) : ℤ :=
  d2 g 1 * (cutInd (thresh a 1) (thresh b 0) + cutInd (thresh a 2) (thresh b 1) + cutInd (thresh a 3) (thresh b 2)) +
  d2 g 2 * (cutInd (thresh a 2) (thresh b 0) + cutInd (thresh a 3) (thresh b 1)) +
  d2 g 3 * cutInd (thresh a 3) (thresh b 0) +
  d2 g (-1) * (cutInd (thresh b 1) (thresh a 0) + cutInd (thresh b 2) (thresh a 1) + cutInd (thresh b 3) (thresh a 2)) +
  d2 g (-2) * (cutInd (thresh b 2) (thresh a 0) + cutInd (thresh b 3) (thresh a 1)) +
  d2 g (-3) * cutInd (thresh b 3) (thresh a 0)

/-- Sum of `4` diagonal cut indicators `(u, i) → (v, i)`. -/
def diagCutSum (a b : Fin 5) : ℤ :=
  cutInd (thresh a 0) (thresh b 0) + cutInd (thresh a 1) (thresh b 1) +
  cutInd (thresh a 2) (thresh b 2) + cutInd (thresh a 3) (thresh b 3)

/-- Sum of `4` source-to-layer cut indicators `s → (u, i)`. -/
def srcCutSum (a : Fin 5) : ℤ :=
  cutInd true (thresh a 0) + cutInd true (thresh a 1) +
  cutInd true (thresh a 2) + cutInd true (thresh a 3)

/-- Sum of `4` layer-to-sink cut indicators `(v, i) → t`. -/
def snkCutSum (b : Fin 5) : ℤ :=
  cutInd (thresh b 0) false + cutInd (thresh b 1) false +
  cutInd (thresh b 2) false + cutInd (thresh b 3) false

/-- **Zero-Offset 5-Label Ishikawa Single-Edge `s`-`t` Cut** matching `f7_ishikawa.c`:
Splits on `dp = g(1) - g(0)` and `dm = g(-1) - g(0)` so clean edges (`dp ≥ 0 ∧ dm ≥ 0`)
have ZERO unary arcs and ZERO offset. -/
def ishikawa5EdgeCut (g : ℤ → ℤ) (a b : Fin 5) : ℤ :=
  let dp := g 1 - g 0
  let dm := g (-1) - g 0
  ishikawa5OffDiag g a b +
    if dp < 0 then
      (dp + dm) * diagCutSum b a + (-dp) * (srcCutSum a + snkCutSum b)
    else if dm < 0 then
      (dp + dm) * diagCutSum a b + (-dm) * (srcCutSum b + snkCutSum a)
    else
      dp * diagCutSum a b + dm * diagCutSum b a

/-- Assignment-independent offset of `ishikawa5EdgeCut`. -/
def ishikawa5EdgeOffset (g : ℤ → ℤ) : ℤ :=
  let dp := g 1 - g 0
  let dm := g (-1) - g 0
  if dp < 0 then 4 * (-dp)
  else if dm < 0 then 4 * (-dm)
  else 0

/-- **Clean-Edge Zero-Unary Property:** Whenever `g 0 = 0` and `g` is non-negative,
`ishikawa5EdgeOffset g = 0` and both `dp ≥ 0` and `dm ≥ 0` (so clean edges add zero unary arcs). -/
theorem ishikawa5EdgeOffset_zero_of_clean {g : ℤ → ℤ}
    (h0 : g 0 = 0) (hnn : ∀ t, 0 ≤ g t) :
    0 ≤ g 1 - g 0 ∧ 0 ≤ g (-1) - g 0 ∧ ishikawa5EdgeOffset g = 0 := by
  have h1 := hnn 1
  have hm := hnn (-1)
  unfold ishikawa5EdgeOffset
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  split_ifs <;> omega

/-- **Non-Negativity of All 5-Label Ishikawa Arc Capacities:**
Whenever `g` is convex on `ℤ` (`∀ t, 2 * g t ≤ g (t + 1) + g (t - 1)`), every off-diagonal
weight `Δ²g(±1, ±2, ±3)`, every diagonal weight, and every unary weight in `ishikawa5EdgeCut`
is non-negative. -/
theorem ishikawa5EdgeCut_caps_nonneg {g : ℤ → ℤ}
    (hconv : ∀ t : ℤ, 2 * g t ≤ g (t + 1) + g (t - 1)) :
    (0 ≤ d2 g 1 ∧ 0 ≤ d2 g 2 ∧ 0 ≤ d2 g 3 ∧
     0 ≤ d2 g (-1) ∧ 0 ≤ d2 g (-2) ∧ 0 ≤ d2 g (-3)) ∧
    let dp := g 1 - g 0
    let dm := g (-1) - g 0
    (dp < 0 → 0 ≤ dp + dm ∧ 0 ≤ -dp) ∧
    (¬ dp < 0 → dm < 0 → 0 ≤ dp + dm ∧ 0 ≤ -dm) ∧
    (¬ dp < 0 → ¬ dm < 0 → 0 ≤ dp ∧ 0 ≤ dm) := by
  have hc0 : 2 * g 0 ≤ g 1 + g (-1) := hconv 0
  have hc1 := hconv 1
  have hc2 := hconv 2
  have hc3 := hconv 3
  have hcm1 := hconv (-1)
  have hcm2 := hconv (-2)
  have hcm3 := hconv (-3)
  unfold d2
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
  dsimp only
  refine ⟨fun h => ⟨by omega, by omega⟩, fun _ h => ⟨by omega, by omega⟩, fun h1 h2 => ⟨by omega, by omega⟩⟩

/-- **Exact 5-Label Single-Edge Cut Identity:**
For every `g : ℤ → ℤ` and all 5-label assignments `a, b : Fin 5`,
`ishikawa5EdgeCut g a b - ishikawa5EdgeOffset g = g ((a : ℤ) - (b : ℤ)) - g 0`. -/
theorem ishikawa5EdgeCut_exact (g : ℤ → ℤ) (a b : Fin 5) :
    ishikawa5EdgeCut g a b - ishikawa5EdgeOffset g = g ((a : ℤ) - (b : ℤ)) - g 0 := by
  fin_cases a <;> fin_cases b <;>
    dsimp [ishikawa5EdgeCut, ishikawa5EdgeOffset, ishikawa5OffDiag, diagCutSum,
      srcCutSum, snkCutSum, d2, cutInd, thresh] <;>
    split_ifs <;> omega

/-- **Global 5-Label Graph Reduction:**
Summing over any finite set of weighted edges `edges`, for ANY `w : E → ℤ` and ANY 5-label
assignment `k : V → Fin 5` (shifting vertex `v` by `(k v : ℤ) - 2` copies of `δ`), the exact
global shifted excess difference equals the sum of 5-label Ishikawa `s`-`t` cuts on monotone
threshold encodings `thresh (k ·)` minus the total assignment-independent offset. Whenever
`∀ e ∈ edges, 0 ≤ w e`, every arc capacity is also non-negative by `intShiftExcess_convex`
and `ishikawa5EdgeCut_caps_nonneg`. -/
theorem ishikawa5GraphEnergy_exact {V E J : Type} [Fintype J]
    (edges : Finset E) (src dst : E → V) (w cap : E → ℤ)
    (base : V → J → ℤ) (δ : J → ℤ) (k : V → Fin 5) :
    (∑ e ∈ edges,
      (ishikawa5EdgeCut
          (intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ)
          (k (src e)) (k (dst e))
        - ishikawa5EdgeOffset
          (intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ)))
    =
    (∑ e ∈ edges,
      w e * edgeExcess (cap e)
        (intShift (base (src e)) δ ((k (src e) : ℤ) - 2))
        (intShift (base (dst e)) δ ((k (dst e) : ℤ) - 2)))
    - (∑ e ∈ edges, intShiftExcess (w e) (cap e) (base (src e)) (base (dst e)) δ 0) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ishikawa5EdgeCut_exact, intShiftExcess_diff]
  have hsub : ((k (src e) : ℤ) - 2) - ((k (dst e) : ℤ) - 2) = (k (src e) : ℤ) - (k (dst e) : ℤ) := by
    ring
  rw [hsub]

end Emergence.IshikawaRepair
