module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Global Submodular Shift-Expansion Repair Principle and QPBO Doubled-Graph Equivalence

This module formalizes the exact combinatorial optimization foundation underlying the
full-cube binary shift-expansion (`f7_mincut.c`) and QPBO roof-duality fusion
(`f7_qpbo_fuse.c`) solvers:

* `shiftEdgeEnergy_submodular`: For any finite coordinate index set `J`, any weight `w ≥ 0`,
  any edge capacity `cap : ℤ`, any base vectors `u, v : J → ℤ`, and any **uniform** shift
  vector `δ : J → ℤ`, the binary shift-expansion edge excess
    `E(x_u, x_v) = w * max 0 (‖(u + x_u δ) - (v + x_v δ)‖₁ - cap)`
  satisfies `E(0,0) + E(1,1) ≤ E(1,0) + E(0,1)` identically.
* `shiftGraphEnergy_submodular_cut` (together with `submodularEdgeCut_caps_nonneg`): Summing
  over any finite edge set `E`, the global weighted shift-expansion excess difference
  `∑ E_e(x) - ∑ E_e(0)` equals an `s`-`t` cut capacity (whose arc capacities are all
  non-negative by `shiftEdgeEnergy_submodular` and `submodularEdgeCut_caps_nonneg`) minus
  an assignment-independent offset, for all `x : V → Bool` (hence also when restricted to
  any hard vertex feasibility subset).
* `fusion_non_submodular_counterexample`: Explicit counterexample on `Fin 2` (`cap = 1`)
  showing that **non-uniform** binary fusion (`V0` vs `V1` with `u1 - u0 ≠ v1 - v0`) can be
  strictly supermodular (`E(0,0) + E(1,1) > E(1,0) + E(0,1)`), demonstrating why general
  multi-basin fusion cannot rely on standard submodular `s`-`t` min-cut.
* `qpboEdgeCut_caps_nonneg` and `qpboEdgeCut_exact`: Exact pairwise capacity non-negativity
  and doubled-graph energy identity of the symmetric Boros–Hammer–Sun / Kolmogorov–Rother
  QPBO roof-duality representation for arbitrary submodular or supermodular pairwise energies.
-/

@[expose] public section

namespace Emergence.SubmodularRepair

open Finset

/-- Coordinatewise `L₁` distance between two integer vectors on a finite index set `J`. -/
def l1Dist {J : Type} [Fintype J] (a b : J → ℤ) : ℤ :=
  ∑ j : J, |a j - b j|

/-- Contraction excess `max 0 (‖a - b‖₁ - cap)` on an edge of capacity `cap`. -/
def edgeExcess {J : Type} [Fintype J] (cap : ℤ) (a b : J → ℤ) : ℤ :=
  max 0 (l1Dist a b - cap)

/-- Binary shift-expansion vector: `u + x * δ`. -/
def shifted {J : Type} (u δ : J → ℤ) (x : Bool) : J → ℤ :=
  fun j => if x then u j + δ j else u j

/-- Weighted edge excess under uniform binary shift-expansion `V'[z] = V[z] + x_z * δ`. -/
def shiftEdgeEnergy {J : Type} [Fintype J]
    (w cap : ℤ) (u v δ : J → ℤ) (xu xv : Bool) : ℤ :=
  w * edgeExcess cap (shifted u δ xu) (shifted v δ xv)

/-- General binary fusion edge excess between two maps `V0` and `V1`. -/
def fusionEdgeEnergy {J : Type} [Fintype J]
    (cap : ℤ) (u0 u1 v0 v1 : J → ℤ) (xu xv : Bool) : ℤ :=
  edgeExcess cap (if xu then u1 else u0) (if xv then v1 else v0)

private lemma two_abs_le_add_sub (a d : ℤ) : 2 * |a| ≤ |a + d| + |a - d| := by
  have h1 : 2 * a ≤ |a + d| + |a - d| := by
    have ha := le_abs_self (a + d)
    have hb := le_abs_self (a - d)
    omega
  have h2 : -(2 * a) ≤ |a + d| + |a - d| := by
    have ha := neg_le_abs (a + d)
    have hb := neg_le_abs (a - d)
    omega
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]; omega
  · rw [abs_of_neg (by omega)]; omega

private lemma two_l1Dist_le_shift {J : Type} [Fintype J] (u v δ : J → ℤ) :
    2 * l1Dist u v ≤ l1Dist (shifted u δ true) v + l1Dist u (shifted v δ true) := by
  unfold l1Dist shifted
  rw [two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := two_abs_le_add_sub (u j - v j) (δ j)
  have heq1 : u j + δ j - v j = (u j - v j) + δ j := by omega
  have heq2 : u j - (v j + δ j) = (u j - v j) - δ j := by omega
  simp only [↓reduceIte, heq1, heq2]
  omega

private lemma two_max_zero_le {x y z c : ℤ} (h : 2 * x ≤ y + z) :
    2 * max 0 (x - c) ≤ max 0 (y - c) + max 0 (z - c) := by
  by_cases hx : x - c ≤ 0
  · have hm : max 0 (x - c) = 0 := max_eq_left hx
    rw [hm]
    have hy : 0 ≤ max 0 (y - c) := le_max_left 0 _
    have hz : 0 ≤ max 0 (z - c) := le_max_left 0 _
    linarith
  · have hm : max 0 (x - c) = x - c := max_eq_right (by omega)
    rw [hm]
    have hy : y - c ≤ max 0 (y - c) := le_max_right 0 _
    have hz : z - c ≤ max 0 (z - c) := le_max_right 0 _
    linarith

lemma shiftEdgeEnergy_diag_eq {J : Type} [Fintype J]
    (w cap : ℤ) (u v δ : J → ℤ) :
    shiftEdgeEnergy w cap u v δ true true = shiftEdgeEnergy w cap u v δ false false := by
  unfold shiftEdgeEnergy edgeExcess l1Dist shifted
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [↓reduceIte, Bool.false_eq_true]
  have h : u j + δ j - (v j + δ j) = u j - v j := by omega
  rw [h]

/-- **Global Submodular Shift-Expansion Principle (Edge Theorem):**
For any finite coordinate index set `J`, non-negative edge weight `w`, capacity `cap`,
base vectors `u, v`, and uniform shift `δ`, the binary shift-expansion edge energy is
identically submodular: `E(0,0) + E(1,1) ≤ E(1,0) + E(0,1)`. -/
theorem shiftEdgeEnergy_submodular {J : Type} [Fintype J]
    {w : ℤ} (hw : 0 ≤ w) (cap : ℤ) (u v δ : J → ℤ) :
    shiftEdgeEnergy w cap u v δ false false + shiftEdgeEnergy w cap u v δ true true ≤
    shiftEdgeEnergy w cap u v δ true false + shiftEdgeEnergy w cap u v δ false true := by
  rw [shiftEdgeEnergy_diag_eq]
  unfold shiftEdgeEnergy edgeExcess
  have hl1 := two_l1Dist_le_shift u v δ
  have hmax := two_max_zero_le (c := cap) hl1
  have hmul := mul_le_mul_of_nonneg_left hmax hw
  have h0 : shifted u δ false = u := by funext j; simp [shifted]
  have h1 : shifted v δ false = v := by funext j; simp [shifted]
  rw [h0, h1]
  linarith

/-! ### Exact `s`-`t` Min-Cut Decomposition for Submodular Symmetric Edge Energies -/

/-- Cut indicator: `1` when `(a = true, b = false)`, else `0`. -/
def cutInd (a b : Bool) : ℤ := if a && !b then 1 else 0

/-- Exact `s`-`t` cut value for a symmetric submodular edge `(c0, c10, c01)` (`2*c0 ≤ c10 + c01`),
matching `f7_mincut.c` Cases 1–3 (`xu = true` means `u ∈ S`). -/
def submodularEdgeCut (c0 c10 c01 : ℤ) (xu xv : Bool) : ℤ :=
  let d10 := c10 - c0
  let d01 := c01 - c0
  if d10 < 0 then
    (-d10) * cutInd true xu + (-d10) * cutInd xv false + (d10 + d01) * cutInd xv xu
  else if d01 < 0 then
    (-d01) * cutInd true xv + (-d01) * cutInd xu false + (d10 + d01) * cutInd xu xv
  else
    d10 * cutInd xu xv + d01 * cutInd xv xu

/-- Constant source offset subtracted from `submodularEdgeCut`. -/
def submodularEdgeOffset (c0 c10 c01 : ℤ) : ℤ :=
  let d10 := c10 - c0
  let d01 := c01 - c0
  if d10 < 0 then -d10
  else if d01 < 0 then -d01
  else 0

/-- Target symmetric binary edge value (`E(0,0) = E(1,1) = c0`, `E(1,0) = c10`, `E(0,1) = c01`). -/
def symEdgeVal (c0 c10 c01 : ℤ) (xu xv : Bool) : ℤ :=
  match xu, xv with
  | false, false => c0
  | true, true => c0
  | true, false => c10
  | false, true => c01

/-- Every arc capacity in `submodularEdgeCut` is non-negative whenever `2 * c0 ≤ c10 + c01`. -/
theorem submodularEdgeCut_caps_nonneg {c0 c10 c01 : ℤ} (hsub : 2 * c0 ≤ c10 + c01) :
    let d10 := c10 - c0
    let d01 := c01 - c0
    (d10 < 0 → 0 ≤ -d10 ∧ 0 ≤ d10 + d01) ∧
    (¬ d10 < 0 → d01 < 0 → 0 ≤ -d01 ∧ 0 ≤ d10 + d01) ∧
    (¬ d10 < 0 → ¬ d01 < 0 → 0 ≤ d10 ∧ 0 ≤ d01) := by
  refine ⟨fun h => ⟨by omega, by omega⟩, fun _ h => ⟨by omega, by omega⟩, fun h1 h2 => ⟨by omega, by omega⟩⟩

/-- **Exact `s`-`t` Cut Identity:** For every symmetric submodular edge and every `(xu, xv)`,
`submodularEdgeCut - submodularEdgeOffset = symEdgeVal - c0`. -/
theorem submodularEdgeCut_exact {c0 c10 c01 : ℤ} (_hsub : 2 * c0 ≤ c10 + c01) (xu xv : Bool) :
    submodularEdgeCut c0 c10 c01 xu xv - submodularEdgeOffset c0 c10 c01 =
    symEdgeVal c0 c10 c01 xu xv - c0 := by
  cases xu <;> cases xv <;>
    simp only [submodularEdgeCut, submodularEdgeOffset, symEdgeVal, cutInd,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true] <;>
    split_ifs <;> omega

/-- **Global Graph Reduction:** Summing over any finite set of weighted edges `E`, the global
shift-expansion energy difference `∑ E_e(x) - ∑ E_e(0)` equals the exact `s`-`t` cut
capacity minus the total assignment-independent offset (with every arc capacity non-negative
by `shiftEdgeEnergy_submodular` and `submodularEdgeCut_caps_nonneg`). -/
theorem shiftGraphEnergy_submodular_cut {V E J : Type} [Fintype J]
    (edges : Finset E) (src dst : E → V) (w cap : E → ℤ)
    (hw : ∀ e ∈ edges, 0 ≤ w e) (base : V → J → ℤ) (δ : J → ℤ) (x : V → Bool) :
    (∑ e ∈ edges,
      (submodularEdgeCut
        (shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false false)
        (shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ true false)
        (shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false true)
        (x (src e)) (x (dst e))
      - submodularEdgeOffset
        (shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false false)
        (shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ true false)
        (shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false true)))
    =
    (∑ e ∈ edges, shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ (x (src e)) (x (dst e))) -
    (∑ e ∈ edges, shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false false) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  have hsub0 := shiftEdgeEnergy_submodular (hw e he) (cap e) (base (src e)) (base (dst e)) δ
  have hdiag := shiftEdgeEnergy_diag_eq (w e) (cap e) (base (src e)) (base (dst e)) δ
  have hsub : 2 * shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false false ≤
      shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ true false +
      shiftEdgeEnergy (w e) (cap e) (base (src e)) (base (dst e)) δ false true := by
    linarith
  have hcut := submodularEdgeCut_exact hsub (x (src e)) (x (dst e))
  rw [hcut]
  cases hxs : x (src e) <;> cases hxd : x (dst e) <;> simp [symEdgeVal, hdiag]

/-! ### Counterexample: Non-Uniform Binary Fusion Is NOT Submodular -/

/-- **Counterexample to Submodularity of Non-Uniform Fusion:**
On `J = Fin 2` with `cap = 1`, `u0 = v0 = (0, 0)`, `u1 = (1, 0)`, `v1 = (0, 1)`,
we have `E(0,0) = 0`, `E(1,0) = 0`, `E(0,1) = 0`, and `E(1,1) = 1`, so
`E(1,0) + E(0,1) = 0 < 1 = E(0,0) + E(1,1)`. -/
theorem fusion_non_submodular_counterexample :
    ∃ (cap : ℤ) (u0 u1 v0 v1 : Fin 2 → ℤ),
      fusionEdgeEnergy cap u0 u1 v0 v1 true false +
      fusionEdgeEnergy cap u0 u1 v0 v1 false true <
      fusionEdgeEnergy cap u0 u1 v0 v1 false false +
      fusionEdgeEnergy cap u0 u1 v0 v1 true true := by
  refine ⟨1, fun _ => 0, fun j => if j = 0 then 1 else 0, fun _ => 0, fun j => if j = 1 then 1 else 0, ?_⟩
  simp [fusionEdgeEnergy, edgeExcess, l1Dist, Fin.sum_univ_two]
  decide

/-! ### Exact QPBO Doubled-Graph Representation for Arbitrary (Sub- or Supermodular) Energies -/

/-- Symmetric doubled-graph unary cut contribution for `2 * coef * x` on `(p, q) = (x, !x)`. -/
def qpboUnary (coef : ℤ) (p q : Bool) : ℤ :=
  if coef ≥ 0 then
    coef * cutInd p false + coef * cutInd true q
  else
    (-coef) * cutInd true p + (-coef) * cutInd q false

/-- Constant offset of `qpboUnary coef`. -/
def qpboUnaryOffset (coef : ℤ) : ℤ :=
  if coef ≥ 0 then 0 else -2 * coef

/-- Exact Boros–Hammer–Sun / Kolmogorov–Rother doubled-graph cut for ANY binary edge energy
`(c00, c01, c10, c11)` on `(up, um, vp, vm)` representing `(xu, !xu, xv, !xv)`. -/
def qpboEdgeCut (c00 c01 c10 c11 : ℤ) (up um vp vm : Bool) : ℤ :=
  let delta := c00 + c11 - c10 - c01
  if delta ≤ 0 then
    let w := -delta
    qpboUnary (c10 - c00) up um + qpboUnary (c11 - c10) vp vm +
      w * cutInd vp up + w * cutInd um vm
  else
    let w := delta
    qpboUnary (c11 - c01) up um + qpboUnary (c10 - c11) vm vp +
      w * cutInd um vp + w * cutInd vm up

/-- Constant offset of `qpboEdgeCut` so `qpboEdgeCut - qpboEdgeOffset = 2 * E(xu, xv)`. -/
def qpboEdgeOffset (c00 c01 c10 c11 : ℤ) : ℤ :=
  let delta := c00 + c11 - c10 - c01
  if delta ≤ 0 then
    qpboUnaryOffset (c10 - c00) + qpboUnaryOffset (c11 - c10) - 2 * c00
  else
    qpboUnaryOffset (c11 - c01) + qpboUnaryOffset (c10 - c11) - 2 * c01

/-- General 4-entry binary edge value. -/
def binEdgeVal (c00 c01 c10 c11 : ℤ) (xu xv : Bool) : ℤ :=
  match xu, xv with
  | false, false => c00
  | false, true => c01
  | true, false => c10
  | true, true => c11

/-- All pairwise capacities in `qpboEdgeCut` are non-negative in both submodular and supermodular regimes. -/
theorem qpboEdgeCut_caps_nonneg (c00 c01 c10 c11 : ℤ) :
    let delta := c00 + c11 - c10 - c01
    (delta ≤ 0 → 0 ≤ -delta) ∧ (¬ delta ≤ 0 → 0 ≤ delta) := by
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- **Exact QPBO Doubled-Graph Identity:** For ANY binary edge energy `(c00, c01, c10, c11)`
(submodular or supermodular), on every consistent doubled assignment `(xu, !xu, xv, !xv)`,
`qpboEdgeCut - qpboEdgeOffset = 2 * binEdgeVal`. -/
theorem qpboEdgeCut_exact (c00 c01 c10 c11 : ℤ) (xu xv : Bool) :
    qpboEdgeCut c00 c01 c10 c11 xu (!xu) xv (!xv) - qpboEdgeOffset c00 c01 c10 c11 =
    2 * binEdgeVal c00 c01 c10 c11 xu xv := by
  cases xu <;> cases xv <;>
    simp only [qpboEdgeCut, qpboEdgeOffset, qpboUnary, qpboUnaryOffset, binEdgeVal, cutInd,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true] <;>
    split_ifs <;> omega

end Emergence.SubmodularRepair
