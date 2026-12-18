module

public import Emergence.F7ShrunkBall
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # F7 Coupled Three-Word Farkas-Ray Parity Propagation (`9` Certified 8-Corner Rays Beyond `Core_86921`)

Instantiates `Emergence.ParityStructure.coupled_triple_forces_parity_zero` with the word-independent
8-corner piecewise-linear lower bound `coupled3RayLowerBound` over `[0, β]³`:

1. **Universal 8-Corner Minimization (`coupled_min8_le`):**
   Exact piecewise-linear minimum over the 6 order simplices of `[0, b]³` is attained at one of the
   `2³ = 8` box corners `{0, b}³`.
2. **Universal 3-Word Coupled Farkas-Ray Theorem (`coupled3_farkas_ray_forces_parity_zero`):**
   Whenever `u₁, u₂` already have `vertexParity = 0` and an exact integer 3-word ray
   `(lw, l1, l2, g1, g2, g12)` satisfies `U(w; u₁, u₂) < coupled3RayLowerBound`, unconditionally
   `vertexParity α f w = 0`.
3. **9-Ray Soundness Table (`f7Coupled3Rays9`, `f7Coupled3Rays9_sound`):**
   Kernel-checks `thresh ≤ coupled3RayLowerBound` for all `9` active `Aut`-closed 3-word coupled
   Farkas rays (in `A..G, O` order) extending `Core_86921` to `Core_86954` (`+33` new depth-1 words
   and `+51` forced-tight `α = 1` edges; external scan recorded in `certificates/f7/f7-p17-3word-rays.json`).
4. **Positive & Negative Kernel Controls:**
   - `f7_coupled3_control_139780_unconditional`: proves `vertexParity = 0` for external word `139780`
     (strictly outside `Core_86921`) end-to-end from `139776, 8708 ∈ Core_71411` (`f7Rays79`) via 3-word
     ray #8 (`70 < 72`).
   - `f7_coupled3_control_neg65537_safe`: proves `0 / 9` rays fire on negative control `(65537, 1, 0)`.
-/

@[expose] public section

namespace Emergence.F7Coupled3Word

open Finset
open Emergence.IshikawaRepair
open Emergence.ParityStructure
open Emergence.Weighted
open Emergence.Counts
open Emergence.F7ShrunkBall

/-! ## 1. Universal 8-Corner 3-Word Box Lower Bound -/

/-- Minimum of `dw*bw + d1*b1 + d2*b2 + g1*|bw-b1| + g2*|bw-b2| + g12*|b1-b2|` over the 8 corners
`(bw, b1, b2) ∈ {0, 1}³`. -/
def min8 (dw d1 d2 g1 g2 g12 : ℤ) : ℤ :=
  min 0
    (min (dw + g1 + g2)
      (min (d1 + g1 + g12)
        (min (d2 + g2 + g12)
          (min (dw + d1 + g2 + g12)
            (min (dw + d2 + g1 + g12)
              (min (d1 + d2 + g1 + g2)
                (dw + d1 + d2)))))))

/-- Exact 8-corner piecewise-linear minimization bound over `[0, b]³` (via the 6 order simplices). -/
theorem coupled_min8_le {b x z₁ z₂ dw d1 d2 g1 g2 g12 : ℤ}
    (hx0 : 0 ≤ x) (hxb : x ≤ b)
    (hz10 : 0 ≤ z₁) (hz1b : z₁ ≤ b)
    (hz20 : 0 ≤ z₂) (hz2b : z₂ ≤ b) :
    min8 dw d1 d2 g1 g2 g12 * b ≤
      dw * x + d1 * z₁ + d2 * z₂ + g1 * |x - z₁| + g2 * |x - z₂| + g12 * |z₁ - z₂| := by
  set m := min8 dw d1 d2 g1 g2 g12
  have h000 : m ≤ 0 := min_le_left _ _
  have h100 : m ≤ dw + g1 + g2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h010 : m ≤ d1 + g1 + g12 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h001 : m ≤ d2 + g2 + g12 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h110 : m ≤ dw + d1 + g2 + g12 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have h101 : m ≤ dw + d2 + g1 + g12 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have h011 : m ≤ d1 + d2 + g1 + g2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))
  have h111 : m ≤ dw + d1 + d2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))
  -- Split into the 6 total orderings of (x, z₁, z₂)
  by_cases h1 : x ≤ z₁
  · by_cases h2 : z₁ ≤ z₂
    · -- x ≤ z₁ ≤ z₂
      rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      have p1 := mul_le_mul_of_nonneg_right h111 hx0
      have p2 := mul_le_mul_of_nonneg_right h011 (by omega : 0 ≤ z₁ - x)
      have p3 := mul_le_mul_of_nonneg_right h001 (by omega : 0 ≤ z₂ - z₁)
      have p4 := mul_le_mul_of_nonneg_right h000 (by omega : 0 ≤ b - z₂)
      linarith
    · by_cases h3 : x ≤ z₂
      · -- x ≤ z₂ < z₁
        rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega), abs_of_nonneg (by omega)]
        have p1 := mul_le_mul_of_nonneg_right h111 hx0
        have p2 := mul_le_mul_of_nonneg_right h011 (by omega : 0 ≤ z₂ - x)
        have p3 := mul_le_mul_of_nonneg_right h010 (by omega : 0 ≤ z₁ - z₂)
        have p4 := mul_le_mul_of_nonneg_right h000 (by omega : 0 ≤ b - z₁)
        linarith
      · -- z₂ < x ≤ z₁
        rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        have p1 := mul_le_mul_of_nonneg_right h111 hz20
        have p2 := mul_le_mul_of_nonneg_right h110 (by omega : 0 ≤ x - z₂)
        have p3 := mul_le_mul_of_nonneg_right h010 (by omega : 0 ≤ z₁ - x)
        have p4 := mul_le_mul_of_nonneg_right h000 (by omega : 0 ≤ b - z₁)
        linarith
  · by_cases h2 : x ≤ z₂
    · -- z₁ < x ≤ z₂
      rw [abs_of_nonneg (by omega), abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      have p1 := mul_le_mul_of_nonneg_right h111 hz10
      have p2 := mul_le_mul_of_nonneg_right h101 (by omega : 0 ≤ x - z₁)
      have p3 := mul_le_mul_of_nonneg_right h001 (by omega : 0 ≤ z₂ - x)
      have p4 := mul_le_mul_of_nonneg_right h000 (by omega : 0 ≤ b - z₂)
      linarith
    · by_cases h3 : z₁ ≤ z₂
      · -- z₁ ≤ z₂ < x
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonpos (by omega)]
        have p1 := mul_le_mul_of_nonneg_right h111 hz10
        have p2 := mul_le_mul_of_nonneg_right h101 (by omega : 0 ≤ z₂ - z₁)
        have p3 := mul_le_mul_of_nonneg_right h100 (by omega : 0 ≤ x - z₂)
        have p4 := mul_le_mul_of_nonneg_right h000 (by omega : 0 ≤ b - x)
        linarith
      · -- z₂ < z₁ < x
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        have p1 := mul_le_mul_of_nonneg_right h111 hz20
        have p2 := mul_le_mul_of_nonneg_right h110 (by omega : 0 ≤ z₁ - z₂)
        have p3 := mul_le_mul_of_nonneg_right h100 (by omega : 0 ≤ x - z₁)
        have p4 := mul_le_mul_of_nonneg_right h000 (by omega : 0 ≤ b - x)
        linarith

/-- Word-independent 8-corner 3-word box lower bound. -/
def coupled3RayLowerBound {J P : ℕ} (β : Fin J → ℤ) (pinBit : Fin P → Fin J → Bool)
    (lw l1 l2 : Fin P → ℕ) (g1 g2 g12 : ℕ) : ℤ :=
  ∑ j : Fin J,
    let cw : ℤ := ∑ a : Fin P, if pinBit a j then (lw a : ℤ) else 0
    let dw : ℤ := ∑ a : Fin P, if pinBit a j then -(lw a : ℤ) else (lw a : ℤ)
    let c1 : ℤ := ∑ a : Fin P, if pinBit a j then (l1 a : ℤ) else 0
    let d1 : ℤ := ∑ a : Fin P, if pinBit a j then -(l1 a : ℤ) else (l1 a : ℤ)
    let c2 : ℤ := ∑ a : Fin P, if pinBit a j then (l2 a : ℤ) else 0
    let d2 : ℤ := ∑ a : Fin P, if pinBit a j then -(l2 a : ℤ) else (l2 a : ℤ)
    (cw + c1 + c2 + min8 dw d1 d2 (g1 : ℤ) (g2 : ℤ) (g12 : ℤ)) * β j

private lemma corner_abs_eq3 {b y : ℤ} (hy0 : 0 ≤ y) (hyb : y ≤ b) (bit : Bool) :
    |y - (if bit then b else 0)| = (if bit then b else 0) + (if bit then -(1 : ℤ) else 1) * y := by
  cases bit
  · simp [abs_of_nonneg hy0]
  · simp only [↓reduceIte, neg_mul, one_mul]
    rw [abs_of_nonpos (by omega)]
    ring

private lemma pin_sum_linear {P : ℕ} {b y : ℤ} (hy0 : 0 ≤ y) (hyb : y ≤ b)
    (pinBit : Fin P → Bool) (lam : Fin P → ℕ) :
    ∑ a : Fin P, (lam a : ℤ) * |y - (if pinBit a then b else 0)| =
      (∑ a : Fin P, if pinBit a then (lam a : ℤ) else 0) * b +
      (∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) * y := by
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [corner_abs_eq3 hy0 hyb (pinBit a)]
  cases pinBit a <;> simp; ring

/-- **Universal 8-Corner 3-Word Box Lower Bound Theorem.** -/
theorem coupled3RayLowerBound_le {J P : ℕ} (β : Fin J → ℤ) (pinBit : Fin P → Fin J → Bool)
    (lw l1 l2 : Fin P → ℕ) (g1 g2 g12 : ℕ) (yw y1 y2 : Fin J → ℤ)
    (hyw : ∀ j, 0 ≤ yw j ∧ yw j ≤ β j)
    (hy1 : ∀ j, 0 ≤ y1 j ∧ y1 j ≤ β j)
    (hy2 : ∀ j, 0 ≤ y2 j ∧ y2 j ≤ β j) :
    coupled3RayLowerBound β pinBit lw l1 l2 g1 g2 g12 ≤
      (∑ a : Fin P, (lw a : ℤ) * l1Dist yw (fun j => if pinBit a j then β j else 0)) +
      (∑ a : Fin P, (l1 a : ℤ) * l1Dist y1 (fun j => if pinBit a j then β j else 0)) +
      (∑ a : Fin P, (l2 a : ℤ) * l1Dist y2 (fun j => if pinBit a j then β j else 0)) +
      (g1 : ℤ) * l1Dist yw y1 + (g2 : ℤ) * l1Dist yw y2 + (g12 : ℤ) * l1Dist y1 y2 := by
  unfold coupled3RayLowerBound l1Dist
  have h1 : ∑ a : Fin P, (lw a : ℤ) * ∑ j : Fin J, |yw j - (if pinBit a j then β j else 0)| =
      ∑ j : Fin J, ∑ a : Fin P, (lw a : ℤ) * |yw j - (if pinBit a j then β j else 0)| := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have h2 : ∑ a : Fin P, (l1 a : ℤ) * ∑ j : Fin J, |y1 j - (if pinBit a j then β j else 0)| =
      ∑ j : Fin J, ∑ a : Fin P, (l1 a : ℤ) * |y1 j - (if pinBit a j then β j else 0)| := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have h3 : ∑ a : Fin P, (l2 a : ℤ) * ∑ j : Fin J, |y2 j - (if pinBit a j then β j else 0)| =
      ∑ j : Fin J, ∑ a : Fin P, (l2 a : ℤ) * |y2 j - (if pinBit a j then β j else 0)| := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pin_sum_linear (hyw j).1 (hyw j).2 (fun a => pinBit a j) lw,
      pin_sum_linear (hy1 j).1 (hy1 j).2 (fun a => pinBit a j) l1,
      pin_sum_linear (hy2 j).1 (hy2 j).2 (fun a => pinBit a j) l2]
  have hm := coupled_min8_le
    (dw := ∑ a : Fin P, if pinBit a j then -(lw a : ℤ) else (lw a : ℤ))
    (d1 := ∑ a : Fin P, if pinBit a j then -(l1 a : ℤ) else (l1 a : ℤ))
    (d2 := ∑ a : Fin P, if pinBit a j then -(l2 a : ℤ) else (l2 a : ℤ))
    (g1 := (g1 : ℤ)) (g2 := (g2 : ℤ)) (g12 := (g12 : ℤ))
    (hyw j).1 (hyw j).2 (hy1 j).1 (hy1 j).2 (hy2 j).1 (hy2 j).2
  linarith

/-- **Universal 3-Word Coupled Farkas-Ray Parity Forcing Theorem.** -/
theorem coupled3_farkas_ray_forces_parity_zero {L J P : ℕ}
    (α : Fin L → ℤ) (β : Fin J → ℤ) (f : (Fin L → Bool) → Fin J → ℤ)
    (pin : Fin P → (Fin L → Bool)) (pinBit : Fin P → Fin J → Bool)
    (lw l1 l2 : Fin P → ℕ) (g1 g2 g12 : ℕ) (w u₁ u₂ : Fin L → Bool)
    (hpin : ∀ a : Fin P, vertexParity α f (pin a) = 0)
    (hu₁ : vertexParity α f u₁ = 0) (hu₂ : vertexParity α f u₂ = 0)
    (hcorner : ∀ (a : Fin P) (j : Fin J), f (pin a) j = if pinBit a j then β j else 0)
    (hboxw : ∀ j : Fin J, 0 ≤ f w j ∧ f w j ≤ β j)
    (hbox1 : ∀ j : Fin J, 0 ≤ f u₁ j ∧ f u₁ j ≤ β j)
    (hbox2 : ∀ j : Fin J, 0 ≤ f u₂ j ∧ f u₂ j ≤ β j)
    (hconw : ∀ a : Fin P, l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a))
    (hcon1 : ∀ a : Fin P, l1Dist (f u₁) (f (pin a)) ≤ weightedHamming α u₁ (pin a))
    (hcon2 : ∀ a : Fin P, l1Dist (f u₂) (f (pin a)) ≤ weightedHamming α u₂ (pin a))
    (hconw1 : l1Dist (f w) (f u₁) ≤ weightedHamming α w u₁)
    (hconw2 : l1Dist (f w) (f u₂) ≤ weightedHamming α w u₂)
    (hcon12 : l1Dist (f u₁) (f u₂) ≤ weightedHamming α u₁ u₂)
    (hray : (∑ a : Fin P, (lw a : ℤ) * (weightedHamming α w (pin a) - 1)) +
        (∑ a : Fin P, (l1 a : ℤ) * weightedHamming α u₁ (pin a)) +
        (∑ a : Fin P, (l2 a : ℤ) * weightedHamming α u₂ (pin a)) +
        (g1 : ℤ) * (weightedHamming α w u₁ - 1) +
        (g2 : ℤ) * (weightedHamming α w u₂ - 1) +
        (g12 : ℤ) * weightedHamming α u₁ u₂ <
        coupled3RayLowerBound β pinBit lw l1 l2 g1 g2 g12) :
    vertexParity α f w = 0 := by
  apply coupled_triple_forces_parity_zero α f pin (fun y => ∀ j, 0 ≤ y j ∧ y j ≤ β j) w u₁ u₂
    hpin hu₁ hu₂ hboxw hbox1 hbox2 hconw hcon1 hcon2 hconw1 hconw2 hcon12
  rintro ⟨yw, y1, y2, hyw, hy1, hy2, hbw, hb1, hb2, hbw1, hbw2, hb12⟩
  have hlow := coupled3RayLowerBound_le β pinBit lw l1 l2 g1 g2 g12 yw y1 y2 hyw hy1 hy2
  have hupw : ∑ a : Fin P, (lw a : ℤ) * l1Dist yw (fun j => if pinBit a j then β j else 0) ≤
      ∑ a : Fin P, (lw a : ℤ) * (weightedHamming α w (pin a) - 1) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hfun : (fun j => if pinBit a j then β j else 0) = f (pin a) := funext fun j => (hcorner a j).symm
    rw [hfun]; exact mul_le_mul_of_nonneg_left (hbw a) (Int.natCast_nonneg (lw a))
  have hup1 : ∑ a : Fin P, (l1 a : ℤ) * l1Dist y1 (fun j => if pinBit a j then β j else 0) ≤
      ∑ a : Fin P, (l1 a : ℤ) * weightedHamming α u₁ (pin a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hfun : (fun j => if pinBit a j then β j else 0) = f (pin a) := funext fun j => (hcorner a j).symm
    rw [hfun]; exact mul_le_mul_of_nonneg_left (hb1 a) (Int.natCast_nonneg (l1 a))
  have hup2 : ∑ a : Fin P, (l2 a : ℤ) * l1Dist y2 (fun j => if pinBit a j then β j else 0) ≤
      ∑ a : Fin P, (l2 a : ℤ) * weightedHamming α u₂ (pin a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hfun : (fun j => if pinBit a j then β j else 0) = f (pin a) := funext fun j => (hcorner a j).symm
    rw [hfun]; exact mul_le_mul_of_nonneg_left (hb2 a) (Int.natCast_nonneg (l2 a))
  have hupw1 : (g1 : ℤ) * l1Dist yw y1 ≤ (g1 : ℤ) * (weightedHamming α w u₁ - 1) :=
    mul_le_mul_of_nonneg_left hbw1 (Int.natCast_nonneg g1)
  have hupw2 : (g2 : ℤ) * l1Dist yw y2 ≤ (g2 : ℤ) * (weightedHamming α w u₂ - 1) :=
    mul_le_mul_of_nonneg_left hbw2 (Int.natCast_nonneg g2)
  have hup12 : (g12 : ℤ) * l1Dist y1 y2 ≤ (g12 : ℤ) * weightedHamming α u₁ u₂ :=
    mul_le_mul_of_nonneg_left hb12 (Int.natCast_nonneg g12)
  linarith

/-! ## 2. F7 Concrete Specialization & 9-Ray Certified Table -/

private lemma nat_dist_eq_int_abs3 (a b : ℕ) : ((Nat.dist a b : ℕ) : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold Nat.dist
  by_cases h : a ≤ b
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, zero_add, Int.ofNat_sub h, abs_of_nonpos (by omega)]; ring
  · have hlt : b ≤ a := by omega
    have h0 : b - a = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h0, add_zero, Int.ofNat_sub hlt, abs_of_nonneg (by omega)]

private lemma l1Dist_certToInt3 (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (u v : Fin 20 → Bool) :
    l1Dist (certToInt C u) (certToInt C v) = (l1 (C.value u) (C.value v) : ℤ) := by
  unfold l1Dist l1 certToInt
  rw [Nat.cast_sum]
  refine sum_congr rfl fun j _ => (nat_dist_eq_int_abs3 (C.value u j) (C.value v j)).symm

private lemma weightedHamming_eq_distance3 (u v : Fin 20 → Bool) :
    weightedHamming f7AlphaZ u v = ((Weighted.distance F7.alpha u v : ℕ) : ℤ) := by
  unfold weightedHamming Weighted.distance f7AlphaZ
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = v i <;> simp [h]

/-- **F7 3-Word Coupled-Ray Theorem.** -/
theorem f7_coupled3_ray_forces_parity_zero
    (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1)
    (lw l1 l2 : Fin 8 → ℕ) (g1 g2 g12 : ℕ) (w u₁ u₂ : Fin 20 → Bool)
    (hu₁ : vertexParity f7AlphaZ (certToInt C) u₁ = 0)
    (hu₂ : vertexParity f7AlphaZ (certToInt C) u₂ = 0)
    (hray : (∑ c : Fin 8, (lw c : ℤ) * (weightedHamming f7AlphaZ w (f7PinL c) - 1)) +
        (∑ c : Fin 8, (l1 c : ℤ) * weightedHamming f7AlphaZ u₁ (f7PinL c)) +
        (∑ c : Fin 8, (l2 c : ℤ) * weightedHamming f7AlphaZ u₂ (f7PinL c)) +
        (g1 : ℤ) * (weightedHamming f7AlphaZ w u₁ - 1) +
        (g2 : ℤ) * (weightedHamming f7AlphaZ w u₂ - 1) +
        (g12 : ℤ) * weightedHamming f7AlphaZ u₁ u₂ <
        coupled3RayLowerBound f7BetaZ f7PinBit lw l1 l2 g1 g2 g12) :
    vertexParity f7AlphaZ (certToInt C) w = 0 := by
  apply coupled3_farkas_ray_forces_parity_zero f7AlphaZ f7BetaZ (certToInt C) f7PinL f7PinBit
    lw l1 l2 g1 g2 g12 w u₁ u₂
    (f7_cert_pin_parity_zero C) hu₁ hu₂ (f7_cert_corner C)
  · intro j; refine ⟨Nat.cast_nonneg _, ?_⟩
    have hb := C.bound w trivial j; simpa [certToInt, f7BetaZ] using (Int.ofNat_le.mpr hb)
  · intro j; refine ⟨Nat.cast_nonneg _, ?_⟩
    have hb := C.bound u₁ trivial j; simpa [certToInt, f7BetaZ] using (Int.ofNat_le.mpr hb)
  · intro j; refine ⟨Nat.cast_nonneg _, ?_⟩
    have hb := C.bound u₂ trivial j; simpa [certToInt, f7BetaZ] using (Int.ofNat_le.mpr hb)
  · intro c; rw [l1Dist_certToInt3, weightedHamming_eq_distance3]
    have hc := C.contracts w trivial (f7PinL c) trivial; simpa using (Int.ofNat_le.mpr hc)
  · intro c; rw [l1Dist_certToInt3, weightedHamming_eq_distance3]
    have hc := C.contracts u₁ trivial (f7PinL c) trivial; simpa using (Int.ofNat_le.mpr hc)
  · intro c; rw [l1Dist_certToInt3, weightedHamming_eq_distance3]
    have hc := C.contracts u₂ trivial (f7PinL c) trivial; simpa using (Int.ofNat_le.mpr hc)
  · rw [l1Dist_certToInt3, weightedHamming_eq_distance3]
    have hc := C.contracts w trivial u₁ trivial; simpa using (Int.ofNat_le.mpr hc)
  · rw [l1Dist_certToInt3, weightedHamming_eq_distance3]
    have hc := C.contracts w trivial u₂ trivial; simpa using (Int.ofNat_le.mpr hc)
  · rw [l1Dist_certToInt3, weightedHamming_eq_distance3]
    have hc := C.contracts u₁ trivial u₂ trivial; simpa using (Int.ofNat_le.mpr hc)
  · exact hray

/-- A 3-word coupled Farkas ray certificate in `A..G, O` pin order. -/
structure F7Coupled3Ray where
  lw : Vector ℕ 8
  l1 : Vector ℕ 8
  l2 : Vector ℕ 8
  g1 : ℕ
  g2 : ℕ
  g12 : ℕ
  thresh : ℤ

def f7Coupled3RayValid (r : F7Coupled3Ray) : Bool :=
  decide (r.thresh ≤ coupled3RayLowerBound f7BetaZ f7PinBit
    (fun c => r.lw[c]) (fun c => r.l1[c]) (fun c => r.l2[c]) r.g1 r.g2 r.g12)

def f7Coupled3RayFires (r : F7Coupled3Ray) (wMask u₁Mask u₂Mask : ℕ) : Bool :=
  decide (
    (∑ c : Fin 8, (r.lw[c] : ℤ) * (weightedHamming f7AlphaZ (maskToWord wMask) (f7PinL c) - 1)) +
    (∑ c : Fin 8, (r.l1[c] : ℤ) * weightedHamming f7AlphaZ (maskToWord u₁Mask) (f7PinL c)) +
    (∑ c : Fin 8, (r.l2[c] : ℤ) * weightedHamming f7AlphaZ (maskToWord u₂Mask) (f7PinL c)) +
    (r.g1 : ℤ) * (weightedHamming f7AlphaZ (maskToWord wMask) (maskToWord u₁Mask) - 1) +
    (r.g2 : ℤ) * (weightedHamming f7AlphaZ (maskToWord wMask) (maskToWord u₂Mask) - 1) +
    (r.g12 : ℤ) * weightedHamming f7AlphaZ (maskToWord u₁Mask) (maskToWord u₂Mask) < r.thresh)

/-- All `9` active `Aut`-closed exact integer 8-corner 3-word F7 coupled Farkas rays
(in `A..G, O` order; JSON provenance: `certificates/f7/f7-p17-3word-rays.json`). -/
def f7Coupled3Rays9 : List F7Coupled3Ray := [
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 1, 1, 0, 1, 0, 0], #v[0, 0, 1, 0, 0, 0, 1, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 1, 1, 0, 1, 0, 0], #v[0, 0, 1, 0, 1, 0, 0, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 1, 0, 0, 1, 1, 0, 0], #v[0, 0, 0, 0, 1, 0, 1, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 1, 0, 0, 1, 1, 0, 0], #v[0, 0, 1, 0, 1, 0, 0, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 1, 0, 1, 0, 0, 1, 0], #v[0, 0, 0, 0, 1, 0, 1, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 1, 0, 1, 0, 0, 1, 0], #v[0, 0, 1, 0, 0, 0, 1, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 1, 0, 1, 1], #v[1, 1, 0, 0, 0, 0, 0, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 1, 0, 0, 0, 1, 1], #v[1, 0, 0, 1, 0, 0, 0, 1], 1, 1, 0, 72⟩,
  ⟨#v[0, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 1, 0, 1, 0, 0, 1], #v[1, 0, 0, 0, 0, 1, 0, 1], 1, 1, 0, 72⟩
]

/-- **Kernel-checked soundness of all `9` F7 3-word coupled Farkas rays.** -/
theorem f7Coupled3Rays9_sound : f7Coupled3Rays9.all f7Coupled3RayValid = true := by
  decide +kernel

/-- **Soundness of 3-word firing:** If any ray in `f7Coupled3Rays9` fires on `(wMask, u₁Mask, u₂Mask)`
where `u₁Mask` and `u₂Mask` already have `vertexParity = 0`, then `vertexParity = 0` unconditionally
for `wMask`. -/
theorem f7_coupled3_parity_zero_of_fired
    (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (wMask u₁Mask u₂Mask : ℕ)
    (hu₁ : vertexParity f7AlphaZ (certToInt C) (maskToWord u₁Mask) = 0)
    (hu₂ : vertexParity f7AlphaZ (certToInt C) (maskToWord u₂Mask) = 0)
    (hfire : f7Coupled3Rays9.any (fun r => f7Coupled3RayFires r wMask u₁Mask u₂Mask) = true) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord wMask) = 0 := by
  rw [List.any_eq_true] at hfire
  rcases hfire with ⟨r, hmem, hrfire⟩
  have hvalid : f7Coupled3RayValid r = true := (List.all_eq_true.mp f7Coupled3Rays9_sound) r hmem
  unfold f7Coupled3RayValid at hvalid
  unfold f7Coupled3RayFires at hrfire
  rw [decide_eq_true_eq] at hvalid hrfire
  exact f7_coupled3_ray_forces_parity_zero C
    (fun c => r.lw[c]) (fun c => r.l1[c]) (fun c => r.l2[c]) r.g1 r.g2 r.g12
    (maskToWord wMask) (maskToWord u₁Mask) (maskToWord u₂Mask) hu₁ hu₂ (lt_of_lt_of_le hrfire hvalid)

/-! ## 3. Positive & Negative Kernel Controls -/

/-- Positive control: `w = 139780` (strictly outside `Core_86921`) fires a certified 3-word ray
when coupled with `u₁ = 139776` and `u₂ = 8708` (`Core_71411`, `U = 70 < L = 72`). -/
theorem f7_coupled3_control_139780_fires :
    f7Coupled3Rays9.any (fun r => f7Coupled3RayFires r 139780 139776 8708) = true := by
  decide +kernel

/-- End-to-end unconditional parity zero at `w = 139780` (strictly outside `Core_86921`),
chained directly from `F7ShrunkBall` on `139776` and `8708` with zero external assumptions. -/
theorem f7_coupled3_control_139780_unconditional
    (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord 139780) = 0 := by
  have hu₁ : vertexParity f7AlphaZ (certToInt C) (maskToWord 139776) = 0 :=
    f7_parity_zero_of_fired C 139776 (by decide +kernel)
  have hu₂ : vertexParity f7AlphaZ (certToInt C) (maskToWord 8708) = 0 :=
    f7_parity_zero_of_fired C 8708 (by decide +kernel)
  exact f7_coupled3_parity_zero_of_fired C 139780 139776 8708 hu₁ hu₂ f7_coupled3_control_139780_fires

/-- Negative control: boundary triple `(w = 65537, u₁ = 1, u₂ = 0)` fires `0 / 9` rays. -/
theorem f7_coupled3_control_neg65537_safe :
    f7Coupled3Rays9.any (fun r => f7Coupled3RayFires r 65537 1 0) = false := by
  decide +kernel

end Emergence.F7Coupled3Word
