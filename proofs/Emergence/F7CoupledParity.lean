module

public import Emergence.F7ShrunkBall
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # F7 Coupled Multi-Word Farkas-Ray Parity Propagation (`57` Certified Rays Covering `15,510` New Words)

Instantiates `Emergence.ParityStructure.coupled_pair_forces_parity_zero` with the word-independent
4-corner piecewise-linear lower bound `coupledRayLowerBound` over `[0, β]^2`:

1. **Universal 4-Corner Coupled Farkas-Ray Theorem (`coupled_farkas_ray_forces_parity_zero`):**
   For any nonnegative integer ray `(lam, mu, gam) : (Fin P → ℕ) × (Fin P → ℕ) × ℕ`, the box
   lower bound `coupledRayLowerBound β pinBit lam mu gam` is word-independent. Whenever `u` has
   `vertexParity α f u = 0` and
   `∑ a, lam a * (d_α(w, p_a) - 1) + ∑ a, mu a * d_α(u, p_a) + gam * (d_α(w, u) - 1) < coupledRayLowerBound`,
   unconditionally `vertexParity α f w = 0`.
2. **F7 Specialization (`f7_coupled_ray_forces_parity_zero`):**
   Connects directly to `Emergence.F7` (`Cert L R alpha beta Full 1`) via `F7ShrunkBall`.
3. **57-Ray Soundness Table (`f7CoupledRays57`, `f7CoupledRays57_sound`):**
   Kernel-checks `thresh ≤ coupledRayLowerBound` for all `57` `Aut`-closed coupled Farkas rays
   (in `A..G, O` order) that expand the unconditional F7 forced-parity core from `71,411` to
   `86,921` words (`+15,510` new depth-1 words; the 57 rays, aggregate usage counts summing to
   `15,510`, and sample witness chain are recorded in `certificates/f7/f7-p16-coupled-rays.json`).
4. **Positive & Negative Kernel Controls:**
   - `f7_coupled_control_398336_unconditional`: proves `vertexParity = 0` for external word `398336`
     (outside `Core_71411`) end-to-end from `398337 ∈ Core_71411` (`f7Rays79`) via coupled ray #12 (`50 < 52`).
   - `f7_coupled_control_neg65537_safe`: proves `0 / 57` rays fire on negative control `(65537, 1)`.
-/

@[expose] public section

namespace Emergence.F7CoupledParity

open Finset
open Emergence.IshikawaRepair
open Emergence.ParityStructure
open Emergence.Weighted
open Emergence.Counts
open Emergence.F7ShrunkBall

/-! ## 1. Universal 4-Corner Coupled Box Lower Bound -/

/-- Word-independent 4-corner box lower bound for
`∑ a, lam a * d₁(yw, pinVal a) + ∑ a, mu a * d₁(yu, pinVal a) + gam * d₁(yw, yu)`
over `yw, yu ∈ [0, β]`. -/
def coupledRayLowerBound {J P : ℕ} (β : Fin J → ℤ) (pinBit : Fin P → Fin J → Bool)
    (lam mu : Fin P → ℕ) (gam : ℕ) : ℤ :=
  ∑ j : Fin J,
    let cw : ℤ := ∑ a : Fin P, if pinBit a j then (lam a : ℤ) else 0
    let dw : ℤ := ∑ a : Fin P, if pinBit a j then -(lam a : ℤ) else (lam a : ℤ)
    let cu : ℤ := ∑ a : Fin P, if pinBit a j then (mu a : ℤ) else 0
    let du : ℤ := ∑ a : Fin P, if pinBit a j then -(mu a : ℤ) else (mu a : ℤ)
    let g : ℤ := (gam : ℤ)
    (cw + cu + min 0 (min (dw + g) (min (du + g) (dw + du)))) * β j

private lemma corner_abs_eq {b y : ℤ} (hy0 : 0 ≤ y) (hyb : y ≤ b) (bit : Bool) :
    |y - (if bit then b else 0)| = (if bit then b else 0) + (if bit then -(1 : ℤ) else 1) * y := by
  cases bit
  · simp [abs_of_nonneg hy0]
  · simp only [↓reduceIte, neg_mul, one_mul]
    rw [abs_of_nonpos (by omega)]
    ring

/-- 6-line 4-corner piecewise-linear minimization bound over `[0, b]^2`. -/
theorem coupled_min4_le {b x z dw du g : ℤ}
    (hx0 : 0 ≤ x) (hxb : x ≤ b) (hz0 : 0 ≤ z) (hzb : z ≤ b) :
    min 0 (min (dw + g) (min (du + g) (dw + du))) * b ≤ dw * x + du * z + g * |x - z| := by
  set m4 := min 0 (min (dw + g) (min (du + g) (dw + du)))
  have h0 : m4 ≤ 0 := min_le_left _ _
  have h1 : m4 ≤ dw + g := le_trans (min_le_right _ _) (min_le_left _ _)
  have h2 : m4 ≤ du + g := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3 : m4 ≤ dw + du := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  by_cases hzx : z ≤ x
  · rw [abs_of_nonneg (by omega)]
    have p1 : m4 * z ≤ (dw + du) * z := mul_le_mul_of_nonneg_right h3 hz0
    have p2 : m4 * (x - z) ≤ (dw + g) * (x - z) := mul_le_mul_of_nonneg_right h1 (by omega)
    have p3 : m4 * (b - x) ≤ 0 * (b - x) := mul_le_mul_of_nonneg_right h0 (by omega)
    linarith
  · rw [abs_of_neg (by omega)]
    have p1 : m4 * x ≤ (dw + du) * x := mul_le_mul_of_nonneg_right h3 hx0
    have p2 : m4 * (z - x) ≤ (du + g) * (z - x) := mul_le_mul_of_nonneg_right h2 (by omega)
    have p3 : m4 * (b - z) ≤ 0 * (b - z) := mul_le_mul_of_nonneg_right h0 (by omega)
    linarith

private lemma coord_coupled_lower_bound {P : ℕ} {b x z : ℤ}
    (hx0 : 0 ≤ x) (hxb : x ≤ b) (hz0 : 0 ≤ z) (hzb : z ≤ b)
    (pinBit : Fin P → Bool) (lam mu : Fin P → ℕ) (gam : ℕ) :
    ((∑ a : Fin P, if pinBit a then (lam a : ℤ) else 0) +
      (∑ a : Fin P, if pinBit a then (mu a : ℤ) else 0) +
      min 0 (min ((∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) + (gam : ℤ))
        (min ((∑ a : Fin P, if pinBit a then -(mu a : ℤ) else (mu a : ℤ)) + (gam : ℤ))
          ((∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) +
            (∑ a : Fin P, if pinBit a then -(mu a : ℤ) else (mu a : ℤ)))))) * b ≤
      (∑ a : Fin P, (lam a : ℤ) * |x - (if pinBit a then b else 0)|) +
      (∑ a : Fin P, (mu a : ℤ) * |z - (if pinBit a then b else 0)|) +
      (gam : ℤ) * |x - z| := by
  have hxw : ∑ a : Fin P, (lam a : ℤ) * |x - (if pinBit a then b else 0)| =
      (∑ a : Fin P, if pinBit a then (lam a : ℤ) else 0) * b +
      (∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) * x := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [corner_abs_eq hx0 hxb (pinBit a)]
    cases pinBit a <;> simp; ring
  have hzu : ∑ a : Fin P, (mu a : ℤ) * |z - (if pinBit a then b else 0)| =
      (∑ a : Fin P, if pinBit a then (mu a : ℤ) else 0) * b +
      (∑ a : Fin P, if pinBit a then -(mu a : ℤ) else (mu a : ℤ)) * z := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [corner_abs_eq hz0 hzb (pinBit a)]
    cases pinBit a <;> simp; ring
  rw [hxw, hzu]
  have hm := coupled_min4_le (dw := ∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ))
    (du := ∑ a : Fin P, if pinBit a then -(mu a : ℤ) else (mu a : ℤ)) (g := (gam : ℤ)) hx0 hxb hz0 hzb
  linarith

/-- **Universal 4-Corner Coupled Box Lower Bound:** For any `yw, yu ∈ [0, β]` and any corner pins,
`coupledRayLowerBound ≤ ∑ a, lam a * d₁(yw, pinVal a) + ∑ a, mu a * d₁(yu, pinVal a) + gam * d₁(yw, yu)`. -/
theorem coupledRayLowerBound_le {J P : ℕ} (β : Fin J → ℤ) (pinBit : Fin P → Fin J → Bool)
    (lam mu : Fin P → ℕ) (gam : ℕ) (yw yu : Fin J → ℤ)
    (hyw : ∀ j, 0 ≤ yw j ∧ yw j ≤ β j) (hyu : ∀ j, 0 ≤ yu j ∧ yu j ≤ β j) :
    coupledRayLowerBound β pinBit lam mu gam ≤
      (∑ a : Fin P, (lam a : ℤ) * l1Dist yw (fun j => if pinBit a j then β j else 0)) +
      (∑ a : Fin P, (mu a : ℤ) * l1Dist yu (fun j => if pinBit a j then β j else 0)) +
      (gam : ℤ) * l1Dist yw yu := by
  unfold coupledRayLowerBound l1Dist
  have h1 : ∑ a : Fin P, (lam a : ℤ) * ∑ j : Fin J, |yw j - (if pinBit a j then β j else 0)| =
      ∑ j : Fin J, ∑ a : Fin P, (lam a : ℤ) * |yw j - (if pinBit a j then β j else 0)| := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  have h2 : ∑ a : Fin P, (mu a : ℤ) * ∑ j : Fin J, |yu j - (if pinBit a j then β j else 0)| =
      ∑ j : Fin J, ∑ a : Fin P, (mu a : ℤ) * |yu j - (if pinBit a j then β j else 0)| := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  exact coord_coupled_lower_bound (hyw j).1 (hyw j).2 (hyu j).1 (hyu j).2
    (fun a => pinBit a j) lam mu gam

/-- **Universal Coupled Farkas-Ray Parity Forcing Theorem:** Whenever `vertexParity α f u = 0` and
a coupled integer ray `(lam, mu, gam)` satisfies `U(lam, mu, gam; w, u) < coupledRayLowerBound`,
unconditionally `vertexParity α f w = 0`. -/
theorem coupled_farkas_ray_forces_parity_zero {L J P : ℕ}
    (α : Fin L → ℤ) (β : Fin J → ℤ) (f : (Fin L → Bool) → Fin J → ℤ)
    (pin : Fin P → (Fin L → Bool)) (pinBit : Fin P → Fin J → Bool)
    (lam mu : Fin P → ℕ) (gam : ℕ) (w u : Fin L → Bool)
    (hpin : ∀ a : Fin P, vertexParity α f (pin a) = 0)
    (hu : vertexParity α f u = 0)
    (hcorner : ∀ (a : Fin P) (j : Fin J), f (pin a) j = if pinBit a j then β j else 0)
    (hboxw : ∀ j : Fin J, 0 ≤ f w j ∧ f w j ≤ β j)
    (hboxu : ∀ j : Fin J, 0 ≤ f u j ∧ f u j ≤ β j)
    (hconw : ∀ a : Fin P, l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a))
    (hconu : ∀ a : Fin P, l1Dist (f u) (f (pin a)) ≤ weightedHamming α u (pin a))
    (hconwu : l1Dist (f w) (f u) ≤ weightedHamming α w u)
    (hray : (∑ a : Fin P, (lam a : ℤ) * (weightedHamming α w (pin a) - 1)) +
        (∑ a : Fin P, (mu a : ℤ) * weightedHamming α u (pin a)) +
        (gam : ℤ) * (weightedHamming α w u - 1) < coupledRayLowerBound β pinBit lam mu gam) :
    vertexParity α f w = 0 := by
  apply coupled_pair_forces_parity_zero α f pin (fun y => ∀ j, 0 ≤ y j ∧ y j ≤ β j) w u
    hpin hu hboxw hboxu hconw hconu hconwu
  rintro ⟨yw, yu, hyw, hyu, hbw, hbu, hbwu⟩
  have hlow := coupledRayLowerBound_le β pinBit lam mu gam yw yu hyw hyu
  have hupw : ∑ a : Fin P, (lam a : ℤ) * l1Dist yw (fun j => if pinBit a j then β j else 0) ≤
      ∑ a : Fin P, (lam a : ℤ) * (weightedHamming α w (pin a) - 1) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hfun : (fun j => if pinBit a j then β j else 0) = f (pin a) := funext fun j => (hcorner a j).symm
    rw [hfun]
    exact mul_le_mul_of_nonneg_left (hbw a) (Int.natCast_nonneg (lam a))
  have hupu : ∑ a : Fin P, (mu a : ℤ) * l1Dist yu (fun j => if pinBit a j then β j else 0) ≤
      ∑ a : Fin P, (mu a : ℤ) * weightedHamming α u (pin a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hfun : (fun j => if pinBit a j then β j else 0) = f (pin a) := funext fun j => (hcorner a j).symm
    rw [hfun]
    exact mul_le_mul_of_nonneg_left (hbu a) (Int.natCast_nonneg (mu a))
  have hupwu : (gam : ℤ) * l1Dist yw yu ≤ (gam : ℤ) * (weightedHamming α w u - 1) :=
    mul_le_mul_of_nonneg_left hbwu (Int.natCast_nonneg gam)
  linarith

/-! ## 2. F7 Concrete Specialization & 57-Ray Certified Table -/

private lemma nat_dist_eq_int_abs' (a b : ℕ) : ((Nat.dist a b : ℕ) : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold Nat.dist
  by_cases h : a ≤ b
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, zero_add, Int.ofNat_sub h, abs_of_nonpos (by omega)]; ring
  · have hlt : b ≤ a := by omega
    have h0 : b - a = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h0, add_zero, Int.ofNat_sub hlt, abs_of_nonneg (by omega)]

private lemma l1Dist_certToInt' (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (u v : Fin 20 → Bool) :
    l1Dist (certToInt C u) (certToInt C v) = (l1 (C.value u) (C.value v) : ℤ) := by
  unfold l1Dist l1 certToInt
  rw [Nat.cast_sum]
  refine sum_congr rfl fun j _ => (nat_dist_eq_int_abs' (C.value u j) (C.value v j)).symm

private lemma weightedHamming_eq_distance' (u v : Fin 20 → Bool) :
    weightedHamming f7AlphaZ u v = ((Weighted.distance F7.alpha u v : ℕ) : ℤ) := by
  unfold weightedHamming Weighted.distance f7AlphaZ
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = v i <;> simp [h]

/-- **F7 Coupled-Ray Theorem:** For any scale-1 F7 full-cube certificate `C`, if `u` already has
`vertexParity = 0` and `(lam, mu, gam)` fires on `(w, u)`, then `vertexParity = 0` for `w`. -/
theorem f7_coupled_ray_forces_parity_zero
    (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1)
    (lam mu : Fin 8 → ℕ) (gam : ℕ) (w u : Fin 20 → Bool)
    (hu : vertexParity f7AlphaZ (certToInt C) u = 0)
    (hray : (∑ c : Fin 8, (lam c : ℤ) * (weightedHamming f7AlphaZ w (f7PinL c) - 1)) +
        (∑ c : Fin 8, (mu c : ℤ) * weightedHamming f7AlphaZ u (f7PinL c)) +
        (gam : ℤ) * (weightedHamming f7AlphaZ w u - 1) <
        coupledRayLowerBound f7BetaZ f7PinBit lam mu gam) :
    vertexParity f7AlphaZ (certToInt C) w = 0 := by
  apply coupled_farkas_ray_forces_parity_zero f7AlphaZ f7BetaZ (certToInt C)
    f7PinL f7PinBit lam mu gam w u
    (f7_cert_pin_parity_zero C) hu (f7_cert_corner C)
  · intro j
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hb := C.bound w trivial j
    simpa [certToInt, f7BetaZ] using (Int.ofNat_le.mpr hb)
  · intro j
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hb := C.bound u trivial j
    simpa [certToInt, f7BetaZ] using (Int.ofNat_le.mpr hb)
  · intro c
    rw [l1Dist_certToInt', weightedHamming_eq_distance']
    have hc := C.contracts w trivial (f7PinL c) trivial
    simpa using (Int.ofNat_le.mpr hc)
  · intro c
    rw [l1Dist_certToInt', weightedHamming_eq_distance']
    have hc := C.contracts u trivial (f7PinL c) trivial
    simpa using (Int.ofNat_le.mpr hc)
  · rw [l1Dist_certToInt', weightedHamming_eq_distance']
    have hc := C.contracts w trivial u trivial
    simpa using (Int.ofNat_le.mpr hc)
  · exact hray

/-- Complete table of all `57` `Aut`-closed integer coupled Farkas rays `(lam, mu, gam, thresh)`
in `A..G, O` pin order that expand `Core_71411` to fixed-point `Core+` (`86,921` words). -/
def f7CoupledRays57 : List (Vector ℕ 8 × Vector ℕ 8 × ℕ × ℤ) := [
  (#v[1, 0, 0, 0, 0, 0, 0, 0], #v[0, 1, 0, 1, 0, 0, 1, 0], 1, 54),
  (#v[1, 0, 0, 0, 0, 0, 0, 0], #v[0, 1, 0, 0, 1, 1, 0, 0], 1, 54),
  (#v[1, 0, 0, 0, 0, 0, 0, 0], #v[0, 0, 1, 1, 0, 1, 0, 0], 1, 54),
  (#v[0, 0, 1, 0, 0, 0, 0, 0], #v[1, 1, 0, 0, 0, 0, 0, 1], 1, 52),
  (#v[0, 0, 0, 0, 1, 0, 0, 0], #v[1, 0, 0, 1, 0, 0, 0, 1], 1, 52),
  (#v[0, 0, 0, 0, 0, 0, 1, 0], #v[1, 0, 0, 0, 0, 1, 0, 1], 1, 52),
  (#v[0, 0, 0, 0, 1, 0, 0, 0], #v[0, 0, 1, 1, 0, 1, 0, 0], 1, 50),
  (#v[0, 0, 1, 0, 0, 0, 0, 0], #v[0, 1, 0, 1, 0, 0, 1, 0], 1, 50),
  (#v[0, 0, 1, 0, 0, 0, 0, 0], #v[0, 1, 0, 0, 1, 1, 0, 0], 1, 50),
  (#v[0, 0, 0, 0, 0, 0, 1, 0], #v[0, 1, 0, 0, 1, 1, 0, 0], 1, 50),
  (#v[0, 0, 0, 0, 0, 0, 1, 0], #v[0, 0, 1, 1, 0, 1, 0, 0], 1, 50),
  (#v[0, 0, 0, 0, 1, 0, 0, 0], #v[0, 1, 0, 1, 0, 0, 1, 0], 1, 50),
  (#v[0, 0, 0, 0, 0, 0, 0, 1], #v[1, 1, 1, 0, 0, 0, 0, 0], 1, 52),
  (#v[0, 0, 0, 0, 0, 0, 0, 1], #v[1, 0, 0, 1, 1, 0, 0, 0], 1, 52),
  (#v[0, 0, 0, 0, 0, 0, 0, 1], #v[0, 1, 0, 0, 1, 0, 1, 0], 1, 48),
  (#v[0, 0, 0, 0, 0, 0, 0, 1], #v[0, 0, 1, 1, 0, 0, 1, 0], 1, 48),
  (#v[0, 0, 0, 0, 0, 0, 0, 1], #v[0, 0, 1, 0, 1, 1, 0, 0], 1, 48),
  (#v[0, 0, 0, 0, 0, 0, 0, 1], #v[1, 0, 0, 0, 0, 1, 1, 0], 1, 52),
  (#v[0, 1, 0, 0, 0, 0, 0, 0], #v[0, 0, 0, 0, 1, 0, 1, 1], 1, 48),
  (#v[0, 0, 0, 1, 0, 0, 0, 0], #v[0, 0, 1, 0, 0, 0, 1, 1], 1, 48),
  (#v[0, 0, 0, 0, 0, 1, 0, 0], #v[0, 0, 1, 0, 1, 0, 0, 1], 1, 48),
  (#v[1, 1, 0, 0, 1, 0, 0, 0], #v[1, 0, 0, 0, 0, 1, 0, 1], 1, 80),
  (#v[1, 0, 1, 1, 0, 0, 0, 0], #v[1, 0, 0, 0, 0, 1, 0, 1], 1, 80),
  (#v[1, 0, 1, 0, 0, 1, 0, 0], #v[1, 0, 0, 1, 0, 0, 0, 1], 1, 80),
  (#v[0, 0, 0, 0, 1, 0, 1, 1], #v[0, 1, 0, 1, 0, 0, 1, 0], 1, 72),
  (#v[0, 0, 0, 0, 1, 0, 1, 1], #v[0, 1, 0, 0, 1, 1, 0, 0], 1, 72),
  (#v[0, 0, 1, 0, 0, 0, 1, 1], #v[0, 0, 1, 1, 0, 1, 0, 0], 1, 72),
  (#v[1, 2, 1, 0, 0, 0, 0, 1], #v[0, 0, 0, 0, 1, 0, 1, 1], 1, 102),
  (#v[1, 0, 0, 2, 1, 0, 0, 1], #v[0, 0, 1, 0, 0, 0, 1, 1], 1, 102),
  (#v[1, 0, 0, 0, 0, 2, 1, 1], #v[0, 0, 1, 0, 1, 0, 0, 1], 1, 102),
  (#v[0, 0, 1, 0, 0, 0, 1, 1], #v[0, 1, 0, 1, 0, 0, 1, 0], 1, 72),
  (#v[0, 0, 1, 0, 1, 0, 0, 1], #v[0, 1, 0, 0, 1, 1, 0, 0], 1, 72),
  (#v[0, 0, 1, 0, 1, 0, 0, 1], #v[0, 0, 1, 1, 0, 1, 0, 0], 1, 72),
  (#v[1, 1, 0, 0, 0, 0, 0, 1], #v[0, 0, 0, 0, 1, 0, 1, 1], 1, 72),
  (#v[1, 0, 0, 1, 0, 0, 0, 1], #v[0, 0, 1, 0, 0, 0, 1, 1], 1, 72),
  (#v[1, 0, 0, 0, 0, 1, 0, 1], #v[0, 0, 1, 0, 1, 0, 0, 1], 1, 72),
  (#v[1, 1, 0, 0, 0, 0, 1, 0], #v[1, 0, 0, 1, 0, 0, 0, 1], 1, 80),
  (#v[1, 0, 0, 1, 0, 0, 1, 0], #v[1, 1, 0, 0, 0, 0, 0, 1], 1, 80),
  (#v[1, 0, 0, 0, 1, 1, 0, 0], #v[1, 1, 0, 0, 0, 0, 0, 1], 1, 80),
  (#v[0, 1, 0, 0, 1, 0, 1, 2], #v[1, 1, 1, 0, 0, 0, 0, 0], 1, 102),
  (#v[0, 0, 1, 1, 0, 0, 1, 2], #v[1, 0, 0, 1, 1, 0, 0, 0], 1, 102),
  (#v[0, 0, 1, 0, 1, 1, 0, 2], #v[1, 0, 0, 0, 0, 1, 1, 0], 1, 102),
  (#v[0, 1, 1, 0, 1, 0, 0, 0], #v[1, 1, 0, 0, 0, 0, 0, 1], 1, 78),
  (#v[0, 1, 1, 0, 0, 0, 1, 0], #v[1, 1, 0, 0, 0, 0, 0, 1], 1, 78),
  (#v[0, 0, 1, 1, 1, 0, 0, 0], #v[1, 0, 0, 1, 0, 0, 0, 1], 1, 78),
  (#v[0, 0, 1, 0, 0, 1, 1, 0], #v[1, 0, 0, 0, 0, 1, 0, 1], 1, 78),
  (#v[0, 0, 0, 1, 1, 0, 1, 0], #v[1, 0, 0, 1, 0, 0, 0, 1], 1, 78),
  (#v[0, 0, 0, 0, 1, 1, 1, 0], #v[1, 0, 0, 0, 0, 1, 0, 1], 1, 78),
  (#v[0, 1, 0, 0, 0, 0, 1, 1], #v[1, 1, 1, 0, 0, 0, 0, 0], 1, 78),
  (#v[0, 1, 0, 0, 1, 0, 0, 1], #v[1, 1, 1, 0, 0, 0, 0, 0], 1, 78),
  (#v[0, 0, 0, 1, 0, 0, 1, 1], #v[1, 0, 0, 1, 1, 0, 0, 0], 1, 78),
  (#v[0, 0, 0, 0, 1, 1, 0, 1], #v[1, 0, 0, 0, 0, 1, 1, 0], 1, 78),
  (#v[0, 0, 1, 1, 0, 0, 0, 1], #v[1, 0, 0, 1, 1, 0, 0, 0], 1, 78),
  (#v[0, 0, 1, 0, 0, 1, 0, 1], #v[1, 0, 0, 0, 0, 1, 1, 0], 1, 78),
  (#v[0, 1, 1, 0, 1, 0, 1, 0], #v[2, 2, 0, 0, 0, 0, 0, 2], 2, 130),
  (#v[0, 0, 1, 1, 1, 0, 1, 0], #v[2, 0, 0, 2, 0, 0, 0, 2], 2, 130),
  (#v[0, 0, 1, 0, 1, 1, 1, 0], #v[2, 0, 0, 0, 0, 2, 0, 2], 2, 130)
]

/-- Fast computable check that all `57` coupled rays satisfy `thresh ≤ coupledRayLowerBound`. -/
def allCoupledRaysValid : Bool :=
  f7CoupledRays57.all fun entry =>
    let lam := entry.1
    let mu := entry.2.1
    let gam := entry.2.2.1
    let thresh := entry.2.2.2
    decide (thresh ≤ coupledRayLowerBound f7BetaZ f7PinBit (fun c => lam[c]) (fun c => mu[c]) gam)

theorem f7CoupledRays57_sound : allCoupledRaysValid = true := by
  decide +kernel

/-- Computable coupled-ray firing predicate for a word pair `(wMask, uMask)`. -/
def pairFiredBy (wMask uMask : ℕ) (entry : Vector ℕ 8 × Vector ℕ 8 × ℕ × ℤ) : Bool :=
  let lam := entry.1
  let mu := entry.2.1
  let gam := entry.2.2.1
  let thresh := entry.2.2.2
  decide (
    (∑ c : Fin 8, (lam[c] : ℤ) * (weightedHamming f7AlphaZ (maskToWord wMask) (f7PinL c) - 1)) +
    (∑ c : Fin 8, (mu[c] : ℤ) * weightedHamming f7AlphaZ (maskToWord uMask) (f7PinL c)) +
    (gam : ℤ) * (weightedHamming f7AlphaZ (maskToWord wMask) (maskToWord uMask) - 1) < thresh)

/-- Any pair `(wMask, uMask)` where `uMask` has parity `0` and some ray in `f7CoupledRays57` fires
unconditionally forces `vertexParity = 0` on `wMask`. -/
theorem f7_coupled_parity_zero_of_fired
    (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (wMask uMask : ℕ)
    (hu : vertexParity f7AlphaZ (certToInt C) (maskToWord uMask) = 0)
    (hfire : f7CoupledRays57.any (pairFiredBy wMask uMask) = true) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord wMask) = 0 := by
  rw [List.any_eq_true] at hfire
  rcases hfire with ⟨entry, hmem, hpair⟩
  have hall := f7CoupledRays57_sound
  unfold allCoupledRaysValid at hall
  rw [List.all_eq_true] at hall
  have hvalid := hall entry hmem
  simp only [decide_eq_true_eq] at hvalid
  unfold pairFiredBy at hpair
  simp only [decide_eq_true_eq] at hpair
  exact f7_coupled_ray_forces_parity_zero C
    (fun c => entry.1[c]) (fun c => entry.2.1[c]) entry.2.2.1
    (maskToWord wMask) (maskToWord uMask) hu (lt_of_lt_of_le hpair hvalid)

/-! ## 3. Positive & Negative Kernel Controls -/

/-- Positive Control 1: External word `398336` (outside `Core_71411`, `d_α = 2` from `398337`)
fires `f7CoupledRays57` against `398337`. -/
theorem f7_coupled_control_398336_fires :
    f7CoupledRays57.any (pairFiredBy 398336 398337) = true := by
  decide +kernel

/-- End-to-end corollary: `398337` fires `f7Rays79` (in `Core_71411`) AND `(398336, 398337)` fires
`f7CoupledRays57`, so `398336` unconditionally has `vertexParity = 0` in ANY scale-1 F7 cert `C`! -/
theorem f7_coupled_control_398336_unconditional
    (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord 398336) = 0 := by
  have h398337 : vertexParity f7AlphaZ (certToInt C) (maskToWord 398337) = 0 :=
    f7_parity_zero_of_fired C 398337 (by decide +kernel)
  exact f7_coupled_parity_zero_of_fired C 398336 398337 h398337 f7_coupled_control_398336_fires

/-- Negative Control: Boundary word `65537` (`α₁₆ = 1` from `u = 1`) fires `0 / 57` coupled rays! -/
theorem f7_coupled_control_neg65537_safe :
    f7CoupledRays57.any (pairFiredBy 65537 1) = false := by
  decide +kernel

end Emergence.F7CoupledParity
