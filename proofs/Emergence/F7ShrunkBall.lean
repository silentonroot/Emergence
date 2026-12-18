module

public import Emergence.F7
public import Emergence.ParityStructure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # F7 Shrunk-Ball Farkas-Ray Parity Forcing (`79` Certified Rays Covering All `71,411` Words)

Instantiates `Emergence.ParityStructure.shrunk_ball_forces_parity_zero` with the word-independent
box-corner Farkas-ray lower bound:

1. **Universal Corner-Pin Farkas-Ray Theorem (`farkas_ray_forces_parity_zero`):**
   Explicitly requires the Strategist Trap 6 corner-pin hypothesis
   `∀ a j, f (pin a) j = if pinBit a j then β j else 0`. For any nonnegative integer ray
   `lam : Fin P → ℕ`, the box lower bound `rayLowerBound β pinBit lam` is word-independent, and
   `∑ a, lam a * (d_α(w, pin a) - 1) < rayLowerBound β pinBit lam` unconditionally forces
   `vertexParity α f w = 0`.
2. **F7 Specialization (`f7_ray_forces_parity_zero`):**
   Connects directly to `Emergence.F7` (`Cert L R alpha beta Full 1`, `pin L c`, `pin R c`,
   `alpha`, `beta`) — zero duplicated pin tables.
3. **79-Ray Soundness Table (`f7Rays79`, `f7Rays79_sound`):**
   Kernel-checks `thresh ≤ rayLowerBound` for all `79` F7 Farkas rays (`28` 2-pin rays and `51`
   external rays, including the `3` `S_3`-orbit weight-3 tail rays `[3,1,0,1,0,1,1,1]`,
   `[3,1,1,1,0,1,0,1]`, `[3,1,0,1,1,1,0,1]` with threshold `108` in `A..G,O` order). The finite
   enumeration showing that these `79` rays fire on all `62,527` pin-box and `8,884` external
   shrunk-ball words (`71,411` total) is recorded externally in
   `certificates/f7/f7-p15-shrunk-rays.json`; any individual word accepted by `wordFiredBy` is
   discharged in Lean via `f7_parity_zero_of_fired`.
4. **Positive & Negative Kernel Controls:**
   - External word `1035` fires a 4-pin `{0,1}` ray (`50 < 52`).
   - Tail-class word `3086` fires the 6-pin weight-3 tail ray (`106 < 108`).
   - Negative boundary control word `65537` fires `0 / 79` rays (`f7_control_neg65537_safe`).
-/

@[expose] public section

namespace Emergence.F7ShrunkBall

open Finset
open Emergence.IshikawaRepair
open Emergence.ParityStructure
open Emergence.Weighted
open Emergence.Counts

/-! ## 1. Universal Box-Corner Farkas-Ray Lower Bound -/

/-- Word-independent box lower bound for `∑ a, lam a * l1Dist y (pinVal a)` over `0 ≤ y ≤ β`
when every pin coordinate lies on a box corner `pinVal a j = if pinBit a j then β j else 0`. -/
def rayLowerBound {J P : ℕ} (β : Fin J → ℤ) (pinBit : Fin P → Fin J → Bool) (lam : Fin P → ℕ) : ℤ :=
  ∑ j : Fin J,
    ((∑ a : Fin P, if pinBit a j then (lam a : ℤ) else 0) +
      min 0 (∑ a : Fin P, if pinBit a j then -(lam a : ℤ) else (lam a : ℤ))) * β j

private lemma corner_abs_eq {b y : ℤ} (hy0 : 0 ≤ y) (hyb : y ≤ b) (bit : Bool) :
    |y - (if bit then b else 0)| = (if bit then b else 0) + (if bit then -(1 : ℤ) else 1) * y := by
  cases bit
  · simp [abs_of_nonneg hy0]
  · simp only [↓reduceIte, neg_mul, one_mul]
    rw [abs_of_nonpos (by omega)]
    ring

private lemma coord_ray_lower_bound {P : ℕ} {b y : ℤ} (hy0 : 0 ≤ y) (hyb : y ≤ b)
    (pinBit : Fin P → Bool) (lam : Fin P → ℕ) :
    ((∑ a : Fin P, if pinBit a then (lam a : ℤ) else 0) +
      min 0 (∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ))) * b ≤
      ∑ a : Fin P, (lam a : ℤ) * |y - (if pinBit a then b else 0)| := by
  have heq : ∑ a : Fin P, (lam a : ℤ) * |y - (if pinBit a then b else 0)| =
      (∑ a : Fin P, if pinBit a then (lam a : ℤ) else 0) * b +
      (∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) * y := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [corner_abs_eq hy0 hyb (pinBit a)]
    cases pinBit a <;> simp; ring
  rw [heq, add_mul]
  have hmin : min 0 (∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) * b ≤
      (∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)) * y := by
    set m := ∑ a : Fin P, if pinBit a then -(lam a : ℤ) else (lam a : ℤ)
    by_cases hm : 0 ≤ m
    · rw [min_eq_left hm, zero_mul]
      exact mul_nonneg hm hy0
    · push Not at hm
      rw [min_eq_right hm.le]
      exact mul_le_mul_of_nonpos_left hyb hm.le
  linarith

/-- **Universal Box-Corner Farkas-Ray Lower Bound:** For any `y` in the box `[0, β]` and any
nonnegative integer multipliers `lam : Fin P → ℕ`, the weighted sum of `ℓ₁` distances to box-corner
pins is bounded below by `rayLowerBound β pinBit lam`. -/
theorem rayLowerBound_le {J P : ℕ} (β : Fin J → ℤ)
    (pinBit : Fin P → Fin J → Bool) (pinVal : Fin P → Fin J → ℤ)
    (hcorner : ∀ a j, pinVal a j = if pinBit a j then β j else 0)
    (y : Fin J → ℤ) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ β j) (lam : Fin P → ℕ) :
    rayLowerBound β pinBit lam ≤ ∑ a : Fin P, (lam a : ℤ) * l1Dist y (pinVal a) := by
  have hswap : ∑ a : Fin P, (lam a : ℤ) * l1Dist y (pinVal a) =
      ∑ j : Fin J, ∑ a : Fin P, (lam a : ℤ) * |y j - (if pinBit a j then β j else 0)| := by
    unfold l1Dist
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    rw [hcorner a j]
  rw [hswap]
  unfold rayLowerBound
  refine sum_le_sum fun j _ => ?_
  exact coord_ray_lower_bound (hy j).1 (hy j).2 (fun a => pinBit a j) lam

/-- **Universal Farkas-Ray Parity Forcing Theorem (Phase XV):** Under the explicit corner-pin
hypothesis `hcorner`, any word `w` whose shrunk pin-distance inner product falls strictly below
`rayLowerBound β pinBit lam` has `vertexParity α f w = 0` unconditionally. -/
theorem farkas_ray_forces_parity_zero {L J P : ℕ}
    (α : Fin L → ℤ) (β : Fin J → ℤ)
    (f : (Fin L → Bool) → Fin J → ℤ)
    (pin : Fin P → Fin L → Bool) (pinBit : Fin P → Fin J → Bool)
    (hcorner : ∀ a j, f (pin a) j = if pinBit a j then β j else 0)
    (hpin : ∀ a, vertexParity α f (pin a) = 0)
    (w : Fin L → Bool)
    (hS : ∀ j, 0 ≤ f w j ∧ f w j ≤ β j)
    (hcon : ∀ a, l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a))
    (lam : Fin P → ℕ)
    (hstrict : ∑ a : Fin P, (lam a : ℤ) * (weightedHamming α w (pin a) - 1) <
      rayLowerBound β pinBit lam) :
    vertexParity α f w = 0 := by
  refine shrunk_ball_forces_parity_zero α f pin (fun y => ∀ j, 0 ≤ y j ∧ y j ≤ β j) w hpin hS hcon ?_
  rintro ⟨y, hy, hball⟩
  have hlb := rayLowerBound_le β pinBit (fun a => f (pin a)) hcorner y hy lam
  have hub : ∑ a : Fin P, (lam a : ℤ) * l1Dist y (f (pin a)) ≤
      ∑ a : Fin P, (lam a : ℤ) * (weightedHamming α w (pin a) - 1) := by
    refine sum_le_sum fun a _ => ?_
    exact mul_le_mul_of_nonneg_left (hball a) (Nat.cast_nonneg _)
  linarith

/-! ## 2. F7 Concrete Specialization & 79-Ray Certificate Table -/

def f7AlphaZ : Fin 20 → ℤ := fun i => (F7.alpha i : ℤ)
def f7BetaZ : Fin 24 → ℤ := fun j => (F7.beta j : ℤ)
def f7PinL (c : Fin 8) : Fin 20 → Bool := Weighted.pin F7.L c
def f7PinBit (c : Fin 8) (j : Fin 24) : Bool := Weighted.pin F7.R c j

/-- Decode a 20-bit natural mask to a Boolean word `Fin 20 → Bool`. -/
def maskToWord (m : ℕ) : Fin 20 → Bool := fun i => m.testBit i.1

/-- Convert a scale-1 `F7.Cert` into an integer-valued map `Fin 20 → Bool → Fin 24 → ℤ`. -/
def certToInt (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (w : Fin 20 → Bool) (j : Fin 24) : ℤ :=
  (C.value w j : ℤ)

private lemma nat_dist_eq_int_abs (a b : ℕ) : ((Nat.dist a b : ℕ) : ℤ) = |(a : ℤ) - (b : ℤ)| := by
  unfold Nat.dist
  by_cases h : a ≤ b
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h0, zero_add, Int.ofNat_sub h, abs_of_nonpos (by omega)]
    ring
  · have hlt : b ≤ a := by omega
    have h0 : b - a = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h0, add_zero, Int.ofNat_sub hlt, abs_of_nonneg (by omega)]

private lemma l1Dist_certToInt (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (u v : Fin 20 → Bool) :
    l1Dist (certToInt C u) (certToInt C v) = (l1 (C.value u) (C.value v) : ℤ) := by
  unfold l1Dist l1 certToInt
  rw [Nat.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  exact (nat_dist_eq_int_abs (C.value u j) (C.value v j)).symm

private lemma weightedHamming_eq_distance (u v : Fin 20 → Bool) :
    weightedHamming f7AlphaZ u v = ((Weighted.distance F7.alpha u v : ℕ) : ℤ) := by
  unfold weightedHamming Weighted.distance f7AlphaZ
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : u i = v i <;> simp [h]

private lemma f7_pinO_zero : ∀ i : Fin 20, f7PinL 7 i = false := by decide
private lemma f7_pinR7_zero : ∀ j : Fin 24, f7PinBit 7 j = false := by decide

/-- Every F7 scale-1 certificate pins every colour `c : Fin 8` onto a box corner `{0, β j}`. -/
theorem f7_cert_corner (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (c : Fin 8) (j : Fin 24) :
    certToInt C (f7PinL c) j = if f7PinBit c j then f7BetaZ j else 0 := by
  unfold certToInt f7PinL f7PinBit f7BetaZ
  rw [C.boundary c j]
  cases Weighted.pin F7.R c j <;> simp

/-- Every F7 native pin has `vertexParity = 0` unconditionally (by superbalance `F7.bell_zero c 7`). -/
theorem f7_cert_pin_parity_zero (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (c : Fin 8) :
    vertexParity f7AlphaZ (certToInt C) (f7PinL c) = 0 := by
  have htight : l1Dist (certToInt C (f7PinL c)) (fun _ => 0) = wordWeight f7AlphaZ (f7PinL c) := by
    have h7 : certToInt C (f7PinL 7) = fun _ => 0 := by
      funext j
      rw [f7_cert_corner C 7 j, f7_pinR7_zero j]
      simp
    rw [← h7, l1Dist_certToInt]
    have hpin := F7.bell_zero c 7
    have hval : l1 (C.value (f7PinL c)) (C.value (f7PinL 7)) =
        Weighted.distance F7.beta (Weighted.pin F7.R c) (Weighted.pin F7.R 7) := by
      unfold f7PinL l1 Weighted.distance
      refine sum_congr rfl fun j _ => ?_
      rw [C.boundary c j, C.boundary 7 j]
      cases Weighted.pin F7.R c j <;> cases Weighted.pin F7.R 7 j <;>
        simp [Nat.dist_self, Nat.dist_zero_left, Nat.dist_zero_right]
    rw [hval, ← hpin, ← weightedHamming_eq_distance]
    unfold weightedHamming wordWeight
    refine sum_congr rfl fun i _ => ?_
    have hO : Weighted.pin F7.L 7 i = false := f7_pinO_zero i
    rw [hO]
    cases hci : Weighted.pin F7.L c i <;> simp [f7PinL, hci]
  exact pin_parity_zero_of_origin_tight f7AlphaZ (certToInt C) (f7PinL c) htight

/-- **F7 Shrunk-Ball Farkas-Ray Theorem:** For any scale-1 full-cube F7 certificate `C`, any ray
`(lam, thresh)` with `thresh ≤ rayLowerBound f7BetaZ f7PinBit lam` and any word `w` satisfying
`∑ c, lam c * (d_α(w, pin c) - 1) < thresh` forces `vertexParity f7AlphaZ (certToInt C) w = 0`. -/
theorem f7_ray_forces_parity_zero (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1)
    (lam : Fin 8 → ℕ) (thresh : ℤ)
    (hth : thresh ≤ rayLowerBound f7BetaZ f7PinBit lam)
    (w : Fin 20 → Bool)
    (hfire : ∑ c : Fin 8, (lam c : ℤ) * (weightedHamming f7AlphaZ w (f7PinL c) - 1) < thresh) :
    vertexParity f7AlphaZ (certToInt C) w = 0 := by
  refine farkas_ray_forces_parity_zero f7AlphaZ f7BetaZ (certToInt C) f7PinL f7PinBit
    (f7_cert_corner C) (f7_cert_pin_parity_zero C) w ?_ ?_ lam (lt_of_lt_of_le hfire hth)
  · intro j
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hb := C.bound w trivial j
    simpa [certToInt, f7BetaZ] using (Int.ofNat_le.mpr hb)
  · intro c
    rw [l1Dist_certToInt, weightedHamming_eq_distance]
    have hc := C.contracts w trivial (f7PinL c) trivial
    simpa using (Int.ofNat_le.mpr hc)

/-- Complete 79-ray F7 Farkas table (`28` 2-pin pin-box rays + `51` external rays, including the `3`
`S_3`-orbit weight-3 tail rays covering all `31` tail words), in `A..G,O` (`Fin 8`) colour order. -/
def f7Rays79 : List ((Fin 8 → ℕ) × ℤ) := [
  (![1, 0, 0, 0, 0, 0, 0, 1], 14),
  (![0, 1, 0, 0, 0, 0, 0, 1], 22),
  (![0, 0, 0, 1, 0, 0, 0, 1], 22),
  (![0, 0, 0, 0, 0, 1, 0, 1], 22),
  (![0, 0, 1, 0, 0, 0, 0, 1], 20),
  (![0, 0, 0, 0, 1, 0, 0, 1], 20),
  (![0, 0, 0, 0, 0, 0, 1, 1], 20),
  (![1, 1, 0, 0, 0, 0, 0, 0], 24),
  (![1, 0, 0, 1, 0, 0, 0, 0], 24),
  (![1, 0, 0, 0, 0, 1, 0, 0], 24),
  (![1, 0, 1, 0, 0, 0, 0, 0], 22),
  (![1, 0, 0, 0, 1, 0, 0, 0], 22),
  (![1, 0, 0, 0, 0, 0, 1, 0], 22),
  (![0, 1, 0, 1, 0, 0, 0, 0], 24),
  (![0, 1, 0, 0, 0, 1, 0, 0], 24),
  (![0, 1, 1, 0, 0, 0, 0, 0], 26),
  (![0, 1, 0, 0, 1, 0, 0, 0], 18),
  (![0, 1, 0, 0, 0, 0, 1, 0], 18),
  (![0, 0, 0, 1, 0, 1, 0, 0], 24),
  (![0, 0, 1, 1, 0, 0, 0, 0], 18),
  (![0, 0, 0, 1, 1, 0, 0, 0], 26),
  (![0, 0, 0, 1, 0, 0, 1, 0], 18),
  (![0, 0, 1, 0, 0, 1, 0, 0], 18),
  (![0, 0, 0, 0, 1, 1, 0, 0], 18),
  (![0, 0, 0, 0, 0, 1, 1, 0], 26),
  (![0, 0, 1, 0, 1, 0, 0, 0], 20),
  (![0, 0, 1, 0, 0, 0, 1, 0], 20),
  (![0, 0, 0, 0, 1, 0, 1, 0], 20),
  (![1, 0, 1, 1, 0, 1, 0, 0], 54),
  (![1, 1, 0, 0, 1, 1, 0, 0], 54),
  (![1, 1, 0, 1, 0, 0, 1, 0], 54),
  (![1, 0, 0, 0, 0, 1, 1, 1], 52),
  (![1, 0, 0, 1, 1, 0, 0, 1], 52),
  (![1, 1, 1, 0, 0, 0, 0, 1], 52),
  (![0, 0, 1, 1, 0, 1, 1, 0], 50),
  (![0, 1, 0, 0, 1, 1, 1, 0], 50),
  (![0, 0, 1, 1, 1, 1, 0, 0], 50),
  (![0, 1, 0, 1, 1, 0, 1, 0], 50),
  (![0, 1, 1, 0, 1, 1, 0, 0], 50),
  (![0, 1, 1, 1, 0, 0, 1, 0], 50),
  (![2, 0, 1, 1, 0, 1, 0, 1], 80),
  (![2, 1, 0, 0, 1, 1, 0, 1], 80),
  (![2, 1, 0, 1, 0, 0, 1, 1], 80),
  (![0, 0, 1, 0, 1, 1, 0, 1], 48),
  (![0, 0, 1, 1, 0, 0, 1, 1], 48),
  (![0, 1, 0, 0, 1, 0, 1, 1], 48),
  (![2, 0, 0, 1, 0, 1, 1, 1], 80),
  (![2, 1, 1, 0, 0, 1, 0, 1], 80),
  (![2, 1, 0, 1, 1, 0, 0, 1], 80),
  (![1, 0, 0, 0, 1, 1, 0, 1], 50),
  (![1, 0, 1, 1, 0, 0, 0, 1], 50),
  (![1, 1, 0, 0, 0, 0, 1, 1], 50),
  (![1, 0, 1, 0, 0, 1, 0, 1], 50),
  (![1, 0, 0, 1, 0, 0, 1, 1], 50),
  (![1, 1, 0, 0, 1, 0, 0, 1], 50),
  (![2, 0, 0, 1, 1, 1, 0, 1], 80),
  (![2, 1, 0, 0, 0, 1, 1, 1], 80),
  (![2, 1, 1, 1, 0, 0, 0, 1], 80),
  (![0, 0, 2, 1, 0, 1, 1, 1], 72),
  (![0, 1, 0, 0, 2, 1, 1, 1], 72),
  (![0, 1, 0, 1, 1, 0, 2, 1], 72),
  (![1, 0, 0, 1, 0, 1, 0, 1], 52),
  (![1, 1, 0, 0, 0, 1, 0, 1], 52),
  (![1, 1, 0, 1, 0, 0, 0, 1], 52),
  (![0, 0, 2, 1, 1, 1, 0, 1], 72),
  (![0, 1, 1, 0, 2, 1, 0, 1], 72),
  (![0, 1, 1, 1, 0, 0, 2, 1], 72),
  (![3, 1, 0, 1, 0, 1, 1, 1], 108),
  (![1, 0, 0, 0, 1, 2, 1, 1], 78),
  (![1, 0, 1, 0, 0, 2, 1, 1], 78),
  (![1, 0, 0, 2, 1, 0, 1, 1], 78),
  (![1, 0, 1, 2, 1, 0, 0, 1], 78),
  (![1, 2, 1, 0, 0, 0, 1, 1], 78),
  (![1, 2, 1, 0, 1, 0, 0, 1], 78),
  (![3, 1, 1, 1, 0, 1, 0, 1], 108),
  (![3, 1, 0, 1, 1, 1, 0, 1], 108),
  (![0, 0, 1, 0, 1, 1, 1, 2], 70),
  (![0, 0, 1, 1, 1, 0, 1, 2], 70),
  (![0, 1, 1, 0, 1, 0, 1, 2], 70)
]

/-- Computable check that every ray `(lam, thresh)` in `f7Rays79` satisfies `thresh ≤ rayLowerBound`. -/
def raysSoundOK (rays : List ((Fin 8 → ℕ) × ℤ)) : Bool :=
  rays.all fun r => decide (r.2 ≤ rayLowerBound f7BetaZ f7PinBit r.1)

/-- Computable check that a word mask `m` is certified by at least one ray in `rays`. -/
def wordFiredBy (rays : List ((Fin 8 → ℕ) × ℤ)) (m : ℕ) : Bool :=
  rays.any fun r => decide (∑ c : Fin 8, (r.1 c : ℤ) * (weightedHamming f7AlphaZ (maskToWord m) (f7PinL c) - 1) < r.2)

/-- **All 79 F7 Farkas rays are kernel-checked sound (`thresh ≤ rayLowerBound`).** -/
theorem f7Rays79_sound : raysSoundOK f7Rays79 = true := by decide +kernel

/-- **Soundness of `wordFiredBy f7Rays79`:** Any word `m` accepted by `wordFiredBy f7Rays79` has
`vertexParity = 0` in every scale-1 full-cube F7 certificate. -/
theorem f7_parity_zero_of_fired (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) (m : ℕ)
    (hf : wordFiredBy f7Rays79 m = true) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord m) = 0 := by
  have hs := f7Rays79_sound
  simp only [raysSoundOK, List.all_eq_true, decide_eq_true_eq] at hs
  simp only [wordFiredBy, List.any_eq_true, decide_eq_true_eq] at hf
  obtain ⟨r, hr_mem, hr_fire⟩ := hf
  exact f7_ray_forces_parity_zero C r.1 r.2 (hs r hr_mem) (maskToWord m) hr_fire

/-! ## 3. Kernel-Checked Positive & Negative Controls -/

/-- Positive control 1: external non-pin-box word `1035` is unconditionally forced `π = 0`. -/
theorem f7_control_ext1035_forced (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord 1035) = 0 :=
  f7_parity_zero_of_fired C 1035 (by decide +kernel)

/-- Positive control 2 (Safeguard 2 tail class): tail word `3086` (`106 < 108` under `[3,1,0,1,0,1,1,1]`)
is unconditionally forced `π = 0`. -/
theorem f7_control_tail3086_forced (C : Cert F7.L F7.R F7.alpha F7.beta F7.Full 1) :
    vertexParity f7AlphaZ (certToInt C) (maskToWord 3086) = 0 :=
  f7_parity_zero_of_fired C 3086 (by decide +kernel)

/-- Negative control: pin-box boundary word `65537` (which admits an exact `π = 1` integer witness)
fires `0 / 79` rays. -/
theorem f7_control_neg65537_safe : wordFiredBy f7Rays79 65537 = false := by decide +kernel

end Emergence.F7ShrunkBall
