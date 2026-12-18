module

public import Emergence.IshikawaRepair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global Parity, Slack, and Integer-Compatibility Identities on Weighted Hypercubes

This module formalizes the exact parity–slack–overshoot laws governing integer `ℓ₁` contraction
maps `f : (Fin L → Bool) → J → ℤ` on weighted hypercubes `({0,1}^L, d_α)` at scale `1`:

* `l1Dist_mod_two`: For any `u, v : J → ℤ`, `l1Dist u v % 2 = (coordSum u - coordSum v) % 2`.
* `edge_l1Dist_parity`: Defining vertex parity
  `vertexParity α f z = (coordSum (f z) - wordWeight α z) % 2 ∈ {0, 1}`, every hypercube edge
  `(z, flipBit z l)` satisfies
  `(l1Dist (f z) (f (flipBit z l)) - α l) % 2 = (vertexParity α f z - vertexParity α f (flipBit z l)) % 2`.
* `tight_edge_preserves_parity`: Every tight scale-1 edge (`l1Dist = α l`) forces identical
  endpoint parities `vertexParity α f z = vertexParity α f (flipBit z l)`.
* `same_parity_excess_even`: Whenever endpoints share parity, edge contraction excess
  `edgeExcess (α l) (f z) (f (flipBit z l))` is even (ruling out odd overshoots such as `ov = 1`).
* `unit_edge_tight_of_same_parity`: Any valid unit-weight edge (`α l = 1`, `l1Dist ≤ 1`) between
  equal-parity vertices is forced to be tight (`l1Dist = 1`, zero slack).
* `odd_slack_forces_parity_flip`: Any edge with odd slack `(α l - l1Dist) % 2 = 1` must bridge
  opposite-parity endpoints `vertexParity α f z ≠ vertexParity α f (flipBit z l)`.
* `even_shift_preserves_parity`: Any integer shift `f z ↦ intShift (f z) δ (t z)` along an
  even-sum direction `Even (coordSum δ)` (including all 2-coordinate shifts `±e_r₁ ± e_r₂`)
  leaves `vertexParity α · z` invariant at every vertex.
* `pin_parity_zero_of_origin_tight`: Any vertex tight to the all-zero origin
  (`l1Dist (f z) 0 = wordWeight α z`, even for signed coordinates) has `vertexParity α f z = 0`.
-/

@[expose] public section

namespace Emergence.ParityStructure

open Finset
open Emergence.IshikawaRepair

/-! ### Core Definitions -/

/-- Coordinate sum `∑ j, u j` of an integer output vector. -/
def coordSum {J : Type} [Fintype J] (u : J → ℤ) : ℤ :=
  ∑ j : J, u j

/-- Weighted coordinate sum `∑_{l : z l = true} α l` (equals `d_α(z, 0)` when `α ≥ 0`). -/
def wordWeight {L : ℕ} (α : Fin L → ℤ) (z : Fin L → Bool) : ℤ :=
  ∑ l : Fin L, if z l then α l else 0

/-- Flip bit `l` of a Boolean hypercube word `z : Fin L → Bool`. -/
def flipBit {L : ℕ} (z : Fin L → Bool) (l : Fin L) : Fin L → Bool :=
  fun i => if i = l then !z l else z i

/-- Global vertex parity `π(z) = (∑_j f(z)_j - d_α(z, 0)) mod 2 ∈ {0, 1}`. -/
def vertexParity {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool) : ℤ :=
  (coordSum (f z) - wordWeight α z) % 2

/-! ### Auxiliary Parity Lemmas -/

private lemma abs_sub_self_even (x : ℤ) : Even (|x| - x) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, sub_self]
    exact ⟨0, by ring⟩
  · rw [abs_of_neg (by omega)]
    exact ⟨-x, by ring⟩

private lemma even_sum_finset {ι : Type} (s : Finset ι) (g : ι → ℤ)
    (hg : ∀ i ∈ s, Even (g i)) : Even (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    exact ⟨k1 + k2, by linarith⟩

private lemma mod_two_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) : a % 2 = b % 2 := by
  rcases h with ⟨k, hk⟩
  omega

private lemma wordWeight_sub_flipBit {L : ℕ} (α : Fin L → ℤ) (z : Fin L → Bool) (l : Fin L) :
    wordWeight α z - wordWeight α (flipBit z l) = if z l then α l else -α l := by
  unfold wordWeight
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single l]
  · unfold flipBit
    cases hzl : z l <;> simp
  · intro i _ hil
    unfold flipBit
    simp [hil]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-! ### Main Theorems -/

/-- **L1–Sum Parity Congruence:** For all `u, v : J → ℤ`,
`l1Dist u v % 2 = (coordSum u - coordSum v) % 2`. -/
theorem l1Dist_mod_two {J : Type} [Fintype J] (u v : J → ℤ) :
    l1Dist u v % 2 = (coordSum u - coordSum v) % 2 := by
  apply mod_two_eq_of_even_sub
  unfold l1Dist coordSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact even_sum_finset Finset.univ _ (fun j _ => abs_sub_self_even (u j - v j))

/-- **Edge Parity–Weight Congruence:** Along every hypercube edge `(z, flipBit z l)`,
`(l1Dist (f z) (f (flipBit z l)) - α l) % 2 = (vertexParity α f z - vertexParity α f (flipBit z l)) % 2`. -/
theorem edge_l1Dist_parity {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool) (l : Fin L) :
    (l1Dist (f z) (f (flipBit z l)) - α l) % 2 =
      (vertexParity α f z - vertexParity α f (flipBit z l)) % 2 := by
  have hl1 := l1Dist_mod_two (f z) (f (flipBit z l))
  have hw := wordWeight_sub_flipBit α z l
  unfold vertexParity
  cases hzl : z l
  · rw [hzl] at hw
    simp only [Bool.false_eq_true, ↓reduceIte] at hw
    omega
  · rw [hzl] at hw
    simp only [↓reduceIte] at hw
    omega

/-- **Tight-Edge Parity Preservation:** Any tight scale-1 edge (`l1Dist = α l`) forces
identical endpoint parities `vertexParity α f z = vertexParity α f (flipBit z l)`. -/
theorem tight_edge_preserves_parity {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool) (l : Fin L)
    (htight : l1Dist (f z) (f (flipBit z l)) = α l) :
    vertexParity α f z = vertexParity α f (flipBit z l) := by
  have hpar := edge_l1Dist_parity α f z l
  rw [htight, sub_self] at hpar
  unfold vertexParity at hpar ⊢
  omega

/-- **Even Overshoot on Equal-Parity Edges:** Whenever `vertexParity α f z = vertexParity α f (flipBit z l)`,
the edge contraction excess `edgeExcess (α l) (f z) (f (flipBit z l))` is even. -/
theorem same_parity_excess_even {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool) (l : Fin L)
    (hpar : vertexParity α f z = vertexParity α f (flipBit z l)) :
    Even (edgeExcess (α l) (f z) (f (flipBit z l))) := by
  have hmod := edge_l1Dist_parity α f z l
  rw [hpar, sub_self] at hmod
  unfold edgeExcess
  by_cases hpos : 0 ≤ l1Dist (f z) (f (flipBit z l)) - α l
  · rw [max_eq_right hpos]
    exact ⟨(l1Dist (f z) (f (flipBit z l)) - α l) / 2, by omega⟩
  · rw [max_eq_left (by omega)]
    exact ⟨0, by ring⟩

/-- **Unit-Weight Edge Rigidity on Constant-Parity Sheets:** Any valid unit-weight edge (`α l = 1`,
`l1Dist ≤ 1`) between equal-parity vertices is forced to be tight (`l1Dist = 1`, zero slack). -/
theorem unit_edge_tight_of_same_parity {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool) (l : Fin L)
    (hα : α l = 1)
    (hvalid : l1Dist (f z) (f (flipBit z l)) ≤ 1)
    (hpar : vertexParity α f z = vertexParity α f (flipBit z l)) :
    l1Dist (f z) (f (flipBit z l)) = 1 := by
  have hmod := edge_l1Dist_parity α f z l
  rw [hα, hpar, sub_self] at hmod
  have hnn : 0 ≤ l1Dist (f z) (f (flipBit z l)) := by
    unfold l1Dist
    exact Finset.sum_nonneg fun j _ => abs_nonneg _
  omega

/-- **Odd-Slack Parity-Flip Law:** Any edge with odd slack `(α l - l1Dist) % 2 = 1`
(in particular, any non-tight unit-weight edge with `α l = 1` and `l1Dist = 0`) must connect
opposite-parity endpoints. -/
theorem odd_slack_forces_parity_flip {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool) (l : Fin L)
    (hodd : (α l - l1Dist (f z) (f (flipBit z l))) % 2 = 1) :
    vertexParity α f z ≠ vertexParity α f (flipBit z l) := by
  intro heq
  have hmod := edge_l1Dist_parity α f z l
  rw [heq, sub_self] at hmod
  omega

/-- **Even-Shift Parity Invariance:** Shifting every vertex by any integer multiple `t z` of an
even-sum direction `δ` (`Even (coordSum δ)`, covering all 2-coordinate shifts `±e_r₁ ± e_r₂`)
preserves `vertexParity` identically at every vertex. -/
theorem even_shift_preserves_parity {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ)
    (δ : J → ℤ) (hδ : Even (coordSum δ))
    (t : (Fin L → Bool) → ℤ) (z : Fin L → Bool) :
    vertexParity α (fun w => intShift (f w) δ (t w)) z = vertexParity α f z := by
  unfold vertexParity coordSum intShift
  have hsum : (∑ j : J, (f z j + t z * δ j)) = (∑ j : J, f z j) + t z * coordSum δ := by
    unfold coordSum
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rcases hδ with ⟨m, hm⟩
  have heq : (∑ j : J, f z j) + t z * coordSum δ - wordWeight α z =
      ((∑ j : J, f z j) - wordWeight α z) + 2 * (t z * m) := by
    rw [hm]; ring
  rw [heq]
  omega

/-- **Origin-Tight Pin Parity Zero:** Any vertex tight to the all-zero origin
(`l1Dist (f z) 0 = wordWeight α z`, with no sign restriction on `f z`) has `vertexParity α f z = 0`. -/
theorem pin_parity_zero_of_origin_tight {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (z : Fin L → Bool)
    (htight : l1Dist (f z) (fun _ => 0) = wordWeight α z) :
    vertexParity α f z = 0 := by
  have hl1 := l1Dist_mod_two (f z) (fun _ => 0)
  have hzero : coordSum (fun _ : J => (0 : ℤ)) = 0 := by
    unfold coordSum; simp
  rw [hzero, sub_zero, htight] at hl1
  unfold vertexParity
  omega

/-- Weighted Hamming distance between two Boolean words `w` and `p`. -/
def weightedHamming {L : ℕ} (α : Fin L → ℤ) (w p : Fin L → Bool) : ℤ :=
  ∑ l : Fin L, if w l ≠ p l then α l else 0

lemma weightedHamming_mod_two {L : ℕ} (α : Fin L → ℤ) (w p : Fin L → Bool) :
    weightedHamming α w p % 2 = (wordWeight α w - wordWeight α p) % 2 := by
  have hdiff : weightedHamming α w p - (wordWeight α w - wordWeight α p) =
      2 * ∑ l : Fin L, if (w l = false ∧ p l = true) then α l else 0 := by
    unfold weightedHamming wordWeight
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    cases w l <;> cases p l <;> simp; ring
  omega

/-- **Universal Pair-Slack Parity Law:** For any two Boolean words `w`, `p` with `vertexParity α f p = 0`,
the pairwise contraction slack `weightedHamming α w p - l1Dist (f w) (f p)` has the exact same
mod-2 parity as `vertexParity α f w`. -/
theorem pair_slack_parity {L : ℕ} {J : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ) (w p : Fin L → Bool)
    (hp : vertexParity α f p = 0) :
    (weightedHamming α w p - l1Dist (f w) (f p)) % 2 = vertexParity α f w := by
  have hwh := weightedHamming_mod_two α w p
  have hl1 := l1Dist_mod_two (f w) (f p)
  unfold vertexParity at hp ⊢
  omega

/-- **Shrunk-Ball Parity Forcing Theorem (Phase XIV):** Let `pin : P → (Fin L → Bool)` be any family
of reference words with `vertexParity α f (pin a) = 0`, and let `S : (J → ℤ) → Prop` be any side
condition satisfied by `f w` (such as box bounds `∀ j, 0 ≤ y j ∧ y j ≤ β j`). If `w` contracts
against every `pin a` (`l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a)`) and the shrunk-by-1
pin-ball intersection `{y : S y ∧ ∀ a, l1Dist y (f (pin a)) ≤ weightedHamming α w (pin a) - 1}` is
empty, then `vertexParity α f w = 0` unconditionally. -/
theorem shrunk_ball_forces_parity_zero {L : ℕ} {J P : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ)
    (pin : P → (Fin L → Bool)) (S : (J → ℤ) → Prop) (w : Fin L → Bool)
    (hpin : ∀ a : P, vertexParity α f (pin a) = 0)
    (hS : S (f w))
    (hcon : ∀ a : P, l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a))
    (hempty : ¬ ∃ y : J → ℤ, S y ∧ ∀ a : P, l1Dist y (f (pin a)) ≤ weightedHamming α w (pin a) - 1) :
    vertexParity α f w = 0 := by
  by_contra hne
  have hpar1 : vertexParity α f w = 1 := by
    unfold vertexParity at hne ⊢
    omega
  apply hempty
  refine ⟨f w, hS, fun a => ?_⟩
  have hmod := pair_slack_parity α f w (pin a) (hpin a)
  rw [hpar1] at hmod
  have hle := hcon a
  omega

/-- **Coupled Two-Word Parity Propagation Theorem (Phase XVI):** Let `u` be any word already known
to satisfy `vertexParity α f u = 0`, and let `pin : P → (Fin L → Bool)` have `vertexParity α f (pin a) = 0`.
If `f w` and `f u` both satisfy side condition `S`, contract against every `pin a`, and contract
against each other (`l1Dist (f w) (f u) ≤ weightedHamming α w u`), and the coupled region
`{(yw, yu) : S yw ∧ S yu ∧ ∀ a, d₁(yw, f(p_a)) ≤ d_α(w, p_a) - 1 ∧ ∀ a, d₁(yu, f(p_a)) ≤ d_α(u, p_a) ∧ d₁(yw, yu) ≤ d_α(w, u) - 1}`
is empty, then `vertexParity α f w = 0` unconditionally. -/
theorem coupled_pair_forces_parity_zero {L : ℕ} {J P : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ)
    (pin : P → (Fin L → Bool)) (S : (J → ℤ) → Prop) (w u : Fin L → Bool)
    (hpin : ∀ a : P, vertexParity α f (pin a) = 0)
    (hu : vertexParity α f u = 0)
    (hSw : S (f w)) (hSu : S (f u))
    (hconw : ∀ a : P, l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a))
    (hconu : ∀ a : P, l1Dist (f u) (f (pin a)) ≤ weightedHamming α u (pin a))
    (hconwu : l1Dist (f w) (f u) ≤ weightedHamming α w u)
    (hempty : ¬ ∃ yw yu : J → ℤ, S yw ∧ S yu ∧
      (∀ a : P, l1Dist yw (f (pin a)) ≤ weightedHamming α w (pin a) - 1) ∧
      (∀ a : P, l1Dist yu (f (pin a)) ≤ weightedHamming α u (pin a)) ∧
      l1Dist yw yu ≤ weightedHamming α w u - 1) :
    vertexParity α f w = 0 := by
  by_contra hne
  have hpar1 : vertexParity α f w = 1 := by
    unfold vertexParity at hne ⊢
    omega
  apply hempty
  refine ⟨f w, f u, hSw, hSu, fun a => ?_, hconu, ?_⟩
  · have hmod := pair_slack_parity α f w (pin a) (hpin a)
    rw [hpar1] at hmod
    have hle := hconw a
    omega
  · have hmod := pair_slack_parity α f w u hu
    rw [hpar1] at hmod
    omega

/-- **Coupled Three-Word Parity Propagation Theorem (Phase XVII):** Let `u₁, u₂` be two words
already known to satisfy `vertexParity α f u₁ = 0` and `vertexParity α f u₂ = 0`. If `f w, f u₁, f u₂`
satisfy `S`, contract against every `pin a`, and satisfy pairwise contractions, and no triple
`(yw, y₁, y₂)` in `S³` satisfies shrunk pin-balls on `w`, unshrunk pin-balls on `u₁, u₂`, shrunk
edges `(w, u₁), (w, u₂)`, and unshrunk edge `(u₁, u₂)`, then `vertexParity α f w = 0` unconditionally. -/
theorem coupled_triple_forces_parity_zero {L : ℕ} {J P : Type} [Fintype J]
    (α : Fin L → ℤ) (f : (Fin L → Bool) → J → ℤ)
    (pin : P → (Fin L → Bool)) (S : (J → ℤ) → Prop) (w u₁ u₂ : Fin L → Bool)
    (hpin : ∀ a : P, vertexParity α f (pin a) = 0)
    (hu₁ : vertexParity α f u₁ = 0) (hu₂ : vertexParity α f u₂ = 0)
    (hSw : S (f w)) (hS₁ : S (f u₁)) (hS₂ : S (f u₂))
    (hconw : ∀ a : P, l1Dist (f w) (f (pin a)) ≤ weightedHamming α w (pin a))
    (hcon₁ : ∀ a : P, l1Dist (f u₁) (f (pin a)) ≤ weightedHamming α u₁ (pin a))
    (hcon₂ : ∀ a : P, l1Dist (f u₂) (f (pin a)) ≤ weightedHamming α u₂ (pin a))
    (hconw₁ : l1Dist (f w) (f u₁) ≤ weightedHamming α w u₁)
    (hconw₂ : l1Dist (f w) (f u₂) ≤ weightedHamming α w u₂)
    (hcon₁₂ : l1Dist (f u₁) (f u₂) ≤ weightedHamming α u₁ u₂)
    (hempty : ¬ ∃ yw y₁ y₂ : J → ℤ, S yw ∧ S y₁ ∧ S y₂ ∧
      (∀ a : P, l1Dist yw (f (pin a)) ≤ weightedHamming α w (pin a) - 1) ∧
      (∀ a : P, l1Dist y₁ (f (pin a)) ≤ weightedHamming α u₁ (pin a)) ∧
      (∀ a : P, l1Dist y₂ (f (pin a)) ≤ weightedHamming α u₂ (pin a)) ∧
      l1Dist yw y₁ ≤ weightedHamming α w u₁ - 1 ∧
      l1Dist yw y₂ ≤ weightedHamming α w u₂ - 1 ∧
      l1Dist y₁ y₂ ≤ weightedHamming α u₁ u₂) :
    vertexParity α f w = 0 := by
  by_contra hne
  have hpar1 : vertexParity α f w = 1 := by
    unfold vertexParity at hne ⊢
    omega
  apply hempty
  refine ⟨f w, f u₁, f u₂, hSw, hS₁, hS₂, fun a => ?_, hcon₁, hcon₂, ?_, ?_, hcon₁₂⟩
  · have hmod := pair_slack_parity α f w (pin a) (hpin a)
    rw [hpar1] at hmod
    have hle := hconw a
    omega
  · have hmod := pair_slack_parity α f w u₁ hu₁
    rw [hpar1] at hmod
    omega
  · have hmod := pair_slack_parity α f w u₂ hu₂
    rw [hpar1] at hmod
    omega

/-! ## Phase XVII: Pin-Sign Orientation & Coordinate-Equality Elimination on Tight Unit Edges -/

private lemma corner_l1Dist_diff {J : Type} [Fintype J]
    (β y y' : J → ℤ) (bit : J → Bool)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ β j) (hy' : ∀ j, 0 ≤ y' j ∧ y' j ≤ β j) :
    l1Dist y' (fun j => if bit j then β j else 0) -
      l1Dist y (fun j => if bit j then β j else 0) =
      ∑ j : J, (if bit j then (-1 : ℤ) else 1) * (y' j - y j) := by
  unfold l1Dist
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := hy j
  have h2 := hy' j
  cases hbit : bit j
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte, sub_zero, one_mul]
    rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  · simp only [hbit, ↓reduceIte, neg_mul, one_mul]
    rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
    ring

/-- **Pin-Sign Monotonicity on Tight Unit Edges (Phase XVII Obj 1):** Let `y, y' ∈ [0, β]` satisfy
`l1Dist y' y = 1` (e.g., any forced-tight `α = 1` edge on a constant-parity sheet) and let `p` be a
corner pin with `l1Dist y' p - l1Dist y p = s` where `s ∈ {1, -1}`. Then every coordinate `j` moves
monotonically with sign `s * (if bit j then -1 else 1)`, i.e.
`0 ≤ s * (if bit j then -1 else 1) * (y' j - y j)` for all `j`, and the sum equals `1`. -/
theorem pin_sign_forces_monotone {J : Type} [Fintype J]
    (β y y' : J → ℤ) (bit : J → Bool) (s : ℤ)
    (hs : s = 1 ∨ s = -1)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ β j) (hy' : ∀ j, 0 ≤ y' j ∧ y' j ≤ β j)
    (hunit : l1Dist y' y = 1)
    (hdiff : l1Dist y' (fun j => if bit j then β j else 0) -
      l1Dist y (fun j => if bit j then β j else 0) = s) :
    (∀ j : J, 0 ≤ s * (if bit j then (-1 : ℤ) else 1) * (y' j - y j)) ∧
    (∑ j : J, s * (if bit j then (-1 : ℤ) else 1) * (y' j - y j)) = 1 := by
  have hcd := corner_l1Dist_diff β y y' bit hy hy'
  rw [hdiff] at hcd
  have hsum_eq : ∑ j : J, s * (if bit j then (-1 : ℤ) else 1) * (y' j - y j) = 1 := by
    have hmul : ∑ j : J, s * (if bit j then (-1 : ℤ) else 1) * (y' j - y j) =
        s * ∑ j : J, (if bit j then (-1 : ℤ) else 1) * (y' j - y j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, ← hcd]
    rcases hs with rfl | rfl <;> norm_num
  refine ⟨fun j => ?_, hsum_eq⟩
  have hle_abs : ∀ k : J, s * (if bit k then (-1 : ℤ) else 1) * (y' k - y k) ≤ |y' k - y k| := by
    intro k
    have h1 := le_abs_self (y' k - y k)
    have h2 := neg_le_abs (y' k - y k)
    rcases hs with rfl | rfl <;> cases hbk : bit k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hsum_abs : ∑ k : J, |y' k - y k| = 1 := hunit
  have hzero : ∑ k : J, (|y' k - y k| - s * (if bit k then (-1 : ℤ) else 1) * (y' k - y k)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_abs, hsum_eq, sub_self]
  have hterm_nn : ∀ k ∈ (Finset.univ : Finset J),
      0 ≤ |y' k - y k| - s * (if bit k then (-1 : ℤ) else 1) * (y' k - y k) := fun k _ => by
    have := hle_abs k; omega
  have hterm_eq : |y' j - y j| - s * (if bit j then (-1 : ℤ) else 1) * (y' j - y j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero j (Finset.mem_univ j)
  have habs_nn : 0 ≤ |y' j - y j| := abs_nonneg _
  omega

/-- **Two-Pin Coordinate Equalization (Phase XVII Obj 1):** Whenever a tight unit edge `l1Dist y' y = 1`
has two forced corner-pin distance signs `s₁, s₂ ∈ {1, -1}`, every coordinate `j` on which the two
induced orientation signs disagree is unconditionally equalized: `y' j = y j`. -/
theorem two_pin_signs_force_coord_eq {J : Type} [Fintype J]
    (β y y' : J → ℤ) (bit₁ bit₂ : J → Bool) (s₁ s₂ : ℤ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hy : ∀ j, 0 ≤ y j ∧ y j ≤ β j) (hy' : ∀ j, 0 ≤ y' j ∧ y' j ≤ β j)
    (hunit : l1Dist y' y = 1)
    (hd₁ : l1Dist y' (fun j => if bit₁ j then β j else 0) -
      l1Dist y (fun j => if bit₁ j then β j else 0) = s₁)
    (hd₂ : l1Dist y' (fun j => if bit₂ j then β j else 0) -
      l1Dist y (fun j => if bit₂ j then β j else 0) = s₂)
    (j : J)
    (hdisagree : s₁ * (if bit₁ j then (-1 : ℤ) else 1) ≠ s₂ * (if bit₂ j then (-1 : ℤ) else 1)) :
    y' j = y j := by
  have hm₁ := (pin_sign_forces_monotone β y y' bit₁ s₁ hs₁ hy hy' hunit hd₁).1 j
  have hm₂ := (pin_sign_forces_monotone β y y' bit₂ s₂ hs₂ hy hy' hunit hd₂).1 j
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    cases hb₁ : bit₁ j <;> cases hb₂ : bit₂ j <;>
    simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at hm₁ hm₂ hdisagree <;> omega

end Emergence.ParityStructure
