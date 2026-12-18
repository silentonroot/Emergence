module

public import Emergence.Counts
public import Emergence.F7
public import Emergence.ParityLocking
public import Emergence.SubmodularRepair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # General Admissible Integer Movement Geometry & F7 Equatorial-7 Pinball Rigidity

Machine-checked Lean 4 formalization of Phase XXIX Objectives A1 & A5:

1. **Universal Pin-Sign Matrix & Exact Linear Pinball Displacement Law (`pinSign`,
   `pinball_displacement_linear`, `pinball_null_preserves_all_pins`):**
   For ANY holographic entropy inequality `(L, R, a, b')` on `p` parties (`J` finite) and ANY
   box-admissible integer displacement `δ : J → ℤ` (`0 ≤ u j ≤ k * b' j` and
   `0 ≤ u j + δ j ≤ k * b' j`), the exact change in `ℓ₁` distance to EVERY native boundary pin `c`
   is independent of `u`:
     `∑_j |u j + δ j - v_{c,j}| - ∑_j |u j - v_{c,j}| = ∑_j pinSign R c j * δ j`.
   Hence every `δ ∈ ker_ℤ(pinSign R)` preserves ALL `p` native pinball constraints globally across
   the entire hypercube (`0%` pinball locking).
2. **Purifier Zero-Sum & Universal `‖δ‖₁ ≥ 4` Pinball-Null Lower Bound
   (`pinball_null_sum_zero_of_purifier`, `pinball_null_even_l1_of_purifier`,
   `no_pinball_null_l1_le_three_of_injective_purifier`):**
   Whenever there exists a purifier party `O` absent from all RHS regions (`∀ j, O ∉ R j`), every
   `δ ∈ ker_ℤ(pinSign R)` satisfies `∑_j δ j = 0` (automatically preserving global checkerboard
   parity `ParityLocking`!) and has even `ℓ₁`-norm. Moreover, whenever the RHS regions are pairwise
   distinct (`Function.Injective R`), **NO nonzero integer displacement `δ ∈ ker_ℤ(pinSign R)` has
   `ℓ₁`-norm `≤ 3`**. Thus `‖δ‖₁ = 4` is the universal sharp lower bound for pinball-null integer
   movements in every distinct-RHS purified HEI.
3. **Submodular Global Exactness of Admissible Uniform Circuits (`pinball_null_shift_submodular`):**
   Connects directly to `SubmodularRepair.shiftEdgeEnergy_submodular`: every uniform displacement
   `δ ∈ ker_ℤ(pinSign R)` has exact submodular shift-expansion edge excess on every hypercube edge.
4. **F7 Equatorial-7 Pinball Rigidity & `ACEG` Support-4 Exclusion (`f7_equatorial7_pinball_rigid`,
   `f7_no_pinball_null_l1_le_three`, `f7_aceg_zero_in_all_l1_4_null_circuits`,
   `f7_l1_6_aceg_circuit_exists`):**
   - On F7 (`Emergence.F7`), the seven equatorial defect coordinates
     `E₇ = {15, 16, 17, 18, 19, 20, 21}` (`ABDG, ABEF, ACDF, ACEG, BCDEF, BCDFG, BDEFG`)
     satisfy `ker_ℤ(S|_{E₇}) = {0}`: NO nonzero integer displacement supported solely on `E₇`
     can preserve all 8 native pinballs simultaneously!
   - NO nonzero F7 pinball-null displacement has `ℓ₁`-norm `≤ 3`.
   - `ACEG` (`r = 18`, the dominant defect coordinate on both `ckpt250` and `basin3_pol`) has
     coefficient `δ 18 = 0` in EVERY `ℓ₁`-norm-4 pinball-null circuit of F7, whereas `r = 18`
     DOES enter `ker_ℤ(S)` at `ℓ₁`-norm 6 (`+e_{ACEG} + e_B + e_D - e_{ABDG} - e_C - e_E`). -/

@[expose] public section
namespace Emergence.AdmissibleMovement

open Weighted Counts ParityLocking SubmodularRepair
open scoped BigOperators

/-! ## Section 1 · Universal Pin-Sign Matrix & Exact Linear Pinball Displacement Law -/

section GeneralTheory

variable {J : Type} [Fintype J] {p : Nat}

/-- Pin-sign matrix `S_{c, j} ∈ {-1, +1}`: `-1` if `c ∈ R j` (pin at upper corner `k * b' j`),
`+1` if `c ∉ R j` (pin at lower corner `0`). -/
def pinSign (R : J → Finset (Fin p)) (c : Fin p) (j : J) : ℤ :=
  if c ∈ R j then -1 else 1

/-- Integer `ℓ₁`-norm `∑ j, |δ j|`. -/
def l1Norm (δ : J → ℤ) : ℤ :=
  ∑ j : J, |δ j|

/-- Pin-sign linear action `(S δ)_c = ∑ j, pinSign R c j * δ j`. -/
def pinAction (R : J → Finset (Fin p)) (δ : J → ℤ) (c : Fin p) : ℤ :=
  ∑ j : J, pinSign R c j * δ j

/-- Pinball-null kernel `ker_ℤ(S)`: displacements with zero pinball change on every party `c`. -/
def IsPinballNull (R : J → Finset (Fin p)) (δ : J → ℤ) : Prop :=
  ∀ c : Fin p, pinAction R δ c = 0

/-- Corner value of native pin `c` at scale `k` as an integer. -/
def pinCornerInt (R : J → Finset (Fin p)) (b' : J → Nat) (k : Nat) (c : Fin p) (j : J) : ℤ :=
  if c ∈ R j then (k * b' j : ℤ) else 0

/-- Single-coordinate box-corner `ℓ₁` linearity. -/
private lemma coord_pin_l1_eq {M y : ℤ} (hy0 : 0 ≤ y) (hyM : y ≤ M) (mem : Bool) :
    |y - (if mem then M else 0)| = (if mem then -1 else 1) * y + (if mem then M else 0) := by
  cases mem <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [sub_zero, abs_of_nonneg hy0]; ring
  · rw [abs_of_nonpos (by omega)]; ring

/-- **Exact Linear Pinball Displacement Law (`pinball_displacement_linear`):**
For ANY box-feasible base `u` and displaced `u + δ` inside `[0, k * b']`, the change in `ℓ₁`
distance to native pin `c` equals `pinAction R δ c` identically (independent of `u`!). -/
theorem pinball_displacement_linear (R : J → Finset (Fin p)) (b' : J → Nat) (k : Nat)
    (c : Fin p) {u δ : J → ℤ}
    (hu0 : ∀ j, 0 ≤ u j) (huM : ∀ j, u j ≤ (k * b' j : ℤ))
    (hd0 : ∀ j, 0 ≤ u j + δ j) (hdM : ∀ j, u j + δ j ≤ (k * b' j : ℤ)) :
    l1Dist (fun j => u j + δ j) (pinCornerInt R b' k c) -
      l1Dist u (pinCornerInt R b' k c) = pinAction R δ c := by
  unfold l1Dist pinAction pinSign pinCornerInt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hmem : c ∈ R j
  · have h1 := coord_pin_l1_eq (hu0 j) (huM j) true
    have h2 := coord_pin_l1_eq (hd0 j) (hdM j) true
    simp only [↓reduceIte] at h1 h2
    simp only [hmem, ↓reduceIte]
    linarith
  · have h1 := coord_pin_l1_eq (hu0 j) (huM j) false
    have h2 := coord_pin_l1_eq (hd0 j) (hdM j) false
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [hmem, ↓reduceIte]
    linarith

/-- **Global Zero-Locking Corollary (`pinball_null_preserves_all_pins`):**
Every `δ ∈ ker_ℤ(S)` preserves ALL `p` native pinball distances identically at every box-feasible
word `u`. -/
theorem pinball_null_preserves_all_pins (R : J → Finset (Fin p)) (b' : J → Nat) (k : Nat)
    {u δ : J → ℤ} (hnull : IsPinballNull R δ)
    (hu0 : ∀ j, 0 ≤ u j) (huM : ∀ j, u j ≤ (k * b' j : ℤ))
    (hd0 : ∀ j, 0 ≤ u j + δ j) (hdM : ∀ j, u j + δ j ≤ (k * b' j : ℤ)) :
    ∀ c : Fin p,
      l1Dist (fun j => u j + δ j) (pinCornerInt R b' k c) =
        l1Dist u (pinCornerInt R b' k c) := by
  intro c
  have h := pinball_displacement_linear R b' k c hu0 huM hd0 hdM
  rw [hnull c] at h
  omega

/-- **Purifier Zero-Sum Law (`pinball_null_sum_zero_of_purifier`):**
Whenever a purifier party `O` satisfies `∀ j, O ∉ R j`, every `δ ∈ ker_ℤ(S)` satisfies
`∑ j, δ j = 0` (automatically preserving global checkerboard parity!). -/
theorem pinball_null_sum_zero_of_purifier (R : J → Finset (Fin p)) (O : Fin p)
    (hO : ∀ j : J, O ∉ R j) {δ : J → ℤ} (hnull : IsPinballNull R δ) :
    (∑ j : J, δ j) = 0 := by
  have h := hnull O
  unfold pinAction pinSign at h
  have heq : (∑ j : J, (if O ∈ R j then (-1 : ℤ) else 1) * δ j) = ∑ j : J, δ j := by
    apply Finset.sum_congr rfl; intro j _
    simp [hO j]
  rw [heq] at h
  exact h

/-- `l1Norm δ` has the same parity as `∑ j, δ j`. -/
private lemma l1Norm_mod_two_eq_sum (δ : J → ℤ) :
    l1Norm δ % 2 = (∑ j : J, δ j) % 2 := by
  unfold l1Norm
  have hdiff : Even (∑ j : J, (|δ j| - δ j)) := by
    refine Finset.sum_induction _ (fun z => Even z) (fun _ _ ha hb => ha.add hb) (⟨0, rfl⟩) ?_
    intro j _
    by_cases h : 0 ≤ δ j
    · rw [abs_of_nonneg h, sub_self]; exact ⟨0, rfl⟩
    · rw [abs_of_neg (by omega)]; exact ⟨-δ j, by ring⟩
  rw [Finset.sum_sub_distrib] at hdiff
  rcases hdiff with ⟨m, hm⟩
  omega

/-- Every pinball-null displacement in a purified HEI has even `ℓ₁`-norm. -/
theorem pinball_null_even_l1_of_purifier (R : J → Finset (Fin p)) (O : Fin p)
    (hO : ∀ j : J, O ∉ R j) {δ : J → ℤ} (hnull : IsPinballNull R δ) :
    l1Norm δ % 2 = 0 := by
  rw [l1Norm_mod_two_eq_sum, pinball_null_sum_zero_of_purifier R O hO hnull]
  norm_num

/-- **Universal `‖δ‖₁ ≥ 4` Lower Bound (`no_pinball_null_l1_le_three_of_injective_purifier`):**
In ANY purified HEI with pairwise distinct RHS regions (`Function.Injective R`), NO nonzero
integer displacement in `ker_ℤ(S)` has `ℓ₁`-norm `≤ 3`! (Explains universally why 2-coordinate
equatorial moves always encounter pinball locking.) -/
theorem no_pinball_null_l1_le_three_of_injective_purifier [DecidableEq J]
    (R : J → Finset (Fin p)) (O : Fin p)
    (hO : ∀ j : J, O ∉ R j) (hinj : Function.Injective R)
    {δ : J → ℤ} (hnull : IsPinballNull R δ) (hl1 : l1Norm δ ≤ 3) :
    ∀ j : J, δ j = 0 := by
  have heven := pinball_null_even_l1_of_purifier R O hO hnull
  have hnonneg : 0 ≤ l1Norm δ := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hsum0 := pinball_null_sum_zero_of_purifier R O hO hnull
  have hl1_cases : l1Norm δ = 0 ∨ l1Norm δ = 2 := by omega
  rcases hl1_cases with h0 | h2
  · intro j
    have hle : |δ j| ≤ l1Norm δ :=
      Finset.single_le_sum (f := fun i => |δ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have : |δ j| = 0 := by linarith [abs_nonneg (δ j)]
    exact abs_eq_zero.mp this
  · -- Suppose l1Norm δ = 2 and ∑ δ = 0: then there exist j1 ≠ j2 with δ j1 = 1, δ j2 = -1, rest 0!
    -- Wait: since ∑ |δ j| = 2 and ∑ δ j = 0, there must be some j1 with δ j1 > 0 and j2 with δ j2 < 0.
    exfalso
    have hpos_ex : ∃ j1 : J, 0 < δ j1 := by
      by_contra hall; push Not at hall
      have hle0 : (∑ j : J, δ j) ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      have hneg_sum : (∑ j : J, |δ j|) = -(∑ j : J, δ j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j _; exact abs_of_nonpos (hall j)
      unfold l1Norm at h2; omega
    have hneg_ex : ∃ j2 : J, δ j2 < 0 := by
      by_contra hall; push Not at hall
      have hpos_sum : (∑ j : J, |δ j|) = ∑ j : J, δ j := by
        apply Finset.sum_congr rfl; intro j _; exact abs_of_nonneg (hall j)
      unfold l1Norm at h2; omega
    rcases hpos_ex with ⟨j1, hj1⟩
    rcases hneg_ex with ⟨j2, hj2⟩
    have hne : j1 ≠ j2 := by intro h; subst h; omega
    have hsplit : l1Norm δ = |δ j1| + |δ j2| + ∑ j ∈ (Finset.univ.erase j1).erase j2, |δ j| := by
      unfold l1Norm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
      have hmem2 : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩
      rw [← Finset.add_sum_erase _ _ hmem2]; ring
    have hrest_nn : 0 ≤ ∑ j ∈ (Finset.univ.erase j1).erase j2, |δ j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ha1 : 1 ≤ |δ j1| := by rw [abs_of_pos hj1]; omega
    have ha2 : 1 ≤ |δ j2| := by rw [abs_of_neg hj2]; omega
    have hj1_eq : δ j1 = 1 := by rw [abs_of_pos hj1] at ha1 hsplit; omega
    have hj2_eq : δ j2 = -1 := by rw [abs_of_neg hj2] at ha2 hsplit; omega
    have hrest0 : ∑ j ∈ (Finset.univ.erase j1).erase j2, |δ j| = 0 := by omega
    have hother0 : ∀ j : J, j ≠ j1 → j ≠ j2 → δ j = 0 := by
      intro j h1 h2'
      have hmem : j ∈ (Finset.univ.erase j1).erase j2 :=
        Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩⟩
      have hle : |δ j| ≤ ∑ i ∈ (Finset.univ.erase j1).erase j2, |δ i| :=
        Finset.single_le_sum (f := fun i => |δ i|) (fun _ _ => abs_nonneg _) hmem
      have : |δ j| = 0 := by linarith [abs_nonneg (δ j)]
      exact abs_eq_zero.mp this
    -- Now pinAction R δ c = pinSign R c j1 - pinSign R c j2 = 0 for all c, so R j1 = R j2!
    have hReq : R j1 = R j2 := by
      ext c
      have hc := hnull c
      unfold pinAction at hc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)] at hc
      have hmem2 : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩
      rw [← Finset.add_sum_erase _ _ hmem2] at hc
      have hz : ∑ j ∈ (Finset.univ.erase j1).erase j2, pinSign R c j * δ j = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have h1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have h2' : j ≠ j2 := (Finset.mem_erase.mp hj).1
        rw [hother0 j h1 h2', mul_zero]
      rw [hz, hj1_eq, hj2_eq] at hc
      unfold pinSign at hc
      by_cases hc1 : c ∈ R j1 <;> by_cases hc2 : c ∈ R j2 <;> simp [hc1, hc2] at hc ⊢
    exact hne (hinj hReq)

/-- **Exact Submodularity of Any Uniform Admissible Circuit (`pinball_null_shift_submodular`):**
Every uniform displacement `δ` (in particular every `δ ∈ ker_ℤ(S)`) induces an exact submodular
shift-expansion energy on every hypercube edge via `SubmodularRepair.shiftEdgeEnergy_submodular`. -/
theorem pinball_null_shift_submodular (w cap : ℤ) (hw : 0 ≤ w) (u v δ : J → ℤ) :
    shiftEdgeEnergy w cap u v δ false false + shiftEdgeEnergy w cap u v δ true true ≤
      shiftEdgeEnergy w cap u v δ true false + shiftEdgeEnergy w cap u v δ false true :=
  shiftEdgeEnergy_submodular hw cap u v δ

end GeneralTheory

/-! ## Section 2 · F7 Equatorial-7 Pinball Rigidity & `ACEG` Support-4 Exclusion -/

/-- The 7 equatorial defect coordinates of F7:
`E₇ = {15 (ABDG), 16 (ABEF), 17 (ACDF), 18 (ACEG), 19 (BCDEF), 20 (BCDFG), 21 (BDEFG)}`. -/
def isEquatorialF7 (r : Fin 24) : Prop := 15 ≤ r.val ∧ r.val ≤ 21

theorem f7_R_injective : Function.Injective F7.R := by
  decide

theorem f7_purifier_absent (r : Fin 24) : (7 : Fin 8) ∉ F7.R r := by
  revert r; decide

/-- **F7 Universal `‖δ‖₁ ≥ 4` Pinball-Null Bound (`f7_no_pinball_null_l1_le_three`):**
No nonzero integer displacement in `ker_ℤ(S_{F7})` has `ℓ₁`-norm `≤ 3`. -/
theorem f7_no_pinball_null_l1_le_three {δ : Fin 24 → ℤ}
    (hnull : IsPinballNull F7.R δ) (hl1 : l1Norm δ ≤ 3) :
    ∀ r : Fin 24, δ r = 0 :=
  no_pinball_null_l1_le_three_of_injective_purifier F7.R 7 f7_purifier_absent f7_R_injective hnull hl1

/-- **F7 Equatorial-7 Pinball Rigidity Theorem (`f7_equatorial7_pinball_rigid`):**
The `8 × 7` pin-sign submatrix `S|_{E₇}` of F7 has trivial integer kernel (`rank = 7`):
NO nonzero integer displacement supported solely on `E₇ = {15..21}` can preserve all 8 native
pinballs simultaneously! Every pinball-null move touching `E₇` MUST couple to at least one
polar coordinate in `P₁₇ = {0..14, 22, 23}`. -/
theorem f7_equatorial7_pinball_rigid {δ : Fin 24 → ℤ}
    (hsupp : ∀ r : Fin 24, ¬ isEquatorialF7 r → δ r = 0)
    (hnull : IsPinballNull F7.R δ) :
    ∀ r : Fin 24, δ r = 0 := by
  -- Extract the 8 explicit linear equations pinAction F7.R δ c = 0 on the 7 variables δ 15..21!
  have hsum : ∀ c : Fin 8,
      pinAction F7.R δ c =
        pinSign F7.R c 15 * δ 15 + pinSign F7.R c 16 * δ 16 + pinSign F7.R c 17 * δ 17 +
        pinSign F7.R c 18 * δ 18 + pinSign F7.R c 19 * δ 19 + pinSign F7.R c 20 * δ 20 +
        pinSign F7.R c 21 * δ 21 := by
    intro c
    unfold pinAction
    let S7 : Finset (Fin 24) := {15, 16, 17, 18, 19, 20, 21}
    have hsub : (∑ r : Fin 24, pinSign F7.R c r * δ r) = ∑ r ∈ S7, pinSign F7.R c r * δ r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S7)
      intro r _ hr
      have hnot : ¬ isEquatorialF7 r := by
        intro he; apply hr
        fin_cases r <;> first | decide | (exfalso; revert he; unfold isEquatorialF7; decide)
      rw [hsupp r hnot, mul_zero]
    rw [hsub]
    simp only [S7, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    ring
  have eqA := hnull 0; rw [hsum 0] at eqA
  have eqB := hnull 1; rw [hsum 1] at eqB
  have eqC := hnull 2; rw [hsum 2] at eqC
  have eqD := hnull 3; rw [hsum 3] at eqD
  have eqE := hnull 4; rw [hsum 4] at eqE
  have eqF := hnull 5; rw [hsum 5] at eqF
  have eqG := hnull 6; rw [hsum 6] at eqG
  have eqO := hnull 7; rw [hsum 7] at eqO
  -- Evaluate concrete pinSign F7.R c r values cleanly by decide!
  have hs : ∀ c : Fin 8, ∀ r : Fin 24, pinSign F7.R c r = if c ∈ F7.R r then -1 else 1 :=
    fun _ _ => rfl
  simp only [hs] at eqA eqB eqC eqD eqE eqF eqG eqO
  norm_num [F7.R] at eqA eqB eqC eqD eqE eqF eqG eqO
  have h15 : δ 15 = 0 := by omega
  have h16 : δ 16 = 0 := by omega
  have h17 : δ 17 = 0 := by omega
  have h18 : δ 18 = 0 := by omega
  have h19 : δ 19 = 0 := by omega
  have h20 : δ 20 = 0 := by omega
  have h21 : δ 21 = 0 := by omega
  intro r
  by_cases he : isEquatorialF7 r
  · fin_cases r <;> first | exact h15 | exact h16 | exact h17 | exact h18 | exact h19 | exact h20 | exact h21 | (exfalso; revert he; unfold isEquatorialF7; decide)
  · exact hsupp r he

/-- **Exact Combinatorial Helper for `ACEG` Support-4 Exclusion:**
No 3 other RHS columns `a, b, c : Fin 24` can satisfy
`pinSign F7.R · 18 + pinSign F7.R · a = pinSign F7.R · b + pinSign F7.R · c` (or the `2`-multiplicity
variant), checked exhaustively over `24^3 = 13,824` triples by kernel `decide`! -/
private theorem f7_aceg_no_quad_cancel :
    ∀ a b c : Fin 24,
      (∀ p : Fin 8, pinSign F7.R p 18 + pinSign F7.R p a = pinSign F7.R p b + pinSign F7.R p c) →
      (18 = b ∨ 18 = c) := by
  decide

/-- **`ACEG` Support-4 Exclusion Theorem (`f7_aceg_zero_in_all_l1_4_null_circuits`):**
In EVERY `ℓ₁`-norm-4 pinball-null circuit `δ ∈ ker_ℤ(S_{F7})`, the dominant F7 defect coordinate
`ACEG` (`r = 18`) has coefficient **`δ 18 = 0`**! -/
theorem f7_aceg_zero_in_all_l1_4_null_circuits {δ : Fin 24 → ℤ}
    (hnull : IsPinballNull F7.R δ) (hl1 : l1Norm δ = 4) :
    δ 18 = 0 := by
  -- Without loss of generality, if δ 18 ≠ 0, negate δ if δ 18 < 0 so δ 18 > 0.
  by_contra hne
  wlog hpos : 0 < δ 18 generalizing δ with H
  · have hneg : 0 < (-δ) 18 := by simp; omega
    have hnull' : IsPinballNull F7.R (-δ) := by
      intro c; have hc := hnull c; unfold pinAction at hc ⊢
      have : (∑ j : Fin 24, pinSign F7.R c j * (-δ j)) = -(∑ j : Fin 24, pinSign F7.R c j * δ j) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      simpa [Pi.neg_apply, this] using congrArg Neg.neg hc
    have hl1' : l1Norm (-δ) = 4 := by
      unfold l1Norm at hl1 ⊢; simpa [Pi.neg_apply, abs_neg] using hl1
    exact H hnull' hl1' (by simp; omega) hneg
  -- Now 1 ≤ δ 18, ∑ δ = 0, and ∑ |δ| = 4 => positive part sums to 2 and negative part sums to -2!
  have hsum0 := pinball_null_sum_zero_of_purifier F7.R 7 f7_purifier_absent hnull
  -- Express ∑ δ_+ = 2 and ∑ δ_- = 2, so there exist a (with δ a > 0, maybe a = 18 if δ 18 = 2)
  -- and b, c (with δ b < 0, δ c < 0, maybe b = c if δ b = -2) such that
  -- δ = e_18 + e_a - e_b - e_c!
  have hpos_sum : (∑ j : Fin 24, max (δ j) 0) = 2 := by
    have h1 : ∀ j : Fin 24, |δ j| + δ j = 2 * max (δ j) 0 := by
      intro j; by_cases h : 0 ≤ δ j
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_neg (by omega), max_eq_right (by omega)]; ring
    have hs : (∑ j : Fin 24, (|δ j| + δ j)) = 2 * ∑ j : Fin 24, max (δ j) 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; exact h1 j
    rw [Finset.sum_add_distrib] at hs
    change l1Norm δ + (∑ j : Fin 24, δ j) = _ at hs
    omega
  have hneg_sum : (∑ j : Fin 24, max (-δ j) 0) = 2 := by
    have h1 : ∀ j : Fin 24, |δ j| - δ j = 2 * max (-δ j) 0 := by
      intro j; by_cases h : 0 ≤ δ j
      · rw [abs_of_nonneg h, max_eq_right (by omega)]; ring
      · rw [abs_of_neg (by omega), max_eq_left (by omega)]; ring
    have hs : (∑ j : Fin 24, (|δ j| - δ j)) = 2 * ∑ j : Fin 24, max (-δ j) 0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; exact h1 j
    rw [Finset.sum_sub_distrib] at hs
    change l1Norm δ - (∑ j : Fin 24, δ j) = _ at hs
    omega
  -- Helper: any nonnegative function g : Fin 24 → ℤ with ∑ g = 2 equals 1_{x} + 1_{y} for some x, y!
  have hdecomp2 : ∀ g : Fin 24 → ℤ, (∀ j, 0 ≤ g j) → (∑ j, g j = 2) →
      ∃ x y : Fin 24, ∀ j, g j = (if j = x then 1 else 0) + (if j = y then 1 else 0) := by
    intro g hgnn hg2
    by_cases h2 : ∃ x : Fin 24, g x = 2
    · rcases h2 with ⟨x, hx⟩
      refine ⟨x, x, fun j => ?_⟩
      by_cases hj : j = x
      · subst hj; simp [hx]
      · have hsplit := Finset.add_sum_erase Finset.univ g (Finset.mem_univ x)
        have hrest0 : ∑ i ∈ Finset.univ.erase x, g i = 0 := by omega
        have hle : g j ≤ ∑ i ∈ Finset.univ.erase x, g i :=
          Finset.single_le_sum (fun i _ => hgnn i) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have : g j = 0 := by linarith [hgnn j]
        simp [hj, this]
    · push Not at h2
      have h1_ex : ∃ x : Fin 24, g x = 1 := by
        by_contra hall; push Not at hall
        have hall0 : ∀ j : Fin 24, g j = 0 := by
          intro j
          have hle2 : g j ≤ 2 := by
            have := Finset.single_le_sum (fun i _ => hgnn i) (Finset.mem_univ j); omega
          have := hgnn j; have := h2 j; have := hall j; omega
        have : ∑ j : Fin 24, g j = 0 := Finset.sum_eq_zero fun j _ => hall0 j
        omega
      rcases h1_ex with ⟨x, hx⟩
      have hrest1 : ∑ i ∈ Finset.univ.erase x, g i = 1 := by
        have := Finset.add_sum_erase Finset.univ g (Finset.mem_univ x); omega
      have h2_ex : ∃ y ∈ Finset.univ.erase x, g y = 1 := by
        by_contra hall; push Not at hall
        have hall0 : ∀ i ∈ Finset.univ.erase x, g i = 0 := by
          intro i hi
          have hle1 : g i ≤ 1 := by
            have := Finset.single_le_sum (fun k _ => hgnn k) hi; omega
          have := hgnn i; have := hall i hi; omega
        have : ∑ i ∈ Finset.univ.erase x, g i = 0 := Finset.sum_eq_zero hall0
        omega
      rcases h2_ex with ⟨y, hy_mem, hy⟩
      have hne_xy : y ≠ x := (Finset.mem_erase.mp hy_mem).1
      refine ⟨x, y, fun j => ?_⟩
      by_cases hjx : j = x
      · subst hjx; simp [hne_xy.symm, hx]
      · by_cases hjy : j = y
        · subst hjy; simp [hne_xy, hy]
        · have hsp : g y + ∑ i ∈ (Finset.univ.erase x).erase y, g i = 1 := by
            rw [Finset.add_sum_erase _ _ hy_mem]; exact hrest1
          have hr0 : ∑ i ∈ (Finset.univ.erase x).erase y, g i = 0 := by omega
          have hle : g j ≤ ∑ i ∈ (Finset.univ.erase x).erase y, g i :=
            Finset.single_le_sum (fun k _ => hgnn k)
              (Finset.mem_erase.mpr ⟨hjy, Finset.mem_erase.mpr ⟨hjx, Finset.mem_univ j⟩⟩)
          have : g j = 0 := by linarith [hgnn j]
          simp [hjx, hjy, this]
  rcases hdecomp2 (fun j => max (δ j) 0) (fun _ => le_max_right _ _) hpos_sum with ⟨x1, x2, hx_eq⟩
  rcases hdecomp2 (fun j => max (-δ j) 0) (fun _ => le_max_right _ _) hneg_sum with ⟨b, c, hbc_eq⟩
  -- Since δ 18 > 0, one of x1, x2 must equal 18!
  have h18_pos : max (δ 18) 0 = (if (18 : Fin 24) = x1 then 1 else 0) + (if (18 : Fin 24) = x2 then 1 else 0) :=
    hx_eq 18
  have h18_mem : (18 : Fin 24) = x1 ∨ (18 : Fin 24) = x2 := by
    by_contra hnot; push Not at hnot
    simp only [hnot.1, hnot.2, ↓reduceIte, add_zero] at h18_pos
    omega
  -- Let a be the other positive coordinate
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 24, ∀ j, max (δ j) 0 = (if j = 18 then 1 else 0) + (if j = a then 1 else 0) := by
    rcases h18_mem with h1 | h2
    · exact ⟨x2, fun j => by rw [hx_eq j, ← h1]⟩
    · exact ⟨x1, fun j => by rw [hx_eq j, ← h2, add_comm]⟩
  -- For every j, δ j = max(δ j, 0) - max(-δ j, 0)
  have hδ_eq : ∀ j : Fin 24,
      δ j = (if j = 18 then (1 : ℤ) else 0) + (if j = a then 1 else 0) -
            (if j = b then 1 else 0) - (if j = c then 1 else 0) := by
    intro j
    have hsplit : δ j = max (δ j) 0 - max (-δ j) 0 := by
      by_cases h : 0 ≤ δ j
      · rw [max_eq_left h, max_eq_right (by omega)]; ring
      · rw [max_eq_right (by omega), max_eq_left (by omega)]; ring
    rw [hsplit, ha_eq j, hbc_eq j]; ring
  -- Evaluate pinAction F7.R δ p = 0!
  have hquad : ∀ p : Fin 8, pinSign F7.R p 18 + pinSign F7.R p a = pinSign F7.R p b + pinSign F7.R p c := by
    intro p
    have hp := hnull p
    unfold pinAction at hp
    have hterm : ∀ j : Fin 24,
        pinSign F7.R p j * δ j =
          (if j = 18 then pinSign F7.R p j else 0) + (if j = a then pinSign F7.R p j else 0) -
          (if j = b then pinSign F7.R p j else 0) - (if j = c then pinSign F7.R p j else 0) := by
      intro j; rw [hδ_eq j]; split_ifs <;> ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hp
    omega
  -- By f7_aceg_no_quad_cancel, 18 = b or 18 = c, contradicting δ 18 > 0 (since max(-δ 18, 0) = 0)!
  have hbc18 := f7_aceg_no_quad_cancel a b c hquad
  have hneg18 : max (-δ 18) 0 = 0 := max_eq_right (by omega)
  have hbc18_val := hbc_eq 18
  rw [hneg18] at hbc18_val
  rcases hbc18 with hb18 | hc18
  · subst hb18; simp at hbc18_val; split_ifs at hbc18_val <;> omega
  · subst hc18; simp at hbc18_val; split_ifs at hbc18_val <;> omega

/-- **Sharpness Witness (`f7_l1_6_aceg_circuit_exists`):**
`ACEG` (`r = 18`) DOES participate in an exact `ℓ₁`-norm-6 pinball-null circuit of F7:
`+e_{ACEG} + e_B + e_D - e_{ABDG} - e_C - e_E ∈ ker_ℤ(S_{F7})`! -/
def f7AcegL6Circuit : Fin 24 → ℤ :=
  fun r =>
    if r = 18 ∨ r = 0 ∨ r = 2 then 1
    else if r = 15 ∨ r = 1 ∨ r = 3 then -1
    else 0

theorem f7_l1_6_aceg_circuit_exists :
    IsPinballNull F7.R f7AcegL6Circuit ∧ l1Norm f7AcegL6Circuit = 6 ∧ f7AcegL6Circuit 18 = 1 := by
  refine ⟨?_, ?_, by decide⟩
  · intro c; revert c; decide
  · decide

end Emergence.AdmissibleMovement
