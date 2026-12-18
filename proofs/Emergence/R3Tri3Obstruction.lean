module

public import Emergence.R3GlobalObstruction
public import Emergence.F7Equivariant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Refutation of `C-R3-A`: `Mod2Balanced`, `R = 3`, `d_aff = 1` HEI with Exact Spectrum `⟨2, 3⟩` (`Emergence.R3Tri3Obstruction`)

Machine-checked Lean 4 formalization of Captain Wave `CW-20261210-P37` Rank 1 (`Q_tri3`):

An explicit unit-weight (`a ≡ 1`, `b' ≡ 1`), injective, `Mod2Balanced`, 13-colour (12-party +
purifier), `L = 16`, `R = 3` holographic entropy inequality `Q_tri3` demonstrating that
`Mod2Balanced + R = 3 + d_aff = 1 + RealCert` does **NOT** imply scale-1 integer realizability:

1. `qTri3_injective` & `qTri3_mod2Balanced`: pairwise distinct LHS regions and exact mod-2 balance
   across all 13 colours.
2. `qTri3_scale2_cert` & `qTri3_scale3_cert`: explicit full-cube integer contraction certificates
   at scales `k = 2` and `k = 3` (hence universal RT validity `qTri3_valid` and explicit scale-1
   `RealCert` `qTri3_realCert`), proved algebraically via `clampNat_dist` and `Counts.edges_suffice`
   without enumerating `{0,1}¹⁶`.
3. `qTri3_band_of_realizable_cert` & `qTri3_no_scale1_realizable`: 7 realizable core words
   and 13 pin edges force `∃ a, k ≤ 3 * a ∧ 3 * a ≤ 2 * k` for every scale-`k` `Counts.Cert` on
   `realizable qTri3L` (or on the full cube), unconditionally refuting `k = 1`.
4. `qTri3_spectrum_eq_gen23` & `qTri3_realizable_spectrum_eq_gen23`: exact non-principal spectrum
   `Spec(Q_tri3) = Spec^A(Q_tri3) = ⟨2, 3⟩ = {k : Nat | k ≠ 1}`.
5. `qTri3_daff_eq_one`: any positive integer `d` dividing every `k ∈ Spec^A(Q_tri3)` equals `1`
   (refuting `C-R3-A`, strictly separating `Q_tri3` from `Q_dom`'s `d_aff = 2` obstruction).

**Explicit Scope Boundary:** `Q_tri3` is `Mod2Balanced` (NOT `Balanced`, party slacks in `{-2, 0, +2}`,
and NOT a facet of `HEC_12`). -/

@[expose] public section
namespace Emergence.R3Tri3Obstruction

open Weighted Counts ExtensionTheory ParityLocking Fractional LaminarAndSemigroup R3GlobalObstruction
open scoped BigOperators

/-- LHS regions of `Q_tri3` (`p = 13`, `L = 16`): three 6-sets and 13 singletons. -/
def qTri3L (i : Fin 16) : Finset (Fin 13) :=
  match i.val, i.isLt with
  | 0, _ => {1, 2, 7, 8, 11, 12}
  | 1, _ => {3, 4, 7, 8, 9, 10}
  | 2, _ => {5, 6, 9, 10, 11, 12}
  | n, h => {⟨n - 3, by omega⟩}

/-- RHS regions of `Q_tri3` (`p = 13`, `R = 3`). -/
def qTri3R : Fin 3 → Finset (Fin 13)
  | 0 => {0, 3, 5, 7, 9, 10, 11}
  | 1 => {0, 1, 5, 7, 9, 11, 12}
  | 2 => {0, 1, 3, 7, 8, 9, 11}

/-- Unit LHS weights `a ≡ 1`. -/
def qTri3A : Fin 16 → Nat := fun _ => 1

/-- Unit RHS weights `b' ≡ 1`. -/
def qTri3B : Fin 3 → Nat := fun _ => 1

/-- `Q_tri3` has pairwise distinct (injective) LHS regions. -/
theorem qTri3_injective : Function.Injective qTri3L := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

/-- `Q_tri3` is `Mod2Balanced` across all 13 colours. -/
theorem qTri3_mod2Balanced : Mod2Balanced qTri3L qTri3R qTri3A qTri3B := by
  intro c
  fin_cases c <;> decide

/-! ## Section 1 · Full-Cube Scale-2 and Scale-3 Certificates (`⟨2, 3⟩ ⊆ Spec`) -/

/-- Base scale-2 map on `{0,1}³`. -/
def qTri3F0_2 (b0 b1 b2 : Bool) : Fin 3 → Int :=
  match b0, b1, b2 with
  | false, false, false => ![2, 1, 1]
  | true,  false, false => ![0, 1, 1]
  | false, true,  false => ![1, 0, 1]
  | false, false, true  => ![1, 1, 0]
  | true,  true,  false => ![1, 1, 2]
  | false, true,  true  => ![2, 1, 1]
  | true,  false, true  => ![1, 2, 1]
  | true,  true,  true  => ![2, 2, 2]

/-- Base scale-3 map on `{0,1}³` (`C₃`-equivariant). -/
def qTri3F0_3 (b0 b1 b2 : Bool) : Fin 3 → Int :=
  match b0, b1, b2 with
  | false, false, false => ![2, 2, 2]
  | true,  false, false => ![0, 1, 2]
  | false, true,  false => ![2, 0, 1]
  | false, false, true  => ![1, 2, 0]
  | true,  true,  false => ![2, 1, 3]
  | false, true,  true  => ![3, 2, 1]
  | true,  false, true  => ![1, 3, 2]
  | true,  true,  true  => ![3, 3, 3]

/-- Singleton pin-gadget shift vectors `Δ^{(2)}_c` (`‖Δ‖₁ = 2` for all `c : Fin 13`). -/
def qTri3Delta2 : Fin 13 → Fin 3 → Int
  | 0  => ![ 0,  1,  1]
  | 1  => ![ 0,  1,  1]
  | 2  => ![ 0, -1, -1]
  | 3  => ![ 1,  0,  1]
  | 4  => ![-1,  0, -1]
  | 5  => ![ 1,  1,  0]
  | 6  => ![-1, -1,  0]
  | 7  => ![ 1,  1,  0]
  | 8  => ![-1, -1,  0]
  | 9  => ![ 0,  1,  1]
  | 10 => ![ 0, -1, -1]
  | 11 => ![ 1,  0,  1]
  | 12 => ![-1,  0, -1]

/-- Singleton pin-gadget shift vectors `Δ^{(3)}_c` (`‖Δ‖₁ = 3` for all `c : Fin 13`). -/
def qTri3Delta3 : Fin 13 → Fin 3 → Int
  | 0  => ![ 1,  1,  1]
  | 1  => ![ 0,  2,  1]
  | 2  => ![ 0, -1, -2]
  | 3  => ![ 1,  0,  2]
  | 4  => ![-2,  0, -1]
  | 5  => ![ 2,  1,  0]
  | 6  => ![-1, -2,  0]
  | 7  => ![ 1,  2,  0]
  | 8  => ![-2, -1,  0]
  | 9  => ![ 0,  1,  2]
  | 10 => ![ 0, -2, -1]
  | 11 => ![ 2,  0,  1]
  | 12 => ![-1,  0, -2]

/-- General pre-clamped additive gadget map on `{0,1}¹⁶`. -/
def qTri3Raw (F0 : Bool → Bool → Bool → Fin 3 → Int) (Δ : Fin 13 → Fin 3 → Int)
    (x : Fin 16 → Bool) (j : Fin 3) : Int :=
  F0 (x 0) (x 1) (x 2) j +
    ∑ c : Fin 13, if x ⟨c.val + 3, by omega⟩ then Δ c j else 0

/-- Clamped full-cube integer map for `Q_tri3`. -/
def qTri3Val (k : Nat) (F0 : Bool → Bool → Bool → Fin 3 → Int) (Δ : Fin 13 → Fin 3 → Int)
    (x : Fin 16 → Bool) (j : Fin 3) : Nat :=
  clampNat k (qTri3Raw F0 Δ x j)

/-- Generic algebraic edge bound for any additive gadget map: flipping `i ∈ {0,1,2}` changes only
`F0`, and flipping `i = c + 3` changes only term `c` of the sum by `± Δ c`. -/
theorem qTri3Val_edge (k : Nat) (F0 : Bool → Bool → Bool → Fin 3 → Int) (Δ : Fin 13 → Fin 3 → Int)
    (he0 : ∀ b0 b1 b2, (F0 b0 b1 b2 0 - F0 (!b0) b1 b2 0).natAbs +
      (F0 b0 b1 b2 1 - F0 (!b0) b1 b2 1).natAbs + (F0 b0 b1 b2 2 - F0 (!b0) b1 b2 2).natAbs ≤ k)
    (he1 : ∀ b0 b1 b2, (F0 b0 b1 b2 0 - F0 b0 (!b1) b2 0).natAbs +
      (F0 b0 b1 b2 1 - F0 b0 (!b1) b2 1).natAbs + (F0 b0 b1 b2 2 - F0 b0 (!b1) b2 2).natAbs ≤ k)
    (he2 : ∀ b0 b1 b2, (F0 b0 b1 b2 0 - F0 b0 b1 (!b2) 0).natAbs +
      (F0 b0 b1 b2 1 - F0 b0 b1 (!b2) 1).natAbs + (F0 b0 b1 b2 2 - F0 b0 b1 (!b2) 2).natAbs ≤ k)
    (hd : ∀ c : Fin 13, (Δ c 0).natAbs + (Δ c 1).natAbs + (Δ c 2).natAbs ≤ k)
    (x : Fin 16 → Bool) (i : Fin 16) :
    l1 (qTri3Val k F0 Δ x) (qTri3Val k F0 Δ (Function.update x i (!(x i)))) ≤ k * qTri3A i := by
  have hclamp : l1 (qTri3Val k F0 Δ x) (qTri3Val k F0 Δ (Function.update x i (!(x i)))) ≤
      (qTri3Raw F0 Δ x 0 - qTri3Raw F0 Δ (Function.update x i (!(x i))) 0).natAbs +
      (qTri3Raw F0 Δ x 1 - qTri3Raw F0 Δ (Function.update x i (!(x i))) 1).natAbs +
      (qTri3Raw F0 Δ x 2 - qTri3Raw F0 Δ (Function.update x i (!(x i))) 2).natAbs := by
    unfold l1 qTri3Val
    rw [Fin.sum_univ_three]
    have h0 := clampNat_dist k (qTri3Raw F0 Δ x 0) (qTri3Raw F0 Δ (Function.update x i (!(x i))) 0)
    have h1 := clampNat_dist k (qTri3Raw F0 Δ x 1) (qTri3Raw F0 Δ (Function.update x i (!(x i))) 1)
    have h2 := clampNat_dist k (qTri3Raw F0 Δ x 2) (qTri3Raw F0 Δ (Function.update x i (!(x i))) 2)
    omega
  simp only [qTri3A, Nat.mul_one]
  refine hclamp.trans ?_
  by_cases hi3 : i.val < 3
  · have hsum : ∀ j : Fin 3,
        (∑ c : Fin 13, if Function.update x i (!(x i)) ⟨c.val + 3, by omega⟩ then Δ c j else 0) =
        (∑ c : Fin 13, if x ⟨c.val + 3, by omega⟩ then Δ c j else 0) := by
      intro j
      refine Finset.sum_congr rfl fun c _ => ?_
      have hne : (⟨c.val + 3, by omega⟩ : Fin 16) ≠ i := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [Function.update_of_ne hne]
    have hraw_eq : ∀ j : Fin 3,
        qTri3Raw F0 Δ x j - qTri3Raw F0 Δ (Function.update x i (!(x i))) j =
        F0 (x 0) (x 1) (x 2) j -
          F0 (Function.update x i (!(x i)) 0) (Function.update x i (!(x i)) 1)
             (Function.update x i (!(x i)) 2) j := by
      intro j; unfold qTri3Raw; rw [hsum j]; ring
    rw [hraw_eq 0, hraw_eq 1, hraw_eq 2]
    match i, hi3 with
    | ⟨0, _⟩, _ => simpa [Function.update] using he0 (x 0) (x 1) (x 2)
    | ⟨1, _⟩, _ => simpa [Function.update] using he1 (x 0) (x 1) (x 2)
    | ⟨2, _⟩, _ => simpa [Function.update] using he2 (x 0) (x 1) (x 2)
  · let c0 : Fin 13 := ⟨i.val - 3, by omega⟩
    have hc0_eq : (⟨c0.val + 3, by omega⟩ : Fin 16) = i := by
      ext; simp [c0]; omega
    have hdiff : ∀ j : Fin 3,
        (qTri3Raw F0 Δ x j - qTri3Raw F0 Δ (Function.update x i (!(x i))) j).natAbs =
        (Δ c0 j).natAbs := by
      intro j
      unfold qTri3Raw
      have h0 : Function.update x i (!(x i)) 0 = x 0 :=
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) (!x i) x
      have h1 : Function.update x i (!(x i)) 1 = x 1 :=
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) (!x i) x
      have h2 : Function.update x i (!(x i)) 2 = x 2 :=
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) (!x i) x
      rw [h0, h1, h2]
      have hsub :
          (F0 (x 0) (x 1) (x 2) j + ∑ c : Fin 13, if x ⟨c.val + 3, by omega⟩ then Δ c j else 0) -
          (F0 (x 0) (x 1) (x 2) j + ∑ c : Fin 13, if Function.update x i (!(x i)) ⟨c.val + 3, by omega⟩ then Δ c j else 0) =
          ∑ c : Fin 13,
            ((if x ⟨c.val + 3, by omega⟩ then Δ c j else 0) -
             (if Function.update x i (!(x i)) ⟨c.val + 3, by omega⟩ then Δ c j else 0)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub, Finset.sum_eq_single c0]
      · rw [hc0_eq, Function.update_self]
        cases x i <;> simp
      · intro c _ hne
        have hne' : (⟨c.val + 3, by omega⟩ : Fin 16) ≠ i := by
          intro h; apply hne; ext; have := congrArg Fin.val h; simp [c0] at this ⊢; omega
        simp [Function.update_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ c0) h
    rw [hdiff 0, hdiff 1, hdiff 2]
    exact hd c0

/-- Explicit scale-2 full-cube integer contraction certificate for `Q_tri3`. -/
def qTri3_scale2_cert : Counts.Cert qTri3L qTri3R qTri3A qTri3B (fun _ => True) 2 where
  value := qTri3Val 2 qTri3F0_2 qTri3Delta2
  pin_mem _ := trivial
  bound x _ j := by
    simp only [qTri3Val, qTri3B, Nat.mul_one]
    exact clampNat_le 2 _
  boundary c j := by
    fin_cases c <;> fin_cases j <;> decide
  contracts x _ y _ :=
    edges_suffice _ qTri3A 2
      (qTri3Val_edge 2 qTri3F0_2 qTri3Delta2
        (by intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide)
        (by intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide)
        (by intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide)
        (by intro c; fin_cases c <;> decide))
      x y

/-- Explicit scale-3 full-cube integer contraction certificate for `Q_tri3`. -/
def qTri3_scale3_cert : Counts.Cert qTri3L qTri3R qTri3A qTri3B (fun _ => True) 3 where
  value := qTri3Val 3 qTri3F0_3 qTri3Delta3
  pin_mem _ := trivial
  bound x _ j := by
    simp only [qTri3Val, qTri3B, Nat.mul_one]
    exact clampNat_le 3 _
  boundary c j := by
    fin_cases c <;> fin_cases j <;> decide
  contracts x _ y _ :=
    edges_suffice _ qTri3A 3
      (qTri3Val_edge 3 qTri3F0_3 qTri3Delta3
        (by intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide)
        (by intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide)
        (by intro b0 b1 b2; cases b0 <;> cases b1 <;> cases b2 <;> decide)
        (by intro c; fin_cases c <;> decide))
      x y

/-- `Q_tri3` is universally valid on all RT graphs. -/
theorem qTri3_valid {t b : Nat} (g : RTGraph 13 t b) :
    ∑ j : Fin 3, (qTri3B j : NNReal) * g.entropy (qTri3R j) ≤
      ∑ i : Fin 16, (qTri3A i : NNReal) * g.entropy (qTri3L i) :=
  qTri3_scale2_cert.sound (by omega) g (full_covered g qTri3L)

/-- Constructive scale-1 `RealCert` for `Q_tri3` (by halving `qTri3_scale2_cert`). -/
noncomputable def qTri3_realCert :
    RealCert qTri3L qTri3R (fun i => (qTri3A i : NNReal)) (fun j => (qTri3B j : NNReal)) where
  value x j := (qTri3Val 2 qTri3F0_2 qTri3Delta2 x j : ℝ) / 2
  bounds x j := by
    have hle : qTri3Val 2 qTri3F0_2 qTri3Delta2 x j ≤ 2 := clampNat_le 2 _
    have hle' : (qTri3Val 2 qTri3F0_2 qTri3Delta2 x j : ℝ) ≤ 2 := by exact_mod_cast hle
    constructor
    · positivity
    · simp only [qTri3B, Nat.cast_one, NNReal.coe_one]; linarith
  boundary c j := by
    have hb : qTri3Val 2 qTri3F0_2 qTri3Delta2 (pin qTri3L c) j =
        if pin qTri3R c j then 2 * qTri3B j else 0 := qTri3_scale2_cert.boundary c j
    change (qTri3Val 2 qTri3F0_2 qTri3Delta2 (pin qTri3L c) j : ℝ) / 2 =
      if pin qTri3R c j then ((qTri3B j : NNReal) : ℝ) else 0
    rw [hb]
    cases pin qTri3R c j <;> simp [qTri3B]
  contracts x y := by
    have hc : l1 (qTri3Val 2 qTri3F0_2 qTri3Delta2 x) (qTri3Val 2 qTri3F0_2 qTri3Delta2 y) ≤
        2 * distance qTri3A x y := qTri3_scale2_cert.contracts x trivial y trivial
    have hcast : ((l1 (qTri3Val 2 qTri3F0_2 qTri3Delta2 x) (qTri3Val 2 qTri3F0_2 qTri3Delta2 y) : Nat) : ℝ) ≤
        ((2 * distance qTri3A x y : Nat) : ℝ) := by exact_mod_cast hc
    have hlhs : ∑ j : Fin 3, |(qTri3Val 2 qTri3F0_2 qTri3Delta2 x j : ℝ) / 2 -
        (qTri3Val 2 qTri3F0_2 qTri3Delta2 y j : ℝ) / 2| =
        ((l1 (qTri3Val 2 qTri3F0_2 qTri3Delta2 x) (qTri3Val 2 qTri3F0_2 qTri3Delta2 y) : Nat) : ℝ) / 2 := by
      unfold l1
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
      congr 1
      unfold Nat.dist
      by_cases hle : qTri3Val 2 qTri3F0_2 qTri3Delta2 x j ≤ qTri3Val 2 qTri3F0_2 qTri3Delta2 y j
      · have hleR : (qTri3Val 2 qTri3F0_2 qTri3Delta2 x j : ℝ) ≤ (qTri3Val 2 qTri3F0_2 qTri3Delta2 y j : ℝ) := by
          exact_mod_cast hle
        rw [abs_of_nonpos (by linarith)]
        have hz : qTri3Val 2 qTri3F0_2 qTri3Delta2 x j - qTri3Val 2 qTri3F0_2 qTri3Delta2 y j = 0 :=
          Nat.sub_eq_zero_of_le hle
        rw [hz, Nat.zero_add, Nat.cast_sub hle]; ring
      · have hlt : qTri3Val 2 qTri3F0_2 qTri3Delta2 y j ≤ qTri3Val 2 qTri3F0_2 qTri3Delta2 x j :=
          Nat.le_of_not_le hle
        have hltR : (qTri3Val 2 qTri3F0_2 qTri3Delta2 y j : ℝ) ≤ (qTri3Val 2 qTri3F0_2 qTri3Delta2 x j : ℝ) := by
          exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        have hz : qTri3Val 2 qTri3F0_2 qTri3Delta2 y j - qTri3Val 2 qTri3F0_2 qTri3Delta2 x j = 0 :=
          Nat.sub_eq_zero_of_le hlt
        rw [hz, Nat.add_zero, Nat.cast_sub hlt]
    have hrhs : (realDistance (fun i => (qTri3A i : NNReal)) x y : ℝ) =
        ((distance qTri3A x y : Nat) : ℝ) := by
      unfold realDistance distance
      rw [NNReal.coe_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hlhs, hrhs]
    push_cast at hcast
    linarith

/-! ## Section 2 · 7-Core-Word Necessity (`k ≤ 3a ≤ 2k`, Refuting Scale 1) & Exact Spectrum `⟨2, 3⟩` -/

/-- Core word `(b0, b1, b2, 0^13)` in `{0,1}¹⁶`. -/
def coreW (b0 b1 b2 : Bool) : Fin 16 → Bool :=
  fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => false

theorem coreW_realizable (b0 b1 b2 : Bool) : realizable qTri3L (coreW b0 b1 b2) := by
  cases b0 <;> cases b1 <;> cases b2 <;>
    (constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide)

private lemma step1 {k : Nat}
    (C : Counts.Cert qTri3L qTri3R qTri3A qTri3B (realizable qTri3L) k)
    {x y : Fin 16 → Bool} (hx : realizable qTri3L x) (hy : realizable qTri3L y)
    (hd : distance qTri3A x y = 1) :
    Nat.dist (C.value x 0) (C.value y 0) +
    Nat.dist (C.value x 1) (C.value y 1) +
    Nat.dist (C.value x 2) (C.value y 2) ≤ k := by
  have h := C.contracts x hx y hy
  rw [hd, Nat.mul_one] at h
  unfold l1 at h
  rw [Fin.sum_univ_three] at h
  exact h

private lemma clamp_lo_tri {k y0 y1 y2 : Nat} (hb1 : y1 ≤ k) (hb2 : y2 ≤ k)
    (h1 : Nat.dist y0 0 + Nat.dist y1 k + Nat.dist y2 k ≤ k)
    (h2 : Nat.dist y0 0 + Nat.dist y1 0 + Nat.dist y2 0 ≤ k) :
    y0 = 0 ∧ y1 + y2 = k := by
  simp only [Nat.dist] at h1 h2; omega

private lemma clamp_hi_tri {k y0 y1 y2 : Nat} (hb0 : y0 ≤ k) (hb1 : y1 ≤ k) (hb2 : y2 ≤ k)
    (h1 : Nat.dist y0 k + Nat.dist y1 k + Nat.dist y2 k ≤ k)
    (h2 : Nat.dist y0 k + Nat.dist y1 0 + Nat.dist y2 0 ≤ k) :
    y0 = k ∧ y1 + y2 = k := by
  simp only [Nat.dist] at h1 h2; omega

private lemma cyc_step_le {k a c : Nat} (ha : a ≤ k) (hc : c ≤ k)
    (hm : Nat.dist 0 c + Nat.dist a (k - c) + Nat.dist (k - a) k ≤ k) : a + c ≤ k := by
  simp only [Nat.dist] at hm; omega

private lemma cyc_step_ge {k a c : Nat} (ha : a ≤ k) (hc : c ≤ k)
    (hm : Nat.dist (k - a) c + Nat.dist 0 (k - c) + Nat.dist a k ≤ k) : k ≤ a + c := by
  simp only [Nat.dist] at hm; omega

private lemma star_step {k z0 z1 z2 a : Nat} (ha : a ≤ k)
    (hm : Nat.dist z0 0 + Nat.dist z1 a + Nat.dist z2 (k - a) ≤ k) :
    z0 + z1 ≤ z2 + 2 * a ∧ z0 + z2 + 2 * a ≤ z1 + 2 * k := by
  simp only [Nat.dist] at hm; omega

private lemma z_pin0_ge {k z0 z1 z2 : Nat} (h0 : z0 ≤ k) (h1 : z1 ≤ k) (h2 : z2 ≤ k)
    (hp : Nat.dist z0 k + Nat.dist z1 k + Nat.dist z2 k ≤ k) : 2 * k ≤ z0 + z1 + z2 := by
  simp only [Nat.dist] at hp; omega

private lemma add3_rot1 {a b c k : Nat} (h : a + b + c ≤ k) : b + c + a ≤ k := by omega
private lemma add3_rot2 {a b c k : Nat} (h : a + b + c ≤ k) : c + a + b ≤ k := by omega

private lemma qTri3_d_p0 : distance qTri3A (coreW false false false) (pin qTri3L 0) = 1 := by decide
private lemma qTri3_d_p1 : distance qTri3A (coreW true false false) (pin qTri3L 1) = 1 := by decide
private lemma qTri3_d_p2 : distance qTri3A (coreW true false false) (pin qTri3L 2) = 1 := by decide
private lemma qTri3_d_p3 : distance qTri3A (coreW false true false) (pin qTri3L 3) = 1 := by decide
private lemma qTri3_d_p4 : distance qTri3A (coreW false true false) (pin qTri3L 4) = 1 := by decide
private lemma qTri3_d_p5 : distance qTri3A (coreW false false true) (pin qTri3L 5) = 1 := by decide
private lemma qTri3_d_p6 : distance qTri3A (coreW false false true) (pin qTri3L 6) = 1 := by decide
private lemma qTri3_d_p7 : distance qTri3A (coreW true true false) (pin qTri3L 7) = 1 := by decide
private lemma qTri3_d_p8 : distance qTri3A (coreW true true false) (pin qTri3L 8) = 1 := by decide
private lemma qTri3_d_p9 : distance qTri3A (coreW false true true) (pin qTri3L 9) = 1 := by decide
private lemma qTri3_d_p10 : distance qTri3A (coreW false true true) (pin qTri3L 10) = 1 := by decide
private lemma qTri3_d_p11 : distance qTri3A (coreW true false true) (pin qTri3L 11) = 1 := by decide
private lemma qTri3_d_p12 : distance qTri3A (coreW true false true) (pin qTri3L 12) = 1 := by decide
private lemma qTri3_d_u0_v2 : distance qTri3A (coreW true false false) (coreW true true false) = 1 := by decide
private lemma qTri3_d_u1_v2 : distance qTri3A (coreW false true false) (coreW true true false) = 1 := by decide
private lemma qTri3_d_u1_v0 : distance qTri3A (coreW false true false) (coreW false true true) = 1 := by decide
private lemma qTri3_d_u2_v0 : distance qTri3A (coreW false false true) (coreW false true true) = 1 := by decide
private lemma qTri3_d_u2_v1 : distance qTri3A (coreW false false true) (coreW true false true) = 1 := by decide
private lemma qTri3_d_u0_v1 : distance qTri3A (coreW true false false) (coreW true false true) = 1 := by decide
private lemma qTri3_d_z_u0 : distance qTri3A (coreW false false false) (coreW true false false) = 1 := by decide
private lemma qTri3_d_z_u1 : distance qTri3A (coreW false false false) (coreW false true false) = 1 := by decide
private lemma qTri3_d_z_u2 : distance qTri3A (coreW false false false) (coreW false false true) = 1 := by decide

private lemma tri3_arith_band {k : Nat}
    {z0 z1 z2 u00 u01 u02 u10 u11 u12 u20 u21 u22 v20 v21 v22 v00 v01 v02 v10 v11 v12 : Nat}
    (bz0 : z0 ≤ k) (bz1 : z1 ≤ k) (bz2 : z2 ≤ k)
    (bu01 : u01 ≤ k) (bu02 : u02 ≤ k) (bu10 : u10 ≤ k) (bu12 : u12 ≤ k)
    (bu20 : u20 ≤ k) (bu21 : u21 ≤ k)
    (bv20 : v20 ≤ k) (bv21 : v21 ≤ k) (bv22 : v22 ≤ k)
    (bv00 : v00 ≤ k) (bv01 : v01 ≤ k) (bv02 : v02 ≤ k)
    (bv10 : v10 ≤ k) (bv11 : v11 ≤ k) (bv12 : v12 ≤ k)
    (p0  : Nat.dist z0 k + Nat.dist z1 k + Nat.dist z2 k ≤ k)
    (p1  : Nat.dist u00 0 + Nat.dist u01 k + Nat.dist u02 k ≤ k)
    (p2  : Nat.dist u00 0 + Nat.dist u01 0 + Nat.dist u02 0 ≤ k)
    (p3  : Nat.dist u10 k + Nat.dist u11 0 + Nat.dist u12 k ≤ k)
    (p4  : Nat.dist u10 0 + Nat.dist u11 0 + Nat.dist u12 0 ≤ k)
    (p5  : Nat.dist u20 k + Nat.dist u21 k + Nat.dist u22 0 ≤ k)
    (p6  : Nat.dist u20 0 + Nat.dist u21 0 + Nat.dist u22 0 ≤ k)
    (p7  : Nat.dist v20 k + Nat.dist v21 k + Nat.dist v22 k ≤ k)
    (p8  : Nat.dist v20 0 + Nat.dist v21 0 + Nat.dist v22 k ≤ k)
    (p9  : Nat.dist v00 k + Nat.dist v01 k + Nat.dist v02 k ≤ k)
    (p10 : Nat.dist v00 k + Nat.dist v01 0 + Nat.dist v02 0 ≤ k)
    (p11 : Nat.dist v10 k + Nat.dist v11 k + Nat.dist v12 k ≤ k)
    (p12 : Nat.dist v10 0 + Nat.dist v11 k + Nat.dist v12 0 ≤ k)
    (e_u0_v2 : Nat.dist u00 v20 + Nat.dist u01 v21 + Nat.dist u02 v22 ≤ k)
    (e_u1_v2 : Nat.dist u10 v20 + Nat.dist u11 v21 + Nat.dist u12 v22 ≤ k)
    (e_u1_v0 : Nat.dist u10 v00 + Nat.dist u11 v01 + Nat.dist u12 v02 ≤ k)
    (e_u2_v0 : Nat.dist u20 v00 + Nat.dist u21 v01 + Nat.dist u22 v02 ≤ k)
    (e_u2_v1 : Nat.dist u20 v10 + Nat.dist u21 v11 + Nat.dist u22 v12 ≤ k)
    (e_u0_v1 : Nat.dist u00 v10 + Nat.dist u01 v11 + Nat.dist u02 v12 ≤ k)
    (s0 : Nat.dist z0 u00 + Nat.dist z1 u01 + Nat.dist z2 u02 ≤ k)
    (s1 : Nat.dist z0 u10 + Nat.dist z1 u11 + Nat.dist z2 u12 ≤ k)
    (s2 : Nat.dist z0 u20 + Nat.dist z1 u21 + Nat.dist z2 u22 ≤ k) :
    ∃ a : Nat, k ≤ 3 * a ∧ 3 * a ≤ 2 * k := by
  have hz_sum := z_pin0_ge bz0 bz1 bz2 p0
  have ⟨u0_0, u0_s⟩ := clamp_lo_tri bu01 bu02 p1 p2
  have ⟨u1_1, u1_s⟩ := clamp_lo_tri bu12 bu10 (add3_rot1 p3) (add3_rot1 p4)
  have ⟨u2_2, u2_s⟩ := clamp_lo_tri bu20 bu21 (add3_rot2 p5) (add3_rot2 p6)
  have ⟨v2_2, v2_s⟩ := clamp_hi_tri bv22 bv20 bv21 (add3_rot2 p7) (add3_rot2 p8)
  have ⟨v0_0, v0_s⟩ := clamp_hi_tri bv00 bv01 bv02 p9 p10
  have ⟨v1_1, v1_s⟩ := clamp_hi_tri bv11 bv12 bv10 (add3_rot1 p11) (add3_rot1 p12)
  clear p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  have u0_2 : u02 = k - u01 := Nat.eq_sub_of_add_eq' u0_s
  have u1_0 : u10 = k - u12 := Nat.eq_sub_of_add_eq' u1_s
  have u2_1 : u21 = k - u20 := Nat.eq_sub_of_add_eq' u2_s
  have v2_1 : v21 = k - v20 := Nat.eq_sub_of_add_eq' v2_s
  have v0_2 : v02 = k - v01 := Nat.eq_sub_of_add_eq' v0_s
  have v1_0 : v10 = k - v12 := Nat.eq_sub_of_add_eq' v1_s
  rw [u0_0, u0_2, v2_2, v2_1] at e_u0_v2
  rw [u1_1, u1_0, v2_2, v2_1] at e_u1_v2
  rw [u1_1, u1_0, v0_0, v0_2] at e_u1_v0
  rw [u2_2, u2_1, v0_0, v0_2] at e_u2_v0
  rw [u2_2, u2_1, v1_1, v1_0] at e_u2_v1
  rw [u0_0, u0_2, v1_1, v1_0] at e_u0_v1
  have h1 := cyc_step_le bu01 bv20 e_u0_v2
  have h2 := cyc_step_ge bu12 bv20 e_u1_v2
  have h3 := cyc_step_le bu12 bv01 (add3_rot1 e_u1_v0)
  have h4 := cyc_step_ge bu20 bv01 (add3_rot1 e_u2_v0)
  have h5 := cyc_step_le bu20 bv12 (add3_rot2 e_u2_v1)
  have h6 := cyc_step_ge bu01 bv12 (add3_rot2 e_u0_v1)
  have ha01 : u01 = u12 := by linarith only [h1, h2, h3, h4, h5, h6]
  have ha02 : u01 = u20 := by linarith only [h1, h2, h3, h4, h5, h6]
  rw [u0_0, u0_2] at s0
  rw [u1_1, u1_0] at s1
  rw [u2_2, u2_1] at s2
  have ⟨s0a, s0b⟩ := star_step bu01 s0
  have ⟨s1a, s1b⟩ := star_step bu12 (add3_rot1 s1)
  have ⟨s2a, s2b⟩ := star_step bu20 (add3_rot2 s2)
  exact ⟨u01,
    by linarith only [hz_sum, ha01, ha02, s0a, s1a, s2a],
    by linarith only [hz_sum, ha01, ha02, s0b, s1b, s2b]⟩

private lemma qTri3_pinR_0  : pin qTri3R 0  = ![true,  true,  true]  := by decide
private lemma qTri3_pinR_1  : pin qTri3R 1  = ![false, true,  true]  := by decide
private lemma qTri3_pinR_2  : pin qTri3R 2  = ![false, false, false] := by decide
private lemma qTri3_pinR_3  : pin qTri3R 3  = ![true,  false, true]  := by decide
private lemma qTri3_pinR_4  : pin qTri3R 4  = ![false, false, false] := by decide
private lemma qTri3_pinR_5  : pin qTri3R 5  = ![true,  true,  false] := by decide
private lemma qTri3_pinR_6  : pin qTri3R 6  = ![false, false, false] := by decide
private lemma qTri3_pinR_7  : pin qTri3R 7  = ![true,  true,  true]  := by decide
private lemma qTri3_pinR_8  : pin qTri3R 8  = ![false, false, true]  := by decide
private lemma qTri3_pinR_9  : pin qTri3R 9  = ![true,  true,  true]  := by decide
private lemma qTri3_pinR_10 : pin qTri3R 10 = ![true,  false, false] := by decide
private lemma qTri3_pinR_11 : pin qTri3R 11 = ![true,  true,  true]  := by decide
private lemma qTri3_pinR_12 : pin qTri3R 12 = ![false, true,  false] := by decide

private lemma qTri3_step_pin {k : Nat}
    (C : Counts.Cert qTri3L qTri3R qTri3A qTri3B (realizable qTri3L) k)
    {x : Fin 16 → Bool} (hx : realizable qTri3L x) (c : Fin 13)
    (hd : distance qTri3A x (pin qTri3L c) = 1)
    {b0 b1 b2 : Bool} (hpin : pin qTri3R c = ![b0, b1, b2]) :
    Nat.dist (C.value x 0) (if b0 then k else 0) +
    Nat.dist (C.value x 1) (if b1 then k else 0) +
    Nat.dist (C.value x 2) (if b2 then k else 0) ≤ k := by
  have h := step1 C hx (C.pin_mem c) hd
  rw [C.boundary c 0, C.boundary c 1, C.boundary c 2, hpin] at h
  simpa [qTri3B] using h

/-- **Main Necessity Theorem (`qTri3_band_of_realizable_cert`):**
Every scale-`k` integer contraction certificate for `Q_tri3` on `realizable qTri3L` forces
`∃ a, k ≤ 3 * a ∧ 3 * a ≤ 2 * k`. In particular `k ≠ 1`. -/
theorem qTri3_band_of_realizable_cert {k : Nat}
    (C : Counts.Cert qTri3L qTri3R qTri3A qTri3B (realizable qTri3L) k) :
    ∃ a : Nat, k ≤ 3 * a ∧ 3 * a ≤ 2 * k := by
  have hb : ∀ x, realizable qTri3L x → ∀ j : Fin 3, C.value x j ≤ k := fun x hx j => by
    simpa [qTri3B] using C.bound x hx j
  have hz  := coreW_realizable false false false
  have hu0 := coreW_realizable true  false false
  have hu1 := coreW_realizable false true  false
  have hu2 := coreW_realizable false false true
  have hv2 := coreW_realizable true  true  false
  have hv0 := coreW_realizable false true  true
  have hv1 := coreW_realizable true  false true
  exact tri3_arith_band
    (hb _ hz 0) (hb _ hz 1) (hb _ hz 2)
    (hb _ hu0 1) (hb _ hu0 2) (hb _ hu1 0) (hb _ hu1 2)
    (hb _ hu2 0) (hb _ hu2 1)
    (hb _ hv2 0) (hb _ hv2 1) (hb _ hv2 2)
    (hb _ hv0 0) (hb _ hv0 1) (hb _ hv0 2)
    (hb _ hv1 0) (hb _ hv1 1) (hb _ hv1 2)
    (qTri3_step_pin C hz  0  qTri3_d_p0  qTri3_pinR_0)
    (qTri3_step_pin C hu0 1  qTri3_d_p1  qTri3_pinR_1)
    (qTri3_step_pin C hu0 2  qTri3_d_p2  qTri3_pinR_2)
    (qTri3_step_pin C hu1 3  qTri3_d_p3  qTri3_pinR_3)
    (qTri3_step_pin C hu1 4  qTri3_d_p4  qTri3_pinR_4)
    (qTri3_step_pin C hu2 5  qTri3_d_p5  qTri3_pinR_5)
    (qTri3_step_pin C hu2 6  qTri3_d_p6  qTri3_pinR_6)
    (qTri3_step_pin C hv2 7  qTri3_d_p7  qTri3_pinR_7)
    (qTri3_step_pin C hv2 8  qTri3_d_p8  qTri3_pinR_8)
    (qTri3_step_pin C hv0 9  qTri3_d_p9  qTri3_pinR_9)
    (qTri3_step_pin C hv0 10 qTri3_d_p10 qTri3_pinR_10)
    (qTri3_step_pin C hv1 11 qTri3_d_p11 qTri3_pinR_11)
    (qTri3_step_pin C hv1 12 qTri3_d_p12 qTri3_pinR_12)
    (step1 C hu0 hv2 qTri3_d_u0_v2)
    (step1 C hu1 hv2 qTri3_d_u1_v2)
    (step1 C hu1 hv0 qTri3_d_u1_v0)
    (step1 C hu2 hv0 qTri3_d_u2_v0)
    (step1 C hu2 hv1 qTri3_d_u2_v1)
    (step1 C hu0 hv1 qTri3_d_u0_v1)
    (step1 C hz  hu0 qTri3_d_z_u0)
    (step1 C hz  hu1 qTri3_d_z_u1)
    (step1 C hz  hu2 qTri3_d_z_u2)

/-- Unconditional scale-1 impossibility on `realizable qTri3L` (refuting `C-R3-A`). -/
theorem qTri3_no_scale1_realizable :
    ¬ Nonempty (Counts.Cert qTri3L qTri3R qTri3A qTri3B (realizable qTri3L) 1) := by
  rintro ⟨C⟩
  obtain ⟨a, h1, h2⟩ := qTri3_band_of_realizable_cert C
  omega

/-- Unconditional scale-1 impossibility on the full cube `{0,1}¹⁶`. -/
theorem qTri3_no_scale1_full :
    ¬ Nonempty (Counts.Cert qTri3L qTri3R qTri3A qTri3B (fun _ => True) 1) := by
  rintro ⟨C⟩
  exact qTri3_no_scale1_realizable
    ⟨{ value := C.value
       pin_mem := pin_mem_realizable qTri3L
       bound := fun x _ j => C.bound x trivial j
       boundary := C.boundary
       contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩

/-- Every `k ≠ 1` lies in `Spec(Q_tri3)` (`⟨2, 3⟩ = {k | k ≠ 1}`). -/
theorem qTri3_cert_of_ne_one {k : Nat} (hk : k ≠ 1) :
    Nonempty (Counts.Cert qTri3L qTri3R qTri3A qTri3B (fun _ => True) k) := by
  by_cases he : k % 2 = 0
  · have hm : k = (k / 2) * 2 := by omega
    rw [hm]
    exact ⟨qTri3_scale2_cert.scale (k / 2)⟩
  · have hk3 : 3 ≤ k := by omega
    have hm : k = ((k - 3) / 2) * 2 + 3 := by omega
    rw [hm]
    exact ⟨(qTri3_scale2_cert.scale ((k - 3) / 2)).add qTri3_scale3_cert⟩

/-- Exact full-cube contraction spectrum: `Spec(Q_tri3) = ⟨2, 3⟩ = {k : Nat | k ≠ 1}`. -/
theorem qTri3_spectrum_eq_gen23 (k : Nat) :
    Nonempty (Counts.Cert qTri3L qTri3R qTri3A qTri3B (fun _ => True) k) ↔ k ≠ 1 := by
  constructor
  · intro h h1; subst h1; exact qTri3_no_scale1_full h
  · exact qTri3_cert_of_ne_one

/-- Exact realizable-domain contraction spectrum: `Spec^A(Q_tri3) = ⟨2, 3⟩ = {k : Nat | k ≠ 1}`. -/
theorem qTri3_realizable_spectrum_eq_gen23 (k : Nat) :
    Nonempty (Counts.Cert qTri3L qTri3R qTri3A qTri3B (realizable qTri3L) k) ↔ k ≠ 1 := by
  constructor
  · intro h h1; subst h1; exact qTri3_no_scale1_realizable h
  · intro hk
    obtain ⟨C⟩ := qTri3_cert_of_ne_one hk
    exact ⟨{ value := C.value
             pin_mem := pin_mem_realizable qTri3L
             bound := fun x _ j => C.bound x trivial j
             boundary := C.boundary
             contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩

/-- Exact affine-hull period `d_aff = 1`: any `d` dividing all `k ∈ Spec^A(Q_tri3)` equals `1`
(since both `2` and `3` lie in `Spec^A(Q_tri3)`). -/
theorem qTri3_daff_eq_one (d : Nat)
    (hd : ∀ k, Nonempty (Counts.Cert qTri3L qTri3R qTri3A qTri3B (realizable qTri3L) k) → d ∣ k) :
    d = 1 := by
  have h2 : d ∣ 2 := hd 2 ((qTri3_realizable_spectrum_eq_gen23 2).mpr (by omega))
  have h3 : d ∣ 3 := hd 3 ((qTri3_realizable_spectrum_eq_gen23 3).mpr (by omega))
  have h1 : d ∣ 1 := by
    have := Nat.dvd_sub h3 h2
    simpa using this
  exact Nat.eq_one_of_dvd_one h1

end Emergence.R3Tri3Obstruction
