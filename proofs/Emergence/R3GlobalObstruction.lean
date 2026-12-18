module

public import Emergence.R3ParityBarrier
public import Emergence.LaminarAndSemigroup
public import Emergence.Cube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Global `R = 3` Contraction Obstruction (`Q_dom`), Hadamard–`A₃` Lift, `R = 4` Companion, and Lossless Reynolds Orbit-Flatness (`Emergence.R3GlobalObstruction`)

Machine-checked Lean 4 formalization of Captain Wave `CW-20261210-P36` Rank 1 and the lossless
Reynolds Orbit-Flatness soundness bridge from Rank 2:

1. **Hadamard–`A₃` Isometric Parity Lift (`hadamardA3`, `hadamardA3_sum_zero`,
   `hadamardA3_l1_eq_linf`, `hadamardA3_parity_congruence`):**
   The exact linear map `Φ : (Fin 3 → Int) → (Fin 4 → Int)` sending `(x₀, x₁, x₂)` to
   `(x₀+x₁+x₂, x₀-x₁-x₂, -x₀+x₁-x₂, -x₀-x₁+x₂)` maps `ℤ³` isometrically from `ℓ₁` into
   `(H₀ ⊂ ℤ⁴, ℓ∞)` with exact zero-sum syzygy `∑ k, Φ(x)_k = 0` and uniform parity congruence
   `Φ(x)_k ≡ x₀ + x₁ + x₂ (mod 2)` (reflecting the `(ℤ/2ℤ)²` index-4 2-torsion of `Φ(ℤ³)` inside `H₀`).

2. **Global `R = 3` `Mod2Balanced` Scale-1 Refutation (`Q_dom`):**
   An explicit unit-weight (`a ≡ 1`, `b' ≡ 1`), injective, `Mod2Balanced` 12-colour (11-party +
   purifier), `L = 9`, `R = 3` holographic entropy inequality `Q_dom` satisfying:
   - `qDom_mod2Balanced`: exact `Mod2Balanced qDomL qDomR qDomA qDomB`;
   - `qDom_injective`: `Function.Injective qDomL`;
   - `qDom_scale2_cert`: explicit full-cube scale-2 `Counts.Cert` (hence universally valid on all
     RT graphs via `qDom_valid`, and admitting an explicit scale-1 `RealCert` via `qDom_realCert`);
   - `qDomW000_realizable` .. `qDomW101_realizable`: all 6 domino words lie inside `realizable qDomL`;
   - `qDom_even_of_realizable_cert` & `qDom_even_of_full_cert`: ANY scale-`k` `Counts.Cert` on
     `realizable qDomL` (or on the full cube) forces `Even k` (specifically `k = a + a` via a
     6-domino cyclic chain of `ℓ₁` inequalities), unconditionally refuting scale-1 integer
     realizability despite `R = 3` 1-point rounding (`R3ParityBarrier.r3_mod2Balanced_one_step_real_to_counts`);
   - `qDom_spectrum_eq_even` & `qDom_realizable_spectrum_eq_even`: exact spectrum characterization
     `Spec(Q_dom) = Spec^A(Q_dom) = 2ℕ`.
   - **Explicit Scope Boundary:** `Q_dom` is `Mod2Balanced` (NOT `Balanced`, and NOT a facet of
     `HEC_11`) and has affine-hull period `d_aff = 2`; the `Balanced` (`C-R3-B`) and `d_aff = 1`
     (`C-R3-A`) `R = 3` frontiers remain separate open questions.

3. **Bonus `R = 4` Deep-Hole Companion (`bonusR4_*`):**
   Explicit `p = 8, L = 8, a ≡ 2, R = 4, b' ≡ 1` laminar `Mod2Balanced` HEI whose 8 pins are the
   8 even-parity corners of `{0,1}⁴`, with exact scale-2 full-cube `Counts.Cert` (`bonusR4_scale2_cert`),
   universal RT validity (`bonusR4_valid`), and exact spectrum `Spec = Spec^A = 2ℕ`
   (`bonusR4_spectrum_eq_even`, `bonusR4_realizable_spectrum_eq_even`), directly instantiating
   `R3ParityBarrier.r4_one_point_real_to_int_fails` at scale `k = 1` (`bonusR4_no_scale1_realizable`).

4. **Lossless Reynolds Orbit-Flatness Soundness (`reynoldsAvg_dot_eq`, `reynoldsAvg_mem_polytope`,
   `reynolds_orbit_empty_slab_sound`, `reynolds_orbit_singleton_slab_sound`):**
   For any finite nonempty permutation subgroup `G ⊆ Perm (Fin d)` preserving a rational
   polytope `P = {y | A y ≤ b}` and any `G`-invariant integer covector `c`, an empty open integer
   slab `(k, k + 1)` on `c · y` over `P^G` soundly certifies that the integer lattice set `S` is
   empty, and a singleton open slab `(k - 1, k + 1)` soundly collapses `c · x = k` for every `x ∈ S`. -/

@[expose] public section
namespace Emergence.R3GlobalObstruction

open Weighted Counts ExtensionTheory ParityLocking Fractional LaminarAndSemigroup R3ParityBarrier
open scoped BigOperators

/-! ## Section 1 · Hadamard–`A₃` Isometric Parity Lift -/

/-- Hadamard–`A₃` linear lift `Φ : ℤ³ → ℤ⁴`. -/
def hadamardA3 (x : Fin 3 → Int) : Fin 4 → Int :=
  ![ x 0 + x 1 + x 2,
     x 0 - x 1 - x 2,
    -x 0 + x 1 - x 2,
    -x 0 - x 1 + x 2 ]

/-- Zero-sum syzygy: `Φ(x)` lies in the `A₃` hyperplane `H₀ = {u ∈ ℤ⁴ | ∑ u_k = 0}`. -/
theorem hadamardA3_sum_zero (x : Fin 3 → Int) :
    ∑ k : Fin 4, hadamardA3 x k = 0 := by
  rw [Fin.sum_univ_four]
  simp [hadamardA3]
  ring

/-- Uniform parity congruence: every coordinate of `Φ(x)` has the same parity as `x₀ + x₁ + x₂`. -/
theorem hadamardA3_parity_congruence (x : Fin 3 → Int) (k : Fin 4) :
    (hadamardA3 x k) % 2 = (x 0 + x 1 + x 2) % 2 := by
  fin_cases k <;> simp [hadamardA3] <;> omega

/-- Exact `ℓ₁ → ℓ∞` isometry: `‖x - y‖₁ = max_k |Φ(x)_k - Φ(y)_k|`. -/
theorem hadamardA3_l1_eq_linf (x y : Fin 3 → Int) :
    |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| =
      max (max |hadamardA3 x 0 - hadamardA3 y 0| |hadamardA3 x 1 - hadamardA3 y 1|)
          (max |hadamardA3 x 2 - hadamardA3 y 2| |hadamardA3 x 3 - hadamardA3 y 3|) := by
  simp only [hadamardA3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 : (x 0 + x 1 + x 2) - (y 0 + y 1 + y 2) = (x 0 - y 0) + (x 1 - y 1) + (x 2 - y 2) := by ring
  have h1 : (x 0 - x 1 - x 2) - (y 0 - y 1 - y 2) = (x 0 - y 0) - (x 1 - y 1) - (x 2 - y 2) := by ring
  have h2 : (-x 0 + x 1 - x 2) - (-y 0 + y 1 - y 2) = -(x 0 - y 0) + (x 1 - y 1) - (x 2 - y 2) := by ring
  have h3 : (-x 0 - x 1 + x 2) - (-y 0 - y 1 + y 2) = -(x 0 - y 0) - (x 1 - y 1) + (x 2 - y 2) := by ring
  rw [h0, h1, h2, h3]
  generalize x 0 - y 0 = d0
  generalize x 1 - y 1 = d1
  generalize x 2 - y 2 = d2
  simp only [abs_eq_max_neg]
  omega

/-! ## Section 2 · Global `R = 3` `Mod2Balanced` Scale-1 Refutation (`Q_dom`) -/

/-- LHS regions of `Q_dom` (`p = 12`, `L = 9`). -/
def qDomL : Fin 9 → Finset (Fin 12)
  | 0 => {2, 3, 4, 5, 8, 9}
  | 1 => {4, 5, 10, 11}
  | 2 => {6, 7, 8, 9}
  | 3 => {0, 2}
  | 4 => {1, 3}
  | 5 => {4, 6}
  | 6 => {5, 7}
  | 7 => {8, 10}
  | 8 => {9, 11}

/-- RHS regions of `Q_dom` (`p = 12`, `R = 3`). -/
def qDomR : Fin 3 → Finset (Fin 12)
  | 0 => {0, 1, 4, 6, 8, 10}
  | 1 => {0, 2, 4, 6, 8, 9}
  | 2 => {0, 2, 4, 5, 8, 10}

/-- Unit LHS weights `a ≡ 1`. -/
def qDomA : Fin 9 → Nat := fun _ => 1

/-- Unit RHS weights `b' ≡ 1`. -/
def qDomB : Fin 3 → Nat := fun _ => 1

/-- `Q_dom` has pairwise distinct (injective) LHS regions. -/
theorem qDom_injective : Function.Injective qDomL := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

/-- `Q_dom` is `Mod2Balanced`. -/
theorem qDom_mod2Balanced : Mod2Balanced qDomL qDomR qDomA qDomB := by
  intro c
  fin_cases c <;> decide

/-- Base map `F₀ : {0,1}³ → {0,1,2}³` on the three core coordinates `(x 0, x 1, x 2)`. -/
def qDomF0 (b0 b1 b2 : Bool) : Fin 3 → Int :=
  match b0, b1, b2 with
  | false, false, false => ![2, 1, 1]
  | true,  false, false => ![0, 1, 1]
  | false, true,  false => ![1, 0, 1]
  | false, false, true  => ![1, 1, 0]
  | true,  true,  false => ![1, 1, 2]
  | true,  false, true  => ![1, 2, 1]
  | false, true,  true  => ![2, 1, 1]
  | true,  true,  true  => ![2, 2, 2]

/-- Signed integer indicator `1` if `true`, `0` if `false`. -/
def bInt (b : Bool) : Int := if b then 1 else 0

/-- Pre-clamped integer map for the scale-2 certificate of `Q_dom`. -/
def qDomRaw (x : Fin 9 → Bool) : Fin 3 → Int :=
  let d34 : Int := bInt (x 3) - bInt (x 4)
  let d56 : Int := bInt (x 5) - bInt (x 6)
  let d78 : Int := bInt (x 7) - bInt (x 8)
  fun j =>
    qDomF0 (x 0) (x 1) (x 2) j +
      match j with
      | 0 => d56 + d78
      | 1 => d34 + d56
      | 2 => d34 + d78

/-- Explicit full-cube scale-2 integer contraction map for `Q_dom`. -/
def qDomVal (x : Fin 9 → Bool) (j : Fin 3) : Nat :=
  clampNat 2 (qDomRaw x j)

private lemma qDomF0_edge0 (b0 b1 b2 : Bool) :
    (qDomF0 b0 b1 b2 0 - qDomF0 (!b0) b1 b2 0).natAbs +
    (qDomF0 b0 b1 b2 1 - qDomF0 (!b0) b1 b2 1).natAbs +
    (qDomF0 b0 b1 b2 2 - qDomF0 (!b0) b1 b2 2).natAbs ≤ 2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma qDomF0_edge1 (b0 b1 b2 : Bool) :
    (qDomF0 b0 b1 b2 0 - qDomF0 b0 (!b1) b2 0).natAbs +
    (qDomF0 b0 b1 b2 1 - qDomF0 b0 (!b1) b2 1).natAbs +
    (qDomF0 b0 b1 b2 2 - qDomF0 b0 (!b1) b2 2).natAbs ≤ 2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma qDomF0_edge2 (b0 b1 b2 : Bool) :
    (qDomF0 b0 b1 b2 0 - qDomF0 b0 b1 (!b2) 0).natAbs +
    (qDomF0 b0 b1 b2 1 - qDomF0 b0 b1 (!b2) 1).natAbs +
    (qDomF0 b0 b1 b2 2 - qDomF0 b0 b1 (!b2) 2).natAbs ≤ 2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Every unit hypercube edge of `{0,1}⁹` expands `qDomVal` by at most `2`. -/
theorem qDomVal_edge (x : Fin 9 → Bool) (i : Fin 9) :
    l1 (qDomVal x) (qDomVal (Function.update x i (!(x i)))) ≤ 2 * qDomA i := by
  have hclamp : l1 (qDomVal x) (qDomVal (Function.update x i (!(x i)))) ≤
      (qDomRaw x 0 - qDomRaw (Function.update x i (!(x i))) 0).natAbs +
      (qDomRaw x 1 - qDomRaw (Function.update x i (!(x i))) 1).natAbs +
      (qDomRaw x 2 - qDomRaw (Function.update x i (!(x i))) 2).natAbs := by
    unfold l1 qDomVal
    rw [Fin.sum_univ_three]
    have h0 := clampNat_dist 2 (qDomRaw x 0) (qDomRaw (Function.update x i (!(x i))) 0)
    have h1 := clampNat_dist 2 (qDomRaw x 1) (qDomRaw (Function.update x i (!(x i))) 1)
    have h2 := clampNat_dist 2 (qDomRaw x 2) (qDomRaw (Function.update x i (!(x i))) 2)
    omega
  suffices hraw :
      (qDomRaw x 0 - qDomRaw (Function.update x i (!(x i))) 0).natAbs +
      (qDomRaw x 1 - qDomRaw (Function.update x i (!(x i))) 1).natAbs +
      (qDomRaw x 2 - qDomRaw (Function.update x i (!(x i))) 2).natAbs ≤ 2 by
    simp only [qDomA, Nat.mul_one]
    exact hclamp.trans hraw
  fin_cases i
  · simpa [qDomRaw, Function.update] using qDomF0_edge0 (x 0) (x 1) (x 2)
  · simpa [qDomRaw, Function.update] using qDomF0_edge1 (x 0) (x 1) (x 2)
  · simpa [qDomRaw, Function.update] using qDomF0_edge2 (x 0) (x 1) (x 2)
  · simp [qDomRaw, Function.update]; cases x 3 <;> simp [bInt]
  · simp [qDomRaw, Function.update]; cases x 4 <;> simp [bInt]
  · simp [qDomRaw, Function.update]; cases x 5 <;> simp [bInt]
  · simp [qDomRaw, Function.update]; cases x 6 <;> simp [bInt]
  · simp [qDomRaw, Function.update]; cases x 7 <;> simp [bInt]
  · simp [qDomRaw, Function.update]; cases x 8 <;> simp [bInt]

/-- Explicit scale-2 full-cube integer contraction certificate for `Q_dom`. -/
def qDom_scale2_cert : Counts.Cert qDomL qDomR qDomA qDomB (fun _ => True) 2 where
  value := qDomVal
  pin_mem _ := trivial
  bound x _ j := by
    simp only [qDomVal, qDomB, Nat.mul_one]
    exact clampNat_le 2 _
  boundary c j := by
    fin_cases c <;> fin_cases j <;> decide
  contracts x _ y _ := edges_suffice qDomVal qDomA 2 qDomVal_edge x y

/-- `Q_dom` is a universally valid holographic entropy inequality on every RT graph. -/
theorem qDom_valid {t b : Nat} (g : RTGraph 12 t b) :
    ∑ j : Fin 3, (qDomB j : NNReal) * g.entropy (qDomR j) ≤
      ∑ i : Fin 9, (qDomA i : NNReal) * g.entropy (qDomL i) :=
  qDom_scale2_cert.sound (by omega) g (full_covered g qDomL)

/-- Constructive scale-1 real contraction certificate (`RealCert`) for `Q_dom` obtained by
halving `qDom_scale2_cert`. -/
noncomputable def qDom_realCert :
    RealCert qDomL qDomR (fun i => (qDomA i : NNReal)) (fun j => (qDomB j : NNReal)) where
  value x j := (qDomVal x j : ℝ) / 2
  bounds x j := by
    have hle : qDomVal x j ≤ 2 := clampNat_le 2 _
    have hle' : (qDomVal x j : ℝ) ≤ 2 := by exact_mod_cast hle
    constructor
    · positivity
    · simp only [qDomB, Nat.cast_one, NNReal.coe_one]; linarith
  boundary c j := by
    have hb : qDomVal (pin qDomL c) j = if pin qDomR c j then 2 * qDomB j else 0 :=
      qDom_scale2_cert.boundary c j
    change (qDomVal (pin qDomL c) j : ℝ) / 2 = if pin qDomR c j then ((qDomB j : NNReal) : ℝ) else 0
    rw [hb]
    cases pin qDomR c j <;> simp [qDomB]
  contracts x y := by
    have hc : l1 (qDomVal x) (qDomVal y) ≤ 2 * distance qDomA x y :=
      qDom_scale2_cert.contracts x trivial y trivial
    have hcast : ((l1 (qDomVal x) (qDomVal y) : Nat) : ℝ) ≤ ((2 * distance qDomA x y : Nat) : ℝ) := by
      exact_mod_cast hc
    have hlhs : ∑ j : Fin 3, |(qDomVal x j : ℝ) / 2 - (qDomVal y j : ℝ) / 2| =
        ((l1 (qDomVal x) (qDomVal y) : Nat) : ℝ) / 2 := by
      unfold l1
      rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
      congr 1
      unfold Nat.dist
      by_cases hle : qDomVal x j ≤ qDomVal y j
      · have hleR : (qDomVal x j : ℝ) ≤ (qDomVal y j : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonpos (by linarith)]
        have hz : qDomVal x j - qDomVal y j = 0 := Nat.sub_eq_zero_of_le hle
        rw [hz, Nat.zero_add, Nat.cast_sub hle]; ring
      · have hlt : qDomVal y j ≤ qDomVal x j := Nat.le_of_not_le hle
        have hltR : (qDomVal y j : ℝ) ≤ (qDomVal x j : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        have hz : qDomVal y j - qDomVal x j = 0 := Nat.sub_eq_zero_of_le hlt
        rw [hz, Nat.add_zero, Nat.cast_sub hlt]
    have hrhs : (realDistance (fun i => (qDomA i : NNReal)) x y : ℝ) =
        ((distance qDomA x y : Nat) : ℝ) := by
      unfold realDistance distance
      rw [NNReal.coe_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hlhs, hrhs]
    push_cast at hcast
    linarith

/-- The six domino words `(u₀, u₁, u₂, 0, 0, 0, 0, 0, 0)` that force `2 * a = k`. -/
def qDomW000 : Fin 9 → Bool := ![false, false, false, false, false, false, false, false, false]
def qDomW100 : Fin 9 → Bool := ![true,  false, false, false, false, false, false, false, false]
def qDomW010 : Fin 9 → Bool := ![false, true,  false, false, false, false, false, false, false]
def qDomW001 : Fin 9 → Bool := ![false, false, true,  false, false, false, false, false, false]
def qDomW110 : Fin 9 → Bool := ![true,  true,  false, false, false, false, false, false, false]
def qDomW101 : Fin 9 → Bool := ![true,  false, true,  false, false, false, false, false, false]

theorem qDomW000_realizable : realizable qDomL qDomW000 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem qDomW100_realizable : realizable qDomL qDomW100 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem qDomW010_realizable : realizable qDomL qDomW010 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem qDomW001_realizable : realizable qDomL qDomW001 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem qDomW110_realizable : realizable qDomL qDomW110 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

theorem qDomW101_realizable : realizable qDomL qDomW101 := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

/-- Helper: extract a single `l1` inequality from `C.contracts` between two words at unit
LHS distance `distance qDomA x y = 1`. -/
private lemma qDom_step_bound {k : Nat}
    (C : Counts.Cert qDomL qDomR qDomA qDomB (realizable qDomL) k)
    {x y : Fin 9 → Bool} (hx : realizable qDomL x) (hy : realizable qDomL y)
    (hd : distance qDomA x y = 1) :
    Nat.dist (C.value x 0) (C.value y 0) +
    Nat.dist (C.value x 1) (C.value y 1) +
    Nat.dist (C.value x 2) (C.value y 2) ≤ k := by
  have h := C.contracts x hx y hy
  rw [hd, Nat.mul_one] at h
  unfold l1 at h
  rw [Fin.sum_univ_three] at h
  exact h

private lemma clamp_pair_hi {k y0 y1 y2 : Nat} (hb0 : y0 ≤ k) (hb1 : y1 ≤ k) (hb2 : y2 ≤ k)
    (h1 : Nat.dist y0 k + Nat.dist y1 k + Nat.dist y2 k ≤ k)
    (h2 : Nat.dist y0 k + Nat.dist y1 0 + Nat.dist y2 0 ≤ k) :
    y0 = k ∧ y1 + y2 = k := by
  simp only [Nat.dist] at h1 h2; omega

private lemma clamp_pair_lo {k y0 y1 y2 : Nat} (hb1 : y1 ≤ k) (hb2 : y2 ≤ k)
    (h1 : Nat.dist y0 0 + Nat.dist y1 k + Nat.dist y2 k ≤ k)
    (h2 : Nat.dist y0 0 + Nat.dist y1 0 + Nat.dist y2 0 ≤ k) :
    y0 = 0 ∧ y1 + y2 = k := by
  simp only [Nat.dist] at h1 h2; omega

private lemma dom_step_eq {k a b : Nat} (ha : a ≤ k) (hb : b ≤ k)
    (hm : Nat.dist k 0 + Nat.dist a b + Nat.dist (k - a) (k - b) ≤ k) : a = b := by
  simp only [Nat.dist] at hm; omega

private lemma dom_step_le_left {k a e : Nat} (ha : a ≤ k)
    (hm : Nat.dist k e + Nat.dist a 0 + Nat.dist (k - a) (k - e) ≤ k) : a ≤ e := by
  simp only [Nat.dist] at hm; omega

private lemma dom_step_le_mid {k e c : Nat} (he : e ≤ k) (hc : c ≤ k)
    (hm : Nat.dist e c + Nat.dist 0 (k - c) + Nat.dist (k - e) k ≤ k) : e ≤ c := by
  simp only [Nat.dist] at hm; omega

private lemma dom_step_sum_le {k a c : Nat} (ha : a ≤ k) (hc : c ≤ k)
    (hm : Nat.dist 0 c + Nat.dist a (k - c) + Nat.dist (k - a) k ≤ k) : a + c ≤ k := by
  simp only [Nat.dist] at hm; omega

private lemma dom_step_sum_ge {k a f : Nat} (ha : a ≤ k)
    (hm : Nat.dist k f + Nat.dist a (k - f) + Nat.dist (k - a) 0 ≤ k) : k ≤ a + f := by
  simp only [Nat.dist] at hm; omega

private lemma dom_step_le_right {k f d : Nat} (hf : f ≤ k) (hd : d ≤ k)
    (hm : Nat.dist f d + Nat.dist (k - f) k + Nat.dist 0 (k - d) ≤ k) : f ≤ d := by
  simp only [Nat.dist] at hm; omega

private lemma dom_step_le_back {k a d : Nat} (ha : a ≤ k) (hd : d ≤ k)
    (hm : Nat.dist 0 d + Nat.dist a k + Nat.dist (k - a) (k - d) ≤ k) : d ≤ a := by
  simp only [Nat.dist] at hm; omega

/-- **Main Global `R = 3` Obstruction Theorem (`qDom_even_of_realizable_cert`):**
Every scale-`k` integer contraction certificate for `Q_dom` on `realizable qDomL` forces
`Even k` (`∃ a, k = a + a`). In particular, NO scale-1 integer contraction certificate exists,
even though `Q_dom` is `Mod2Balanced`, has `R = 3`, admits a full-cube scale-1 `RealCert`, and
satisfies 1-point real-to-integer parity rounding (`r3_mod2Balanced_one_step_real_to_counts`). -/
theorem qDom_even_of_realizable_cert {k : Nat}
    (C : Counts.Cert qDomL qDomR qDomA qDomB (realizable qDomL) k) :
    Even k := by
  have hbound : ∀ x, realizable qDomL x → ∀ j : Fin 3, C.value x j ≤ k := by
    intro x hx j; simpa [qDomB] using C.bound x hx j
  have hp : ∀ (c : Fin 12) (j : Fin 3),
      C.value (pin qDomL c) j = if c ∈ qDomR j then k else 0 := by
    intro c j; simpa [qDomB, pin] using C.boundary c j
  -- Pin constraints on the 6 domino words (each at unit LHS distance from its 2 pins)
  have p0 := qDom_step_bound C qDomW000_realizable (C.pin_mem 0) (by decide)
  have p1 := qDom_step_bound C qDomW000_realizable (C.pin_mem 1) (by decide)
  have p2 := qDom_step_bound C qDomW100_realizable (C.pin_mem 2) (by decide)
  have p3 := qDom_step_bound C qDomW100_realizable (C.pin_mem 3) (by decide)
  have p10 := qDom_step_bound C qDomW010_realizable (C.pin_mem 10) (by decide)
  have p11 := qDom_step_bound C qDomW010_realizable (C.pin_mem 11) (by decide)
  have p6 := qDom_step_bound C qDomW001_realizable (C.pin_mem 6) (by decide)
  have p7 := qDom_step_bound C qDomW001_realizable (C.pin_mem 7) (by decide)
  have p4 := qDom_step_bound C qDomW110_realizable (C.pin_mem 4) (by decide)
  have p5 := qDom_step_bound C qDomW110_realizable (C.pin_mem 5) (by decide)
  have p8 := qDom_step_bound C qDomW101_realizable (C.pin_mem 8) (by decide)
  have p9 := qDom_step_bound C qDomW101_realizable (C.pin_mem 9) (by decide)
  simp only [hp,
    show (0 : Fin 12) ∈ qDomR 0 by decide, show (0 : Fin 12) ∈ qDomR 1 by decide,
    show (0 : Fin 12) ∈ qDomR 2 by decide,
    show (1 : Fin 12) ∈ qDomR 0 by decide, show (1 : Fin 12) ∉ qDomR 1 by decide,
    show (1 : Fin 12) ∉ qDomR 2 by decide,
    show (2 : Fin 12) ∉ qDomR 0 by decide, show (2 : Fin 12) ∈ qDomR 1 by decide,
    show (2 : Fin 12) ∈ qDomR 2 by decide,
    show (3 : Fin 12) ∉ qDomR 0 by decide, show (3 : Fin 12) ∉ qDomR 1 by decide,
    show (3 : Fin 12) ∉ qDomR 2 by decide,
    show (4 : Fin 12) ∈ qDomR 0 by decide, show (4 : Fin 12) ∈ qDomR 1 by decide,
    show (4 : Fin 12) ∈ qDomR 2 by decide,
    show (5 : Fin 12) ∉ qDomR 0 by decide, show (5 : Fin 12) ∉ qDomR 1 by decide,
    show (5 : Fin 12) ∈ qDomR 2 by decide,
    show (6 : Fin 12) ∈ qDomR 0 by decide, show (6 : Fin 12) ∈ qDomR 1 by decide,
    show (6 : Fin 12) ∉ qDomR 2 by decide,
    show (7 : Fin 12) ∉ qDomR 0 by decide, show (7 : Fin 12) ∉ qDomR 1 by decide,
    show (7 : Fin 12) ∉ qDomR 2 by decide,
    show (8 : Fin 12) ∈ qDomR 0 by decide, show (8 : Fin 12) ∈ qDomR 1 by decide,
    show (8 : Fin 12) ∈ qDomR 2 by decide,
    show (9 : Fin 12) ∉ qDomR 0 by decide, show (9 : Fin 12) ∈ qDomR 1 by decide,
    show (9 : Fin 12) ∉ qDomR 2 by decide,
    show (10 : Fin 12) ∈ qDomR 0 by decide, show (10 : Fin 12) ∉ qDomR 1 by decide,
    show (10 : Fin 12) ∈ qDomR 2 by decide,
    show (11 : Fin 12) ∉ qDomR 0 by decide, show (11 : Fin 12) ∉ qDomR 1 by decide,
    show (11 : Fin 12) ∉ qDomR 2 by decide,
    ite_true, ite_false] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  -- Step 1: Pin-pair clamping forces each of the 6 domino words onto a 1D anti-diagonal segment
  have ⟨w000_0, w000_sum⟩ := clamp_pair_hi
    (hbound qDomW000 qDomW000_realizable 0)
    (hbound qDomW000 qDomW000_realizable 1)
    (hbound qDomW000 qDomW000_realizable 2) p0 p1
  have ⟨w100_0, w100_sum⟩ := clamp_pair_lo
    (hbound qDomW100 qDomW100_realizable 1)
    (hbound qDomW100 qDomW100_realizable 2) p2 p3
  have ⟨w010_1, w010_sum⟩ := clamp_pair_lo (y0 := C.value qDomW010 1)
    (hbound qDomW010 qDomW010_realizable 0)
    (hbound qDomW010 qDomW010_realizable 2) (by omega) (by omega)
  have ⟨w001_2, w001_sum⟩ := clamp_pair_lo (y0 := C.value qDomW001 2)
    (hbound qDomW001 qDomW001_realizable 0)
    (hbound qDomW001 qDomW001_realizable 1) (by omega) (by omega)
  have ⟨w110_2, w110_sum⟩ := clamp_pair_hi (y0 := C.value qDomW110 2)
    (hbound qDomW110 qDomW110_realizable 2)
    (hbound qDomW110 qDomW110_realizable 0)
    (hbound qDomW110 qDomW110_realizable 1) (by omega) (by omega)
  have ⟨w101_1, w101_sum⟩ := clamp_pair_hi (y0 := C.value qDomW101 1)
    (hbound qDomW101 qDomW101_realizable 1)
    (hbound qDomW101 qDomW101_realizable 0)
    (hbound qDomW101 qDomW101_realizable 2) (by omega) (by omega)
  have w000_2 : C.value qDomW000 2 = k - C.value qDomW000 1 := by omega
  have w100_2 : C.value qDomW100 2 = k - C.value qDomW100 1 := by omega
  have w010_2 : C.value qDomW010 2 = k - C.value qDomW010 0 := by omega
  have w001_1 : C.value qDomW001 1 = k - C.value qDomW001 0 := by omega
  have w110_1 : C.value qDomW110 1 = k - C.value qDomW110 0 := by omega
  have w101_2 : C.value qDomW101 2 = k - C.value qDomW101 0 := by omega
  -- Step 2: Explicit 7-edge cyclic chain of inequalities on the 1D parameters
  have m01 := qDom_step_bound C qDomW000_realizable qDomW100_realizable (by decide)
  have m02 := qDom_step_bound C qDomW000_realizable qDomW010_realizable (by decide)
  have m03 := qDom_step_bound C qDomW000_realizable qDomW001_realizable (by decide)
  have m14 := qDom_step_bound C qDomW100_realizable qDomW110_realizable (by decide)
  have m15 := qDom_step_bound C qDomW100_realizable qDomW101_realizable (by decide)
  have m24 := qDom_step_bound C qDomW010_realizable qDomW110_realizable (by decide)
  have m35 := qDom_step_bound C qDomW001_realizable qDomW101_realizable (by decide)
  rw [w000_0, w000_2, w100_0, w100_2] at m01
  rw [w000_0, w000_2, w010_1, w010_2] at m02
  rw [w000_0, w000_2, w001_2, w001_1] at m03
  rw [w100_0, w100_2, w110_2, w110_1] at m14
  rw [w100_0, w100_2, w101_1, w101_2] at m15
  rw [w010_1, w010_2, w110_2, w110_1] at m24
  rw [w001_2, w001_1, w101_1, w101_2] at m35
  have h_ab := dom_step_eq (hbound qDomW000 qDomW000_realizable 1)
    (hbound qDomW100 qDomW100_realizable 1) m01
  have h_ae := dom_step_le_left (hbound qDomW000 qDomW000_realizable 1) m02
  have h_ec := dom_step_le_mid (hbound qDomW010 qDomW010_realizable 0)
    (hbound qDomW110 qDomW110_realizable 0) m24
  have h_ca := dom_step_sum_le (hbound qDomW100 qDomW100_realizable 1)
    (hbound qDomW110 qDomW110_realizable 0) m14
  have h_af := dom_step_sum_ge (hbound qDomW000 qDomW000_realizable 1) m03
  have h_fd := dom_step_le_right (hbound qDomW001 qDomW001_realizable 0)
    (hbound qDomW101 qDomW101_realizable 0) m35
  have h_da := dom_step_le_back (hbound qDomW100 qDomW100_realizable 1)
    (hbound qDomW101 qDomW101_realizable 0) m15
  refine ⟨C.value qDomW000 1, ?_⟩
  omega

/-- Full-cube corollary: every full-cube scale-`k` `Counts.Cert` for `Q_dom` forces `Even k`. -/
theorem qDom_even_of_full_cert {k : Nat}
    (C : Counts.Cert qDomL qDomR qDomA qDomB (fun _ => True) k) :
    Even k :=
  qDom_even_of_realizable_cert
    { value := C.value
      pin_mem := pin_mem_realizable qDomL
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial }

/-- Unconditional scale-1 impossibility on `realizable qDomL` (and hence on the full cube). -/
theorem qDom_no_scale1_realizable :
    ¬ Nonempty (Counts.Cert qDomL qDomR qDomA qDomB (realizable qDomL) 1) := by
  rintro ⟨C⟩
  have h := qDom_even_of_realizable_cert C
  rcases h with ⟨a, ha⟩
  omega

/-- Exact full-cube contraction spectrum of `Q_dom`: `Spec(Q_dom) = 2ℕ`. -/
theorem qDom_spectrum_eq_even (k : Nat) :
    Nonempty (Counts.Cert qDomL qDomR qDomA qDomB (fun _ => True) k) ↔ Even k := by
  constructor
  · rintro ⟨C⟩; exact qDom_even_of_full_cert C
  · rintro ⟨m, rfl⟩
    have hm : m + m = m * 2 := by omega
    rw [hm]
    exact ⟨qDom_scale2_cert.scale m⟩

/-- Exact realizable-domain contraction spectrum of `Q_dom`: `Spec^A(Q_dom) = 2ℕ`. -/
theorem qDom_realizable_spectrum_eq_even (k : Nat) :
    Nonempty (Counts.Cert qDomL qDomR qDomA qDomB (realizable qDomL) k) ↔ Even k := by
  constructor
  · rintro ⟨C⟩; exact qDom_even_of_realizable_cert C
  · rintro ⟨m, rfl⟩
    have hm : m + m = m * 2 := by omega
    rw [hm]
    let C2 := qDom_scale2_cert.scale m
    exact ⟨{ value := C2.value
             pin_mem := pin_mem_realizable qDomL
             bound := fun x _ j => C2.bound x trivial j
             boundary := C2.boundary
             contracts := fun x _ y _ => C2.contracts x trivial y trivial }⟩

/-! ## Section 3 · Bonus `R = 4` Deep-Hole Companion (`bonusR4`) -/

/-- Laminar singleton LHS regions (`p = 8`, `L = 8`). -/
def bonusR4L : Fin 8 → Finset (Fin 8) := fun i => {i}

/-- RHS regions (`p = 8`, `R = 4`) whose 8 pins are the 8 even-parity corners of `{0,1}⁴`. -/
def bonusR4R : Fin 4 → Finset (Fin 8)
  | 0 => {1, 2, 3, 7}
  | 1 => {1, 4, 5, 7}
  | 2 => {2, 4, 6, 7}
  | 3 => {3, 5, 6, 7}

/-- Uniform even LHS weights `a ≡ 2`. -/
def bonusR4A : Fin 8 → Nat := fun _ => 2

/-- Unit RHS weights `b' ≡ 1`. -/
def bonusR4B : Fin 4 → Nat := fun _ => 1

/-- `bonusR4` is `Mod2Balanced`. -/
theorem bonusR4_mod2Balanced : Mod2Balanced bonusR4L bonusR4R bonusR4A bonusR4B := by
  intro c
  fin_cases c <;> decide

/-- Pre-clamped integer map for the scale-2 certificate of `bonusR4`. -/
def bonusR4Raw (x : Fin 8 → Bool) (j : Fin 4) : Int :=
  1 + ∑ r : Fin 8, if x r then (if r ∈ bonusR4R j then (1 : Int) else -1) else 0

/-- Explicit full-cube scale-2 integer contraction map for `bonusR4`. -/
def bonusR4Val (x : Fin 8 → Bool) (j : Fin 4) : Nat :=
  clampNat 2 (bonusR4Raw x j)

private lemma bonusR4Raw_edge_coord (x : Fin 8 → Bool) (i : Fin 8) (j : Fin 4) :
    (bonusR4Raw x j - bonusR4Raw (Function.update x i (!(x i))) j).natAbs = 1 := by
  unfold bonusR4Raw
  have hsub :
      (1 + ∑ r : Fin 8, if x r then (if r ∈ bonusR4R j then (1 : Int) else -1) else 0) -
      (1 + ∑ r : Fin 8, if Function.update x i (!(x i)) r then
          (if r ∈ bonusR4R j then (1 : Int) else -1) else 0) =
      ∑ r : Fin 8,
        ((if x r then (if r ∈ bonusR4R j then (1 : Int) else -1) else 0) -
         (if Function.update x i (!(x i)) r then
           (if r ∈ bonusR4R j then (1 : Int) else -1) else 0)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hsub, Finset.sum_eq_single i]
  · simp only [Function.update_self]
    cases hx : x i <;> by_cases hmem : i ∈ bonusR4R j <;> simp [hmem]
  · intro r _ hri
    simp [Function.update_of_ne hri]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every unit hypercube edge of `{0,1}⁸` expands `bonusR4Val` by at most `4 = 2 * bonusR4A i`. -/
theorem bonusR4Val_edge (x : Fin 8 → Bool) (i : Fin 8) :
    l1 (bonusR4Val x) (bonusR4Val (Function.update x i (!(x i)))) ≤ 2 * bonusR4A i := by
  unfold l1 bonusR4Val bonusR4A
  have hle : ∑ j : Fin 4, Nat.dist (clampNat 2 (bonusR4Raw x j))
        (clampNat 2 (bonusR4Raw (Function.update x i (!(x i))) j)) ≤
      ∑ j : Fin 4, (bonusR4Raw x j - bonusR4Raw (Function.update x i (!(x i))) j).natAbs :=
    Finset.sum_le_sum fun j _ => clampNat_dist 2 _ _
  have heq : ∑ j : Fin 4, (bonusR4Raw x j - bonusR4Raw (Function.update x i (!(x i))) j).natAbs = 4 := by
    simp [bonusR4Raw_edge_coord]
  omega

/-- Explicit scale-2 full-cube integer contraction certificate for `bonusR4`. -/
def bonusR4_scale2_cert : Counts.Cert bonusR4L bonusR4R bonusR4A bonusR4B (fun _ => True) 2 where
  value := bonusR4Val
  pin_mem _ := trivial
  bound x _ j := by
    simp only [bonusR4Val, bonusR4B, Nat.mul_one]
    exact clampNat_le 2 _
  boundary c j := by
    fin_cases c <;> fin_cases j <;> decide
  contracts x _ y _ := edges_suffice bonusR4Val bonusR4A 2 bonusR4Val_edge x y

/-- `bonusR4` is universally valid on all RT graphs. -/
theorem bonusR4_valid {t b : Nat} (g : RTGraph 8 t b) :
    ∑ j : Fin 4, (bonusR4B j : NNReal) * g.entropy (bonusR4R j) ≤
      ∑ i : Fin 8, (bonusR4A i : NNReal) * g.entropy (bonusR4L i) :=
  bonusR4_scale2_cert.sound (by omega) g (full_covered g bonusR4L)

/-- Every scale-`k` certificate for `bonusR4` on `realizable bonusR4L` forces `Even k` at the
all-false word `0⁸` (which lies at `a`-distance `2` from all 8 even-parity corner pins). -/
theorem bonusR4_even_of_realizable_cert {k : Nat}
    (C : Counts.Cert bonusR4L bonusR4R bonusR4A bonusR4B (realizable bonusR4L) k) :
    Even k := by
  let z : Fin 8 → Bool := fun _ => false
  have hz : realizable bonusR4L z := allFalse_realizable bonusR4L
  have hpin : ∀ c : Fin 8,
      Nat.dist (C.value z 0) (if c ∈ bonusR4R 0 then k else 0) +
      Nat.dist (C.value z 1) (if c ∈ bonusR4R 1 then k else 0) +
      Nat.dist (C.value z 2) (if c ∈ bonusR4R 2 then k else 0) +
      Nat.dist (C.value z 3) (if c ∈ bonusR4R 3 then k else 0) ≤ 2 * k := by
    intro c
    have hd : distance bonusR4A z (pin bonusR4L c) = 2 := by fin_cases c <;> decide
    have hc := C.contracts z hz (pin bonusR4L c) (C.pin_mem c)
    rw [hd] at hc
    unfold l1 at hc
    rw [Fin.sum_univ_four] at hc
    have hb : ∀ j, C.value (pin bonusR4L c) j = if c ∈ bonusR4R j then k else 0 := by
      intro j; simpa [bonusR4B, pin] using C.boundary c j
    simp only [hb] at hc
    omega
  have h0 := hpin 0; have h1 := hpin 1; have h2 := hpin 2; have h3 := hpin 3
  have h4 := hpin 4; have h5 := hpin 5; have h6 := hpin 6; have h7 := hpin 7
  have b0 : C.value z 0 ≤ k := by simpa [bonusR4B] using C.bound z hz 0
  have b1 : C.value z 1 ≤ k := by simpa [bonusR4B] using C.bound z hz 1
  have b2 : C.value z 2 ≤ k := by simpa [bonusR4B] using C.bound z hz 2
  have b3 : C.value z 3 ≤ k := by simpa [bonusR4B] using C.bound z hz 3
  simp only [bonusR4R, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, or_false,
    or_true, ite_true, ite_false, Nat.dist] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨C.value z 0, ?_⟩
  omega

/-- Direct scale-1 impossibility for `bonusR4`, matching `r4_one_point_real_to_int_fails`. -/
theorem bonusR4_no_scale1_realizable :
    ¬ Nonempty (Counts.Cert bonusR4L bonusR4R bonusR4A bonusR4B (realizable bonusR4L) 1) := by
  rintro ⟨C⟩
  have h := bonusR4_even_of_realizable_cert C
  rcases h with ⟨a, ha⟩
  omega

/-- Exact full-cube contraction spectrum of `bonusR4`: `Spec(bonusR4) = 2ℕ`. -/
theorem bonusR4_spectrum_eq_even (k : Nat) :
    Nonempty (Counts.Cert bonusR4L bonusR4R bonusR4A bonusR4B (fun _ => True) k) ↔ Even k := by
  constructor
  · rintro ⟨C⟩
    exact bonusR4_even_of_realizable_cert
      { value := C.value
        pin_mem := pin_mem_realizable bonusR4L
        bound := fun x _ j => C.bound x trivial j
        boundary := C.boundary
        contracts := fun x _ y _ => C.contracts x trivial y trivial }
  · rintro ⟨m, rfl⟩
    have hm : m + m = m * 2 := by omega
    rw [hm]
    exact ⟨bonusR4_scale2_cert.scale m⟩

/-- Exact realizable-domain contraction spectrum of `bonusR4`: `Spec^A(bonusR4) = 2ℕ`. -/
theorem bonusR4_realizable_spectrum_eq_even (k : Nat) :
    Nonempty (Counts.Cert bonusR4L bonusR4R bonusR4A bonusR4B (realizable bonusR4L) k) ↔ Even k := by
  constructor
  · rintro ⟨C⟩; exact bonusR4_even_of_realizable_cert C
  · rintro ⟨m, rfl⟩
    have hm : m + m = m * 2 := by omega
    rw [hm]
    let C2 := bonusR4_scale2_cert.scale m
    exact ⟨{ value := C2.value
             pin_mem := pin_mem_realizable bonusR4L
             bound := fun x _ j => C2.bound x trivial j
             boundary := C2.boundary
             contracts := fun x _ y _ => C2.contracts x trivial y trivial }⟩

/-! ## Section 4 · Lossless Reynolds Orbit-Flatness Soundness -/

section ReynoldsOrbitFlatness

variable {d m : Nat}

/-- Coordinatewise rational Reynolds orbit average over a finite permutation set `G`. -/
def reynoldsAvg (G : Finset (Equiv.Perm (Fin d))) (x : Fin d → Int) (i : Fin d) : ℚ :=
  (∑ g ∈ G, (x (g i) : ℚ)) / (G.card : ℚ)

/-- Any `G`-invariant linear functional `c` has the exact same value on `reynoldsAvg G x`
as on `x` itself (lossless invariance, independent of orbit sizes). -/
theorem reynoldsAvg_dot_eq (G : Finset (Equiv.Perm (Fin d))) (hG : G.Nonempty)
    (c : Fin d → Int) (hc : ∀ g ∈ G, ∀ i : Fin d, c (g i) = c i)
    (x : Fin d → Int) :
    (∑ i : Fin d, (c i : ℚ) * reynoldsAvg G x i) =
      ((∑ i : Fin d, c i * x i : Int) : ℚ) := by
  have hcard : (G.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hG)
  have hsum :
      ∑ i : Fin d, (c i : ℚ) * (∑ g ∈ G, (x (g i) : ℚ)) =
        (G.card : ℚ) * ∑ i : Fin d, (c i : ℚ) * (x i : ℚ) := by
    calc
      ∑ i : Fin d, (c i : ℚ) * (∑ g ∈ G, (x (g i) : ℚ))
          = ∑ i : Fin d, ∑ g ∈ G, (c i : ℚ) * (x (g i) : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ g ∈ G, ∑ i : Fin d, (c i : ℚ) * (x (g i) : ℚ) := Finset.sum_comm
      _ = ∑ g ∈ G, ∑ i : Fin d, (c i : ℚ) * (x i : ℚ) := by
            refine Finset.sum_congr rfl fun g hg => ?_
            calc
              ∑ i : Fin d, (c i : ℚ) * (x (g i) : ℚ)
                  = ∑ i : Fin d, (c (g i) : ℚ) * (x (g i) : ℚ) := by
                    refine Finset.sum_congr rfl fun i _ => by rw [hc g hg i]
              _ = ∑ i : Fin d, (c i : ℚ) * (x i : ℚ) :=
                    Equiv.sum_comp g (fun j => (c j : ℚ) * (x j : ℚ))
      _ = (G.card : ℚ) * ∑ i : Fin d, (c i : ℚ) * (x i : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have havg :
      ∑ i : Fin d, (c i : ℚ) * reynoldsAvg G x i =
        (∑ i : Fin d, (c i : ℚ) * (∑ g ∈ G, (x (g i) : ℚ))) / (G.card : ℚ) := by
    unfold reynoldsAvg
    simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [havg, hsum, mul_div_cancel_left₀ _ hcard]
  push_cast
  rfl

/-- Rational polytope defined by `A y ≤ b`. -/
def InPolytope (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (y : Fin d → ℚ) : Prop :=
  ∀ r : Fin m, ∑ i : Fin d, A r i * y i ≤ b r

/-- If every `G`-orbit image `x ∘ g` satisfies the linear system `A y ≤ b`, then the Reynolds
orbit average `reynoldsAvg G x` satisfies `A y ≤ b`. -/
theorem reynoldsAvg_mem_polytope (G : Finset (Equiv.Perm (Fin d))) (hG : G.Nonempty)
    (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (x : Fin d → Int)
    (horbit : ∀ g ∈ G, InPolytope A b (fun i => (x (g i) : ℚ))) :
    InPolytope A b (reynoldsAvg G x) := by
  intro r
  have hcard_pos : (0 : ℚ) < (G.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hG)
  have hsum_le :
      ∑ g ∈ G, ∑ i : Fin d, A r i * (x (g i) : ℚ) ≤ (G.card : ℚ) * b r := by
    calc
      ∑ g ∈ G, ∑ i : Fin d, A r i * (x (g i) : ℚ)
          ≤ ∑ _g ∈ G, b r := Finset.sum_le_sum fun g hg => horbit g hg r
      _ = (G.card : ℚ) * b r := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrewrite :
      ∑ i : Fin d, A r i * reynoldsAvg G x i =
        (∑ g ∈ G, ∑ i : Fin d, A r i * (x (g i) : ℚ)) / (G.card : ℚ) := by
    unfold reynoldsAvg
    rw [Finset.sum_comm]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hrewrite]
  exact (div_le_iff₀ hcard_pos).mpr (by simpa [mul_comm] using hsum_le)

/-- **Lossless Reynolds Orbit-Flatness Refutation Soundness (`reynolds_orbit_empty_slab_sound`):**
If `S ⊆ ℤ^d` is `G`-invariant and contained in `P = {A y ≤ b}`, and a `G`-invariant integer
covector `c` lies strictly inside an open integer slab `(k, k + 1)` on the Reynolds-fixed
polytope `P^G`, then `S` contains NO integer points. -/
theorem reynolds_orbit_empty_slab_sound
    (G : Finset (Equiv.Perm (Fin d))) (hG : G.Nonempty)
    (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ)
    (S : (Fin d → Int) → Prop)
    (hSG : ∀ x, S x → ∀ g ∈ G, InPolytope A b (fun i => (x (g i) : ℚ)))
    (c : Fin d → Int) (hc : ∀ g ∈ G, ∀ i : Fin d, c (g i) = c i)
    (k : Int)
    (hslab : ∀ y : Fin d → ℚ, InPolytope A b y →
      (∀ g ∈ G, ∀ i : Fin d, y (g i) = y i) →
      (k : ℚ) < (∑ i : Fin d, (c i : ℚ) * y i) ∧
      (∑ i : Fin d, (c i : ℚ) * y i) < ((k + 1 : Int) : ℚ))
    (hG_group : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) :
    ∀ x : Fin d → Int, ¬ S x := by
  intro x hx
  have havg_mem : InPolytope A b (reynoldsAvg G x) :=
    reynoldsAvg_mem_polytope G hG A b x (hSG x hx)
  have havg_inv : ∀ g ∈ G, ∀ i : Fin d, reynoldsAvg G x (g i) = reynoldsAvg G x i := by
    intro g hg i
    unfold reynoldsAvg
    congr 1
    have hinj : ∀ a ∈ G, ∀ b ∈ G, a * g = b * g → a = b := fun _ _ _ _ h => mul_right_cancel h
    have himg : G.image (· * g) = G := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        exact hG_group a ha g hg
      · rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)]
    rfl
  obtain ⟨hlo, hhi⟩ := hslab (reynoldsAvg G x) havg_mem havg_inv
  rw [reynoldsAvg_dot_eq G hG c hc x] at hlo hhi
  have hlo' : k < ∑ i : Fin d, c i * x i := by exact_mod_cast hlo
  have hhi' : ∑ i : Fin d, c i * x i < k + 1 := by exact_mod_cast hhi
  omega

/-- **Lossless Reynolds Orbit-Flatness Hyperplane Collapse Soundness
(`reynolds_orbit_singleton_slab_sound`):**
If `c · y ∈ (k - 1, k + 1)` on the Reynolds-fixed polytope `P^G` for a `G`-invariant integer
covector `c`, then EVERY integer point `x ∈ S` satisfies the exact equality `c · x = k`. -/
theorem reynolds_orbit_singleton_slab_sound
    (G : Finset (Equiv.Perm (Fin d))) (hG : G.Nonempty)
    (A : Fin m → Fin d → ℚ) (b : Fin m → ℚ)
    (S : (Fin d → Int) → Prop)
    (hSG : ∀ x, S x → ∀ g ∈ G, InPolytope A b (fun i => (x (g i) : ℚ)))
    (c : Fin d → Int) (hc : ∀ g ∈ G, ∀ i : Fin d, c (g i) = c i)
    (k : Int)
    (hslab : ∀ y : Fin d → ℚ, InPolytope A b y →
      (∀ g ∈ G, ∀ i : Fin d, y (g i) = y i) →
      ((k - 1 : Int) : ℚ) < (∑ i : Fin d, (c i : ℚ) * y i) ∧
      (∑ i : Fin d, (c i : ℚ) * y i) < ((k + 1 : Int) : ℚ))
    (hG_group : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) :
    ∀ x : Fin d → Int, S x → ∑ i : Fin d, c i * x i = k := by
  intro x hx
  have havg_mem : InPolytope A b (reynoldsAvg G x) :=
    reynoldsAvg_mem_polytope G hG A b x (hSG x hx)
  have havg_inv : ∀ g ∈ G, ∀ i : Fin d, reynoldsAvg G x (g i) = reynoldsAvg G x i := by
    intro g hg i
    unfold reynoldsAvg
    congr 1
    have hinj : ∀ a ∈ G, ∀ b ∈ G, a * g = b * g → a = b := fun _ _ _ _ h => mul_right_cancel h
    have himg : G.image (· * g) = G := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        exact hG_group a ha g hg
      · rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a ha b hb hab => hinj a ha b hb hab)]
    rfl
  obtain ⟨hlo, hhi⟩ := hslab (reynoldsAvg G x) havg_mem havg_inv
  rw [reynoldsAvg_dot_eq G hG c hc x] at hlo hhi
  have hlo' : k - 1 < ∑ i : Fin d, c i * x i := by exact_mod_cast hlo
  have hhi' : ∑ i : Fin d, c i * x i < k + 1 := by exact_mod_cast hhi
  omega

end ReynoldsOrbitFlatness

end Emergence.R3GlobalObstruction
