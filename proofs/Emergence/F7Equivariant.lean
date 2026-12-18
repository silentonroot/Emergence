module

public import Emergence.F7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring


/-! # Equivariant F7 maps and the scale

* `Counts.Cert.add`: certificates at scales k and k' on the same domain add to one at scale
  k + k'. Equivariance is preserved (`Cert.add_equivariant`), so the admissible scales, plain
  or equivariant, are closed under addition (`scales_add`, `equivariant_scales_add`).
* `Counts.den_dvd_of_unique`: if a rational system at scale k has the single solution k • v
  and an integer solution, then every denominator of v divides k.
* `F7.three_dvd_of_rotation_invariant`: an integer F7 map at scale k on a domain containing the
  word `ustar`, whose value at `ustar` is invariant under the rotation `rho` of the output
  terms, has 3 ∣ k. `F7.three_dvd_of_equivariant` specializes this to maps equivariant under
  the rotation (`rot`, `rho`).
* `F7.rotation_symmetry`: the rotation comes from the colour permutation
  B → D → F → B, C → E → G → C, fixes A and O, and preserves the F7 data. `F7.rot_ustar`:
  it fixes `ustar`.

* `F7.two_dvd_of_local`, `F7.two_dvd_of_equivariant`: an integer F7 map at scale k on a domain
  containing `w0`, `w1` and `w2 = rotS w1`, whose values at `w0` and `w1` are invariant under the
  involution `rhoTau` ((BD)(CE)) and whose value at `w2` is the `rhoS`-transport ((BF)(CG)) of
  its value at `w1`, has 2 ∣ k. The proof adds two exact LP certificates explicitly
  (`pair_arith`), using only the pins E, F and O.
* `F7.six_dvd_of_equivariant`: equivariance under the rotation and both involutions, on a domain
  containing `ustar`, `w0`, `w1` and `w2`, gives 6 ∣ k.
* `F7.involution_symmetry`, `rotT_w0`, `rotT_w1`, `rotS_w1`: both involutions are symmetries of
  F7 fixing A and O; `rotT` fixes `w0` and `w1`, and `rotS` sends `w1` to `w2`.

`Cert.Equivariant` covers one pair (σ, ρ) and does not require D to be σ-invariant; the theorems
only evaluate it at the words named in their hypotheses.

This concerns equivariant maps only. It says nothing about `F7.UnscaledFullCube`. -/

@[expose] public section

namespace Emergence.Counts
open Weighted

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}

theorem l1_add_le (u u' v v' : J → Nat) :
    l1 (fun j => u j + u' j) (fun j => v j + v' j) ≤ l1 u v + l1 u' v' := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Nat.dist]
  omega

/-- Adding two certificates on the same domain. -/
def Cert.add {k k' : Nat} (C : Cert L R a b' D k) (C' : Cert L R a b' D k') :
    Cert L R a b' D (k + k') where
  value x j := C.value x j + C'.value x j
  pin_mem := C.pin_mem
  bound x hx j := by
    have h1 := C.bound x hx j
    have h2 := C'.bound x hx j
    rw [Nat.add_mul]
    omega
  boundary c j := by
    rw [C.boundary, C'.boundary]
    split <;> simp [Nat.add_mul]
  contracts x hx y hy := by
    have h := l1_add_le (C.value x) (C'.value x) (C.value y) (C'.value y)
    have h1 := C.contracts x hx y hy
    have h2 := C'.contracts x hx y hy
    rw [Nat.add_mul]
    omega

/-- Equivariance under one pair: a word map `σ` and an output-term map `ρ`, at every word of `D`.
It does not require `σ` to map `D` into itself, so on a domain that is not `σ`-invariant it also
constrains the values of the total function `value` off `D`. -/
def Cert.Equivariant {k : Nat} (C : Cert L R a b' D k) (σ : (I → Bool) → (I → Bool))
    (ρ : J → J) : Prop :=
  ∀ x, D x → ∀ j, C.value (σ x) (ρ j) = C.value x j

theorem Cert.add_equivariant {k k' : Nat} {C : Cert L R a b' D k} {C' : Cert L R a b' D k'}
    {σ : (I → Bool) → (I → Bool)} {ρ : J → J} (h : C.Equivariant σ ρ) (h' : C'.Equivariant σ ρ) :
    (C.add C').Equivariant σ ρ := by
  intro x hx j
  show C.value (σ x) (ρ j) + C'.value (σ x) (ρ j) = C.value x j + C'.value x j
  rw [h x hx j, h' x hx j]

/-- **Additive closure of scales.** -/
theorem scales_add {k k' : Nat} (h : Nonempty (Cert L R a b' D k))
    (h' : Nonempty (Cert L R a b' D k')) : Nonempty (Cert L R a b' D (k + k')) :=
  ⟨h.some.add h'.some⟩

/-- **Additive closure of equivariant scales.** -/
theorem equivariant_scales_add {k k' : Nat} {σ : (I → Bool) → (I → Bool)} {ρ : J → J}
    (h : ∃ C : Cert L R a b' D k, C.Equivariant σ ρ)
    (h' : ∃ C : Cert L R a b' D k', C.Equivariant σ ρ) :
    ∃ C : Cert L R a b' D (k + k'), C.Equivariant σ ρ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  exact ⟨C.add C', Cert.add_equivariant hC hC'⟩

/-- If `k * q` is an integer, the denominator of `q` divides `k`. -/
theorem den_dvd_of_mul_eq_int {q : ℚ} {k : ℕ} {z : ℤ} (h : (k : ℚ) * q = z) : q.den ∣ k := by
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hq : q * q.den = q.num := Rat.mul_den_eq_num q
  have h2 : ((k : ℤ) * q.num : ℚ) = ((z * q.den : ℤ) : ℚ) := by
    push_cast
    rw [← hq, ← h]
    ring
  have h3 : (k : ℤ) * q.num = z * q.den := by exact_mod_cast h2
  have h4 : (q.den : ℤ) ∣ (k : ℤ) * q.num := ⟨z, by rw [h3]; ring⟩
  have h5 : q.den ∣ k * q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h4
    simpa [Int.natAbs_mul] using this
  exact Nat.Coprime.dvd_of_dvd_mul_right q.reduced.symm h5

/-- **Denominator obstruction.** If every rational solution of a system `S` at scale `k` is
`k • v`, and the system has an integer solution, then every denominator of `v` divides `k`. -/
theorem den_dvd_of_unique {n : Type} (S : (n → ℚ) → Prop) (v : n → ℚ) (k : ℕ)
    (huniq : ∀ x, S x → x = fun i => (k : ℚ) * v i) (x : n → ℤ) (hx : S fun i => (x i : ℚ)) :
    ∀ i, (v i).den ∣ k := by
  intro i
  have := congrFun (huniq _ hx) i
  exact den_dvd_of_mul_eq_int this.symm

end Emergence.Counts

namespace Emergence.F7
open Weighted Counts

/-- The word with input terms ABC, ADE, AFG, ABEG, ACDG, ACEF (indices 0, 1, 2, 11, 12, 13). -/
def ustar : X :=
  ![true, true, true, false, false, false, false, false, false, false, false, true, true, true,
    false, false, false, false, false, false]

/-- The colour rotation B → D → F → B, C → E → G → C, fixing A and O. -/
def sigma : Fin 8 → Fin 8 := ![0, 3, 4, 5, 6, 1, 2, 7]

/-- Its action on input terms: `L (piT i)` is the image of `L i`. -/
def piT : Fin 20 → Fin 20 := ![1, 2, 0, 3, 7, 4, 8, 5, 9, 6, 10, 12, 13, 11, 16, 14, 15, 19, 17, 18]

/-- The inverse of `piT`. -/
def piInv : Fin 20 → Fin 20 := ![2, 0, 1, 3, 5, 7, 9, 4, 6, 8, 10, 13, 11, 12, 15, 16, 14, 18, 19, 17]

/-- Its action on output terms: `R (rho j)` is the image of `R j`. -/
def rho : Fin 24 → Fin 24 :=
  ![2, 3, 4, 5, 0, 1, 7, 8, 6, 13, 11, 14, 9, 12, 10, 17, 15, 16, 18, 21, 19, 20, 22, 23]

/-- The induced map on words: `(rot x) (piT i) = x i`. -/
def rot (x : X) : X := fun i => x (piInv i)

/-- The rotation is a symmetry of F7: it permutes the input and output terms as the colour
permutation `sigma` does, fixes A and O, preserves both coefficient vectors, sends each pin to
the pin of the image colour, and `piInv` inverts `piT`. -/
theorem rotation_symmetry :
    (∀ i, L (piT i) = (L i).image sigma) ∧ (∀ j, R (rho j) = (R j).image sigma) ∧
    sigma 0 = 0 ∧ sigma 7 = 7 ∧
    (∀ i, alpha (piT i) = alpha i) ∧ (∀ j, beta (rho j) = beta j) ∧
    (∀ i, piInv (piT i) = i) ∧ (∀ i, piT (piInv i) = i) ∧
    (∀ c, rot (pin L c) = pin L (sigma c)) := by
  refine ⟨by decide, by decide, rfl, rfl, by decide, by decide, by decide, by decide, ?_⟩
  intro c
  funext i
  revert c i
  decide

theorem rot_ustar : rot ustar = ustar := by
  funext i
  revert i
  decide

/-- Pin values, as vectors of multipliers of `k`. -/
def pinA : Fin 24 → Nat := ![0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 0, 0, 0, 0, 2]
def pinC : Fin 24 → Nat := ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 1, 3, 1, 1, 0, 4, 2]

theorem pin_values {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k) (j : Fin 24) :
    C.value (pin L 0) j = k * pinA j ∧ C.value (pin L 2) j = k * pinC j ∧
      C.value (pin L 7) j = 0 := by
  rw [C.boundary, C.boundary, C.boundary]
  fin_cases j <;> simp [pin, R, beta, pinA, pinC]

theorem ustar_geodesics :
    distance alpha (pin L 0) ustar + distance alpha ustar (pin L 7) =
        distance alpha (pin L 0) (pin L 7) ∧
      distance alpha (pin L 0) ustar + distance alpha ustar (pin L 2) =
        distance alpha (pin L 0) (pin L 2) ∧
      distance alpha (pin L 0) ustar = 2 ∧ distance alpha ustar (pin L 7) = 12 ∧
      distance alpha ustar (pin L 2) = 20 := by
  decide

theorem univ24 : (Finset.univ : Finset (Fin 24)) =
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
  decide

theorem sum24 (f : Fin 24 → Nat) : ∑ j, f j =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 +
      f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  rw [Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp

theorem dist_mul_zero_left (n k : Nat) : Nat.dist (k * 0) n = n := by
  simp [Nat.dist]

theorem dist_mul_zero_right (n k : Nat) : Nat.dist n (k * 0) = n := by
  simp [Nat.dist]

theorem dist_add_of_le_left {n k c : Nat} (h : n ≤ k * c) : Nat.dist (k * c) n + n = k * c := by
  unfold Nat.dist; omega

theorem dist_add_of_le_right {n k c : Nat} (h : n ≤ k * c) : Nat.dist n (k * c) + n = k * c := by
  unfold Nat.dist; omega

theorem three_dvd_of_three_mul {x k : Nat} (h : 3 * x = 4 * k) : 3 ∣ k := by omega

set_option linter.unusedVariables false in
/-- The arithmetic of the derivation: bounds, orbit equalities and the three exact distances
to the pins A, C and O force `3 ∣ k`. -/
theorem ustar_arith (k x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 a6 a7 a8 a15 a16 a17 a18 a23 c1 c11 c12 c17 c18 c19 c20 c22 c23 : Nat)
    (b0 : x0 ≤ k * 3) (b1 : x1 ≤ k * 2) (b2 : x2 ≤ k * 3) (b3 : x3 ≤ k * 2) (b4 : x4 ≤ k * 3) (b5 : x5 ≤ k * 2) (b6 : x6 ≤ k * 2) (b7 : x7 ≤ k * 2) (b8 : x8 ≤ k * 2) (b9 : x9 ≤ k * 3) (b10 : x10 ≤ k * 3) (b11 : x11 ≤ k * 3) (b12 : x12 ≤ k * 3) (b13 : x13 ≤ k * 3) (b14 : x14 ≤ k * 3) (b15 : x15 ≤ k * 1) (b16 : x16 ≤ k * 1) (b17 : x17 ≤ k * 1) (b18 : x18 ≤ k * 3) (b19 : x19 ≤ k * 1) (b20 : x20 ≤ k * 1) (b21 : x21 ≤ k * 1) (b22 : x22 ≤ k * 4) (b23 : x23 ≤ k * 2) (r0 : x2 = x0) (r1 : x3 = x1) (r2 : x4 = x2) (r3 : x5 = x3) (r4 : x0 = x4) (r5 : x1 = x5) (r6 : x7 = x6) (r7 : x8 = x7) (r8 : x6 = x8) (r9 : x13 = x9) (r10 : x11 = x10) (r11 : x14 = x11) (r12 : x9 = x12) (r13 : x12 = x13) (r14 : x10 = x14) (r15 : x17 = x15) (r16 : x15 = x16) (r17 : x16 = x17) (r19 : x21 = x19) (r20 : x19 = x20) (r21 : x20 = x21) (ta6 : a6 + x6 = k * 2) (ta7 : a7 + x7 = k * 2) (ta8 : a8 + x8 = k * 2) (ta15 : a15 + x15 = k * 1) (ta16 : a16 + x16 = k * 1) (ta17 : a17 + x17 = k * 1) (ta18 : a18 + x18 = k * 3) (ta23 : a23 + x23 = k * 2) (tc1 : c1 + x1 = k * 2) (tc11 : c11 + x11 = k * 3) (tc12 : c12 + x12 = k * 3) (tc17 : c17 + x17 = k * 1) (tc18 : c18 + x18 = k * 3) (tc19 : c19 + x19 = k * 1) (tc20 : c20 + x20 = k * 1) (tc22 : c22 + x22 = k * 4) (tc23 : c23 + x23 = k * 2)
    (hA : x0 + x1 + x2 + x3 + x4 + x5 + a6 + a7 + a8 + x9 + x10 + x11 + x12 + x13 + x14 + a15 + a16 + a17 + a18 + x19 + x20 + x21 + x22 + a23 = k * 2) (hC : x0 + c1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + c11 + c12 + x13 + x14 + x15 + x16 + c17 + c18 + c19 + c20 + x21 + c22 + c23 = k * 20) (hO : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 + x17 + x18 + x19 + x20 + x21 + x22 + x23 = k * 12) : 3 ∣ k := by
  have z : x0 + x1 + x2 + x3 + x4 + x5 + x9 + x10 + x11 + x12 + x13 + x14 + x19 + x20 + x21 + x22 = 0 := by linarith
  have hf : x15 = k := by linarith
  have hc : 3 * x6 = 4 * k := by linarith
  exact three_dvd_of_three_mul hc


/-- **Divisibility by three.** An integer F7 map at scale `k` on any domain containing `ustar`,
whose value at `ustar` is invariant under the rotation of the output terms, has `3 ∣ k`. -/
theorem three_dvd_of_rotation_invariant {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k)
    (hu : D ustar) (hrot : ∀ j, C.value ustar (rho j) = C.value ustar j) : 3 ∣ k := by
  obtain ⟨g1, g2, dA, dO, dC⟩ := ustar_geodesics
  obtain ⟨hA, hO⟩ := box_forced C 0 7 hu g1
  obtain ⟨-, hC⟩ := box_forced C 0 2 hu g2
  rw [dA] at hA
  rw [dO] at hO
  rw [dC] at hC
  unfold l1 at hA hO hC
  have hb : ∀ j, C.value ustar j ≤ k * beta j := fun j => C.bound ustar hu j
  have pv := pin_values C
  simp only [fun j => (pv j).1, fun j => (pv j).2.1, fun j => (pv j).2.2] at hA hO hC
  rw [sum24] at hA hO hC
  generalize C.value ustar = n at hA hO hC hrot hb
  clear g1 g2 dA dO dC pv
  have epinA0 : pinA 0 = 0 := by decide
  have epinA1 : pinA 1 = 0 := by decide
  have epinA2 : pinA 2 = 0 := by decide
  have epinA3 : pinA 3 = 0 := by decide
  have epinA4 : pinA 4 = 0 := by decide
  have epinA5 : pinA 5 = 0 := by decide
  have epinA6 : pinA 6 = 2 := by decide
  have epinA7 : pinA 7 = 2 := by decide
  have epinA8 : pinA 8 = 2 := by decide
  have epinA9 : pinA 9 = 0 := by decide
  have epinA10 : pinA 10 = 0 := by decide
  have epinA11 : pinA 11 = 0 := by decide
  have epinA12 : pinA 12 = 0 := by decide
  have epinA13 : pinA 13 = 0 := by decide
  have epinA14 : pinA 14 = 0 := by decide
  have epinA15 : pinA 15 = 1 := by decide
  have epinA16 : pinA 16 = 1 := by decide
  have epinA17 : pinA 17 = 1 := by decide
  have epinA18 : pinA 18 = 3 := by decide
  have epinA19 : pinA 19 = 0 := by decide
  have epinA20 : pinA 20 = 0 := by decide
  have epinA21 : pinA 21 = 0 := by decide
  have epinA22 : pinA 22 = 0 := by decide
  have epinA23 : pinA 23 = 2 := by decide
  have epinC0 : pinC 0 = 0 := by decide
  have epinC1 : pinC 1 = 2 := by decide
  have epinC2 : pinC 2 = 0 := by decide
  have epinC3 : pinC 3 = 0 := by decide
  have epinC4 : pinC 4 = 0 := by decide
  have epinC5 : pinC 5 = 0 := by decide
  have epinC6 : pinC 6 = 0 := by decide
  have epinC7 : pinC 7 = 0 := by decide
  have epinC8 : pinC 8 = 0 := by decide
  have epinC9 : pinC 9 = 0 := by decide
  have epinC10 : pinC 10 = 0 := by decide
  have epinC11 : pinC 11 = 3 := by decide
  have epinC12 : pinC 12 = 3 := by decide
  have epinC13 : pinC 13 = 0 := by decide
  have epinC14 : pinC 14 = 0 := by decide
  have epinC15 : pinC 15 = 0 := by decide
  have epinC16 : pinC 16 = 0 := by decide
  have epinC17 : pinC 17 = 1 := by decide
  have epinC18 : pinC 18 = 3 := by decide
  have epinC19 : pinC 19 = 1 := by decide
  have epinC20 : pinC 20 = 1 := by decide
  have epinC21 : pinC 21 = 0 := by decide
  have epinC22 : pinC 22 = 4 := by decide
  have epinC23 : pinC 23 = 2 := by decide
  simp only [epinA0, epinA1, epinA2, epinA3, epinA4, epinA5, epinA6, epinA7, epinA8, epinA9, epinA10, epinA11, epinA12, epinA13, epinA14, epinA15, epinA16, epinA17, epinA18, epinA19, epinA20, epinA21, epinA22, epinA23, epinC0, epinC1, epinC2, epinC3, epinC4, epinC5, epinC6, epinC7, epinC8, epinC9, epinC10, epinC11, epinC12, epinC13, epinC14, epinC15, epinC16, epinC17, epinC18, epinC19, epinC20, epinC21, epinC22, epinC23] at hA hC
  clear epinA0 epinA1 epinA2 epinA3 epinA4 epinA5 epinA6 epinA7 epinA8 epinA9 epinA10 epinA11 epinA12 epinA13 epinA14 epinA15 epinA16 epinA17 epinA18 epinA19 epinA20 epinA21 epinA22 epinA23 epinC0 epinC1 epinC2 epinC3 epinC4 epinC5 epinC6 epinC7 epinC8 epinC9 epinC10 epinC11 epinC12 epinC13 epinC14 epinC15 epinC16 epinC17 epinC18 epinC19 epinC20 epinC21 epinC22 epinC23
  have b0 : n 0 ≤ k * 3 := by
    have h := hb 0; rwa [show beta 0 = 3 by decide] at h
  have b1 : n 1 ≤ k * 2 := by
    have h := hb 1; rwa [show beta 1 = 2 by decide] at h
  have b2 : n 2 ≤ k * 3 := by
    have h := hb 2; rwa [show beta 2 = 3 by decide] at h
  have b3 : n 3 ≤ k * 2 := by
    have h := hb 3; rwa [show beta 3 = 2 by decide] at h
  have b4 : n 4 ≤ k * 3 := by
    have h := hb 4; rwa [show beta 4 = 3 by decide] at h
  have b5 : n 5 ≤ k * 2 := by
    have h := hb 5; rwa [show beta 5 = 2 by decide] at h
  have b6 : n 6 ≤ k * 2 := by
    have h := hb 6; rwa [show beta 6 = 2 by decide] at h
  have b7 : n 7 ≤ k * 2 := by
    have h := hb 7; rwa [show beta 7 = 2 by decide] at h
  have b8 : n 8 ≤ k * 2 := by
    have h := hb 8; rwa [show beta 8 = 2 by decide] at h
  have b9 : n 9 ≤ k * 3 := by
    have h := hb 9; rwa [show beta 9 = 3 by decide] at h
  have b10 : n 10 ≤ k * 3 := by
    have h := hb 10; rwa [show beta 10 = 3 by decide] at h
  have b11 : n 11 ≤ k * 3 := by
    have h := hb 11; rwa [show beta 11 = 3 by decide] at h
  have b12 : n 12 ≤ k * 3 := by
    have h := hb 12; rwa [show beta 12 = 3 by decide] at h
  have b13 : n 13 ≤ k * 3 := by
    have h := hb 13; rwa [show beta 13 = 3 by decide] at h
  have b14 : n 14 ≤ k * 3 := by
    have h := hb 14; rwa [show beta 14 = 3 by decide] at h
  have b15 : n 15 ≤ k * 1 := by
    have h := hb 15; rwa [show beta 15 = 1 by decide] at h
  have b16 : n 16 ≤ k * 1 := by
    have h := hb 16; rwa [show beta 16 = 1 by decide] at h
  have b17 : n 17 ≤ k * 1 := by
    have h := hb 17; rwa [show beta 17 = 1 by decide] at h
  have b18 : n 18 ≤ k * 3 := by
    have h := hb 18; rwa [show beta 18 = 3 by decide] at h
  have b19 : n 19 ≤ k * 1 := by
    have h := hb 19; rwa [show beta 19 = 1 by decide] at h
  have b20 : n 20 ≤ k * 1 := by
    have h := hb 20; rwa [show beta 20 = 1 by decide] at h
  have b21 : n 21 ≤ k * 1 := by
    have h := hb 21; rwa [show beta 21 = 1 by decide] at h
  have b22 : n 22 ≤ k * 4 := by
    have h := hb 22; rwa [show beta 22 = 4 by decide] at h
  have b23 : n 23 ≤ k * 2 := by
    have h := hb 23; rwa [show beta 23 = 2 by decide] at h
  have r0 : n 2 = n 0 := by
    have h := hrot 0; rwa [show rho 0 = 2 by decide] at h
  have r1 : n 3 = n 1 := by
    have h := hrot 1; rwa [show rho 1 = 3 by decide] at h
  have r2 : n 4 = n 2 := by
    have h := hrot 2; rwa [show rho 2 = 4 by decide] at h
  have r3 : n 5 = n 3 := by
    have h := hrot 3; rwa [show rho 3 = 5 by decide] at h
  have r4 : n 0 = n 4 := by
    have h := hrot 4; rwa [show rho 4 = 0 by decide] at h
  have r5 : n 1 = n 5 := by
    have h := hrot 5; rwa [show rho 5 = 1 by decide] at h
  have r6 : n 7 = n 6 := by
    have h := hrot 6; rwa [show rho 6 = 7 by decide] at h
  have r7 : n 8 = n 7 := by
    have h := hrot 7; rwa [show rho 7 = 8 by decide] at h
  have r8 : n 6 = n 8 := by
    have h := hrot 8; rwa [show rho 8 = 6 by decide] at h
  have r9 : n 13 = n 9 := by
    have h := hrot 9; rwa [show rho 9 = 13 by decide] at h
  have r10 : n 11 = n 10 := by
    have h := hrot 10; rwa [show rho 10 = 11 by decide] at h
  have r11 : n 14 = n 11 := by
    have h := hrot 11; rwa [show rho 11 = 14 by decide] at h
  have r12 : n 9 = n 12 := by
    have h := hrot 12; rwa [show rho 12 = 9 by decide] at h
  have r13 : n 12 = n 13 := by
    have h := hrot 13; rwa [show rho 13 = 12 by decide] at h
  have r14 : n 10 = n 14 := by
    have h := hrot 14; rwa [show rho 14 = 10 by decide] at h
  have r15 : n 17 = n 15 := by
    have h := hrot 15; rwa [show rho 15 = 17 by decide] at h
  have r16 : n 15 = n 16 := by
    have h := hrot 16; rwa [show rho 16 = 15 by decide] at h
  have r17 : n 16 = n 17 := by
    have h := hrot 17; rwa [show rho 17 = 16 by decide] at h
  have r19 : n 21 = n 19 := by
    have h := hrot 19; rwa [show rho 19 = 21 by decide] at h
  have r20 : n 19 = n 20 := by
    have h := hrot 20; rwa [show rho 20 = 19 by decide] at h
  have r21 : n 20 = n 21 := by
    have h := hrot 21; rwa [show rho 21 = 20 by decide] at h
  clear hb hrot
  have tA0 : Nat.dist (k * 0) (n 0) = n 0 := dist_mul_zero_left (n 0) k
  have tA1 : Nat.dist (k * 0) (n 1) = n 1 := dist_mul_zero_left (n 1) k
  have tA2 : Nat.dist (k * 0) (n 2) = n 2 := dist_mul_zero_left (n 2) k
  have tA3 : Nat.dist (k * 0) (n 3) = n 3 := dist_mul_zero_left (n 3) k
  have tA4 : Nat.dist (k * 0) (n 4) = n 4 := dist_mul_zero_left (n 4) k
  have tA5 : Nat.dist (k * 0) (n 5) = n 5 := dist_mul_zero_left (n 5) k
  have tA6 : Nat.dist (k * 2) (n 6) + n 6 = k * 2 := dist_add_of_le_left b6
  have tA7 : Nat.dist (k * 2) (n 7) + n 7 = k * 2 := dist_add_of_le_left b7
  have tA8 : Nat.dist (k * 2) (n 8) + n 8 = k * 2 := dist_add_of_le_left b8
  have tA9 : Nat.dist (k * 0) (n 9) = n 9 := dist_mul_zero_left (n 9) k
  have tA10 : Nat.dist (k * 0) (n 10) = n 10 := dist_mul_zero_left (n 10) k
  have tA11 : Nat.dist (k * 0) (n 11) = n 11 := dist_mul_zero_left (n 11) k
  have tA12 : Nat.dist (k * 0) (n 12) = n 12 := dist_mul_zero_left (n 12) k
  have tA13 : Nat.dist (k * 0) (n 13) = n 13 := dist_mul_zero_left (n 13) k
  have tA14 : Nat.dist (k * 0) (n 14) = n 14 := dist_mul_zero_left (n 14) k
  have tA15 : Nat.dist (k * 1) (n 15) + n 15 = k * 1 := dist_add_of_le_left b15
  have tA16 : Nat.dist (k * 1) (n 16) + n 16 = k * 1 := dist_add_of_le_left b16
  have tA17 : Nat.dist (k * 1) (n 17) + n 17 = k * 1 := dist_add_of_le_left b17
  have tA18 : Nat.dist (k * 3) (n 18) + n 18 = k * 3 := dist_add_of_le_left b18
  have tA19 : Nat.dist (k * 0) (n 19) = n 19 := dist_mul_zero_left (n 19) k
  have tA20 : Nat.dist (k * 0) (n 20) = n 20 := dist_mul_zero_left (n 20) k
  have tA21 : Nat.dist (k * 0) (n 21) = n 21 := dist_mul_zero_left (n 21) k
  have tA22 : Nat.dist (k * 0) (n 22) = n 22 := dist_mul_zero_left (n 22) k
  have tA23 : Nat.dist (k * 2) (n 23) + n 23 = k * 2 := dist_add_of_le_left b23
  have tC0 : Nat.dist (n 0) (k * 0) = n 0 := dist_mul_zero_right (n 0) k
  have tC1 : Nat.dist (n 1) (k * 2) + n 1 = k * 2 := dist_add_of_le_right b1
  have tC2 : Nat.dist (n 2) (k * 0) = n 2 := dist_mul_zero_right (n 2) k
  have tC3 : Nat.dist (n 3) (k * 0) = n 3 := dist_mul_zero_right (n 3) k
  have tC4 : Nat.dist (n 4) (k * 0) = n 4 := dist_mul_zero_right (n 4) k
  have tC5 : Nat.dist (n 5) (k * 0) = n 5 := dist_mul_zero_right (n 5) k
  have tC6 : Nat.dist (n 6) (k * 0) = n 6 := dist_mul_zero_right (n 6) k
  have tC7 : Nat.dist (n 7) (k * 0) = n 7 := dist_mul_zero_right (n 7) k
  have tC8 : Nat.dist (n 8) (k * 0) = n 8 := dist_mul_zero_right (n 8) k
  have tC9 : Nat.dist (n 9) (k * 0) = n 9 := dist_mul_zero_right (n 9) k
  have tC10 : Nat.dist (n 10) (k * 0) = n 10 := dist_mul_zero_right (n 10) k
  have tC11 : Nat.dist (n 11) (k * 3) + n 11 = k * 3 := dist_add_of_le_right b11
  have tC12 : Nat.dist (n 12) (k * 3) + n 12 = k * 3 := dist_add_of_le_right b12
  have tC13 : Nat.dist (n 13) (k * 0) = n 13 := dist_mul_zero_right (n 13) k
  have tC14 : Nat.dist (n 14) (k * 0) = n 14 := dist_mul_zero_right (n 14) k
  have tC15 : Nat.dist (n 15) (k * 0) = n 15 := dist_mul_zero_right (n 15) k
  have tC16 : Nat.dist (n 16) (k * 0) = n 16 := dist_mul_zero_right (n 16) k
  have tC17 : Nat.dist (n 17) (k * 1) + n 17 = k * 1 := dist_add_of_le_right b17
  have tC18 : Nat.dist (n 18) (k * 3) + n 18 = k * 3 := dist_add_of_le_right b18
  have tC19 : Nat.dist (n 19) (k * 1) + n 19 = k * 1 := dist_add_of_le_right b19
  have tC20 : Nat.dist (n 20) (k * 1) + n 20 = k * 1 := dist_add_of_le_right b20
  have tC21 : Nat.dist (n 21) (k * 0) = n 21 := dist_mul_zero_right (n 21) k
  have tC22 : Nat.dist (n 22) (k * 4) + n 22 = k * 4 := dist_add_of_le_right b22
  have tC23 : Nat.dist (n 23) (k * 2) + n 23 = k * 2 := dist_add_of_le_right b23
  have tO0 : Nat.dist (n 0) 0 = n 0 := Nat.dist_zero_right _
  have tO1 : Nat.dist (n 1) 0 = n 1 := Nat.dist_zero_right _
  have tO2 : Nat.dist (n 2) 0 = n 2 := Nat.dist_zero_right _
  have tO3 : Nat.dist (n 3) 0 = n 3 := Nat.dist_zero_right _
  have tO4 : Nat.dist (n 4) 0 = n 4 := Nat.dist_zero_right _
  have tO5 : Nat.dist (n 5) 0 = n 5 := Nat.dist_zero_right _
  have tO6 : Nat.dist (n 6) 0 = n 6 := Nat.dist_zero_right _
  have tO7 : Nat.dist (n 7) 0 = n 7 := Nat.dist_zero_right _
  have tO8 : Nat.dist (n 8) 0 = n 8 := Nat.dist_zero_right _
  have tO9 : Nat.dist (n 9) 0 = n 9 := Nat.dist_zero_right _
  have tO10 : Nat.dist (n 10) 0 = n 10 := Nat.dist_zero_right _
  have tO11 : Nat.dist (n 11) 0 = n 11 := Nat.dist_zero_right _
  have tO12 : Nat.dist (n 12) 0 = n 12 := Nat.dist_zero_right _
  have tO13 : Nat.dist (n 13) 0 = n 13 := Nat.dist_zero_right _
  have tO14 : Nat.dist (n 14) 0 = n 14 := Nat.dist_zero_right _
  have tO15 : Nat.dist (n 15) 0 = n 15 := Nat.dist_zero_right _
  have tO16 : Nat.dist (n 16) 0 = n 16 := Nat.dist_zero_right _
  have tO17 : Nat.dist (n 17) 0 = n 17 := Nat.dist_zero_right _
  have tO18 : Nat.dist (n 18) 0 = n 18 := Nat.dist_zero_right _
  have tO19 : Nat.dist (n 19) 0 = n 19 := Nat.dist_zero_right _
  have tO20 : Nat.dist (n 20) 0 = n 20 := Nat.dist_zero_right _
  have tO21 : Nat.dist (n 21) 0 = n 21 := Nat.dist_zero_right _
  have tO22 : Nat.dist (n 22) 0 = n 22 := Nat.dist_zero_right _
  have tO23 : Nat.dist (n 23) 0 = n 23 := Nat.dist_zero_right _
  rw [tA0, tA1, tA2, tA3, tA4, tA5, tA9, tA10, tA11, tA12, tA13, tA14, tA19, tA20, tA21, tA22] at hA
  rw [tC0, tC2, tC3, tC4, tC5, tC6, tC7, tC8, tC9, tC10, tC13, tC14, tC15, tC16, tC21] at hC
  rw [tO0, tO1, tO2, tO3, tO4, tO5, tO6, tO7, tO8, tO9, tO10, tO11, tO12, tO13, tO14, tO15, tO16, tO17, tO18, tO19, tO20, tO21, tO22, tO23] at hO
  exact ustar_arith k (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) (n 7) (n 8) (n 9) (n 10) (n 11) (n 12) (n 13) (n 14) (n 15) (n 16) (n 17) (n 18) (n 19) (n 20) (n 21) (n 22) (n 23) (Nat.dist (k * 2) (n 6)) (Nat.dist (k * 2) (n 7)) (Nat.dist (k * 2) (n 8)) (Nat.dist (k * 1) (n 15)) (Nat.dist (k * 1) (n 16)) (Nat.dist (k * 1) (n 17)) (Nat.dist (k * 3) (n 18)) (Nat.dist (k * 2) (n 23)) (Nat.dist (n 1) (k * 2)) (Nat.dist (n 11) (k * 3)) (Nat.dist (n 12) (k * 3)) (Nat.dist (n 17) (k * 1)) (Nat.dist (n 18) (k * 3)) (Nat.dist (n 19) (k * 1)) (Nat.dist (n 20) (k * 1)) (Nat.dist (n 22) (k * 4)) (Nat.dist (n 23) (k * 2)) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r19 r20 r21 tA6 tA7 tA8 tA15 tA16 tA17 tA18 tA23 tC1 tC11 tC12 tC17 tC18 tC19 tC20 tC22 tC23 hA hC hO

/-- **Divisibility by three, equivariant form.** -/
theorem three_dvd_of_equivariant {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k)
    (hu : D ustar) (heq : C.Equivariant rot rho) : 3 ∣ k := by
  refine three_dvd_of_rotation_invariant C hu fun j => ?_
  have := heq ustar hu j
  rwa [rot_ustar] at this

/-! ## The parity obstruction: 2 ∣ k from a pair of words

`w0` and `w1` are fixed by the involution `tauC = (BD)(CE)`, and `w2 = rotS w1` is the image of
`w1` under `sC = (BF)(CG)`. Only the pins E (4), F (5) and O (7) are used. -/

/-- The word with input terms BEF, CDF, BCDE, BCFG, DEFG, BCDEG, BCEFG, CDEFG. -/
def w0 : X := ![false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, true, true, true, true, true]

/-- `w0` plus the input terms CEF and ACEF. -/
def w1 : X := ![false, false, false, false, false, true, false, true, false, true, false, false, false, true, true, true, true, true, true, true]

/-- The image of `w1` under `sC`. -/
def w2 : X := ![false, false, false, false, true, true, true, false, false, false, false, true, false, false, true, true, true, true, true, true]

/-- The colour involution (BD)(CE). -/
def tauC : Fin 8 → Fin 8 := ![0, 3, 4, 1, 2, 5, 6, 7]

/-- The colour involution (BF)(CG). -/
def sC : Fin 8 → Fin 8 := ![0, 5, 6, 3, 4, 1, 2, 7]

def piTau : Fin 20 → Fin 20 := ![1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 12, 11, 13, 14, 16, 15, 17, 19, 18]

def rhoTau : Fin 24 → Fin 24 := ![2, 3, 0, 1, 4, 5, 7, 6, 8, 11, 13, 9, 14, 10, 12, 15, 17, 16, 18, 19, 21, 20, 22, 23]

def piS : Fin 20 → Fin 20 := ![2, 1, 0, 3, 7, 5, 9, 4, 8, 6, 10, 13, 12, 11, 16, 15, 14, 19, 18, 17]

def rhoS : Fin 24 → Fin 24 := ![4, 5, 2, 3, 0, 1, 8, 7, 6, 14, 12, 13, 10, 11, 9, 17, 16, 15, 18, 21, 20, 19, 22, 23]

/-- The induced maps on words (both permutations are involutions, so `(rotT x) (piTau i) = x i`). -/
def rotT (x : X) : X := fun i => x (piTau i)

def rotS (x : X) : X := fun i => x (piS i)

/-- Both involutions are symmetries of F7: they permute the input and output terms as the colour
permutations do, fix A and O, preserve both coefficient vectors and send pins to pins; `piTau`
and `piS` are involutions. -/
theorem involution_symmetry :
    (∀ i, L (piTau i) = (L i).image tauC) ∧ (∀ j, R (rhoTau j) = (R j).image tauC) ∧
    (∀ i, L (piS i) = (L i).image sC) ∧ (∀ j, R (rhoS j) = (R j).image sC) ∧
    tauC 0 = 0 ∧ tauC 7 = 7 ∧ sC 0 = 0 ∧ sC 7 = 7 ∧
    (∀ i, alpha (piTau i) = alpha i) ∧ (∀ j, beta (rhoTau j) = beta j) ∧
    (∀ i, alpha (piS i) = alpha i) ∧ (∀ j, beta (rhoS j) = beta j) ∧
    (∀ i, piTau (piTau i) = i) ∧ (∀ i, piS (piS i) = i) ∧
    (∀ c, rotT (pin L c) = pin L (tauC c)) ∧ (∀ c, rotS (pin L c) = pin L (sC c)) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
  · intro c
    funext i
    revert c i
    decide

theorem rotT_w0 : rotT w0 = w0 := by
  funext i
  revert i
  decide

theorem rotT_w1 : rotT w1 = w1 := by
  funext i
  revert i
  decide

theorem rotS_w1 : rotS w1 = w2 := by
  funext i
  revert i
  decide

/-- The pinned value of colour `c` on output term `j`, as a multiplier of `k`. -/
def pv (c : Fin 8) (j : Fin 24) : Nat := if pin R c j then beta j else 0

theorem pin_value {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k) (c : Fin 8) (j : Fin 24) :
    C.value (pin L c) j = k * pv c j := by
  rw [C.boundary, pv]
  split <;> simp

theorem pair_distances :
    distance alpha w1 (pin L 4) = 10 ∧ distance alpha w1 (pin L 5) = 8 ∧
      distance alpha w0 (pin L 5) = 11 ∧ distance alpha w0 (pin L 7) = 17 ∧
      distance alpha w0 w1 = 3 ∧ distance alpha w0 w2 = 11 := by
  decide

theorem le_dist_add_right' (a b : Nat) : a ≤ Nat.dist a b + b := by
  unfold Nat.dist; omega

theorem le_dist_add_left' (a b : Nat) : b ≤ Nat.dist a b + a := by
  unfold Nat.dist; omega

theorem two_dvd_of_two_mul {s k : Nat} (h : 2 * s = 3 * k) : 2 ∣ k := by omega

set_option linter.unusedVariables false in
/-- The arithmetic of the parity obstruction: two exact LP certificates (scaled to integers),
added up explicitly, give `3 k ≤ 2 s` and `2 s ≤ 3 k` for the value `s` of `w0` on the
orbit {CF, EF}; so `2 s = 3 k` and `2 ∣ k`. -/
theorem pair_arith (k x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 e1_0 e1_1 e1_2 e1_3 e1_4 e1_5 e1_6 e1_7 e1_8 e1_9 e1_10 e1_11 e1_12 e1_13 e1_14 e1_15 e1_16 e1_17 e1_18 e1_19 e1_20 e1_21 e1_22 e1_23 f1_0 f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8 f1_9 f1_10 f1_11 f1_12 f1_13 f1_14 f1_15 f1_16 f1_17 f1_18 f1_19 f1_20 f1_21 f1_22 f1_23 f0_0 f0_1 f0_2 f0_3 f0_4 f0_5 f0_6 f0_7 f0_8 f0_9 f0_10 f0_11 f0_12 f0_13 f0_14 f0_15 f0_16 f0_17 f0_18 f0_19 f0_20 f0_21 f0_22 f0_23 o0_0 o0_1 o0_2 o0_3 o0_4 o0_5 o0_6 o0_7 o0_8 o0_9 o0_10 o0_11 o0_12 o0_13 o0_14 o0_15 o0_16 o0_17 o0_18 o0_19 o0_20 o0_21 o0_22 o0_23 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_6 p1_7 p1_8 p1_9 p1_10 p1_11 p1_12 p1_13 p1_14 p1_15 p1_16 p1_17 p1_18 p1_19 p1_20 p1_21 p1_22 p1_23 p2_0 p2_1 p2_2 p2_3 p2_4 p2_5 p2_6 p2_7 p2_8 p2_9 p2_10 p2_11 p2_12 p2_13 p2_14 p2_15 p2_16 p2_17 p2_18 p2_19 p2_20 p2_21 p2_22 p2_23 : Nat)
    (e1a0 : y0 ≤ e1_0 + k * 0) (e1b0 : k * 0 ≤ e1_0 + y0) (e1a1 : y1 ≤ e1_1 + k * 0) (e1b1 : k * 0 ≤ e1_1 + y1) (e1a2 : y2 ≤ e1_2 + k * 0) (e1b2 : k * 0 ≤ e1_2 + y2) (e1a3 : y3 ≤ e1_3 + k * 2) (e1b3 : k * 2 ≤ e1_3 + y3) (e1a4 : y4 ≤ e1_4 + k * 0) (e1b4 : k * 0 ≤ e1_4 + y4) (e1a5 : y5 ≤ e1_5 + k * 0) (e1b5 : k * 0 ≤ e1_5 + y5) (e1a6 : y6 ≤ e1_6 + k * 0) (e1b6 : k * 0 ≤ e1_6 + y6) (e1a7 : y7 ≤ e1_7 + k * 0) (e1b7 : k * 0 ≤ e1_7 + y7) (e1a8 : y8 ≤ e1_8 + k * 0) (e1b8 : k * 0 ≤ e1_8 + y8) (e1a9 : y9 ≤ e1_9 + k * 3) (e1b9 : k * 3 ≤ e1_9 + y9) (e1a10 : y10 ≤ e1_10 + k * 0) (e1b10 : k * 0 ≤ e1_10 + y10) (e1a11 : y11 ≤ e1_11 + k * 0) (e1b11 : k * 0 ≤ e1_11 + y11) (e1a12 : y12 ≤ e1_12 + k * 0) (e1b12 : k * 0 ≤ e1_12 + y12) (e1a13 : y13 ≤ e1_13 + k * 0) (e1b13 : k * 0 ≤ e1_13 + y13) (e1a14 : y14 ≤ e1_14 + k * 3) (e1b14 : k * 3 ≤ e1_14 + y14) (e1a15 : y15 ≤ e1_15 + k * 0) (e1b15 : k * 0 ≤ e1_15 + y15) (e1a16 : y16 ≤ e1_16 + k * 1) (e1b16 : k * 1 ≤ e1_16 + y16) (e1a17 : y17 ≤ e1_17 + k * 0) (e1b17 : k * 0 ≤ e1_17 + y17) (e1a18 : y18 ≤ e1_18 + k * 3) (e1b18 : k * 3 ≤ e1_18 + y18) (e1a19 : y19 ≤ e1_19 + k * 1) (e1b19 : k * 1 ≤ e1_19 + y19) (e1a20 : y20 ≤ e1_20 + k * 0) (e1b20 : k * 0 ≤ e1_20 + y20) (e1a21 : y21 ≤ e1_21 + k * 1) (e1b21 : k * 1 ≤ e1_21 + y21) (e1a22 : y22 ≤ e1_22 + k * 4) (e1b22 : k * 4 ≤ e1_22 + y22) (e1a23 : y23 ≤ e1_23 + k * 2) (e1b23 : k * 2 ≤ e1_23 + y23) (e1 : e1_0 + e1_1 + e1_2 + e1_3 + e1_4 + e1_5 + e1_6 + e1_7 + e1_8 + e1_9 + e1_10 + e1_11 + e1_12 + e1_13 + e1_14 + e1_15 + e1_16 + e1_17 + e1_18 + e1_19 + e1_20 + e1_21 + e1_22 + e1_23 ≤ k * 10) (f1a0 : y0 ≤ f1_0 + k * 0) (f1b0 : k * 0 ≤ f1_0 + y0) (f1a1 : y1 ≤ f1_1 + k * 0) (f1b1 : k * 0 ≤ f1_1 + y1) (f1a2 : y2 ≤ f1_2 + k * 0) (f1b2 : k * 0 ≤ f1_2 + y2) (f1a3 : y3 ≤ f1_3 + k * 0) (f1b3 : k * 0 ≤ f1_3 + y3) (f1a4 : y4 ≤ f1_4 + k * 3) (f1b4 : k * 3 ≤ f1_4 + y4) (f1a5 : y5 ≤ f1_5 + k * 0) (f1b5 : k * 0 ≤ f1_5 + y5) (f1a6 : y6 ≤ f1_6 + k * 0) (f1b6 : k * 0 ≤ f1_6 + y6) (f1a7 : y7 ≤ f1_7 + k * 0) (f1b7 : k * 0 ≤ f1_7 + y7) (f1a8 : y8 ≤ f1_8 + k * 2) (f1b8 : k * 2 ≤ f1_8 + y8) (f1a9 : y9 ≤ f1_9 + k * 0) (f1b9 : k * 0 ≤ f1_9 + y9) (f1a10 : y10 ≤ f1_10 + k * 0) (f1b10 : k * 0 ≤ f1_10 + y10) (f1a11 : y11 ≤ f1_11 + k * 0) (f1b11 : k * 0 ≤ f1_11 + y11) (f1a12 : y12 ≤ f1_12 + k * 3) (f1b12 : k * 3 ≤ f1_12 + y12) (f1a13 : y13 ≤ f1_13 + k * 0) (f1b13 : k * 0 ≤ f1_13 + y13) (f1a14 : y14 ≤ f1_14 + k * 3) (f1b14 : k * 3 ≤ f1_14 + y14) (f1a15 : y15 ≤ f1_15 + k * 0) (f1b15 : k * 0 ≤ f1_15 + y15) (f1a16 : y16 ≤ f1_16 + k * 1) (f1b16 : k * 1 ≤ f1_16 + y16) (f1a17 : y17 ≤ f1_17 + k * 1) (f1b17 : k * 1 ≤ f1_17 + y17) (f1a18 : y18 ≤ f1_18 + k * 0) (f1b18 : k * 0 ≤ f1_18 + y18) (f1a19 : y19 ≤ f1_19 + k * 1) (f1b19 : k * 1 ≤ f1_19 + y19) (f1a20 : y20 ≤ f1_20 + k * 1) (f1b20 : k * 1 ≤ f1_20 + y20) (f1a21 : y21 ≤ f1_21 + k * 1) (f1b21 : k * 1 ≤ f1_21 + y21) (f1a22 : y22 ≤ f1_22 + k * 4) (f1b22 : k * 4 ≤ f1_22 + y22) (f1a23 : y23 ≤ f1_23 + k * 2) (f1b23 : k * 2 ≤ f1_23 + y23) (f1 : f1_0 + f1_1 + f1_2 + f1_3 + f1_4 + f1_5 + f1_6 + f1_7 + f1_8 + f1_9 + f1_10 + f1_11 + f1_12 + f1_13 + f1_14 + f1_15 + f1_16 + f1_17 + f1_18 + f1_19 + f1_20 + f1_21 + f1_22 + f1_23 ≤ k * 8) (f0a0 : x0 ≤ f0_0 + k * 0) (f0b0 : k * 0 ≤ f0_0 + x0) (f0a1 : x1 ≤ f0_1 + k * 0) (f0b1 : k * 0 ≤ f0_1 + x1) (f0a2 : x2 ≤ f0_2 + k * 0) (f0b2 : k * 0 ≤ f0_2 + x2) (f0a3 : x3 ≤ f0_3 + k * 0) (f0b3 : k * 0 ≤ f0_3 + x3) (f0a4 : x4 ≤ f0_4 + k * 3) (f0b4 : k * 3 ≤ f0_4 + x4) (f0a5 : x5 ≤ f0_5 + k * 0) (f0b5 : k * 0 ≤ f0_5 + x5) (f0a6 : x6 ≤ f0_6 + k * 0) (f0b6 : k * 0 ≤ f0_6 + x6) (f0a7 : x7 ≤ f0_7 + k * 0) (f0b7 : k * 0 ≤ f0_7 + x7) (f0a8 : x8 ≤ f0_8 + k * 2) (f0b8 : k * 2 ≤ f0_8 + x8) (f0a9 : x9 ≤ f0_9 + k * 0) (f0b9 : k * 0 ≤ f0_9 + x9) (f0a10 : x10 ≤ f0_10 + k * 0) (f0b10 : k * 0 ≤ f0_10 + x10) (f0a11 : x11 ≤ f0_11 + k * 0) (f0b11 : k * 0 ≤ f0_11 + x11) (f0a12 : x12 ≤ f0_12 + k * 3) (f0b12 : k * 3 ≤ f0_12 + x12) (f0a13 : x13 ≤ f0_13 + k * 0) (f0b13 : k * 0 ≤ f0_13 + x13) (f0a14 : x14 ≤ f0_14 + k * 3) (f0b14 : k * 3 ≤ f0_14 + x14) (f0a15 : x15 ≤ f0_15 + k * 0) (f0b15 : k * 0 ≤ f0_15 + x15) (f0a16 : x16 ≤ f0_16 + k * 1) (f0b16 : k * 1 ≤ f0_16 + x16) (f0a17 : x17 ≤ f0_17 + k * 1) (f0b17 : k * 1 ≤ f0_17 + x17) (f0a18 : x18 ≤ f0_18 + k * 0) (f0b18 : k * 0 ≤ f0_18 + x18) (f0a19 : x19 ≤ f0_19 + k * 1) (f0b19 : k * 1 ≤ f0_19 + x19) (f0a20 : x20 ≤ f0_20 + k * 1) (f0b20 : k * 1 ≤ f0_20 + x20) (f0a21 : x21 ≤ f0_21 + k * 1) (f0b21 : k * 1 ≤ f0_21 + x21) (f0a22 : x22 ≤ f0_22 + k * 4) (f0b22 : k * 4 ≤ f0_22 + x22) (f0a23 : x23 ≤ f0_23 + k * 2) (f0b23 : k * 2 ≤ f0_23 + x23) (f0 : f0_0 + f0_1 + f0_2 + f0_3 + f0_4 + f0_5 + f0_6 + f0_7 + f0_8 + f0_9 + f0_10 + f0_11 + f0_12 + f0_13 + f0_14 + f0_15 + f0_16 + f0_17 + f0_18 + f0_19 + f0_20 + f0_21 + f0_22 + f0_23 ≤ k * 11) (o0a0 : x0 ≤ o0_0 + k * 0) (o0b0 : k * 0 ≤ o0_0 + x0) (o0a1 : x1 ≤ o0_1 + k * 0) (o0b1 : k * 0 ≤ o0_1 + x1) (o0a2 : x2 ≤ o0_2 + k * 0) (o0b2 : k * 0 ≤ o0_2 + x2) (o0a3 : x3 ≤ o0_3 + k * 0) (o0b3 : k * 0 ≤ o0_3 + x3) (o0a4 : x4 ≤ o0_4 + k * 0) (o0b4 : k * 0 ≤ o0_4 + x4) (o0a5 : x5 ≤ o0_5 + k * 0) (o0b5 : k * 0 ≤ o0_5 + x5) (o0a6 : x6 ≤ o0_6 + k * 0) (o0b6 : k * 0 ≤ o0_6 + x6) (o0a7 : x7 ≤ o0_7 + k * 0) (o0b7 : k * 0 ≤ o0_7 + x7) (o0a8 : x8 ≤ o0_8 + k * 0) (o0b8 : k * 0 ≤ o0_8 + x8) (o0a9 : x9 ≤ o0_9 + k * 0) (o0b9 : k * 0 ≤ o0_9 + x9) (o0a10 : x10 ≤ o0_10 + k * 0) (o0b10 : k * 0 ≤ o0_10 + x10) (o0a11 : x11 ≤ o0_11 + k * 0) (o0b11 : k * 0 ≤ o0_11 + x11) (o0a12 : x12 ≤ o0_12 + k * 0) (o0b12 : k * 0 ≤ o0_12 + x12) (o0a13 : x13 ≤ o0_13 + k * 0) (o0b13 : k * 0 ≤ o0_13 + x13) (o0a14 : x14 ≤ o0_14 + k * 0) (o0b14 : k * 0 ≤ o0_14 + x14) (o0a15 : x15 ≤ o0_15 + k * 0) (o0b15 : k * 0 ≤ o0_15 + x15) (o0a16 : x16 ≤ o0_16 + k * 0) (o0b16 : k * 0 ≤ o0_16 + x16) (o0a17 : x17 ≤ o0_17 + k * 0) (o0b17 : k * 0 ≤ o0_17 + x17) (o0a18 : x18 ≤ o0_18 + k * 0) (o0b18 : k * 0 ≤ o0_18 + x18) (o0a19 : x19 ≤ o0_19 + k * 0) (o0b19 : k * 0 ≤ o0_19 + x19) (o0a20 : x20 ≤ o0_20 + k * 0) (o0b20 : k * 0 ≤ o0_20 + x20) (o0a21 : x21 ≤ o0_21 + k * 0) (o0b21 : k * 0 ≤ o0_21 + x21) (o0a22 : x22 ≤ o0_22 + k * 0) (o0b22 : k * 0 ≤ o0_22 + x22) (o0a23 : x23 ≤ o0_23 + k * 0) (o0b23 : k * 0 ≤ o0_23 + x23) (o0 : o0_0 + o0_1 + o0_2 + o0_3 + o0_4 + o0_5 + o0_6 + o0_7 + o0_8 + o0_9 + o0_10 + o0_11 + o0_12 + o0_13 + o0_14 + o0_15 + o0_16 + o0_17 + o0_18 + o0_19 + o0_20 + o0_21 + o0_22 + o0_23 ≤ k * 17) (p1a0 : x0 ≤ p1_0 + y0) (p1b0 : y0 ≤ p1_0 + x0) (p1a1 : x1 ≤ p1_1 + y1) (p1b1 : y1 ≤ p1_1 + x1) (p1a2 : x2 ≤ p1_2 + y2) (p1b2 : y2 ≤ p1_2 + x2) (p1a3 : x3 ≤ p1_3 + y3) (p1b3 : y3 ≤ p1_3 + x3) (p1a4 : x4 ≤ p1_4 + y4) (p1b4 : y4 ≤ p1_4 + x4) (p1a5 : x5 ≤ p1_5 + y5) (p1b5 : y5 ≤ p1_5 + x5) (p1a6 : x6 ≤ p1_6 + y6) (p1b6 : y6 ≤ p1_6 + x6) (p1a7 : x7 ≤ p1_7 + y7) (p1b7 : y7 ≤ p1_7 + x7) (p1a8 : x8 ≤ p1_8 + y8) (p1b8 : y8 ≤ p1_8 + x8) (p1a9 : x9 ≤ p1_9 + y9) (p1b9 : y9 ≤ p1_9 + x9) (p1a10 : x10 ≤ p1_10 + y10) (p1b10 : y10 ≤ p1_10 + x10) (p1a11 : x11 ≤ p1_11 + y11) (p1b11 : y11 ≤ p1_11 + x11) (p1a12 : x12 ≤ p1_12 + y12) (p1b12 : y12 ≤ p1_12 + x12) (p1a13 : x13 ≤ p1_13 + y13) (p1b13 : y13 ≤ p1_13 + x13) (p1a14 : x14 ≤ p1_14 + y14) (p1b14 : y14 ≤ p1_14 + x14) (p1a15 : x15 ≤ p1_15 + y15) (p1b15 : y15 ≤ p1_15 + x15) (p1a16 : x16 ≤ p1_16 + y16) (p1b16 : y16 ≤ p1_16 + x16) (p1a17 : x17 ≤ p1_17 + y17) (p1b17 : y17 ≤ p1_17 + x17) (p1a18 : x18 ≤ p1_18 + y18) (p1b18 : y18 ≤ p1_18 + x18) (p1a19 : x19 ≤ p1_19 + y19) (p1b19 : y19 ≤ p1_19 + x19) (p1a20 : x20 ≤ p1_20 + y20) (p1b20 : y20 ≤ p1_20 + x20) (p1a21 : x21 ≤ p1_21 + y21) (p1b21 : y21 ≤ p1_21 + x21) (p1a22 : x22 ≤ p1_22 + y22) (p1b22 : y22 ≤ p1_22 + x22) (p1a23 : x23 ≤ p1_23 + y23) (p1b23 : y23 ≤ p1_23 + x23) (p1 : p1_0 + p1_1 + p1_2 + p1_3 + p1_4 + p1_5 + p1_6 + p1_7 + p1_8 + p1_9 + p1_10 + p1_11 + p1_12 + p1_13 + p1_14 + p1_15 + p1_16 + p1_17 + p1_18 + p1_19 + p1_20 + p1_21 + p1_22 + p1_23 ≤ k * 3) (p2a0 : x0 ≤ p2_0 + z0) (p2b0 : z0 ≤ p2_0 + x0) (p2a1 : x1 ≤ p2_1 + z1) (p2b1 : z1 ≤ p2_1 + x1) (p2a2 : x2 ≤ p2_2 + z2) (p2b2 : z2 ≤ p2_2 + x2) (p2a3 : x3 ≤ p2_3 + z3) (p2b3 : z3 ≤ p2_3 + x3) (p2a4 : x4 ≤ p2_4 + z4) (p2b4 : z4 ≤ p2_4 + x4) (p2a5 : x5 ≤ p2_5 + z5) (p2b5 : z5 ≤ p2_5 + x5) (p2a6 : x6 ≤ p2_6 + z6) (p2b6 : z6 ≤ p2_6 + x6) (p2a7 : x7 ≤ p2_7 + z7) (p2b7 : z7 ≤ p2_7 + x7) (p2a8 : x8 ≤ p2_8 + z8) (p2b8 : z8 ≤ p2_8 + x8) (p2a9 : x9 ≤ p2_9 + z9) (p2b9 : z9 ≤ p2_9 + x9) (p2a10 : x10 ≤ p2_10 + z10) (p2b10 : z10 ≤ p2_10 + x10) (p2a11 : x11 ≤ p2_11 + z11) (p2b11 : z11 ≤ p2_11 + x11) (p2a12 : x12 ≤ p2_12 + z12) (p2b12 : z12 ≤ p2_12 + x12) (p2a13 : x13 ≤ p2_13 + z13) (p2b13 : z13 ≤ p2_13 + x13) (p2a14 : x14 ≤ p2_14 + z14) (p2b14 : z14 ≤ p2_14 + x14) (p2a15 : x15 ≤ p2_15 + z15) (p2b15 : z15 ≤ p2_15 + x15) (p2a16 : x16 ≤ p2_16 + z16) (p2b16 : z16 ≤ p2_16 + x16) (p2a17 : x17 ≤ p2_17 + z17) (p2b17 : z17 ≤ p2_17 + x17) (p2a18 : x18 ≤ p2_18 + z18) (p2b18 : z18 ≤ p2_18 + x18) (p2a19 : x19 ≤ p2_19 + z19) (p2b19 : z19 ≤ p2_19 + x19) (p2a20 : x20 ≤ p2_20 + z20) (p2b20 : z20 ≤ p2_20 + x20) (p2a21 : x21 ≤ p2_21 + z21) (p2b21 : z21 ≤ p2_21 + x21) (p2a22 : x22 ≤ p2_22 + z22) (p2b22 : z22 ≤ p2_22 + x22) (p2a23 : x23 ≤ p2_23 + z23) (p2b23 : z23 ≤ p2_23 + x23) (p2 : p2_0 + p2_1 + p2_2 + p2_3 + p2_4 + p2_5 + p2_6 + p2_7 + p2_8 + p2_9 + p2_10 + p2_11 + p2_12 + p2_13 + p2_14 + p2_15 + p2_16 + p2_17 + p2_18 + p2_19 + p2_20 + p2_21 + p2_22 + p2_23 ≤ k * 11) (bx0 : x0 ≤ k * 3) (bx1 : x1 ≤ k * 2) (bx2 : x2 ≤ k * 3) (bx3 : x3 ≤ k * 2) (bx4 : x4 ≤ k * 3) (bx5 : x5 ≤ k * 2) (bx6 : x6 ≤ k * 2) (bx7 : x7 ≤ k * 2) (bx8 : x8 ≤ k * 2) (bx9 : x9 ≤ k * 3) (bx10 : x10 ≤ k * 3) (bx11 : x11 ≤ k * 3) (bx12 : x12 ≤ k * 3) (bx13 : x13 ≤ k * 3) (bx14 : x14 ≤ k * 3) (bx15 : x15 ≤ k * 1) (bx16 : x16 ≤ k * 1) (bx17 : x17 ≤ k * 1) (bx18 : x18 ≤ k * 3) (bx19 : x19 ≤ k * 1) (bx20 : x20 ≤ k * 1) (bx21 : x21 ≤ k * 1) (bx22 : x22 ≤ k * 4) (bx23 : x23 ≤ k * 2) (by0 : y0 ≤ k * 3) (by1 : y1 ≤ k * 2) (by2 : y2 ≤ k * 3) (by3 : y3 ≤ k * 2) (by4 : y4 ≤ k * 3) (by5 : y5 ≤ k * 2) (by6 : y6 ≤ k * 2) (by7 : y7 ≤ k * 2) (by8 : y8 ≤ k * 2) (by9 : y9 ≤ k * 3) (by10 : y10 ≤ k * 3) (by11 : y11 ≤ k * 3) (by12 : y12 ≤ k * 3) (by13 : y13 ≤ k * 3) (by14 : y14 ≤ k * 3) (by15 : y15 ≤ k * 1) (by16 : y16 ≤ k * 1) (by17 : y17 ≤ k * 1) (by18 : y18 ≤ k * 3) (by19 : y19 ≤ k * 1) (by20 : y20 ≤ k * 1) (by21 : y21 ≤ k * 1) (by22 : y22 ≤ k * 4) (by23 : y23 ≤ k * 2) (bz0 : z0 ≤ k * 3) (bz1 : z1 ≤ k * 2) (bz2 : z2 ≤ k * 3) (bz3 : z3 ≤ k * 2) (bz4 : z4 ≤ k * 3) (bz5 : z5 ≤ k * 2) (bz6 : z6 ≤ k * 2) (bz7 : z7 ≤ k * 2) (bz8 : z8 ≤ k * 2) (bz9 : z9 ≤ k * 3) (bz10 : z10 ≤ k * 3) (bz11 : z11 ≤ k * 3) (bz12 : z12 ≤ k * 3) (bz13 : z13 ≤ k * 3) (bz14 : z14 ≤ k * 3) (bz15 : z15 ≤ k * 1) (bz16 : z16 ≤ k * 1) (bz17 : z17 ≤ k * 1) (bz18 : z18 ≤ k * 3) (bz19 : z19 ≤ k * 1) (bz20 : z20 ≤ k * 1) (bz21 : z21 ≤ k * 1) (bz22 : z22 ≤ k * 4) (bz23 : z23 ≤ k * 2) (tx0 : x0 = x2) (tx1 : x1 = x3) (tx6 : x6 = x7) (tx9 : x9 = x11) (tx10 : x10 = x13) (tx12 : x12 = x14) (tx16 : x16 = x17) (tx20 : x20 = x21) (ty0 : y0 = y2) (ty1 : y1 = y3) (ty6 : y6 = y7) (ty9 : y9 = y11) (ty10 : y10 = y13) (ty12 : y12 = y14) (ty16 : y16 = y17) (ty20 : y20 = y21) (s0 : y0 = z4) (s1 : y1 = z5) (s2 : y2 = z2) (s3 : y3 = z3) (s4 : y4 = z0) (s5 : y5 = z1) (s6 : y6 = z8) (s7 : y7 = z7) (s8 : y8 = z6) (s9 : y9 = z14) (s10 : y10 = z12) (s11 : y11 = z13) (s12 : y12 = z10) (s13 : y13 = z11) (s14 : y14 = z9) (s15 : y15 = z17) (s16 : y16 = z16) (s17 : y17 = z15) (s18 : y18 = z18) (s19 : y19 = z21) (s20 : y20 = z20) (s21 : y21 = z19) (s22 : y22 = z22) (s23 : y23 = z23) : 2 ∣ k := by
  subst tx0 tx1 tx6 tx9 tx10 tx12 tx16 tx20 ty0 ty1 ty6 ty9 ty10 ty12 ty16 ty20 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23
  have clo := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (Nat.mul_le_mul_left 2 (Nat.zero_le x0)) (Nat.mul_le_mul_left 2 (Nat.zero_le x1))) (Nat.mul_le_mul_left 1 (Nat.zero_le x4))) (Nat.mul_le_mul_left 1 (Nat.zero_le x5))) (Nat.mul_le_mul_left 2 (Nat.zero_le x6))) (Nat.mul_le_mul_left 1 (Nat.zero_le x8))) (Nat.mul_le_mul_left 2 (Nat.zero_le x9))) (Nat.mul_le_mul_left 2 (Nat.zero_le x10))) (Nat.mul_le_mul_left 1 (Nat.zero_le x15))) (Nat.mul_le_mul_left 2 bx16)) (Nat.mul_le_mul_left 1 bx18)) (Nat.mul_le_mul_left 1 bx19)) (Nat.mul_le_mul_left 2 bx20)) (Nat.mul_le_mul_left 1 bx22)) (Nat.mul_le_mul_left 1 bx23)) (Nat.mul_le_mul_left 4 (Nat.zero_le y0))) (Nat.mul_le_mul_left 2 (Nat.zero_le y5))) (Nat.mul_le_mul_left 4 (Nat.zero_le y6))) (Nat.mul_le_mul_left 4 (Nat.zero_le y10))) (Nat.mul_le_mul_left 2 (Nat.zero_le y15))) (Nat.mul_le_mul_left 2 by19)) (Nat.mul_le_mul_left 2 by22)) (Nat.mul_le_mul_left 2 by23)) (Nat.mul_le_mul_left 2 e1a0)) (Nat.mul_le_mul_left 2 e1a1)) (Nat.mul_le_mul_left 2 e1a2)) (Nat.mul_le_mul_left 2 e1b3)) (Nat.mul_le_mul_left 2 e1a4)) (Nat.mul_le_mul_left 2 e1a5)) (Nat.mul_le_mul_left 2 e1a6)) (Nat.mul_le_mul_left 2 e1a7)) (Nat.mul_le_mul_left 2 e1a8)) (Nat.mul_le_mul_left 2 e1b9)) (Nat.mul_le_mul_left 2 e1a10)) (Nat.mul_le_mul_left 2 e1a11)) (Nat.mul_le_mul_left 2 e1a12)) (Nat.mul_le_mul_left 2 e1a13)) (Nat.mul_le_mul_left 2 e1b14)) (Nat.mul_le_mul_left 2 e1a15)) (Nat.mul_le_mul_left 2 e1b16)) (Nat.mul_le_mul_left 2 e1a17)) (Nat.mul_le_mul_left 2 e1b18)) (Nat.mul_le_mul_left 2 e1b19)) (Nat.mul_le_mul_left 2 e1a20)) (Nat.mul_le_mul_left 2 e1b21)) (Nat.mul_le_mul_left 2 e1b22)) (Nat.mul_le_mul_left 2 e1b23)) (Nat.mul_le_mul_left 2 e1)) (Nat.mul_le_mul_left 1 f1a0)) (Nat.mul_le_mul_left 1 f1a1)) (Nat.mul_le_mul_left 1 f1a2)) (Nat.mul_le_mul_left 1 f1a3)) (Nat.mul_le_mul_left 1 f1b4)) (Nat.mul_le_mul_left 1 f1a5)) (Nat.mul_le_mul_left 1 f1a6)) (Nat.mul_le_mul_left 1 f1a7)) (Nat.mul_le_mul_left 1 f1b8)) (Nat.mul_le_mul_left 1 f1a9)) (Nat.mul_le_mul_left 1 f1a10)) (Nat.mul_le_mul_left 1 f1a11)) (Nat.mul_le_mul_left 1 f1b12)) (Nat.mul_le_mul_left 1 f1a13)) (Nat.mul_le_mul_left 1 f1b14)) (Nat.mul_le_mul_left 1 f1a15)) (Nat.mul_le_mul_left 1 f1b16)) (Nat.mul_le_mul_left 1 f1b17)) (Nat.mul_le_mul_left 1 f1a18)) (Nat.mul_le_mul_left 1 f1b19)) (Nat.mul_le_mul_left 1 f1b20)) (Nat.mul_le_mul_left 1 f1b21)) (Nat.mul_le_mul_left 1 f1b22)) (Nat.mul_le_mul_left 1 f1b23)) (Nat.mul_le_mul_left 1 f1)) (Nat.mul_le_mul_left 1 p1a0)) (Nat.mul_le_mul_left 1 p1a1)) (Nat.mul_le_mul_left 1 p1a2)) (Nat.mul_le_mul_left 1 p1a3)) (Nat.mul_le_mul_left 1 p1a4)) (Nat.mul_le_mul_left 1 p1a5)) (Nat.mul_le_mul_left 1 p1a6)) (Nat.mul_le_mul_left 1 p1a7)) (Nat.mul_le_mul_left 1 p1a8)) (Nat.mul_le_mul_left 1 p1a9)) (Nat.mul_le_mul_left 1 p1a10)) (Nat.mul_le_mul_left 1 p1a11)) (Nat.mul_le_mul_left 1 p1b12)) (Nat.mul_le_mul_left 1 p1a13)) (Nat.mul_le_mul_left 1 p1b14)) (Nat.mul_le_mul_left 1 p1a15)) (Nat.mul_le_mul_left 1 p1b16)) (Nat.mul_le_mul_left 1 p1b17)) (Nat.mul_le_mul_left 1 p1b18)) (Nat.mul_le_mul_left 1 p1b19)) (Nat.mul_le_mul_left 1 p1b20)) (Nat.mul_le_mul_left 1 p1b21)) (Nat.mul_le_mul_left 1 p1b22)) (Nat.mul_le_mul_left 1 p1b23)) (Nat.mul_le_mul_left 1 p1)
  have chi := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (Nat.mul_le_mul_left 8 (Nat.zero_le x0)) (Nat.mul_le_mul_left 8 (Nat.zero_le x1))) (Nat.mul_le_mul_left 2 (Nat.zero_le x4))) (Nat.mul_le_mul_left 4 (Nat.zero_le x5))) (Nat.mul_le_mul_left 8 (Nat.zero_le x6))) (Nat.mul_le_mul_left 2 (Nat.zero_le x8))) (Nat.mul_le_mul_left 4 (Nat.zero_le x9))) (Nat.mul_le_mul_left 4 (Nat.zero_le x10))) (Nat.mul_le_mul_left 2 bx19)) (Nat.mul_le_mul_left 4 bx20)) (Nat.mul_le_mul_left 2 bx22)) (Nat.mul_le_mul_left 2 bx23)) (Nat.mul_le_mul_left 8 (Nat.zero_le y0))) (Nat.mul_le_mul_left 4 (Nat.zero_le y5))) (Nat.mul_le_mul_left 8 (Nat.zero_le y6))) (Nat.mul_le_mul_left 8 (Nat.zero_le y10))) (Nat.mul_le_mul_left 4 (Nat.zero_le y15))) (Nat.mul_le_mul_left 4 by19)) (Nat.mul_le_mul_left 4 by22)) (Nat.mul_le_mul_left 4 by23)) (Nat.mul_le_mul_left 1 f0a0)) (Nat.mul_le_mul_left 1 f0a1)) (Nat.mul_le_mul_left 1 f0a2)) (Nat.mul_le_mul_left 1 f0a3)) (Nat.mul_le_mul_left 1 f0b4)) (Nat.mul_le_mul_left 1 f0a5)) (Nat.mul_le_mul_left 1 f0a6)) (Nat.mul_le_mul_left 1 f0a7)) (Nat.mul_le_mul_left 1 f0b8)) (Nat.mul_le_mul_left 1 f0a9)) (Nat.mul_le_mul_left 1 f0a10)) (Nat.mul_le_mul_left 1 f0a11)) (Nat.mul_le_mul_left 1 f0b12)) (Nat.mul_le_mul_left 1 f0a13)) (Nat.mul_le_mul_left 1 f0b14)) (Nat.mul_le_mul_left 1 f0a15)) (Nat.mul_le_mul_left 1 f0b16)) (Nat.mul_le_mul_left 1 f0b17)) (Nat.mul_le_mul_left 1 f0a18)) (Nat.mul_le_mul_left 1 f0b19)) (Nat.mul_le_mul_left 1 f0b20)) (Nat.mul_le_mul_left 1 f0b21)) (Nat.mul_le_mul_left 1 f0b22)) (Nat.mul_le_mul_left 1 f0b23)) (Nat.mul_le_mul_left 1 f0)) (Nat.mul_le_mul_left 1 o0a0)) (Nat.mul_le_mul_left 1 o0a1)) (Nat.mul_le_mul_left 1 o0a2)) (Nat.mul_le_mul_left 1 o0a3)) (Nat.mul_le_mul_left 1 o0a4)) (Nat.mul_le_mul_left 1 o0a5)) (Nat.mul_le_mul_left 1 o0a6)) (Nat.mul_le_mul_left 1 o0a7)) (Nat.mul_le_mul_left 1 o0a8)) (Nat.mul_le_mul_left 1 o0a9)) (Nat.mul_le_mul_left 1 o0a10)) (Nat.mul_le_mul_left 1 o0a11)) (Nat.mul_le_mul_left 1 o0a12)) (Nat.mul_le_mul_left 1 o0a13)) (Nat.mul_le_mul_left 1 o0a14)) (Nat.mul_le_mul_left 1 o0a15)) (Nat.mul_le_mul_left 1 o0a16)) (Nat.mul_le_mul_left 1 o0a17)) (Nat.mul_le_mul_left 1 o0a18)) (Nat.mul_le_mul_left 1 o0a19)) (Nat.mul_le_mul_left 1 o0a20)) (Nat.mul_le_mul_left 1 o0a21)) (Nat.mul_le_mul_left 1 o0a22)) (Nat.mul_le_mul_left 1 o0a23)) (Nat.mul_le_mul_left 1 o0)) (Nat.mul_le_mul_left 4 e1a0)) (Nat.mul_le_mul_left 4 e1a1)) (Nat.mul_le_mul_left 4 e1a2)) (Nat.mul_le_mul_left 4 e1b3)) (Nat.mul_le_mul_left 4 e1a4)) (Nat.mul_le_mul_left 4 e1a5)) (Nat.mul_le_mul_left 4 e1a6)) (Nat.mul_le_mul_left 4 e1a7)) (Nat.mul_le_mul_left 4 e1a8)) (Nat.mul_le_mul_left 4 e1b9)) (Nat.mul_le_mul_left 4 e1a10)) (Nat.mul_le_mul_left 4 e1a11)) (Nat.mul_le_mul_left 4 e1a12)) (Nat.mul_le_mul_left 4 e1a13)) (Nat.mul_le_mul_left 4 e1b14)) (Nat.mul_le_mul_left 4 e1a15)) (Nat.mul_le_mul_left 4 e1b16)) (Nat.mul_le_mul_left 4 e1a17)) (Nat.mul_le_mul_left 4 e1b18)) (Nat.mul_le_mul_left 4 e1b19)) (Nat.mul_le_mul_left 4 e1a20)) (Nat.mul_le_mul_left 4 e1b21)) (Nat.mul_le_mul_left 4 e1b22)) (Nat.mul_le_mul_left 4 e1b23)) (Nat.mul_le_mul_left 4 e1)) (Nat.mul_le_mul_left 2 f1a0)) (Nat.mul_le_mul_left 2 f1a1)) (Nat.mul_le_mul_left 2 f1a2)) (Nat.mul_le_mul_left 2 f1a3)) (Nat.mul_le_mul_left 2 f1b4)) (Nat.mul_le_mul_left 2 f1a5)) (Nat.mul_le_mul_left 2 f1a6)) (Nat.mul_le_mul_left 2 f1a7)) (Nat.mul_le_mul_left 2 f1b8)) (Nat.mul_le_mul_left 2 f1a9)) (Nat.mul_le_mul_left 2 f1a10)) (Nat.mul_le_mul_left 2 f1a11)) (Nat.mul_le_mul_left 2 f1b12)) (Nat.mul_le_mul_left 2 f1a13)) (Nat.mul_le_mul_left 2 f1b14)) (Nat.mul_le_mul_left 2 f1a15)) (Nat.mul_le_mul_left 2 f1b16)) (Nat.mul_le_mul_left 2 f1b17)) (Nat.mul_le_mul_left 2 f1a18)) (Nat.mul_le_mul_left 2 f1b19)) (Nat.mul_le_mul_left 2 f1b20)) (Nat.mul_le_mul_left 2 f1b21)) (Nat.mul_le_mul_left 2 f1b22)) (Nat.mul_le_mul_left 2 f1b23)) (Nat.mul_le_mul_left 2 f1)) (Nat.mul_le_mul_left 2 p2a0)) (Nat.mul_le_mul_left 2 p2a1)) (Nat.mul_le_mul_left 2 p2a2)) (Nat.mul_le_mul_left 2 p2a3)) (Nat.mul_le_mul_left 2 p2a4)) (Nat.mul_le_mul_left 2 p2a5)) (Nat.mul_le_mul_left 2 p2a6)) (Nat.mul_le_mul_left 2 p2a7)) (Nat.mul_le_mul_left 2 p2a8)) (Nat.mul_le_mul_left 2 p2b9)) (Nat.mul_le_mul_left 2 p2b10)) (Nat.mul_le_mul_left 2 p2a11)) (Nat.mul_le_mul_left 2 p2a12)) (Nat.mul_le_mul_left 2 p2a13)) (Nat.mul_le_mul_left 2 p2a14)) (Nat.mul_le_mul_left 2 p2b15)) (Nat.mul_le_mul_left 2 p2b16)) (Nat.mul_le_mul_left 2 p2a17)) (Nat.mul_le_mul_left 2 p2b18)) (Nat.mul_le_mul_left 2 p2b19)) (Nat.mul_le_mul_left 2 p2b20)) (Nat.mul_le_mul_left 2 p2b21)) (Nat.mul_le_mul_left 2 p2b22)) (Nat.mul_le_mul_left 2 p2b23)) (Nat.mul_le_mul_left 2 p2)
  have lo : 3 * k ≤ 2 * x12 := by linarith only [clo]
  have hi : 2 * x12 ≤ 3 * k := by linarith only [chi]
  exact two_dvd_of_two_mul (Nat.le_antisymm hi lo)

/-- **Parity.** An integer F7 map at scale `k` on any domain containing `w0`, `w1` and `w2`,
whose values at `w0` and `w1` are invariant under `rhoTau` and whose value at `w2` is the
`rhoS`-transport of its value at `w1`, has `2 ∣ k`. -/
theorem two_dvd_of_local {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k)
    (h0 : D w0) (h1 : D w1) (h2 : D w2)
    (ht0 : ∀ j, C.value w0 (rhoTau j) = C.value w0 j)
    (ht1 : ∀ j, C.value w1 (rhoTau j) = C.value w1 j)
    (hs : ∀ j, C.value w2 (rhoS j) = C.value w1 j) : 2 ∣ k := by
  obtain ⟨dE1, dF1, dF0, dO0, d01, d02⟩ := pair_distances
  have he1 := C.contracts w1 h1 (pin L 4) (C.pin_mem 4)
  have hf1 := C.contracts w1 h1 (pin L 5) (C.pin_mem 5)
  have hf0 := C.contracts w0 h0 (pin L 5) (C.pin_mem 5)
  have ho0 := C.contracts w0 h0 (pin L 7) (C.pin_mem 7)
  have hp1 := C.contracts w0 h0 w1 h1
  have hp2 := C.contracts w0 h0 w2 h2
  rw [dE1] at he1; rw [dF1] at hf1; rw [dF0] at hf0; rw [dO0] at ho0; rw [d01] at hp1; rw [d02] at hp2
  unfold l1 at he1 hf1 hf0 ho0 hp1 hp2
  simp only [pin_value C] at he1 hf1 hf0 ho0
  rw [sum24] at he1 hf1 hf0 ho0 hp1 hp2
  have epv4_0 : pv 4 0 = 0 := by decide
  have epv4_1 : pv 4 1 = 0 := by decide
  have epv4_2 : pv 4 2 = 0 := by decide
  have epv4_3 : pv 4 3 = 2 := by decide
  have epv4_4 : pv 4 4 = 0 := by decide
  have epv4_5 : pv 4 5 = 0 := by decide
  have epv4_6 : pv 4 6 = 0 := by decide
  have epv4_7 : pv 4 7 = 0 := by decide
  have epv4_8 : pv 4 8 = 0 := by decide
  have epv4_9 : pv 4 9 = 3 := by decide
  have epv4_10 : pv 4 10 = 0 := by decide
  have epv4_11 : pv 4 11 = 0 := by decide
  have epv4_12 : pv 4 12 = 0 := by decide
  have epv4_13 : pv 4 13 = 0 := by decide
  have epv4_14 : pv 4 14 = 3 := by decide
  have epv4_15 : pv 4 15 = 0 := by decide
  have epv4_16 : pv 4 16 = 1 := by decide
  have epv4_17 : pv 4 17 = 0 := by decide
  have epv4_18 : pv 4 18 = 3 := by decide
  have epv4_19 : pv 4 19 = 1 := by decide
  have epv4_20 : pv 4 20 = 0 := by decide
  have epv4_21 : pv 4 21 = 1 := by decide
  have epv4_22 : pv 4 22 = 4 := by decide
  have epv4_23 : pv 4 23 = 2 := by decide
  have epv5_0 : pv 5 0 = 0 := by decide
  have epv5_1 : pv 5 1 = 0 := by decide
  have epv5_2 : pv 5 2 = 0 := by decide
  have epv5_3 : pv 5 3 = 0 := by decide
  have epv5_4 : pv 5 4 = 3 := by decide
  have epv5_5 : pv 5 5 = 0 := by decide
  have epv5_6 : pv 5 6 = 0 := by decide
  have epv5_7 : pv 5 7 = 0 := by decide
  have epv5_8 : pv 5 8 = 2 := by decide
  have epv5_9 : pv 5 9 = 0 := by decide
  have epv5_10 : pv 5 10 = 0 := by decide
  have epv5_11 : pv 5 11 = 0 := by decide
  have epv5_12 : pv 5 12 = 3 := by decide
  have epv5_13 : pv 5 13 = 0 := by decide
  have epv5_14 : pv 5 14 = 3 := by decide
  have epv5_15 : pv 5 15 = 0 := by decide
  have epv5_16 : pv 5 16 = 1 := by decide
  have epv5_17 : pv 5 17 = 1 := by decide
  have epv5_18 : pv 5 18 = 0 := by decide
  have epv5_19 : pv 5 19 = 1 := by decide
  have epv5_20 : pv 5 20 = 1 := by decide
  have epv5_21 : pv 5 21 = 1 := by decide
  have epv5_22 : pv 5 22 = 4 := by decide
  have epv5_23 : pv 5 23 = 2 := by decide
  have epv7_0 : pv 7 0 = 0 := by decide
  have epv7_1 : pv 7 1 = 0 := by decide
  have epv7_2 : pv 7 2 = 0 := by decide
  have epv7_3 : pv 7 3 = 0 := by decide
  have epv7_4 : pv 7 4 = 0 := by decide
  have epv7_5 : pv 7 5 = 0 := by decide
  have epv7_6 : pv 7 6 = 0 := by decide
  have epv7_7 : pv 7 7 = 0 := by decide
  have epv7_8 : pv 7 8 = 0 := by decide
  have epv7_9 : pv 7 9 = 0 := by decide
  have epv7_10 : pv 7 10 = 0 := by decide
  have epv7_11 : pv 7 11 = 0 := by decide
  have epv7_12 : pv 7 12 = 0 := by decide
  have epv7_13 : pv 7 13 = 0 := by decide
  have epv7_14 : pv 7 14 = 0 := by decide
  have epv7_15 : pv 7 15 = 0 := by decide
  have epv7_16 : pv 7 16 = 0 := by decide
  have epv7_17 : pv 7 17 = 0 := by decide
  have epv7_18 : pv 7 18 = 0 := by decide
  have epv7_19 : pv 7 19 = 0 := by decide
  have epv7_20 : pv 7 20 = 0 := by decide
  have epv7_21 : pv 7 21 = 0 := by decide
  have epv7_22 : pv 7 22 = 0 := by decide
  have epv7_23 : pv 7 23 = 0 := by decide
  simp only [epv4_0, epv4_1, epv4_2, epv4_3, epv4_4, epv4_5, epv4_6, epv4_7, epv4_8, epv4_9, epv4_10, epv4_11, epv4_12, epv4_13, epv4_14, epv4_15, epv4_16, epv4_17, epv4_18, epv4_19, epv4_20, epv4_21, epv4_22, epv4_23, epv5_0, epv5_1, epv5_2, epv5_3, epv5_4, epv5_5, epv5_6, epv5_7, epv5_8, epv5_9, epv5_10, epv5_11, epv5_12, epv5_13, epv5_14, epv5_15, epv5_16, epv5_17, epv5_18, epv5_19, epv5_20, epv5_21, epv5_22, epv5_23, epv7_0, epv7_1, epv7_2, epv7_3, epv7_4, epv7_5, epv7_6, epv7_7, epv7_8, epv7_9, epv7_10, epv7_11, epv7_12, epv7_13, epv7_14, epv7_15, epv7_16, epv7_17, epv7_18, epv7_19, epv7_20, epv7_21, epv7_22, epv7_23] at he1 hf1 hf0 ho0
  clear epv4_0 epv4_1 epv4_2 epv4_3 epv4_4 epv4_5 epv4_6 epv4_7 epv4_8 epv4_9 epv4_10 epv4_11 epv4_12 epv4_13 epv4_14 epv4_15 epv4_16 epv4_17 epv4_18 epv4_19 epv4_20 epv4_21 epv4_22 epv4_23 epv5_0 epv5_1 epv5_2 epv5_3 epv5_4 epv5_5 epv5_6 epv5_7 epv5_8 epv5_9 epv5_10 epv5_11 epv5_12 epv5_13 epv5_14 epv5_15 epv5_16 epv5_17 epv5_18 epv5_19 epv5_20 epv5_21 epv5_22 epv5_23 epv7_0 epv7_1 epv7_2 epv7_3 epv7_4 epv7_5 epv7_6 epv7_7 epv7_8 epv7_9 epv7_10 epv7_11 epv7_12 epv7_13 epv7_14 epv7_15 epv7_16 epv7_17 epv7_18 epv7_19 epv7_20 epv7_21 epv7_22 epv7_23
  have bx0 : C.value w0 0 ≤ k * 3 := by
    have h := C.bound _ h0 0; rwa [show beta 0 = 3 by decide] at h
  have bx1 : C.value w0 1 ≤ k * 2 := by
    have h := C.bound _ h0 1; rwa [show beta 1 = 2 by decide] at h
  have bx2 : C.value w0 2 ≤ k * 3 := by
    have h := C.bound _ h0 2; rwa [show beta 2 = 3 by decide] at h
  have bx3 : C.value w0 3 ≤ k * 2 := by
    have h := C.bound _ h0 3; rwa [show beta 3 = 2 by decide] at h
  have bx4 : C.value w0 4 ≤ k * 3 := by
    have h := C.bound _ h0 4; rwa [show beta 4 = 3 by decide] at h
  have bx5 : C.value w0 5 ≤ k * 2 := by
    have h := C.bound _ h0 5; rwa [show beta 5 = 2 by decide] at h
  have bx6 : C.value w0 6 ≤ k * 2 := by
    have h := C.bound _ h0 6; rwa [show beta 6 = 2 by decide] at h
  have bx7 : C.value w0 7 ≤ k * 2 := by
    have h := C.bound _ h0 7; rwa [show beta 7 = 2 by decide] at h
  have bx8 : C.value w0 8 ≤ k * 2 := by
    have h := C.bound _ h0 8; rwa [show beta 8 = 2 by decide] at h
  have bx9 : C.value w0 9 ≤ k * 3 := by
    have h := C.bound _ h0 9; rwa [show beta 9 = 3 by decide] at h
  have bx10 : C.value w0 10 ≤ k * 3 := by
    have h := C.bound _ h0 10; rwa [show beta 10 = 3 by decide] at h
  have bx11 : C.value w0 11 ≤ k * 3 := by
    have h := C.bound _ h0 11; rwa [show beta 11 = 3 by decide] at h
  have bx12 : C.value w0 12 ≤ k * 3 := by
    have h := C.bound _ h0 12; rwa [show beta 12 = 3 by decide] at h
  have bx13 : C.value w0 13 ≤ k * 3 := by
    have h := C.bound _ h0 13; rwa [show beta 13 = 3 by decide] at h
  have bx14 : C.value w0 14 ≤ k * 3 := by
    have h := C.bound _ h0 14; rwa [show beta 14 = 3 by decide] at h
  have bx15 : C.value w0 15 ≤ k * 1 := by
    have h := C.bound _ h0 15; rwa [show beta 15 = 1 by decide] at h
  have bx16 : C.value w0 16 ≤ k * 1 := by
    have h := C.bound _ h0 16; rwa [show beta 16 = 1 by decide] at h
  have bx17 : C.value w0 17 ≤ k * 1 := by
    have h := C.bound _ h0 17; rwa [show beta 17 = 1 by decide] at h
  have bx18 : C.value w0 18 ≤ k * 3 := by
    have h := C.bound _ h0 18; rwa [show beta 18 = 3 by decide] at h
  have bx19 : C.value w0 19 ≤ k * 1 := by
    have h := C.bound _ h0 19; rwa [show beta 19 = 1 by decide] at h
  have bx20 : C.value w0 20 ≤ k * 1 := by
    have h := C.bound _ h0 20; rwa [show beta 20 = 1 by decide] at h
  have bx21 : C.value w0 21 ≤ k * 1 := by
    have h := C.bound _ h0 21; rwa [show beta 21 = 1 by decide] at h
  have bx22 : C.value w0 22 ≤ k * 4 := by
    have h := C.bound _ h0 22; rwa [show beta 22 = 4 by decide] at h
  have bx23 : C.value w0 23 ≤ k * 2 := by
    have h := C.bound _ h0 23; rwa [show beta 23 = 2 by decide] at h
  have by0 : C.value w1 0 ≤ k * 3 := by
    have h := C.bound _ h1 0; rwa [show beta 0 = 3 by decide] at h
  have by1 : C.value w1 1 ≤ k * 2 := by
    have h := C.bound _ h1 1; rwa [show beta 1 = 2 by decide] at h
  have by2 : C.value w1 2 ≤ k * 3 := by
    have h := C.bound _ h1 2; rwa [show beta 2 = 3 by decide] at h
  have by3 : C.value w1 3 ≤ k * 2 := by
    have h := C.bound _ h1 3; rwa [show beta 3 = 2 by decide] at h
  have by4 : C.value w1 4 ≤ k * 3 := by
    have h := C.bound _ h1 4; rwa [show beta 4 = 3 by decide] at h
  have by5 : C.value w1 5 ≤ k * 2 := by
    have h := C.bound _ h1 5; rwa [show beta 5 = 2 by decide] at h
  have by6 : C.value w1 6 ≤ k * 2 := by
    have h := C.bound _ h1 6; rwa [show beta 6 = 2 by decide] at h
  have by7 : C.value w1 7 ≤ k * 2 := by
    have h := C.bound _ h1 7; rwa [show beta 7 = 2 by decide] at h
  have by8 : C.value w1 8 ≤ k * 2 := by
    have h := C.bound _ h1 8; rwa [show beta 8 = 2 by decide] at h
  have by9 : C.value w1 9 ≤ k * 3 := by
    have h := C.bound _ h1 9; rwa [show beta 9 = 3 by decide] at h
  have by10 : C.value w1 10 ≤ k * 3 := by
    have h := C.bound _ h1 10; rwa [show beta 10 = 3 by decide] at h
  have by11 : C.value w1 11 ≤ k * 3 := by
    have h := C.bound _ h1 11; rwa [show beta 11 = 3 by decide] at h
  have by12 : C.value w1 12 ≤ k * 3 := by
    have h := C.bound _ h1 12; rwa [show beta 12 = 3 by decide] at h
  have by13 : C.value w1 13 ≤ k * 3 := by
    have h := C.bound _ h1 13; rwa [show beta 13 = 3 by decide] at h
  have by14 : C.value w1 14 ≤ k * 3 := by
    have h := C.bound _ h1 14; rwa [show beta 14 = 3 by decide] at h
  have by15 : C.value w1 15 ≤ k * 1 := by
    have h := C.bound _ h1 15; rwa [show beta 15 = 1 by decide] at h
  have by16 : C.value w1 16 ≤ k * 1 := by
    have h := C.bound _ h1 16; rwa [show beta 16 = 1 by decide] at h
  have by17 : C.value w1 17 ≤ k * 1 := by
    have h := C.bound _ h1 17; rwa [show beta 17 = 1 by decide] at h
  have by18 : C.value w1 18 ≤ k * 3 := by
    have h := C.bound _ h1 18; rwa [show beta 18 = 3 by decide] at h
  have by19 : C.value w1 19 ≤ k * 1 := by
    have h := C.bound _ h1 19; rwa [show beta 19 = 1 by decide] at h
  have by20 : C.value w1 20 ≤ k * 1 := by
    have h := C.bound _ h1 20; rwa [show beta 20 = 1 by decide] at h
  have by21 : C.value w1 21 ≤ k * 1 := by
    have h := C.bound _ h1 21; rwa [show beta 21 = 1 by decide] at h
  have by22 : C.value w1 22 ≤ k * 4 := by
    have h := C.bound _ h1 22; rwa [show beta 22 = 4 by decide] at h
  have by23 : C.value w1 23 ≤ k * 2 := by
    have h := C.bound _ h1 23; rwa [show beta 23 = 2 by decide] at h
  have bz0 : C.value w2 0 ≤ k * 3 := by
    have h := C.bound _ h2 0; rwa [show beta 0 = 3 by decide] at h
  have bz1 : C.value w2 1 ≤ k * 2 := by
    have h := C.bound _ h2 1; rwa [show beta 1 = 2 by decide] at h
  have bz2 : C.value w2 2 ≤ k * 3 := by
    have h := C.bound _ h2 2; rwa [show beta 2 = 3 by decide] at h
  have bz3 : C.value w2 3 ≤ k * 2 := by
    have h := C.bound _ h2 3; rwa [show beta 3 = 2 by decide] at h
  have bz4 : C.value w2 4 ≤ k * 3 := by
    have h := C.bound _ h2 4; rwa [show beta 4 = 3 by decide] at h
  have bz5 : C.value w2 5 ≤ k * 2 := by
    have h := C.bound _ h2 5; rwa [show beta 5 = 2 by decide] at h
  have bz6 : C.value w2 6 ≤ k * 2 := by
    have h := C.bound _ h2 6; rwa [show beta 6 = 2 by decide] at h
  have bz7 : C.value w2 7 ≤ k * 2 := by
    have h := C.bound _ h2 7; rwa [show beta 7 = 2 by decide] at h
  have bz8 : C.value w2 8 ≤ k * 2 := by
    have h := C.bound _ h2 8; rwa [show beta 8 = 2 by decide] at h
  have bz9 : C.value w2 9 ≤ k * 3 := by
    have h := C.bound _ h2 9; rwa [show beta 9 = 3 by decide] at h
  have bz10 : C.value w2 10 ≤ k * 3 := by
    have h := C.bound _ h2 10; rwa [show beta 10 = 3 by decide] at h
  have bz11 : C.value w2 11 ≤ k * 3 := by
    have h := C.bound _ h2 11; rwa [show beta 11 = 3 by decide] at h
  have bz12 : C.value w2 12 ≤ k * 3 := by
    have h := C.bound _ h2 12; rwa [show beta 12 = 3 by decide] at h
  have bz13 : C.value w2 13 ≤ k * 3 := by
    have h := C.bound _ h2 13; rwa [show beta 13 = 3 by decide] at h
  have bz14 : C.value w2 14 ≤ k * 3 := by
    have h := C.bound _ h2 14; rwa [show beta 14 = 3 by decide] at h
  have bz15 : C.value w2 15 ≤ k * 1 := by
    have h := C.bound _ h2 15; rwa [show beta 15 = 1 by decide] at h
  have bz16 : C.value w2 16 ≤ k * 1 := by
    have h := C.bound _ h2 16; rwa [show beta 16 = 1 by decide] at h
  have bz17 : C.value w2 17 ≤ k * 1 := by
    have h := C.bound _ h2 17; rwa [show beta 17 = 1 by decide] at h
  have bz18 : C.value w2 18 ≤ k * 3 := by
    have h := C.bound _ h2 18; rwa [show beta 18 = 3 by decide] at h
  have bz19 : C.value w2 19 ≤ k * 1 := by
    have h := C.bound _ h2 19; rwa [show beta 19 = 1 by decide] at h
  have bz20 : C.value w2 20 ≤ k * 1 := by
    have h := C.bound _ h2 20; rwa [show beta 20 = 1 by decide] at h
  have bz21 : C.value w2 21 ≤ k * 1 := by
    have h := C.bound _ h2 21; rwa [show beta 21 = 1 by decide] at h
  have bz22 : C.value w2 22 ≤ k * 4 := by
    have h := C.bound _ h2 22; rwa [show beta 22 = 4 by decide] at h
  have bz23 : C.value w2 23 ≤ k * 2 := by
    have h := C.bound _ h2 23; rwa [show beta 23 = 2 by decide] at h
  have tx0 : C.value w0 0 = C.value w0 2 := by
    have h := ht0 0; rw [show rhoTau 0 = 2 by decide] at h; exact h.symm
  have tx1 : C.value w0 1 = C.value w0 3 := by
    have h := ht0 1; rw [show rhoTau 1 = 3 by decide] at h; exact h.symm
  have tx6 : C.value w0 6 = C.value w0 7 := by
    have h := ht0 6; rw [show rhoTau 6 = 7 by decide] at h; exact h.symm
  have tx9 : C.value w0 9 = C.value w0 11 := by
    have h := ht0 9; rw [show rhoTau 9 = 11 by decide] at h; exact h.symm
  have tx10 : C.value w0 10 = C.value w0 13 := by
    have h := ht0 10; rw [show rhoTau 10 = 13 by decide] at h; exact h.symm
  have tx12 : C.value w0 12 = C.value w0 14 := by
    have h := ht0 12; rw [show rhoTau 12 = 14 by decide] at h; exact h.symm
  have tx16 : C.value w0 16 = C.value w0 17 := by
    have h := ht0 16; rw [show rhoTau 16 = 17 by decide] at h; exact h.symm
  have tx20 : C.value w0 20 = C.value w0 21 := by
    have h := ht0 20; rw [show rhoTau 20 = 21 by decide] at h; exact h.symm
  have ty0 : C.value w1 0 = C.value w1 2 := by
    have h := ht1 0; rw [show rhoTau 0 = 2 by decide] at h; exact h.symm
  have ty1 : C.value w1 1 = C.value w1 3 := by
    have h := ht1 1; rw [show rhoTau 1 = 3 by decide] at h; exact h.symm
  have ty6 : C.value w1 6 = C.value w1 7 := by
    have h := ht1 6; rw [show rhoTau 6 = 7 by decide] at h; exact h.symm
  have ty9 : C.value w1 9 = C.value w1 11 := by
    have h := ht1 9; rw [show rhoTau 9 = 11 by decide] at h; exact h.symm
  have ty10 : C.value w1 10 = C.value w1 13 := by
    have h := ht1 10; rw [show rhoTau 10 = 13 by decide] at h; exact h.symm
  have ty12 : C.value w1 12 = C.value w1 14 := by
    have h := ht1 12; rw [show rhoTau 12 = 14 by decide] at h; exact h.symm
  have ty16 : C.value w1 16 = C.value w1 17 := by
    have h := ht1 16; rw [show rhoTau 16 = 17 by decide] at h; exact h.symm
  have ty20 : C.value w1 20 = C.value w1 21 := by
    have h := ht1 20; rw [show rhoTau 20 = 21 by decide] at h; exact h.symm
  have s0 : C.value w1 0 = C.value w2 4 := by
    have h := hs 0; rw [show rhoS 0 = 4 by decide] at h; exact h.symm
  have s1 : C.value w1 1 = C.value w2 5 := by
    have h := hs 1; rw [show rhoS 1 = 5 by decide] at h; exact h.symm
  have s2 : C.value w1 2 = C.value w2 2 := by
    have h := hs 2; rw [show rhoS 2 = 2 by decide] at h; exact h.symm
  have s3 : C.value w1 3 = C.value w2 3 := by
    have h := hs 3; rw [show rhoS 3 = 3 by decide] at h; exact h.symm
  have s4 : C.value w1 4 = C.value w2 0 := by
    have h := hs 4; rw [show rhoS 4 = 0 by decide] at h; exact h.symm
  have s5 : C.value w1 5 = C.value w2 1 := by
    have h := hs 5; rw [show rhoS 5 = 1 by decide] at h; exact h.symm
  have s6 : C.value w1 6 = C.value w2 8 := by
    have h := hs 6; rw [show rhoS 6 = 8 by decide] at h; exact h.symm
  have s7 : C.value w1 7 = C.value w2 7 := by
    have h := hs 7; rw [show rhoS 7 = 7 by decide] at h; exact h.symm
  have s8 : C.value w1 8 = C.value w2 6 := by
    have h := hs 8; rw [show rhoS 8 = 6 by decide] at h; exact h.symm
  have s9 : C.value w1 9 = C.value w2 14 := by
    have h := hs 9; rw [show rhoS 9 = 14 by decide] at h; exact h.symm
  have s10 : C.value w1 10 = C.value w2 12 := by
    have h := hs 10; rw [show rhoS 10 = 12 by decide] at h; exact h.symm
  have s11 : C.value w1 11 = C.value w2 13 := by
    have h := hs 11; rw [show rhoS 11 = 13 by decide] at h; exact h.symm
  have s12 : C.value w1 12 = C.value w2 10 := by
    have h := hs 12; rw [show rhoS 12 = 10 by decide] at h; exact h.symm
  have s13 : C.value w1 13 = C.value w2 11 := by
    have h := hs 13; rw [show rhoS 13 = 11 by decide] at h; exact h.symm
  have s14 : C.value w1 14 = C.value w2 9 := by
    have h := hs 14; rw [show rhoS 14 = 9 by decide] at h; exact h.symm
  have s15 : C.value w1 15 = C.value w2 17 := by
    have h := hs 15; rw [show rhoS 15 = 17 by decide] at h; exact h.symm
  have s16 : C.value w1 16 = C.value w2 16 := by
    have h := hs 16; rw [show rhoS 16 = 16 by decide] at h; exact h.symm
  have s17 : C.value w1 17 = C.value w2 15 := by
    have h := hs 17; rw [show rhoS 17 = 15 by decide] at h; exact h.symm
  have s18 : C.value w1 18 = C.value w2 18 := by
    have h := hs 18; rw [show rhoS 18 = 18 by decide] at h; exact h.symm
  have s19 : C.value w1 19 = C.value w2 21 := by
    have h := hs 19; rw [show rhoS 19 = 21 by decide] at h; exact h.symm
  have s20 : C.value w1 20 = C.value w2 20 := by
    have h := hs 20; rw [show rhoS 20 = 20 by decide] at h; exact h.symm
  have s21 : C.value w1 21 = C.value w2 19 := by
    have h := hs 21; rw [show rhoS 21 = 19 by decide] at h; exact h.symm
  have s22 : C.value w1 22 = C.value w2 22 := by
    have h := hs 22; rw [show rhoS 22 = 22 by decide] at h; exact h.symm
  have s23 : C.value w1 23 = C.value w2 23 := by
    have h := hs 23; rw [show rhoS 23 = 23 by decide] at h; exact h.symm
  exact pair_arith k (C.value w0 0) (C.value w0 1) (C.value w0 2) (C.value w0 3) (C.value w0 4) (C.value w0 5) (C.value w0 6) (C.value w0 7) (C.value w0 8) (C.value w0 9) (C.value w0 10) (C.value w0 11) (C.value w0 12) (C.value w0 13) (C.value w0 14) (C.value w0 15) (C.value w0 16) (C.value w0 17) (C.value w0 18) (C.value w0 19) (C.value w0 20) (C.value w0 21) (C.value w0 22) (C.value w0 23) (C.value w1 0) (C.value w1 1) (C.value w1 2) (C.value w1 3) (C.value w1 4) (C.value w1 5) (C.value w1 6) (C.value w1 7) (C.value w1 8) (C.value w1 9) (C.value w1 10) (C.value w1 11) (C.value w1 12) (C.value w1 13) (C.value w1 14) (C.value w1 15) (C.value w1 16) (C.value w1 17) (C.value w1 18) (C.value w1 19) (C.value w1 20) (C.value w1 21) (C.value w1 22) (C.value w1 23) (C.value w2 0) (C.value w2 1) (C.value w2 2) (C.value w2 3) (C.value w2 4) (C.value w2 5) (C.value w2 6) (C.value w2 7) (C.value w2 8) (C.value w2 9) (C.value w2 10) (C.value w2 11) (C.value w2 12) (C.value w2 13) (C.value w2 14) (C.value w2 15) (C.value w2 16) (C.value w2 17) (C.value w2 18) (C.value w2 19) (C.value w2 20) (C.value w2 21) (C.value w2 22) (C.value w2 23) (Nat.dist (C.value w1 0) (k * 0)) (Nat.dist (C.value w1 1) (k * 0)) (Nat.dist (C.value w1 2) (k * 0)) (Nat.dist (C.value w1 3) (k * 2)) (Nat.dist (C.value w1 4) (k * 0)) (Nat.dist (C.value w1 5) (k * 0)) (Nat.dist (C.value w1 6) (k * 0)) (Nat.dist (C.value w1 7) (k * 0)) (Nat.dist (C.value w1 8) (k * 0)) (Nat.dist (C.value w1 9) (k * 3)) (Nat.dist (C.value w1 10) (k * 0)) (Nat.dist (C.value w1 11) (k * 0)) (Nat.dist (C.value w1 12) (k * 0)) (Nat.dist (C.value w1 13) (k * 0)) (Nat.dist (C.value w1 14) (k * 3)) (Nat.dist (C.value w1 15) (k * 0)) (Nat.dist (C.value w1 16) (k * 1)) (Nat.dist (C.value w1 17) (k * 0)) (Nat.dist (C.value w1 18) (k * 3)) (Nat.dist (C.value w1 19) (k * 1)) (Nat.dist (C.value w1 20) (k * 0)) (Nat.dist (C.value w1 21) (k * 1)) (Nat.dist (C.value w1 22) (k * 4)) (Nat.dist (C.value w1 23) (k * 2)) (Nat.dist (C.value w1 0) (k * 0)) (Nat.dist (C.value w1 1) (k * 0)) (Nat.dist (C.value w1 2) (k * 0)) (Nat.dist (C.value w1 3) (k * 0)) (Nat.dist (C.value w1 4) (k * 3)) (Nat.dist (C.value w1 5) (k * 0)) (Nat.dist (C.value w1 6) (k * 0)) (Nat.dist (C.value w1 7) (k * 0)) (Nat.dist (C.value w1 8) (k * 2)) (Nat.dist (C.value w1 9) (k * 0)) (Nat.dist (C.value w1 10) (k * 0)) (Nat.dist (C.value w1 11) (k * 0)) (Nat.dist (C.value w1 12) (k * 3)) (Nat.dist (C.value w1 13) (k * 0)) (Nat.dist (C.value w1 14) (k * 3)) (Nat.dist (C.value w1 15) (k * 0)) (Nat.dist (C.value w1 16) (k * 1)) (Nat.dist (C.value w1 17) (k * 1)) (Nat.dist (C.value w1 18) (k * 0)) (Nat.dist (C.value w1 19) (k * 1)) (Nat.dist (C.value w1 20) (k * 1)) (Nat.dist (C.value w1 21) (k * 1)) (Nat.dist (C.value w1 22) (k * 4)) (Nat.dist (C.value w1 23) (k * 2)) (Nat.dist (C.value w0 0) (k * 0)) (Nat.dist (C.value w0 1) (k * 0)) (Nat.dist (C.value w0 2) (k * 0)) (Nat.dist (C.value w0 3) (k * 0)) (Nat.dist (C.value w0 4) (k * 3)) (Nat.dist (C.value w0 5) (k * 0)) (Nat.dist (C.value w0 6) (k * 0)) (Nat.dist (C.value w0 7) (k * 0)) (Nat.dist (C.value w0 8) (k * 2)) (Nat.dist (C.value w0 9) (k * 0)) (Nat.dist (C.value w0 10) (k * 0)) (Nat.dist (C.value w0 11) (k * 0)) (Nat.dist (C.value w0 12) (k * 3)) (Nat.dist (C.value w0 13) (k * 0)) (Nat.dist (C.value w0 14) (k * 3)) (Nat.dist (C.value w0 15) (k * 0)) (Nat.dist (C.value w0 16) (k * 1)) (Nat.dist (C.value w0 17) (k * 1)) (Nat.dist (C.value w0 18) (k * 0)) (Nat.dist (C.value w0 19) (k * 1)) (Nat.dist (C.value w0 20) (k * 1)) (Nat.dist (C.value w0 21) (k * 1)) (Nat.dist (C.value w0 22) (k * 4)) (Nat.dist (C.value w0 23) (k * 2)) (Nat.dist (C.value w0 0) (k * 0)) (Nat.dist (C.value w0 1) (k * 0)) (Nat.dist (C.value w0 2) (k * 0)) (Nat.dist (C.value w0 3) (k * 0)) (Nat.dist (C.value w0 4) (k * 0)) (Nat.dist (C.value w0 5) (k * 0)) (Nat.dist (C.value w0 6) (k * 0)) (Nat.dist (C.value w0 7) (k * 0)) (Nat.dist (C.value w0 8) (k * 0)) (Nat.dist (C.value w0 9) (k * 0)) (Nat.dist (C.value w0 10) (k * 0)) (Nat.dist (C.value w0 11) (k * 0)) (Nat.dist (C.value w0 12) (k * 0)) (Nat.dist (C.value w0 13) (k * 0)) (Nat.dist (C.value w0 14) (k * 0)) (Nat.dist (C.value w0 15) (k * 0)) (Nat.dist (C.value w0 16) (k * 0)) (Nat.dist (C.value w0 17) (k * 0)) (Nat.dist (C.value w0 18) (k * 0)) (Nat.dist (C.value w0 19) (k * 0)) (Nat.dist (C.value w0 20) (k * 0)) (Nat.dist (C.value w0 21) (k * 0)) (Nat.dist (C.value w0 22) (k * 0)) (Nat.dist (C.value w0 23) (k * 0)) (Nat.dist (C.value w0 0) (C.value w1 0)) (Nat.dist (C.value w0 1) (C.value w1 1)) (Nat.dist (C.value w0 2) (C.value w1 2)) (Nat.dist (C.value w0 3) (C.value w1 3)) (Nat.dist (C.value w0 4) (C.value w1 4)) (Nat.dist (C.value w0 5) (C.value w1 5)) (Nat.dist (C.value w0 6) (C.value w1 6)) (Nat.dist (C.value w0 7) (C.value w1 7)) (Nat.dist (C.value w0 8) (C.value w1 8)) (Nat.dist (C.value w0 9) (C.value w1 9)) (Nat.dist (C.value w0 10) (C.value w1 10)) (Nat.dist (C.value w0 11) (C.value w1 11)) (Nat.dist (C.value w0 12) (C.value w1 12)) (Nat.dist (C.value w0 13) (C.value w1 13)) (Nat.dist (C.value w0 14) (C.value w1 14)) (Nat.dist (C.value w0 15) (C.value w1 15)) (Nat.dist (C.value w0 16) (C.value w1 16)) (Nat.dist (C.value w0 17) (C.value w1 17)) (Nat.dist (C.value w0 18) (C.value w1 18)) (Nat.dist (C.value w0 19) (C.value w1 19)) (Nat.dist (C.value w0 20) (C.value w1 20)) (Nat.dist (C.value w0 21) (C.value w1 21)) (Nat.dist (C.value w0 22) (C.value w1 22)) (Nat.dist (C.value w0 23) (C.value w1 23)) (Nat.dist (C.value w0 0) (C.value w2 0)) (Nat.dist (C.value w0 1) (C.value w2 1)) (Nat.dist (C.value w0 2) (C.value w2 2)) (Nat.dist (C.value w0 3) (C.value w2 3)) (Nat.dist (C.value w0 4) (C.value w2 4)) (Nat.dist (C.value w0 5) (C.value w2 5)) (Nat.dist (C.value w0 6) (C.value w2 6)) (Nat.dist (C.value w0 7) (C.value w2 7)) (Nat.dist (C.value w0 8) (C.value w2 8)) (Nat.dist (C.value w0 9) (C.value w2 9)) (Nat.dist (C.value w0 10) (C.value w2 10)) (Nat.dist (C.value w0 11) (C.value w2 11)) (Nat.dist (C.value w0 12) (C.value w2 12)) (Nat.dist (C.value w0 13) (C.value w2 13)) (Nat.dist (C.value w0 14) (C.value w2 14)) (Nat.dist (C.value w0 15) (C.value w2 15)) (Nat.dist (C.value w0 16) (C.value w2 16)) (Nat.dist (C.value w0 17) (C.value w2 17)) (Nat.dist (C.value w0 18) (C.value w2 18)) (Nat.dist (C.value w0 19) (C.value w2 19)) (Nat.dist (C.value w0 20) (C.value w2 20)) (Nat.dist (C.value w0 21) (C.value w2 21)) (Nat.dist (C.value w0 22) (C.value w2 22)) (Nat.dist (C.value w0 23) (C.value w2 23)) (le_dist_add_right' (C.value w1 0) (k * 0)) (le_dist_add_left' (C.value w1 0) (k * 0)) (le_dist_add_right' (C.value w1 1) (k * 0)) (le_dist_add_left' (C.value w1 1) (k * 0)) (le_dist_add_right' (C.value w1 2) (k * 0)) (le_dist_add_left' (C.value w1 2) (k * 0)) (le_dist_add_right' (C.value w1 3) (k * 2)) (le_dist_add_left' (C.value w1 3) (k * 2)) (le_dist_add_right' (C.value w1 4) (k * 0)) (le_dist_add_left' (C.value w1 4) (k * 0)) (le_dist_add_right' (C.value w1 5) (k * 0)) (le_dist_add_left' (C.value w1 5) (k * 0)) (le_dist_add_right' (C.value w1 6) (k * 0)) (le_dist_add_left' (C.value w1 6) (k * 0)) (le_dist_add_right' (C.value w1 7) (k * 0)) (le_dist_add_left' (C.value w1 7) (k * 0)) (le_dist_add_right' (C.value w1 8) (k * 0)) (le_dist_add_left' (C.value w1 8) (k * 0)) (le_dist_add_right' (C.value w1 9) (k * 3)) (le_dist_add_left' (C.value w1 9) (k * 3)) (le_dist_add_right' (C.value w1 10) (k * 0)) (le_dist_add_left' (C.value w1 10) (k * 0)) (le_dist_add_right' (C.value w1 11) (k * 0)) (le_dist_add_left' (C.value w1 11) (k * 0)) (le_dist_add_right' (C.value w1 12) (k * 0)) (le_dist_add_left' (C.value w1 12) (k * 0)) (le_dist_add_right' (C.value w1 13) (k * 0)) (le_dist_add_left' (C.value w1 13) (k * 0)) (le_dist_add_right' (C.value w1 14) (k * 3)) (le_dist_add_left' (C.value w1 14) (k * 3)) (le_dist_add_right' (C.value w1 15) (k * 0)) (le_dist_add_left' (C.value w1 15) (k * 0)) (le_dist_add_right' (C.value w1 16) (k * 1)) (le_dist_add_left' (C.value w1 16) (k * 1)) (le_dist_add_right' (C.value w1 17) (k * 0)) (le_dist_add_left' (C.value w1 17) (k * 0)) (le_dist_add_right' (C.value w1 18) (k * 3)) (le_dist_add_left' (C.value w1 18) (k * 3)) (le_dist_add_right' (C.value w1 19) (k * 1)) (le_dist_add_left' (C.value w1 19) (k * 1)) (le_dist_add_right' (C.value w1 20) (k * 0)) (le_dist_add_left' (C.value w1 20) (k * 0)) (le_dist_add_right' (C.value w1 21) (k * 1)) (le_dist_add_left' (C.value w1 21) (k * 1)) (le_dist_add_right' (C.value w1 22) (k * 4)) (le_dist_add_left' (C.value w1 22) (k * 4)) (le_dist_add_right' (C.value w1 23) (k * 2)) (le_dist_add_left' (C.value w1 23) (k * 2)) he1 (le_dist_add_right' (C.value w1 0) (k * 0)) (le_dist_add_left' (C.value w1 0) (k * 0)) (le_dist_add_right' (C.value w1 1) (k * 0)) (le_dist_add_left' (C.value w1 1) (k * 0)) (le_dist_add_right' (C.value w1 2) (k * 0)) (le_dist_add_left' (C.value w1 2) (k * 0)) (le_dist_add_right' (C.value w1 3) (k * 0)) (le_dist_add_left' (C.value w1 3) (k * 0)) (le_dist_add_right' (C.value w1 4) (k * 3)) (le_dist_add_left' (C.value w1 4) (k * 3)) (le_dist_add_right' (C.value w1 5) (k * 0)) (le_dist_add_left' (C.value w1 5) (k * 0)) (le_dist_add_right' (C.value w1 6) (k * 0)) (le_dist_add_left' (C.value w1 6) (k * 0)) (le_dist_add_right' (C.value w1 7) (k * 0)) (le_dist_add_left' (C.value w1 7) (k * 0)) (le_dist_add_right' (C.value w1 8) (k * 2)) (le_dist_add_left' (C.value w1 8) (k * 2)) (le_dist_add_right' (C.value w1 9) (k * 0)) (le_dist_add_left' (C.value w1 9) (k * 0)) (le_dist_add_right' (C.value w1 10) (k * 0)) (le_dist_add_left' (C.value w1 10) (k * 0)) (le_dist_add_right' (C.value w1 11) (k * 0)) (le_dist_add_left' (C.value w1 11) (k * 0)) (le_dist_add_right' (C.value w1 12) (k * 3)) (le_dist_add_left' (C.value w1 12) (k * 3)) (le_dist_add_right' (C.value w1 13) (k * 0)) (le_dist_add_left' (C.value w1 13) (k * 0)) (le_dist_add_right' (C.value w1 14) (k * 3)) (le_dist_add_left' (C.value w1 14) (k * 3)) (le_dist_add_right' (C.value w1 15) (k * 0)) (le_dist_add_left' (C.value w1 15) (k * 0)) (le_dist_add_right' (C.value w1 16) (k * 1)) (le_dist_add_left' (C.value w1 16) (k * 1)) (le_dist_add_right' (C.value w1 17) (k * 1)) (le_dist_add_left' (C.value w1 17) (k * 1)) (le_dist_add_right' (C.value w1 18) (k * 0)) (le_dist_add_left' (C.value w1 18) (k * 0)) (le_dist_add_right' (C.value w1 19) (k * 1)) (le_dist_add_left' (C.value w1 19) (k * 1)) (le_dist_add_right' (C.value w1 20) (k * 1)) (le_dist_add_left' (C.value w1 20) (k * 1)) (le_dist_add_right' (C.value w1 21) (k * 1)) (le_dist_add_left' (C.value w1 21) (k * 1)) (le_dist_add_right' (C.value w1 22) (k * 4)) (le_dist_add_left' (C.value w1 22) (k * 4)) (le_dist_add_right' (C.value w1 23) (k * 2)) (le_dist_add_left' (C.value w1 23) (k * 2)) hf1 (le_dist_add_right' (C.value w0 0) (k * 0)) (le_dist_add_left' (C.value w0 0) (k * 0)) (le_dist_add_right' (C.value w0 1) (k * 0)) (le_dist_add_left' (C.value w0 1) (k * 0)) (le_dist_add_right' (C.value w0 2) (k * 0)) (le_dist_add_left' (C.value w0 2) (k * 0)) (le_dist_add_right' (C.value w0 3) (k * 0)) (le_dist_add_left' (C.value w0 3) (k * 0)) (le_dist_add_right' (C.value w0 4) (k * 3)) (le_dist_add_left' (C.value w0 4) (k * 3)) (le_dist_add_right' (C.value w0 5) (k * 0)) (le_dist_add_left' (C.value w0 5) (k * 0)) (le_dist_add_right' (C.value w0 6) (k * 0)) (le_dist_add_left' (C.value w0 6) (k * 0)) (le_dist_add_right' (C.value w0 7) (k * 0)) (le_dist_add_left' (C.value w0 7) (k * 0)) (le_dist_add_right' (C.value w0 8) (k * 2)) (le_dist_add_left' (C.value w0 8) (k * 2)) (le_dist_add_right' (C.value w0 9) (k * 0)) (le_dist_add_left' (C.value w0 9) (k * 0)) (le_dist_add_right' (C.value w0 10) (k * 0)) (le_dist_add_left' (C.value w0 10) (k * 0)) (le_dist_add_right' (C.value w0 11) (k * 0)) (le_dist_add_left' (C.value w0 11) (k * 0)) (le_dist_add_right' (C.value w0 12) (k * 3)) (le_dist_add_left' (C.value w0 12) (k * 3)) (le_dist_add_right' (C.value w0 13) (k * 0)) (le_dist_add_left' (C.value w0 13) (k * 0)) (le_dist_add_right' (C.value w0 14) (k * 3)) (le_dist_add_left' (C.value w0 14) (k * 3)) (le_dist_add_right' (C.value w0 15) (k * 0)) (le_dist_add_left' (C.value w0 15) (k * 0)) (le_dist_add_right' (C.value w0 16) (k * 1)) (le_dist_add_left' (C.value w0 16) (k * 1)) (le_dist_add_right' (C.value w0 17) (k * 1)) (le_dist_add_left' (C.value w0 17) (k * 1)) (le_dist_add_right' (C.value w0 18) (k * 0)) (le_dist_add_left' (C.value w0 18) (k * 0)) (le_dist_add_right' (C.value w0 19) (k * 1)) (le_dist_add_left' (C.value w0 19) (k * 1)) (le_dist_add_right' (C.value w0 20) (k * 1)) (le_dist_add_left' (C.value w0 20) (k * 1)) (le_dist_add_right' (C.value w0 21) (k * 1)) (le_dist_add_left' (C.value w0 21) (k * 1)) (le_dist_add_right' (C.value w0 22) (k * 4)) (le_dist_add_left' (C.value w0 22) (k * 4)) (le_dist_add_right' (C.value w0 23) (k * 2)) (le_dist_add_left' (C.value w0 23) (k * 2)) hf0 (le_dist_add_right' (C.value w0 0) (k * 0)) (le_dist_add_left' (C.value w0 0) (k * 0)) (le_dist_add_right' (C.value w0 1) (k * 0)) (le_dist_add_left' (C.value w0 1) (k * 0)) (le_dist_add_right' (C.value w0 2) (k * 0)) (le_dist_add_left' (C.value w0 2) (k * 0)) (le_dist_add_right' (C.value w0 3) (k * 0)) (le_dist_add_left' (C.value w0 3) (k * 0)) (le_dist_add_right' (C.value w0 4) (k * 0)) (le_dist_add_left' (C.value w0 4) (k * 0)) (le_dist_add_right' (C.value w0 5) (k * 0)) (le_dist_add_left' (C.value w0 5) (k * 0)) (le_dist_add_right' (C.value w0 6) (k * 0)) (le_dist_add_left' (C.value w0 6) (k * 0)) (le_dist_add_right' (C.value w0 7) (k * 0)) (le_dist_add_left' (C.value w0 7) (k * 0)) (le_dist_add_right' (C.value w0 8) (k * 0)) (le_dist_add_left' (C.value w0 8) (k * 0)) (le_dist_add_right' (C.value w0 9) (k * 0)) (le_dist_add_left' (C.value w0 9) (k * 0)) (le_dist_add_right' (C.value w0 10) (k * 0)) (le_dist_add_left' (C.value w0 10) (k * 0)) (le_dist_add_right' (C.value w0 11) (k * 0)) (le_dist_add_left' (C.value w0 11) (k * 0)) (le_dist_add_right' (C.value w0 12) (k * 0)) (le_dist_add_left' (C.value w0 12) (k * 0)) (le_dist_add_right' (C.value w0 13) (k * 0)) (le_dist_add_left' (C.value w0 13) (k * 0)) (le_dist_add_right' (C.value w0 14) (k * 0)) (le_dist_add_left' (C.value w0 14) (k * 0)) (le_dist_add_right' (C.value w0 15) (k * 0)) (le_dist_add_left' (C.value w0 15) (k * 0)) (le_dist_add_right' (C.value w0 16) (k * 0)) (le_dist_add_left' (C.value w0 16) (k * 0)) (le_dist_add_right' (C.value w0 17) (k * 0)) (le_dist_add_left' (C.value w0 17) (k * 0)) (le_dist_add_right' (C.value w0 18) (k * 0)) (le_dist_add_left' (C.value w0 18) (k * 0)) (le_dist_add_right' (C.value w0 19) (k * 0)) (le_dist_add_left' (C.value w0 19) (k * 0)) (le_dist_add_right' (C.value w0 20) (k * 0)) (le_dist_add_left' (C.value w0 20) (k * 0)) (le_dist_add_right' (C.value w0 21) (k * 0)) (le_dist_add_left' (C.value w0 21) (k * 0)) (le_dist_add_right' (C.value w0 22) (k * 0)) (le_dist_add_left' (C.value w0 22) (k * 0)) (le_dist_add_right' (C.value w0 23) (k * 0)) (le_dist_add_left' (C.value w0 23) (k * 0)) ho0 (le_dist_add_right' (C.value w0 0) (C.value w1 0)) (le_dist_add_left' (C.value w0 0) (C.value w1 0)) (le_dist_add_right' (C.value w0 1) (C.value w1 1)) (le_dist_add_left' (C.value w0 1) (C.value w1 1)) (le_dist_add_right' (C.value w0 2) (C.value w1 2)) (le_dist_add_left' (C.value w0 2) (C.value w1 2)) (le_dist_add_right' (C.value w0 3) (C.value w1 3)) (le_dist_add_left' (C.value w0 3) (C.value w1 3)) (le_dist_add_right' (C.value w0 4) (C.value w1 4)) (le_dist_add_left' (C.value w0 4) (C.value w1 4)) (le_dist_add_right' (C.value w0 5) (C.value w1 5)) (le_dist_add_left' (C.value w0 5) (C.value w1 5)) (le_dist_add_right' (C.value w0 6) (C.value w1 6)) (le_dist_add_left' (C.value w0 6) (C.value w1 6)) (le_dist_add_right' (C.value w0 7) (C.value w1 7)) (le_dist_add_left' (C.value w0 7) (C.value w1 7)) (le_dist_add_right' (C.value w0 8) (C.value w1 8)) (le_dist_add_left' (C.value w0 8) (C.value w1 8)) (le_dist_add_right' (C.value w0 9) (C.value w1 9)) (le_dist_add_left' (C.value w0 9) (C.value w1 9)) (le_dist_add_right' (C.value w0 10) (C.value w1 10)) (le_dist_add_left' (C.value w0 10) (C.value w1 10)) (le_dist_add_right' (C.value w0 11) (C.value w1 11)) (le_dist_add_left' (C.value w0 11) (C.value w1 11)) (le_dist_add_right' (C.value w0 12) (C.value w1 12)) (le_dist_add_left' (C.value w0 12) (C.value w1 12)) (le_dist_add_right' (C.value w0 13) (C.value w1 13)) (le_dist_add_left' (C.value w0 13) (C.value w1 13)) (le_dist_add_right' (C.value w0 14) (C.value w1 14)) (le_dist_add_left' (C.value w0 14) (C.value w1 14)) (le_dist_add_right' (C.value w0 15) (C.value w1 15)) (le_dist_add_left' (C.value w0 15) (C.value w1 15)) (le_dist_add_right' (C.value w0 16) (C.value w1 16)) (le_dist_add_left' (C.value w0 16) (C.value w1 16)) (le_dist_add_right' (C.value w0 17) (C.value w1 17)) (le_dist_add_left' (C.value w0 17) (C.value w1 17)) (le_dist_add_right' (C.value w0 18) (C.value w1 18)) (le_dist_add_left' (C.value w0 18) (C.value w1 18)) (le_dist_add_right' (C.value w0 19) (C.value w1 19)) (le_dist_add_left' (C.value w0 19) (C.value w1 19)) (le_dist_add_right' (C.value w0 20) (C.value w1 20)) (le_dist_add_left' (C.value w0 20) (C.value w1 20)) (le_dist_add_right' (C.value w0 21) (C.value w1 21)) (le_dist_add_left' (C.value w0 21) (C.value w1 21)) (le_dist_add_right' (C.value w0 22) (C.value w1 22)) (le_dist_add_left' (C.value w0 22) (C.value w1 22)) (le_dist_add_right' (C.value w0 23) (C.value w1 23)) (le_dist_add_left' (C.value w0 23) (C.value w1 23)) hp1 (le_dist_add_right' (C.value w0 0) (C.value w2 0)) (le_dist_add_left' (C.value w0 0) (C.value w2 0)) (le_dist_add_right' (C.value w0 1) (C.value w2 1)) (le_dist_add_left' (C.value w0 1) (C.value w2 1)) (le_dist_add_right' (C.value w0 2) (C.value w2 2)) (le_dist_add_left' (C.value w0 2) (C.value w2 2)) (le_dist_add_right' (C.value w0 3) (C.value w2 3)) (le_dist_add_left' (C.value w0 3) (C.value w2 3)) (le_dist_add_right' (C.value w0 4) (C.value w2 4)) (le_dist_add_left' (C.value w0 4) (C.value w2 4)) (le_dist_add_right' (C.value w0 5) (C.value w2 5)) (le_dist_add_left' (C.value w0 5) (C.value w2 5)) (le_dist_add_right' (C.value w0 6) (C.value w2 6)) (le_dist_add_left' (C.value w0 6) (C.value w2 6)) (le_dist_add_right' (C.value w0 7) (C.value w2 7)) (le_dist_add_left' (C.value w0 7) (C.value w2 7)) (le_dist_add_right' (C.value w0 8) (C.value w2 8)) (le_dist_add_left' (C.value w0 8) (C.value w2 8)) (le_dist_add_right' (C.value w0 9) (C.value w2 9)) (le_dist_add_left' (C.value w0 9) (C.value w2 9)) (le_dist_add_right' (C.value w0 10) (C.value w2 10)) (le_dist_add_left' (C.value w0 10) (C.value w2 10)) (le_dist_add_right' (C.value w0 11) (C.value w2 11)) (le_dist_add_left' (C.value w0 11) (C.value w2 11)) (le_dist_add_right' (C.value w0 12) (C.value w2 12)) (le_dist_add_left' (C.value w0 12) (C.value w2 12)) (le_dist_add_right' (C.value w0 13) (C.value w2 13)) (le_dist_add_left' (C.value w0 13) (C.value w2 13)) (le_dist_add_right' (C.value w0 14) (C.value w2 14)) (le_dist_add_left' (C.value w0 14) (C.value w2 14)) (le_dist_add_right' (C.value w0 15) (C.value w2 15)) (le_dist_add_left' (C.value w0 15) (C.value w2 15)) (le_dist_add_right' (C.value w0 16) (C.value w2 16)) (le_dist_add_left' (C.value w0 16) (C.value w2 16)) (le_dist_add_right' (C.value w0 17) (C.value w2 17)) (le_dist_add_left' (C.value w0 17) (C.value w2 17)) (le_dist_add_right' (C.value w0 18) (C.value w2 18)) (le_dist_add_left' (C.value w0 18) (C.value w2 18)) (le_dist_add_right' (C.value w0 19) (C.value w2 19)) (le_dist_add_left' (C.value w0 19) (C.value w2 19)) (le_dist_add_right' (C.value w0 20) (C.value w2 20)) (le_dist_add_left' (C.value w0 20) (C.value w2 20)) (le_dist_add_right' (C.value w0 21) (C.value w2 21)) (le_dist_add_left' (C.value w0 21) (C.value w2 21)) (le_dist_add_right' (C.value w0 22) (C.value w2 22)) (le_dist_add_left' (C.value w0 22) (C.value w2 22)) (le_dist_add_right' (C.value w0 23) (C.value w2 23)) (le_dist_add_left' (C.value w0 23) (C.value w2 23)) hp2 bx0 bx1 bx2 bx3 bx4 bx5 bx6 bx7 bx8 bx9 bx10 bx11 bx12 bx13 bx14 bx15 bx16 bx17 bx18 bx19 bx20 bx21 bx22 bx23 by0 by1 by2 by3 by4 by5 by6 by7 by8 by9 by10 by11 by12 by13 by14 by15 by16 by17 by18 by19 by20 by21 by22 by23 bz0 bz1 bz2 bz3 bz4 bz5 bz6 bz7 bz8 bz9 bz10 bz11 bz12 bz13 bz14 bz15 bz16 bz17 bz18 bz19 bz20 bz21 bz22 bz23 tx0 tx1 tx6 tx9 tx10 tx12 tx16 tx20 ty0 ty1 ty6 ty9 ty10 ty12 ty16 ty20 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23

/-- **Parity, equivariant form.** -/
theorem two_dvd_of_equivariant {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k)
    (h0 : D w0) (h1 : D w1) (h2 : D w2)
    (heT : C.Equivariant rotT rhoTau) (heS : C.Equivariant rotS rhoS) : 2 ∣ k := by
  refine two_dvd_of_local C h0 h1 h2 (fun j => ?_) (fun j => ?_) (fun j => ?_)
  · have := heT w0 h0 j; rwa [rotT_w0] at this
  · have := heT w1 h1 j; rwa [rotT_w1] at this
  · have := heS w1 h1 j; rwa [rotS_w1] at this

/-- **Divisibility by six.** An integer F7 map at scale `k`, equivariant under the rotation and
the two involutions, on any domain containing `ustar`, `w0`, `w1` and `w2`, has `6 ∣ k`. -/
theorem six_dvd_of_equivariant {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k)
    (hu : D ustar) (h0 : D w0) (h1 : D w1) (h2 : D w2)
    (heR : C.Equivariant rot rho) (heT : C.Equivariant rotT rhoTau)
    (heS : C.Equivariant rotS rhoS) : 6 ∣ k :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (two_dvd_of_equivariant C h0 h1 h2 heT heS)
    (three_dvd_of_equivariant C hu heR)

end Emergence.F7
