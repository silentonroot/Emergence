module

public import Emergence.Counts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Global Checkerboard Parity-Locking Normalization, Box-Corner Pinball Linearity, and Equivariance

Machine-checked Lean 4 formalization of Captain Wave `CW-20261209-P28` Rank 2
(**Global Checkerboard Parity-Locking Theorem**):

1. **Folded 1-Lipschitz Parity-Flipping Map `tauM` (`tauM_le`, `tauM_dist_self`,
   `tauM_parity_flip`, `tauM_lipschitz`, `tauM_not_involution_of_ge_two`):**
   For any `1 ≤ M`, `tauM M y := if y < M then y + 1 else M - 1` maps `[0, M]` into `[0, M]`,
   flips parity at every integer point (`|tauM M y - y| = 1`), and is 1-Lipschitz on `[0, M]`.
   (Explicitly NOT an involution for `M ≥ 2`: `tauM M (tauM M 0) = 2 ≠ 0`.)
2. **Exact Native Lossless Checkerboard Normalization (`parityLockCert`, `parityLockCert_locked`,
   `exists_cert_iff_exists_checkerboard_cert`, `exists_cert_iff_exists_checkerboard_cert_even`):**
   Under the original native `Counts.Cert` pins, box bounds `[0, k * b' j]`, weights `a, b'`,
   domain `D`, and contraction inequalities:
   - For ANY mod-2 balanced HEI (`Mod2Balanced L R a b'`), any scale `k ≥ 1`, and any coordinate
     `r0` with `1 ≤ b' r0`, EVERY scale-`k` certificate `C` normalizes losslessly to a scale-`k`
     certificate `C'` with identically zero vertex parity `certParity a k C'.value x = 0` on `D`.
   - For ANY HEI (even unbalanced!) at ANY even scale `k ≥ 2` with `1 ≤ b' r0`, the same lossless
     normalization holds.
3. **Existence vs. Universality Distinction (`parity_not_universal_witness`):**
   Explicit concrete counterexample demonstrating that a valid native `Counts.Cert` need NOT
   itself be parity-locked — `ParityLocking` is a lossless normalization / existence theorem, not
   a universal property of every witness.
4. **Box-Corner Pinball Linearity (`box_corner_pinball_linear`, `box_corner_pinball_linear_int`):**
   On the box `∀ j, u j ≤ k * b' j`, the `ℓ₁` distance from `u` to any pin `pin_R^k(c)` is an
   exact affine-linear functional of `u` (no absolute values needed).
5. **`α = 1` Unit-Step Rigidity Corollary (`unit_edge_tight_of_checkerboard`):**
   On any checkerboard parity-locked scale-1 witness, every unit-weight hypercube edge
   (`a i0 = 1`) inside `D` is forced to be tight (`l1 = 1`, zero slack).
6. **Orientation-Preserving `G`-Equivariance Corollary (`parityLockCert_equivariant`):**
   Any symmetry `(πI, πJ)` preserving `a, b'` and fixing `r0` (`πJ r0 = r0`) is preserved by
   `parityLockCert` (in particular, F7's `S₃` symmetry fixes `r0 = 23` `ABCDEFG`).
7. **Spectrum Equivalence (`checkerboard_spectrum_eq`):**
   Under `Mod2Balanced` and `∃ r0, 1 ≤ b' r0`, the unconstrained contraction spectrum and the
   checkerboard parity-locked contraction spectrum are identically equal for every `k : Nat`. -/

@[expose] public section
namespace Emergence.ParityLocking

open Weighted Counts
open scoped BigOperators

/-! ## Section 1 · Folded 1-Lipschitz Parity-Flipping Map `tauM` -/

/-- Folded 1-Lipschitz parity-flipping map on `[0, M]`: shifts up by `1` on `[0, M-1]`
and folds `M ↦ M - 1`. -/
def tauM (M y : Nat) : Nat :=
  if y < M then y + 1 else M - 1

theorem tauM_le {M y : Nat} (hM : 1 ≤ M) (hy : y ≤ M) : tauM M y ≤ M := by
  unfold tauM; split_ifs <;> omega

theorem tauM_dist_self {M y : Nat} (hM : 1 ≤ M) (hy : y ≤ M) :
    Nat.dist (tauM M y) y = 1 := by
  unfold tauM Nat.dist; split_ifs <;> omega

theorem tauM_parity_flip {M y : Nat} (hM : 1 ≤ M) (hy : y ≤ M) :
    tauM M y % 2 ≠ y % 2 := by
  unfold tauM; split_ifs <;> omega

theorem tauM_lipschitz {M u v : Nat} (hM : 1 ≤ M) (hu : u ≤ M) (hv : v ≤ M) :
    Nat.dist (tauM M u) (tauM M v) ≤ Nat.dist u v := by
  unfold tauM Nat.dist; split_ifs <;> omega

/-- `tauM M` is NOT an involution whenever `M ≥ 2`: `tauM M (tauM M 0) = 2 ≠ 0`. -/
theorem tauM_not_involution_of_ge_two {M : Nat} (hM : 2 ≤ M) :
    tauM M (tauM M 0) ≠ 0 := by
  unfold tauM; split_ifs <;> omega

/-! ## Section 2 · Vertex Parity & Exact Parity–Distance Congruence -/

section ParityAlgebra

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

/-- Weighted Hamming weight `∑_{i : x i = true} a i`. -/
def wordWt (a : I → Nat) (x : I → Bool) : Nat :=
  ∑ i : I, if x i then a i else 0

/-- Output coordinate sum `∑ j, u j`. -/
def outSum (u : J → Nat) : Nat :=
  ∑ j : J, u j

/-- Native vertex parity `π(x) = (∑ j, f x j + k * wordWt a x) % 2 ∈ {0, 1}`. -/
def certParity (a : I → Nat) (k : Nat) (f : (I → Bool) → J → Nat) (x : I → Bool) : Nat :=
  (outSum (f x) + k * wordWt a x) % 2

private theorem nat_dist_mod_two (u v : Nat) : Nat.dist u v % 2 = (u + v) % 2 := by
  unfold Nat.dist; omega

private theorem finset_sum_mod_two {ι : Type*} (s : Finset ι) (f g : ι → Nat)
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    omega

/-- `l1 u v % 2 = (outSum u + outSum v) % 2`. -/
theorem l1_mod_two (u v : J → Nat) :
    l1 u v % 2 = (outSum u + outSum v) % 2 := by
  unfold l1 outSum
  rw [← Finset.sum_add_distrib]
  exact finset_sum_mod_two Finset.univ _ _ fun j _ => nat_dist_mod_two (u j) (v j)

/-- `distance a x y % 2 = (wordWt a x + wordWt a y) % 2`. -/
theorem distance_mod_two (a : I → Nat) (x y : I → Bool) :
    distance a x y % 2 = (wordWt a x + wordWt a y) % 2 := by
  unfold distance wordWt
  rw [← Finset.sum_add_distrib]
  refine finset_sum_mod_two Finset.univ _ _ fun i _ => ?_
  cases x i <;> cases y i <;> simp; omega

/-- Exact edge parity congruence:
`(l1 (f x) (f y) + k * distance a x y) % 2 = (certParity a k f x + certParity a k f y) % 2`. -/
theorem l1_add_kdist_mod_two (a : I → Nat) (k : Nat) (f : (I → Bool) → J → Nat)
    (x y : I → Bool) :
    (l1 (f x) (f y) + k * distance a x y) % 2 =
      (certParity a k f x + certParity a k f y) % 2 := by
  have hl1 := l1_mod_two (f x) (f y)
  have hd := distance_mod_two a x y
  unfold certParity
  have hmul : (k * distance a x y) % 2 = (k * (wordWt a x + wordWt a y)) % 2 := by
    rw [Nat.mul_mod, hd, ← Nat.mul_mod]
  rw [Nat.add_mod, hl1, hmul, Nat.mul_add]
  omega

/-- Opposite-parity endpoints of a valid contraction pair MUST have strict slack `≥ 1`. -/
theorem strict_slack_of_opposite_parity (a : I → Nat) (k : Nat) (f : (I → Bool) → J → Nat)
    {x y : I → Bool} (hcon : l1 (f x) (f y) ≤ k * distance a x y)
    (hopp : certParity a k f x ≠ certParity a k f y) :
    l1 (f x) (f y) + 1 ≤ k * distance a x y := by
  have hmod := l1_add_kdist_mod_two a k f x y
  have hpx : certParity a k f x < 2 := Nat.mod_lt _ (by omega)
  have hpy : certParity a k f y < 2 := Nat.mod_lt _ (by omega)
  omega

/-! ## Section 3 · Mod-2 Balance & Lossless Native Checkerboard Normalization -/

/-- An HEI `(L, R, a, b')` is mod-2 balanced if every party `c` has equal total LHS and RHS
weight modulo `2`. (Holds for all balanced and superbalanced HEIs, including F7.) -/
def Mod2Balanced (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) : Prop :=
  ∀ c : Fin p,
    ((∑ j : J, if pin R c j then b' j else 0) + (∑ i : I, if pin L c i then a i else 0)) % 2 = 0

/-- Every pin of a mod-2 balanced HEI has vertex parity `0` in any `Counts.Cert` at any scale `k`. -/
theorem pin_parity_zero_of_mod2Balanced {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (hbal : Mod2Balanced L R a b') (C : Cert L R a b' D k) (c : Fin p) :
    certParity a k C.value (pin L c) = 0 := by
  unfold certParity outSum wordWt
  have hout : (∑ j : J, C.value (pin L c) j) = k * ∑ j : J, if pin R c j then b' j else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary]; split_ifs <;> simp
  rw [hout, ← Nat.mul_add, Nat.mul_mod, hbal c]
  simp

/-- At any even scale `k`, EVERY pin of ANY HEI (even unbalanced) has vertex parity `0`. -/
theorem pin_parity_zero_of_even_scale {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (heven : Even k) (C : Cert L R a b' D k) (c : Fin p) :
    certParity a k C.value (pin L c) = 0 := by
  obtain ⟨m, rfl⟩ := heven
  unfold certParity outSum wordWt
  have hout : (∑ j : J, C.value (pin L c) j) = (m + m) * ∑ j : J, if pin R c j then b' j else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary]; split_ifs <;> simp
  rw [hout, ← Nat.mul_add, ← Nat.two_mul, Nat.mul_assoc]
  omega

/-- Pointwise parity-locking transform on coordinate `r0`: applies `tauM (k * b' r0)` at every
odd-parity word `x` and leaves even-parity words unchanged. -/
def parityLockMap [DecidableEq J] (a : I → Nat) (b' : J → Nat) (k : Nat)
    (f : (I → Bool) → J → Nat) (r0 : J) (x : I → Bool) (j : J) : Nat :=
  if j = r0 ∧ certParity a k f x = 1 then tauM (k * b' r0) (f x r0) else f x j

/-- **Main Lossless Normalization Theorem (`parityLockCert`):**
Given any native `Counts.Cert` `C`, any coordinate `r0` with `1 ≤ k * b' r0`, and zero parity at
all pins, `parityLockMap` produces a valid `Counts.Cert` with the EXACT same native pins,
box bounds `[0, k * b' j]`, weights `a, b'`, domain `D`, and contraction constraints. -/
def parityLockCert [DecidableEq J] {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (r0 : J) (hM : 1 ≤ k * b' r0)
    (hpin0 : ∀ c : Fin p, certParity a k C.value (pin L c) = 0) :
    Cert L R a b' D k where
  value := parityLockMap a b' k C.value r0
  pin_mem := C.pin_mem
  bound x hx j := by
    unfold parityLockMap
    split_ifs with h
    · rcases h with ⟨hj, _⟩
      rw [hj]
      exact tauM_le hM (C.bound x hx r0)
    · exact C.bound x hx j
  boundary c j := by
    unfold parityLockMap
    have h0 := hpin0 c
    have hne : certParity a k C.value (pin L c) ≠ 1 := by omega
    simp only [hne, and_false, ↓reduceIte]
    exact C.boundary c j
  contracts x hx y hy := by
    set px := certParity a k C.value x
    set py := certParity a k C.value y
    have hpx_lt : px < 2 := Nat.mod_lt _ (by omega)
    have hpy_lt : py < 2 := Nat.mod_lt _ (by omega)
    have hcon := C.contracts x hx y hy
    have hbx := C.bound x hx r0
    have hby := C.bound y hy r0
    -- Split the l1 sum at r0!
    have hsplit : ∀ u v : J → Nat,
        l1 u v = Nat.dist (u r0) (v r0) + ∑ j ∈ Finset.univ.erase r0, Nat.dist (u j) (v j) := by
      intro u v; unfold l1; exact (Finset.add_sum_erase _ _ (Finset.mem_univ r0)).symm
    have hrest : (∑ j ∈ Finset.univ.erase r0,
        Nat.dist (parityLockMap a b' k C.value r0 x j) (parityLockMap a b' k C.value r0 y j)) =
        ∑ j ∈ Finset.univ.erase r0, Nat.dist (C.value x j) (C.value y j) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : j ≠ r0 := (Finset.mem_erase.mp hj).1
      simp [parityLockMap, hne]
    rw [hsplit (parityLockMap a b' k C.value r0 x), hrest]
    rw [hsplit (C.value x)] at hcon
    by_cases hsame : px = py
    · by_cases hp1 : px = 1
      · have hpy1 : py = 1 := hsame.symm.trans hp1
        have hr0 : Nat.dist (parityLockMap a b' k C.value r0 x r0) (parityLockMap a b' k C.value r0 y r0) ≤
            Nat.dist (C.value x r0) (C.value y r0) := by
          simp only [parityLockMap, true_and, ↓reduceIte, show certParity a k C.value x = 1 from hp1,
            show certParity a k C.value y = 1 from hpy1]
          exact tauM_lipschitz hM hbx hby
        omega
      · have hpy0 : py ≠ 1 := fun h => hp1 (hsame.trans h)
        have hr0 : Nat.dist (parityLockMap a b' k C.value r0 x r0) (parityLockMap a b' k C.value r0 y r0) =
            Nat.dist (C.value x r0) (C.value y r0) := by
          simp only [parityLockMap, true_and, show certParity a k C.value x ≠ 1 from hp1,
            show certParity a k C.value y ≠ 1 from hpy0, ↓reduceIte]
        omega
    · -- Opposite parities -> strict slack ≥ 1!
      have hslack : l1 (C.value x) (C.value y) + 1 ≤ k * distance a x y :=
        strict_slack_of_opposite_parity a k C.value (C.contracts x hx y hy) hsame
      rw [hsplit (C.value x)] at hslack
      have hr0_step : Nat.dist (parityLockMap a b' k C.value r0 x r0) (parityLockMap a b' k C.value r0 y r0) ≤
          Nat.dist (C.value x r0) (C.value y r0) + 1 := by
        by_cases hpx1 : px = 1
        · have hpy0 : py ≠ 1 := by omega
          simp only [parityLockMap, true_and, show certParity a k C.value x = 1 from hpx1,
            show certParity a k C.value y ≠ 1 from hpy0, ↓reduceIte]
          have htri := Nat.dist.triangle_inequality (tauM (k * b' r0) (C.value x r0)) (C.value x r0) (C.value y r0)
          rw [tauM_dist_self hM hbx] at htri; omega
        · have hpy1 : py = 1 := by omega
          simp only [parityLockMap, true_and, show certParity a k C.value x ≠ 1 from hpx1,
            show certParity a k C.value y = 1 from hpy1, ↓reduceIte]
          have htri := Nat.dist.triangle_inequality (C.value x r0) (C.value y r0) (tauM (k * b' r0) (C.value y r0))
          rw [Nat.dist_comm (C.value y r0), tauM_dist_self hM hby] at htri; omega
      omega

/-- Every word `x ∈ D` has vertex parity `0` in `parityLockCert C r0 hM hpin0`! -/
theorem parityLockCert_locked [DecidableEq J] {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (r0 : J) (hM : 1 ≤ k * b' r0)
    (hpin0 : ∀ c : Fin p, certParity a k C.value (pin L c) = 0)
    {x : I → Bool} (hx : D x) :
    certParity a k (parityLockCert C r0 hM hpin0).value x = 0 := by
  change certParity a k (parityLockMap a b' k C.value r0) x = 0
  unfold certParity outSum
  have hsplit1 : (∑ j : J, parityLockMap a b' k C.value r0 x j) =
      parityLockMap a b' k C.value r0 x r0 + ∑ j ∈ Finset.univ.erase r0, C.value x j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    congr 1; apply Finset.sum_congr rfl; intro j hj
    have hne : j ≠ r0 := (Finset.mem_erase.mp hj).1
    simp [parityLockMap, hne]
  have hsplit2 : (∑ j : J, C.value x j) = C.value x r0 + ∑ j ∈ Finset.univ.erase r0, C.value x j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ r0)).symm
  rw [hsplit1]
  by_cases hp1 : certParity a k C.value x = 1
  · simp only [parityLockMap, true_and, hp1, ↓reduceIte]
    have hflip := tauM_parity_flip hM (C.bound x hx r0)
    unfold certParity outSum at hp1
    rw [hsplit2] at hp1
    omega
  · simp only [parityLockMap, true_and, hp1, ↓reduceIte]
    unfold certParity outSum at hp1
    rw [hsplit2] at hp1
    omega

/-- **Lossless Checkerboard Existence Equivalence (Mod-2 Balanced, `k ≥ 1`):** -/
theorem exists_cert_iff_exists_checkerboard_cert [DecidableEq J]
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}
    (hbal : Mod2Balanced L R a b') (hr0 : ∃ r0 : J, 1 ≤ b' r0)
    {k : Nat} (hk : 1 ≤ k) :
    Nonempty (Cert L R a b' D k) ↔
      ∃ C : Cert L R a b' D k, ∀ x, D x → certParity a k C.value x = 0 := by
  constructor
  · rintro ⟨C⟩
    obtain ⟨r0, hb0⟩ := hr0
    have hM : 1 ≤ k * b' r0 := Nat.mul_le_mul hk hb0
    have hpin0 := pin_parity_zero_of_mod2Balanced hbal C
    exact ⟨parityLockCert C r0 hM hpin0, fun x hx => parityLockCert_locked C r0 hM hpin0 hx⟩
  · rintro ⟨C, _⟩; exact ⟨C⟩

/-- **Lossless Checkerboard Existence Equivalence (Arbitrary HEI, Even Scale `k ≥ 2`):** -/
theorem exists_cert_iff_exists_checkerboard_cert_even [DecidableEq J]
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}
    (hr0 : ∃ r0 : J, 1 ≤ b' r0)
    {k : Nat} (hk : 1 ≤ k) (heven : Even k) :
    Nonempty (Cert L R a b' D k) ↔
      ∃ C : Cert L R a b' D k, ∀ x, D x → certParity a k C.value x = 0 := by
  constructor
  · rintro ⟨C⟩
    obtain ⟨r0, hb0⟩ := hr0
    have hM : 1 ≤ k * b' r0 := Nat.mul_le_mul hk hb0
    have hpin0 := pin_parity_zero_of_even_scale heven C
    exact ⟨parityLockCert C r0 hM hpin0, fun x hx => parityLockCert_locked C r0 hM hpin0 hx⟩
  · rintro ⟨C, _⟩; exact ⟨C⟩

/-- **Full Spectrum Equivalence (All `k : Nat`, Including `k = 0`):**
Under `Mod2Balanced` and `∃ r0, 1 ≤ b' r0`, the set of scales admitting a native `Cert` equals
the set of scales admitting a checkerboard parity-locked `Cert`. (In particular, every spectrum
invariant — `kmin`, `gcd`, Ehrhart period — is preserved identically.) -/
theorem checkerboard_spectrum_eq [DecidableEq J]
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}
    (hbal : Mod2Balanced L R a b') (hr0 : ∃ r0 : J, 1 ≤ b' r0) (k : Nat) :
    Nonempty (Cert L R a b' D k) ↔
      ∃ C : Cert L R a b' D k, ∀ x, D x → certParity a k C.value x = 0 := by
  by_cases hk : k = 0
  · subst hk
    constructor
    · rintro ⟨C⟩
      refine ⟨{
        value := fun _ _ => 0
        pin_mem := C.pin_mem
        bound := fun _ _ _ => by simp
        boundary := fun _ _ => by simp
        contracts := fun _ _ _ _ => by simp [l1] }, fun _ _ => ?_⟩
      simp [certParity, outSum]
    · rintro ⟨C, _⟩; exact ⟨C⟩
  · exact exists_cert_iff_exists_checkerboard_cert hbal hr0 (by omega)

/-! ## Section 4 · Box-Corner Pinball Linearity, Unit-Step Rigidity, and `G`-Equivariance -/

/-- **Box-Corner Pinball Linearity (in `ℕ`):**
For any vector `u` inside the native box `∀ j, u j ≤ k * b' j`, the `ℓ₁` distance from `u`
to the pin corner `pin_R^k(c)` expands linearly without absolute values. -/
theorem box_corner_pinball_linear {R : J → Finset (Fin p)} {b' : J → Nat} {k : Nat}
    {u : J → Nat} (hbox : ∀ j, u j ≤ k * b' j) (c : Fin p) :
    l1 u (fun j => if pin R c j then k * b' j else 0) =
      ∑ j : J, if pin R c j then k * b' j - u j else u j := by
  unfold l1
  apply Finset.sum_congr rfl; intro j _
  dsimp only
  have hle := hbox j
  split_ifs
  · unfold Nat.dist; omega
  · exact Nat.dist_zero_right (u j)

/-- **Box-Corner Pinball Linearity (Affine-Linear Form in `ℤ`):** -/
theorem box_corner_pinball_linear_int {R : J → Finset (Fin p)} {b' : J → Nat} {k : Nat}
    {u : J → Nat} (hbox : ∀ j, u j ≤ k * b' j) (c : Fin p) :
    (l1 u (fun j => if pin R c j then k * b' j else 0) : Int) =
      (∑ j : J, if pin R c j then (k * b' j : Int) else 0) +
      (∑ j : J, if pin R c j then -(u j : Int) else (u j : Int)) := by
  rw [box_corner_pinball_linear hbox c, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  have hle := hbox j
  split_ifs
  · rw [Nat.cast_sub hle, Nat.cast_mul]; ring
  · simp

/-- **`α = 1` Unit-Step Rigidity Corollary:**
On ANY checkerboard parity-locked scale-1 witness, every unit-weight hypercube edge
(`a i0 = 1`, `x, y ∈ D` differing solely at `i0`) is FORCED to be tight (`l1 = 1`, zero slack). -/
theorem unit_edge_tight_of_checkerboard {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}
    (C : Cert L R a b' D 1) (hlock : ∀ x, D x → certParity a 1 C.value x = 0)
    {x y : I → Bool} (hx : D x) (hy : D y) (i0 : I)
    (ha0 : a i0 = 1) (hflip : x i0 ≠ y i0) (hsame : ∀ i, i ≠ i0 → x i = y i) :
    l1 (C.value x) (C.value y) = 1 := by
  have hdist : distance a x y = 1 := by
    unfold distance
    rw [Finset.sum_eq_single i0]
    · simp [hflip, ha0]
    · intro i _ hne; simp [hsame i hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  have hle : l1 (C.value x) (C.value y) ≤ 1 := by
    simpa [hdist] using C.contracts x hx y hy
  have hmod := l1_add_kdist_mod_two a 1 C.value x y
  rw [hdist, hlock x hx, hlock y hy] at hmod
  omega

/-- **Orientation-Preserving `G`-Equivariance Corollary:**
If an automorphism `(πI, πJ)` preserves `a` and `b'`, fixes `r0` (`πJ r0 = r0`), and acts
equivariantly on `C`, then `parityLockCert C r0 hM hpin0` is ALSO equivariant under `(πI, πJ)`!
(For F7, the `S₃` symmetry preserves `a`, `b'`, and fixes `r0 = 23` `ABCDEFG`.) -/
theorem parityLockCert_equivariant [DecidableEq J]
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (r0 : J) (hM : 1 ≤ k * b' r0)
    (hpin0 : ∀ c : Fin p, certParity a k C.value (pin L c) = 0)
    (πI : I ≃ I) (πJ : J ≃ J)
    (ha : ∀ i, a (πI i) = a i)
    (hfix : πJ r0 = r0)
    (heq : ∀ x j, C.value (x ∘ πI) j = C.value x (πJ j))
    (x : I → Bool) (j : J) :
    (parityLockCert C r0 hM hpin0).value (x ∘ πI) j =
      (parityLockCert C r0 hM hpin0).value x (πJ j) := by
  -- First prove vertex parity is invariant under `(πI, πJ)`!
  have hpar : certParity a k C.value (x ∘ πI) = certParity a k C.value x := by
    unfold certParity outSum wordWt
    have hout : (∑ j' : J, C.value (x ∘ πI) j') = ∑ j' : J, C.value x j' := by
      simp_rw [heq]
      exact Equiv.sum_comp πJ (C.value x)
    have hwt : (∑ i : I, if (x ∘ πI) i then a i else 0) = ∑ i : I, if x i then a i else 0 := by
      have h1 : (∑ i : I, if x (πI i) then a i else 0) = ∑ i : I, if x (πI i) then a (πI i) else 0 := by
        apply Finset.sum_congr rfl; intro i _; rw [ha i]
      rw [show (∑ i : I, if (x ∘ πI) i then a i else 0) = ∑ i : I, if x (πI i) then a i else 0 from rfl, h1]
      exact Equiv.sum_comp πI (fun i => if x i then a i else 0)
    rw [hout, hwt]
  change parityLockMap a b' k C.value r0 (x ∘ πI) j = parityLockMap a b' k C.value r0 x (πJ j)
  unfold parityLockMap
  rw [hpar]
  have hjiff : j = r0 ↔ πJ j = r0 := by
    constructor
    · intro h; rw [h, hfix]
    · intro h; exact πJ.injective (h.trans hfix.symm)
  by_cases hj : j = r0
  · subst hj
    simp only [true_and, hfix, heq]
  · have hne : πJ j ≠ r0 := fun h => hj (hjiff.mpr h)
    simp only [hj, hne, false_and, ↓reduceIte, heq]

end ParityAlgebra

/-! ## Section 5 · Existence vs. Universality Counterexample -/

/-- Explicit concrete counterexample showing that NOT every valid scale-1 `Counts.Cert` of a
mod-2 balanced HEI is parity-locked: on `2 S(0) + 2 S(0) ≥ 2 S(0)` (`a = ![2, 2]`, `b' = ![2]`,
which is mod-2 balanced since `2 + (2 + 2) = 6 ≡ 0 mod 2`), setting `f(true, true) = 2`,
`f(false, false) = 0`, and `f(true, false) = f(false, true) = 1` is a 100% valid scale-1
full-cube `Counts.Cert` whose interior vertex `(true, false)` has `certParity = (1 + 2) % 2 = 1`! -/
theorem parity_not_universal_witness :
    ∃ (L : Fin 2 → Finset (Fin 2)) (R : Fin 1 → Finset (Fin 2))
      (a : Fin 2 → Nat) (b' : Fin 1 → Nat),
      Mod2Balanced L R a b' ∧ (∃ r0, 1 ≤ b' r0) ∧
      ∃ (C : Cert L R a b' (fun _ => True) 1) (x : Fin 2 → Bool),
        certParity a 1 C.value x = 1 := by
  let L : Fin 2 → Finset (Fin 2) := fun _ => {0}
  let R : Fin 1 → Finset (Fin 2) := fun _ => {0}
  let a : Fin 2 → Nat := fun _ => 2
  let b' : Fin 1 → Nat := fun _ => 2
  refine ⟨L, R, a, b', ?_, ⟨0, by decide⟩, ?_⟩
  · intro ⟨c, hc⟩
    rcases c with _ | _ | n
    · change ((∑ j : Fin 1, if pin R 0 j then b' j else 0) +
        ∑ i : Fin 2, if pin L 0 i then a i else 0) % 2 = 0
      decide
    · change ((∑ j : Fin 1, if pin R 1 j then b' j else 0) +
        ∑ i : Fin 2, if pin L 1 i then a i else 0) % 2 = 0
      decide
    · omega
  · let f : (Fin 2 → Bool) → Fin 1 → Nat := fun x _ =>
      if x 0 = true ∧ x 1 = true then 2
      else if x 0 = true ∨ x 1 = true then 1
      else 0
    let C : Cert L R a b' (fun _ => True) 1 := {
      value := f
      pin_mem := fun _ => trivial
      bound := fun x _ j => by
        dsimp only [f, b']; split_ifs <;> omega
      boundary := fun ⟨c, hc⟩ ⟨j, hj⟩ => by
        rcases c with _ | _ | nc <;> rcases j with _ | nj
        · change f (pin L 0) 0 = if pin R 0 0 then 1 * b' 0 else 0; decide
        · omega
        · change f (pin L 1) 0 = if pin R 1 0 then 1 * b' 0 else 0; decide
        · omega
        · omega
        · omega
      contracts := fun x _ y _ => by
        simp only [l1, distance, Fin.sum_univ_one, Fin.sum_univ_two, f, a, Nat.one_mul]
        cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide }
    refine ⟨C, ![true, false], ?_⟩
    decide

end Emergence.ParityLocking
