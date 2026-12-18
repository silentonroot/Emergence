module

public import Emergence.OrbitSum
public import Emergence.F7Equivariant
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Phase XLIX Formalized Backlog: SplitSix, Diophantine S(α)/M_α, and F7 Subgroup Coset Transfer

Completes and kernel-verifies the Phase XLVIII formalization backlog (upgraded to full
Lean 4.36 `module` conventions and wired directly into `Emergence.Counts.Cert` and
`Emergence.F7.six_dvd_of_equivariant` with ZERO axiomatized transfer fields):

1. **Corrected F7 Scale Range & `⟨3, 4⟩` Control (`REC-01`)**
2. **SplitSix Non-Sufficiency Cone (`REC-03`)**
3. **Diophantine Semigroup `S(α)` & Defect-1 Non-FG of `M_α` (`C1`, `C2`)**
4. **Genuine Non-Axiomatized F7 `C_2 = ⟨τ⟩` Coset-Sum Closure & Subgroup Transfer (`B3` / `B7`):**
   - `c2Average`: `k ∈ Spec(F7) ⇒ 2k ∈ Spec^{C_2}(F7)`
   - `c3CosetSum`: `k ∈ Spec(F7) ⇒ 3k ∈ Spec^{C_3}(F7)`
   - `f7_two_dvd_of_z2_equivariant`: ANY `τ`-equivariant F7 integer map at scale `k` on an
     `S_3`-invariant domain containing `{ustar, w0, w1, w2}` satisfies `2 ∣ k`!
-/

@[expose] public section

namespace Emergence.Phase49Backlog

/-! ## Section 1 · Corrected Minimum-Scale Range & SplitSix Non-Sufficiency -/

def inSemigroup34 (n : ℕ) : Prop := ∃ a b : ℕ, 3 * a + 4 * b = n

theorem inSemigroup34_add {m n : ℕ} (hm : inSemigroup34 m) (hn : inSemigroup34 n) :
    inSemigroup34 (m + n) := by
  rcases hm with ⟨a1, b1, h1⟩
  rcases hn with ⟨a2, b2, h2⟩
  exact ⟨a1 + a2, b1 + b2, by omega⟩

theorem four_in_semigroup34 : inSemigroup34 4 := ⟨0, 1, by omega⟩
theorem three_in_semigroup34 : inSemigroup34 3 := ⟨1, 0, by omega⟩
theorem one_not_in_semigroup34 : ¬ inSemigroup34 1 := by rintro ⟨a, b, h⟩; omega
theorem two_not_in_semigroup34 : ¬ inSemigroup34 2 := by rintro ⟨a, b, h⟩; omega
theorem gcd_three_four : Nat.gcd 3 4 = 1 := by decide

theorem corrected_min_scale_range {k : ℕ} (hpos : 0 < k) (hle : k ≤ 4) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
  omega

def inSplitCone (k x y : ℕ) : Prop := y ≤ x ∧ x + 3 * y ≤ k

theorem U_in_C4 : inSplitCone 4 1 1 := ⟨by omega, by omega⟩
theorem C1_nonempty : inSplitCone 1 0 0 := ⟨by omega, by omega⟩
theorem C2_nonempty : inSplitCone 2 0 0 := ⟨by omega, by omega⟩

theorem C2_y_eq_zero {x y : ℕ} (h : inSplitCone 2 x y) : y = 0 := by
  rcases h with ⟨h1, h2⟩; omega

theorem C1_y_eq_zero {x y : ℕ} (h : inSplitCone 1 x y) : y = 0 := by
  rcases h with ⟨h1, h2⟩; omega

theorem U_not_in_C2_plus_C2 :
    ¬ ∃ x1 y1 x2 y2 : ℕ,
      inSplitCone 2 x1 y1 ∧ inSplitCone 2 x2 y2 ∧ x1 + x2 = 1 ∧ y1 + y2 = 1 := by
  rintro ⟨x1, y1, x2, y2, h1, h2, _, hy⟩
  have hy1 := C2_y_eq_zero h1
  have hy2 := C2_y_eq_zero h2
  omega

theorem U_not_in_C1_plus_C3 :
    ¬ ∃ x1 y1 x3 y3 : ℕ,
      inSplitCone 1 x1 y1 ∧ inSplitCone 3 x3 y3 ∧ x1 + x3 = 1 ∧ y1 + y3 = 1 := by
  rintro ⟨x1, y1, x3, y3, h1, h3, _, hy⟩
  have hy1 := C1_y_eq_zero h1
  rcases h3 with ⟨h3a, h3b⟩
  omega

/-! ## Section 2 · Diophantine Semigroup `S(α)` & Defect-1 Indecomposability of `M_α` -/

def inSpec (α : ℝ) (k : ℕ) : Prop :=
  k = 0 ∨ ∃ m : ℕ, (k : ℝ) < 2 * (m : ℝ) ∧ (m : ℝ) * α ≤ (k : ℝ)

theorem odd_mem_spec_iff {α : ℝ} (h1 : 1 < α) (r : ℕ) :
    inSpec α (2 * r + 1) ↔ α ≤ (2 - α) * ((2 * r + 1 : ℕ) : ℝ) := by
  unfold inSpec
  constructor
  · rintro (h0 | ⟨m, hlow, hhi⟩)
    · omega
    · have hm_ge : (r + 1 : ℕ) ≤ m := by
        have : (2 * r + 1 : ℝ) < 2 * (m : ℝ) := by push_cast at hlow ⊢; linarith
        have hm_nat : 2 * r + 1 < 2 * m := by exact_mod_cast this
        omega
      have hm_r : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have hmul : ((r + 1 : ℕ) : ℝ) * α ≤ (m : ℝ) * α :=
        mul_le_mul_of_nonneg_right hm_r (by linarith)
      push_cast at hmul hhi ⊢
      nlinarith
  · intro hbound
    right
    refine ⟨r + 1, ?_, ?_⟩
    · push_cast; linarith
    · push_cast at hbound ⊢; nlinarith

theorem even_mem_spec_iff {α : ℝ} (h1 : 1 < α) {r : ℕ} (hr : 1 ≤ r) :
    inSpec α (2 * r) ↔ 2 * α ≤ (2 - α) * ((2 * r : ℕ) : ℝ) := by
  unfold inSpec
  constructor
  · rintro (h0 | ⟨m, hlow, hhi⟩)
    · omega
    · have hm_ge : (r + 1 : ℕ) ≤ m := by
        have : (2 * r : ℝ) < 2 * (m : ℝ) := by push_cast at hlow ⊢; linarith
        have hm_nat : 2 * r < 2 * m := by exact_mod_cast this
        omega
      have hm_r : ((r + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have hmul : ((r + 1 : ℕ) : ℝ) * α ≤ (m : ℝ) * α :=
        mul_le_mul_of_nonneg_right hm_r (by linarith)
      push_cast at hmul hhi ⊢
      nlinarith
  · intro hbound
    right
    refine ⟨r + 1, ?_, ?_⟩
    · push_cast; linarith
    · push_cast at hbound ⊢; nlinarith

def inMonoid (α : ℝ) (p : ℕ × ℕ) : Prop :=
  p = (0, 0) ∨ (p.1 < 2 * p.2 ∧ (p.2 : ℝ) * α ≤ (p.1 : ℝ))

theorem inMonoid_add {α : ℝ} {p q : ℕ × ℕ} (hp : inMonoid α p) (hq : inMonoid α q) :
    inMonoid α (p.1 + q.1, p.2 + q.2) := by
  rcases hp with rfl | ⟨hp1, hp2⟩
  · simpa using hq
  · rcases hq with rfl | ⟨hq1, hq2⟩
    · simp only [Nat.add_zero]; exact Or.inr ⟨hp1, hp2⟩
    · right
      refine ⟨by omega, ?_⟩
      push_cast; linarith

def defect (p : ℕ × ℕ) : ℤ := 2 * (p.2 : ℤ) - (p.1 : ℤ)

theorem defect_add (p q : ℕ × ℕ) :
    defect (p.1 + q.1, p.2 + q.2) = defect p + defect q := by
  unfold defect; push_cast; ring

theorem defect_ge_one_of_nonzero {α : ℝ} {p : ℕ × ℕ}
    (hp : inMonoid α p) (hne : p ≠ (0, 0)) : 1 ≤ defect p := by
  rcases hp with rfl | ⟨hgt, _⟩
  · exact absurd rfl hne
  · unfold defect; omega

theorem defect_one_mem_monoid {α : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hbound : (1 : ℝ) ≤ (2 - α) * (m : ℝ)) :
    inMonoid α (2 * m - 1, m) := by
  right
  refine ⟨by omega, ?_⟩
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hcast]
  nlinarith

theorem defect_one_irreducible {α : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {p q : ℕ × ℕ} (hp : inMonoid α p) (hq : inMonoid α q)
    (hp0 : p ≠ (0, 0)) (hq0 : q ≠ (0, 0))
    (hsum : (p.1 + q.1, p.2 + q.2) = (2 * m - 1, m)) : False := by
  have hd1 : 1 ≤ defect p := defect_ge_one_of_nonzero hp hp0
  have hd2 : 1 ≤ defect q := defect_ge_one_of_nonzero hq hq0
  have hdtot : defect (p.1 + q.1, p.2 + q.2) = 1 := by
    rw [hsum]; unfold defect; omega
  rw [defect_add] at hdtot
  omega

/-! ## Section 3 · Genuine Non-Axiomatized F7 Subgroup Coset-Sum Transfer (`B3` / `B7`) -/

section F7SubgroupTransfer
open Emergence.Weighted Emergence.Counts Emergence.F7

theorem piInv_three (i : Fin 20) : piInv (piInv (piInv i)) = i := by revert i; decide
theorem rho_three (j : Fin 24) : rho (rho (rho j)) = j := by revert j; decide
theorem piTau_invol (i : Fin 20) : piTau (piTau i) = i := by revert i; decide
theorem rhoTau_invol (j : Fin 24) : rhoTau (rhoTau j) = j := by revert j; decide

-- Dihedral `S_3` conjugation identities (all kernel-checked by `decide` on `Fin 20` / `Fin 24`):
theorem piInv_piTau_eq_piTau_piT (i : Fin 20) : piInv (piTau i) = piTau (piT i) := by revert i; decide
theorem rho_rhoTau_eq_rhoTau_rho2 (j : Fin 24) : rho (rhoTau j) = rhoTau (rho (rho j)) := by revert j; decide
theorem piT_piTau_eq_piTau_piInv (i : Fin 20) : piT (piTau i) = piTau (piInv i) := by revert i; decide
theorem rho2_rhoTau_eq_rhoTau_rho (j : Fin 24) : rho (rho (rhoTau j)) = rhoTau (rho j) := by revert j; decide
theorem piS_eq_piT_piTau (i : Fin 20) : piS i = piT (piTau i) := by revert i; decide
theorem rhoS_eq_rhoTau_rho2 (j : Fin 24) : rhoS j = rhoTau (rho (rho j)) := by revert j; decide
theorem piS_piInv_eq_piInv_piTau (i : Fin 20) : piS (piInv i) = piInv (piTau i) := by revert i; decide
theorem rho_rhoS_eq_rhoTau_rho (j : Fin 24) : rho (rhoS j) = rhoTau (rho j) := by revert j; decide
theorem piS_piT_eq_piTau (i : Fin 20) : piS (piT i) = piTau i := by revert i; decide
theorem rho2_rhoS_eq_rhoTau (j : Fin 24) : rho (rho (rhoS j)) = rhoTau j := by revert j; decide

def symRot (D : X → Prop) (hD : ∀ x, D x → D (rot x)) :
    Symmetry F7.L F7.R F7.alpha F7.beta D where
  col := ⟨sigma, fun i => sigma (sigma i), by intro i; revert i; decide, by intro i; revert i; decide⟩
  π := ⟨piT, piInv, by intro i; revert i; decide, by intro i; revert i; decide⟩
  ρ := ⟨rho, fun j => rho (rho j), by intro j; revert j; decide, by intro j; revert j; decide⟩
  alpha_eq := by intro i; revert i; decide
  beta_eq := by intro j; revert j; decide
  dom_inv := hD
  pin_L := by intro c i; revert c i; decide
  pin_R := by intro c j; revert c j; decide

def symTau (D : X → Prop) (hD : ∀ x, D x → D (rotT x)) :
    Symmetry F7.L F7.R F7.alpha F7.beta D where
  col := ⟨tauC, tauC, by intro i; revert i; decide, by intro i; revert i; decide⟩
  π := ⟨piTau, piTau, by intro i; revert i; decide, by intro i; revert i; decide⟩
  ρ := ⟨rhoTau, rhoTau, by intro j; revert j; decide, by intro j; revert j; decide⟩
  alpha_eq := by intro i; revert i; decide
  beta_eq := by intro j; revert j; decide
  dom_inv := hD
  pin_L := by intro c i; revert c i; decide
  pin_R := by intro c j; revert c j; decide

def symRot2 (D : X → Prop) (hD : ∀ x, D x → D (rot x)) :
    Symmetry F7.L F7.R F7.alpha F7.beta D where
  col := ⟨fun i => sigma (sigma i), sigma, by intro i; revert i; decide, by intro i; revert i; decide⟩
  π := ⟨piInv, piT, by intro i; revert i; decide, by intro i; revert i; decide⟩
  ρ := ⟨fun j => rho (rho j), rho, by intro j; revert j; decide, by intro j; revert j; decide⟩
  alpha_eq := by intro i; revert i; decide
  beta_eq := by intro j; revert j; decide
  dom_inv := fun x hx => by
    show D (fun i => x (piT i))
    have heq : (fun i => x (piT i)) = rot (rot x) := by
      funext i; unfold rot; congr 1; revert i; decide
    rw [heq]
    exact hD (rot x) (hD x hx)
  pin_L := by intro c i; revert c i; decide
  pin_R := by intro c j; revert c j; decide

/-- **Theorem B7 (Transfer `k ∈ Spec ⇒ 2k ∈ Spec^{C_2}`):**
`C + C.transport τ` is a `τ`-equivariant F7 certificate at scale `k + k`. -/
def c2AverageCert {D : X → Prop} {k : Nat} (hT : ∀ x, D x → D (rotT x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k) :
    Cert F7.L F7.R F7.alpha F7.beta D (k + k) :=
  C.add (C.transport (symTau D hT))

theorem c2AverageCert_equivariant {D : X → Prop} {k : Nat} (hT : ∀ x, D x → D (rotT x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k) :
    (c2AverageCert hT C).Equivariant rotT rhoTau := by
  intro x _ j
  show C.value (rotT x) (rhoTau j) + C.value (fun i => rotT x (piTau i)) (rhoTau (rhoTau j)) =
       C.value x j + C.value (fun i => x (piTau i)) (rhoTau j)
  have h1 : (fun i => rotT x (piTau i)) = x := by funext i; unfold rotT; rw [piTau_invol]
  rw [h1, rhoTau_invol]
  exact Nat.add_comm _ _

/-- **Theorem B7 (Transfer `k ∈ Spec ⇒ 3k ∈ Spec^{C_3}`):**
`C + C.transport rot + C.transport rot²` is a `C_3`-equivariant F7 certificate at scale `k + k + k`. -/
def c3CosetSumCert {D : X → Prop} {k : Nat} (hR : ∀ x, D x → D (rot x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k) :
    Cert F7.L F7.R F7.alpha F7.beta D (k + k + k) :=
  (C.add (C.transport (symRot D hR))).add (C.transport (symRot2 D hR))

theorem c3CosetSumCert_equivariant_rot {D : X → Prop} {k : Nat} (hR : ∀ x, D x → D (rot x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k) :
    (c3CosetSumCert hR C).Equivariant rot rho := by
  intro x _ j
  show (C.value (rot x) (rho j) + C.value (fun i => rot x (piInv i)) (rho (rho j))) +
       C.value (fun i => rot x (piT i)) (rho (rho (rho j))) =
       (C.value x j + C.value (fun i => x (piInv i)) (rho j)) +
       C.value (fun i => x (piT i)) (rho (rho j))
  have h1 : (fun i => rot x (piInv i)) = (fun i => x (piT i)) := by
    funext i; unfold rot; congr 1; revert i; decide
  have h2 : (fun i => rot x (piT i)) = x := by
    funext i; unfold rot; congr 1; revert i; decide
  rw [h1, h2, rho_three]
  show (C.value (fun i => x (piInv i)) (rho j) + C.value (fun i => x (piT i)) (rho (rho j))) +
       C.value x j =
       (C.value x j + C.value (fun i => x (piInv i)) (rho j)) +
       C.value (fun i => x (piT i)) (rho (rho j))
  omega

/-- **Theorem (Phase XLIX Non-Axiomatized F7 `Z_2` Closure via `S_3 / Z_2` Coset Sum):**
ANY `τ`-equivariant integer F7 certificate `C` at scale `k` on an `S_3`-invariant domain `D`
containing `{ustar, w0, w1, w2}` (BOTH `A(F7)` AND the full cube `{0,1}^20`) has **`2 ∣ k`**! -/
theorem f7_two_dvd_of_z2_equivariant {D : X → Prop} {k : Nat}
    (hR : ∀ x, D x → D (rot x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k)
    (hu : D ustar) (h0 : D w0) (h1 : D w1) (h2 : D w2)
    (heT : C.Equivariant rotT rhoTau) : 2 ∣ k := by
  have hC3R : (c3CosetSumCert hR C).Equivariant rot rho := c3CosetSumCert_equivariant_rot hR C
  have hC3T : (c3CosetSumCert hR C).Equivariant rotT rhoTau := by
    intro x hx j
    show (C.value (rotT x) (rhoTau j) + C.value (fun i => rotT x (piInv i)) (rho (rhoTau j))) +
         C.value (fun i => rotT x (piT i)) (rho (rho (rhoTau j))) =
         (C.value x j + C.value (fun i => x (piInv i)) (rho j)) +
         C.value (fun i => x (piT i)) (rho (rho j))
    have ht0 : C.value (rotT x) (rhoTau j) = C.value x j := heT x hx j
    have ht1 : C.value (fun i => rotT x (piInv i)) (rho (rhoTau j)) =
               C.value (fun i => x (piT i)) (rho (rho j)) := by
      have hw : (fun i => rotT x (piInv i)) = rotT (fun i => x (piT i)) := by
        funext i; unfold rotT; dsimp only; rw [← piT_piTau_eq_piTau_piInv]
      have hx2 : D (fun i => x (piT i)) := (symRot2 D hR).dom_inv x hx
      rw [hw, rho_rhoTau_eq_rhoTau_rho2]
      exact heT (fun i => x (piT i)) hx2 (rho (rho j))
    have ht2 : C.value (fun i => rotT x (piT i)) (rho (rho (rhoTau j))) =
               C.value (fun i => x (piInv i)) (rho j) := by
      have hw : (fun i => rotT x (piT i)) = rotT (fun i => x (piInv i)) := by
        funext i; unfold rotT; dsimp only; rw [← piInv_piTau_eq_piTau_piT]
      have hx1 : D (fun i => x (piInv i)) := (symRot D hR).dom_inv x hx
      rw [hw, rho2_rhoTau_eq_rhoTau_rho]
      exact heT (fun i => x (piInv i)) hx1 (rho j)
    rw [ht0, ht1, ht2]
    omega
  have hC3S : (c3CosetSumCert hR C).Equivariant rotS rhoS := by
    intro x hx j
    show (C.value (rotS x) (rhoS j) + C.value (fun i => rotS x (piInv i)) (rho (rhoS j))) +
         C.value (fun i => rotS x (piT i)) (rho (rho (rhoS j))) =
         (C.value x j + C.value (fun i => x (piInv i)) (rho j)) +
         C.value (fun i => x (piT i)) (rho (rho j))
    have hs0 : C.value (rotS x) (rhoS j) = C.value (fun i => x (piT i)) (rho (rho j)) := by
      have hw : rotS x = rotT (fun i => x (piT i)) := by
        funext i; unfold rotS rotT; rw [piS_eq_piT_piTau]
      have hx2 : D (fun i => x (piT i)) := (symRot2 D hR).dom_inv x hx
      rw [hw, rhoS_eq_rhoTau_rho2]
      exact heT (fun i => x (piT i)) hx2 (rho (rho j))
    have hs1 : C.value (fun i => rotS x (piInv i)) (rho (rhoS j)) =
               C.value (fun i => x (piInv i)) (rho j) := by
      have hw : (fun i => rotS x (piInv i)) = rotT (fun i => x (piInv i)) := by
        funext i; unfold rotS rotT; rw [piS_piInv_eq_piInv_piTau]
      have hx1 : D (fun i => x (piInv i)) := (symRot D hR).dom_inv x hx
      rw [hw, rho_rhoS_eq_rhoTau_rho]
      exact heT (fun i => x (piInv i)) hx1 (rho j)
    have hs2 : C.value (fun i => rotS x (piT i)) (rho (rho (rhoS j))) = C.value x j := by
      have hw : (fun i => rotS x (piT i)) = rotT x := by
        funext i; unfold rotS rotT; rw [piS_piT_eq_piTau]
      rw [hw, rho2_rhoS_eq_rhoTau]
      exact heT x hx j
    rw [hs0, hs1, hs2]
    omega
  have h6 : 6 ∣ k + k + k := six_dvd_of_equivariant (c3CosetSumCert hR C) hu h0 h1 h2 hC3R hC3T hC3S
  rcases h6 with ⟨m, hm⟩
  exact ⟨m, by omega⟩

end F7SubgroupTransfer

end Emergence.Phase49Backlog
