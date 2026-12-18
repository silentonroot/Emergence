module

public import Emergence.Phase49Backlog
public import Emergence.NetworkSaturation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! # Phase L (Phase 50) Coupled Subgroup Realization, Transportation Preimages & Rigidity

Formally verifies the core structural theorems of Project Emergence Phase L:

1. **Coupled `C_2 / C_3` Orbit-Sum Compatibility (`A1`, `A7`):**
   Directly wired into `Emergence.OrbitSum` and `Emergence.Phase49Backlog`, proving for any
   integer `F7` certificate `C` at scale `k` on an `S_3`-invariant domain `D` that
   `A = c2AverageCert hTau C` (scale `2k`) and `B = c3CosetSumCert hR C` (scale `3k`)
   satisfy `(1 + ρ + ρ²) A = (1 + τ) B` pointwise on every word and coordinate, and that
   their common scale-`6k` orbit sum is fully `S_3`-equivariant.

2. **Exact Integral Common-Preimage Theorem across ALL Four `S_3` Orbit Types (`A3`, `A4`):**
   - `size1_preimage_unique`: `3a = 2b → f = b - a` is the unique integral preimage.
   - `size3_preimage_boxed`: `a₀ + 2a₁ = 2b` + box bounds guarantee an integral boxed preimage.
   - `size6_transport_integral_preimage_iff`: **Exact iff characterization** of boxed integer
     `2 × 3` transportation tables on free 6-element `S_3`-orbits (proving zero torsion!).
   - `size2_torsion_no_int_preimage`: Exact counterexample on a size-2 (`C_3`-stabilizer) orbit
     where `(1 + ρ + ρ²) A = (1 + τ) B` holds with a rational preimage `(1/3, 2/3)` but
     NO integer preimage exists.

3. **Reflection Decomposition Identities (`A5`):**
   `abs_add_add_abs_sub`, `reflection_max_bound`, and `reflection_box_bound`.

4. **Joint Multi-Edge Network Saturation (`C4`):**
   Summing two valid nonnegative saturation networks yields a jointly saturating network
   certifying universal tightness on the union of their positive supports.

5. **Tangent-Cone Infinitesimal Rigidity Equivalence (`B4`):**
   Exact equivalence between positive-slack feasibility and strict tangent-step descent at a
   tight witness `U` on any convex feasible set.
-/

@[expose] public section

namespace Emergence.Phase50CoupledRigidity

open Emergence.Weighted Emergence.Counts Emergence.F7 Emergence.Phase49Backlog

/-! ## Section 1: Coupled `C_2 / C_3` Orbit-Sum Compatibility on `F7` (`A1`, `A7`) -/

section F7CoupledOrbitSum

private lemma piTau_piInv_eq_piT_piTau (i : Fin 20) : piTau (piInv i) = piT (piTau i) := by
  revert i; decide

private lemma piTau_piT_eq_piInv_piTau (i : Fin 20) : piTau (piT i) = piInv (piTau i) := by
  revert i; decide

private lemma rhoTau_rho_eq_rho2_rhoTau (j : Fin 24) : rhoTau (rho j) = rho (rho (rhoTau j)) := by
  revert j; decide

private lemma rhoTau_rho2_eq_rho_rhoTau (j : Fin 24) : rhoTau (rho (rho j)) = rho (rhoTau j) := by
  revert j; decide

/-- **Coupled Orbit-Sum Compatibility Theorem (`A1`) for `F7`:**
For ANY integer `F7` certificate `C` at scale `k` on an `S_3`-invariant domain `D`,
`A = c2AverageCert hTau C` (`C_2`-equivariant, scale `2k`) and
`B = c3CosetSumCert hR C` (`C_3`-equivariant, scale `3k`) satisfy the exact pointwise
compatibility identity `(1 + ρ + ρ²) A = (1 + τ) B` on every word `x` and coordinate `j`. -/
theorem f7_coupled_orbit_sum_compat {D : X → Prop} {k : Nat}
    (hR : ∀ x, D x → D (rot x)) (hTau : ∀ x, D x → D (rotT x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k) (x : X) (j : Fin 24) :
    (c3CosetSumCert hR (c2AverageCert hTau C)).value x j =
      (c2AverageCert hTau (c3CosetSumCert hR C)).value x j := by
  show ((C.value x j + C.value (rotT x) (rhoTau j)) +
        (C.value (fun i => x (piInv i)) (rho j) +
         C.value (rotT (fun i => x (piInv i))) (rhoTau (rho j)))) +
       (C.value (fun i => x (piT i)) (rho (rho j)) +
        C.value (rotT (fun i => x (piT i))) (rhoTau (rho (rho j)))) =
       ((C.value x j + C.value (fun i => x (piInv i)) (rho j)) +
        C.value (fun i => x (piT i)) (rho (rho j))) +
       ((C.value (rotT x) (rhoTau j) + C.value (fun i => rotT x (piInv i)) (rho (rhoTau j))) +
        C.value (fun i => rotT x (piT i)) (rho (rho (rhoTau j))))
  have hw1 : rotT (fun i => x (piInv i)) = (fun i => rotT x (piT i)) := by
    funext i; unfold rotT; dsimp only; rw [piTau_piT_eq_piInv_piTau]
  have hw2 : rotT (fun i => x (piT i)) = (fun i => rotT x (piInv i)) := by
    funext i; unfold rotT; dsimp only; rw [piTau_piInv_eq_piT_piTau]
  rw [hw1, hw2, rhoTau_rho_eq_rho2_rhoTau, rhoTau_rho2_eq_rho_rhoTau]
  omega

/-- The common scale-`6k` orbit sum `W = (1 + ρ + ρ²)(1 + τ) C` is fully `S_3`-equivariant. -/
theorem f7_full_orbit_sum_s3_equivariant {D : X → Prop} {k : Nat}
    (hR : ∀ x, D x → D (rot x)) (hTau : ∀ x, D x → D (rotT x))
    (C : Cert F7.L F7.R F7.alpha F7.beta D k) :
    (c3CosetSumCert hR (c2AverageCert hTau C)).Equivariant rot rho ∧
    (c3CosetSumCert hR (c2AverageCert hTau C)).Equivariant rotT rhoTau := by
  constructor
  · exact c3CosetSumCert_equivariant_rot hR (c2AverageCert hTau C)
  · intro x hx j
    rw [f7_coupled_orbit_sum_compat hR hTau C (rotT x) (rhoTau j),
        f7_coupled_orbit_sum_compat hR hTau C x j]
    exact c2AverageCert_equivariant hTau (c3CosetSumCert hR C) x hx j

end F7CoupledOrbitSum

/-! ## Section 2: Exact Integral Common-Preimage Theorem across `S_3` Orbit Types (`A3`, `A4`) -/

section OrbitPreimage

/-- Size-1 (`S_3`-fixed) orbit: `3a = 2b` uniquely determines the integral preimage `f = b - a`. -/
theorem size1_preimage_unique (a b : ℤ) (h : 3 * a = 2 * b) :
    2 * (b - a) = a ∧ 3 * (b - a) = b ∧ ∀ f : ℤ, 2 * f = a → 3 * f = b → f = b - a :=
  ⟨by omega, by omega, fun f hf1 hf2 => by omega⟩

/-- Size-3 (`C_2`-stabilizer) orbit: compatibility `a₀ + 2a₁ = 2b` and box bounds guarantee
an integral boxed common preimage `(f₀, f₁, f₂) ∈ [0, M]^3`. -/
theorem size3_preimage_boxed (a0 a1 b M : ℤ)
    (hcompat : a0 + 2 * a1 = 2 * b)
    (ha0 : 0 ≤ a0 ∧ a0 ≤ 2 * M) (ha1 : 0 ≤ a1 ∧ a1 ≤ 2 * M) :
    ∃ f0 f1 f2 : ℤ,
      0 ≤ f0 ∧ f0 ≤ M ∧ 0 ≤ f1 ∧ f1 ≤ M ∧ 0 ≤ f2 ∧ f2 ≤ M ∧
      2 * f0 = a0 ∧ f1 + f2 = a1 ∧ f0 + f1 + f2 = b := by
  refine ⟨a0 / 2, min a1 M, a1 - min a1 M, ?_⟩
  omega

/-- **Exact `2 × 3` Boxed Integral Transportation Theorem (`A4`) on Free 6-Element `S_3`-Orbits:**
An integral boxed common preimage `x_{a,i} ∈ [0, M]` (`a ∈ {0,1}`, `i ∈ {0,1,2}`) with row sums
`r₀, r₁` (`C_3`-sums) and column sums `c₀, c₁, c₂` (`C_2`-sums) exists **if and only if**
the total sums agree (`r₀ + r₁ = c₀ + c₁ + c₂`), each column lies in `[0, 2M]`, and `r₀` lies
between the sum of column lower bounds `∑ max(0, c_i - M)` and upper bounds `∑ min(c_i, M)`.
Proves zero torsion on every free 6-element orbit! -/
theorem size6_transport_integral_preimage_iff (r0 r1 c0 c1 c2 M : ℤ) (hM : 0 ≤ M) :
    (∃ x00 x01 x02 x10 x11 x12 : ℤ,
      0 ≤ x00 ∧ x00 ≤ M ∧ 0 ≤ x01 ∧ x01 ≤ M ∧ 0 ≤ x02 ∧ x02 ≤ M ∧
      0 ≤ x10 ∧ x10 ≤ M ∧ 0 ≤ x11 ∧ x11 ≤ M ∧ 0 ≤ x12 ∧ x12 ≤ M ∧
      x00 + x01 + x02 = r0 ∧ x10 + x11 + x12 = r1 ∧
      x00 + x10 = c0 ∧ x01 + x11 = c1 ∧ x02 + x12 = c2) ↔
    (r0 + r1 = c0 + c1 + c2 ∧
      0 ≤ c0 ∧ c0 ≤ 2 * M ∧ 0 ≤ c1 ∧ c1 ≤ 2 * M ∧ 0 ≤ c2 ∧ c2 ≤ 2 * M ∧
      max 0 (c0 - M) + max 0 (c1 - M) + max 0 (c2 - M) ≤ r0 ∧
      r0 ≤ min c0 M + min c1 M + min c2 M) := by
  constructor
  · rintro ⟨x00, x01, x02, x10, x11, x12, h⟩
    omega
  · rintro ⟨hsum, hc0l, hc0u, hc1l, hc1u, hc2l, hc2u, hlo, hhi⟩
    let l0 := max 0 (c0 - M)
    let l1 := max 0 (c1 - M)
    let l2 := max 0 (c2 - M)
    let u0 := min c0 M
    let u1 := min c1 M
    let x00 := min u0 (r0 - l1 - l2)
    let x01 := min u1 (r0 - x00 - l2)
    let x02 := r0 - x00 - x01
    refine ⟨x00, x01, x02, c0 - x00, c1 - x01, c2 - x02, ?_⟩
    dsimp only [x00, x01, x02, u0, u1, l0, l1, l2] at *
    omega

/-- **Size-2 (`C_3`-stabilizer) Torsion Counterexample (`A3`):**
On a 2-element orbit with `C_3`-stabilizer, `A = 1`, `B = (1, 2)` satisfy the compatibility
identity `3A = B₀ + B₁ = 3` (with rational preimage `(1/3, 2/3)`), yet NO integral common
preimage `(f₀, f₁) ∈ ℤ²` exists. -/
theorem size2_torsion_no_int_preimage :
    ¬ ∃ f0 f1 : ℤ, f0 + f1 = 1 ∧ 3 * f0 = 1 ∧ 3 * f1 = 2 := by
  rintro ⟨f0, f1, h1, h2, h3⟩
  omega

end OrbitPreimage

/-! ## Section 3: Reflection Decomposition Identities (`A5`) -/

section ReflectionDecomposition

/-- Elementary reflection identity: `|a + d| + |a - d| = 2 * max |a| |d|`. -/
theorem abs_add_add_abs_sub (a d : ℝ) : |a + d| + |a - d| = 2 * max |a| |d| := by
  rcases abs_cases a with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
  rcases abs_cases d with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;>
  rcases abs_cases (a + d) with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
  rcases abs_cases (a - d) with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;>
  simp only [ha1, hd1, hp1, hm1, max_def] <;> split_ifs <;> linarith

/-- Reflection max-coordinate contraction bound (`A5`):
simultaneous bounds `∑ |a_j + d_j| ≤ 2α` and `∑ |a_j - d_j| ≤ 2α` imply
`∑ max(|a_j|, |d_j|) ≤ 2α`. -/
theorem reflection_max_bound {R : Nat} (a d : Fin R → ℝ) (α : ℝ)
    (hplus : (∑ j : Fin R, |a j + d j|) ≤ 2 * α)
    (hminus : (∑ j : Fin R, |a j - d j|) ≤ 2 * α) :
    (∑ j : Fin R, max |a j| |d j|) ≤ 2 * α := by
  have hsum : (∑ j : Fin R, (|a j + d j| + |a j - d j|)) ≤ 4 * α := by
    rw [Finset.sum_add_distrib]; linarith
  have hrew : (∑ j : Fin R, (|a j + d j| + |a j - d j|)) =
      2 * (∑ j : Fin R, max |a j| |d j|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => abs_add_add_abs_sub (a j) (d j)
  linarith

/-- Exact reflection coordinate-box bound (`A5`):
if `0 ≤ f ≤ β` and `0 ≤ g ≤ β`, then `|f - g| ≤ min (f + g) (2β - (f + g))`. -/
theorem reflection_box_bound (f g β : ℝ) (hf0 : 0 ≤ f) (hfβ : f ≤ β) (hg0 : 0 ≤ g) (hgβ : g ≤ β) :
    |f - g| ≤ min (f + g) (2 * β - (f + g)) := by
  rw [le_min_iff, abs_le, abs_le]
  constructor <;> constructor <;> linarith

end ReflectionDecomposition

/-! ## Section 4: Joint Multi-Edge Network Saturation (`C4`) -/

section JointNetworkSaturation

/-- **Joint Multi-Edge Network Saturation Theorem (`C4`):**
Summing two valid nonnegative saturation weightings `λ₁, λ₂` yields a jointly saturating
weighting `λ₁ + λ₂` certifying universal tightness on every edge with `λ₁ e > 0 ∨ λ₂ e > 0`. -/
theorem joint_network_saturation_edge_tight {E : Type*} [Fintype E] [DecidableEq E]
    (lam1 lam2 d_in c_f : E → ℝ)
    (h1_nonneg : ∀ e, 0 ≤ lam1 e) (h2_nonneg : ∀ e, 0 ≤ lam2 e)
    (hcontr : ∀ e, c_f e ≤ d_in e)
    (hsat1 : (∑ e, lam1 e * d_in e) ≤ ∑ e, lam1 e * c_f e)
    (hsat2 : (∑ e, lam2 e * d_in e) ≤ ∑ e, lam2 e * c_f e)
    (e0 : E) (hpos : 0 < lam1 e0 ∨ 0 < lam2 e0) :
    c_f e0 = d_in e0 := by
  have hsum_nonneg : ∀ e ∈ Finset.univ, 0 ≤ lam1 e + lam2 e :=
    fun e _ => add_nonneg (h1_nonneg e) (h2_nonneg e)
  have hsum_sat : (∑ e ∈ Finset.univ, (lam1 e + lam2 e) * d_in e) ≤
      ∑ e ∈ Finset.univ, (lam1 e + lam2 e) * c_f e := by
    have hL : (∑ e ∈ Finset.univ, (lam1 e + lam2 e) * d_in e) =
        (∑ e, lam1 e * d_in e) + (∑ e, lam2 e * d_in e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => add_mul (lam1 e) (lam2 e) (d_in e)
    have hR : (∑ e ∈ Finset.univ, (lam1 e + lam2 e) * c_f e) =
        (∑ e, lam1 e * c_f e) + (∑ e, lam2 e * c_f e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => add_mul (lam1 e) (lam2 e) (c_f e)
    linarith
  have hpos_sum : 0 < lam1 e0 + lam2 e0 := by
    rcases hpos with h1 | h2
    · linarith [h2_nonneg e0]
    · linarith [h1_nonneg e0]
  exact Emergence.NetworkSaturation.network_saturation_edge_tight
    Finset.univ (fun e => lam1 e + lam2 e) d_in c_f
    hsum_nonneg (fun e _ => hcontr e) hsum_sat (Finset.mem_univ e0) hpos_sum

end JointNetworkSaturation

/-! ## Section 5: Tangent-Cone Infinitesimal Rigidity Equivalence (`B4`) -/

section TangentConeEquivalence

/-- **Tangent-Cone Infinitesimal Rigidity Equivalence (`B4`):**
On any feasible subset `P` of a real vector space `Fin N → ℝ` containing a witness `U`,
there exists a feasible point `V ∈ P` with strictly smaller target distance `c V < d`
**if and only if** there exists a direction `D` and positive step `ε > 0` such that
`U + ε • D ∈ P` and `c (U + ε • D) < d`. (For convex `P` and convex `c`, any feasible
`V` also yields strict descent for EVERY `ε ∈ (0, 1]` along `D = V - U`.) -/
theorem tangent_step_slack_iff {N : Nat} (P : (Fin N → ℝ) → Prop)
    (c : (Fin N → ℝ) → ℝ) (U : Fin N → ℝ) (d : ℝ) :
    (∃ V, P V ∧ c V < d) ↔
      (∃ D : Fin N → ℝ, ∃ ε : ℝ, 0 < ε ∧
        P (fun i => U i + ε * D i) ∧ c (fun i => U i + ε * D i) < d) := by
  constructor
  · rintro ⟨V, hPV, hcV⟩
    refine ⟨fun i => V i - U i, 1, by linarith, ?_, ?_⟩
    · have heq : (fun i => U i + 1 * (V i - U i)) = V := by funext i; ring
      rw [heq]; exact hPV
    · have heq : (fun i => U i + 1 * (V i - U i)) = V := by funext i; ring
      rw [heq]; exact hcV
  · rintro ⟨D, ε, _, hP, hc⟩
    exact ⟨fun i => U i + ε * D i, hP, hc⟩

/-- Convexity refinement of `B4`: if `P` is convex, `c` is convex, `U ∈ P` is tight (`c U = d`),
and `V ∈ P` has strict slack (`c V < d`), then `U + ε (V - U)` is feasible with strict slack
for EVERY `ε ∈ (0, 1]`. -/
theorem convex_every_small_step_strict_slack {N : Nat} (P : (Fin N → ℝ) → Prop)
    (c : (Fin N → ℝ) → ℝ) (U V : Fin N → ℝ) (d : ℝ)
    (hP_conv : ∀ x y t, 0 ≤ t → t ≤ 1 → P x → P y → P (fun i => (1 - t) * x i + t * y i))
    (hc_conv : ∀ x y t, 0 ≤ t → t ≤ 1 → c (fun i => (1 - t) * x i + t * y i) ≤ (1 - t) * c x + t * c y)
    (hPU : P U) (hPV : P V) (hU_tight : c U = d) (hV_slack : c V < d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P (fun i => U i + ε * (V i - U i)) ∧ c (fun i => U i + ε * (V i - U i)) < d := by
  have heq : (fun i => U i + ε * (V i - U i)) = (fun i => (1 - ε) * U i + ε * V i) := by
    funext i; ring
  rw [heq]
  refine ⟨hP_conv U V ε (le_of_lt hε0) hε1 hPU hPV, ?_⟩
  have h1 := hc_conv U V ε (le_of_lt hε0) hε1
  rw [hU_tight] at h1
  nlinarith

end TangentConeEquivalence

end Emergence.Phase50CoupledRigidity
