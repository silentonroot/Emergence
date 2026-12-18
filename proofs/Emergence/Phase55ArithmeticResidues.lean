module

public import Emergence.Phase54ArbitraryN

/-!
# Phase LV (Phase 55) — Height-Zero Arithmetic Residues, Universal Union-Find Quotienting,
# Arbitrary-N Odd Cyclic Exact Edge-Isometry, Sharp N=6 FH-02 Witness & Modular Tree Gluing

This module formalizes six core mathematical theorems of Project Emergence Phase LV:

1. **Section 1 — Reference Splitting, Height-Zero Residue Equivalence & End-to-End `F7` Wiring:**
   - `reference_splitting_active_rows` & `l1_tie_splitting_at_sum`:
     For any homogeneous additive system `s : I → E →+ ℤ` and feasible `V, V' : E`, every row
     active at `W = V + V'` vanishes on both `V` and `V'`, and every zero-difference tie in
     `W` splits into zero differences in both `V` and `V'`.
   - `height0_residue_iff_active_dir`:
     For any positive divisor `m ∣ h V` (`h V = m * t`),
     `D_W(t) ≠ ∅ ↔ ∃ z ∈ D_W(0), z ≡ -V (mod m)`.
   - `weakened_reference_splitting_counterexample`:
     Explicit failure when `V_other` is feasible but does not satisfy active-row vanishing at `W`.
   - `f7_c3_height0_residue_end_to_end`:
     End-to-end native `F7` `C_3` decision table wiring `height0_residue_iff_active_dir` directly
     into `Consolidation01Closures.f7_c3_single_bit_active_height_end_to_end` with sole external
     premise `h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4)`.

2. **Section 2 — Modular Residue Image = Span-Lattice Image & Additive Inverse Closure:**
   - `exists_relint_cone_lattice_point`: Relative-interior lattice point for any finite rational
     homogeneous cone `K_Q` (including zero-dimensional cones and lower-dimensional spans).
   - `residue_image_closed_neg_mod`: Closure of `im_m(K)` under additive inverses via `(m - 1) • z`
     without assuming `K` itself is closed under subtraction.
   - `modular_residue_image_eq_span_lattice`:
     `im_m(K_Q ∩ L_0) = im_m(L_0 ∩ span_ℚ K_Q)` for every `m > 0`.

3. **Section 3 — Soundness of Verified Universal Coordinate-Identification (Union-Find) Quotienting:**
   - `uf_identification_quotient_lifting_sound`: Restricting a homogeneous system or its active
     directions to the kernel of verified universal linear equalities preserves all solutions
     bijectively with zero spurious torsion.

4. **Section 4 — Bao et al. (`arXiv:1505.07839` App. B Eq. B.5 / Thm 13) Arbitrary-`N` Odd Cyclic `I_{2k+1}` Exact Edge-Isometry:**
   - Formalizes `g_k`, `π_k`, and `f_k : (Fin (2k+1) → Bool) → (Fin (2k+2) → Bool)` for ALL `k : ℕ`:
     - `f_k(0) = 0`,
     - **Exact edge-by-edge isometry**: `∀ x b, l1Dist (f_k x) (f_k (flipBit x b)) = 1`
       (strictly stronger than the `≤ 1` contraction bound),
     - All-pairs contraction `∀ x y, l1Dist (f_k x) (f_k y) ≤ hammingDist x y`,
     - Exact party pin images `f_k(x_p) = y_p`,
     - Exact `C_{2k+1}`-equivariance,
     - `f_k(1^{2k+1}) = (0^{2k+1}, 1)` matching `Phase54ArbitraryN.cyclic_I2k1_c2k1_allones_forced`.

5. **Section 5 — Sharp `N = 6` Superbalanced `FH-02` Witness (`HEIvectors.txt` Line 14):**
   - `n6_line14_superbalanced_fh02_witness`:
     For the unweighted (`α = 1^7, β = 1^9`), 21/21-Bell-pair superbalanced 6-party holographic
     entropy inequality `HEIvectors.txt` line 14 (`L = 7, R = 9`):
     - Explicit scale-1 integer contraction `f1` (`P_{Z,1} ≠ ∅`, proving RT graph validity),
     - Explicit scale-2 integer contraction `f2` (`f2 / 2 ∈ P_Q`) with `f2(3) = f2(11)`
       (strict rational slack `1` on cube edge `(3, 11)`),
     - Exact parity theorem: every `f ∈ P_{Z,1}` satisfies `l1Dist (f 3) (f 11) = 1`
       (certifying `Tight(P_Q) ⊊ Tight(P_{Z,1})` at `N = 6`).

6. **Section 6 — Cross-Phase Theorem Synthesis: Tree Gluing + Modular Separator Projections:**
   - `tree_gluing_modular_separator_obstruction`: Combines `Phase54ArbitraryN.tree_gluing_arbitrary_tree`
     with mod-`m` separator residue projections and instantiates the `syn_R0 / syn_R1 / syn_joint`
     local-`K1` / global-`K2` witness.
-/

@[expose] public section

namespace Emergence.Phase55ArithmeticResidues

open Finset BigOperators
open Emergence.Counts Emergence.Weighted Emergence.Slack Emergence.Active
open Emergence.Phase52IntegralLifting Emergence.Consolidation01Closures
open Emergence.Phase54ArbitraryN

/-! ## Section 1: Reference Splitting, Height-Zero Residue Equivalence & Native `F7` Wiring -/

section ReferenceSplitting

/-- **Reference Splitting on Active Rows:**
If `V` and `V'` are both feasible for a homogeneous additive system `s`, then any row `i`
active at the sum `W = V + V'` vanishes on BOTH `V` and `V'`. -/
theorem reference_splitting_active_rows
    {I E : Type*} [AddCommGroup E] (s : I → E →+ ℤ)
    (V V' : E) (hV : feasible s V) (hV' : feasible s V')
    (i : I) (hact : s i (V + V') = 0) :
    s i V = 0 ∧ s i V' = 0 := by
  have h1 : 0 ≤ s i V := hV i
  have h2 : 0 ≤ s i V' := hV' i
  rw [map_add] at hact
  exact ⟨by linarith, by linarith⟩

/-- **Tie-Aware `ℓ₁` Coordinate Splitting:**
On any edge where triangle-inequality equality `|a + b| = |a| + |b|` holds, a zero difference
`a + b = 0` in `W = V + τV` forces BOTH `a = 0` and `b = 0`. -/
theorem l1_tie_splitting_at_sum (a b : ℤ)
    (htri : |a + b| = |a| + |b|) (hzero : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rw [hzero, abs_zero] at htri
  have ha : 0 ≤ |a| := abs_nonneg a
  have hb : 0 ≤ |b| := abs_nonneg b
  have ha0 : |a| = 0 := by linarith
  have hb0 : |b| = 0 := by linarith
  exact ⟨abs_eq_zero.mp ha0, abs_eq_zero.mp hb0⟩

/-- **Generalized Height-Zero Residue Equivalence Theorem:**
For any homogeneous additive system `s : I → E →+ ℤ`, linear height `h : E →+ ℤ`, feasible
reference summands `V, V' : E` with `W = V + V'`, and any positive integer `m > 0` dividing
`h V` (`h V = m * t`), an integral active direction of height `t` exists at `W` if and only if
there exists a height-zero integral active direction `z ∈ D_W(0)` satisfying `z ≡ -V (mod m)`
(i.e. `∃ d : E, z + V = m • d`). -/
theorem height0_residue_iff_active_dir
    {I E : Type} [AddCommGroup E] (s : I → E →+ ℤ) (h : E →+ ℤ)
    (V V' : E) (hV : feasible s V) (hV' : feasible s V')
    (m : ℕ) (hm : 0 < m) (t : ℤ) (hVt : h V = (m : ℤ) * t) :
    (∃ d : E, Active.dir s (V + V') d ∧ h d = t) ↔
    (∃ z : E, Active.dir s (V + V') z ∧ h z = 0 ∧ ∃ d : E, z + V = (m : ℤ) • d) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  constructor
  · rintro ⟨d, hd_dir, hd_h⟩
    refine ⟨(m : ℤ) • d - V, ?_, ?_, ⟨d, by abel⟩⟩
    · intro i hact
      have hVi : s i V = 0 := (reference_splitting_active_rows s V V' hV hV' i hact).1
      rw [map_sub, map_zsmul, zsmul_eq_mul, hVi, sub_zero]
      exact mul_nonneg hmZ.le (hd_dir i hact)
    · rw [map_sub, map_zsmul, zsmul_eq_mul, hd_h, hVt]; simp
  · rintro ⟨z, hz_dir, hz_h, d, hcong⟩
    have hz_eq : z = (m : ℤ) • d - V := eq_sub_of_add_eq hcong
    refine ⟨d, ?_, ?_⟩
    · intro i hact
      have hVi : s i V = 0 := (reference_splitting_active_rows s V V' hV hV' i hact).1
      have hzi : 0 ≤ s i z := hz_dir i hact
      rw [hz_eq, map_sub, map_zsmul, zsmul_eq_mul, hVi, sub_zero] at hzi
      exact nonneg_of_mul_nonneg_right hzi hmZ
    · have hh := hz_h
      rw [hz_eq, map_sub, map_zsmul, zsmul_eq_mul, hVt] at hh
      have hmul : (m : ℤ) * h d = (m : ℤ) * t := sub_eq_zero.mp hh
      exact mul_left_cancel₀ hmZ.ne' hmul

/-- **Weakened-Hypothesis Counterexample:**
Mere feasibility of a scale-12 point `V_other` does NOT suffice for `z = m • d - V_other ∈ D_W(0)`
when `V_other` fails to vanish on a row active at `W`.
Here `E = ℤ × ℤ`, `s₀(h, x) = x`, `s₁(h, x) = h - x`, `W = (24, 0)`, `V_other = (12, 1)`, `d = (6, 0)`:
`W` and `V_other` are feasible, `d ∈ D_W(6)`, yet `2 • d - V_other = (0, -1) ∉ D_W(0)`. -/
theorem weakened_reference_splitting_counterexample :
    let s : Fin 2 → (ℤ × ℤ) →+ ℤ := fun i =>
      if i = 0 then
        { toFun := fun p => p.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
      else
        { toFun := fun p => p.1 - p.2, map_zero' := by simp, map_add' := fun _ _ => by simp; ring }
    let W : ℤ × ℤ := (24, 0)
    let V_other : ℤ × ℤ := (12, 1)
    let d : ℤ × ℤ := (6, 0)
    feasible s W ∧ feasible s V_other ∧ Active.dir s W d ∧
      ¬ Active.dir s W ((2 : ℤ) • d - V_other) := by
  intro s W V_other d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [s, W]
  · intro i; fin_cases i <;> simp [s, V_other]
  · intro i hact; fin_cases i <;> simp [s, W, d] at hact ⊢
  · intro hdir
    have h0 := hdir 0 (by simp [s, W])
    simp [s, d, V_other] at h0

/-- **End-to-End Native `F7` `C_3` Height-Zero Residue Decision Theorem:**
Wires `height0_residue_iff_active_dir` directly into the verified single-bit native `F7`
`C_3` active-height bridge (`Consolidation01Closures.f7_c3_single_bit_active_height_end_to_end`).
For ANY feasible `C_3`-equivariant `V, V' : C3Lift` with `hC3 V = 12` and `0 < hC3 V'`
(e.g., `V = U + ρU + ρ²U`, `V' = τV`, `W = V + V'`), the unrestricted period `q(F7) ∈ {1, 2, 4}`
and minimum scale `k_min(F7) = 4` are completely governed by the SINGLE height-zero cone
`K = D_W(0)` modulo `2` and modulo `4`.
Sole external computational premise: `h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4)`. -/
theorem f7_c3_height0_residue_end_to_end
    (h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4))
    (V V' : C3Lift) (hV : feasible sC3 V) (hV' : feasible sC3 V')
    (hV12 : hC3 V = 12) (hV'pos : 0 < hC3 V') :
    let W : C3Lift := V + V'
    let HasRes (m : ℕ) : Prop :=
      ∃ z : C3Lift, IsSingleBitC3ActiveDir W z ∧ hC3 z = 0 ∧ ∃ d : C3Lift, z + V = (m : ℤ) • d
    ∃ q qC3 : ℕ,
      qC3 = 3 * q ∧ (q = 1 ∨ q = 2 ∨ q = 4) ∧
      (∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → q ∣ k) ∧
      (HasRes 4 ↔ q = 1) ∧
      ((¬ HasRes 4 ∧ HasRes 2) ↔ q = 2) ∧
      (¬ HasRes 2 ↔ q = 4) ∧
      (¬ HasRes 2 → ∀ k, 0 < k → Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → 4 ≤ k) := by
  intro W HasRes
  have hW : feasible sC3 W := Slack.add hV hV'
  have hW_pos : 0 < hC3 W := by
    change 0 < hC3 (V + V')
    rw [map_add, hV12]
    omega
  obtain ⟨q, qC3, hrel, hq_cases, _, hq_dvd, _, hdec3, hdec2, hdec4, hk4⟩ :=
    f7_c3_single_bit_active_height_end_to_end h4 W hW hW_pos
  have hiff_m : ∀ (m : ℕ) (t : ℤ), 0 < m → hC3 V = (m : ℤ) * t →
      (HasRes m ↔ ∃ d : C3Lift, IsSingleBitC3ActiveDir W d ∧ hC3 d = t) := by
    intro m t hm hVt
    have h1 := (height0_residue_iff_active_dir sC3 hC3 V V' hV hV' m hm t hVt).symm
    have h2 : HasRes m ↔
        ∃ z : C3Lift, Active.dir sC3 (V + V') z ∧ hC3 z = 0 ∧ ∃ d : C3Lift, z + V = (m : ℤ) • d :=
      exists_congr fun z => and_congr_left' (c3_active_dir_iff_single_bit_edges W z hW).symm
    have h3 : (∃ d : C3Lift, Active.dir sC3 (V + V') d ∧ hC3 d = t) ↔
        (∃ d : C3Lift, IsSingleBitC3ActiveDir W d ∧ hC3 d = t) :=
      exists_congr fun d => and_congr_left' (c3_active_dir_iff_single_bit_edges W d hW)
    exact h2.trans (h1.trans h3)
  have hRes4 : HasRes 4 ↔ ∃ d : C3Lift, IsSingleBitC3ActiveDir W d ∧ hC3 d = 3 :=
    hiff_m 4 3 (by decide) (by omega)
  have hRes2 : HasRes 2 ↔ ∃ d : C3Lift, IsSingleBitC3ActiveDir W d ∧ hC3 d = 6 :=
    hiff_m 2 6 (by decide) (by omega)
  refine ⟨q, qC3, hrel, hq_cases, hq_dvd,
    hRes4.trans hdec3,
    (and_congr (not_congr hRes4) hRes2).trans hdec2,
    (not_congr hRes2).trans hdec4,
    fun hno2 => hk4 ((not_congr hRes2).mp hno2)⟩

end ReferenceSplitting

/-! ## Section 2: Modular Residue Image = Span-Lattice Image & Additive Inverse Closure -/

section ModularResidueImage

variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I]
variable (L : AddSubgroup V) (sQ : I → V →ₗ[ℚ] ℚ) (s : I → L →+ ℤ)

/-- **Relative-Interior Lattice Point for Any Finite Rational Cone (Height-Zero Included):**
Works uniformly for zero-dimensional cones (`K_Q = {0}`), cones with lineality, and
lower-dimensional spans without requiring a positive-height point. -/
theorem exists_relint_cone_lattice_point
    (hs : ∀ i, ExtendsInt L (sQ i) (s i))
    (hcompat : LatticeCompat L (RatCone sQ)) :
    ∃ v : L, feasible s v ∧
      ∀ i : I, (∃ w ∈ RatCone sQ, 0 < sQ i w) → 0 < s i v := by
  classical
  have hpick : ∀ i : I, ∃ u : L, feasible s u ∧ ((∃ w ∈ RatCone sQ, 0 < sQ i w) → 0 < s i u) := by
    intro i
    by_cases hex : ∃ w ∈ RatCone sQ, 0 < sQ i w
    · obtain ⟨w, hwC, hwi⟩ := hex
      obtain ⟨m, hmpos, hmL⟩ := hcompat w hwC
      let u : L := ⟨(m : ℚ) • w, hmL⟩
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hmpos
      have hu_feas : feasible s u := by
        rw [feasible_iff_mem_ratCone L sQ s hs]
        intro j
        change 0 ≤ sQ j ((m : ℚ) • w)
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg hmQ.le (hwC j)
      have hui : 0 < s i u := by
        have hq : (0 : ℚ) < (s i u : ℚ) := by
          rw [← hs i u]
          change 0 < sQ i ((m : ℚ) • w)
          rw [map_smul, smul_eq_mul]
          exact mul_pos hmQ hwi
        exact_mod_cast hq
      exact ⟨u, hu_feas, fun _ => hui⟩
    · exact ⟨0, fun j => by simp, fun h => (hex h).elim⟩
  choose f hf_feas hf_pos using hpick
  let v : L := ∑ i : I, f i
  have hsum_feas : ∀ T : Finset I, feasible s (∑ i ∈ T, f i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro j; simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact Slack.add (hf_feas a) ih
  refine ⟨v, hsum_feas Finset.univ, ?_⟩
  intro i hex
  have hi_pos : 0 < s i (f i) := hf_pos i hex
  have hsplit : ∑ j : I, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have herase_feas : feasible s (∑ j ∈ Finset.univ.erase i, f j) := hsum_feas _
  change 0 < s i (∑ j : I, f j)
  rw [hsplit, map_add]
  have h2 : 0 ≤ s i (∑ j ∈ Finset.univ.erase i, f j) := herase_feas i
  omega

omit [Fintype I] in
/-- **Modular Additive-Inverse Closure of a Cone's Residue Image:**
For any `m ≥ 1` and any `z ∈ K`, `(m - 1) • z ∈ K` represents `-z (mod m)` inside `im_m(K)`
via repeated addition alone, without assuming `K` is closed under subtraction. -/
theorem residue_image_closed_neg_mod
    {E : Type} [AddCommGroup E] (s : I → E →+ ℤ)
    (m : ℕ) (hm : 0 < m) (z : E) (hz : feasible s z) :
    feasible s ((m - 1) • z) ∧ z + (m - 1) • z = (m : ℤ) • z := by
  refine ⟨Active.times s z hz (m - 1), ?_⟩
  have h1 : z + (m - 1) • z = (1 + (m - 1)) • z := by
    rw [add_nsmul, one_nsmul]
  rw [h1, show 1 + (m - 1) = m by omega, natCast_zsmul]

/-- **Modular Residue Image = Span-Lattice Residue Image (`im_m(K) = im_m(L_0 ∩ span_ℚ K_Q)`):**
For any finite rational homogeneous cone `K_Q = RatCone sQ`, compatible lattice `L`, modulus `m > 0`,
and ambient residue target `x : L`, the residue of `x` modulo `m L` is attained by a cone lattice
point `z ∈ K_Q ∩ L` if and only if it is attained by a span-lattice point `x' ∈ L ∩ span_ℚ K_Q`.
Proof translates `x'` by `(m * N) • v` for a relative-interior lattice point `v ∈ K_Q ∩ L`,
preserving the residue modulo `m L` identically. -/
theorem modular_residue_image_eq_span_lattice
    (hs : ∀ i, ExtendsInt L (sQ i) (s i))
    (hcompat : LatticeCompat L (RatCone sQ))
    (m : ℕ) (hm : 0 < m) (x : L) :
    (∃ z : L, feasible s z ∧ ∃ y : L, z - x = (m : ℤ) • y) ↔
    (∃ x' : L, (x' : V) ∈ Submodule.span ℚ (RatCone sQ) ∧ ∃ y : L, x' - x = (m : ℤ) • y) := by
  constructor
  · rintro ⟨z, hz, y, hcong⟩
    have hzC : (z : V) ∈ RatCone sQ := (feasible_iff_mem_ratCone L sQ s hs z).mp hz
    exact ⟨z, Submodule.subset_span hzC, y, hcong⟩
  · rintro ⟨x', hx'span, y, hcong⟩
    obtain ⟨v, hv_feas, hv_relint⟩ := exists_relint_cone_lattice_point L sQ s hs hcompat
    let N : ℕ := Finset.univ.sup fun i => (s i x').natAbs
    let z : L := x' + (m * N) • v
    have hz_feas : feasible s z := by
      intro i
      change 0 ≤ s i (x' + (m * N) • v)
      rw [map_add, map_nsmul, nsmul_eq_mul]
      by_cases hex : ∃ w ∈ RatCone sQ, 0 < sQ i w
      · have hvi : 1 ≤ s i v := hv_relint i hex
        have hNle : (s i x').natAbs ≤ N := Finset.le_sup (f := fun j => (s j x').natAbs) (Finset.mem_univ i)
        have hN_ge : -(s i x') ≤ (N : ℤ) := by
          have : -(s i x') ≤ ((s i x').natAbs : ℤ) := neg_le.mpr (by omega)
          omega
        have hmN : (N : ℤ) ≤ ((m * N : ℕ) : ℤ) := by
          push_cast
          nlinarith
        have hmul : ((m * N : ℕ) : ℤ) ≤ ((m * N : ℕ) : ℤ) * s i v := by
          nlinarith
        linarith
      · have hzeroQ : ∀ w ∈ RatCone sQ, sQ i w = 0 := by
          intro w hw
          have hnn : 0 ≤ sQ i w := hw i
          have hle : ¬ 0 < sQ i w := fun hpos => hex ⟨w, hw, hpos⟩
          linarith
        have hxq : sQ i (x' : V) = 0 := by
          refine Submodule.span_induction (p := fun u _ => sQ i u = 0) ?_ ?_ ?_ ?_ hx'span
          · intro w hw; exact hzeroQ w hw
          · exact map_zero _
          · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
          · intro c a _ ha; rw [map_smul, ha, smul_zero]
        have hx0 : s i x' = 0 := by
          rw [hs i x'] at hxq
          exact_mod_cast hxq
        have hv0 : 0 ≤ s i v := hv_feas i
        rw [hx0, zero_add]
        exact mul_nonneg (Nat.cast_nonneg _) hv0
    refine ⟨z, hz_feas, y + (N : ℤ) • v, ?_⟩
    have hzx' : z - x = (x' - x) + (m * N) • v := by
      dsimp [z]; abel
    rw [hzx', hcong, smul_add, ← natCast_zsmul, Nat.cast_mul, mul_smul]

end ModularResidueImage

/-! ## Section 3: Soundness of Verified Universal Coordinate-Identification (Union-Find) Quotienting -/

section UnionFindQuotientSoundness

/-- **Verified Universal Coordinate-Identification Quotienting Soundness:**
If `eqs : J → E →+ ℤ` are verified universal linear equalities (such as the 37,676 independent
`C_3` Union-Find coordinate identifications extracted from the 144,042 cross-word links on `F7`),
holding on every feasible point (`∀ j x, feasible s x → eqs j x = 0`), then:
1. Every feasible point lies in the quotient subgroup `Q = {x | ∀ j, eqs j x = 0}`,
2. For any feasible reference `R`, every repaired direction (`∃ n, n • R + z ∈ feasible s`)
   lies in `Q`, and
3. The canonical inclusion `Q ↪ E` gives an exact bijection on feasible solutions (reversible
   decoding with zero spurious torsion). -/
theorem uf_identification_quotient_lifting_sound
    {I J E : Type*} [AddCommGroup E]
    (s : I → E →+ ℤ) (eqs : J → E →+ ℤ)
    (hUniv : ∀ j (x : E), feasible s x → eqs j x = 0) :
    let Q : AddSubgroup E :=
      { carrier := {x | ∀ j, eqs j x = 0}
        zero_mem' := fun j => map_zero (eqs j)
        add_mem' := fun ha hb j => by rw [map_add, ha j, hb j, add_zero]
        neg_mem' := fun ha j => by rw [map_neg, ha j, neg_zero] }
    (∀ x : E, feasible s x → x ∈ Q) ∧
    (∀ (R z : E), feasible s R → (∃ n : ℕ, feasible s (n • R + z)) → z ∈ Q) ∧
    (∀ (x : E), feasible s x ↔ ∃ q : Q, (q : E) = x ∧ feasible (fun i => (s i).comp Q.subtype) q) := by
  intro Q
  have hmem : ∀ x : E, feasible s x → x ∈ Q := fun x hx j => hUniv j x hx
  refine ⟨hmem, ?_, ?_⟩
  · intro R z hR ⟨n, hrep⟩ j
    have h1 : eqs j R = 0 := hUniv j R hR
    have h2 : eqs j (n • R + z) = 0 := hUniv j (n • R + z) hrep
    rw [map_add, map_nsmul, h1, smul_zero, zero_add] at h2
    exact h2
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x, hmem x hx⟩, rfl, fun i => hx i⟩
    · rintro ⟨q, rfl, hq⟩ i
      exact hq i

end UnionFindQuotientSoundness

/-! ## Section 4: Bao et al. (`1505.07839` App. B Eq. B.5 / Thm 13) Arbitrary-`N` Odd Cyclic `I_{2k+1}` Exact Edge-Isometry -/

section BaoOddCyclicIsometry

/-- Cyclic shift by `+s` mod `N` on `Fin N`. -/
def cycShift {N : ℕ} (hN : 0 < N) (s : ℕ) (i : Fin N) : Fin N :=
  ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩

/-- Cyclic step `-1` mod `N` on `Fin N`. -/
def cycPrev {N : ℕ} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.1 + N - 1) % N, Nat.mod_lt _ hN⟩

lemma cycShift_zero {N : ℕ} (hN : 0 < N) (i : Fin N) : cycShift hN 0 i = i := by
  apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt i.2]

lemma cycShift_add {N : ℕ} (hN : 0 < N) (a b : ℕ) (i : Fin N) :
    cycShift hN a (cycShift hN b i) = cycShift hN (a + b) i := by
  apply Fin.ext; dsimp [cycShift]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

lemma cycPrev_cycShift_one {N : ℕ} (hN : 0 < N) (i : Fin N) :
    cycPrev hN (cycShift hN 1 i) = i := by
  apply Fin.ext; dsimp [cycPrev, cycShift]
  by_cases hi : i.1 + 1 < N
  · rw [Nat.mod_eq_of_lt hi]
    have : i.1 + 1 + N - 1 = i.1 + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  · have hi' : i.1 + 1 = N := by omega
    rw [hi', Nat.mod_self]
    have : 0 + N - 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt i.2]

lemma cycShift_one_cycPrev {N : ℕ} (hN : 0 < N) (i : Fin N) :
    cycShift hN 1 (cycPrev hN i) = i := by
  apply Fin.ext; dsimp [cycShift, cycPrev]
  by_cases hi : i.1 = 0
  · rw [hi]
    have h1 : (0 + N - 1) % N = N - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show N - 1 + 1 = N by omega, Nat.mod_self]
  · have h1 : (i.1 + N - 1) % N = i.1 - 1 := by
      have : i.1 + N - 1 = (i.1 - 1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]

/-- Distance (in `0..N`) from index `i` going forward to the next `true` bit of `x`,
bounded by fuel `fuel`. When `x` is nonzero and `fuel = N`, this is the exact cyclic run-length
of consecutive `false` bits starting at `i`. -/
def zeroRunLenAux {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) : ℕ → Fin N → ℕ
  | 0, _ => 0
  | fuel + 1, i => if x i then 0 else 1 + zeroRunLenAux hN x fuel (cycShift hN 1 i)

/-- Exact cyclic run-length of `false` bits starting at `i` (using fuel `N`). -/
def zeroRunLen {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (i : Fin N) : ℕ :=
  zeroRunLenAux hN x N i

lemma zeroRunLenAux_eq_zero_of_true {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (f : ℕ) (i : Fin N)
    (hx : x i = true) : zeroRunLenAux hN x (f + 1) i = 0 := by
  simp [zeroRunLenAux, hx]

/-- Exact characterization of `zeroRunLenAux`: if `x (i + r) = false` for all `r < L` and
`x (i + L) = true` with `L < fuel`, then `zeroRunLenAux hN x fuel i = L`. -/
lemma zeroRunLenAux_eq_of_run {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) :
    ∀ (L fuel : ℕ) (i : Fin N), L < fuel →
      (∀ r < L, x (cycShift hN r i) = false) →
      x (cycShift hN L i) = true →
      zeroRunLenAux hN x fuel i = L
  | 0, fuel + 1, i, _, _, htrue => by
      have h0 : x i = true := by simpa [cycShift_zero] using htrue
      simp [zeroRunLenAux, h0]
  | L + 1, fuel + 1, i, hlt, hfalse, htrue => by
      have h0 : x i = false := by simpa [cycShift_zero] using hfalse 0 (Nat.zero_lt_succ L)
      simp only [zeroRunLenAux, h0, Bool.false_eq_true, ↓reduceIte]
      have hrec : zeroRunLenAux hN x fuel (cycShift hN 1 i) = L := by
        apply zeroRunLenAux_eq_of_run hN x L fuel (cycShift hN 1 i) (by omega)
        · intro r hr
          rw [cycShift_add]
          exact hfalse (r + 1) (by omega)
        · rw [cycShift_add]
          exact htrue
      omega

/-- Exact run-length characterization for `zeroRunLen` when `L < N`. -/
lemma zeroRunLen_eq_of_run {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (L : ℕ) (i : Fin N)
    (hLN : L < N)
    (hfalse : ∀ r < L, x (cycShift hN r i) = false)
    (htrue : x (cycShift hN L i) = true) :
    zeroRunLen hN x i = L :=
  zeroRunLenAux_eq_of_run hN x L N i hLN hfalse htrue

/-- Bao et al. (Eq. B.5 / Lemma 12) map `g_k : {0, 1}^{2k+1} \ {0} → {0, 1}^{2k+1}`:
preserves `1`s, maps even cyclic `0`-blocks to all `1`s, and maps odd cyclic `0`-blocks to
`0 1 ... 1` (keeping ONLY the first `0` of an odd cyclic `0`-block as `0`). -/
def baoG {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (i : Fin N) : Bool :=
  !(x i == false && x (cycPrev hN i) == true && (zeroRunLen hN x i % 2 == 1))

lemma baoG_eq_false_iff {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (i : Fin N) :
    baoG hN x i = false ↔ (x i = false ∧ x (cycPrev hN i) = true ∧ zeroRunLen hN x i % 2 = 1) := by
  simp [baoG, and_assoc]

/-- `zeroRunLenAux` commutes with any cyclic shift `s`. -/
lemma zeroRunLenAux_shift {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) :
    ∀ (fuel : ℕ) (i : Fin N),
      zeroRunLenAux hN (fun j => x (cycShift hN s j)) fuel i =
        zeroRunLenAux hN x fuel (cycShift hN s i)
  | 0, _ => rfl
  | fuel + 1, i => by
      simp only [zeroRunLenAux]
      by_cases hx : x (cycShift hN s i) = true
      · simp [hx]
      · simp only [hx]
        have hstep : cycShift hN 1 (cycShift hN s i) = cycShift hN s (cycShift hN 1 i) := by
          rw [cycShift_add, cycShift_add, Nat.add_comm]
        rw [zeroRunLenAux_shift hN x s fuel (cycShift hN 1 i), hstep]

lemma cycPrev_shift {N : ℕ} (hN : 0 < N) (s : ℕ) (i : Fin N) :
    cycShift hN s (cycPrev hN i) = cycPrev hN (cycShift hN s i) := by
  apply Fin.ext; dsimp [cycShift, cycPrev]
  have h1 : (i.1 + N - 1) % N + s ≡ (i.1 + s) % N + N - 1 [MOD N] := by
    change (((i.1 + N - 1) % N + s) % N) = (((i.1 + s) % N + N - 1) % N)
    have hL : ((i.1 + N - 1) % N + s) % N = (i.1 + s + N - 1) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hR : ((i.1 + s) % N + N - 1) % N = (i.1 + s + N - 1) % N := by
      have hm : (i.1 + s) % N < N := Nat.mod_lt _ hN
      have hsub : (i.1 + s) % N + N - 1 = (i.1 + s) % N + (N - 1) := by omega
      rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hL, hR]
  exact h1

/-- `baoG` is equivariant under EVERY cyclic shift `s`. -/
theorem baoG_shift {N : ℕ} (hN : 0 < N) (x : Fin N → Bool) (s : ℕ) (i : Fin N) :
    baoG hN (fun j => x (cycShift hN s j)) i = baoG hN x (cycShift hN s i) := by
  unfold baoG zeroRunLen
  dsimp only
  rw [zeroRunLenAux_shift hN x s N i, cycPrev_shift hN s i]

/-- Hamming distance between two Boolean words on `Fin M`. -/
def hammingDist {M : ℕ} (x y : Fin M → Bool) : ℕ :=
  ∑ j : Fin M, if x j != y j then 1 else 0

lemma hammingDist_symm {M : ℕ} (x y : Fin M → Bool) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  refine Finset.sum_congr rfl fun j _ => ?_
  cases x j <;> cases y j <;> rfl

lemma hammingDist_triangle {M : ℕ} (x y z : Fin M → Bool) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  cases x j <;> cases y j <;> cases z j <;> decide

lemma hammingDist_self {M : ℕ} (x : Fin M → Bool) : hammingDist x x = 0 := by
  unfold hammingDist; simp

/-- **Key Strengthened Lemma 12 (Exact Edge-Isometry of `baoG` on Nonzero Words):**
Flipping a single `false` bit `b` to `true` in a nonzero word `x : Fin N → Bool` changes
`baoG hN x` at **EXACTLY ONE** coordinate (not merely `≤ 1`!):
either at the start `a` of `b`'s maximal `0`-block, or at `b + 1` (the start of the right sub-block). -/
theorem baoG_flip_false_to_true_exact_one {N : ℕ} (hN : 0 < N)
    (x : Fin N → Bool) (hx_nz : ∃ p : Fin N, x p = true)
    (b : Fin N) (hxb : x b = false) :
    hammingDist (baoG hN x) (baoG hN (Phase54ArbitraryN.flipBit x b)) = 1 := by
  let x' := Phase54ArbitraryN.flipBit x b
  have hx'b : x' b = true := by simp [x', Phase54ArbitraryN.flipBit, hxb]
  have hx'_ne : ∀ j, j ≠ b → x' j = x j := fun j hj => by simp [x', Phase54ArbitraryN.flipBit, hj]
  -- Find minimal backward distance `r < N` to a `true` bit (`x (b - r - 1) = true`, `x (b - 1), ..., x (b - r) = false`),
  -- and minimal forward distance `s < N` to a `true` bit (`x (b + 1), ..., x (b + s) = false`, `x (b + s + 1) = true`).
  -- Since `x p = true`, there exists `k_back < N` with `x (b - (k_back + 1)) = true` and `k_fwd < N` with `x (b + k_fwd + 1) = true`.
  obtain ⟨p, hxp⟩ := hx_nz
  have hpb : p ≠ b := fun h => by subst h; rw [hxb] at hxp; exact Bool.false_ne_true hxp
  -- Existence of `r` (number of `false` bits immediately before `b`, so `a = b - r`, `x (a - 1) = true`):
  have hex_back : ∃ k : ℕ, k < N ∧ x (cycShift hN (N - 1 - k) b) = true := by
    let d := (b.1 + N - p.1) % N
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hpeq : p = b := by
        apply Fin.ext
        by_cases hpb_le : p.1 ≤ b.1
        · have : (b.1 + N - p.1) % N = b.1 - p.1 := by
            have h1 : b.1 + N - p.1 = (b.1 - p.1) + N := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (b.1 + N - p.1) % N = b.1 + N - p.1 := Nat.mod_eq_of_lt (by omega)
          omega
      exact hpb hpeq
    have hd_lt : d < N := Nat.mod_lt _ hN
    refine ⟨d - 1, by omega, ?_⟩
    have hshift : cycShift hN (N - 1 - (d - 1)) b = p := by
      apply Fin.ext; dsimp [cycShift]
      have h1 : N - 1 - (d - 1) = N - d := by omega
      rw [h1]
      by_cases hpb_le : p.1 ≤ b.1
      · have hd_eq : d = b.1 - p.1 := by
          have h2 : b.1 + N - p.1 = (b.1 - p.1) + N := by omega
          dsimp [d]; rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have : b.1 + (N - d) = p.1 + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
      · have hd_eq : d = b.1 + N - p.1 := by dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
        have : b.1 + (N - d) = p.1 := by omega
        rw [this, Nat.mod_eq_of_lt p.2]
    rw [hshift]; exact hxp
  -- Take least `r` such that `x (cycShift (N - 1 - r) b) = true`
  classical
  have hfind_back : ∃ k, x (cycShift hN (N - 1 - k) b) = true :=
    let ⟨k, _, hk⟩ := hex_back; ⟨k, hk⟩
  let r := Nat.find hfind_back
  have hr_spec : x (cycShift hN (N - 1 - r) b) = true := Nat.find_spec hfind_back
  have hr_lt : r < N := by
    obtain ⟨k, hkN, hk⟩ := hex_back
    exact lt_of_le_of_lt (Nat.find_min' hfind_back hk) hkN
  have hr_min : ∀ t < r, x (cycShift hN (N - 1 - t) b) = false := by
    intro t ht
    have hnt : ¬ (x (cycShift hN (N - 1 - t) b) = true) := Nat.find_min hfind_back ht
    cases hx : x (cycShift hN (N - 1 - t) b)
    · rfl
    · exact (hnt hx).elim
  -- Define block start `a = cycShift (N - r) b` (so `cycShift r a = b`, `cycPrev a = cycShift (N - 1 - r) b`)
  let a : Fin N := cycShift hN (N - r) b
  have ha_prev : cycPrev hN a = cycShift hN (N - 1 - r) b := by
    apply Fin.ext; dsimp [a, cycPrev, cycShift]
    have h1 : (b.1 + (N - r)) % N + N - 1 = (b.1 + (N - r)) % N + (N - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : b.1 + (N - r) + (N - 1) = (b.1 + (N - 1 - r)) + N := by omega
    rw [h2, Nat.add_mod_right]
  have hx_aprev : x (cycPrev hN a) = true := by rw [ha_prev]; exact hr_spec
  have hshift_a_r : cycShift hN r a = b := by
    apply Fin.ext; dsimp [a, cycShift]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : b.1 + (N - r) + r = b.1 + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  -- Every `t < r` satisfies `x (cycShift t a) = false`
  have hleft_false : ∀ t < r, x (cycShift hN t a) = false := by
    intro t ht
    have hrel : cycShift hN t a = cycShift hN (N - 1 - (r - 1 - t)) b := by
      apply Fin.ext; dsimp [a, cycShift]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hrel]
    exact hr_min (r - 1 - t) (by omega)
  -- Now find minimal forward `s` such that `x (cycShift (s + 1) b) = true`
  have hex_fwd : ∃ k : ℕ, k < N ∧ x (cycShift hN (k + 1) b) = true := by
    let d := (p.1 + N - b.1) % N
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hpeq : p = b := by
        apply Fin.ext
        by_cases hbp : b.1 ≤ p.1
        · have : (p.1 + N - b.1) % N = p.1 - b.1 := by
            have h1 : p.1 + N - b.1 = (p.1 - b.1) + N := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (p.1 + N - b.1) % N = p.1 + N - b.1 := Nat.mod_eq_of_lt (by omega)
          omega
      exact hpb hpeq
    have hd_lt : d < N := Nat.mod_lt _ hN
    refine ⟨d - 1, by omega, ?_⟩
    have hshift : cycShift hN (d - 1 + 1) b = p := by
      apply Fin.ext; dsimp [cycShift]
      have h1 : d - 1 + 1 = d := by omega
      rw [h1]
      by_cases hbp : b.1 ≤ p.1
      · have hd_eq : d = p.1 - b.1 := by
          have h2 : p.1 + N - b.1 = (p.1 - b.1) + N := by omega
          dsimp [d]; rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have : b.1 + d = p.1 := by omega
        rw [this, Nat.mod_eq_of_lt p.2]
      · have hd_eq : d = p.1 + N - b.1 := by dsimp [d]; exact Nat.mod_eq_of_lt (by omega)
        have : b.1 + d = p.1 + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]
    rw [hshift]; exact hxp
  have hfind_fwd : ∃ k, x (cycShift hN (k + 1) b) = true :=
    let ⟨k, _, hk⟩ := hex_fwd; ⟨k, hk⟩
  let s := Nat.find hfind_fwd
  have hs_spec : x (cycShift hN (s + 1) b) = true := Nat.find_spec hfind_fwd
  have hs_min : ∀ t < s, x (cycShift hN (t + 1) b) = false := by
    intro t ht
    have hnt : ¬ (x (cycShift hN (t + 1) b) = true) := Nat.find_min hfind_fwd ht
    cases hx : x (cycShift hN (t + 1) b)
    · rfl
    · exact (hnt hx).elim
  -- Total block length `L = r + s + 1 < N` (since `cycPrev a` is `true` and all `r + s + 1` elements `a..b+s` are `false`)
  let L := r + s + 1
  have hLdef : L = r + s + 1 := rfl
  have hblock_false : ∀ t < L, x (cycShift hN t a) = false := by
    intro t ht
    by_cases htr : t < r
    · exact hleft_false t htr
    · by_cases hteq : t = r
      · rw [hteq, hshift_a_r]; exact hxb
      · have hrel : cycShift hN t a = cycShift hN ((t - r - 1) + 1) b := by
          rw [← hshift_a_r, cycShift_add hN ((t - r - 1) + 1) r a]
          exact congrArg (fun k => cycShift hN k a) (by omega)
        rw [hrel]; exact hs_min (t - r - 1) (by omega)
  have hL_lt_N : L < N := by
    by_contra hge
    have hN_le_L : N ≤ L := by omega
    have h1 : cycShift hN (N - 1) a = cycPrev hN a := by
      apply Fin.ext; dsimp [cycShift, cycPrev]; congr 1; omega
    have hfalse_prev : x (cycPrev hN a) = false := by
      rw [← h1]; exact hblock_false (N - 1) (by omega)
    rw [hx_aprev] at hfalse_prev
    exact Bool.false_ne_true.symm hfalse_prev
  have hblock_end : x (cycShift hN L a) = true := by
    have hrel : cycShift hN L a = cycShift hN (s + 1) b := by
      rw [← hshift_a_r, cycShift_add hN (s + 1) r a]
      exact congrArg (fun k => cycShift hN k a) (by omega)
    rw [hrel]; exact hs_spec
  -- Helper: distinct offsets `< N` from `a` give distinct `Fin N` elements
  have hshift_inj : ∀ u v : ℕ, u < N → v < N → cycShift hN u a = cycShift hN v a → u = v := by
    intro u v hu hv heq
    have hval := congrArg Fin.val heq
    dsimp [cycShift] at hval
    have hmod_ge : ∀ z : ℕ, N ≤ z → z < 2 * N → z % N = z - N := by
      intro z hz1 hz2
      calc z % N = ((z - N) + N) % N := by congr 1; omega
        _ = (z - N) % N := Nat.add_mod_right _ _
        _ = z - N := Nat.mod_eq_of_lt (by omega)
    by_cases ha1 : a.1 + u < N <;> by_cases ha2 : a.1 + v < N
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hval; omega
    · rw [Nat.mod_eq_of_lt ha1, hmod_ge (a.1 + v) (by omega) (by omega)] at hval; omega
    · rw [hmod_ge (a.1 + u) (by omega) (by omega), Nat.mod_eq_of_lt ha2] at hval; omega
    · rw [hmod_ge (a.1 + u) (by omega) (by omega), hmod_ge (a.1 + v) (by omega) (by omega)] at hval; omega
  -- Helper: any `j` with `x j = false` and `x (cycPrev j) = true` and `j ≠ a` has its entire `0`-block
  -- disjoint from `b`, so `baoG hN x' j = baoG hN x j`!
  let b1 : Fin N := cycShift hN 1 b
  have hagree_other : ∀ j : Fin N, j ≠ a → j ≠ b1 → baoG hN x j = baoG hN x' j := by
    intro j hja hjb1
    by_cases hjb : j = b
    · rw [hjb]
      -- `x b = false`, `x' b = true`. Also `b ≠ a` means `r > 0`, so `cycPrev b` is inside the `0`-block -> `x (cycPrev b) = false`!
      have hr_pos : 0 < r := by
        by_contra hr0
        have hr0' : r = 0 := by omega
        have : a = b := by rw [← hshift_a_r, hr0', cycShift_zero]
        exact hja (hjb.trans this.symm)
      have hprev_b : x (cycPrev hN b) = false := by
        have hrel : cycPrev hN b = cycShift hN (r - 1) a := by
          rw [← hshift_a_r]
          have : cycShift hN r a = cycShift hN 1 (cycShift hN (r - 1) a) := by
            rw [cycShift_add hN 1 (r - 1) a]; exact congrArg (fun k => cycShift hN k a) (by omega)
          rw [this, cycPrev_cycShift_one]
        rw [hrel]; exact hleft_false (r - 1) (by omega)
      simp [baoG, hxb, hprev_b, hx'b]
    · -- `j ≠ b`, `j ≠ a`, `j ≠ b + 1`: `x' j = x j` AND `x' (cycPrev j) = x (cycPrev j)`!
      have hprev_ne : cycPrev hN j ≠ b := by
        intro heq
        apply hjb1
        calc j = cycShift hN 1 (cycPrev hN j) := (cycShift_one_cycPrev hN j).symm
          _ = cycShift hN 1 b := by rw [heq]
      have hxj : x' j = x j := hx'_ne j hjb
      have hxjp : x' (cycPrev hN j) = x (cycPrev hN j) := hx'_ne (cycPrev hN j) hprev_ne
      by_cases hstart : x j = false ∧ x (cycPrev hN j) = true
      · -- `j` is the start of some OTHER `0`-block of `x` (disjoint from `b`!).
        -- Its run length `M` hits a `true` bit BEFORE reaching `b` (because `cycPrev a` is `true` right before `a`,
        -- and `b` is inside `[a, a+L)`!). Thus `x` and `x'` agree on all steps `0..M` from `j`!
        have hex_j : ∃ k < N, x (cycShift hN k j) = true := by
          -- `cycPrev a` is `true`
          let k0 := ((cycPrev hN a).1 + N - j.1) % N
          refine ⟨k0, Nat.mod_lt _ hN, ?_⟩
          have hsh : cycShift hN k0 j = cycPrev hN a := by
            apply Fin.ext; dsimp [cycShift, k0]
            set c := cycPrev hN a
            by_cases hjc : j.1 ≤ c.1
            · have hk : (c.1 + N - j.1) % N = c.1 - j.1 := by
                have : c.1 + N - j.1 = (c.1 - j.1) + N := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hk]; have : j.1 + (c.1 - j.1) = c.1 := by omega
              rw [this, Nat.mod_eq_of_lt c.2]
            · have hk : (c.1 + N - j.1) % N = c.1 + N - j.1 := Nat.mod_eq_of_lt (by omega)
              rw [hk]; have : j.1 + (c.1 + N - j.1) = c.1 + N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
          rw [hsh]; exact hx_aprev
        have hfind_j : ∃ k, x (cycShift hN k j) = true :=
          let ⟨k, _, hk⟩ := hex_j; ⟨k, hk⟩
        let M := Nat.find hfind_j
        have hM_lt : M < N := by
          obtain ⟨k, hkN, hk⟩ := hex_j
          exact lt_of_le_of_lt (Nat.find_min' hfind_j hk) hkN
        have hM_true : x (cycShift hN M j) = true := Nat.find_spec hfind_j
        have hM_false : ∀ t < M, x (cycShift hN t j) = false := by
          intro t ht
          have hnt : ¬ (x (cycShift hN t j) = true) := Nat.find_min hfind_j ht
          cases hxt : x (cycShift hN t j)
          · rfl
          · exact (hnt hxt).elim
        -- Check `cycShift t j ≠ b` for all `t ≤ M`:
        have hno_b : ∀ t ≤ M, cycShift hN t j ≠ b := by
          intro t ht heq
          by_cases htM : t = M
          · subst htM; rw [heq, hxb] at hM_true; exact Bool.false_ne_true hM_true
          · have ht_lt : t < M := lt_of_le_of_ne ht htM
            -- `cycShift t j = b = cycShift r a` with `t < M`. Walk backward from `b` to `a` (`r` steps):
            -- If `t ≤ r`: `j = cycShift (r - t) a`. If `t = r`, `j = a` (contradicting `hja`);
            -- if `t < r`, then `cycPrev j = cycShift (r - t - 1) a` has `x = false` (contradicting `hstart.2`!).
            -- If `r < t`: `cycShift (t - r - 1) j = cycPrev a` has `x = true` (contradicting `hM_false`!).
            by_cases htr : t ≤ r
            · by_cases hteq : t = r
              · apply hja
                have h1 : cycShift hN t j = cycShift hN t a := by rw [heq, hteq, hshift_a_r]
                have h2 : cycShift hN (N - t % N) (cycShift hN t j) = cycShift hN (N - t % N) (cycShift hN t a) :=
                  congrArg (cycShift hN (N - t % N)) h1
                have hcancel : ∀ u : Fin N, cycShift hN (N - t % N) (cycShift hN t u) = u := by
                  intro u; apply Fin.ext; dsimp [cycShift]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have htm : t = t % N + N * (t / N) := (Nat.mod_add_div t N).symm
                  have : (u.1 + t + (N - t % N)) % N = (u.1 + N * (t / N + 1)) % N := by
                    congr 1; have := Nat.mod_lt t hN; rw [Nat.mul_add_one]; omega
                  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.2]
                rw [hcancel j, hcancel a] at h2; exact h2
              · have htr_lt : t < r := lt_of_le_of_ne htr hteq
                have hj_prev : cycPrev hN j = cycShift hN (r - t - 1) a := by
                  have h1 : cycShift hN (t + 1) (cycPrev hN j) = cycShift hN (t + 1) (cycShift hN (r - t - 1) a) := by
                    rw [show t + 1 = t + 1 from rfl, ← cycShift_add, cycShift_one_cycPrev, heq,
                        cycShift_add, show t + 1 + (r - t - 1) = r by omega, hshift_a_r]
                  have hcancel : ∀ u : Fin N, cycShift hN (N - (t + 1) % N) (cycShift hN (t + 1) u) = u := by
                    intro u; apply Fin.ext; dsimp [cycShift]
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    have htm := (Nat.mod_add_div (t + 1) N).symm
                    have : (u.1 + (t + 1) + (N - (t + 1) % N)) % N = (u.1 + N * ((t + 1) / N + 1)) % N := by
                      congr 1; have := Nat.mod_lt (t + 1) hN; rw [Nat.mul_add_one]; omega
                    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.2]
                  have h2 := congrArg (cycShift hN (N - (t + 1) % N)) h1
                  rwa [hcancel, hcancel] at h2
                have hf := hleft_false (r - t - 1) (by omega)
                rw [← hj_prev, hstart.2] at hf
                exact Bool.false_ne_true.symm hf
            · have hrt : r < t := by omega
              have hpa : cycShift hN (t - r - 1) j = cycPrev hN a := by
                have h1 : cycShift hN (r + 1) (cycShift hN (t - r - 1) j) = cycShift hN (r + 1) (cycPrev hN a) := by
                  rw [cycShift_add, show r + 1 + (t - r - 1) = t by omega, heq,
                      ← cycShift_add, cycShift_one_cycPrev, hshift_a_r]
                have hcancel : ∀ u : Fin N, cycShift hN (N - (r + 1) % N) (cycShift hN (r + 1) u) = u := by
                  intro u; apply Fin.ext; dsimp [cycShift]
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  have hrm := (Nat.mod_add_div (r + 1) N).symm
                  have : (u.1 + (r + 1) + (N - (r + 1) % N)) % N = (u.1 + N * ((r + 1) / N + 1)) % N := by
                    congr 1; have := Nat.mod_lt (r + 1) hN; rw [Nat.mul_add_one]; omega
                  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.2]
                have h2 := congrArg (cycShift hN (N - (r + 1) % N)) h1
                rwa [hcancel, hcancel] at h2
              have hf := hM_false (t - r - 1) (by omega)
              rw [hpa, hx_aprev] at hf
              exact Bool.false_ne_true.symm hf
        have hlen_x : zeroRunLen hN x j = M := zeroRunLen_eq_of_run hN x M j hM_lt hM_false hM_true
        have hlen_x' : zeroRunLen hN x' j = M :=
          zeroRunLen_eq_of_run hN x' M j hM_lt
            (fun t ht => by rw [hx'_ne _ (hno_b t (le_of_lt ht))]; exact hM_false t ht)
            (by rw [hx'_ne _ (hno_b M le_rfl)]; exact hM_true)
        unfold baoG
        rw [hxj, hxjp, hlen_x, hlen_x']
      · unfold baoG
        rw [hxj, hxjp]
        by_cases h1 : x j = false
        · have h2 : x (cycPrev hN j) = false := by
            cases hp : x (cycPrev hN j)
            · rfl
            · exact (hstart ⟨h1, hp⟩).elim
          simp [h1, h2]
        · have h1' : x j = true := by cases hx : x j <;> simp_all
          simp [h1']
  -- Now evaluate `baoG` at the ONLY two candidate coordinates `a` and `b1 = cycShift 1 b`!
  -- First, `zeroRunLen hN x a = L` and `x a = false`, `x (cycPrev a) = true`:
  have hlen_xa : zeroRunLen hN x a = L := zeroRunLen_eq_of_run hN x L a hL_lt_N hblock_false hblock_end
  have hxa : x a = false := by simpa [cycShift_zero] using hblock_false 0 (by omega)
  have hga_x : baoG hN x a = decide (L % 2 = 0) := by
    unfold baoG; rw [hxa, hx_aprev, hlen_xa]
    rcases Nat.mod_two_eq_zero_or_one L with h0 | h1
    · simp [h0]
    · simp [h1]
  -- Evaluate `baoG hN x' a`:
  have hga_x' : baoG hN x' a = decide (r % 2 = 0) := by
    by_cases hr0 : r = 0
    · have hab : a = b := by rw [← hshift_a_r, hr0, cycShift_zero]
      rw [hab]
      simp [baoG, hx'b, hr0]
    · have hr_pos : 0 < r := by omega
      have ha_ne_b : a ≠ b := by
        intro heq
        have : 0 = r := hshift_inj 0 r hN hr_lt (by rw [cycShift_zero, hshift_a_r, heq])
        omega
      have hprev_ne_b : cycPrev hN a ≠ b := by
        intro heq; rw [heq, hxb] at hx_aprev; exact Bool.false_ne_true hx_aprev
      have hx'a : x' a = false := by rw [hx'_ne a ha_ne_b]; exact hxa
      have hx'ap : x' (cycPrev hN a) = true := by rw [hx'_ne _ hprev_ne_b]; exact hx_aprev
      have hlen_x'a : zeroRunLen hN x' a = r := by
        apply zeroRunLen_eq_of_run hN x' r a hr_lt
        · intro t ht
          have hne : cycShift hN t a ≠ b := by
            intro heq; have := hshift_inj t r (by omega) hr_lt (by rw [heq, hshift_a_r]); omega
          rw [hx'_ne _ hne]; exact hleft_false t ht
        · rw [hshift_a_r]; exact hx'b
      unfold baoG; rw [hx'a, hx'ap, hlen_x'a]
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · simp [h0]
      · simp [h1]
  -- Notice `b1 ≠ a` always! (Because `b1 = cycShift (r + 1) a`, `0 < r + 1 ≤ L < N`!)
  have hb1_ne_a : b1 ≠ a := by
    intro heq
    have hrel : b1 = cycShift hN (r + 1) a := by
      dsimp [b1]; rw [← hshift_a_r, cycShift_add]; exact congrArg (fun k => cycShift hN k a) (by omega)
    rw [hrel] at heq
    have : r + 1 = 0 := hshift_inj (r + 1) 0 (by omega) hN (by rw [heq, cycShift_zero])
    omega
  -- Evaluate `baoG hN x b1`: since `cycPrev b1 = b` and `x b = false`, ALWAYS `baoG hN x b1 = true`!
  have hgb1_x : baoG hN x b1 = true := by
    unfold baoG; rw [cycPrev_cycShift_one, hxb]; simp
  -- Evaluate `baoG hN x' b1`:
  have hgb1_x' : baoG hN x' b1 = decide (s % 2 = 0) := by
    by_cases hs0 : s = 0
    · have hxb1 : x b1 = true := by simpa [b1, hs0] using hs_spec
      have hb1_ne_b : b1 ≠ b := by
        intro heq; rw [heq, hxb] at hxb1; exact Bool.false_ne_true hxb1
      have hx'b1 : x' b1 = true := by rw [hx'_ne b1 hb1_ne_b]; exact hxb1
      simp [baoG, hx'b1, hs0]
    · have hs_pos : 0 < s := by omega
      have hb1_ne_b : b1 ≠ b := by
        intro heq
        have h1 : cycShift hN (r + 1) a = cycShift hN r a := by
          rw [hshift_a_r, ← heq]; dsimp [b1]; rw [← hshift_a_r, cycShift_add hN 1 r a]
          exact congrArg (fun k => cycShift hN k a) (by omega)
        have := hshift_inj (r + 1) r (by omega) hr_lt h1
        omega
      have hx'b1 : x' b1 = false := by
        rw [hx'_ne b1 hb1_ne_b]
        exact hs_min 0 hs_pos
      have hx'b1p : x' (cycPrev hN b1) = true := by rw [cycPrev_cycShift_one]; exact hx'b
      have hlen_x'b1 : zeroRunLen hN x' b1 = s := by
        apply zeroRunLen_eq_of_run hN x' s b1 (by omega)
        · intro t ht
          have hsh : cycShift hN t b1 = cycShift hN (t + 1) b := by
            dsimp [b1]; rw [cycShift_add]
          have hne : cycShift hN t b1 ≠ b := by
            intro heq
            have h1 : cycShift hN (r + t + 1) a = cycShift hN r a := by
              rw [hshift_a_r, ← heq, hsh, ← hshift_a_r, cycShift_add hN (t + 1) r a]
              exact congrArg (fun k => cycShift hN k a) (by omega)
            have := hshift_inj (r + t + 1) r (by omega) hr_lt h1
            omega
          rw [hx'_ne _ hne, hsh]; exact hs_min t ht
        · have hsh : cycShift hN s b1 = cycShift hN (s + 1) b := by
            dsimp [b1]; rw [cycShift_add]
          have hne : cycShift hN s b1 ≠ b := by
            intro heq; rw [hsh] at heq; rw [heq, hxb] at hs_spec; exact Bool.false_ne_true hs_spec
          rw [hx'_ne _ hne, hsh]; exact hs_spec
      unfold baoG; rw [hx'b1, hx'b1p, hlen_x'b1]
      rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
      · simp [h0]
      · simp [h1]
  -- Sum over `Fin N` splits into `a`, `b1`, and `other` (where all other terms are `0`!):
  unfold hammingDist
  have hsum :
      (∑ j : Fin N, if baoG hN x j != baoG hN x' j then 1 else 0) =
      (if baoG hN x a != baoG hN x' a then 1 else 0) +
      (if baoG hN x b1 != baoG hN x' b1 then 1 else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hb1_mem : b1 ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hb1_ne_a, Finset.mem_univ b1⟩
    rw [← Finset.add_sum_erase _ _ hb1_mem]
    have hrest : ∑ j ∈ (Finset.univ.erase a).erase b1, (if baoG hN x j != baoG hN x' j then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjb1 : j ≠ b1 := (Finset.mem_erase.mp hj).1
      have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [hagree_other j hja hjb1]; simp
    omega
  rw [hsum, hga_x, hga_x', hgb1_x, hgb1_x']
  have hLdef : L = r + s + 1 := rfl
  rcases Nat.even_or_odd r with ⟨kr, hkr⟩ | ⟨kr, hkr⟩ <;>
  rcases Nat.even_or_odd s with ⟨ks, hks⟩ | ⟨ks, hks⟩
  · have h1 : L % 2 = 1 := by omega
    have h2 : r % 2 = 0 := by omega
    have h3 : s % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h1 : L % 2 = 0 := by omega
    have h2 : r % 2 = 0 := by omega
    have h3 : s % 2 = 1 := by omega
    simp [h1, h2, h3]
  · have h1 : L % 2 = 0 := by omega
    have h2 : r % 2 = 1 := by omega
    have h3 : s % 2 = 0 := by omega
    simp [h1, h2, h3]
  · have h1 : L % 2 = 1 := by omega
    have h2 : r % 2 = 1 := by omega
    have h3 : s % 2 = 1 := by omega
    simp [h1, h2, h3]

/-- Bao et al. permutation `π_k` (Eq. B.5): `(π_k v)_i = v_{(2 i) % (2k+1)}`. -/
def baoPi (k : ℕ) (v : Fin (2 * k + 1) → Bool) : Fin (2 * k + 1) → Bool :=
  fun i => v ⟨(2 * i.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

/-- Inverse permutation `π_k⁻¹`: `(π_k⁻¹ x)_i = x_{((k+1) * i) % (2k+1)}`. -/
def baoPiInv (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Fin (2 * k + 1) → Bool :=
  fun i => x ⟨((k + 1) * i.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩

lemma baoPi_idx_inv (k : ℕ) (i : Fin (2 * k + 1)) :
    ((k + 1) * ((2 * i.1) % (2 * k + 1))) % (2 * k + 1) = i.1 := by
  have hi : i.1 < 2 * k + 1 := i.2
  calc ((k + 1) * ((2 * i.1) % (2 * k + 1))) % (2 * k + 1)
      = ((k + 1) * (2 * i.1)) % (2 * k + 1) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (i.1 + (2 * k + 1) * i.1) % (2 * k + 1) := by congr 1; ring
    _ = i.1 % (2 * k + 1) := Nat.add_mul_mod_self_left _ _ _
    _ = i.1 := Nat.mod_eq_of_lt hi

lemma baoPiInv_idx_inv (k : ℕ) (i : Fin (2 * k + 1)) :
    (2 * (((k + 1) * i.1) % (2 * k + 1))) % (2 * k + 1) = i.1 := by
  have hi : i.1 < 2 * k + 1 := i.2
  calc (2 * (((k + 1) * i.1) % (2 * k + 1))) % (2 * k + 1)
      = (2 * ((k + 1) * i.1)) % (2 * k + 1) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (i.1 + (2 * k + 1) * i.1) % (2 * k + 1) := by congr 1; ring
    _ = i.1 % (2 * k + 1) := Nat.add_mul_mod_self_left _ _ _
    _ = i.1 := Nat.mod_eq_of_lt hi

lemma baoPi_baoPiInv (k : ℕ) (x : Fin (2 * k + 1) → Bool) : baoPi k (baoPiInv k x) = x := by
  funext i; dsimp [baoPi, baoPiInv]; congr 1; apply Fin.ext; exact baoPi_idx_inv k i

lemma baoPiInv_baoPi (k : ℕ) (v : Fin (2 * k + 1) → Bool) : baoPiInv k (baoPi k v) = v := by
  funext i; dsimp [baoPi, baoPiInv]; congr 1; apply Fin.ext; exact baoPiInv_idx_inv k i

lemma hammingDist_baoPi (k : ℕ) (u v : Fin (2 * k + 1) → Bool) :
    hammingDist (baoPi k u) (baoPi k v) = hammingDist u v := by
  unfold hammingDist baoPi
  let e : Fin (2 * k + 1) → Fin (2 * k + 1) := fun i => ⟨(2 * i.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  let einv : Fin (2 * k + 1) → Fin (2 * k + 1) := fun i => ⟨((k + 1) * i.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hbij : Function.Bijective e :=
    Function.bijective_iff_has_inverse.mpr ⟨einv, fun i => Fin.ext (baoPi_idx_inv k i), fun i => Fin.ext (baoPiInv_idx_inv k i)⟩
  exact Fintype.sum_bijective e hbij _ _ (fun _ => rfl)

lemma baoPiInv_flipBit (k : ℕ) (x : Fin (2 * k + 1) → Bool) (b : Fin (2 * k + 1)) :
    baoPiInv k (Phase54ArbitraryN.flipBit x b) =
      Phase54ArbitraryN.flipBit (baoPiInv k x) ⟨(2 * b.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
  funext i
  dsimp [baoPiInv, Phase54ArbitraryN.flipBit]
  have hiff : (⟨((k + 1) * i.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = b ↔
      i = ⟨(2 * b.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ := by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      apply Fin.ext; dsimp
      rw [← hv, baoPiInv_idx_inv k i]
    · intro h
      rw [h]; apply Fin.ext; dsimp; exact baoPi_idx_inv k b
  by_cases hc : i = ⟨(2 * b.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  · have hc' := hiff.mpr hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _ _ (eq_true hc)]
  · have hc' : ¬ (⟨((k + 1) * i.1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = b :=
      fun h => hc (hiff.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- **Bao et al. (Eq. B.5) Full Odd Cyclic Contraction Map `f_k : {0,1}^{2k+1} → {0,1}^{2k+2}`:**
- `f_k(0) = 0^{2k+2}`
- `f_k(x) = (bitwise_not (π_k (g_k (π_k⁻¹ x))), 1)` for `x ≠ 0`. -/
def baoF (k : ℕ) (x : Fin (2 * k + 1) → Bool) : Fin (2 * k + 2) → Bool :=
  if x = fun _ => false then
    fun _ => false
  else
    fun j =>
      if hj : j.1 < 2 * k + 1 then
        !(baoPi k (baoG (by omega) (baoPiInv k x)) ⟨j.1, hj⟩)
      else
        true

/-- Party `p`'s LHS occurrence vector for `I_{2k+1}` (`k + 1` consecutive `1`s). -/
def cyclicPinX (k : ℕ) (p : Fin (2 * k + 1)) : Fin (2 * k + 1) → Bool :=
  fun i => cycArcMem (2 * k + 1) (k + 1) i.1 p.1

/-- Party `p`'s RHS occurrence vector for `I_{2k+1}` (`k` complementary `1`s + full-set bit `1`). -/
def cyclicPinY (k : ℕ) (p : Fin (2 * k + 1)) : Fin (2 * k + 2) → Bool :=
  fun j =>
    if _ : j.1 < 2 * k + 1 then
      cycArcMem (2 * k + 1) k ((j.1 + k + 1) % (2 * k + 1)) p.1
    else
      true

/-- **Theorem (Bao et al. `1505.07839` App. B Eq. B.5 / Thm 13, Strengthened to Exact Edge-Isometry + `C_{2k+1}`-Equivariance, All `k : ℕ`):**
For EVERY `k : ℕ` (`N = 2k + 1` parties + purifier `O`):
1. Purifier pin: `baoF k 0 = 0`,
2. **Exact single-bit edge-isometry**: `∀ x b, hammingDist (baoF k x) (baoF k (flipBit x b)) = 1`
   (every single cube edge of `I_{2k+1}` is tight with exact distance `1`),
3. All-pairs contraction: `∀ x y, hammingDist (baoF k x) (baoF k y) ≤ hammingDist x y`,
4. Exact party pins: `∀ p, baoF k (cyclicPinX k p) = cyclicPinY k p`,
5. Exact `C_{2k+1}`-equivariance under cyclic rotation `rot_1`,
6. All-ones stabilizer image: `baoF k (fun _ => true) = (0^{2k+1}, 1)`, realizing the unique
   `C_{2k+1}`-invariant value proved in `Phase54ArbitraryN.cyclic_I2k1_c2k1_allones_forced`. -/
theorem bao_odd_cyclic_contraction_isometry (k : ℕ) :
    let N := 2 * k + 1
    have hN : 0 < N := by omega
    -- 1. Purifier pin
    (baoF k (fun _ => false) = fun _ => false) ∧
    -- 2. Exact single-bit edge-isometry (STRICTLY stronger than ≤ 1)
    (∀ (x : Fin N → Bool) (b : Fin N),
      hammingDist (baoF k x) (baoF k (Phase54ArbitraryN.flipBit x b)) = 1) ∧
    -- 3. All-pairs contraction
    (∀ (x y : Fin N → Bool),
      hammingDist (baoF k x) (baoF k y) ≤ hammingDist x y) ∧
    -- 4. Exact party pin images
    (∀ (p : Fin N), baoF k (cyclicPinX k p) = cyclicPinY k p) ∧
    -- 5. Exact C_{2k+1}-equivariance
    (∀ (x : Fin N → Bool) (j : Fin (2 * k + 2)),
      baoF k (fun i => x (cycShift hN 1 i)) j =
        if hj : j.1 < N then baoF k x ⟨(cycShift hN 1 ⟨j.1, hj⟩).1, by omega⟩ else baoF k x j) ∧
    -- 6. All-ones stabilizer image (matching `cyclic_I2k1_c2k1_allones_forced`)
    (∀ j : Fin (2 * k + 2), baoF k (fun _ => true) j = decide (j.1 = N)) := by
  intro N hN
  -- Helper: `baoG` on a single-`1` word `e_c` is all `1`s (single `0`-block of EVEN length `2k`)!
  have hsingle : ∀ (c : Fin N) (i : Fin N),
      baoG hN (fun j => decide (j = c)) i = true := by
    intro c i
    by_cases hic : i = c
    · subst hic; simp [baoG]
    · by_cases hprev : cycPrev hN i = c
      · -- `i = cycShift 1 c`: run length of zeros starting at `i` is `2k` (even!)
        have hlen : zeroRunLen hN (fun j => decide (j = c)) i = 2 * k := by
          have hi_eq : i = cycShift hN 1 c := by rw [← hprev, cycShift_one_cycPrev]
          apply zeroRunLen_eq_of_run hN _ (2 * k) i (by omega)
          · intro r hr
            simp only [decide_eq_false_iff_not]
            intro heq
            rw [hi_eq, cycShift_add] at heq
            have hv := congrArg Fin.val heq
            dsimp [cycShift] at hv
            have : (c.1 + (r + 1)) % N ≠ c.1 := by
              by_cases hlt : c.1 + (r + 1) < N
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · have h2 : c.1 + (r + 1) = (c.1 + (r + 1) - N) + N := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            exact this hv
          · rw [hi_eq, cycShift_add]
            simp only [decide_eq_true_eq]
            apply Fin.ext; dsimp [cycShift]
            have : c.1 + (2 * k + 1) = c.1 + N := rfl
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
        unfold baoG; rw [hlen]
        have heven : (2 * k) % 2 = 0 := by omega
        simp [heven]
      · simp [baoG, hprev]
  -- Part 1: purifier pin
  have h1 : baoF k (fun _ => false) = fun _ => false := by simp [baoF]
  -- Part 2: exact single-bit edge-isometry
  have h2 : ∀ (x : Fin N → Bool) (b : Fin N),
      hammingDist (baoF k x) (baoF k (Phase54ArbitraryN.flipBit x b)) = 1 := by
    have hstep : ∀ (x : Fin N → Bool) (b : Fin N), x b = false →
        hammingDist (baoF k x) (baoF k (Phase54ArbitraryN.flipBit x b)) = 1 := by
      intro x b hxb
      by_cases hx0 : x = fun _ => false
      · subst hx0
        have hflip_nz : Phase54ArbitraryN.flipBit (fun _ : Fin N => false) b ≠ fun _ => false := by
          intro h
          have := congrFun h b
          simp [Phase54ArbitraryN.flipBit] at this
        have hfb : ∀ j : Fin (2 * k + 2),
            baoF k (Phase54ArbitraryN.flipBit (fun _ : Fin N => false) b) j = decide (j.1 = N) := by
          intro j
          unfold baoF
          rw [ite_eq_right (fun h => absurd h hflip_nz)]
          by_cases hj : j.1 < N
          · rw [dite_eq_left_of_eq_true (eq_true hj)]
            have hpi : baoPiInv k (Phase54ArbitraryN.flipBit (fun _ : Fin N => false) b) =
                fun u => decide (u = ⟨(2 * b.1) % N, Nat.mod_lt _ hN⟩) := by
              rw [baoPiInv_flipBit]
              funext u; simp [baoPiInv, Phase54ArbitraryN.flipBit, N]
            rw [hpi]
            have hg : baoPi k (baoG hN (fun u => decide (u = ⟨(2 * b.1) % N, Nat.mod_lt _ hN⟩))) ⟨j.1, hj⟩ = true := by
              dsimp [baoPi]; exact hsingle _ _
            rw [hg]
            have hne : j.1 ≠ N := by omega
            simp [hne]
          · rw [dite_eq_right (fun h => absurd h hj)]
            have heq : j.1 = N := by omega
            simp [heq]
        unfold hammingDist
        have hsum : ∑ j : Fin (2 * k + 2),
            (if baoF k (fun _ => false) j != baoF k (Phase54ArbitraryN.flipBit (fun _ => false) b) j then 1 else 0) =
            ∑ j : Fin (2 * k + 2), if j = Fin.last N then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h1, hfb j]
          by_cases hj : j = Fin.last N
          · subst hj; simp [N]
          · have hne : j.1 ≠ N := fun h => hj (Fin.ext h)
            simp [hj, hne]
        rw [hsum]; simp
      · -- `x ≠ 0` and `x b = false` => `flipBit x b ≠ 0` too!
        have hx_nz : ∃ p : Fin N, x p = true := by
          by_contra hall
          push Not at hall
          apply hx0; funext p
          cases hxp : x p
          · rfl
          · exact (hall p hxp).elim
        have hflip_nz : Phase54ArbitraryN.flipBit x b ≠ fun _ => false := by
          intro h; have := congrFun h b; simp [Phase54ArbitraryN.flipBit, hxb] at this
        -- Split sum over `Fin (2k+2)` into `Fin (2k+1)` (last bit is `true = true` -> 0 diff!)
        have hsplit : hammingDist (baoF k x) (baoF k (Phase54ArbitraryN.flipBit x b)) =
            hammingDist (baoPi k (baoG hN (baoPiInv k x)))
              (baoPi k (baoG hN (baoPiInv k (Phase54ArbitraryN.flipBit x b)))) := by
          unfold hammingDist
          rw [Fin.sum_univ_castSucc]
          have hlast_x : baoF k x (Fin.last N) = true := by
            unfold baoF; rw [ite_eq_right (fun h => absurd h hx0)]; exact dite_eq_right (by simp [N])
          have hlast_xf : baoF k (Phase54ArbitraryN.flipBit x b) (Fin.last N) = true := by
            unfold baoF; rw [ite_eq_right (fun h => absurd h hflip_nz)]; exact dite_eq_right (by simp [N])
          rw [hlast_x, hlast_xf]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (j.castSucc).1 < N := j.2
          have hfx : baoF k x j.castSucc = !(baoPi k (baoG hN (baoPiInv k x)) j) := by
            unfold baoF; rw [ite_eq_right (fun h => absurd h hx0)]; exact dite_eq_left_of_eq_true (eq_true hj)
          have hfxf : baoF k (Phase54ArbitraryN.flipBit x b) j.castSucc =
              !(baoPi k (baoG hN (baoPiInv k (Phase54ArbitraryN.flipBit x b))) j) := by
            unfold baoF; rw [ite_eq_right (fun h => absurd h hflip_nz)]; exact dite_eq_left_of_eq_true (eq_true hj)
          rw [hfx, hfxf]
          have hnot : ∀ a c : Bool, ((!a) != (!c)) = (a != c) := by decide
          rw [hnot]
        rw [hsplit, hammingDist_baoPi, baoPiInv_flipBit]
        have hpi_nz : ∃ p : Fin N, baoPiInv k x p = true := by
          obtain ⟨p, hxp⟩ := hx_nz
          refine ⟨⟨(2 * p.1) % N, Nat.mod_lt _ hN⟩, ?_⟩
          dsimp [baoPiInv]
          have hidx : (⟨((k + 1) * ((2 * p.1) % N)) % N, Nat.mod_lt _ hN⟩ : Fin N) = p :=
            Fin.ext (baoPi_idx_inv k p)
          rw [hidx]; exact hxp
        have hpi_b : baoPiInv k x ⟨(2 * b.1) % N, Nat.mod_lt _ hN⟩ = false := by
          dsimp [baoPiInv]
          have hidx : (⟨((k + 1) * ((2 * b.1) % N)) % N, Nat.mod_lt _ hN⟩ : Fin N) = b :=
            Fin.ext (baoPi_idx_inv k b)
          rw [hidx]; exact hxb
        exact baoG_flip_false_to_true_exact_one hN (baoPiInv k x) hpi_nz _ hpi_b
    intro x b
    cases hxb : x b
    · exact hstep x b hxb
    · have hfb : Phase54ArbitraryN.flipBit x b b = false := by simp [Phase54ArbitraryN.flipBit, hxb]
      have hinv : Phase54ArbitraryN.flipBit (Phase54ArbitraryN.flipBit x b) b = x := by
        funext i; by_cases hi : i = b
        · subst hi; simp [Phase54ArbitraryN.flipBit]
        · simp [Phase54ArbitraryN.flipBit, hi]
      rw [hammingDist_symm, ← hinv]
      simpa [hinv] using hstep (Phase54ArbitraryN.flipBit x b) b hfb
  -- Part 3: all-pairs contraction by induction on `hammingDist x y`
  have h3 : ∀ (x y : Fin N → Bool), hammingDist (baoF k x) (baoF k y) ≤ hammingDist x y := by
    suffices h : ∀ d : ℕ, ∀ x y : Fin N → Bool, hammingDist x y = d →
        hammingDist (baoF k x) (baoF k y) ≤ d by
      intro x y; exact h (hammingDist x y) x y rfl
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have heq : x = y := by
        funext i
        by_contra hne
        have hpos : 0 < hammingDist x y := by
          unfold hammingDist
          have h1 : 1 ≤ if x i != y i then 1 else 0 := by cases hx : x i <;> cases hy : y i <;> simp_all
          exact lt_of_lt_of_le (by omega)
            (Finset.single_le_sum (f := fun j => if x j != y j then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        omega
      rw [heq, hammingDist_self]
    | succ d ih =>
      intro x y hxy
      have hex : ∃ b : Fin N, x b ≠ y b := by
        by_contra hall
        push Not at hall
        have : x = y := funext hall
        rw [this, hammingDist_self] at hxy; omega
      obtain ⟨b, hne⟩ := hex
      let x1 := Phase54ArbitraryN.flipBit x b
      have hx1y : hammingDist x1 y = d := by
        have hdiff : hammingDist x y = hammingDist x1 y + 1 := by
          unfold hammingDist
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
          have hrest :
              ∑ j ∈ Finset.univ.erase b, (if x j != y j then 1 else 0) =
              ∑ j ∈ Finset.univ.erase b, (if x1 j != y j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
            simp [x1, Phase54ArbitraryN.flipBit, hjb]
          rw [hrest]
          have hb1 : (if x b != y b then 1 else 0) = 1 := by cases hx : x b <;> cases hy : y b <;> simp_all
          have hb2 : (if x1 b != y b then 1 else 0) = 0 := by
            have hxb1 : x1 b = !x b := by simp [x1, Phase54ArbitraryN.flipBit]
            rw [hxb1]; cases hx : x b <;> cases hy : y b <;> simp_all
          omega
        omega
      have hstep : hammingDist (baoF k x) (baoF k x1) = 1 := h2 x b
      have hrec := ih x1 y hx1y
      have htri := hammingDist_triangle (baoF k x) (baoF k x1) (baoF k y)
      omega
  -- Part 4: exact party pin images `baoF k (cyclicPinX k p) = cyclicPinY k p`
  have h4 : ∀ (p : Fin N), baoF k (cyclicPinX k p) = cyclicPinY k p := by
    intro p
    have hx_nz : cyclicPinX k p ≠ fun _ => false := by
      intro h
      have hp := congrFun h p
      have : cyclicPinX k p p = true := by
        simp only [cyclicPinX, cycArcMem, decide_eq_true_eq]
        rw [Nat.mod_eq_of_lt p.2]
        have : p.1 + (2 * k + 1) - p.1 = 2 * k + 1 := by omega
        rw [this, Nat.mod_self]; omega
      rw [this] at hp; exact Bool.false_ne_true.symm hp
    -- Key: `w = baoPiInv k (cyclicPinX k p)` has NO two consecutive `false` bits, so `baoG hN w = w`!
    let w := baoPiInv k (cyclicPinX k p)
    have hno_adj_false : ∀ i : Fin N, w i = false → w (cycShift hN 1 i) = true := by
      intro i hwi
      dsimp [w, baoPiInv, cyclicPinX, cycArcMem, cycShift] at hwi ⊢
      set u := ((k + 1) * i.1) % (2 * k + 1)
      have hu : u < 2 * k + 1 := Nat.mod_lt _ hN
      have hu_mod : u % (2 * k + 1) = u := Nat.mod_eq_of_lt hu
      rw [hu_mod, decide_eq_false_iff_not] at hwi
      set r := (p.1 + (2 * k + 1) - u) % (2 * k + 1)
      have hr_ge : k + 1 ≤ r := by omega
      have hr_lt : r < 2 * k + 1 := Nat.mod_lt _ hN
      set u' := ((k + 1) * ((i.1 + 1) % (2 * k + 1))) % (2 * k + 1)
      have hu'_lt : u' < 2 * k + 1 := Nat.mod_lt _ hN
      have hu'_mod : u' % (2 * k + 1) = u' := Nat.mod_eq_of_lt hu'_lt
      rw [hu'_mod, decide_eq_true_eq]
      -- Check `u' = (u + k + 1) % (2 * k + 1)`
      have hu'_rel : u' = (u + (k + 1)) % (2 * k + 1) := by
        dsimp [u', u]
        calc ((k + 1) * ((i.1 + 1) % (2 * k + 1))) % (2 * k + 1)
            = ((k + 1) * (i.1 + 1)) % (2 * k + 1) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((k + 1) * i.1 + (k + 1)) % (2 * k + 1) := by rw [Nat.mul_succ]
          _ = (((k + 1) * i.1) % (2 * k + 1) + (k + 1)) % (2 * k + 1) := by
              rw [Nat.add_mod (((k + 1) * i.1) % (2 * k + 1)), Nat.mod_mod, ← Nat.add_mod]
      -- Hence `(p + (2k+1) - u') % (2k+1) = r - (k + 1) < k + 1`!
      have hrel : (p.1 + (2 * k + 1) - u') % (2 * k + 1) = r - (k + 1) := by
        have hsum1 : ((p.1 + (2 * k + 1) - u') % (2 * k + 1) + u') % (2 * k + 1) = p.1 % (2 * k + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : p.1 + (2 * k + 1) - u' + u' = p.1 + (2 * k + 1) := by omega
          rw [this, Nat.add_mod_right]
        have hsum2 : (r - (k + 1) + u') % (2 * k + 1) = p.1 % (2 * k + 1) := by
          rw [hu'_rel, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : r - (k + 1) + (u + (k + 1)) = r + u := by omega
          rw [this]
          dsimp [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h2 : p.1 + (2 * k + 1) - u + u = p.1 + (2 * k + 1) := by omega
          rw [h2, Nat.add_mod_right]
        have hdiff : ((p.1 + (2 * k + 1) - u') % (2 * k + 1) + u') % (2 * k + 1) =
            ((r - (k + 1)) + u') % (2 * k + 1) := by rw [hsum1, hsum2]
        set a1 := (p.1 + (2 * k + 1) - u') % (2 * k + 1)
        set b1 := r - (k + 1)
        have ha1 : a1 < 2 * k + 1 := Nat.mod_lt _ hN
        have hb1 : b1 < 2 * k + 1 := by omega
        have hmod_ge : ∀ z : ℕ, 2 * k + 1 ≤ z → z < 2 * (2 * k + 1) → z % (2 * k + 1) = z - (2 * k + 1) := by
          intro z hz1 hz2
          calc z % (2 * k + 1) = ((z - (2 * k + 1)) + (2 * k + 1)) % (2 * k + 1) := by congr 1; omega
            _ = (z - (2 * k + 1)) % (2 * k + 1) := Nat.add_mod_right _ _
            _ = z - (2 * k + 1) := Nat.mod_eq_of_lt (by omega)
        by_cases h1 : a1 + u' < 2 * k + 1 <;> by_cases h2 : b1 + u' < 2 * k + 1
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hdiff; omega
        · rw [Nat.mod_eq_of_lt h1, hmod_ge (b1 + u') (by omega) (by omega)] at hdiff; omega
        · rw [hmod_ge (a1 + u') (by omega) (by omega), Nat.mod_eq_of_lt h2] at hdiff; omega
        · rw [hmod_ge (a1 + u') (by omega) (by omega), hmod_ge (b1 + u') (by omega) (by omega)] at hdiff; omega
      rw [hrel]; omega
    have hfix : baoG hN w = w := by
      funext i
      cases hwi : w i
      · have hnext : w (cycShift hN 1 i) = true := hno_adj_false i hwi
        have h1N : 1 < N := by
          by_contra hle
          have hN1 : N = 1 := by omega
          have heq : cycShift hN 1 i = i := by
            apply Fin.ext; dsimp [cycShift]
            have hi0 : i.1 = 0 := by have := i.2; omega
            have h1mod : (0 + 1) % N = 0 := by rw [hN1]
            rw [hi0]; exact h1mod
          rw [heq, hwi] at hnext
          exact Bool.false_ne_true hnext
        have hprev : w (cycPrev hN i) = true := by
          cases hp : w (cycPrev hN i)
          · have := hno_adj_false (cycPrev hN i) hp
            rw [cycShift_one_cycPrev] at this
            rw [this] at hwi; exact (Bool.false_ne_true.symm hwi).elim
          · rfl
        have hlen : zeroRunLen hN w i = 1 :=
          zeroRunLen_eq_of_run hN w 1 i h1N
            (fun r hr => by
              have hr0 : r = 0 := by omega
              rw [hr0, cycShift_zero]; exact hwi)
            hnext
        simp [baoG, hwi, hprev, hlen]
      · simp [baoG, hwi]
    funext j
    unfold baoF cyclicPinY
    rw [ite_eq_right (fun h => absurd h hx_nz)]
    by_cases hj : j.1 < N
    · rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj)]
      change (!baoPi k (baoG hN w) ⟨j.1, hj⟩) = cycArcMem (2 * k + 1) k ((j.1 + k + 1) % (2 * k + 1)) p.1
      rw [hfix, baoPi_baoPiInv]
      change (!cycArcMem (2 * k + 1) (k + 1) j.1 p.1) = _
      rw [cycArcMem_compl_shift k j.1 p.1 hj, Bool.not_not]
    · rw [dite_eq_right (fun h => absurd h hj), dite_eq_right (fun h => absurd h hj)]
  -- Part 5: exact C_{2k+1}-equivariance
  have h5 : ∀ (x : Fin N → Bool) (j : Fin (2 * k + 2)),
      baoF k (fun i => x (cycShift hN 1 i)) j =
        if hj : j.1 < N then baoF k x ⟨(cycShift hN 1 ⟨j.1, hj⟩).1, by omega⟩ else baoF k x j := by
    intro x j
    have hshift_zero_iff : (fun i : Fin N => x (cycShift hN 1 i)) = (fun _ => false) ↔ x = (fun _ => false) := by
      constructor
      · intro h; funext i
        have := congrFun h (cycPrev hN i)
        rwa [cycShift_one_cycPrev] at this
      · intro h; funext i; exact congrFun h _
    by_cases hx0 : x = fun _ => false
    · have hxs0 : (fun i : Fin N => x (cycShift hN 1 i)) = (fun _ => false) := hshift_zero_iff.mpr hx0
      rw [hxs0, hx0, h1]
      by_cases hj : j.1 < N <;> simp [hj]
    · have hxs0 : (fun i : Fin N => x (cycShift hN 1 i)) ≠ (fun _ => false) := fun h => hx0 (hshift_zero_iff.mp h)
      unfold baoF
      rw [ite_eq_right (fun h => absurd h hxs0), ite_eq_right (fun h => absurd h hx0)]
      by_cases hj : j.1 < N
      · rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj),
            dite_eq_left_of_eq_true (eq_true (cycShift hN 1 ⟨j.1, hj⟩).2)]
        congr 1
        -- `baoPiInv k (shift_1 x) = shift_2 (baoPiInv k x)`
        have hpi_comm : baoPiInv k (fun i => x (cycShift hN 1 i)) =
            fun i => baoPiInv k x (cycShift hN 2 i) := by
          funext i; dsimp [baoPiInv, cycShift]; congr 1; apply Fin.ext; dsimp
          calc (((k + 1) * i.1) % N + 1) % N
              = ((k + 1) * i.1 + 1) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = ((k + 1) * i.1 + 1 + N) % N := (Nat.add_mod_right _ _).symm
            _ = ((k + 1) * (i.1 + 2)) % N := by congr 1; ring
            _ = ((k + 1) * ((i.1 + 2) % N)) % N := by
                rw [Nat.mul_mod _ ((i.1 + 2) % N), Nat.mod_mod, ← Nat.mul_mod]
        rw [hpi_comm]
        dsimp [baoPi]
        rw [baoG_shift hN (baoPiInv k x) 2]
        congr 1; apply Fin.ext; dsimp [cycShift]
        calc ((2 * j.1) % N + 2) % N
            = (2 * j.1 + 2) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (2 * (j.1 + 1)) % N := by rw [Nat.mul_succ]
          _ = (2 * ((j.1 + 1) % N)) % N := by
              rw [Nat.mul_mod _ ((j.1 + 1) % N), Nat.mod_mod, ← Nat.mul_mod]
      · rw [dite_eq_right (fun h => absurd h hj), dite_eq_right (fun h => absurd h hj),
            dite_eq_right (fun h => absurd h hj)]
  -- Part 6: all-ones stabilizer image `baoF k 1^{2k+1} = (0^{2k+1}, 1)`
  have h6 : ∀ j : Fin (2 * k + 2), baoF k (fun _ => true) j = decide (j.1 = N) := by
    intro j
    have h1nz : (fun _ : Fin N => true) ≠ (fun _ : Fin N => false) := by
      intro h; have := congrFun h ⟨0, hN⟩; exact Bool.false_ne_true.symm this
    unfold baoF
    rw [ite_eq_right (fun h => absurd h h1nz)]
    by_cases hj : j.1 < N
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      have hg : baoPi k (baoG hN (baoPiInv k (fun _ => true))) ⟨j.1, hj⟩ = true := by
        simp [baoPi, baoG, baoPiInv]
      rw [hg]
      have hne : j.1 ≠ N := by omega
      simp [hne]
    · rw [dite_eq_right (fun h => absurd h hj)]
      have heq : j.1 = N := by omega
      simp [heq]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end BaoOddCyclicIsometry

/-! ## Section 5: Sharp `N = 6` Superbalanced `FH-02` Witness (`HEIvectors.txt` Line 14) -/

section SharpN6FH02Witness

/-- `HEIvectors.txt` line 14 (`L = 7, R = 9`, unweighted `α = 1^7, β = 1^9`, 6 parties `A..F` + purifier `O`):
`S_BC + S_ABD + S_ABE + S_ACD + S_ADF + S_BDF + S_BCDE ≥ S_A + S_B + S_C + S_AD + S_BE + S_DF + S_BCD + S_ABDF + S_ABCDE`.
Packed as the 7 party/purifier LHS masks (`Fin 7 → Nat`) and RHS masks (`Fin 7 → Nat`).
Parties `0..6` correspond to `O, A, B, C, D, E, F` with LHS bitmasks `[0, 30, 103, 73, 122, 68, 48]`. -/
def n6PinLHS : Fin 7 → Nat
  | ⟨0, _⟩ => 0    -- O
  | ⟨1, _⟩ => 30   -- A
  | ⟨2, _⟩ => 103  -- B
  | ⟨3, _⟩ => 73   -- C
  | ⟨4, _⟩ => 122  -- D
  | ⟨5, _⟩ => 68   -- E
  | ⟨6, _⟩ => 48   -- F

/-- RHS 9-bit masks for the 7 parties `O, A, B, C, D, E, F`. -/
def n6PinRHS : Fin 7 → Nat
  | ⟨0, _⟩ => 0    -- O: 000000000
  | ⟨1, _⟩ => 393  -- A: 100100011
  | ⟨2, _⟩ => 466  -- B: 010010111
  | ⟨3, _⟩ => 324  -- C: 001000101
  | ⟨4, _⟩ => 488  -- D: 000101111
  | ⟨5, _⟩ => 272  -- E: 000010001
  | ⟨6, _⟩ => 160  -- F: 000001010

/-- Bit `j` of natural number `m` as `{0, 1} : ℤ`. -/
def bitInt (m j : Nat) : ℤ := if (m >>> j) &&& 1 = 1 then 1 else 0

/-- Base-3 digit `j` of natural number `m` as `{0, 1, 2} : ℤ`. -/
def tritInt (m j : Nat) : ℤ := ((m / 3 ^ j) % 3 : ℕ)

/-- Exact scale-1 integer contraction witness `f1` (packed 9-bit masks in O(24)-depth 16×8 table). -/
def n6F1Mask (w : Nat) : Nat :=
  match w / 8 with
  | 0 => match w % 8 with | 0 => 0 | 1 => 256 | 2 => 128 | 3 => 384 | 4 => 256 | 5 => 272 | 6 => 384 | 7 => 400 | _ => 0
  | 1 => match w % 8 with | 0 => 256 | 1 => 260 | 2 => 384 | 3 => 256 | 4 => 384 | 5 => 256 | 6 => 385 | 7 => 384 | _ => 0
  | 2 => match w % 8 with | 0 => 128 | 1 => 0 | 2 => 384 | 3 => 256 | 4 => 384 | 5 => 256 | 6 => 385 | 7 => 384 | _ => 0
  | 3 => match w % 8 with | 0 => 384 | 1 => 256 | 2 => 392 | 3 => 264 | 4 => 392 | 5 => 384 | 6 => 393 | 7 => 392 | _ => 0
  | 4 => match w % 8 with | 0 => 128 | 1 => 384 | 2 => 384 | 3 => 386 | 4 => 384 | 5 => 400 | 6 => 400 | 7 => 402 | _ => 0
  | 5 => match w % 8 with | 0 => 384 | 1 => 256 | 2 => 416 | 3 => 384 | 4 => 384 | 5 => 384 | 6 => 384 | 7 => 386 | _ => 0
  | 6 => match w % 8 with | 0 => 160 | 1 => 128 | 2 => 416 | 3 => 384 | 4 => 128 | 5 => 384 | 6 => 384 | 7 => 386 | _ => 0
  | 7 => match w % 8 with | 0 => 416 | 1 => 384 | 2 => 424 | 3 => 392 | 4 => 384 | 5 => 384 | 6 => 392 | 7 => 384 | _ => 0
  | 8 => match w % 8 with | 0 => 256 | 1 => 320 | 2 => 384 | 3 => 448 | 4 => 272 | 5 => 336 | 6 => 400 | 7 => 464 | _ => 0
  | 9 => match w % 8 with | 0 => 320 | 1 => 324 | 2 => 448 | 3 => 320 | 4 => 256 | 5 => 320 | 6 => 384 | 7 => 448 | _ => 0
  | 10 => match w % 8 with | 0 => 384 | 1 => 256 | 2 => 448 | 3 => 320 | 4 => 256 | 5 => 320 | 6 => 384 | 7 => 448 | _ => 0
  | 11 => match w % 8 with | 0 => 448 | 1 => 320 | 2 => 456 | 3 => 328 | 4 => 384 | 5 => 448 | 6 => 392 | 7 => 456 | _ => 0
  | 12 => match w % 8 with | 0 => 384 | 1 => 448 | 2 => 448 | 3 => 450 | 4 => 400 | 5 => 464 | 6 => 464 | 7 => 466 | _ => 0
  | 13 => match w % 8 with | 0 => 448 | 1 => 320 | 2 => 480 | 3 => 448 | 4 => 384 | 5 => 448 | 6 => 448 | 7 => 450 | _ => 0
  | 14 => match w % 8 with | 0 => 416 | 1 => 384 | 2 => 480 | 3 => 448 | 4 => 384 | 5 => 448 | 6 => 448 | 7 => 450 | _ => 0
  | 15 => match w % 8 with | 0 => 480 | 1 => 448 | 2 => 488 | 3 => 456 | 4 => 448 | 5 => 384 | 6 => 456 | 7 => 448 | _ => 0
  | _ => 0

/-- Exact scale-2 integer contraction witness `f2` (packed base-3 integers in O(24)-depth 16×8 table),
satisfying `f2 3 = f2 11 = [0,0,0,0,0,0,1,1,2]` (strict slack `1` on cube edge `(3, 11)`!). -/
def n6F2Code (w : Nat) : Nat :=
  match w / 8 with
  | 0 => match w % 8 with | 0 => 0 | 1 => 7290 | 2 => 13122 | 3 => 16038 | 4 => 13122 | 5 => 14580 | 6 => 17496 | 7 => 18954 | _ => 0
  | 1 => match w % 8 with | 0 => 13122 | 1 => 14580 | 2 => 17496 | 3 => 16038 | 4 => 17496 | 5 => 18954 | 6 => 17524 | 7 => 18252 | _ => 0
  | 2 => match w % 8 with | 0 => 4374 | 1 => 2916 | 2 => 17496 | 3 => 11664 | 4 => 17496 | 5 => 16038 | 6 => 17524 | 7 => 18252 | _ => 0
  | 3 => match w % 8 with | 0 => 17496 | 1 => 16038 | 2 => 17550 | 3 => 18252 | 4 => 17524 | 5 => 18252 | 6 => 17552 | 7 => 18254 | _ => 0
  | 4 => match w % 8 with | 0 => 4374 | 1 => 11664 | 2 => 17496 | 3 => 18306 | 4 => 17496 | 5 => 18954 | 6 => 18306 | 7 => 19038 | _ => 0
  | 5 => match w % 8 with | 0 => 17496 | 1 => 16038 | 2 => 17766 | 3 => 18468 | 4 => 15309 | 5 => 16767 | 6 => 17496 | 7 => 18954 | _ => 0
  | 6 => match w % 8 with | 0 => 4860 | 1 => 5346 | 2 => 17982 | 3 => 18468 | 4 => 17982 | 5 => 18468 | 6 => 17496 | 7 => 18306 | _ => 0
  | 7 => match w % 8 with | 0 => 17982 | 1 => 18468 | 2 => 18036 | 3 => 17766 | 4 => 17496 | 5 => 18225 | 6 => 17550 | 7 => 18252 | _ => 0
  | 8 => match w % 8 with | 0 => 13122 | 1 => 14580 | 2 => 17496 | 3 => 18954 | 4 => 13284 | 5 => 14742 | 6 => 17658 | 7 => 19116 | _ => 0
  | 9 => match w % 8 with | 0 => 14580 | 1 => 14598 | 2 => 18954 | 3 => 16776 | 4 => 13122 | 5 => 14580 | 6 => 17496 | 7 => 18954 | _ => 0
  | 10 => match w % 8 with | 0 => 17496 | 1 => 16038 | 2 => 18954 | 3 => 18228 | 4 => 15390 | 5 => 16848 | 6 => 17496 | 7 => 18954 | _ => 0
  | 11 => match w % 8 with | 0 => 18954 | 1 => 14580 | 2 => 19008 | 3 => 18954 | 4 => 17496 | 5 => 16038 | 6 => 17550 | 7 => 18252 | _ => 0
  | 12 => match w % 8 with | 0 => 17496 | 1 => 18954 | 2 => 18954 | 3 => 19038 | 4 => 17658 | 5 => 19116 | 6 => 19116 | 7 => 19122 | _ => 0
  | 13 => match w % 8 with | 0 => 18954 | 1 => 16776 | 2 => 19224 | 3 => 18954 | 4 => 17496 | 5 => 18954 | 6 => 18954 | 7 => 19116 | _ => 0
  | 14 => match w % 8 with | 0 => 17982 | 1 => 18468 | 2 => 19440 | 3 => 19200 | 4 => 17496 | 5 => 18306 | 6 => 18954 | 7 => 19038 | _ => 0
  | 15 => match w % 8 with | 0 => 19440 | 1 => 17010 | 2 => 19494 | 3 => 19224 | 4 => 18954 | 5 => 18468 | 6 => 19008 | 7 => 18954 | _ => 0
  | _ => 0

def n6F1 (w : Fin 128) (j : Fin 9) : ℤ := bitInt (n6F1Mask w.1) j.1
def n6F2 (w : Fin 128) (j : Fin 9) : ℤ := tritInt (n6F2Code w.1) j.1

/-- Single-bit neighbor of word `w : Fin 128` along bit `b : Fin 7`. -/
def xorBit7 (w : Fin 128) (b : Fin 7) : Fin 128 :=
  ⟨(w.1 ^^^ (1 <<< b.1)) % 128, Nat.mod_lt _ (by decide)⟩

/-- Scale-`s` integer contraction predicate on the 7-cube for `HEIvectors.txt` line 14. -/
def IsN6Line14Contraction (s : ℕ) (f : Fin 128 → Fin 9 → ℤ) : Prop :=
  (∀ w j, 0 ≤ f w j ∧ f w j ≤ (s : ℤ)) ∧
  (∀ p : Fin 7, ∀ j : Fin 9, f ⟨n6PinLHS p, by fin_cases p <;> decide⟩ j = (s : ℤ) * bitInt (n6PinRHS p) j.1) ∧
  (∀ (w : Fin 128) (b : Fin 7), ∑ j : Fin 9, |f w j - f (xorBit7 w b) j| ≤ (s : ℤ))

/-- Fast Boolean checkers (16×8 chunked for low kernel recursion depth) for `decide` verification. -/
def checkN6Superbalanced : Bool :=
  (List.finRange 7).all fun p =>
    (List.finRange 7).all fun q =>
      let lhsDist := (List.finRange 7).foldl (fun acc b =>
        acc + if ((n6PinLHS p >>> b.1) &&& 1) != ((n6PinLHS q >>> b.1) &&& 1) then 1 else 0) 0
      let rhsDist := (List.finRange 9).foldl (fun acc j =>
        acc + if ((n6PinRHS p >>> j.1) &&& 1) != ((n6PinRHS q >>> j.1) &&& 1) then 1 else 0) 0
      lhsDist == rhsDist

def checkN6F1Word (w : Nat) : Bool :=
  let mw := n6F1Mask w
  (mw < 512) &&
  (List.finRange 7).all fun b =>
    let mv := n6F1Mask (w ^^^ (1 <<< b.1))
    let d := (List.finRange 9).foldl (fun acc j =>
      acc + if ((mw >>> j.1) &&& 1) != ((mv >>> j.1) &&& 1) then 1 else 0) 0
    d ≤ 1

def checkN6F1 : Bool :=
  (List.finRange 7).all (fun p => n6F1Mask (n6PinLHS p) == n6PinRHS p) &&
  (List.finRange 16).all fun hi =>
    (List.finRange 8).all fun lo => checkN6F1Word (hi.1 * 8 + lo.1)

def checkN6F2Word (w : Nat) : Bool :=
  let mw := n6F2Code w
  (List.finRange 7).all fun b =>
    let mv := n6F2Code (w ^^^ (1 <<< b.1))
    let d := (List.finRange 9).foldl (fun acc j =>
      let a := (mw / 3 ^ j.1) % 3
      let c := (mv / 3 ^ j.1) % 3
      acc + if a ≥ c then a - c else c - a) 0
    d ≤ 2

def checkN6F2 : Bool :=
  (List.finRange 7).all (fun p =>
    let mw := n6F2Code (n6PinLHS p)
    (List.finRange 9).all fun j =>
      ((mw / 3 ^ j.1) % 3) == 2 * ((n6PinRHS p >>> j.1) &&& 1)) &&
  (List.finRange 16).all fun hi =>
    (List.finRange 8).all fun lo => checkN6F2Word (hi.1 * 8 + lo.1)

lemma n6_superbalanced_ok : checkN6Superbalanced = true := by decide
lemma n6_f1_ok : checkN6F1 = true := by decide
lemma n6_f2_ok : checkN6F2 = true := by decide

/-- Helper: integer `ℓ₁` telescoping along a chain of single-bit steps in `Fin 128`. -/
lemma l1_step_bound {s : ℕ} {f : Fin 128 → Fin 9 → ℤ}
    (hf : IsN6Line14Contraction s f) (w : Fin 128) (b : Fin 7) :
    ∑ j : Fin 9, |f w j - f (xorBit7 w b) j| ≤ (s : ℤ) :=
  hf.2.2 w b

lemma l1_tri9 (u v w : Fin 9 → ℤ) :
    ∑ j : Fin 9, |u j - w j| ≤ (∑ j : Fin 9, |u j - v j|) + (∑ j : Fin 9, |v j - w j|) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have := abs_add_le (u j - v j) (v j - w j)
  simpa [sub_add_sub_cancel] using this

/-! ### Formal Soundness Bridges (`REV-55-01` Closed) -/

/-- Exact equivalence between `List.foldl` sum over `List.finRange M` and `Finset.sum` over `Fin M`. -/
lemma foldl_add_finRange {M : ℕ} (g : Fin M → ℕ) :
    (List.finRange M).foldl (fun acc j => acc + g j) 0 = ∑ j : Fin M, g j := by
  have hgen : ∀ (L : List (Fin M)) (init : ℕ),
      L.foldl (fun acc j => acc + g j) init = init + (L.map g).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hgen, zero_add]
  have hnodup : (List.finRange M).Nodup := List.nodup_finRange M
  have hto : (List.finRange M).toFinset = (Finset.univ : Finset (Fin M)) := by
    ext x; simp
  rw [← hto, List.sum_toFinset g hnodup]

lemma bitInt_abs_sub_eq (a b j : ℕ) :
    |bitInt a j - bitInt b j| =
      Nat.cast (if ((a >>> j) &&& 1) != ((b >>> j) &&& 1) then (1 : ℕ) else 0) := by
  unfold bitInt
  have ha : (a >>> j) &&& 1 = 0 ∨ (a >>> j) &&& 1 = 1 := by
    have h := Nat.and_le_right (n := a >>> j) (m := 1); omega
  have hb : (b >>> j) &&& 1 = 0 ∨ (b >>> j) &&& 1 = 1 := by
    have h := Nat.and_le_right (n := b >>> j) (m := 1); omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

lemma tritInt_abs_sub_eq (a b j : ℕ) :
    |tritInt a j - tritInt b j| =
      Nat.cast (if (a / 3 ^ j) % 3 ≥ (b / 3 ^ j) % 3
        then (a / 3 ^ j) % 3 - (b / 3 ^ j) % 3
        else (b / 3 ^ j) % 3 - (a / 3 ^ j) % 3) := by
  unfold tritInt
  set x := (a / 3 ^ j) % 3
  set y := (b / 3 ^ j) % 3
  by_cases hxy : y ≤ x
  · have h1 : (0 : ℤ) ≤ (x : ℤ) - (y : ℤ) := by omega
    rw [abs_of_nonneg h1, ite_eq_left_of_eq_true _ _ (eq_true hxy)]
    exact (Int.ofNat_sub hxy).symm
  · have h1 : (x : ℤ) - (y : ℤ) < 0 := by omega
    have hlt : x ≤ y := by omega
    rw [abs_of_neg h1, ite_eq_right_of_eq_false _ _ (eq_false hxy), neg_sub]
    exact (Int.ofNat_sub hlt).symm

/-- **Soundness Bridge 1 (`checkN6Superbalanced` → Mathematical Bell-Pair Superbalance `Prop`):** -/
theorem checkN6Superbalanced_sound :
    ∀ p q : Fin 7,
      (∑ b : Fin 7, |bitInt (n6PinLHS p) b.1 - bitInt (n6PinLHS q) b.1|) =
      (∑ j : Fin 9, |bitInt (n6PinRHS p) j.1 - bitInt (n6PinRHS q) j.1|) := by
  intro p q
  have hok := n6_superbalanced_ok
  unfold checkN6Superbalanced at hok
  have hp := (List.all_eq_true.mp hok) p (List.mem_finRange p)
  have hq := (List.all_eq_true.mp hp) q (List.mem_finRange q)
  simp only [beq_iff_eq] at hq
  rw [foldl_add_finRange, foldl_add_finRange] at hq
  have hL : (∑ b : Fin 7, |bitInt (n6PinLHS p) b.1 - bitInt (n6PinLHS q) b.1|) =
      ((∑ b : Fin 7, if ((n6PinLHS p >>> b.1) &&& 1) != ((n6PinLHS q >>> b.1) &&& 1) then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => bitInt_abs_sub_eq (n6PinLHS p) (n6PinLHS q) b.1
  have hR : (∑ j : Fin 9, |bitInt (n6PinRHS p) j.1 - bitInt (n6PinRHS q) j.1|) =
      ((∑ j : Fin 9, if ((n6PinRHS p >>> j.1) &&& 1) != ((n6PinRHS q >>> j.1) &&& 1) then (1 : ℕ) else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => bitInt_abs_sub_eq (n6PinRHS p) (n6PinRHS q) j.1
  rw [hL, hR, hq]

/-- **Soundness Bridge 2 (`checkN6F1` → `IsN6Line14Contraction 1 n6F1`):** -/
theorem checkN6F1_sound : IsN6Line14Contraction 1 n6F1 := by
  have hok := n6_f1_ok
  unfold checkN6F1 at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hpins, hwords⟩ := hok
  refine ⟨?_, ?_, ?_⟩
  · intro w j
    unfold n6F1 bitInt
    split_ifs <;> omega
  · intro p j
    have hp := (List.all_eq_true.mp hpins) p (List.mem_finRange p)
    simp only [beq_iff_eq] at hp
    unfold n6F1
    change bitInt (n6F1Mask (n6PinLHS p)) j.1 = (1 : ℤ) * bitInt (n6PinRHS p) j.1
    rw [hp, one_mul]
  · intro w b
    have hhi_lt : w.1 / 8 < 16 := by omega
    have hlo_lt : w.1 % 8 < 8 := Nat.mod_lt _ (by decide)
    have h1 := (List.all_eq_true.mp hwords) ⟨w.1 / 8, hhi_lt⟩ (List.mem_finRange _)
    have h2 := (List.all_eq_true.mp h1) ⟨w.1 % 8, hlo_lt⟩ (List.mem_finRange _)
    have hw_eq : (w.1 / 8) * 8 + (w.1 % 8) = w.1 := by omega
    rw [hw_eq] at h2
    unfold checkN6F1Word at h2
    rw [Bool.and_eq_true] at h2
    have hb := (List.all_eq_true.mp h2.2) b (List.mem_finRange b)
    simp only [decide_eq_true_eq] at hb
    rw [foldl_add_finRange] at hb
    have hxor_lt : w.1 ^^^ (1 <<< b.1) < 128 := by
      have hw128 : w.1 < 2 ^ 7 := w.2
      have hb128 : 1 <<< b.1 < 2 ^ 7 := by
        fin_cases b <;> decide
      exact Nat.xor_lt_two_pow hw128 hb128
    have hxor_mod : (xorBit7 w b).1 = w.1 ^^^ (1 <<< b.1) := by
      dsimp [xorBit7]; exact Nat.mod_eq_of_lt hxor_lt
    unfold n6F1
    rw [hxor_mod]
    have hsum : (∑ j : Fin 9, |bitInt (n6F1Mask w.1) j.1 - bitInt (n6F1Mask (w.1 ^^^ (1 <<< b.1))) j.1|) =
        ((∑ j : Fin 9, if ((n6F1Mask w.1 >>> j.1) &&& 1) != ((n6F1Mask (w.1 ^^^ (1 <<< b.1)) >>> j.1) &&& 1) then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => bitInt_abs_sub_eq (n6F1Mask w.1) (n6F1Mask (w.1 ^^^ (1 <<< b.1))) j.1
    rw [hsum]
    exact_mod_cast hb

/-- **Soundness Bridge 3 (`checkN6F2` → `IsN6Line14Contraction 2 n6F2`):** -/
theorem checkN6F2_sound : IsN6Line14Contraction 2 n6F2 := by
  have hok := n6_f2_ok
  unfold checkN6F2 at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hpins, hwords⟩ := hok
  refine ⟨?_, ?_, ?_⟩
  · intro w j
    unfold n6F2 tritInt
    have hlt : (n6F2Code w.1 / 3 ^ j.1) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  · intro p j
    have hp := (List.all_eq_true.mp hpins) p (List.mem_finRange p)
    have hj := (List.all_eq_true.mp hp) j (List.mem_finRange j)
    simp only [beq_iff_eq] at hj
    unfold n6F2 tritInt bitInt
    change (((n6F2Code (n6PinLHS p) / 3 ^ j.1) % 3 : ℕ) : ℤ) =
      (2 : ℤ) * (if (n6PinRHS p >>> j.1) &&& 1 = 1 then 1 else 0)
    rw [hj]
    have hbit : (n6PinRHS p >>> j.1) &&& 1 = 0 ∨ (n6PinRHS p >>> j.1) &&& 1 = 1 := by
      have h := Nat.and_le_right (n := n6PinRHS p >>> j.1) (m := 1)
      omega
    rcases hbit with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro w b
    have hhi_lt : w.1 / 8 < 16 := by omega
    have hlo_lt : w.1 % 8 < 8 := Nat.mod_lt _ (by decide)
    have h1 := (List.all_eq_true.mp hwords) ⟨w.1 / 8, hhi_lt⟩ (List.mem_finRange _)
    have h2 := (List.all_eq_true.mp h1) ⟨w.1 % 8, hlo_lt⟩ (List.mem_finRange _)
    have hw_eq : (w.1 / 8) * 8 + (w.1 % 8) = w.1 := by omega
    rw [hw_eq] at h2
    unfold checkN6F2Word at h2
    have hb := (List.all_eq_true.mp h2) b (List.mem_finRange b)
    simp only [decide_eq_true_eq] at hb
    rw [foldl_add_finRange] at hb
    have hxor_lt : w.1 ^^^ (1 <<< b.1) < 128 := by
      have hw128 : w.1 < 2 ^ 7 := w.2
      have hb128 : 1 <<< b.1 < 2 ^ 7 := by
        fin_cases b <;> decide
      exact Nat.xor_lt_two_pow hw128 hb128
    have hxor_mod : (xorBit7 w b).1 = w.1 ^^^ (1 <<< b.1) := by
      dsimp [xorBit7]; exact Nat.mod_eq_of_lt hxor_lt
    unfold n6F2
    rw [hxor_mod]
    have hsum : (∑ j : Fin 9, |tritInt (n6F2Code w.1) j.1 - tritInt (n6F2Code (w.1 ^^^ (1 <<< b.1))) j.1|) =
        ((∑ j : Fin 9,
          if (n6F2Code w.1 / 3 ^ j.1) % 3 ≥ (n6F2Code (w.1 ^^^ (1 <<< b.1)) / 3 ^ j.1) % 3
          then (n6F2Code w.1 / 3 ^ j.1) % 3 - (n6F2Code (w.1 ^^^ (1 <<< b.1)) / 3 ^ j.1) % 3
          else (n6F2Code (w.1 ^^^ (1 <<< b.1)) / 3 ^ j.1) % 3 - (n6F2Code w.1 / 3 ^ j.1) % 3 : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => tritInt_abs_sub_eq (n6F2Code w.1) (n6F2Code (w.1 ^^^ (1 <<< b.1))) j.1
    rw [hsum]
    exact_mod_cast hb

/-- Native 7-party (`0=O, 1=A, 2=B, 3=C, 4=D, 5=E, 6=F`) LHS subsets of `HEIvectors.txt` line 14. -/
def n6L : Fin 7 → Finset (Fin 7)
  | ⟨0, _⟩ => {2, 3}
  | ⟨1, _⟩ => {1, 2, 4}
  | ⟨2, _⟩ => {1, 2, 5}
  | ⟨3, _⟩ => {1, 3, 4}
  | ⟨4, _⟩ => {1, 4, 6}
  | ⟨5, _⟩ => {2, 4, 6}
  | ⟨6, _⟩ => {2, 3, 4, 5}

/-- Native 7-party RHS subsets of `HEIvectors.txt` line 14. -/
def n6R : Fin 9 → Finset (Fin 7)
  | ⟨0, _⟩ => {1}
  | ⟨1, _⟩ => {2}
  | ⟨2, _⟩ => {3}
  | ⟨3, _⟩ => {1, 4}
  | ⟨4, _⟩ => {2, 5}
  | ⟨5, _⟩ => {4, 6}
  | ⟨6, _⟩ => {2, 3, 4}
  | ⟨7, _⟩ => {1, 2, 4, 6}
  | ⟨8, _⟩ => {1, 2, 3, 4, 5}

/-- Recursive bit-packing of `Fin n → Bool` into `ℕ` (`< 2 ^ n`), for O(n) induction on `testBit`. -/
def packBits : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, x => (if x 0 then 1 else 0) + 2 * packBits (fun i => x i.succ)

lemma packBits_lt : ∀ {n : ℕ} (x : Fin n → Bool), packBits x < 2 ^ n
  | 0, _ => by simp [packBits]
  | n + 1, x => by
    have ih := packBits_lt (fun i : Fin n => x i.succ)
    dsimp [packBits]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    split_ifs <;> omega

lemma packBits_testBit : ∀ {n : ℕ} (x : Fin n → Bool) (k : ℕ),
    (packBits x).testBit k = if hk : k < n then x ⟨k, hk⟩ else false
  | 0, _, k => by simp [packBits]
  | n + 1, x, 0 => by
    dsimp [packBits]
    cases hx : x 0 <;> simp [Nat.testBit_zero]
  | n + 1, x, k + 1 => by
    dsimp [packBits]
    have hbit : ((if x 0 then 1 else 0) + 2 * packBits (fun i => x i.succ)).testBit (k + 1) =
        (packBits (fun i => x i.succ)).testBit k := by
      cases x 0
      · simp [Nat.testBit_succ]
      · have hdiv : (1 + 2 * packBits (fun i => x i.succ)) / 2 = packBits (fun i => x i.succ) := by omega
        simp only [↓reduceIte, Nat.testBit_succ, hdiv]
    rw [hbit, packBits_testBit]
    by_cases hk : k < n
    · have hk1 : k + 1 < n + 1 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk1)]
      rfl
    · have hk1 : ¬ (k + 1 < n + 1) := by omega
      rw [dite_eq_right (fun h => absurd h hk), dite_eq_right (fun h => absurd h hk1)]

/-- Pack a Boolean word `Fin 7 → Bool` to its 7-bit index `Fin 128`. -/
def packWord7 (x : Fin 7 → Bool) : Fin 128 :=
  ⟨packBits x, packBits_lt x⟩

lemma packWord7_flipBit (x : Fin 7 → Bool) (b : Fin 7) :
    packWord7 (Phase54ArbitraryN.flipBit x b) = xorBit7 (packWord7 x) b := by
  apply Fin.ext
  have hxor_lt : (packWord7 x).1 ^^^ (1 <<< b.1) < 128 := by
    have h1 : (packWord7 x).1 < 2 ^ 7 := (packWord7 x).2
    have h2 : 1 <<< b.1 < 2 ^ 7 := by fin_cases b <;> decide
    exact Nat.xor_lt_two_pow h1 h2
  have hmod : (xorBit7 (packWord7 x) b).1 = (packWord7 x).1 ^^^ (1 <<< b.1) := by
    dsimp [xorBit7]; exact Nat.mod_eq_of_lt hxor_lt
  apply Nat.eq_of_testBit_eq
  intro k
  rw [hmod, Nat.testBit_xor]
  dsimp [packWord7]
  rw [packBits_testBit, packBits_testBit]
  have h1bit : (1 <<< b.1).testBit k = decide (k = b.1) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hkb : k = b.1
    · subst hkb; simp
    · have hne : b.1 ≠ k := fun h => hkb h.symm
      simp [hkb, hne]
  rw [h1bit]
  by_cases hk : k < 7
  · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk)]
    dsimp [Phase54ArbitraryN.flipBit]
    by_cases hkb : (⟨k, hk⟩ : Fin 7) = b
    · have hkbv : k = b.1 := congrArg Fin.val hkb
      rw [ite_eq_left_of_eq_true _ _ (eq_true hkb)]; simp [hkbv]
    · have hkbv : k ≠ b.1 := fun h => hkb (Fin.ext h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hkb)]; simp [hkbv]
  · have hkbv : k ≠ b.1 := by have := b.2; omega
    rw [dite_eq_right (fun h => absurd h hk), dite_eq_right (fun h => absurd h hk)]
    simp [hkbv]

/-- **Native `Emergence.Counts.Cert` Object for `HEIvectors.txt` Line 14 (Scale 1):**
Directly bridges `n6F1` into the repository's native `Counts.Cert` and `Counts.Cert.sound`
machinery, certifying genuine `RTGraph` holographic entropy validity inside Lean 4! -/
def n6Line14Cert : Counts.Cert n6L n6R (fun _ => 1) (fun _ => 1) (fun _ => True) 1 where
  value x j := ((n6F1Mask (packWord7 x).1) >>> j.1) &&& 1
  pin_mem _ := trivial
  bound x _ j := by
    have h := Nat.and_le_right (n := (n6F1Mask (packWord7 x).1) >>> j.1) (m := 1)
    omega
  boundary c j := by
    have hpinL : (packWord7 (Weighted.pin n6L c)).1 = n6PinLHS c := by
      fin_cases c <;> decide
    have hpinR : ∀ k : Fin 9, Weighted.pin n6R c k = decide (((n6PinRHS c >>> k.1) &&& 1) = 1) := by
      fin_cases c <;> intro k <;> fin_cases k <;> decide
    have hmask : n6F1Mask (n6PinLHS c) = n6PinRHS c := by
      fin_cases c <;> decide
    rw [hpinL, hmask, hpinR j]
    have hbit : (n6PinRHS c >>> j.1) &&& 1 = 0 ∨ (n6PinRHS c >>> j.1) &&& 1 = 1 := by
      have h := Nat.and_le_right (n := n6PinRHS c >>> j.1) (m := 1)
      omega
    rcases hbit with h0 | h1
    · simp [h0]
    · simp [h1]
  contracts x _ y _ := by
    -- Single-bit step bound directly from `checkN6F1_sound`, telescoped across `hammingDist x y`!
    have hstep : ∀ (u : Fin 7 → Bool) (b : Fin 7),
        Counts.l1 (fun (j : Fin 9) => ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1)
          (fun (j : Fin 9) => ((n6F1Mask (packWord7 (Phase54ArbitraryN.flipBit u b)).1) >>> j.1) &&& 1) ≤ 1 := by
      intro u b
      have hf := checkN6F1_sound.2.2 (packWord7 u) b
      rw [packWord7_flipBit]
      have hterm : ∀ j : Fin 9,
          (Nat.dist (((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1)
            (((n6F1Mask (xorBit7 (packWord7 u) b).1) >>> j.1) &&& 1) : ℤ) =
          |n6F1 (packWord7 u) j - n6F1 (xorBit7 (packWord7 u) b) j| := by
        intro j
        unfold n6F1 bitInt
        have ha : ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1 = 0 ∨
            ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1 = 1 := by
          have := Nat.and_le_right (n := (n6F1Mask (packWord7 u).1) >>> j.1) (m := 1); omega
        have hb : ((n6F1Mask (xorBit7 (packWord7 u) b).1) >>> j.1) &&& 1 = 0 ∨
            ((n6F1Mask (xorBit7 (packWord7 u) b).1) >>> j.1) &&& 1 = 1 := by
          have := Nat.and_le_right (n := (n6F1Mask (xorBit7 (packWord7 u) b).1) >>> j.1) (m := 1); omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, Nat.dist]
      have hsumZ : ((Counts.l1 (fun (j : Fin 9) => ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1)
            (fun (j : Fin 9) => ((n6F1Mask (xorBit7 (packWord7 u) b).1) >>> j.1) &&& 1) : ℕ) : ℤ) ≤ 1 := by
        unfold Counts.l1
        rw [Nat.cast_sum]
        simp_rw [hterm]
        exact hf
      exact_mod_cast hsumZ
    have htri : ∀ u v w : Fin 9 → ℕ, Counts.l1 u w ≤ Counts.l1 u v + Counts.l1 v w := by
      intro u v w
      unfold Counts.l1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by unfold Nat.dist; omega
    have hdist_eq : Weighted.distance (fun _ : Fin 7 => (1 : ℕ)) x y = hammingDist x y := by
      unfold Weighted.distance hammingDist
      refine Finset.sum_congr rfl fun b _ => ?_
      cases x b <;> cases y b <;> rfl
    rw [one_mul, hdist_eq]
    suffices h : ∀ d : ℕ, ∀ u v : Fin 7 → Bool, hammingDist u v = d →
        Counts.l1 (fun (j : Fin 9) => ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1)
          (fun (j : Fin 9) => ((n6F1Mask (packWord7 v).1) >>> j.1) &&& 1) ≤ d by
      exact h (hammingDist x y) x y rfl
    intro d
    induction d with
    | zero =>
      intro u v huv
      have heq : u = v := by
        funext b; by_contra hne
        have h1 : 1 ≤ if u b != v b then 1 else 0 := by cases hu : u b <;> cases hv : v b <;> simp_all
        have hpos : 1 ≤ hammingDist u v := le_trans h1
          (Finset.single_le_sum (f := fun b => if u b != v b then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
        omega
      rw [heq]; unfold Counts.l1; simp [Nat.dist_self]
    | succ d ih =>
      intro u v huv
      have hex : ∃ b : Fin 7, u b ≠ v b := by
        by_contra hall; push Not at hall
        have : u = v := funext hall
        rw [this, hammingDist_self] at huv; omega
      obtain ⟨b, hne⟩ := hex
      let u1 := Phase54ArbitraryN.flipBit u b
      have hu1v : hammingDist u1 v = d := by
        have hdiff : hammingDist u v = hammingDist u1 v + 1 := by
          unfold hammingDist
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
          have hrest :
              ∑ j ∈ Finset.univ.erase b, (if u j != v j then 1 else 0) =
              ∑ j ∈ Finset.univ.erase b, (if u1 j != v j then 1 else 0) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
            simp [u1, Phase54ArbitraryN.flipBit, hjb]
          rw [hrest]
          have hb1 : (if u b != v b then 1 else 0) = 1 := by cases hu : u b <;> cases hv : v b <;> simp_all
          have hb2 : (if u1 b != v b then 1 else 0) = 0 := by
            have hub1 : u1 b = !u b := by simp [u1, Phase54ArbitraryN.flipBit]
            rw [hub1]; cases hu : u b <;> cases hv : v b <;> simp_all
          omega
        omega
      have hs : Counts.l1 (fun (j : Fin 9) => ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1)
          (fun (j : Fin 9) => ((n6F1Mask (packWord7 u1).1) >>> j.1) &&& 1) ≤ 1 := hstep u b
      have hr := ih u1 v hu1v
      have ht := htri (fun (j : Fin 9) => ((n6F1Mask (packWord7 u).1) >>> j.1) &&& 1)
        (fun (j : Fin 9) => ((n6F1Mask (packWord7 u1).1) >>> j.1) &&& 1)
        (fun (j : Fin 9) => ((n6F1Mask (packWord7 v).1) >>> j.1) &&& 1)
      omega

/-- **Formal RT Graph Holographic Validity of `HEIvectors.txt` Line 14 (`REV-55-01` Closed):**
For EVERY 7-party (6 parties `A..F` + purifier `O`) holographic RT graph `g : RTGraph 7 t b`,
`∑ j : Fin 9, g.entropy (n6R j) ≤ ∑ i : Fin 7, g.entropy (n6L i)`. -/
theorem n6_line14_rt_graph_valid {t b : ℕ} (g : RTGraph 7 t b) :
    ∑ j : Fin 9, g.entropy (n6R j) ≤ ∑ i : Fin 7, g.entropy (n6L i) := by
  have h := n6Line14Cert.sound (by decide) g (Weighted.full_covered g n6L)
  simpa using h

/-- **Historic Sharp `N = 6` Superbalanced `FH-02` Theorem (`HEIvectors.txt` Line 14, Checker Form):**
Preserved compatible interface alongside `n6_line14_superbalanced_fh02_witness_complete` (which
bridges all Boolean checkers to the full mathematical `Prop`s and `RTGraph` validity). -/
theorem n6_line14_superbalanced_fh02_witness :
    checkN6Superbalanced = true ∧
    checkN6F1 = true ∧
    checkN6F2 = true ∧
    (xorBit7 ⟨3, by decide⟩ ⟨3, by decide⟩ = ⟨11, by decide⟩) ∧
    (∀ j : Fin 9, n6F2 ⟨3, by decide⟩ j = n6F2 ⟨11, by decide⟩ j) ∧
    (∀ f : Fin 128 → Fin 9 → ℤ, IsN6Line14Contraction 1 f →
      ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| = 1) := by
  refine ⟨n6_superbalanced_ok, n6_f1_ok, n6_f2_ok, by decide, ?_, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro f hf
    -- Edge upper bound on `(3, 11)`: `∑ |f 3 - f 11| ≤ 1`
    have hedge_le : ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| ≤ 1 := by
      simpa [xorBit7] using l1_step_bound hf ⟨3, by decide⟩ ⟨3, by decide⟩
    -- Geodesic 1: `pin 0 (0) --bit 0--> 1 --bit 1--> 3` (2 steps) and
    -- `3 --bit 2--> 7 --bit 5--> 39 --bit 6--> 103 (pin B)` (3 steps):
    have h0_3 : ∑ j : Fin 9, |f ⟨0, by decide⟩ j - f ⟨3, by decide⟩ j| ≤ 2 := by
      have s1 : ∑ j : Fin 9, |f ⟨0, by decide⟩ j - f ⟨1, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨0, by decide⟩ ⟨0, by decide⟩
      have s2 : ∑ j : Fin 9, |f ⟨1, by decide⟩ j - f ⟨3, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨1, by decide⟩ ⟨1, by decide⟩
      linarith [l1_tri9 (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨3, by decide⟩)]
    have h3_103 : ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨103, by decide⟩ j| ≤ 3 := by
      have s1 : ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨7, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨3, by decide⟩ ⟨2, by decide⟩
      have s2 : ∑ j : Fin 9, |f ⟨7, by decide⟩ j - f ⟨39, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨7, by decide⟩ ⟨5, by decide⟩
      have s3 : ∑ j : Fin 9, |f ⟨39, by decide⟩ j - f ⟨103, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨39, by decide⟩ ⟨6, by decide⟩
      have t1 := l1_tri9 (f ⟨3, by decide⟩) (f ⟨7, by decide⟩) (f ⟨39, by decide⟩)
      have t2 := l1_tri9 (f ⟨3, by decide⟩) (f ⟨39, by decide⟩) (f ⟨103, by decide⟩)
      linarith
    -- Pin values at `0` (`000000000`) and `103` (`466`, weight `5`):
    have hpin0 : ∀ j : Fin 9, f ⟨0, by decide⟩ j = 0 := by
      intro j
      have hp := hf.2.1 ⟨0, by decide⟩ j
      simpa [n6PinLHS, n6PinRHS, bitInt] using hp
    have hpin103 : ∀ j : Fin 9, f ⟨103, by decide⟩ j = bitInt 466 j.1 := by
      intro j
      have hp := hf.2.1 ⟨2, by decide⟩ j
      simpa [n6PinLHS, n6PinRHS] using hp
    -- Since `0 ≤ f 3 j ≤ 1`, `|0 - f 3 j| = f 3 j` and `|f 3 j - f 103 j| ≥ f 103 j - f 3 j`!
    have hsum3_le : ∑ j : Fin 9, f ⟨3, by decide⟩ j ≤ 2 := by
      have heq : ∑ j : Fin 9, |f ⟨0, by decide⟩ j - f ⟨3, by decide⟩ j| = ∑ j : Fin 9, f ⟨3, by decide⟩ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hpin0 j, zero_sub, abs_neg, abs_of_nonneg (hf.1 ⟨3, by decide⟩ j).1]
      linarith
    have hsum3_ge : 2 ≤ ∑ j : Fin 9, f ⟨3, by decide⟩ j := by
      have hsub : ∑ j : Fin 9, (f ⟨103, by decide⟩ j - f ⟨3, by decide⟩ j) ≤
          ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨103, by decide⟩ j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : f ⟨103, by decide⟩ j - f ⟨3, by decide⟩ j = -(f ⟨3, by decide⟩ j - f ⟨103, by decide⟩ j) := by ring
        rw [h1]; exact neg_le_abs _
      have h103_sum : ∑ j : Fin 9, f ⟨103, by decide⟩ j = 5 := by
        simp_rw [hpin103]; decide
      rw [Finset.sum_sub_distrib, h103_sum] at hsub
      linarith
    have hsum3_eq : ∑ j : Fin 9, f ⟨3, by decide⟩ j = 2 := by omega
    -- Geodesic 2: `pin 30 (A) --bit 4--> 14 --bit 2--> 10 --bit 0--> 11` (3 steps) and
    -- `11 --bit 1--> 9 --bit 6--> 73 (pin C)` (2 steps):
    have h30_11 : ∑ j : Fin 9, |f ⟨30, by decide⟩ j - f ⟨11, by decide⟩ j| ≤ 3 := by
      have s1 : ∑ j : Fin 9, |f ⟨30, by decide⟩ j - f ⟨14, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨30, by decide⟩ ⟨4, by decide⟩
      have s2 : ∑ j : Fin 9, |f ⟨14, by decide⟩ j - f ⟨10, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨14, by decide⟩ ⟨2, by decide⟩
      have s3 : ∑ j : Fin 9, |f ⟨10, by decide⟩ j - f ⟨11, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨10, by decide⟩ ⟨0, by decide⟩
      have t1 := l1_tri9 (f ⟨30, by decide⟩) (f ⟨14, by decide⟩) (f ⟨10, by decide⟩)
      have t2 := l1_tri9 (f ⟨30, by decide⟩) (f ⟨10, by decide⟩) (f ⟨11, by decide⟩)
      linarith
    have h11_73 : ∑ j : Fin 9, |f ⟨11, by decide⟩ j - f ⟨73, by decide⟩ j| ≤ 2 := by
      have s1 : ∑ j : Fin 9, |f ⟨11, by decide⟩ j - f ⟨9, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨11, by decide⟩ ⟨1, by decide⟩
      have s2 : ∑ j : Fin 9, |f ⟨9, by decide⟩ j - f ⟨73, by decide⟩ j| ≤ 1 := by
        simpa [xorBit7] using l1_step_bound hf ⟨9, by decide⟩ ⟨6, by decide⟩
      linarith [l1_tri9 (f ⟨11, by decide⟩) (f ⟨9, by decide⟩) (f ⟨73, by decide⟩)]
    have hpin30 : ∀ j : Fin 9, f ⟨30, by decide⟩ j = bitInt 393 j.1 := by
      intro j; have hp := hf.2.1 ⟨1, by decide⟩ j; simpa [n6PinLHS, n6PinRHS] using hp
    have hpin73 : ∀ j : Fin 9, f ⟨73, by decide⟩ j = bitInt 324 j.1 := by
      intro j; have hp := hf.2.1 ⟨3, by decide⟩ j; simpa [n6PinLHS, n6PinRHS] using hp
    have hd30_73 : ∑ j : Fin 9, |f ⟨30, by decide⟩ j - f ⟨73, by decide⟩ j| = 5 := by
      simp_rw [hpin30, hpin73]; decide
    have htri_30_73 := l1_tri9 (f ⟨30, by decide⟩) (f ⟨11, by decide⟩) (f ⟨73, by decide⟩)
    -- Therefore `∑ |f 30 - f 11| = 3` (EXACT!)!
    have h30_11_eq : ∑ j : Fin 9, |f ⟨30, by decide⟩ j - f ⟨11, by decide⟩ j| = 3 := by omega
    -- Parity: for any integers `a, b`, `|a - b| ≡ a - b (mod 2)`!
    have habs_mod2 : ∀ a b : ℤ, (|a - b| - (a - b)) % 2 = 0 := by
      intro a b
      rcases le_or_gt 0 (a - b) with hge | hlt
      · rw [abs_of_nonneg hge]; omega
      · rw [abs_of_neg hlt]; omega
    have hsum_mod2 : ∀ u v : Fin 9 → ℤ,
        ((∑ j : Fin 9, |u j - v j|) - ((∑ j : Fin 9, u j) - (∑ j : Fin 9, v j))) % 2 = 0 := by
      intro u v
      have hrew : (∑ j : Fin 9, |u j - v j|) - ((∑ j : Fin 9, u j) - (∑ j : Fin 9, v j)) =
          ∑ j : Fin 9, (|u j - v j| - (u j - v j)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      rw [hrew]
      have hdvd : ∀ S : Finset (Fin 9), (2 : ℤ) ∣ ∑ j ∈ S, (|u j - v j| - (u j - v j)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact dvd_add (Int.dvd_of_emod_eq_zero (habs_mod2 (u a) (v a))) ih
      exact Int.emod_eq_zero_of_dvd (hdvd Finset.univ)
    have h30_sum : ∑ j : Fin 9, f ⟨30, by decide⟩ j = 4 := by
      simp_rw [hpin30]; decide
    have hmod_11 := hsum_mod2 (f ⟨30, by decide⟩) (f ⟨11, by decide⟩)
    rw [h30_11_eq, h30_sum] at hmod_11
    -- So `∑ f 11 ≡ 1 (mod 2)` while `∑ f 3 = 2` (even)!
    have hmod_edge := hsum_mod2 (f ⟨3, by decide⟩) (f ⟨11, by decide⟩)
    rw [hsum3_eq] at hmod_edge
    have hge0 : 0 ≤ ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    omega

/-- **Complete Bridged `N = 6` Superbalanced `FH-02` Theorem (`REV-55-01` Fully Closed):**
Proves ALL mathematical `Prop`s directly in Lean 4 without any unbridged Boolean-checker gap:
1. Exact 21/21 Bell-pair superbalance on `n6PinLHS` / `n6PinRHS`,
2. `IsN6Line14Contraction 1 n6F1` (nonempty integer scale-1 fiber `P_{Z,1}`),
3. `IsN6Line14Contraction 2 n6F2` with `∀ j, n6F2 3 j = n6F2 11 j` (strict rational slack `1` on edge `(3, 11)`),
4. Universal scale-1 integer tightness: `∀ f, IsN6Line14Contraction 1 f → ∑ j, |f 3 j - f 11 j| = 1`,
5. Genuine `RTGraph` holographic entropy validity (`∀ t b (g : RTGraph 7 t b), ∑ j, g.entropy (n6R j) ≤ ∑ i, g.entropy (n6L i)`).
(Extreme 63-dim facet status in `HEC_6` rests on the external published catalogue `HEIvectors.txt` line 14, `arXiv:2309.06296`.) -/
theorem n6_line14_superbalanced_fh02_witness_complete :
    (∀ p q : Fin 7,
      (∑ b : Fin 7, |bitInt (n6PinLHS p) b.1 - bitInt (n6PinLHS q) b.1|) =
      (∑ j : Fin 9, |bitInt (n6PinRHS p) j.1 - bitInt (n6PinRHS q) j.1|)) ∧
    IsN6Line14Contraction 1 n6F1 ∧
    IsN6Line14Contraction 2 n6F2 ∧
    (xorBit7 ⟨3, by decide⟩ ⟨3, by decide⟩ = ⟨11, by decide⟩) ∧
    (∀ j : Fin 9, n6F2 ⟨3, by decide⟩ j = n6F2 ⟨11, by decide⟩ j) ∧
    (∀ f : Fin 128 → Fin 9 → ℤ, IsN6Line14Contraction 1 f →
      ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| = 1) ∧
    (∀ (t b : ℕ) (g : RTGraph 7 t b),
      ∑ j : Fin 9, g.entropy (n6R j) ≤ ∑ i : Fin 7, g.entropy (n6L i)) :=
  ⟨checkN6Superbalanced_sound, checkN6F1_sound, checkN6F2_sound,
   n6_line14_superbalanced_fh02_witness.2.2.2.1,
   n6_line14_superbalanced_fh02_witness.2.2.2.2.1,
   n6_line14_superbalanced_fh02_witness.2.2.2.2.2,
   fun _ _ g => n6_line14_rt_graph_valid g⟩

end SharpN6FH02Witness

/-! ## Section 6: Cross-Phase Theorem Synthesis — Tree Gluing + Modular Separator Projections -/

section ModularTreeGluingSynthesis

/-- **Cross-Phase Theorem Synthesis (Tree Gluing + Modular Separator Residue Projections):**
Combines `Phase54ArbitraryN.tree_gluing_arbitrary_tree` with modular separator projections:
1. *(Necessity / Modular Obstruction)* For ANY finite family of regions `R : Fin (n + 1) → Set V`
   with local feasible sets `F i : Set (V → ℤ)` and any modulus `m : ℤ`, if two regions `a, b`
   share a separator vertex `v ∈ R a ∩ R b` whose local modular projections
   `{f v % m | f ∈ F a}` and `{f v % m | f ∈ F b}` are disjoint, then NO global simultaneous
   solution exists (even when every individual region `F i` is nonempty!).
2. *(Abstract Witness `syn_two_region_local_k1_global_k2`)* Minimal 3-vertex scalar set-system
   instantiation of `tree_gluing_modular_separator_obstruction` + `tree_gluing_arbitrary_tree`.
3. *(Concrete `[0, s] × [0, s]` `ℓ₁`-Contraction Witness `syn_l1_contraction_local_k1_global_k2`, `REV-55-02` Closed)*
   Genuine 5-vertex, 2-coordinate `ℓ₁`-contraction 2-region system (`R0 = {p00, p11, v}`,
   `R1 = {p10, p01, v}`): both regions admit scale-1 `ℓ₁`-contractions, their mod-2 coordinate-sum
   separator projections `{1}` and `{0}` are disjoint (forbidding any global scale-1 contraction),
   and at scale `2`, `tree_gluing_arbitrary_tree` glues local scale-2 contractions into a global
   scale-2 `ℓ₁`-contraction. -/
theorem tree_gluing_modular_separator_obstruction
    {V : Type*} (n : ℕ) (R : Fin (n + 1) → Set V)
    (F : Fin (n + 1) → Set (V → ℤ))
    (m : ℤ) (a b : Fin (n + 1)) (v : V) (hva : v ∈ R a) (hvb : v ∈ R b)
    (hdisj : ∀ fa ∈ F a, ∀ fb ∈ F b, fa v % m ≠ fb v % m) :
    ¬ ∃ g : V → ℤ, ∀ i : Fin (n + 1), ∃ fi ∈ F i, ∀ u ∈ R i, g u = fi u := by
  rintro ⟨g, hg⟩
  obtain ⟨fa, hfa_mem, hfa_eq⟩ := hg a
  obtain ⟨fb, hfb_mem, hfb_eq⟩ := hg b
  have h1 : g v = fa v := hfa_eq v hva
  have h2 : g v = fb v := hfb_eq v hvb
  have heq : fa v = fb v := h1.symm.trans h2
  exact hdisj fa hfa_mem fb hfb_mem (congrArg (· % m) heq)

/-- **Abstract 3-Vertex Set-System Synthesis Witness:**
Minimal 3-vertex scalar set-system instantiating `tree_gluing_modular_separator_obstruction`
(disjoint mod-2 separator projections `{0}` vs `{1}`) alongside `tree_gluing_arbitrary_tree`. -/
theorem syn_two_region_local_k1_global_k2 :
    let R : Fin 2 → Set (Fin 3) := fun i => if i = 0 then {0, 1} else {1, 2}
    let F1 : Fin 2 → Set (Fin 3 → ℤ) := fun i =>
      if i = 0 then {f | f 0 = 0 ∧ (f 1 = 0 ∨ f 1 = 2)}
      else {f | f 2 = 0 ∧ f 1 = 1}
    let F2 : Fin 2 → Set (Fin 3 → ℤ) := fun i =>
      if i = 0 then {f | f 0 = 0 ∧ 0 ≤ f 1 ∧ f 1 ≤ 2}
      else {f | f 2 = 0 ∧ f 1 = 2}
    (∀ i : Fin 2, ∃ fi ∈ F1 i, True) ∧
    (¬ ∃ g : Fin 3 → ℤ, ∀ i : Fin 2, ∃ fi ∈ F1 i, ∀ u ∈ R i, g u = fi u) ∧
    (∃ g : Fin 3 → ℤ, ∀ i : Fin 2, ∃ fi ∈ F2 i, ∀ u ∈ R i, g u = fi u) := by
  intro R F1 F2
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨fun _ => 0, by simp [F1], trivial⟩
    · exact ⟨fun u => if u = 1 then 1 else 0, by simp [F1], trivial⟩
  · refine tree_gluing_modular_separator_obstruction 1 R F1 2 0 1 1 (by simp [R]) (by simp [R]) ?_
    intro fa hfa fb hfb
    simp only [F1, ↓reduceIte, Set.mem_ofPred_eq] at hfa
    simp only [F1, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Set.mem_ofPred_eq] at hfb
    rcases hfa.2 with h0 | h2 <;> omega
  · -- Positive scale-2 gluing directly via `Phase54ArbitraryN.tree_gluing_arbitrary_tree`!
    let parent : Fin 2 → Fin 2 := fun _ => 0
    let f2loc : Fin 2 → Fin 3 → ℤ := fun _ u => if u = 1 then 2 else 0
    have decR : ∀ i : Fin 2, DecidablePred (· ∈ R i) := fun i u => by
      dsimp only [R]
      split_ifs
      · exact inferInstanceAs (Decidable (u ∈ ({0, 1} : Set (Fin 3))))
      · exact inferInstanceAs (Decidable (u ∈ ({1, 2} : Set (Fin 3))))
    obtain ⟨g, hg⟩ :=
      @tree_gluing_arbitrary_tree (Fin 3) ℤ 1 R decR parent
        (fun i hi => by fin_cases i <;> simp [parent] at hi ⊢)
        (fun i j hji u huj hui => by
          fin_cases i <;> fin_cases j <;> simp at hji
          simpa [parent] using huj)
        f2loc
        (fun _ _ _ _ _ => rfl)
    refine ⟨g, fun i => ⟨f2loc i, ?_, hg i⟩⟩
    fin_cases i <;> simp [F2, f2loc]

/-- **Concrete `[0, s] × [0, s]` `ℓ₁`-Contraction Two-Region Synthesis Theorem (`REV-55-02` Closed):**
On 5 vertices `Fin 5` (`0 = p_{00}`, `1 = p_{11}`, `2 = p_{10}`, `3 = p_{01}`, `4 = v` shared separator)
with box `[0, s] × [0, s]` and 2-region cover `R 0 = {0, 1, 4}`, `R 1 = {2, 3, 4}`:
- Region `0` enforces pins `f 0 = (0, 0)`, `f 1 = (s, s)` and `ℓ₁`-contraction edges `d₁(f 0, f 4) ≤ s`, `d₁(f 1, f 4) ≤ s`,
- Region `1` enforces pins `f 2 = (s, 0)`, `f 3 = (0, s)` and `ℓ₁`-contraction edges `d₁(f 2, f 4) ≤ s`, `d₁(f 3, f 4) ≤ s`.
Proves simultaneously:
1. Both `R 0` and `R 1` admit genuine scale-1 integer `ℓ₁`-contractions (`f 4 = (1, 0)` on `R 0`; `f 4 = (0, 0)` on `R 1`),
2. No global scale-1 integer `ℓ₁`-contraction exists (derived directly via `tree_gluing_modular_separator_obstruction`
   on the coordinate-sum projection `u ↦ f u 0 + f u 1`, whose mod-2 separator images are `{1}` on `R 0` vs `{0}` on `R 1`),
3. At scale `s = 2`, `Phase54ArbitraryN.tree_gluing_arbitrary_tree` glues matching local scale-2 `ℓ₁`-contractions
   (`f 4 = (1, 1)`) into a single global scale-2 `ℓ₁`-contraction `g : Fin 5 → Fin 2 → ℤ`! -/
theorem syn_l1_contraction_local_k1_global_k2 :
    let IsReg0 (s : ℤ) (f : Fin 5 → Fin 2 → ℤ) : Prop :=
      (∀ u j, 0 ≤ f u j ∧ f u j ≤ s) ∧
      f 0 0 = 0 ∧ f 0 1 = 0 ∧ f 1 0 = s ∧ f 1 1 = s ∧
      (|f 4 0 - f 0 0| + |f 4 1 - f 0 1| ≤ s) ∧
      (|f 4 0 - f 1 0| + |f 4 1 - f 1 1| ≤ s)
    let IsReg1 (s : ℤ) (f : Fin 5 → Fin 2 → ℤ) : Prop :=
      (∀ u j, 0 ≤ f u j ∧ f u j ≤ s) ∧
      f 2 0 = s ∧ f 2 1 = 0 ∧ f 3 0 = 0 ∧ f 3 1 = s ∧
      (|f 4 0 - f 2 0| + |f 4 1 - f 2 1| ≤ s) ∧
      (|f 4 0 - f 3 0| + |f 4 1 - f 3 1| ≤ s)
    (∃ f0, IsReg0 1 f0) ∧
    (∃ f1, IsReg1 1 f1) ∧
    (¬ ∃ g : Fin 5 → Fin 2 → ℤ, IsReg0 1 g ∧ IsReg1 1 g) ∧
    (∃ g : Fin 5 → Fin 2 → ℤ, IsReg0 2 g ∧ IsReg1 2 g) := by
  intro IsReg0 IsReg1
  let R : Fin 2 → Set (Fin 5) := fun i => if i = 0 then {0, 1, 4} else {2, 3, 4}
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Local scale-1 witness on R0: v = (1, 0)
    refine ⟨fun u j =>
      if u = 0 then 0 else if u = 1 then 1 else if u = 4 then (if j = 0 then 1 else 0) else 0, ?_⟩
    refine ⟨fun u j => by fin_cases u <;> fin_cases j <;> decide,
      rfl, rfl, rfl, rfl, by decide, by decide⟩
  · -- Local scale-1 witness on R1: v = (0, 0)
    refine ⟨fun u j =>
      if u = 2 then (if j = 0 then 1 else 0) else if u = 3 then (if j = 1 then 1 else 0) else 0, ?_⟩
    refine ⟨fun u j => by fin_cases u <;> fin_cases j <;> decide,
      rfl, rfl, rfl, rfl, by decide, by decide⟩
  · -- Global scale-1 impossibility via `tree_gluing_modular_separator_obstruction` on coordinate sums!
    let Fsum : Fin 2 → Set (Fin 5 → ℤ) := fun i =>
      if i = 0 then {h | ∃ f, IsReg0 1 f ∧ ∀ u, h u = f u 0 + f u 1}
      else {h | ∃ f, IsReg1 1 f ∧ ∀ u, h u = f u 0 + f u 1}
    have hno : ¬ ∃ h : Fin 5 → ℤ, ∀ i : Fin 2, ∃ fi ∈ Fsum i, ∀ u ∈ R i, h u = fi u := by
      refine tree_gluing_modular_separator_obstruction 1 R Fsum 2 0 1 4 (by simp [R]) (by simp [R]) ?_
      intro fa hfa fb hfb
      simp only [Fsum, ↓reduceIte, Set.mem_ofPred_eq] at hfa
      simp only [Fsum, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Set.mem_ofPred_eq] at hfb
      obtain ⟨f0, hf0, hfa_eq⟩ := hfa
      obtain ⟨f1, hf1, hfb_eq⟩ := hfb
      -- On R0 (scale 1): `f0 4 0, f0 4 1 ∈ [0, 1]` and `|f0 4 0| + |f0 4 1| ≤ 1` and `|f0 4 0 - 1| + |f0 4 1 - 1| ≤ 1`
      -- forces `f0 4 0 + f0 4 1 = 1` (odd!).
      have h0_sum : f0 4 0 + f0 4 1 = 1 := by
        obtain ⟨hbox, hp00, hp01, hp10, hp11, he0, he1⟩ := hf0
        have hb0 := hbox 4 0; have hb1 := hbox 4 1
        rw [hp00, hp01, sub_zero, sub_zero, abs_of_nonneg hb0.1, abs_of_nonneg hb1.1] at he0
        rw [hp10, hp11, abs_of_nonpos (by omega), abs_of_nonpos (by omega)] at he1
        omega
      -- On R1 (scale 1): `|f1 4 0 - 1| + |f1 4 1| ≤ 1` and `|f1 4 0| + |f1 4 1 - 1| ≤ 1`
      -- forces `f1 4 0 = f1 4 1`, so `f1 4 0 + f1 4 1 = 2 * f1 4 0` (even!).
      have h1_eq : f1 4 0 = f1 4 1 := by
        obtain ⟨hbox, hp20, hp21, hp30, hp31, he2, he3⟩ := hf1
        have hb0 := hbox 4 0; have hb1 := hbox 4 1
        rw [hp20, hp21, sub_zero, abs_of_nonpos (by omega), abs_of_nonneg hb1.1] at he2
        rw [hp30, hp31, sub_zero, abs_of_nonneg hb0.1, abs_of_nonpos (by omega)] at he3
        omega
      rw [hfa_eq 4, hfb_eq 4, h0_sum, h1_eq]
      omega
    rintro ⟨g, hg0, hg1⟩
    apply hno
    refine ⟨fun u => g u 0 + g u 1, fun i => ?_⟩
    fin_cases i
    · exact ⟨fun u => g u 0 + g u 1, by simp [Fsum]; exact ⟨g, hg0, fun _ => rfl⟩, fun _ _ => rfl⟩
    · exact ⟨fun u => g u 0 + g u 1, by simp [Fsum]; exact ⟨g, hg1, fun _ => rfl⟩, fun _ _ => rfl⟩
  · -- Positive scale-2 gluing directly via `Phase54ArbitraryN.tree_gluing_arbitrary_tree`!
    let parent : Fin 2 → Fin 2 := fun _ => 0
    let f2loc : Fin 2 → Fin 5 → (Fin 2 → ℤ) := fun i u j =>
      if i = 0 then
        if u = 0 then 0 else if u = 1 then 2 else if u = 4 then 1 else 0
      else
        if u = 2 then (if j = 0 then 2 else 0) else if u = 3 then (if j = 1 then 2 else 0)
        else if u = 4 then 1 else 0
    have decR : ∀ i : Fin 2, DecidablePred (· ∈ R i) := fun i u => by
      dsimp only [R]
      split_ifs
      · exact inferInstanceAs (Decidable (u ∈ ({0, 1, 4} : Set (Fin 5))))
      · exact inferInstanceAs (Decidable (u ∈ ({2, 3, 4} : Set (Fin 5))))
    obtain ⟨g, hg⟩ :=
      @tree_gluing_arbitrary_tree (Fin 5) (Fin 2 → ℤ) 1 R decR parent
        (fun i hi => by fin_cases i <;> simp [parent] at hi ⊢)
        (fun i j hji u huj hui => by
          fin_cases i <;> fin_cases j <;> simp at hji
          simpa [parent] using huj)
        f2loc
        (fun i hi u hup hui => by
          fin_cases i
          · simp at hi
          · simp only [parent, R, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hup hui
            have hu4 : u = 4 := by rcases hup with rfl | rfl | rfl <;> rcases hui with h | h | h <;> first | rfl | cases h
            subst hu4; funext j; rfl)
    have hg0 : g 0 = f2loc 0 0 := hg 0 0 (by simp [R])
    have hg1 : g 1 = f2loc 0 1 := hg 0 1 (by simp [R])
    have hg2 : g 2 = f2loc 1 2 := hg 1 2 (by simp [R])
    have hg3 : g 3 = f2loc 1 3 := hg 1 3 (by simp [R])
    have hg4 : g 4 = f2loc 0 4 := hg 0 4 (by simp [R])
    have hbox_g : ∀ u j, 0 ≤ g u j ∧ g u j ≤ 2 := by
      intro u j
      fin_cases u
      · change 0 ≤ g 0 j ∧ g 0 j ≤ 2; rw [hg0]; fin_cases j <;> decide
      · change 0 ≤ g 1 j ∧ g 1 j ≤ 2; rw [hg1]; fin_cases j <;> decide
      · change 0 ≤ g 2 j ∧ g 2 j ≤ 2; rw [hg2]; fin_cases j <;> decide
      · change 0 ≤ g 3 j ∧ g 3 j ≤ 2; rw [hg3]; fin_cases j <;> decide
      · change 0 ≤ g 4 j ∧ g 4 j ≤ 2; rw [hg4]; fin_cases j <;> decide
    refine ⟨g, ?_, ?_⟩
    · refine ⟨hbox_g, by rw [hg0]; rfl, by rw [hg0]; rfl, by rw [hg1]; rfl, by rw [hg1]; rfl,
        by rw [hg4, hg0]; decide, by rw [hg4, hg1]; decide⟩
    · refine ⟨hbox_g, by rw [hg2]; rfl, by rw [hg2]; rfl, by rw [hg3]; rfl, by rw [hg3]; rfl,
        by rw [hg4, hg2]; decide, by rw [hg4, hg3]; decide⟩

end ModularTreeGluingSynthesis

end Emergence.Phase55ArithmeticResidues
