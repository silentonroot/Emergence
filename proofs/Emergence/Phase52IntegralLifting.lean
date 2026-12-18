module

public import Emergence.Phase51ArithmeticCompletion
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Phase LII (Phase 52): Span-Lattice Period Identity, Concrete `F7` `C_3` Active-Height Bridge & Lattice-Preserving Elimination

Formally verifies the foundational Lean theorems of Project Emergence Phase LII:

1. **Section 1 — Span-Lattice Period Identity & Relative-Interior Translation:**
   - `exists_relint_lattice_point`: Under finite rational polyhedrality `C = {v ∈ V | ∀ i : I, 0 ≤ sQ i v}`
     and lattice compatibility `∀ v ∈ C, ∃ m > 0, (m : ℚ) • v ∈ L`, any positive-height lattice point
     yields a positive-height relative-interior lattice point `v ∈ C ∩ L`.
   - `mem_span_cone_iff_implicit_eq`: `x ∈ span_ℚ C ↔ ∀ i, (∀ w ∈ C, sQ i w = 0) → sQ i x = 0`.
   - `lattice_inter_span_eq_diff`: `L ∩ span_ℚ C = (C ∩ L) - (C ∩ L)` (with both summands having
     strictly positive height) and `x ∈ L ∩ span_ℚ C ↔ Slack.flat s x`.
   - `span_to_active_dir_shift`: Adding a nonnegative multiple of the height-zero interiorizing vector
     `w0 = h(R) • v - h(v) • R` maps any `x ∈ L ∩ span_ℚ C` into `Active.dir s R` while preserving
     height identically, establishing `h(L ∩ span_ℚ C) = h(D_R) = qℤ` even when `L ∩ span_ℚ C ≠ D_R`.
   - `lattice_incompat_counterexample`: Explicit counterexample on `ℚ^3` (`C = {h ≥ 0, x ≥ 0, y ≥ 0, x+y ≤ h}`,
     `L = ℤ(2,0,0) + ℤ(1,1,-1)`) proving why lattice compatibility is essential: `C ∩ L = ℕ(2,0,0)` has
     period `2`, yet `(1,1,-1) ∈ L ∩ span_ℚ C` has height `1`.

2. **Section 2 — Concrete Indexed `C_3`-Equivariant `F7` Active-Height Bridge (Closing Phase LI Caveat #2):**
   - `C3Lift`: The concrete `AddSubgroup (NativeTail.Lift (Fin 20) 24)` of `C_3`-equivariant integer lifts,
     with indexed row system `sC3` and height `hC3` (no expansion of millions of rows).
   - `c3_decode`: Exact bidirectional correspondence `k ∈ levels sC3 hC3 ↔ ∃ C : Cert ... k, C.Equivariant rot rho`.
   - `c3_dir_edge_l1_iff`: Exact characterization of the `2^24` sign rows of an active edge `(x, y)` in
     `Active.dir sC3 R z`: nonzero reference differences linearize with their sign while zero-difference
     ties retain `|z x j - z y j|`.
   - `f7_c3_active_height_end_to_end`: End-to-end concrete decision theorem wiring `h4` and ANY
     positive-height feasible `C_3`-equivariant reference `R : C3Lift` (including `V` at scale 12 and
     `W` at scale 24) directly through `Active.height`, `f7_c3_period_eq_three_mul`, and
     `height_3_6_period_decision` to `q(F7) ∈ {1, 2, 4}` and `k_min(F7) = 4`.

3. **Section 3 — Lattice-Preserving Elimination & Outer-Lattice Period Soundness:**
   - `nonunit_pivot_elim_sound`: Eliminating a variable with nonunit pivot `p ≠ 0` preserves both the
     scaled residual equation and the divisibility congruence `p ∣ (k * r - ∑ c_j * x_j)`.
   - `outer_lattice_divisibility_transfer`: Divisibility on any certified relaxation transfers to the true period `q`.
-/

@[expose] public section

namespace Emergence.Phase52IntegralLifting

open Finset BigOperators Emergence.Weighted Emergence.Counts Emergence.F7
open Emergence.Slack Emergence.Active Emergence.NativeTail Emergence.NativeMinor
open Emergence.Phase49Backlog Emergence.Phase51ArithmeticCompletion

/-! ## Section 1: Span-Lattice Period Identity & Relative-Interior Translation -/

section SpanLattice

variable {V I : Type} [AddCommGroup V] [Module ℚ V] [Fintype I]
variable (L : AddSubgroup V) (sQ : I → V →ₗ[ℚ] ℚ)
variable (s : I → L →+ ℤ) (h : L →+ ℤ)

/-- The homogeneous rational polyhedral cone `{v ∈ V | ∀ i, 0 ≤ sQ i v}`. -/
def RatCone (sQ : I → V →ₗ[ℚ] ℚ) : Set V :=
  {v : V | ∀ i : I, 0 ≤ sQ i v}

/-- `sQ` extends `s` from `L` to `V`. -/
def ExtendsInt (L : AddSubgroup V) (fQ : V →ₗ[ℚ] ℚ) (f : L →+ ℤ) : Prop :=
  ∀ x : L, fQ x = (f x : ℚ)

/-- Lattice compatibility with `C`: every rational cone point scales by a positive integer into `L`. -/
def LatticeCompat (L : AddSubgroup V) (C : Set V) : Prop :=
  ∀ v ∈ C, ∃ m : ℕ, 0 < m ∧ (m : ℚ) • v ∈ L

omit [Fintype I] in
lemma feasible_iff_mem_ratCone
    (hs : ∀ i, ExtendsInt L (sQ i) (s i)) (x : L) :
    feasible s x ↔ (x : V) ∈ RatCone sQ := by
  constructor
  · intro hx i
    rw [hs i x]
    exact_mod_cast hx i
  · intro hx i
    have hi := hx i
    rw [hs i x] at hi
    exact_mod_cast hi

/-- **Relative-Interior Lattice Point Existence:**
Under finite rational polyhedrality and lattice compatibility, any positive-height lattice point
`u0 ∈ C ∩ L` upgrades to a positive-height relative-interior lattice point `v ∈ C ∩ L` strictly
positive on every non-implicit-equality row of `C`. -/
theorem exists_relint_lattice_point
    (hs : ∀ i, ExtendsInt L (sQ i) (s i))
    (hnn : ∀ x : L, feasible s x → 0 ≤ h x)
    (hcompat : LatticeCompat L (RatCone sQ))
    (u0 : L) (hu0 : feasible s u0) (hu0_pos : 0 < h u0) :
    ∃ v : L, feasible s v ∧ 0 < h v ∧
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
  let v : L := u0 + ∑ i : I, f i
  have hsum_feas : ∀ T : Finset I, feasible s (∑ i ∈ T, f i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro j; simp
    | @insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact Slack.add (hf_feas a) ih
  have hv_feas : feasible s v := Slack.add hu0 (hsum_feas Finset.univ)
  have hv_hpos : 0 < h v := by
    have hsum_nn : 0 ≤ h (∑ i : I, f i) := hnn _ (hsum_feas Finset.univ)
    change 0 < h (u0 + ∑ i : I, f i)
    rw [map_add]
    omega
  refine ⟨v, hv_feas, hv_hpos, ?_⟩
  intro i hex
  have hi_pos : 0 < s i (f i) := hf_pos i hex
  have hsplit : ∑ j : I, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have herase_feas : feasible s (∑ j ∈ Finset.univ.erase i, f j) := hsum_feas _
  change 0 < s i (u0 + ∑ j : I, f j)
  rw [hsplit, map_add, map_add]
  have h1 : 0 ≤ s i u0 := hu0 i
  have h2 : 0 ≤ s i (∑ j ∈ Finset.univ.erase i, f j) := herase_feas i
  omega

/-- **Span Characterization of a Finite Rational Cone:**
`x ∈ span_ℚ C` if and only if `x` vanishes on every implicit equality of `C`. -/
theorem mem_span_cone_iff_implicit_eq
    (hs : ∀ i, ExtendsInt L (sQ i) (s i))
    (hnn : ∀ x : L, feasible s x → 0 ≤ h x)
    (hcompat : LatticeCompat L (RatCone sQ))
    (u0 : L) (hu0 : feasible s u0) (hu0_pos : 0 < h u0)
    (x : V) :
    x ∈ Submodule.span ℚ (RatCone sQ) ↔ ∀ i : I, (∀ w ∈ RatCone sQ, sQ i w = 0) → sQ i x = 0 := by
  constructor
  · intro hx i hi
    refine Submodule.span_induction (p := fun y _ => sQ i y = 0) ?_ ?_ ?_ ?_ hx
    · intro w hw; exact hi w hw
    · exact map_zero _
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, ha, smul_zero]
  · intro hx
    obtain ⟨v, hv_feas, _, hv_relint⟩ :=
      exists_relint_lattice_point L sQ s h hs hnn hcompat u0 hu0 hu0_pos
    have hvC : (v : V) ∈ RatCone sQ := (feasible_iff_mem_ratCone L sQ s hs v).mp hv_feas
    have hN_each : ∀ i : I, ∃ N : ℕ, 0 ≤ sQ i ((N : ℚ) • (v : V) + x) := by
      intro i
      by_cases hi0 : ∀ w ∈ RatCone sQ, sQ i w = 0
      · refine ⟨0, ?_⟩
        rw [Nat.cast_zero, zero_smul, zero_add, hx i hi0]
      · push Not at hi0
        obtain ⟨w, hwC, hwnz⟩ := hi0
        have hwpos : 0 < sQ i w := lt_of_le_of_ne (hwC i) (Ne.symm hwnz)
        have hvi_int : 0 < s i v := hv_relint i ⟨w, hwC, hwpos⟩
        have hvi_pos : (0 : ℚ) < sQ i v := by rw [hs i v]; exact_mod_cast hvi_int
        obtain ⟨N, hN⟩ := exists_nat_ge (-(sQ i x) / sQ i v)
        refine ⟨N, ?_⟩
        rw [map_add, map_smul, smul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_right hN hvi_pos.le
        rw [div_mul_cancel₀ _ hvi_pos.ne'] at hmul
        linarith
    choose N_fn hN_fn using hN_each
    let N : ℕ := Finset.univ.sup N_fn
    have hNv_C : (N : ℚ) • (v : V) ∈ RatCone sQ := by
      intro i
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg N) (hvC i)
    have hNvx_C : (N : ℚ) • (v : V) + x ∈ RatCone sQ := by
      intro i
      have hle : (N_fn i : ℚ) ≤ (N : ℚ) := by
        exact_mod_cast Finset.le_sup (f := N_fn) (Finset.mem_univ i)
      have hmul : (N_fn i : ℚ) * sQ i v ≤ (N : ℚ) * sQ i v :=
        mul_le_mul_of_nonneg_right hle (hvC i)
      have hi := hN_fn i
      rw [map_add, map_smul, smul_eq_mul] at hi ⊢
      linarith
    have hx_eq : x = ((N : ℚ) • (v : V) + x) - (N : ℚ) • (v : V) := by abel
    rw [hx_eq]
    exact Submodule.sub_mem _ (Submodule.subset_span hNvx_C) (Submodule.subset_span hNv_C)

/-- **Span-Lattice Equality Theorem (`L ∩ span_ℚ C = (C ∩ L) - (C ∩ L) = flat s`):**
For any lattice vector `x : L`, membership in `span_ℚ C` is equivalent to `Slack.flat s x`,
and equivalent to writing `x = a - b` with `a, b ∈ C ∩ L` both of strictly positive height. -/
theorem lattice_inter_span_eq_diff
    (hs : ∀ i, ExtendsInt L (sQ i) (s i))
    (hnn : ∀ x : L, feasible s x → 0 ≤ h x)
    (hcompat : LatticeCompat L (RatCone sQ))
    (u0 : L) (hu0 : feasible s u0) (hu0_pos : 0 < h u0)
    (x : L) :
    ((x : V) ∈ Submodule.span ℚ (RatCone sQ) ↔ Slack.flat s x) ∧
    ((x : V) ∈ Submodule.span ℚ (RatCone sQ) ↔
      ∃ a b : L, feasible s a ∧ feasible s b ∧ 0 < h a ∧ 0 < h b ∧ x = a - b) := by
  have hflat : (x : V) ∈ Submodule.span ℚ (RatCone sQ) ↔ Slack.flat s x := by
    rw [mem_span_cone_iff_implicit_eq L sQ s h hs hnn hcompat u0 hu0 hu0_pos (x : V)]
    constructor
    · intro hx i hzero
      have hzeroQ : ∀ w ∈ RatCone sQ, sQ i w = 0 := by
        intro w hwC
        obtain ⟨m, hmpos, hmL⟩ := hcompat w hwC
        let u : L := ⟨(m : ℚ) • w, hmL⟩
        have hu_feas : feasible s u := by
          rw [feasible_iff_mem_ratCone L sQ s hs]
          intro j
          change 0 ≤ sQ j ((m : ℚ) • w)
          rw [map_smul, smul_eq_mul]
          exact mul_nonneg (Nat.cast_nonneg m) (hwC j)
        have hsu : sQ i ((m : ℚ) • w) = 0 := by
          have := hzero u hu_feas
          have heq := hs i u
          change sQ i ((m : ℚ) • w) = (s i u : ℚ) at heq
          rw [heq, this]; norm_num
        rw [map_smul, smul_eq_mul] at hsu
        have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast hmpos.ne'
        exact (mul_eq_zero.mp hsu).resolve_left hmne
      have hxq := hx i hzeroQ
      rw [hs i x] at hxq
      exact_mod_cast hxq
    · intro hfl i hzeroQ
      have hzeroL : ∀ u : L, feasible s u → s i u = 0 := by
        intro u hu
        have huC := (feasible_iff_mem_ratCone L sQ s hs u).mp hu
        have := hzeroQ u huC
        rw [hs i u] at this
        exact_mod_cast this
      rw [hs i x, hfl i hzeroL]
      norm_num
  refine ⟨hflat, ?_⟩
  constructor
  · intro hx
    obtain ⟨v, hv_feas, hv_hpos, hv_relint⟩ :=
      exists_relint_lattice_point L sQ s h hs hnn hcompat u0 hu0 hu0_pos
    have hfl : Slack.flat s x := hflat.mp hx
    let n : ℕ := (Finset.univ.sup fun i => (s i x).natAbs) + (h x).natAbs + 1
    have hn_pos : 0 < n := by omega
    have hnv_feas : feasible s (n • v) := Active.times s v hv_feas n
    have hnv_hpos : 0 < h (n • v) := by
      rw [map_nsmul, nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hn_pos) hv_hpos
    have hxnv_feas : feasible s (x + n • v) := by
      intro i
      rw [map_add, map_nsmul, nsmul_eq_mul]
      by_cases hi0 : ∀ u : L, feasible s u → s i u = 0
      · rw [hfl i hi0, hi0 v hv_feas]; simp
      · push Not at hi0
        obtain ⟨u, hu_feas, hune⟩ := hi0
        have hu_pos : 0 < sQ i u := by
          rw [hs i u]
          exact_mod_cast lt_of_le_of_ne (hu_feas i) (Ne.symm hune)
        have hvi : 1 ≤ s i v :=
          hv_relint i ⟨u, (feasible_iff_mem_ratCone L sQ s hs u).mp hu_feas, hu_pos⟩
        have hsup : (s i x).natAbs ≤ n := by
          have := Finset.le_sup (f := fun j => (s j x).natAbs) (Finset.mem_univ i)
          omega
        have h1 : -(s i x) ≤ (n : ℤ) := by
          have := neg_le_abs (s i x)
          have h2 : |s i x| = ((s i x).natAbs : ℤ) := (Int.natCast_natAbs _).symm
          linarith [Int.ofNat_le.mpr hsup]
        have h3 : (n : ℤ) ≤ (n : ℤ) * s i v := by
          simpa using mul_le_mul_of_nonneg_left hvi (Int.natCast_nonneg n)
        linarith
    have hxnv_hpos : 0 < h (x + n • v) := by
      rw [map_add, map_nsmul, nsmul_eq_mul]
      have h1 : (h x).natAbs + 1 ≤ n := by omega
      have h2 : -(h x) < (n : ℤ) := by
        have := neg_le_abs (h x)
        have ha : |h x| = ((h x).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        linarith [Int.ofNat_le.mpr h1]
      have h3 : (n : ℤ) ≤ (n : ℤ) * h v := by
        simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ h v from hv_hpos) (Int.natCast_nonneg n)
      linarith
    exact ⟨x + n • v, n • v, hxnv_feas, hnv_feas, hxnv_hpos, hnv_hpos, by abel⟩
  · rintro ⟨a, b, ha, hb, _, _, rfl⟩
    rw [AddSubgroup.coe_sub]
    exact Submodule.sub_mem _
      (Submodule.subset_span ((feasible_iff_mem_ratCone L sQ s hs a).mp ha))
      (Submodule.subset_span ((feasible_iff_mem_ratCone L sQ s hs b).mp hb))

/-- **Span-to-Active-Direction Height-Preserving Shift:**
For any positive-height reference `R ∈ C ∩ L` and relative-interior `v ∈ C ∩ L`, the height-zero
vector `w0 = h(R) • v - h(v) • R` shifts every `x ∈ L ∩ span_ℚ C` into `Active.dir s R` without
changing its height. Thus `h(L ∩ span_ℚ C) = h(D_R) = qℤ` identically, even when `L ∩ span_ℚ C ≠ D_R`. -/
theorem span_to_active_dir_shift
    (hs : ∀ i, ExtendsInt L (sQ i) (s i))
    (hnn : ∀ x : L, feasible s x → 0 ≤ h x)
    (hcompat : LatticeCompat L (RatCone sQ))
    (R : L) (hR : feasible s R) (hR_pos : 0 < h R) :
    (∃ v : L, feasible s v ∧ 0 < h v ∧
      ∀ x : L, (x : V) ∈ Submodule.span ℚ (RatCone sQ) →
        ∃ m : ℕ, Active.dir s R (x + m • ((h R) • v - (h v) • R)) ∧
          h (x + m • ((h R) • v - (h v) • R)) = h x) ∧
    (∃ q : ℕ, 0 < q ∧ (q : ℤ) ∣ h R ∧
      (∀ r : ℤ, (∃ x : L, (x : V) ∈ Submodule.span ℚ (RatCone sQ) ∧ h x = r) ↔ (q : ℤ) ∣ r) ∧
      (∀ r : ℤ, (∃ z : L, Active.dir s R z ∧ h z = r) ↔ (q : ℤ) ∣ r)) := by
  obtain ⟨v, hv_feas, hv_pos, hv_relint⟩ :=
    exists_relint_lattice_point L sQ s h hs hnn hcompat R hR hR_pos
  let w0 : L := (h R) • v - (h v) • R
  have hw0_h : h w0 = 0 := by
    change h ((h R) • v - (h v) • R) = 0
    rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    simp only [Int.cast_id]
    ring
  refine ⟨⟨v, hv_feas, hv_pos, ?_⟩, ?_⟩
  · intro x hx
    have hfl : Slack.flat s x :=
      (lattice_inter_span_eq_diff L sQ s h hs hnn hcompat R hR hR_pos x).1.mp hx
    let m : ℕ := Finset.univ.sup fun i => (s i x).natAbs
    refine ⟨m, ?_, ?_⟩
    · intro i hiR
      rw [map_add, map_nsmul, nsmul_eq_mul]
      have hw0_i : s i w0 = h R * s i v := by
        change s i ((h R) • v - (h v) • R) = h R * s i v
        rw [map_sub, map_zsmul, map_zsmul, hiR, smul_zero, sub_zero, zsmul_eq_mul, Int.cast_id]
      rw [hw0_i]
      by_cases hi0 : ∀ u : L, feasible s u → s i u = 0
      · rw [hfl i hi0, hi0 v hv_feas]; simp
      · push Not at hi0
        obtain ⟨u, hu_feas, hune⟩ := hi0
        have hu_pos : 0 < sQ i u := by
          rw [hs i u]
          exact_mod_cast lt_of_le_of_ne (hu_feas i) (Ne.symm hune)
        have hvi : 1 ≤ s i v :=
          hv_relint i ⟨u, (feasible_iff_mem_ratCone L sQ s hs u).mp hu_feas, hu_pos⟩
        have hprod : 1 ≤ h R * s i v := by nlinarith
        have hsup : (s i x).natAbs ≤ m := Finset.le_sup (f := fun j => (s j x).natAbs) (Finset.mem_univ i)
        have h1 : -(s i x) ≤ (m : ℤ) := by
          have := neg_le_abs (s i x)
          have ha : |s i x| = ((s i x).natAbs : ℤ) := (Int.natCast_natAbs _).symm
          linarith [Int.ofNat_le.mpr hsup]
        have h2 : (m : ℤ) ≤ (m : ℤ) * (h R * s i v) := by
          simpa using mul_le_mul_of_nonneg_left hprod (Int.natCast_nonneg m)
        linarith
    · rw [map_add, map_nsmul, hw0_h, smul_zero, add_zero]
  · obtain ⟨q, hq_pos, hq_dvd, _, hq_dir⟩ := Active.height s h hnn R hR hR_pos
    refine ⟨q, hq_pos, hq_dvd, ?_, hq_dir⟩
    intro r
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hfl : Slack.flat s x :=
        (lattice_inter_span_eq_diff L sQ s h hs hnn hcompat R hR hR_pos x).1.mp hx
      obtain ⟨a, ha, hax⟩ := (Slack.difference s x).mp hfl
      have da : (q : ℤ) ∣ h a := (hq_dir (h a)).mp ⟨a, fun i _ => ha i, rfl⟩
      have dax : (q : ℤ) ∣ h (a + x) := (hq_dir (h (a + x))).mp ⟨a + x, fun i _ => hax i, rfl⟩
      rw [map_add] at dax
      exact (dvd_add_right da).mp dax
    · intro hdvd
      obtain ⟨z, hz_dir, hz_h⟩ := (hq_dir r).mpr hdvd
      obtain ⟨n, hn_feas⟩ := (Active.repair s R hR z).mp hz_dir
      have hz_flat : Slack.flat s z := (Slack.difference s z).mpr ⟨n • R, Active.times s R hR n, hn_feas⟩
      exact ⟨z, (lattice_inter_span_eq_diff L sQ s h hs hnn hcompat R hR hR_pos z).1.mpr hz_flat, hz_h⟩

/-- **Counterexample Showing Lattice Compatibility Is Essential:**
In `ℚ^3`, let `C = {(h,x,y) | h ≥ 0, x ≥ 0, y ≥ 0, x + y ≤ h}` (3D rational cone, `span_ℚ C = ℚ^3`)
and let `L = ℤ(2,0,0) + ℤ(1,1,-1)` (incompatible sublattice).
Then `(2,0,0) ∈ C ∩ L` has positive height, EVERY point of `C ∩ L` has even height (period `2`),
yet `(1,1,-1) ∈ L ∩ span_ℚ C` has height `1`. -/
theorem lattice_incompat_counterexample :
    let C : Set (Fin 3 → ℚ) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ v 1 + v 2 ≤ v 0}
    let L : AddSubgroup (Fin 3 → ℚ) :=
      AddSubgroup.closure {![(2:ℚ), 0, 0], ![(1:ℚ), 1, -1]}
    (![(2:ℚ), 0, 0] ∈ C ∧ ![(2:ℚ), 0, 0] ∈ L) ∧
    (∀ a b : ℤ, (a : ℚ) • ![(2:ℚ), 0, 0] + (b : ℚ) • ![(1:ℚ), 1, -1] ∈ C → b = 0) ∧
    (![(1:ℚ), 1, -1] ∈ L ∧ ![(1:ℚ), 1, -1] ∈ Submodule.span ℚ C) := by
  intro C L
  refine ⟨⟨?_, AddSubgroup.subset_closure (by simp)⟩, ?_,
    ⟨AddSubgroup.subset_closure (by simp), ?_⟩⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro a b hab
    have h1 : 0 ≤ ((a : ℚ) • ![(2:ℚ), 0, 0] + (b : ℚ) • ![(1:ℚ), 1, -1]) 1 := hab.2.1
    have h2 : 0 ≤ ((a : ℚ) • ![(2:ℚ), 0, 0] + (b : ℚ) • ![(1:ℚ), 1, -1]) 2 := hab.2.2.1
    simp at h1 h2
    omega
  · have e1 : ![(1:ℚ), 1, 0] ∈ C := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have e2 : ![(1:ℚ), 0, 1] ∈ C := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have e0 : ![(1:ℚ), 0, 0] ∈ C := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    have hcomb : ![(1:ℚ), 1, -1] = ![(1:ℚ), 1, 0] + ![(1:ℚ), 0, 0] - ![(1:ℚ), 0, 1] := by
      ext i; fin_cases i <;> norm_num
    rw [hcomb]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.subset_span e1) (Submodule.subset_span e0))
      (Submodule.subset_span e2)

end SpanLattice

/-! ## Section 2: Concrete Indexed `C_3`-Equivariant `F7` Active-Height Bridge -/

section ConcreteF7C3Bridge

/-- The concrete `AddSubgroup` of `C_3`-equivariant integer lifts on full-cube `F7`.
Encodes the stabilizer restrictions and orbit identifications exactly without expanding millions of rows. -/
def C3Lift : AddSubgroup (Lift (Fin 20) 24) where
  carrier := {u | ∀ x j, u.2 (F7.rot x) (F7.rho j) = u.2 x j}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb x j => by
    change (a.2 (F7.rot x) (F7.rho j) + b.2 (F7.rot x) (F7.rho j)) = a.2 x j + b.2 x j
    rw [ha x j, hb x j]
  neg_mem' := fun {a} ha x j => by
    change -(a.2 (F7.rot x) (F7.rho j)) = -(a.2 x j)
    rw [ha x j]

/-- The indexed homogeneous row system of full-cube `F7` restricted to `C3Lift`. -/
def sC3 (i : Facet (Fin 20) 8 24) : C3Lift →+ ℤ :=
  (NativeMinor.sys F7.L F7.R F7.alpha F7.beta i).comp C3Lift.subtype

/-- The integer scale/height homomorphism on `C3Lift`. -/
def hC3 : C3Lift →+ ℤ :=
  (NativeTail.height : Lift (Fin 20) 24 →+ ℤ).comp C3Lift.subtype

lemma sC3_nn (u : C3Lift) (hu : feasible sC3 u) : 0 ≤ hC3 u :=
  hu (.inl ())

/-- **Exact Bidirectional Decoding of `C3Lift` into Native `C_3`-Equivariant `F7` Certificates:**
`k ∈ levels sC3 hC3` iff there exists a native full-cube `F7` certificate at scale `k` equivariant
under `(F7.rot, F7.rho)`. -/
theorem c3_decode (k : ℕ) :
    k ∈ Slack.levels sC3 hC3 ↔
      ∃ C : Cert F7.L F7.R F7.alpha F7.beta F7.Full k, C.Equivariant F7.rot F7.rho := by
  constructor
  · rintro ⟨u, hu_feas, hu_h⟩
    have hu_nat_feas : feasible (NativeMinor.sys F7.L F7.R F7.alpha F7.beta) u.val := hu_feas
    have hu_val_nn : ∀ x j, 0 ≤ u.val.2 x j := fun x j => hu_nat_feas (.inr (.inl (⟨x, trivial⟩, j, false)))
    let f : Word (Fin 20) → Fin 24 → ℕ := fun x j => (u.val.2 x j).toNat
    have val_eq : ∀ x j, u.val.2 x j = (f x j : ℤ) :=
      fun x j => (Int.toNat_of_nonneg (hu_val_nn x j)).symm
    have h_amt : ∀ r : ℕ, (r • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u.val = ↑(k * r) := by
      intro r
      rw [AddMonoidHom.smul_apply, show NativeTail.height u.val = k from hu_h, nsmul_eq_mul,
        mul_comm, Nat.cast_mul]
    let C : Cert F7.L F7.R F7.alpha F7.beta F7.Full k := {
      value := f
      pin_mem := fun _ => trivial
      bound := fun x _ j => by
        have z := sub_nonneg.mp (show 0 ≤ (F7.beta j • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u.val - u.val.2 x j
          from hu_nat_feas (.inr (.inl (⟨x, trivial⟩, j, true))))
        rw [h_amt (F7.beta j), val_eq x j] at z
        exact Int.ofNat_le.mp z
      boundary := fun c j => by
        let v := ((if pin F7.R c j then F7.beta j else 0) • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u.val
        have upper : 0 ≤ -(u.val.2 (pin F7.L c) j - v) := hu_nat_feas (.inr (.inr (.inl (c, j, false))))
        have lower : 0 ≤ u.val.2 (pin F7.L c) j - v := hu_nat_feas (.inr (.inr (.inl (c, j, true))))
        have eq := sub_eq_zero.mp (le_antisymm (neg_nonneg.mp upper) lower)
        unfold v at eq
        rw [h_amt _, val_eq] at eq
        split <;> rename_i he
        · rw [ite_eq_left he] at eq; exact Int.ofNat_inj.mp eq
        · rw [ite_eq_right he, mul_zero] at eq; exact Int.ofNat_inj.mp eq
      contracts := fun x _ y _ => by
        apply (Profile.signs _ _ _).mpr
        intro s
        have q : 0 ≤ (Weighted.distance F7.alpha x y • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u.val +
            NativeTail.dir y s u.val - NativeTail.dir x s u.val :=
          hu_nat_feas (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, s))))
        rw [h_amt _, NativeTail.projection _ _ _ _ (val_eq y),
          NativeTail.projection _ _ _ _ (val_eq x)] at q
        exact sub_nonneg.mp q
    }
    refine ⟨C, ?_⟩
    intro x _ j
    change (u.val.2 (F7.rot x) (F7.rho j)).toNat = (u.val.2 x j).toNat
    have hmem : ∀ x j, u.val.2 (F7.rot x) (F7.rho j) = u.val.2 x j := u.property
    rw [hmem x j]
  · rintro ⟨C, hEq⟩
    let u_raw : Lift (Fin 20) 24 := (k, fun x j => (C.value x j : ℤ))
    have hu_mem : u_raw ∈ C3Lift := by
      intro x j
      change (C.value (F7.rot x) (F7.rho j) : ℤ) = (C.value x j : ℤ)
      exact_mod_cast hEq x trivial j
    let u : C3Lift := ⟨u_raw, hu_mem⟩
    refine ⟨u, ?_, rfl⟩
    have h_amt : ∀ r : ℕ, (r • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u_raw = ↑(k * r) := by
      intro r
      rw [AddMonoidHom.smul_apply]
      change (r : ℤ) * (k : ℤ) = ↑(k * r)
      rw [mul_comm, Nat.cast_mul]
    rintro (_ | ⟨x, j, _ | _⟩ | ⟨c, j, t⟩ | ⟨x, y, s⟩)
    · exact Nat.cast_nonneg k
    · exact Nat.cast_nonneg (C.value x j)
    · change 0 ≤ (F7.beta j • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u_raw - (C.value x j : ℤ)
      rw [h_amt (F7.beta j)]
      exact sub_nonneg.mpr (Int.ofNat_le.mpr (C.bound _ trivial j))
    · have eq : (C.value (pin F7.L c) j : ℤ) =
          ((if pin F7.R c j then F7.beta j else 0) • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u_raw := by
        rw [C.boundary, h_amt]
        split <;> simp only [mul_zero]
      cases t
      · exact neg_nonneg.mpr (sub_nonpos.mpr eq.le)
      · exact sub_nonneg.mpr eq.ge
    · change 0 ≤ (Weighted.distance F7.alpha x.val y.val • (NativeTail.height : Lift (Fin 20) 24 →+ ℤ)) u_raw +
        NativeTail.dir y.val s u_raw - NativeTail.dir x.val s u_raw
      rw [h_amt _, NativeTail.projection _ _ _ (C.value y.val) (fun _ => rfl),
        NativeTail.projection _ _ _ (C.value x.val) (fun _ => rfl)]
      exact sub_nonneg.mpr ((Profile.signs _ _ _).mp (C.contracts _ trivial _ trivial) s)

/-- **Tie-Aware Directional Derivative Equivalence for Active Weighted `ℓ₁` Edges:**
At any pair `(x, y)` that is tight on reference `R`, `Active.dir` across all `2^24` sign rows
`(x, y, s)` active at `R` holds if and only if nonzero reference coordinate differences linearize
with their reference sign while **zero coordinate differences (`R.2 x j = R.2 y j`) retain `|z.2 x j - z.2 y j|`**! -/
theorem c3_dir_edge_l1_iff (R z : C3Lift) (x y : Word (Fin 20))
    (htight : ∑ j : Fin 24, |R.val.2 x j - R.val.2 y j| = ((Weighted.distance F7.alpha x y : ℕ) : ℤ) * R.val.1) :
    (∀ s : Fin 24 → Bool,
      sC3 (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, s)))) R = 0 →
      0 ≤ sC3 (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, s)))) z) ↔
    (∑ j : Fin 24,
      if R.val.2 x j > R.val.2 y j then (z.val.2 x j - z.val.2 y j)
      else if R.val.2 x j < R.val.2 y j then (z.val.2 y j - z.val.2 x j)
      else |z.val.2 x j - z.val.2 y j|) ≤ ((Weighted.distance F7.alpha x y : ℕ) : ℤ) * z.val.1 := by
  have hrow : ∀ (u : C3Lift) (s : Fin 24 → Bool),
      sC3 (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, s)))) u =
        ((Weighted.distance F7.alpha x y : ℕ) : ℤ) * u.val.1 -
          ∑ j : Fin 24, (if s j then (u.val.2 x j - u.val.2 y j) else (u.val.2 y j - u.val.2 x j)) := by
    intro u s
    have hlhs : sC3 (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, s)))) u =
        ((Weighted.distance F7.alpha x y : ℕ) : ℤ) * u.val.1 +
          (∑ j : Fin 24, (if s j then u.val.2 y j else -u.val.2 y j)) -
          (∑ j : Fin 24, (if s j then u.val.2 x j else -u.val.2 x j)) := by
      simp only [sC3, NativeMinor.sys, NativeTail.rows, NativeTail.dir, NativeTail.axis,
        NativeTail.height, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
        AddMonoidHom.finsetSum_apply, nsmul_eq_mul]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun j _ => by cases s j <;> rfl
      · refine Finset.sum_congr rfl fun j _ => by cases s j <;> rfl
    rw [hlhs]
    have hdiff :
        (∑ j : Fin 24, (if s j then u.val.2 y j else -u.val.2 y j)) -
        (∑ j : Fin 24, (if s j then u.val.2 x j else -u.val.2 x j)) =
        -(∑ j : Fin 24, (if s j then (u.val.2 x j - u.val.2 y j) else (u.val.2 y j - u.val.2 x j))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases s j <;> simp [sub_eq_add_neg, add_comm]
    linarith
  have hact : ∀ s : Fin 24 → Bool,
      sC3 (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, s)))) R = 0 ↔
      ∀ j : Fin 24,
        (R.val.2 x j > R.val.2 y j → s j = true) ∧
        (R.val.2 x j < R.val.2 y j → s j = false) := by
    intro s
    rw [hrow R s, ← htight, sub_eq_zero]
    have hle : ∀ j : Fin 24,
        (if s j then R.val.2 x j - R.val.2 y j else R.val.2 y j - R.val.2 x j) ≤
          |R.val.2 x j - R.val.2 y j| := by
      intro j
      cases s j
      · simpa [abs_sub_comm] using le_abs_self (R.val.2 y j - R.val.2 x j)
      · exact le_abs_self (R.val.2 x j - R.val.2 y j)
    constructor
    · intro heq j
      have hterm : (if s j then R.val.2 x j - R.val.2 y j else R.val.2 y j - R.val.2 x j) =
          |R.val.2 x j - R.val.2 y j| := by
        by_contra hne
        have hlt : (if s j then R.val.2 x j - R.val.2 y j else R.val.2 y j - R.val.2 x j) <
            |R.val.2 x j - R.val.2 y j| := lt_of_le_of_ne (hle j) hne
        have hsum_lt :
            ∑ k : Fin 24, (if s k then R.val.2 x k - R.val.2 y k else R.val.2 y k - R.val.2 x k) <
            ∑ k : Fin 24, |R.val.2 x k - R.val.2 y k| :=
          Finset.sum_lt_sum (fun k _ => hle k) ⟨j, Finset.mem_univ j, hlt⟩
        linarith
      constructor
      · intro hgt
        cases hsj : s j
        · simp [hsj] at hterm; rw [abs_of_pos (sub_pos.mpr hgt)] at hterm; linarith
        · rfl
      · intro hlt
        cases hsj : s j
        · rfl
        · simp [hsj] at hterm; rw [abs_of_neg (sub_neg.mpr hlt)] at hterm; linarith
    · intro hs
      symm
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy (R.val.2 x j) (R.val.2 y j) with hlt | heq | hgt
      · rw [(hs j).2 hlt]; simp [abs_of_neg (sub_neg.mpr hlt)]
      · rw [heq]; cases s j <;> simp
      · rw [(hs j).1 hgt]; simp [abs_of_pos (sub_pos.mpr hgt)]
  constructor
  · intro hall
    let sStar : Fin 24 → Bool := fun j =>
      if R.val.2 x j > R.val.2 y j then true
      else if R.val.2 x j < R.val.2 y j then false
      else decide (z.val.2 y j ≤ z.val.2 x j)
    have hsStar_act : sC3 (.inr (.inr (.inr (⟨x, trivial⟩, ⟨y, trivial⟩, sStar)))) R = 0 := by
      rw [hact]
      intro j
      constructor
      · intro hgt; simp [sStar, hgt]
      · intro hlt
        have hnotgt : ¬ (R.val.2 x j > R.val.2 y j) := by omega
        simp [sStar, hnotgt, hlt]
    have h0 := hall sStar hsStar_act
    rw [hrow z sStar, sub_nonneg] at h0
    have hsum_eq :
        ∑ j : Fin 24, (if sStar j then z.val.2 x j - z.val.2 y j else z.val.2 y j - z.val.2 x j) =
        ∑ j : Fin 24,
          if R.val.2 x j > R.val.2 y j then (z.val.2 x j - z.val.2 y j)
          else if R.val.2 x j < R.val.2 y j then (z.val.2 y j - z.val.2 x j)
          else |z.val.2 x j - z.val.2 y j| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hgt : R.val.2 x j > R.val.2 y j
      · simp [sStar, hgt]
      · by_cases hlt : R.val.2 x j < R.val.2 y j
        · simp [sStar, hgt, hlt]
        · simp only [sStar, hgt, hlt, ↓reduceIte]
          by_cases hle : z.val.2 y j ≤ z.val.2 x j
          · simp [hle, abs_of_nonneg (sub_nonneg.mpr hle)]
          · simp [hle, abs_of_neg (sub_neg.mpr (not_le.mp hle))]
    rwa [← hsum_eq]
  · intro hbound s hs_act
    have hs := (hact s).mp hs_act
    rw [hrow z s, sub_nonneg]
    refine le_trans ?_ hbound
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hgt : R.val.2 x j > R.val.2 y j
    · rw [(hs j).1 hgt]; simp [hgt]
    · by_cases hlt : R.val.2 x j < R.val.2 y j
      · rw [(hs j).2 hlt]; simp [hgt, hlt]
      · simp only [hgt, hlt, ↓reduceIte]
        cases s j
        · simpa [abs_sub_comm] using le_abs_self (z.val.2 y j - z.val.2 x j)
        · exact le_abs_self (z.val.2 x j - z.val.2 y j)

/-- From `h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4)`, construct a concrete
positive-height feasible `C3Lift` reference `V` at scale 12. -/
theorem f7_c3_ref_exists_from_h4
    (h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4)) :
    ∃ V : C3Lift, feasible sC3 V ∧ hC3 V = 12 := by
  obtain ⟨U⟩ := h4
  let Vcert : Cert F7.L F7.R F7.alpha F7.beta F7.Full 12 :=
    c3CosetSumCert (fun _ _ => trivial) U
  have hVeq : Vcert.Equivariant F7.rot F7.rho :=
    c3CosetSumCert_equivariant_rot (fun _ _ => trivial) U
  exact (c3_decode 12).mpr ⟨Vcert, hVeq⟩

/-- **End-to-End Concrete `F7` `C_3` Active-Height Decision Theorem:**
Closes Phase LI Wave 7 Caveat #2 completely. Given ONLY `h4` (the scale-4 full-cube witness premise)
and ANY positive-height feasible `C_3`-equivariant reference `R : C3Lift` (e.g., `V` at scale 12 or
`W` at scale 24), proves:
1. Existence of exact unrestricted period `q ∈ {1, 2, 4}` and `C_3` period `qC3 = 3 * q ∈ {3, 6, 12}`
   characterizing both gcd divisibility and eventual tail feasibility of native full-cube `F7`.
2. Exact concrete trichotomy on `Active.dir sC3 R z`:
   - `(∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 3) ↔ q = 1`,
   - `(¬ ∃ z, Active.dir sC3 R z ∧ hC3 z = 3) ∧ (∃ z, Active.dir sC3 R z ∧ hC3 z = 6) ↔ q = 2`,
   - `(¬ ∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 6) ↔ q = 4`,
   - `(¬ ∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 6) → ∀ k > 0, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → 4 ≤ k`. -/
theorem f7_c3_active_height_end_to_end
    (h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4))
    (R : C3Lift) (hR : feasible sC3 R) (hR_pos : 0 < hC3 R) :
    ∃ q qC3 : ℕ,
      qC3 = 3 * q ∧ (q = 1 ∨ q = 2 ∨ q = 4) ∧ (qC3 = 3 ∨ qC3 = 6 ∨ qC3 = 12) ∧
      (∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → q ∣ k) ∧
      (∃ N, ∀ n ≥ N, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full n) ↔ q ∣ n) ∧
      (∀ m, (∃ C : Cert F7.L F7.R F7.alpha F7.beta F7.Full m, C.Equivariant F7.rot F7.rho) → qC3 ∣ m) ∧
      ((∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 3) ↔ q = 1) ∧
      (((¬ ∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 3) ∧
        (∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 6)) ↔ q = 2) ∧
      ((¬ ∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 6) ↔ q = 4) ∧
      ((¬ ∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 6) →
        ∀ k, 0 < k → Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → 4 ≤ k) := by
  obtain ⟨u, q, _, _, hcrit, hq_cases⟩ := NativeActive.four F7.L F7.R F7.alpha F7.beta h4
  obtain ⟨hq_pos, _, hq_form, _, N_unres, hN_unres⟩ := hcrit
  have hq_dvd : ∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → q ∣ k := by
    intro k hk
    have hfl : formalLevel F7.L F7.R F7.alpha F7.beta F7.Full k := by
      rw [NativeTail.shifted F7.L F7.R F7.alpha F7.beta F7.Full (fun _ => trivial) k]
      have h0 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 0) :=
        (NativeTail.decode F7.L F7.R F7.alpha F7.beta F7.Full (fun _ => trivial) 0).mp
          ⟨0, fun i => (map_zero _).ge, rfl⟩
      exact ⟨0, h0, by simpa using hk⟩
    exact (hq_form k).mp hfl
  have hq_max : ∀ d, (∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → d ∣ k) → d ∣ q := by
    intro d hd
    have hflq : formalLevel F7.L F7.R F7.alpha F7.beta F7.Full q := (hq_form q).mpr (dvd_refl q)
    rw [NativeTail.shifted F7.L F7.R F7.alpha F7.beta F7.Full (fun _ => trivial) q] at hflq
    obtain ⟨k, hk, hkq⟩ := hflq
    exact (Nat.dvd_add_right (hd k hk)).mp (hd (k + q) hkq)
  obtain ⟨qC3, hqC3_pos, _, hqC3_flat, hqC3_dir⟩ :=
    Active.height sC3 hC3 sC3_nn R hR hR_pos
  have hqC3_dvd : ∀ m, (∃ C : Cert F7.L F7.R F7.alpha F7.beta F7.Full m, C.Equivariant F7.rot F7.rho) → qC3 ∣ m := by
    intro m hm
    obtain ⟨z, hz_feas, hz_h⟩ := (c3_decode m).mpr hm
    have hz_flat : Slack.flat sC3 z :=
      (Slack.difference sC3 z).mpr ⟨0, fun i => (map_zero _).ge, by simpa using hz_feas⟩
    exact (hqC3_flat m).mp ⟨z, hz_flat, hz_h⟩
  have hqC3_max : ∀ d, (∀ m, (∃ C : Cert F7.L F7.R F7.alpha F7.beta F7.Full m, C.Equivariant F7.rot F7.rho) → d ∣ m) → d ∣ qC3 := by
    intro d hd
    obtain ⟨z, hz_flat, hz_h⟩ := (hqC3_flat qC3).mpr (dvd_refl qC3)
    obtain ⟨x, hx_feas, hxz_feas⟩ := (Slack.difference sC3 z).mp hz_flat
    have hx_nn : 0 ≤ hC3 x := sC3_nn x hx_feas
    let m := (hC3 x).toNat
    have hm_eq : (m : ℤ) = hC3 x := Int.toNat_of_nonneg hx_nn
    have hm_mem : m ∈ Slack.levels sC3 hC3 := ⟨x, hx_feas, hm_eq.symm⟩
    have hmq_mem : m + qC3 ∈ Slack.levels sC3 hC3 :=
      ⟨x + z, hxz_feas, by rw [map_add, ← hm_eq, hz_h, Nat.cast_add]⟩
    have dm : d ∣ m := hd m ((c3_decode m).mp hm_mem)
    have dmq : d ∣ m + qC3 := hd (m + qC3) ((c3_decode (m + qC3)).mp hmq_mem)
    exact (Nat.dvd_add_right dm).mp dmq
  obtain ⟨hrel, _, hqC3_cases⟩ := f7_c3_period_eq_three_mul (D := F7.Full)
    (fun _ _ => trivial) trivial h4 hq_dvd hq_max hqC3_dvd hqC3_max
  obtain ⟨hdec3, hdec2, hdec4⟩ := height_3_6_period_decision sC3 hC3 R hrel hq_cases hqC3_dir
  refine ⟨q, qC3, hrel, hq_cases, hqC3_cases, hq_dvd, ⟨N_unres, hN_unres⟩, hqC3_dvd,
    hdec3, hdec2, hdec4, ?_⟩
  intro hno6 k hkpos hk
  have hq4 : q = 4 := hdec4.mp hno6
  exact (period_four_implies_kmin_four h4 (fun n hn => hq4 ▸ hq_dvd n hn)).2 k hkpos hk

end ConcreteF7C3Bridge

/-! ## Section 3: Lattice-Preserving Nonunit Pivot Elimination & Outer-Lattice Soundness -/

section LatticeElimination

/-- **Soundness of Nonunit Pivot Elimination (Congruence-Preserving):**
When eliminating integer variable `x0` using `p * x0 + R1 = k * r` (`p ≠ 0`) from a second row
`a0 * x0 + R2 = k * b`, the eliminated equation `p * R2 - a0 * R1 = k * (p * b - a0 * r)` holds
AND the congruence `p ∣ (k * r - R1)` is preserved. -/
theorem nonunit_pivot_elim_sound (p a0 x0 R1 R2 k r b : ℤ)
    (hpivot : p * x0 + R1 = k * r)
    (hrow : a0 * x0 + R2 = k * b) :
    (p * R2 - a0 * R1 = k * (p * b - a0 * r)) ∧ (p ∣ (k * r - R1)) := by
  refine ⟨?_, ⟨x0, by linarith⟩⟩
  calc p * R2 - a0 * R1
      = p * (a0 * x0 + R2) - a0 * (p * x0 + R1) := by ring
    _ = p * (k * b) - a0 * (k * r) := by rw [hrow, hpivot]
    _ = k * (p * b - a0 * r) := by ring

/-- **Outer-Lattice Divisibility Transfer:**
If every feasible solution at scale `k` satisfies a certified relaxation `Outer k` and `d` divides
every `k` satisfying `Outer k`, then `d` divides the exact period `q` of the spectrum `S`. -/
theorem outer_lattice_divisibility_transfer {S Outer : ℕ → Prop} {q d : ℕ}
    (h_relax : ∀ k, S k → Outer k)
    (h_outer_dvd : ∀ k, Outer k → d ∣ k)
    (hq_max : ∀ t, (∀ k, S k → t ∣ k) → t ∣ q) :
    d ∣ q :=
  hq_max d (fun k hk => h_outer_dvd k (h_relax k hk))

end LatticeElimination

/-! ## Section 4: `FH-01` (`PROSP-C44-05`) — Pinned Torsion-Free `S_3` Global Obstruction (`C_{2,3} ≠ ∅ ∧ X_1 = ∅`) -/

section FH01GlobalObstruction

/-- Vertex metric of the minimal 8-vertex `FH-01` space:
`0 = p0` (fixed pin), `1..6 = q0..q5` (two size-3 pin orbits), `7 = h` (fixed hub). -/
def fh01Dist (a b : Fin 8) : ℕ :=
  if a = b then 0
  else if (a = 0 ∧ b = 7) ∨ (a = 7 ∧ b = 0) then 2
  else if a = 0 ∨ b = 0 then 5
  else if a = 7 ∨ b = 7 then 4
  else 2

/-- Pin output values at scale 1 on 6 coordinates (`β = 1^6`): `p0 ↦ 0^6`, `q_i ↦ 1^6 - e_i`. -/
def fh01PinVal (v : Fin 8) (j : Fin 6) : ℕ :=
  if v = 0 then 0 else if v.val = j.val + 1 then 0 else 1

def fh01RhoV : Fin 8 → Fin 8 := ![0, 2, 3, 1, 5, 6, 4, 7]
def fh01TauV : Fin 8 → Fin 8 := ![0, 2, 1, 3, 5, 4, 6, 7]
def fh01RhoC : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]
def fh01TauC : Fin 6 → Fin 6 := ![1, 0, 2, 4, 3, 5]

def fh01L1 (x y : Fin 6 → ℕ) : ℕ := ∑ j : Fin 6, Nat.dist (x j) (y j)

/-- Scale-`k` contraction map for the pinned 8-vertex `FH-01` system. -/
def IsFH01Contraction (k : ℕ) (f : Fin 8 → Fin 6 → ℕ) : Prop :=
  (∀ v : Fin 8, v ≠ 7 → ∀ j : Fin 6, f v j = k * fh01PinVal v j) ∧
  (∀ v : Fin 8, ∀ j : Fin 6, f v j ≤ k) ∧
  (∀ a b : Fin 8, fh01L1 (f a) (f b) ≤ k * fh01Dist a b)

/-- Explicit `C_2`-equivariant scale-2 witness `A`: `A(h) = (1,1,0,1,1,0)`. -/
def fh01A (v : Fin 8) (j : Fin 6) : ℕ :=
  if v = 7 then (![1, 1, 0, 1, 1, 0] : Fin 6 → ℕ) j else 2 * fh01PinVal v j

/-- Explicit `C_3`-equivariant scale-3 witness `B`: `B(h) = (1,1,1,1,1,1)`. -/
def fh01B (v : Fin 8) (j : Fin 6) : ℕ :=
  if v = 7 then 1 else 3 * fh01PinVal v j

/-- **Theorem (`FH-01` / `PROSP-C44-05`):**
The pinned 8-vertex, 6-coordinate `S_3`-invariant contraction system `fh01Dist` satisfies:
1. Genuine finite metric space (symmetry, zero diagonal, triangle inequality),
2. Exact `S_3` symmetry with ZERO size-2 orbits (every vertex & coord orbit has size 1 or 3),
3. `C_{2,3} ≠ ∅`: `fh01A` is `C_2`-equivariant at scale 2, `fh01B` is `C_3`-equivariant at scale 3,
   and `(1 + ρ + ρ²) A = (1 + τ) B` pointwise,
4. `X_1 = ∅`: NO unrestricted scale-1 integer contraction exists at all! -/
theorem fh01_torsion_free_s3_global_obstruction :
    (∀ a b c : Fin 8, fh01Dist a a = 0 ∧ fh01Dist a b = fh01Dist b a ∧
      fh01Dist a c ≤ fh01Dist a b + fh01Dist b c) ∧
    (∀ a b : Fin 8, fh01Dist (fh01RhoV a) (fh01RhoV b) = fh01Dist a b ∧
      fh01Dist (fh01TauV a) (fh01TauV b) = fh01Dist a b) ∧
    (∀ v : Fin 8, fh01RhoV v = v → fh01TauV v = v) ∧
    (∀ j : Fin 6, fh01RhoC j ≠ j) ∧
    IsFH01Contraction 2 fh01A ∧
    (∀ v j, fh01A (fh01TauV v) (fh01TauC j) = fh01A v j) ∧
    IsFH01Contraction 3 fh01B ∧
    (∀ v j, fh01B (fh01RhoV v) (fh01RhoC j) = fh01B v j) ∧
    (∀ v j, fh01A v j + fh01A (fh01RhoV v) (fh01RhoC j) +
        fh01A (fh01RhoV (fh01RhoV v)) (fh01RhoC (fh01RhoC j)) =
      fh01B v j + fh01B (fh01TauV v) (fh01TauC j)) ∧
    ¬ ∃ f, IsFH01Contraction 1 f := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, ?_, by decide, by decide, ?_⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · rintro ⟨f, hpins, hbox, hcontr⟩
    have h0 : fh01L1 (f 7) (f 0) ≤ 2 := by
      simpa [fh01Dist] using hcontr 7 0
    have h1 : fh01L1 (f 7) (f 1) ≤ 4 := by
      simpa [fh01Dist] using hcontr 7 1
    have h2 : fh01L1 (f 7) (f 2) ≤ 4 := by
      simpa [fh01Dist] using hcontr 7 2
    have h3 : fh01L1 (f 7) (f 3) ≤ 4 := by
      simpa [fh01Dist] using hcontr 7 3
    have h4 : fh01L1 (f 7) (f 4) ≤ 4 := by
      simpa [fh01Dist] using hcontr 7 4
    have h5 : fh01L1 (f 7) (f 5) ≤ 4 := by
      simpa [fh01Dist] using hcontr 7 5
    have h6 : fh01L1 (f 7) (f 6) ≤ 4 := by
      simpa [fh01Dist] using hcontr 7 6
    have hp0 : ∀ j, f 0 j = 0 := fun j => by simpa [fh01PinVal] using hpins 0 (by decide) j
    have hp1 : ∀ j, f 1 j = fh01PinVal 1 j := fun j => by simpa using hpins 1 (by decide) j
    have hp2 : ∀ j, f 2 j = fh01PinVal 2 j := fun j => by simpa using hpins 2 (by decide) j
    have hp3 : ∀ j, f 3 j = fh01PinVal 3 j := fun j => by simpa using hpins 3 (by decide) j
    have hp4 : ∀ j, f 4 j = fh01PinVal 4 j := fun j => by simpa using hpins 4 (by decide) j
    have hp5 : ∀ j, f 5 j = fh01PinVal 5 j := fun j => by simpa using hpins 5 (by decide) j
    have hp6 : ∀ j, f 6 j = fh01PinVal 6 j := fun j => by simpa using hpins 6 (by decide) j
    have hb0 := hbox 7 0; have hb1 := hbox 7 1; have hb2 := hbox 7 2
    have hb3 := hbox 7 3; have hb4 := hbox 7 4; have hb5 := hbox 7 5
    simp [fh01L1, Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hp5, hp6,
      fh01PinVal, Nat.dist] at h0 h1 h2 h3 h4 h5 h6
    omega

end FH01GlobalObstruction

/-! ## Section 5: `FH-02` (`PROSP-C44-02`) — Balanced Purifier-Pinned 5-Pin HEI Integer Rigidity -/

section FH02PurifierPinnedHEI

/-- 5-pin (parties `0..3` = `A..D` + purifier `4 = O`) balanced valid HEI
`MMI(A,B,D) + MMI(A,B,CD) + SA(BC,D)`:
`S(BC) + 2 S(AB) + S(ACD) + S(BD) + S(AD) ≥ 2 S(A) + 2 S(B) + S(CD) + S(ABD) + S(ABCD)`. -/
def fh02L : Fin 5 → Finset (Fin 5) :=
  ![{1, 2}, {0, 1}, {0, 2, 3}, {1, 3}, {0, 3}]

def fh02R : Fin 5 → Finset (Fin 5) :=
  ![{0}, {1}, {2, 3}, {0, 1, 3}, {0, 1, 2, 3}]

def fh02Alpha : Fin 5 → ℕ := ![1, 2, 1, 1, 1]
def fh02Beta : Fin 5 → ℕ := ![2, 2, 1, 1, 1]

/-- Word encoding helper `Fin 5 → Bool` ↔ `Fin 32`. -/
def word5Idx (w : Fin 5 → Bool) : Fin 32 :=
  ⟨(if w 0 then 1 else 0) + (if w 1 then 2 else 0) + (if w 2 then 4 else 0) +
   (if w 3 then 8 else 0) + (if w 4 then 16 else 0), by
    cases w 0 <;> cases w 1 <;> cases w 2 <;> cases w 3 <;> cases w 4 <;> decide⟩

def fh02F1Table : Fin 32 → Fin 5 → ℕ :=
  ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,1,0,1,1],
    ![0,0,0,0,1], ![0,0,1,0,1], ![1,0,0,1,1], ![0,0,0,1,1],
    ![0,0,0,0,1], ![0,1,0,0,1], ![0,1,0,1,1], ![0,2,0,1,1],
    ![0,0,1,0,1], ![0,0,0,0,1], ![0,0,0,1,1], ![0,1,0,1,1],
    ![0,0,0,0,1], ![0,0,0,0,1], ![1,0,0,1,1], ![0,0,0,1,1],
    ![0,0,0,1,1], ![0,0,0,0,1], ![2,0,0,1,1], ![1,0,0,1,1],
    ![0,0,1,0,1], ![0,0,0,0,1], ![0,0,0,1,1], ![0,1,0,1,1],
    ![0,0,1,1,1], ![0,0,1,0,1], ![1,0,0,1,1], ![0,0,0,1,1]]

def fh02F2Table : Fin 32 → Fin 5 → ℕ :=
  ![![0,0,0,0,0], ![0,0,0,0,2], ![0,0,0,2,2], ![0,2,0,2,2],
    ![0,0,0,0,2], ![0,0,2,0,2], ![2,0,0,2,2], ![0,0,0,2,2],
    ![0,0,0,1,1], ![0,0,0,2,2], ![0,2,0,2,2], ![0,4,0,2,2],
    ![0,0,1,1,2], ![0,0,1,1,2], ![0,0,0,2,2], ![0,2,0,2,2],
    ![0,0,0,0,2], ![0,0,0,0,2], ![2,0,0,2,2], ![0,0,0,2,2],
    ![0,0,0,2,2], ![0,0,0,0,2], ![4,0,0,2,2], ![2,0,0,2,2],
    ![0,0,0,2,2], ![0,0,0,2,2], ![0,0,0,2,2], ![0,2,0,2,2],
    ![0,0,2,2,2], ![0,0,0,2,2], ![2,0,0,2,2], ![0,0,0,2,2]]

def fh02W12 : Fin 5 → Bool := ![false, false, true, true, false]
def fh02W13 : Fin 5 → Bool := ![true, false, true, true, false]

/-- **Theorem (`FH-02` / `PROSP-C44-02`):**
The 5-pin balanced purifier-pinned (`O = 4 ↦ 0^5 ↦ 0^5`) valid holographic entropy inequality
`MMI(A,B,D) + MMI(A,B,CD) + SA(BC,D)` on the full weighted 5-cube `{0,1}^5` exhibits genuine
integer-specific rigidity (`Tight(P_ℚ) ≠ Tight(P_{ℤ,1})`):
1. Exact party balance across all 4 parties + purifier `O` omitted from all terms,
2. Full-cube `k = 1` contraction certificate exists (hence valid HEI on all RT graphs via `Counts.Cert.sound`),
3. Edge `(fh02W12, fh02W13)` (weight `1`) is **UNIVERSALLY TIGHT** (`l1 = 1`) across EVERY full-cube `k = 1` cert,
4. Full-cube `k = 2` contraction certificate exists with **STRICT SLACK** (`l1 = 0 < 2`) on the same edge! -/
theorem fh02_balanced_purifier_pinned_hei_integer_rigidity :
    (∀ p : Fin 5, (∑ i : Fin 5, if p ∈ fh02L i then fh02Alpha i else 0) =
      (∑ j : Fin 5, if p ∈ fh02R j then fh02Beta j else 0)) ∧
    (∀ i, (4 : Fin 5) ∉ fh02L i) ∧ (∀ j, (4 : Fin 5) ∉ fh02R j) ∧
    Nonempty (Cert fh02L fh02R fh02Alpha fh02Beta (fun _ => True) 1) ∧
    (∀ C : Cert fh02L fh02R fh02Alpha fh02Beta (fun _ => True) 1,
      Counts.l1 (C.value fh02W12) (C.value fh02W13) = 1) ∧
    (∃ C : Cert fh02L fh02R fh02Alpha fh02Beta (fun _ => True) 2,
      Counts.l1 (C.value fh02W12) (C.value fh02W13) = 0) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨⟨fun w => fh02F1Table (word5Idx w), fun _ => trivial, ?_, ?_, ?_⟩⟩
    · intro x _ j; revert x j; decide
    · intro c j; revert c j; decide
    · intro x _ y _; revert x y; decide
  · intro C
    have hle : Counts.l1 (C.value fh02W12) (C.value fh02W13) ≤ 1 := by
      have h := C.contracts fh02W12 trivial fh02W13 trivial
      have hd : Weighted.distance fh02Alpha fh02W12 fh02W13 = 1 := by decide
      rw [hd] at h; simpa using h
    by_contra hne
    have hzero : Counts.l1 (C.value fh02W12) (C.value fh02W13) = 0 := by omega
    have heq_val : ∀ j : Fin 5, C.value fh02W12 j = C.value fh02W13 j := by
      intro j
      have hj0 : Nat.dist (C.value fh02W12 j) (C.value fh02W13 j) = 0 :=
        (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j)
      unfold Nat.dist at hj0; omega
    -- Pull the 4 pin constraints on x = C.value fh02W12 = C.value fh02W13:
    -- O (4) -> (0,0,0,0,0) at dist 2 from w12
    -- D (3) -> (0,0,1,1,1) at dist 1 from w12
    -- C (2) -> (0,0,1,0,1) at dist 1 from w13
    -- B (1) -> (0,2,0,1,1) at dist 3 from w13
    have cO : Counts.l1 (C.value fh02W12) (C.value (pin fh02L 4)) ≤ 2 := by
      have h := C.contracts fh02W12 trivial (pin fh02L 4) trivial
      have hd : Weighted.distance fh02Alpha fh02W12 (pin fh02L 4) = 2 := by decide
      rw [hd] at h; simpa using h
    have cD : Counts.l1 (C.value fh02W12) (C.value (pin fh02L 3)) ≤ 1 := by
      have h := C.contracts fh02W12 trivial (pin fh02L 3) trivial
      have hd : Weighted.distance fh02Alpha fh02W12 (pin fh02L 3) = 1 := by decide
      rw [hd] at h; simpa using h
    have cC : Counts.l1 (C.value fh02W13) (C.value (pin fh02L 2)) ≤ 1 := by
      have h := C.contracts fh02W13 trivial (pin fh02L 2) trivial
      have hd : Weighted.distance fh02Alpha fh02W13 (pin fh02L 2) = 1 := by decide
      rw [hd] at h; simpa using h
    have cB : Counts.l1 (C.value fh02W13) (C.value (pin fh02L 1)) ≤ 3 := by
      have h := C.contracts fh02W13 trivial (pin fh02L 1) trivial
      have hd : Weighted.distance fh02Alpha fh02W13 (pin fh02L 1) = 3 := by decide
      rw [hd] at h; simpa using h
    have hb0 := C.bound fh02W12 trivial 0
    have hb1 := C.bound fh02W12 trivial 1
    have hb2 := C.bound fh02W12 trivial 2
    have hb3 := C.bound fh02W12 trivial 3
    have hb4 := C.bound fh02W12 trivial 4
    simp [fh02Beta] at hb0 hb1 hb2 hb3 hb4
    have pO : ∀ j, C.value (pin fh02L 4) j = (![0,0,0,0,0] : Fin 5 → ℕ) j := fun j => by
      rw [C.boundary]; fin_cases j <;> decide
    have pD : ∀ j, C.value (pin fh02L 3) j = (![0,0,1,1,1] : Fin 5 → ℕ) j := fun j => by
      rw [C.boundary]; fin_cases j <;> decide
    have pC : ∀ j, C.value (pin fh02L 2) j = (![0,0,1,0,1] : Fin 5 → ℕ) j := fun j => by
      rw [C.boundary]; fin_cases j <;> decide
    have pB : ∀ j, C.value (pin fh02L 1) j = (![0,2,0,1,1] : Fin 5 → ℕ) j := fun j => by
      rw [C.boundary]; fin_cases j <;> decide
    simp [Counts.l1, Fin.sum_univ_five, pO, pD, pC, pB, ← heq_val, Nat.dist] at cO cD cC cB
    omega
  · refine ⟨⟨fun w => fh02F2Table (word5Idx w), fun _ => trivial, ?_, ?_, ?_⟩, ?_⟩
    · intro x _ j; revert x j; decide
    · intro c j; revert c j; decide
    · intro x _ y _; revert x y; decide
    · change Counts.l1 (fh02F2Table (word5Idx fh02W12)) (fh02F2Table (word5Idx fh02W13)) = 0
      decide

end FH02PurifierPinnedHEI

/-! ## Section 6: `R5` (`PROSP-C44-04`) — Extremality in the Subadditivity Cone `SAC_5` & Full `SAC_7` / `HEC_7` -/

section R5Extremality

/-- The 31 nonempty subsets of `{0,1,2,3,4}` (`A, C, E, G, B`) in `arXiv:1903.09148` Table 3 order. -/
def r5Splits : Fin 31 → Finset (Fin 6) :=
  ![{0},{1},{2},{3},{4},
    {0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4},
    {0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},{0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4},
    {0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,3,4}]

/-- Integer entries of `r5Vec` for fast decidable arithmetic. -/
def r5VecZ : Array ℤ :=
  #[1,1,1,1,2, 2,2,2,3,2,2,3,2,3,3, 3,3,2,3,4,4,3,4,4,4, 4,3,3,3,3, 2]

/-- The exact 31-coordinate entropy vector of `G_{R5}` (= Hernández-Cuenca 2019 Ray 9 / `AHC (5,3,3)`). -/
def r5Vec (i : Fin 31) : ℚ := (r5VecZ.getD i.val 0 : ℚ)

/-- Purified subadditivity cone on `m` terminals (including purifier). -/
def SatisfiesPurifiedSA {m : ℕ} (S : Finset (Fin m) → ℚ) : Prop :=
  S ∅ = 0 ∧ (∀ X, 0 ≤ S X) ∧ (∀ X, S (Finset.univ \ X) = S X) ∧
  (∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y)

/-- The 30 disjoint purified-SA pairs `(X, Y)` tight on `r5Vec` with exact rank 30 in `ℚ^31`. -/
def r5SAPairs : Fin 30 → Finset (Fin 6) × Finset (Fin 6) :=
  ![({0},{1,2,3}), ({0,2,3},{1}), ({0,1,4},{2}), ({0,1,4},{3}), ({0,2},{4}),
    ({0,1},{2,3}), ({0,2},{1,3}), ({0,3},{1,2}), ({0,4},{2}), ({0},{1,2}),
    ({0,2},{1}), ({0},{2,3,5}), ({0,1},{3}), ({0},{2,4}), ({0},{3,4}),
    ({0},{1,3}), ({0},{1}), ({0,1},{2}), ({0,5},{1}), ({0,3},{4}),
    ({1,2},{4}), ({0,2},{5}), ({0,3},{5}), ({0,1},{5}), ({0},{2,5}),
    ({0},{1,5}), ({0},{3,5}), ({2,3},{4}), ({1,2},{5}), ({4},{5})]

/-- Canonical index of each of the 30 SA triples `(a, b, c)` representing `S[a] + S[b] = S[c]`. -/
def r5SAIdxArr : Array (Fin 31 × Fin 31 × Fin 31) :=
  #[(0,21,25), (18,1,25), (17,2,26), (17,3,27), (6,4,19),
    (5,12,25), (6,10,25), (7,9,25), (8,2,19), (0,9,15),
    (6,1,15), (0,17,11), (5,3,16), (0,13,19), (0,14,20),
    (0,10,16), (0,1,5), (5,2,15), (29,1,24), (7,4,20),
    (9,4,22), (6,30,23), (7,30,22), (5,30,24), (0,27,23),
    (0,28,24), (0,26,22), (12,4,24), (9,30,20), (4,30,25)]

def r5SAIdx (r : Fin 30) : Fin 31 × Fin 31 × Fin 31 := r5SAIdxArr.getD r.val (0, 0, 0)

/-- The `30 × 30` integer matrix `M` of the 30 SA equations on columns `1..30`. -/
def r5MatM (r k : Fin 30) : ℤ :=
  let t := r5SAIdx r
  (if t.1 = k.succ then 1 else 0) + (if t.2.1 = k.succ then 1 else 0) -
    (if t.2.2 = k.succ then 1 else 0)

/-- Explicit integer inverse certificate `N = 2 * M⁻¹` (`N * M = 2 * I_30`) stored as O(1) Array. -/
def r5MatNArr : Array (Array ℤ) :=
  #[#[0, 0, -1, 1, 0, 0, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, 0, 1, 0, -1, 1, -1, 0, 0, 1, 0, -1, 0, 1, 0],
    #[0, 0, 0, 0, 0, -1, 0, 1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0],
    #[0, 0, -1, 1, 0, -1, 1, 0, 0, -1, 0, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, -1, 1, -1, 1, 0, -1, 1, 1, 0],
    #[0, 0, -1, 1, 0, -1, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, -2, 1, 0, -1, 1, -1, 0, -1, 1, 0, -1, 1, 1, 1],
    #[0, 0, -1, 1, 0, 0, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, -2, 1, 0, -1, 1, -1, 0, 0, 1, 0, -1, 0, 1, 0],
    #[0, 0, 0, 0, 0, -1, 0, 1, 0, -2, 2, 0, 0, 0, 0, 0, -2, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0],
    #[0, 0, -1, 1, 0, -1, -1, 2, 0, -3, 2, 0, -1, 0, 0, 1, -2, 1, 0, -1, 0, -1, 1, -1, 1, 0, -1, 1, 1, 0],
    #[0, 0, -1, 1, -2, -1, -1, 1, 2, -3, 4, 0, -1, 0, 0, 1, -4, -1, 0, -1, 1, -1, 0, -1, 1, 0, -1, 1, 1, 1],
    #[0, 0, -1, 1, 0, -1, -1, 2, 0, -3, 2, 0, -1, 0, 0, 1, -2, 1, 0, -2, 1, -1, 0, -1, 1, 0, -1, 1, 2, 0],
    #[0, 0, -2, 2, 0, -1, 0, 1, 0, -4, 2, 0, -2, 0, 0, 2, -2, 2, 0, -2, 1, -2, 1, -1, 2, 0, -2, 1, 2, 0],
    #[0, 0, 0, 2, 0, -1, -2, 2, 0, -4, 4, -2, -2, 0, 0, 2, -4, 0, 0, -2, 0, -2, 0, -1, 2, 0, 0, 1, 2, 1],
    #[0, 0, -1, 1, 0, 0, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, -2, 1, 0, -2, 0, -1, 1, -2, 1, 0, -1, 2, 2, 0],
    #[0, 0, -1, 1, -2, -2, -1, 2, 0, -5, 4, 0, -1, 2, 0, 1, -4, 1, 0, -2, 1, -1, 0, -2, 1, 0, -1, 2, 2, 1],
    #[0, 0, -2, 2, 0, -2, -2, 3, 0, -6, 4, 0, -2, 0, 2, 2, -4, 2, 0, -4, 1, -2, 1, -2, 2, 0, -2, 2, 2, 1],
    #[0, 0, -1, 1, 0, -1, -1, 2, 0, -5, 2, 0, -1, 0, 0, 1, -2, 1, 0, -2, 1, -1, 0, -1, 1, 0, -1, 1, 2, 0],
    #[0, 0, -2, 2, 0, -1, 0, 1, 0, -4, 2, 0, -2, 0, 0, 0, -2, 2, 0, -2, 1, -2, 1, -1, 2, 0, -2, 1, 2, 0],
    #[0, 0, 0, 2, 0, -1, -2, 2, 0, -4, 4, 0, -2, 0, 0, 2, -4, 0, 0, -2, 0, -2, 0, -1, 2, 0, 0, 1, 2, 1],
    #[0, 2, -1, 1, 0, -2, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, -4, 1, 0, -2, 0, -1, 1, -2, 1, 0, -1, 2, 2, 0],
    #[0, 0, -1, 1, -2, -2, -1, 2, 0, -5, 4, 0, -1, 0, 0, 1, -4, 1, 0, -2, 1, -1, 0, -2, 1, 0, -1, 2, 2, 1],
    #[0, 0, -2, 2, 0, -2, -2, 3, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -4, 1, -2, 1, -2, 2, 0, -2, 2, 2, 1],
    #[2, 0, -2, 2, 0, -2, -2, 2, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -3, 1, -2, 1, -2, 2, 0, -2, 2, 3, 0],
    #[0, 0, -2, 2, 0, -2, -2, 3, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -3, 0, -2, 0, -2, 2, 0, -2, 2, 3, 1],
    #[0, 0, -1, 1, 0, -2, -1, 2, 0, -5, 4, 0, -1, 0, 0, 1, -4, 1, 0, -3, 0, -3, 1, -2, 1, 0, -1, 2, 3, 1],
    #[0, 0, -2, 2, 0, -1, -2, 2, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -3, 1, -2, 1, -3, 2, 0, -2, 1, 3, 1],
    #[0, 0, -2, 2, 0, -2, -2, 2, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -3, 1, -2, 1, -2, 2, 0, -2, 2, 3, 0],
    #[0, 0, -2, 2, 0, -2, -2, 3, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -3, 0, -2, 0, -2, 2, 0, 0, 2, 3, 1],
    #[0, 0, -1, 1, 0, -2, -1, 2, 0, -5, 4, 0, -1, 0, 0, 1, -4, 1, 0, -3, 0, -3, 1, -2, 3, 0, -1, 2, 3, 1],
    #[0, 0, -2, 2, 0, -1, -2, 2, 0, -6, 4, 0, -2, 0, 0, 2, -4, 2, 0, -3, 1, -2, 1, -3, 2, 2, -2, 1, 3, 1],
    #[0, 0, -1, 1, 0, -1, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, -4, 1, 2, -2, 0, -1, 1, -3, 1, 0, -1, 1, 2, 1],
    #[0, 0, -1, 1, 0, -1, -1, 1, 0, -3, 2, 0, -1, 0, 0, 1, -2, 1, 0, -2, 0, -1, 1, -1, 1, 0, -1, 1, 2, 1]]

def r5MatN (i r : Fin 30) : ℤ := (r5MatNArr.getD i.val #[]).getD r.val 0

private lemma r5_NM_eq_twoI (i k : Fin 30) :
    (∑ r : Fin 30, r5MatN i r * r5MatM r k) = if i = k then 2 else 0 := by
  revert i k; decide

private lemma r5_vecZ_tight (r : Fin 30) :
    r5VecZ.getD (r5SAIdx r).1.val 0 + r5VecZ.getD (r5SAIdx r).2.1.val 0 =
      r5VecZ.getD (r5SAIdx r).2.2.val 0 := by
  revert r; decide

private lemma r5_vec_tight (r : Fin 30) :
    r5Vec (r5SAIdx r).1 + r5Vec (r5SAIdx r).2.1 = r5Vec (r5SAIdx r).2.2 := by
  simp only [r5Vec]
  exact_mod_cast r5_vecZ_tight r

private lemma r5_pairs_disjoint (r : Fin 30) :
    Disjoint (r5SAPairs r).1 (r5SAPairs r).2 := by
  revert r; decide

private lemma r5_pairs_match_idx (r : Fin 30) :
    ((r5SAPairs r).1 = r5Splits (r5SAIdx r).1 ∨ Finset.univ \ (r5SAPairs r).1 = r5Splits (r5SAIdx r).1) ∧
    ((r5SAPairs r).2 = r5Splits (r5SAIdx r).2.1 ∨ Finset.univ \ (r5SAPairs r).2 = r5Splits (r5SAIdx r).2.1) ∧
    (((r5SAPairs r).1 ∪ (r5SAPairs r).2) = r5Splits (r5SAIdx r).2.2 ∨
      Finset.univ \ ((r5SAPairs r).1 ∪ (r5SAPairs r).2) = r5Splits (r5SAIdx r).2.2) := by
  revert r; decide

private lemma sa_eval_norm {S : Finset (Fin 6) → ℚ} (hS : SatisfiesPurifiedSA S)
    {X Y : Finset (Fin 6)} (h : X = Y ∨ Finset.univ \ X = Y) : S X = S Y := by
  rcases h with rfl | hcomp
  · rfl
  · rw [← hS.2.2.1 X, hcomp]

/-- **Theorem (`PROSP-C44-04` — `R5` Extreme Ray of `SAC_5`):**
Any decomposition `S1 + S2 = r5Vec` in the purified subadditivity cone `SAC_5` (which contains
`QEC_5` and `HEC_5`) is strictly proportional: `S1 = (S1 {0}) • r5Vec` and `S2 = (S2 {0}) • r5Vec`. -/
theorem r5_extreme_in_sac5 (S1 S2 : Finset (Fin 6) → ℚ)
    (h1 : SatisfiesPurifiedSA S1) (h2 : SatisfiesPurifiedSA S2)
    (hsum : ∀ i : Fin 31, S1 (r5Splits i) + S2 (r5Splits i) = r5Vec i) :
    (∀ i : Fin 31, S1 (r5Splits i) = S1 (r5Splits 0) * r5Vec i) ∧
    (∀ i : Fin 31, S2 (r5Splits i) = S2 (r5Splits 0) * r5Vec i) := by
  -- Step 1: Every one of the 30 SA inequalities is forced to EQUALITY on S1 (and S2)
  have heq1 : ∀ r : Fin 30, S1 (r5Splits (r5SAIdx r).1) + S1 (r5Splits (r5SAIdx r).2.1) =
      S1 (r5Splits (r5SAIdx r).2.2) := by
    intro r
    have hm := r5_pairs_match_idx r
    have hdisj := r5_pairs_disjoint r
    have hle1 : S1 (r5Splits (r5SAIdx r).2.2) ≤ S1 (r5Splits (r5SAIdx r).1) + S1 (r5Splits (r5SAIdx r).2.1) := by
      rw [← sa_eval_norm h1 hm.1, ← sa_eval_norm h1 hm.2.1, ← sa_eval_norm h1 hm.2.2]
      exact h1.2.2.2 _ _ hdisj
    have hle2 : S2 (r5Splits (r5SAIdx r).2.2) ≤ S2 (r5Splits (r5SAIdx r).1) + S2 (r5Splits (r5SAIdx r).2.1) := by
      rw [← sa_eval_norm h2 hm.1, ← sa_eval_norm h2 hm.2.1, ← sa_eval_norm h2 hm.2.2]
      exact h2.2.2.2 _ _ hdisj
    have ht := r5_vec_tight r
    have hs1 := hsum (r5SAIdx r).1
    have hs2 := hsum (r5SAIdx r).2.1
    have hs3 := hsum (r5SAIdx r).2.2
    linarith
  -- Step 2: Apply exact inverse certificate `r5MatN` (`N * M = 2 * I_30`) to prove `d k = 0` for all `k`
  let d : Fin 30 → ℚ := fun k => S1 (r5Splits k.succ) - S1 (r5Splits 0) * r5Vec k.succ
  have hd_row : ∀ r : Fin 30, (∑ k : Fin 30, (r5MatM r k : ℚ) * d k) = 0 := by
    intro r
    have hpick : ∀ (j : Fin 31),
        (∑ k : Fin 30, (if j = k.succ then (1 : ℚ) else 0) * d k) =
          S1 (r5Splits j) - S1 (r5Splits 0) * r5Vec j := by
      intro j
      refine Fin.cases ?_ ?_ j
      · have hv0 : r5Vec 0 = 1 := by decide
        simp [(Fin.succ_ne_zero _).symm, hv0]
      · intro k0
        simp only [Fin.succ_inj]
        rw [Finset.sum_eq_single k0]
        · simp [d]
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
    have hsum_eq : (∑ k : Fin 30, (r5MatM r k : ℚ) * d k) =
        (∑ k : Fin 30, (if (r5SAIdx r).1 = k.succ then (1 : ℚ) else 0) * d k) +
        (∑ k : Fin 30, (if (r5SAIdx r).2.1 = k.succ then (1 : ℚ) else 0) * d k) -
        (∑ k : Fin 30, (if (r5SAIdx r).2.2 = k.succ then (1 : ℚ) else 0) * d k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [r5MatM, Int.cast_sub, Int.cast_add]
      split_ifs <;> ring
    rw [hsum_eq, hpick, hpick, hpick]
    have ht := r5_vec_tight r
    have he := heq1 r
    have htmul : S1 (r5Splits 0) * r5Vec (r5SAIdx r).1 + S1 (r5Splits 0) * r5Vec (r5SAIdx r).2.1 =
        S1 (r5Splits 0) * r5Vec (r5SAIdx r).2.2 := by
      rw [← mul_add, ht]
    linarith
  have hS1 : ∀ i : Fin 31, S1 (r5Splits i) = S1 (r5Splits 0) * r5Vec i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · have hv0 : r5Vec 0 = 1 := by decide
      rw [hv0, mul_one]
    · intro k0
      have hzero : (2 : ℚ) * d k0 = 0 := by
        calc (2 : ℚ) * d k0
            = ∑ k : Fin 30, ((if k0 = k then (2 : ℤ) else 0 : ℤ) : ℚ) * d k := by
              rw [Finset.sum_eq_single k0]
              · simp
              · intro b _ hb; simp [hb.symm]
              · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
          _ = ∑ k : Fin 30, (∑ r : Fin 30, (r5MatN k0 r : ℚ) * (r5MatM r k : ℚ)) * d k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              have hnm := r5_NM_eq_twoI k0 k
              exact_mod_cast hnm.symm
          _ = ∑ r : Fin 30, (r5MatN k0 r : ℚ) * (∑ k : Fin 30, (r5MatM r k : ℚ) * d k) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              rw [hd_row r, mul_zero]
      have hdk : d k0 = 0 := by linarith
      dsimp [d] at hdk
      linarith
  refine ⟨hS1, fun i => ?_⟩
  have hs := hsum i
  have h1i := hS1 i
  have hs0 := hsum 0
  have hv0 : r5Vec 0 = 1 := by decide
  rw [hv0] at hs0
  have hmul : (S1 (r5Splits 0) + S2 (r5Splits 0)) * r5Vec i = r5Vec i := by rw [hs0, one_mul]
  rw [add_mul] at hmul
  linarith

/-- **Face-Isomorphism Lifting Lemma (`SAC_5 ↪ SAC_7` via Zero-Entropy Parties `D, F`):**
If `S` satisfies purified subadditivity on `Fin 8` (`A..G, O`) and `S {p} = 0`, then inserting or
deleting `p` leaves `S X` invariant (`S (X ∪ {p}) = S X`). Applied to `D = 3` and `F = 5`, this
lifts `r5_extreme_in_sac5` directly to extremality of `R5` in the full 7-party cones `SAC_7` and `HEC_7`. -/
theorem purified_sa_zero_party_decouples {m : ℕ} (S : Finset (Fin m) → ℚ)
    (hS : SatisfiesPurifiedSA S) (p : Fin m) (hp0 : S {p} = 0) (X : Finset (Fin m)) :
    S (insert p X) = S X := by
  by_cases hmem : p ∈ X
  · rw [Finset.insert_eq_of_mem hmem]
  · have hdisj1 : Disjoint X {p} := by simp [hmem]
    have hle1 : S (insert p X) ≤ S X := by
      have h1 := hS.2.2.2 X {p} hdisj1
      rw [Finset.union_singleton, hp0, add_zero] at h1
      exact h1
    have hdisj2 : Disjoint (Finset.univ \ insert p X) {p} := by
      rw [Finset.disjoint_singleton_right]
      simp
    have hunion : (Finset.univ \ insert p X) ∪ {p} = Finset.univ \ X := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      by_cases hyp : y = p
      · subst hyp; simp [hmem]
      · simp [hyp]
    have hle2 : S X ≤ S (insert p X) := by
      have h2 := hS.2.2.2 (Finset.univ \ insert p X) {p} hdisj2
      rw [hunion, hS.2.2.1 X, hS.2.2.1 (insert p X), hp0, add_zero] at h2
      exact h2
    linarith

end R5Extremality

end Emergence.Phase52IntegralLifting
