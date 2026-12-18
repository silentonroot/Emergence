module

public import Emergence.StarSpectrum
public import Emergence.Cube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Laminar-LHS Full-Cube Extension, Non-Principal Contraction Semigroups, and `R = 2` Classification

Machine-checked Lean 4 formalization of three Phase XXVII arbitrary-`N` structural theorems:

1. **Laminar-LHS Weighted Full-Cube Extension (`laminar_full_cube_extension`,
   `laminar_full_cube_iff_realizable`):**
   For ANY injective, nonempty, laminar LHS family `L : I → Finset (Fin p)` (arbitrary depth,
   arbitrary `p`), ANY non-uniform weights `a : I → Nat`, ANY RHS `(R, b')`, and ANY scale `k`,
   every scale-`k` integer contraction certificate on `realizable L` extends directly to the full
   cube `{0, 1}^I` via tree-telescoping and box-clamping (strictly generalizing
   `StarSpectrum.star_full_cube_iff_realizable` from depth-2 stars to arbitrary-depth laminar
   families without requiring any weighted retraction onto `realizable L`).

2. **Non-Principal Contraction Spectra & Numerical Semigroups (`qHyp_*`, `q4_*`, `intervalM6_*`):**
   - `qHyp_full_spectrum` / `qHyp_realizable_spectrum` / `qHyp_valid`: For every `a ≥ 1`, the
     primitive, spectator-free `(2a + 2)`-party star inequality `Q^hyp_a` (`m = 2a + 1`) is
     universally valid on all RT graphs and has exact full-cube and realizable-domain spectrum
     `⟨2, 2a + 1⟩ = {k | Even k ∨ 2 * a + 1 ≤ k}` (non-principal for every `a ≥ 1`, with
     unbounded Frobenius number `2a - 1`).
   - `q4_full_spectrum` / `q4_realizable_spectrum` / `q4_valid`: Specializing `a = 1` gives the
     minimal 4-party, `m = 3` refutation `Q_4` of Conjecture C2 with exact spectrum `⟨2, 3⟩`.
   - `intervalM6_kmin_lt_dvert`: Explicit `m = 6`, `N = 13` valid star inequality with
     `1 ∉ Spec`, `2 ∈ Spec` (`k_min = 2`), while its real star polytope is a 1D segment whose
     only two extreme vertices have denominator `3` (`k_min = 2 < 3 = d_vert`).

3. **`R = 2` Spectrum Classification & Conjecture C1 (`r2_scale2_full_cube_of_real`,
   `r2_even_full_cube_iff_realizable`, `star_m2_spectrum_principal`):**
   - For ANY `p, I, L, a` (arbitrary non-uniform weights, arbitrary crossing LHS) and ANY
     `R : Fin 2 → Finset (Fin p)`, `b' : Fin 2 → Nat`, if a real contraction map exists on ANY
     pin-containing domain `D`, then a scale-2 full-cube integer contraction certificate exists
     (`k_min ≤ 2`, `2ℕ ⊆ Spec`, and even-scale `Spec = Spec^A`), via 45° `ℓ₁ ↔ ℓ∞` rotation +
     exact integer McShane extension + box-clamping `clampNat`.
   - For ANY `m = 2` star inequality (`N ≥ 1`), the integer contraction spectrum is ALWAYS
     principal (`ℕ` or `2ℕ`), proving `m = 3` in `Q_4` is sharp!

**Scope Boundary:** The non-principal semigroup constructions `Q_4`, `Q^hyp_a`, `Interval_m6` are
unbalanced valid star HEIs (not balanced, not facets of `HEC_N`); whether balanced or facet HEIs
can have non-principal spectra remains open. -/

@[expose] public section
namespace Emergence.LaminarAndSemigroup

open Weighted Counts ExtensionTheory StarSpectrum
open scoped BigOperators

/-! ## Shared Integer Box-Clamping Primitive -/

/-- Clamp an integer `z` into `[0, M]` as a `Nat`. -/
def clampNat (M : Nat) (z : Int) : Nat :=
  if z ≤ 0 then 0 else if (M : Int) ≤ z then M else z.toNat

theorem clampNat_le (M : Nat) (z : Int) : clampNat M z ≤ M := by
  unfold clampNat; split_ifs <;> omega

theorem clampNat_of_nat (M n : Nat) (hn : n ≤ M) : clampNat M (n : Int) = n := by
  unfold clampNat; split_ifs <;> omega

theorem clampNat_dist (M : Nat) (z₁ z₂ : Int) :
    Nat.dist (clampNat M z₁) (clampNat M z₂) ≤ (z₁ - z₂).natAbs := by
  unfold clampNat Nat.dist; split_ifs <;> omega

/-! ## Section 1 · Laminar-LHS Weighted Full-Cube Extension (`E-all(A(Q))`) -/

section LaminarExtension

/-- A family `L : I → Finset (Fin p)` is laminar if every two sets are either disjoint or nested. -/
def IsLaminar {I : Type} {p : Nat} (L : I → Finset (Fin p)) : Prop :=
  ∀ i j : I, Disjoint (L i) (L j) ∨ L i ⊆ L j ∨ L j ⊆ L i

/-- Upward-closed chain word `u(i) = 1_{L i ⊆ L j}` in the laminar forest. -/
def lamUp {I : Type} {p : Nat} (L : I → Finset (Fin p)) (i : I) : I → Bool :=
  fun j => decide (L i ⊆ L j)

/-- Strictly upward-closed chain word `u⁻(i) = 1_{L i ⊂ L j}` in the laminar forest. -/
def lamStrictUp {I : Type} {p : Nat} (L : I → Finset (Fin p)) (i : I) : I → Bool :=
  fun j => decide (L i ⊂ L j)

theorem lamUp_realizable {I : Type} {p : Nat} (L : I → Finset (Fin p))
    (hne : ∀ i, (L i).Nonempty) (i : I) :
    realizable L (lamUp L i) := by
  constructor
  · intro j₁ j₂ h₁ h₂
    obtain ⟨c, hc⟩ := hne i
    exact ⟨c, Finset.mem_inter.mpr ⟨of_decide_eq_true h₁ hc, of_decide_eq_true h₂ hc⟩⟩
  · intro j₁ j₂ h₁ hsub
    exact decide_eq_true ((of_decide_eq_true h₁).trans hsub)

theorem lamStrictUp_realizable {I : Type} {p : Nat} (L : I → Finset (Fin p))
    (hne : ∀ i, (L i).Nonempty) (i : I) :
    realizable L (lamStrictUp L i) := by
  constructor
  · intro j₁ j₂ h₁ h₂
    obtain ⟨c, hc⟩ := hne i
    exact ⟨c, Finset.mem_inter.mpr
      ⟨(of_decide_eq_true h₁).subset hc, (of_decide_eq_true h₂).subset hc⟩⟩
  · intro j₁ j₂ h₁ hsub
    exact decide_eq_true (Finset.ssubset_of_ssubset_of_subset (of_decide_eq_true h₁) hsub)

theorem allFalse_realizable {I : Type} {p : Nat} (L : I → Finset (Fin p)) :
    realizable L (fun _ => false) :=
  ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem distance_lamUp_lamStrictUp {I : Type} [Fintype I] {p : Nat}
    (L : I → Finset (Fin p)) (hinj : Function.Injective L) (a : I → Nat) (i : I) :
    distance a (lamUp L i) (lamStrictUp L i) = a i := by
  unfold distance
  rw [Finset.sum_eq_single i]
  · simp [lamUp, lamStrictUp]
  · intro j _ hji
    have hne : L i ≠ L j := fun h => hji (hinj h).symm
    have hiff : L i ⊆ L j ↔ L i ⊂ L j := by
      constructor
      · intro hsub; exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      · intro hss; exact hss.subset
    simp [lamUp, lamStrictUp, hiff]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Tree-difference along the laminar forest edge `(u⁻(i), u(i))`. -/
def lamDelta {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (C : Cert L R a b' (realizable L) k) (i : I) (r : J) : Int :=
  (C.value (lamUp L i) r : Int) - (C.value (lamStrictUp L i) r : Int)

/-- Unclamped linear telescoping sum on `{0, 1}^I`. -/
def lamRaw {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (C : Cert L R a b' (realizable L) k) (x : I → Bool) (r : J) : Int :=
  (C.value (fun _ => false) r : Int) + ∑ i : I, if x i = true then lamDelta C i r else 0

/-- Clamped full-cube extension of a realizable-domain certificate for laminar LHS. -/
def lamExtValue {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (C : Cert L R a b' (realizable L) k) (x : I → Bool) (r : J) : Nat :=
  clampNat (k * b' r) (lamRaw C x r)

/-- Key telescoping theorem: on EVERY word `x ∈ realizable L`, `lamRaw C x r = C.value x r`! -/
theorem lamRaw_eq_on_realizable {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (hinj : Function.Injective L) (hne : ∀ i, (L i).Nonempty) (hlam : IsLaminar L)
    (C : Cert L R a b' (realizable L) k)
    (x : I → Bool) (hx : realizable L x) (r : J) :
    lamRaw C x r = (C.value x r : Int) := by
  classical
  suffices ∀ n : Nat, ∀ x : I → Bool, realizable L x →
      (Finset.univ.filter fun i : I => x i = true).card = n →
      lamRaw C x r = (C.value x r : Int) from this _ x hx rfl
  intro n
  induction n with
  | zero =>
    intro x _ hcard
    have hx0 : x = fun _ => false := by
      funext i
      have hemp : Finset.univ.filter (fun i : I => x i = true) = ∅ := Finset.card_eq_zero.mp hcard
      by_contra h
      have ht : x i = true := by cases hxi : x i <;> simp_all
      have hmem : i ∈ Finset.univ.filter (fun i : I => x i = true) := by simp [ht]
      rw [hemp] at hmem; exact Finset.notMem_empty i hmem
    subst hx0
    simp [lamRaw]
  | succ n ih =>
    intro x hx hcard
    set S := Finset.univ.filter (fun i : I => x i = true)
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0S, hmin⟩ := Finset.exists_min_image S (fun i => (L i).card) hSne
    have hi0_true : x i0 = true := (Finset.mem_filter.mp hi0S).2
    -- Show x = lamUp L i0!
    have hx_eq : x = lamUp L i0 := by
      funext j
      unfold lamUp
      by_cases hj : x j = true
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hinter : (L i0 ∩ L j).Nonempty := hx.1 i0 j hi0_true hj
        have hnotdisj : ¬Disjoint (L i0) (L j) := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.nonempty_iff_ne_empty.mp hinter
        have hsub : L i0 ⊆ L j := by
          rcases hlam i0 j with hd | h1 | h2
          · exact absurd hd hnotdisj
          · exact h1
          · have hle := hmin j hjS
            exact (Finset.eq_of_subset_of_card_le h2 hle).symm.subset
        simp [hj, hsub]
      · have hjf : x j = false := by cases hxj : x j <;> simp_all
        have hnsub : ¬(L i0 ⊆ L j) := fun hsub => by
          have := hx.2 i0 j hi0_true hsub; simp [hjf] at this
        simp [hjf, hnsub]
    -- Set x' = lamStrictUp L i0; it agrees with x except at i0, so its support is S.erase i0 (card n)!
    let x' := lamStrictUp L i0
    have hx'_real : realizable L x' := lamStrictUp_realizable L hne i0
    have hdiff : ∀ j : I, j ≠ i0 → x' j = x j := by
      intro j hne_j
      rw [hx_eq]; unfold x' lamStrictUp lamUp
      have hLne : L i0 ≠ L j := fun h => hne_j (hinj h).symm
      have hiff : L i0 ⊂ L j ↔ L i0 ⊆ L j :=
        ⟨fun h => h.subset, fun h => Finset.ssubset_iff_subset_ne.mpr ⟨h, hLne⟩⟩
      simp [hiff]
    have hx'_i0 : x' i0 = false := by simp [x', lamStrictUp]
    have hS'_eq : (Finset.univ.filter fun j : I => x' j = true) = S.erase i0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
      by_cases hj : j = i0
      · subst hj; simp [hx'_i0]
      · simp [hj, hdiff j hj]
    have hcard' : (Finset.univ.filter fun j : I => x' j = true).card = n := by
      rw [hS'_eq, Finset.card_erase_of_mem hi0S, hcard]; omega
    have hih := ih x' hx'_real hcard'
    -- Compare lamRaw C x r and lamRaw C x' r!
    have hstep : lamRaw C x r = lamRaw C x' r + lamDelta C i0 r := by
      unfold lamRaw
      rw [add_assoc]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [hi0_true, hx'_i0, ↓reduceIte, Bool.false_eq_true, zero_add]
      have hrest : (∑ j ∈ Finset.univ.erase i0, if x j = true then lamDelta C j r else 0) =
          ∑ j ∈ Finset.univ.erase i0, if x' j = true then lamDelta C j r else 0 := by
        apply Finset.sum_congr rfl; intro j hj
        rw [hdiff j (Finset.mem_erase.mp hj).1]
      rw [hrest, add_comm]
    rw [hstep, hih, hx_eq]
    unfold lamDelta x'
    ring

theorem lamExtValue_contracts {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (hinj : Function.Injective L) (hne : ∀ i, (L i).Nonempty)
    (C : Cert L R a b' (realizable L) k) (x y : I → Bool) :
    l1 (lamExtValue C x) (lamExtValue C y) ≤ k * distance a x y := by
  classical
  refine edges_suffice (lamExtValue C) a k ?_ x y
  intro z i0
  set w := Function.update z i0 (!z i0)
  have hraw_diff : ∀ r : J, (lamRaw C z r - lamRaw C w r).natAbs = (lamDelta C i0 r).natAbs := by
    intro r
    unfold lamRaw
    have hsub : ((C.value (fun _ => false) r : Int) + ∑ i : I, if z i = true then lamDelta C i r else 0) -
        ((C.value (fun _ => false) r : Int) + ∑ i : I, if w i = true then lamDelta C i r else 0) =
        (if z i0 = true then lamDelta C i0 r else 0) - (if w i0 = true then lamDelta C i0 r else 0) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i : I => if z i = true then lamDelta C i r else 0) (Finset.mem_univ i0)
      have h2 := Finset.add_sum_erase Finset.univ (fun i : I => if w i = true then lamDelta C i r else 0) (Finset.mem_univ i0)
      have hrest : (∑ i ∈ Finset.univ.erase i0, if z i = true then lamDelta C i r else 0) =
          ∑ i ∈ Finset.univ.erase i0, if w i = true then lamDelta C i r else 0 := by
        apply Finset.sum_congr rfl; intro i hi
        have hne_i : i ≠ i0 := (Finset.mem_erase.mp hi).1
        simp [w, hne_i]
      linarith
    rw [hsub]
    cases hz : z i0 <;> simp [w, hz]
  have hdelta_l1 : (∑ r : J, (lamDelta C i0 r).natAbs) =
      l1 (C.value (lamUp L i0)) (C.value (lamStrictUp L i0)) := by
    unfold l1 lamDelta
    apply Finset.sum_congr rfl; intro r _
    unfold Nat.dist; omega
  calc l1 (lamExtValue C z) (lamExtValue C w)
      ≤ ∑ r : J, (lamRaw C z r - lamRaw C w r).natAbs :=
        Finset.sum_le_sum fun r _ => clampNat_dist (k * b' r) _ _
    _ = ∑ r : J, (lamDelta C i0 r).natAbs := Finset.sum_congr rfl fun r _ => hraw_diff r
    _ = l1 (C.value (lamUp L i0)) (C.value (lamStrictUp L i0)) := hdelta_l1
    _ ≤ k * distance a (lamUp L i0) (lamStrictUp L i0) :=
        C.contracts (lamUp L i0) (lamUp_realizable L hne i0)
          (lamStrictUp L i0) (lamStrictUp_realizable L hne i0)
    _ = k * a i0 := by rw [distance_lamUp_lamStrictUp L hinj a i0]

/-- **Laminar-LHS Weighted Full-Cube Extension (`E-all(A(Q))`):**
Every scale-`k` integer contraction certificate on `realizable L` for an arbitrary-depth injective
nonempty laminar LHS family `L` with arbitrary non-uniform weights `a` extends directly to the full
cube `{0, 1}^I`, agreeing identically with `C` on all of `realizable L`! -/
def laminar_full_cube_extension {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (hinj : Function.Injective L) (hne : ∀ i, (L i).Nonempty) (hlam : IsLaminar L)
    (C : Cert L R a b' (realizable L) k) :
    Cert L R a b' (fun _ => True) k where
  value := lamExtValue C
  pin_mem _ := trivial
  bound x _ r := clampNat_le (k * b' r) (lamRaw C x r)
  boundary c r := by
    unfold lamExtValue
    rw [lamRaw_eq_on_realizable hinj hne hlam C (pin L c) (pin_mem_realizable L c) r]
    rw [clampNat_of_nat (k * b' r) _ (C.bound (pin L c) (pin_mem_realizable L c) r)]
    exact C.boundary c r
  contracts x _ y _ := lamExtValue_contracts hinj hne C x y

theorem laminar_full_cube_extension_agrees {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (hinj : Function.Injective L) (hne : ∀ i, (L i).Nonempty) (hlam : IsLaminar L)
    (C : Cert L R a b' (realizable L) k) (x : I → Bool) (hx : realizable L x) (r : J) :
    (laminar_full_cube_extension hinj hne hlam C).value x r = C.value x r := by
  dsimp [laminar_full_cube_extension, lamExtValue]
  rw [lamRaw_eq_on_realizable hinj hne hlam C x hx r]
  exact clampNat_of_nat (k * b' r) _ (C.bound x hx r)

/-- **Full-Cube ↔ Realizable-Domain Equivalence for ALL Laminar-LHS Inequalities (Arbitrary `a`).** -/
theorem laminar_full_cube_iff_realizable {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (hinj : Function.Injective L) (hne : ∀ i, (L i).Nonempty) (hlam : IsLaminar L) :
    Nonempty (Cert L R a b' (fun _ => True) k) ↔
      Nonempty (Cert L R a b' (realizable L) k) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨{
      value := C.value
      pin_mem := fun c => pin_mem_realizable L c
      bound := fun x _ r => C.bound x trivial r
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩
  · rintro ⟨C⟩
    exact ⟨laminar_full_cube_extension hinj hne hlam C⟩

end LaminarExtension

/-! ## Section 2 · Non-Principal Contraction Spectra (`Q^hyp_a`, `Q_4`, and `Interval_m6`) -/

section NonPrincipalSemigroups

/-! ### 2A. Arbitrary-`N` Hyperelliptic Star Family `Q^hyp_a` (`Spec = ⟨2, 2a + 1⟩`) & Minimal `Q_4` -/

/-- Number of parties of `Q^hyp_a`: `N = 2a + 2`. -/
abbrev qHypN (a : Nat) : Nat := 2 * a + 2

/-- Number of RHS terms of `Q^hyp_a`: `m = 2a + 1`. -/
abbrev qHypM (a : Nat) : Nat := 2 * a + 1

/-- RHS regions of `Q^hyp_a`: `R_K = [2a + 2] \ {K}` for `K < 2a + 1`. -/
def qHypR (a : Nat) (K : Fin (qHypM a)) : Finset (Fin (qHypN a + 1)) :=
  (Finset.univ.erase (Fin.last (qHypN a))).erase ⟨K.val, by have := K.isLt; dsimp [qHypN, qHypM] at *; omega⟩

/-- LHS star weights of `Q^hyp_a`: `a + 1` on every party `0 .. 2a + 1`, and `a` on purifier `O`. -/
def qHypRho (a : Nat) (c : Fin (qHypN a + 1)) : Nat :=
  if c = Fin.last (qHypN a) then a else a + 1

theorem qHypR_no_purifier (a : Nat) (K : Fin (qHypM a)) :
    Fin.last (qHypN a) ∉ qHypR a K := by
  simp [qHypR]

theorem qHypR_injective (a : Nat) : Function.Injective (qHypR a) := by
  intro K₁ K₂ hEq
  by_contra hne
  have hmem : (⟨K₁.val, by have := K₁.isLt; dsimp [qHypN, qHypM] at *; omega⟩ : Fin (qHypN a + 1)) ∈ qHypR a K₂ := by
    simp only [qHypR, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h => hne (Fin.ext (congrArg (Fin.val : Fin (qHypN a + 1) → Nat) h)), ?_⟩
    intro hlast
    have hv := congrArg Fin.val hlast
    simp only [Fin.val_last, qHypN] at hv
    have := K₁.isLt; dsimp [qHypM] at this; omega
  rw [← hEq] at hmem
  simp [qHypR] at hmem

theorem qHypR_card (a : Nat) (K : Fin (qHypM a)) : (qHypR a K).card = 2 * a + 1 := by
  unfold qHypR
  have hmem : (⟨K.val, by have := K.isLt; dsimp [qHypN, qHypM] at *; omega⟩ : Fin (qHypN a + 1)) ∈
      Finset.univ.erase (Fin.last (qHypN a)) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hlast
    have hv := congrArg Fin.val hlast
    simp only [Fin.val_last, qHypN] at hv
    have := K.isLt; dsimp [qHypM] at this; omega
  rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [qHypN]

/-- Exact star-polytope characterization of `Q^hyp_a` at scale `k`. -/
theorem qHyp_inStarPolytope_iff (a k : Nat) (y : Fin (qHypM a) → Nat) :
    InStarPolytope (qHypN a) (qHypM a) (qHypR a) (qHypRho a) (fun _ => 1) k y ↔
      (∀ K, 2 * y K ≤ k) ∧ (∑ K : Fin (qHypM a), y K) = k * a := by
  have hbox_imp : (∀ K, 2 * y K ≤ k) → (∀ K, y K ≤ k * 1) := fun h K => by have := h K; omega
  constructor
  · rintro ⟨hbox, hpin⟩
    -- 1. Purifier O gives ∑ y ≤ k * a
    have hO : (∑ K : Fin (qHypM a), y K) ≤ k * a := by
      have h := hpin (Fin.last (qHypN a))
      dsimp only at h
      have hl : l1 y (fun K => if pin (qHypR a) (Fin.last (qHypN a)) K then k * 1 else 0) =
          ∑ K : Fin (qHypM a), y K := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        have hnp : pin (qHypR a) (Fin.last (qHypN a)) K = false :=
          decide_eq_false (qHypR_no_purifier a K)
        simp [hnp, Nat.dist]
      rw [hl] at h
      simpa [qHypRho] using h
    -- 2. Hub party `c_hub = 2a + 1` lies in ALL R_K -> gives k * a ≤ ∑ y
    let cHub : Fin (qHypN a + 1) := ⟨2 * a + 1, by dsimp [qHypN]; omega⟩
    have hHub : k * a ≤ ∑ K : Fin (qHypM a), y K := by
      have h := hpin cHub
      dsimp only at h
      have hcHub_ne : cHub ≠ Fin.last (qHypN a) := by
        intro hlast; have hv := congrArg Fin.val hlast
        simp only [cHub, Fin.val_last, qHypN] at hv; omega
      have hl : l1 y (fun K => if pin (qHypR a) cHub K then k * 1 else 0) + (∑ K : Fin (qHypM a), y K) =
          (2 * a + 1) * k := by
        unfold l1; rw [← Finset.sum_add_distrib]
        have hterm : ∀ K : Fin (qHypM a),
            Nat.dist (y K) (if pin (qHypR a) cHub K then k * 1 else 0) + y K = k := by
          intro K
          have hmem : cHub ∈ qHypR a K := by
            simp only [qHypR, cHub, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨?_, ?_⟩
            · intro h1; have hv := congrArg Fin.val h1; dsimp only at hv
              have := K.isLt; dsimp [qHypM] at this; omega
            · intro h2; have hv := congrArg Fin.val h2
              simp only [Fin.val_last, qHypN] at hv; omega
          have hp : pin (qHypR a) cHub K = true := decide_eq_true hmem
          have hbk : y K ≤ k := by simpa using hbox K
          simp only [hp, ↓reduceIte, Nat.mul_one]; unfold Nat.dist; omega
        rw [Finset.sum_congr rfl fun K _ => hterm K]
        simp [qHypM]
      have hrho : qHypRho a cHub = a + 1 := by simp [qHypRho, hcHub_ne]
      rw [hrho] at h
      have hmul : (2 * a + 1) * k = k * (a + 1) + k * a := by ring
      omega
    have hsum_eq : (∑ K : Fin (qHypM a), y K) = k * a := by omega
    -- 3. Party K₀ < 2a + 1 misses only R_{K₀} -> gives 2 * y K₀ ≤ k!
    refine ⟨fun K0 => ?_, hsum_eq⟩
    let cK : Fin (qHypN a + 1) := ⟨K0.val, by have := K0.isLt; dsimp [qHypN, qHypM] at *; omega⟩
    have hcK_ne : cK ≠ Fin.last (qHypN a) := by
      intro hlast; have hv := congrArg Fin.val hlast
      simp only [cK, Fin.val_last, qHypN] at hv
      have := K0.isLt; dsimp [qHypM] at this; omega
    have h := hpin cK
    dsimp only at h
    have hrho : qHypRho a cK = a + 1 := by simp [qHypRho, hcK_ne]
    rw [hrho] at h
    have hl : l1 y (fun K => if pin (qHypR a) cK K then k * 1 else 0) + (∑ K : Fin (qHypM a), y K) =
        2 * a * k + 2 * y K0 := by
      unfold l1; rw [← Finset.sum_add_distrib]
      have hterm : ∀ K : Fin (qHypM a),
          Nat.dist (y K) (if pin (qHypR a) cK K then k * 1 else 0) + y K =
            if K = K0 then 2 * y K0 else k := by
        intro K
        have hbk : y K ≤ k := by simpa using hbox K
        by_cases hEq : K = K0
        · subst hEq
          have hnp : pin (qHypR a) cK K = false := by
            unfold pin qHypR; simp [cK]
          simp only [hnp, Bool.false_eq_true, ↓reduceIte]
          unfold Nat.dist; omega
        · have hmem : cK ∈ qHypR a K := by
            simp only [qHypR, cK, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun hh => hEq (Fin.ext (congrArg Fin.val hh).symm), ?_⟩
            intro hlast; have hv := congrArg Fin.val hlast
            simp only [Fin.val_last, qHypN] at hv
            have := K0.isLt; dsimp [qHypM] at this; omega
          have hp : pin (qHypR a) cK K = true := decide_eq_true hmem
          simp only [hp, ↓reduceIte, hEq, Nat.mul_one]
          unfold Nat.dist; omega
      rw [Finset.sum_congr rfl fun K _ => hterm K]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K0)]
      simp only [↓reduceIte]
      have hrest : (∑ K ∈ Finset.univ.erase K0, if K = K0 then 2 * y K0 else k) = 2 * a * k := by
        have : ∀ K ∈ Finset.univ.erase K0, (if K = K0 then 2 * y K0 else k) = k := by
          intro K hK; simp [(Finset.mem_erase.mp hK).1]
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ K0)]
        simp [qHypM, smul_eq_mul]
      rw [hrest, Nat.add_comm]
    have hmul : k * (a + 1) + k * a = 2 * a * k + k := by ring
    omega
  · rintro ⟨hy2, hsum⟩
    refine ⟨hbox_imp hy2, fun c => ?_⟩
    dsimp only
    by_cases hcO : c = Fin.last (qHypN a)
    · subst hcO
      have hl : l1 y (fun K => if pin (qHypR a) (Fin.last (qHypN a)) K then k * 1 else 0) =
          ∑ K : Fin (qHypM a), y K := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        have hnp : pin (qHypR a) (Fin.last (qHypN a)) K = false :=
          decide_eq_false (qHypR_no_purifier a K)
        simp [hnp, Nat.dist]
      rw [hl, hsum]; simp [qHypRho]
    · have hrho : qHypRho a c = a + 1 := by simp [qHypRho, hcO]
      rw [hrho]
      by_cases hcHub : c.val = 2 * a + 1
      · have hl : l1 y (fun K => if pin (qHypR a) c K then k * 1 else 0) + (∑ K : Fin (qHypM a), y K) =
            (2 * a + 1) * k := by
          unfold l1; rw [← Finset.sum_add_distrib]
          have hterm : ∀ K : Fin (qHypM a),
              Nat.dist (y K) (if pin (qHypR a) c K then k * 1 else 0) + y K = k := by
            intro K
            have hmem : c ∈ qHypR a K := by
              simp only [qHypR, Finset.mem_erase, Finset.mem_univ, and_true]
              refine ⟨?_, hcO⟩
              intro h1; have hv := congrArg Fin.val h1; dsimp only at hv
              have := K.isLt; dsimp [qHypM] at this; omega
            have hp : pin (qHypR a) c K = true := decide_eq_true hmem
            have hbk := hy2 K
            simp only [hp, ↓reduceIte, Nat.mul_one]; unfold Nat.dist; omega
          rw [Finset.sum_congr rfl fun K _ => hterm K]; simp [qHypM]
        have hmul : (2 * a + 1) * k = k * (a + 1) + k * a := by ring
        omega
      · have hc_lt : c.val < 2 * a + 1 := by
          have := c.isLt; simp [qHypN, Fin.ext_iff] at hcO this; omega
        let K0 : Fin (qHypM a) := ⟨c.val, hc_lt⟩
        have hl : l1 y (fun K => if pin (qHypR a) c K then k * 1 else 0) + (∑ K : Fin (qHypM a), y K) =
            2 * a * k + 2 * y K0 := by
          unfold l1; rw [← Finset.sum_add_distrib]
          have hterm : ∀ K : Fin (qHypM a),
              Nat.dist (y K) (if pin (qHypR a) c K then k * 1 else 0) + y K =
                if K = K0 then 2 * y K0 else k := by
            intro K
            have hbk := hy2 K
            by_cases hEq : K = K0
            · subst hEq
              have hnp : pin (qHypR a) c K0 = false := by
                unfold pin qHypR; simp [K0, Fin.ext_iff]
              simp only [hnp, Bool.false_eq_true, ↓reduceIte]; unfold Nat.dist; omega
            · have hmem : c ∈ qHypR a K := by
                simp only [qHypR, Finset.mem_erase, Finset.mem_univ, and_true]
                exact ⟨fun hh => hEq (Fin.ext (congrArg Fin.val hh).symm), hcO⟩
              have hp : pin (qHypR a) c K = true := decide_eq_true hmem
              simp only [hp, ↓reduceIte, hEq, Nat.mul_one]; unfold Nat.dist; omega
          rw [Finset.sum_congr rfl fun K _ => hterm K]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ K0)]
          simp only [↓reduceIte]
          have hrest : (∑ K ∈ Finset.univ.erase K0, if K = K0 then 2 * y K0 else k) = 2 * a * k := by
            have : ∀ K ∈ Finset.univ.erase K0, (if K = K0 then 2 * y K0 else k) = k := by
              intro K hK; simp [(Finset.mem_erase.mp hK).1]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ K0)]
            simp [qHypM, smul_eq_mul]
          rw [hrest, Nat.add_comm]
        have hK0 := hy2 K0
        have hmul : k * (a + 1) + k * a = 2 * a * k + k := by ring
        omega

/-- Helper: any target `T ≤ M * cap` can be decomposed as a sum of `M` naturals each `≤ cap`. -/
private theorem exists_bounded_sum (M cap T : Nat) (hT : T ≤ M * cap) :
    ∃ y : Fin M → Nat, (∀ i, y i ≤ cap) ∧ (∑ i : Fin M, y i) = T := by
  induction M generalizing T with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp at hT ⊢; omega
  | succ M ih =>
    let lastVal := min cap T
    have hrem : T - lastVal ≤ M * cap := by
      have : (M + 1) * cap = M * cap + cap := by ring
      omega
    obtain ⟨y', hy'_le, hy'_sum⟩ := ih (T - lastVal) hrem
    refine ⟨Fin.snoc y' lastVal, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last, lastVal]
      · simp [Fin.snoc_castSucc, hy'_le j]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hy'_sum]
      omega

/-- Arithmetic characterization of the numerical semigroup `⟨2, 2a + 1⟩`. -/
theorem mem_semigroup_two_odd_iff (a k : Nat) :
    (∃ u v : Nat, k = 2 * u + (2 * a + 1) * v) ↔ Even k ∨ 2 * a + 1 ≤ k := by
  constructor
  · rintro ⟨u, v, rfl⟩
    by_cases hv : v = 0
    · subst hv; left; exact ⟨u, by omega⟩
    · right
      have h1 : 1 ≤ v := by omega
      have hmul : (2 * a + 1) * 1 ≤ (2 * a + 1) * v := Nat.mul_le_mul_left _ h1
      omega
  · rintro (⟨t, rfl⟩ | hge)
    · exact ⟨t, 0, by omega⟩
    · by_cases hev : Even k
      · obtain ⟨t, rfl⟩ := hev; exact ⟨t, 0, by omega⟩
      · have hodd : k % 2 = 1 := by
          by_contra h
          exact hev ⟨k / 2, by omega⟩
        exact ⟨(k - (2 * a + 1)) / 2, 1, by omega⟩

/-- **Arbitrary-`N` Hyperelliptic Non-Principal Spectrum Theorem (`Q^hyp_a`, `Spec = ⟨2, 2a + 1⟩`):**
For EVERY `a ≥ 1`, `Q^hyp_a` on `N = 2a + 2` parties (`m = 2a + 1` pairwise distinct RHS regions)
has exact full-cube spectrum `⟨2, 2a + 1⟩` (Frobenius number `2a - 1`). -/
theorem qHyp_full_spectrum {a : Nat} (_ha : 1 ≤ a) (k : Nat) :
    Nonempty (Cert (starL (qHypN a)) (qHypR a) (qHypRho a) (fun _ => 1) (StarFull (qHypN a)) k) ↔
      ∃ u v : Nat, k = 2 * u + (2 * a + 1) * v := by
  rw [star_full_cube_iff_polytope (qHypR a) (qHypR_no_purifier a), mem_semigroup_two_odd_iff]
  simp_rw [qHyp_inStarPolytope_iff]
  constructor
  · rintro ⟨y, hy2, hsum⟩
    have hle : k * a ≤ (2 * a + 1) * (k / 2) := by
      have h1 : (∑ K : Fin (qHypM a), y K) ≤ ∑ _K : Fin (qHypM a), (k / 2) :=
        Finset.sum_le_sum fun K _ => by have := hy2 K; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, qHypM] at h1
      rw [hsum] at h1; exact h1
    by_cases hmod : k % 2 = 0
    · left; exact ⟨k / 2, by omega⟩
    · right
      have hk : k = 2 * (k / 2) + 1 := by omega
      have hmul : (2 * (k / 2) + 1) * a = 2 * a * (k / 2) + a := by ring
      have hmul2 : (2 * a + 1) * (k / 2) = 2 * a * (k / 2) + k / 2 := by ring
      have h1 : (2 * (k / 2) + 1) * a ≤ (2 * a + 1) * (k / 2) := by rwa [← hk]
      rw [hmul, hmul2] at h1
      omega
  · intro h
    have hle : k * a ≤ qHypM a * (k / 2) := by
      rcases h with ⟨t, rfl⟩ | hge
      · have hdiv : (t + t) / 2 = t := by omega
        rw [hdiv]; unfold qHypM
        have : (2 * a + 1) * t = (t + t) * a + t := by ring
        omega
      · have h1 : 2 * (k / 2) + 1 ≥ k := by omega
        unfold qHypM
        by_cases hmod : k % 2 = 0
        · have hk : k = 2 * (k / 2) := by omega
          conv_lhs => rw [hk]
          have : (2 * a + 1) * (k / 2) = 2 * (k / 2) * a + k / 2 := by ring
          omega
        · have hk : k = 2 * (k / 2) + 1 := by omega
          have ht : a ≤ k / 2 := by omega
          conv_lhs => rw [hk]
          have h1 : (2 * (k / 2) + 1) * a = 2 * a * (k / 2) + a := by ring
          have h2 : (2 * a + 1) * (k / 2) = 2 * a * (k / 2) + k / 2 := by ring
          omega
    obtain ⟨y, hyle, hysum⟩ := exists_bounded_sum (qHypM a) (k / 2) (k * a) hle
    exact ⟨y, fun K => by have := hyle K; omega, hysum⟩

theorem qHyp_realizable_spectrum {a : Nat} (ha : 1 ≤ a) (k : Nat) :
    Nonempty (Cert (starL (qHypN a)) (qHypR a) (qHypRho a) (fun _ => 1)
      (realizable (starL (qHypN a))) k) ↔
      ∃ u v : Nat, k = 2 * u + (2 * a + 1) * v := by
  rw [← star_full_cube_iff_realizable (by unfold qHypN; omega) (qHypR a) (qHypR_no_purifier a)]
  exact qHyp_full_spectrum ha k

theorem qHyp_valid {a t b : Nat} (ha : 1 ≤ a) (g : RTGraph (qHypN a + 1) t b) :
    ∑ K : Fin (qHypM a), g.entropy (qHypR a K) ≤
      ∑ i : Fin (qHypN a + 1), (qHypRho a i : NNReal) * g.entropy (starL (qHypN a) i) := by
  obtain ⟨C⟩ := (qHyp_full_spectrum ha 2).mpr ⟨1, 0, by omega⟩
  simpa using C.sound (by decide) g (full_covered g (starL (qHypN a)))

/-- **Minimal 4-Party Refutation of Conjecture C2 (`Q_4 = Q^hyp_1`, `Spec = ⟨2, 3⟩`):**
Exact full-cube and realizable-domain spectrum equals `{k | k = 0 ∨ 2 ≤ k}` (`2, 3 ∈ Spec`, `1 ∉ Spec`). -/
theorem q4_full_spectrum (k : Nat) :
    Nonempty (Cert (starL 4) (qHypR 1) (qHypRho 1) (fun _ => 1) (StarFull 4) k) ↔
      k = 0 ∨ 2 ≤ k := by
  rw [qHyp_full_spectrum (a := 1) le_rfl k, mem_semigroup_two_odd_iff]
  constructor
  · rintro (⟨t, rfl⟩ | hge) <;> omega
  · intro h
    by_cases h0 : k = 0
    · left; exact ⟨0, by omega⟩
    · by_cases h2 : k = 2
      · left; exact ⟨1, by omega⟩
      · right; omega

theorem q4_realizable_spectrum (k : Nat) :
    Nonempty (Cert (starL 4) (qHypR 1) (qHypRho 1) (fun _ => 1) (realizable (starL 4)) k) ↔
      k = 0 ∨ 2 ≤ k := by
  rw [← star_full_cube_iff_realizable (by decide) (qHypR 1) (qHypR_no_purifier 1)]
  exact q4_full_spectrum k

theorem q4_valid {t b : Nat} (g : RTGraph 5 t b) :
    ∑ K : Fin 3, g.entropy (qHypR 1 K) ≤
      ∑ i : Fin 5, (qHypRho 1 i : NNReal) * g.entropy (starL 4 i) :=
  qHyp_valid le_rfl g

/-! ### 2B. Strict Drop Below All Vertex Denominators (`Interval_m6`: `k_min = 2 < 3 = d_vert`) -/

/-- Exact `13` party weighing subsets on `Fin 6` for `Interval_m6`. -/
def m6T (i : Fin 13) : Finset (Fin 6) :=
  match i.val with
  | 0 => {0, 3}
  | 1 => {1, 2, 4, 5}
  | 2 => {1, 4}
  | 3 => {0, 2, 3, 5}
  | 4 => {2, 5}
  | 5 => {0, 1, 3, 4}
  | 6 => {0, 4}
  | 7 => {1, 2, 3, 5}
  | 8 => {1, 5}
  | 9 => {0, 2, 3, 4}
  | 10 => {3, 4, 5}
  | 11 => {0, 1, 2}
  | _ => Finset.univ

def m6R (K : Fin 6) : Finset (Fin 14) :=
  Finset.univ.filter fun c : Fin 14 => if h : c.val < 13 then K ∈ m6T ⟨c.val, h⟩ else False

def m6Rho (c : Fin 14) : Nat :=
  if c.val = 10 ∨ c.val = 11 then 4 else 3

theorem m6R_no_purifier (K : Fin 6) : Fin.last 13 ∉ m6R K := by
  fin_cases K <;> decide

/-- Real star polytope membership for an arbitrary star inequality over `ℝ`. -/
def InRealStarPolytope (N m : Nat) (R : Fin m → Finset (Fin (N + 1)))
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) (c : Fin m → ℝ) : Prop :=
  (∀ K, 0 ≤ c K ∧ c K ≤ (beta K : ℝ)) ∧
  (∀ p : Fin (N + 1),
    (∑ K : Fin m, if pin R p K = true then (beta K : ℝ) - c K else c K) ≤ (rho p : ℝ))

/-- Exact real star polytope characterization of `Interval_m6`:
it is the 1D segment `{(1-a, 1-a, 1-a, a, a, a) : a ∈ [1/3, 2/3]}`! -/
theorem intervalM6_real_polytope_iff (c : Fin 6 → ℝ) :
    InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) c ↔
      c 0 = 1 - c 3 ∧ c 1 = 1 - c 3 ∧ c 2 = 1 - c 3 ∧
      c 4 = c 3 ∧ c 5 = c 3 ∧
      (1 : ℝ) / 3 ≤ c 3 ∧ c 3 ≤ (2 : ℝ) / 3 := by
  have hpin_eval : ∀ p : Fin 14,
      (∑ K : Fin 6, if pin m6R p K = true then (1 : ℝ) - c K else c K) =
      match p.val with
      | 0 => (1 - c 0) + c 1 + c 2 + (1 - c 3) + c 4 + c 5
      | 1 => c 0 + (1 - c 1) + (1 - c 2) + c 3 + (1 - c 4) + (1 - c 5)
      | 2 => c 0 + (1 - c 1) + c 2 + c 3 + (1 - c 4) + c 5
      | 3 => (1 - c 0) + c 1 + (1 - c 2) + (1 - c 3) + c 4 + (1 - c 5)
      | 4 => c 0 + c 1 + (1 - c 2) + c 3 + c 4 + (1 - c 5)
      | 5 => (1 - c 0) + (1 - c 1) + c 2 + (1 - c 3) + (1 - c 4) + c 5
      | 6 => (1 - c 0) + c 1 + c 2 + c 3 + (1 - c 4) + c 5
      | 7 => c 0 + (1 - c 1) + (1 - c 2) + (1 - c 3) + c 4 + (1 - c 5)
      | 8 => c 0 + (1 - c 1) + c 2 + c 3 + c 4 + (1 - c 5)
      | 9 => (1 - c 0) + c 1 + (1 - c 2) + (1 - c 3) + (1 - c 4) + c 5
      | 10 => c 0 + c 1 + c 2 + (1 - c 3) + (1 - c 4) + (1 - c 5)
      | 11 => (1 - c 0) + (1 - c 1) + (1 - c 2) + c 3 + c 4 + c 5
      | 12 => (1 - c 0) + (1 - c 1) + (1 - c 2) + (1 - c 3) + (1 - c 4) + (1 - c 5)
      | _ => c 0 + c 1 + c 2 + c 3 + c 4 + c 5 := by
    intro p
    fin_cases p <;> simp [Fin.sum_univ_six, pin, m6R, m6T]
    ring
  constructor
  · rintro ⟨hbox, hpin⟩
    have h0 := hpin 0; have h1 := hpin 1; have h2 := hpin 2; have h3 := hpin 3
    have h4 := hpin 4; have h5 := hpin 5; have h6 := hpin 6; have h7 := hpin 7
    have h8 := hpin 8; have h9 := hpin 9; have h10 := hpin 10; have h11 := hpin 11
    have h12 := hpin 12; have h13 := hpin 13
    simp only [hpin_eval, m6Rho, Nat.cast_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc0, hc1, hc2, hc4, hc5, hlo, hhi⟩
    refine ⟨fun K => ?_, fun p => ?_⟩
    · fin_cases K <;> dsimp only <;> constructor <;> (norm_num; linarith)
    · simp only [Nat.cast_one]
      rw [hpin_eval p]
      fin_cases p <;> simp [m6Rho] <;> linarith

/-- **Strict Vertex-Denominator Gap (`Interval_m6`: `k_min = 2 < 3 = d_vert`):**
1. `Interval_m6` is NOT feasible at scale `k = 1`,
2. `Interval_m6` IS feasible on the full cube at scale `k = 2` (and universally RT-valid),
3. Every extreme point `v` of its real star polytope `Π_ℝ(Interval_m6)` satisfies `v 3 = 1/3` or
   `v 3 = 2/3` — hence NO extreme point of `Π_ℝ(Interval_m6)` is half-integral (`2 * v 3 ∉ ℤ`)! -/
theorem intervalM6_kmin_lt_dvert :
    ¬ Nonempty (Cert (starL 13) m6R m6Rho (fun _ => 1) (StarFull 13) 1) ∧
    Nonempty (Cert (starL 13) m6R m6Rho (fun _ => 1) (StarFull 13) 2) ∧
    ∀ v : Fin 6 → ℝ,
      InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) v →
      (∀ u w : Fin 6 → ℝ,
        InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) u →
        InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) w →
        (∀ K, v K = (u K + w K) / 2) → u = w) →
      (v 3 = 1 / 3 ∨ v 3 = 2 / 3) ∧ ¬ ∃ z : Int, (2 : ℝ) * v 3 = (z : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. k = 1 infeasible
    rw [star_full_cube_iff_polytope m6R m6R_no_purifier]
    rintro ⟨y, hbox, hpin⟩
    let c : Fin 6 → ℝ := fun K => (y K : ℝ)
    have hc : InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) c := by
      refine ⟨fun K => ⟨Nat.cast_nonneg _, ?_⟩, fun p => ?_⟩
      · have hbk : y K ≤ 1 := by simpa using hbox K
        dsimp only [c]; exact_mod_cast hbk
      · have hp := hpin p
        have heq : (∑ K : Fin 6, if pin m6R p K = true then ((1 : Nat) : ℝ) - c K else c K) =
            (l1 y (fun K => if pin m6R p K = true then 1 * 1 else 0) : ℝ) := by
          unfold l1; push_cast; apply Finset.sum_congr rfl; intro K _
          have hbk : y K ≤ 1 := by simpa using hbox K
          cases hpk : pin m6R p K
          · simp [c, Nat.dist]
          · simp only [↓reduceIte, c]
            have hd : Nat.dist (y K) 1 = 1 - y K := by unfold Nat.dist; omega
            rw [hd, Nat.cast_sub hbk, Nat.cast_one]
        rw [heq]; exact_mod_cast (by simpa using hp)
    have hchar := (intervalM6_real_polytope_iff c).mp hc
    have hy3_lo : (1 : ℝ) / 3 ≤ (y 3 : ℝ) := hchar.2.2.2.2.2.1
    have hy3_hi : (y 3 : ℝ) ≤ (2 : ℝ) / 3 := hchar.2.2.2.2.2.2
    have h0 : y 3 ≠ 0 := fun h => by rw [h] at hy3_lo; norm_num at hy3_lo
    have h1 : ¬(1 ≤ y 3) := fun h => by
      have : (1 : ℝ) ≤ (y 3 : ℝ) := by exact_mod_cast h
      linarith
    omega
  · -- 2. k = 2 feasible via y = (1, 1, 1, 1, 1, 1)
    rw [star_full_cube_iff_polytope m6R m6R_no_purifier]
    refine ⟨fun _ => 1, fun _ => by dsimp; omega, fun p => ?_⟩
    fin_cases p <;> decide
  · -- 3. Every extreme point has v 3 ∈ {1/3, 2/3}, hence 2 * v 3 ∉ ℤ!
    intro v hv hext
    have hchar := (intervalM6_real_polytope_iff v).mp hv
    have hend : v 3 = 1 / 3 ∨ v 3 = 2 / 3 := by
      by_contra hnot
      push Not at hnot
      set δ : ℝ := min (v 3 - 1 / 3) (2 / 3 - v 3)
      have hlt1 : (1 : ℝ) / 3 < v 3 := lt_of_le_of_ne hchar.2.2.2.2.2.1 (Ne.symm hnot.1)
      have hlt2 : v 3 < (2 : ℝ) / 3 := lt_of_le_of_ne hchar.2.2.2.2.2.2 hnot.2
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      let u : Fin 6 → ℝ := fun K => if K.val < 3 then 1 - (v 3 - δ) else v 3 - δ
      let w : Fin 6 → ℝ := fun K => if K.val < 3 then 1 - (v 3 + δ) else v 3 + δ
      have hu : InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) u := by
        rw [intervalM6_real_polytope_iff]
        have h1 : δ ≤ v 3 - 1 / 3 := min_le_left _ _
        have h2 : δ ≤ 2 / 3 - v 3 := min_le_right _ _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [u] <;> linarith
      have hw : InRealStarPolytope 13 6 m6R m6Rho (fun _ => 1) w := by
        rw [intervalM6_real_polytope_iff]
        have h1 : δ ≤ v 3 - 1 / 3 := min_le_left _ _
        have h2 : δ ≤ 2 / 3 - v 3 := min_le_right _ _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [w] <;> linarith
      have hmid : ∀ K : Fin 6, v K = (u K + w K) / 2 := by
        intro K; fin_cases K <;> simp [u, w] <;> linarith [hchar.1, hchar.2.1, hchar.2.2.1, hchar.2.2.2.1, hchar.2.2.2.2.1]
      have huw := congrFun (hext u w hu hw hmid) 3
      simp [u, w] at huw; linarith
    refine ⟨hend, ?_⟩
    rintro ⟨z, hz⟩
    rcases hend with h1 | h2
    · rw [h1] at hz
      have hlt : (0 : ℝ) < (z : ℝ) := by linarith
      have hgt : (z : ℝ) < 1 := by linarith
      have h0 : (0 : Int) < z := by exact_mod_cast hlt
      have h1' : z < 1 := by exact_mod_cast hgt
      omega
    · rw [h2] at hz
      have hlt : (1 : ℝ) < (z : ℝ) := by linarith
      have hgt : (z : ℝ) < 2 := by linarith
      have h1' : (1 : Int) < z := by exact_mod_cast hlt
      have h2' : z < 2 := by exact_mod_cast hgt
      omega

end NonPrincipalSemigroups

/-! ## Section 3 · `R = 2` Spectrum Classification & Proof of Conjecture C1 -/

section R2Classification

/-- Triangle inequality for weighted Hamming `distance a` on `{0, 1}^I`. -/
theorem distance_triangle {I : Type} [Fintype I] (a : I → Nat) (x y z : I → Bool) :
    distance a x z ≤ distance a x y + distance a y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> simp

theorem distance_comm {I : Type} [Fintype I] (a : I → Nat) (x y : I → Bool) :
    distance a x y = distance a y x := by
  unfold distance; apply Finset.sum_congr rfl; intro i _
  cases x i <;> cases y i <;> simp

theorem distance_self {I : Type} [Fintype I] (a : I → Nat) (x : I → Bool) :
    distance a x x = 0 := by
  simp [distance]

/-- Exact `R = 2` 45°-rotation identity over `ℤ`: `|A + B| + |A - B| = 2 * max(|A|, |B|)`. -/
private theorem int_l1_rot_bound (A B M : Int) (hA : A.natAbs ≤ M.toNat) (hB : B.natAbs ≤ M.toNat)
    (_hM : 0 ≤ M) :
    (A + B).natAbs + (A - B).natAbs ≤ 2 * M.toNat := by
  omega

/-- **Complete Proof of Conjecture C1 (`R = 2 ⇒ k_min ≤ 2` on the Full Cube):**
For ANY `p, I, L, a` (arbitrary `N`, arbitrary crossing LHS, arbitrary non-uniform weights `a`),
and ANY `R : Fin 2 → Finset (Fin p)`, `b' : Fin 2 → Nat`, if there exists a real contraction map
on the `p` pins (a fortiori, on `realizable L` or on `{0, 1}^I`), then there exists an explicit
scale-`2` full-cube integer contraction certificate `Cert L R a b' (fun _ => True) 2`! -/
noncomputable def r2_scale2_full_cube_of_real {I : Type} [Fintype I] {p : Nat}
    (L : I → Finset (Fin p)) (R : Fin 2 → Finset (Fin p))
    (a : I → Nat) (b' : Fin 2 → Nat)
    (hpin_lip : ∀ c₁ c₂ : Fin p,
      |(if pin R c₁ 0 = true then (b' 0 : ℝ) else 0) - (if pin R c₂ 0 = true then (b' 0 : ℝ) else 0)| +
      |(if pin R c₁ 1 = true then (b' 1 : ℝ) else 0) - (if pin R c₂ 1 = true then (b' 1 : ℝ) else 0)| ≤
      ((distance a (pin L c₁) (pin L c₂) : Nat) : ℝ)) :
    Cert L R a b' (fun _ => True) 2 := by
  classical
  by_cases hp : p = 0
  · exact
      { value := fun _ _ => 0
        pin_mem := fun _ => trivial
        bound := fun _ _ _ => Nat.zero_le _
        boundary := fun c => False.elim (by have := c.isLt; omega)
        contracts := fun _ _ _ _ => by simp [l1, Nat.dist] }
  · have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    -- 1. Pin values in rotated 45° coordinates (integers coerced to ℝ)
    let p0 : Fin p → Int := fun c => if pin R c 0 = true then (b' 0 : Int) else 0
    let p1 : Fin p → Int := fun c => if pin R c 1 = true then (b' 1 : Int) else 0
    let sPin : Fin p → Int := fun c => p0 c + p1 c
    let dPin : Fin p → Int := fun c => p0 c - p1 c
    have hs_lip : ∀ c₁ c₂ : Fin p, |(sPin c₁ : ℝ) - (sPin c₂ : ℝ)| ≤ ((distance a (pin L c₁) (pin L c₂) : Nat) : ℝ) := by
      intro c₁ c₂
      have h := hpin_lip c₁ c₂
      have h0 : (p0 c₁ : ℝ) = if pin R c₁ 0 = true then (b' 0 : ℝ) else 0 := by
        dsimp [p0]; split_ifs <;> simp
      have h0' : (p0 c₂ : ℝ) = if pin R c₂ 0 = true then (b' 0 : ℝ) else 0 := by
        dsimp [p0]; split_ifs <;> simp
      have h1 : (p1 c₁ : ℝ) = if pin R c₁ 1 = true then (b' 1 : ℝ) else 0 := by
        dsimp [p1]; split_ifs <;> simp
      have h1' : (p1 c₂ : ℝ) = if pin R c₂ 1 = true then (b' 1 : ℝ) else 0 := by
        dsimp [p1]; split_ifs <;> simp
      rw [← h0, ← h0', ← h1, ← h1'] at h
      have htri : |(sPin c₁ : ℝ) - (sPin c₂ : ℝ)| ≤ |(p0 c₁ : ℝ) - (p0 c₂ : ℝ)| + |(p1 c₁ : ℝ) - (p1 c₂ : ℝ)| := by
        have heq : (sPin c₁ : ℝ) - (sPin c₂ : ℝ) = ((p0 c₁ : ℝ) - (p0 c₂ : ℝ)) + ((p1 c₁ : ℝ) - (p1 c₂ : ℝ)) := by
          simp [sPin]; ring
        rw [heq]; exact abs_add_le _ _
      exact le_trans htri h
    have hd_lip : ∀ c₁ c₂ : Fin p, |(dPin c₁ : ℝ) - (dPin c₂ : ℝ)| ≤ ((distance a (pin L c₁) (pin L c₂) : Nat) : ℝ) := by
      intro c₁ c₂
      have h := hpin_lip c₁ c₂
      have h0 : (p0 c₁ : ℝ) = if pin R c₁ 0 = true then (b' 0 : ℝ) else 0 := by
        dsimp [p0]; split_ifs <;> simp
      have h0' : (p0 c₂ : ℝ) = if pin R c₂ 0 = true then (b' 0 : ℝ) else 0 := by
        dsimp [p0]; split_ifs <;> simp
      have h1 : (p1 c₁ : ℝ) = if pin R c₁ 1 = true then (b' 1 : ℝ) else 0 := by
        dsimp [p1]; split_ifs <;> simp
      have h1' : (p1 c₂ : ℝ) = if pin R c₂ 1 = true then (b' 1 : ℝ) else 0 := by
        dsimp [p1]; split_ifs <;> simp
      rw [← h0, ← h0', ← h1, ← h1'] at h
      have htri : |(dPin c₁ : ℝ) - (dPin c₂ : ℝ)| ≤ |(p0 c₁ : ℝ) - (p0 c₂ : ℝ)| + |(p1 c₁ : ℝ) - (p1 c₂ : ℝ)| := by
        have heq : (dPin c₁ : ℝ) - (dPin c₂ : ℝ) = ((p0 c₁ : ℝ) - (p0 c₂ : ℝ)) - ((p1 c₁ : ℝ) - (p1 c₂ : ℝ)) := by
          simp [dPin]; ring
        rw [heq]; exact abs_sub _ _
      exact le_trans htri h
    -- 2. Finite McShane extension directly over ℤ! (Because sPin, dPin, distance a are ALL integers,
    --    the McShane infimum is ALREADY an exact integer — we don't even need Int.floor!)
    let sExt : (I → Bool) → Int := fun x =>
      Finset.univ.inf' hne fun c => sPin c + ((distance a x (pin L c) : Nat) : Int)
    let dExt : (I → Bool) → Int := fun x =>
      Finset.univ.inf' hne fun c => dPin c + ((distance a x (pin L c) : Nat) : Int)
    have hsExt_pin : ∀ c₀ : Fin p, sExt (pin L c₀) = sPin c₀ := by
      intro c₀
      apply le_antisymm
      · have hle := Finset.inf'_le (f := fun c => sPin c + ((distance a (pin L c₀) (pin L c) : Nat) : Int))
          (Finset.mem_univ c₀)
        exact le_trans hle (by simp [distance_self])
      · rw [Finset.le_inf'_iff]
        intro c _
        have hl := hs_lip c₀ c
        have hle : (sPin c₀ : ℝ) - (sPin c : ℝ) ≤ ((distance a (pin L c₀) (pin L c) : Nat) : ℝ) :=
          le_trans (le_abs_self _) hl
        have hle' : (sPin c₀ : ℝ) ≤ ((sPin c + ((distance a (pin L c₀) (pin L c) : Nat) : Int) : Int) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hle'
    have hdExt_pin : ∀ c₀ : Fin p, dExt (pin L c₀) = dPin c₀ := by
      intro c₀
      apply le_antisymm
      · have hle := Finset.inf'_le (f := fun c => dPin c + ((distance a (pin L c₀) (pin L c) : Nat) : Int))
          (Finset.mem_univ c₀)
        exact le_trans hle (by simp [distance_self])
      · rw [Finset.le_inf'_iff]
        intro c _
        have hl := hd_lip c₀ c
        have hle : (dPin c₀ : ℝ) - (dPin c : ℝ) ≤ ((distance a (pin L c₀) (pin L c) : Nat) : ℝ) :=
          le_trans (le_abs_self _) hl
        have hle' : (dPin c₀ : ℝ) ≤ ((dPin c + ((distance a (pin L c₀) (pin L c) : Nat) : Int) : Int) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hle'
    have hsExt_lip : ∀ x y : I → Bool, (sExt x - sExt y).natAbs ≤ distance a x y := by
      have hdir : ∀ x y : I → Bool, sExt x ≤ sExt y + ((distance a x y : Nat) : Int) := by
        intro x y
        have hle : sExt x - ((distance a x y : Nat) : Int) ≤ sExt y := by
          rw [Finset.le_inf'_iff]
          intro c _
          have htri : ((distance a x (pin L c) : Nat) : Int) ≤
              ((distance a x y : Nat) : Int) + ((distance a y (pin L c) : Nat) : Int) := by
            exact_mod_cast distance_triangle a x y (pin L c)
          have hinf : sExt x ≤ sPin c + ((distance a x (pin L c) : Nat) : Int) :=
            Finset.inf'_le _ (Finset.mem_univ c)
          omega
        omega
      intro x y
      have h1 := hdir x y
      have h2 := hdir y x
      rw [distance_comm] at h2
      omega
    have hdExt_lip : ∀ x y : I → Bool, (dExt x - dExt y).natAbs ≤ distance a x y := by
      have hdir : ∀ x y : I → Bool, dExt x ≤ dExt y + ((distance a x y : Nat) : Int) := by
        intro x y
        have hle : dExt x - ((distance a x y : Nat) : Int) ≤ dExt y := by
          rw [Finset.le_inf'_iff]
          intro c _
          have htri : ((distance a x (pin L c) : Nat) : Int) ≤
              ((distance a x y : Nat) : Int) + ((distance a y (pin L c) : Nat) : Int) := by
            exact_mod_cast distance_triangle a x y (pin L c)
          have hinf : dExt x ≤ dPin c + ((distance a x (pin L c) : Nat) : Int) :=
            Finset.inf'_le _ (Finset.mem_univ c)
          omega
        omega
      intro x y
      have h1 := hdir x y
      have h2 := hdir y x
      rw [distance_comm] at h2
      omega
    -- 3. Invert the 45° rotation at scale k = 2 and clamp into [0, 2 * b' j]!
    let val : (I → Bool) → Fin 2 → Nat := fun x j =>
      if j = 0 then clampNat (2 * b' 0) (sExt x + dExt x)
      else clampNat (2 * b' 1) (sExt x - dExt x)
    exact
      { value := val
        pin_mem := fun _ => trivial
        bound := fun x _ j => by
          fin_cases j <;> simp [val, clampNat_le]
        boundary := fun c j => by
          fin_cases j
          · change clampNat (2 * b' 0) (sExt (pin L c) + dExt (pin L c)) =
              if pin R c 0 = true then 2 * b' 0 else 0
            rw [hsExt_pin, hdExt_pin]
            have hsum : sPin c + dPin c = 2 * p0 c := by dsimp [sPin, dPin]; ring
            rw [hsum]
            cases hp0 : pin R c 0
            · simp only [p0, hp0, Bool.false_eq_true, ↓reduceIte, mul_zero]
              exact clampNat_of_nat (2 * b' 0) 0 (Nat.zero_le _)
            · simp only [p0, hp0, ↓reduceIte]
              exact_mod_cast clampNat_of_nat (2 * b' 0) (2 * b' 0) le_rfl
          · change clampNat (2 * b' 1) (sExt (pin L c) - dExt (pin L c)) =
              if pin R c 1 = true then 2 * b' 1 else 0
            rw [hsExt_pin, hdExt_pin]
            have hsub : sPin c - dPin c = 2 * p1 c := by dsimp [sPin, dPin]; ring
            rw [hsub]
            cases hp1 : pin R c 1
            · simp only [p1, hp1, Bool.false_eq_true, ↓reduceIte, mul_zero]
              exact clampNat_of_nat (2 * b' 1) 0 (Nat.zero_le _)
            · simp only [p1, hp1, ↓reduceIte]
              exact_mod_cast clampNat_of_nat (2 * b' 1) (2 * b' 1) le_rfl
        contracts := fun x _ y _ => by
          unfold l1
          rw [Fin.sum_univ_two]
          simp only [val, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
          have h0 := clampNat_dist (2 * b' 0) (sExt x + dExt x) (sExt y + dExt y)
          have h1 := clampNat_dist (2 * b' 1) (sExt x - dExt x) (sExt y - dExt y)
          have hs := hsExt_lip x y
          have hd := hdExt_lip x y
          have heq0 : (sExt x + dExt x) - (sExt y + dExt y) = (sExt x - sExt y) + (dExt x - dExt y) := by ring
          have heq1 : (sExt x - dExt x) - (sExt y - dExt y) = (sExt x - sExt y) - (dExt x - dExt y) := by ring
          rw [heq0] at h0; rw [heq1] at h1
          have hrot := int_l1_rot_bound (sExt x - sExt y) (dExt x - dExt y) ((distance a x y : Nat) : Int)
            (by exact_mod_cast hs) (by exact_mod_cast hd) (Int.natCast_nonneg _)
          simp only [Int.toNat_natCast] at hrot
          omega }

/-- **Corollary (Even-Scale `X-A` at `R = 2`):**
For ANY `R = 2` inequality (arbitrary `N`, crossing LHS, non-uniform weights `a`),
full-cube and realizable-domain integer contraction realizability coincide at EVERY even scale `2t`,
and `k_min ≤ 2` whenever ANY positive scale `k > 0` is feasible on `realizable L`! -/
theorem r2_even_full_cube_of_any_pos {I : Type} [Fintype I] {p : Nat}
    {L : I → Finset (Fin p)} {R : Fin 2 → Finset (Fin p)}
    {a : I → Nat} {b' : Fin 2 → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (hk : 0 < k) (C : Cert L R a b' D k) (t : Nat) :
    Nonempty (Cert L R a b' (fun _ => True) (2 * t)) := by
  have hpin_lip : ∀ c₁ c₂ : Fin p,
      |(if pin R c₁ 0 = true then (b' 0 : ℝ) else 0) - (if pin R c₂ 0 = true then (b' 0 : ℝ) else 0)| +
      |(if pin R c₁ 1 = true then (b' 1 : ℝ) else 0) - (if pin R c₂ 1 = true then (b' 1 : ℝ) else 0)| ≤
      ((distance a (pin L c₁) (pin L c₂) : Nat) : ℝ) := by
    intro c₁ c₂
    have hc := C.contracts (pin L c₁) (C.pin_mem c₁) (pin L c₂) (C.pin_mem c₂)
    unfold l1 at hc
    rw [Fin.sum_univ_two, C.boundary c₁ 0, C.boundary c₂ 0, C.boundary c₁ 1, C.boundary c₂ 1] at hc
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hnat : ∀ (p q : Bool) (B : Nat),
        ((Nat.dist (if p = true then k * B else 0) (if q = true then k * B else 0) : Nat) : ℝ) =
        (k : ℝ) * |(if p = true then (B : ℝ) else 0) - (if q = true then (B : ℝ) else 0)| := by
      intro p q B
      cases p <;> cases q <;> simp [Nat.dist, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) B)]
    have hcR : ((Nat.dist (if pin R c₁ 0 = true then k * b' 0 else 0) (if pin R c₂ 0 = true then k * b' 0 else 0) : Nat) : ℝ) +
        ((Nat.dist (if pin R c₁ 1 = true then k * b' 1 else 0) (if pin R c₂ 1 = true then k * b' 1 else 0) : Nat) : ℝ) ≤
        (k : ℝ) * ((distance a (pin L c₁) (pin L c₂) : Nat) : ℝ) := by
      exact_mod_cast hc
    rw [hnat, hnat, ← mul_add] at hcR
    exact le_of_mul_le_mul_left hcR hk_pos
  have C2 := (r2_scale2_full_cube_of_real L R a b' hpin_lip).scale t
  exact ⟨Nat.mul_comm t 2 ▸ C2⟩

theorem r2_even_full_cube_iff_realizable {I : Type} [Fintype I] {p : Nat}
    (L : I → Finset (Fin p)) (R : Fin 2 → Finset (Fin p))
    (a : I → Nat) (b' : Fin 2 → Nat) {t : Nat} (ht : 0 < t) :
    Nonempty (Cert L R a b' (fun _ => True) (2 * t)) ↔
      Nonempty (Cert L R a b' (realizable L) (2 * t)) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨{
      value := C.value
      pin_mem := fun c => pin_mem_realizable L c
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩
  · rintro ⟨C⟩
    exact r2_even_full_cube_of_any_pos (by omega) C t

private lemma nat_dist_cast_int (a b : Nat) :
    ((Nat.dist a b : Nat) : Int) = |(a : Int) - (b : Int)| := by
  unfold Nat.dist
  by_cases h : a ≤ b
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [h1, Nat.zero_add, Nat.cast_sub h, abs_of_nonpos (by omega)]
    ring
  · have hlt : b ≤ a := by omega
    have h2 : b - a = 0 := Nat.sub_eq_zero_of_le hlt
    rw [h2, Nat.add_zero, Nat.cast_sub hlt, abs_of_nonneg (by omega)]

/-- Pure integer rounding helper for `star_m2_spectrum_principal`: given odd `k > 0` and integer
rotated coordinates `(U, V) = (y0 + y1, y0 - y1)` inside `[0, k*b0] × [0, k*b1]`, finds
`(uStar, vStar)` with `uStar ≡ vStar (mod 2)` rounding `(U/k, V/k)` while preserving box bounds. -/
private lemma m2_round_uv (k b0 b1 y0 y1 : Int) (hk : 0 < k) (hkodd : k % 2 = 1)
    (hy0_lo : 0 ≤ y0) (hy0_hi : y0 ≤ k * b0) (hy1_lo : 0 ≤ y1) (hy1_hi : y1 ≤ k * b1) :
    let U := y0 + y1
    let V := y0 - y1
    let uLo := U / k
    let vLo := V / k
    ∃ uStar vStar : Int,
      (uStar = uLo ∨ (uStar = uLo + 1 ∧ uLo * k < U)) ∧
      (vStar = vLo ∨ (vStar = vLo + 1 ∧ vLo * k < V)) ∧
      (uStar + vStar) % 2 = 0 ∧
      0 ≤ uStar + vStar ∧ uStar + vStar ≤ 2 * b0 ∧
      0 ≤ uStar - vStar ∧ uStar - vStar ≤ 2 * b1 := by
  intro U V uLo vLo
  have hu_lo : uLo * k ≤ U := Int.ediv_mul_le U (by omega)
  have hu_hi : U < (uLo + 1) * k := by
    have heq := Int.emod_add_mul_ediv U k
    have hlt := Int.emod_lt_of_pos U hk
    nlinarith
  have hv_lo : vLo * k ≤ V := Int.ediv_mul_le V (by omega)
  have hv_hi : V < (vLo + 1) * k := by
    have heq := Int.emod_add_mul_ediv V k
    have hlt := Int.emod_lt_of_pos V hk
    nlinarith
  have hUsum : U + V = 2 * y0 := by dsimp [U, V]; ring
  have hUdif : U - V = 2 * y1 := by dsimp [U, V]; ring
  by_cases hUex : uLo * k = U
  · by_cases hVex : vLo * k = V
    · have hpar : (uLo + vLo) % 2 = 0 := by
        have hmul : (uLo + vLo) * k = 2 * y0 := by linarith
        have : ((uLo + vLo) * k) % 2 = 0 := by rw [hmul]; omega
        rw [Int.mul_emod, hkodd] at this; omega
      exact ⟨uLo, vLo, Or.inl rfl, Or.inl rfl, hpar,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · have hVlt : vLo * k < V := lt_of_le_of_ne hv_lo hVex
      by_cases hp : (uLo + vLo) % 2 = 0
      · refine ⟨uLo, vLo, Or.inl rfl, Or.inl rfl, hp, ?_, ?_, ?_, ?_⟩
        · have : (uLo + vLo + 1) * k > 2 * y0 := by nlinarith
          have : uLo + vLo + 1 > 0 := by nlinarith
          omega
        · nlinarith
        · nlinarith
        · have : (uLo - vLo - 1) * k < 2 * y1 := by nlinarith
          have : uLo - vLo - 1 < 2 * b1 := by nlinarith
          omega
      · have hp1 : (uLo + (vLo + 1)) % 2 = 0 := by omega
        refine ⟨uLo, vLo + 1, Or.inl rfl, Or.inr ⟨rfl, hVlt⟩, hp1, ?_, ?_, ?_, ?_⟩
        · have : (uLo + (vLo + 1)) * k > 2 * y0 := by nlinarith
          nlinarith
        · have : (uLo + (vLo + 1) - 1) * k < 2 * y0 := by nlinarith
          have : uLo + (vLo + 1) - 1 < 2 * b0 := by nlinarith
          omega
        · have : (uLo - (vLo + 1) + 1) * k > 2 * y1 := by nlinarith
          have : uLo - (vLo + 1) + 1 > 0 := by nlinarith
          omega
        · have : (uLo - (vLo + 1)) * k < 2 * y1 := by nlinarith
          nlinarith
  · have hUlt : uLo * k < U := lt_of_le_of_ne hu_lo hUex
    by_cases hp : (uLo + vLo) % 2 = 0
    · refine ⟨uLo, vLo, Or.inl rfl, Or.inl rfl, hp, ?_, ?_, ?_, ?_⟩
      · have : (uLo + vLo + 2) * k > 2 * y0 := by nlinarith
        have : uLo + vLo + 2 > 0 := by nlinarith
        omega
      · nlinarith
      · have : (uLo - vLo + 1) * k > 2 * y1 := by nlinarith
        have : uLo - vLo + 1 > 0 := by nlinarith
        omega
      · have : (uLo - vLo - 1) * k < 2 * y1 := by nlinarith
        have : uLo - vLo - 1 < 2 * b1 := by nlinarith
        omega
    · have hp1 : ((uLo + 1) + vLo) % 2 = 0 := by omega
      refine ⟨uLo + 1, vLo, Or.inr ⟨rfl, hUlt⟩, Or.inl rfl, hp1, ?_, ?_, ?_, ?_⟩
      · have : (uLo + 1 + vLo + 1) * k > 2 * y0 := by nlinarith
        have : uLo + 1 + vLo + 1 > 0 := by nlinarith
        omega
      · have : (uLo + 1 + vLo - 1) * k < 2 * y0 := by nlinarith
        have : uLo + 1 + vLo - 1 < 2 * b0 := by nlinarith
        omega
      · have : (uLo + 1 - vLo) * k > 2 * y1 := by nlinarith
        nlinarith
      · have : (uLo + 1 - vLo - 2) * k < 2 * y1 := by nlinarith
        have : uLo + 1 - vLo - 2 < 2 * b1 := by nlinarith
        omega

private lemma m2_pin_round (k U uS sC r : Int) (hk : 0 < k)
    (huS : uS = U / k ∨ (uS = U / k + 1 ∧ (U / k) * k < U))
    (hpin : |U - k * sC| ≤ k * r) :
    |uS - sC| ≤ r := by
  have hu_lo : (U / k) * k ≤ U := Int.ediv_mul_le U (by omega)
  have hu_hi : U < (U / k + 1) * k := by
    have heq := Int.emod_add_mul_ediv U k
    have hlt := Int.emod_lt_of_pos U hk
    nlinarith
  have hs1 : (sC - r) * k ≤ U := by have := (abs_le.mp hpin).1; nlinarith
  have hs2 : U ≤ (sC + r) * k := by have := (abs_le.mp hpin).2; nlinarith
  rw [abs_le]
  rcases huS with rfl | ⟨rfl, hstrict⟩
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- **Sharpness of `m = 3` in `Q_4` (`star_m2_spectrum_principal`):**
Every feasible `m = 2` star inequality (arbitrary `N`, arbitrary `R`, `rho`, `beta`) has a
STRICTLY PRINCIPAL full-cube contraction spectrum: either `ℕ` (every `k` feasible) or `2ℕ`
(exact even `k` feasible)! -/
theorem star_m2_spectrum_principal {N : Nat}
    (R : Fin 2 → Finset (Fin (N + 1))) (hR : ∀ K, Fin.last N ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin 2 → Nat)
    (hfeas : ∃ k > 0, Nonempty (Cert (starL N) R rho beta (StarFull N) k)) :
    (∀ k : Nat, Nonempty (Cert (starL N) R rho beta (StarFull N) k)) ∨
    (∀ k : Nat, Nonempty (Cert (starL N) R rho beta (StarFull N) k) ↔ Even k) := by
  obtain ⟨k0, hk0, ⟨C0⟩⟩ := hfeas
  have heven : ∀ t : Nat, Nonempty (Cert (starL N) R rho beta (StarFull N) (2 * t)) :=
    fun t => r2_even_full_cube_of_any_pos hk0 C0 t
  -- Check whether scale 1 is feasible!
  by_cases h1 : Nonempty (Cert (starL N) R rho beta (StarFull N) 1)
  · left
    intro k
    obtain ⟨C1⟩ := h1
    obtain ⟨C2⟩ := heven (k / 2)
    by_cases hmod : k % 2 = 0
    · have hk : k = 2 * (k / 2) := by omega
      rw [hk]; exact ⟨C2⟩
    · -- Add C2 (scale 2*(k/2)) and C1 (scale 1) to get scale k!
      have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk]
      refine ⟨{
        value := fun x j => C2.value x j + C1.value x j
        pin_mem := fun _ => trivial
        bound := fun x _ j => by
          have h2 := C2.bound x trivial j
          have h1' := C1.bound x trivial j
          have : (2 * (k / 2) + 1) * beta j = 2 * (k / 2) * beta j + 1 * beta j := by ring
          omega
        boundary := fun c j => by
          rw [C2.boundary c j, C1.boundary c j]
          cases pin R c j <;> simp [Nat.add_mul]
        contracts := fun x _ y _ => by
          have h2 := C2.contracts x trivial y trivial
          have h1' := C1.contracts x trivial y trivial
          have hadd : l1 (fun j => C2.value x j + C1.value x j) (fun j => C2.value y j + C1.value y j) ≤
              l1 (C2.value x) (C2.value y) + l1 (C1.value x) (C1.value y) := by
            unfold l1; rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ => ?_
            dsimp only; unfold Nat.dist; omega
          have : (2 * (k / 2) + 1) * distance rho x y = 2 * (k / 2) * distance rho x y + 1 * distance rho x y := by ring
          omega }⟩
  · -- If scale 1 is NOT feasible, show NO odd scale k can be feasible!
    right
    intro k
    constructor
    · intro hCk
      by_contra hnotEv
      have hodd : k % 2 = 1 := by
        by_contra h; exact hnotEv ⟨k / 2, by omega⟩
      have hkpos : 0 < k := by omega
      rw [star_full_cube_iff_polytope R hR] at hCk
      obtain ⟨y, hbox, hpin⟩ := hCk
      let U : Int := (y 0 : Int) + (y 1 : Int)
      let V : Int := (y 0 : Int) - (y 1 : Int)
      have hpin_UV : ∀ c : Fin (N + 1),
          let p0 : Int := if pin R c 0 = true then (beta 0 : Int) else 0
          let p1 : Int := if pin R c 1 = true then (beta 1 : Int) else 0
          |(U - (k : Int) * (p0 + p1))| ≤ (k : Int) * (rho c : Int) ∧
          |(V - (k : Int) * (p0 - p1))| ≤ (k : Int) * (rho c : Int) := by
        intro c
        dsimp only
        have hc := hpin c
        unfold l1 at hc; rw [Fin.sum_univ_two] at hc
        have h0 : ((Nat.dist (y 0) (if pin R c 0 = true then k * beta 0 else 0) : Nat) : Int) =
            |(y 0 : Int) - (k : Int) * (if pin R c 0 = true then (beta 0 : Int) else 0)| := by
          rw [nat_dist_cast_int]; cases pin R c 0 <;> simp
        have h1' : ((Nat.dist (y 1) (if pin R c 1 = true then k * beta 1 else 0) : Nat) : Int) =
            |(y 1 : Int) - (k : Int) * (if pin R c 1 = true then (beta 1 : Int) else 0)| := by
          rw [nat_dist_cast_int]; cases pin R c 1 <;> simp
        have hcZ : ((Nat.dist (y 0) (if pin R c 0 = true then k * beta 0 else 0) : Nat) : Int) +
            ((Nat.dist (y 1) (if pin R c 1 = true then k * beta 1 else 0) : Nat) : Int) ≤
            (k : Int) * (rho c : Int) := by exact_mod_cast hc
        rw [h0, h1'] at hcZ
        constructor
        · have heq : U - (k : Int) * ((if pin R c 0 = true then (beta 0 : Int) else 0) +
              (if pin R c 1 = true then (beta 1 : Int) else 0)) =
            ((y 0 : Int) - (k : Int) * (if pin R c 0 = true then (beta 0 : Int) else 0)) +
            ((y 1 : Int) - (k : Int) * (if pin R c 1 = true then (beta 1 : Int) else 0)) := by
            dsimp [U]; ring
          rw [heq]; exact le_trans (abs_add_le _ _) hcZ
        · have heq : V - (k : Int) * ((if pin R c 0 = true then (beta 0 : Int) else 0) -
              (if pin R c 1 = true then (beta 1 : Int) else 0)) =
            ((y 0 : Int) - (k : Int) * (if pin R c 0 = true then (beta 0 : Int) else 0)) -
            ((y 1 : Int) - (k : Int) * (if pin R c 1 = true then (beta 1 : Int) else 0)) := by
            dsimp [V]; ring
          rw [heq]; exact le_trans (abs_sub _ _) hcZ
      have hkZ : (0 : Int) < (k : Int) := by omega
      have hb0_hi : (y 0 : Int) ≤ (k : Int) * (beta 0 : Int) := by exact_mod_cast hbox 0
      have hb1_hi : (y 1 : Int) ≤ (k : Int) * (beta 1 : Int) := by exact_mod_cast hbox 1
      obtain ⟨uStar, vStar, huS, hvS, hpar, h0lo, h0hi, h1lo, h1hi⟩ :=
        m2_round_uv (k : Int) (beta 0 : Int) (beta 1 : Int) (y 0 : Int) (y 1 : Int)
          hkZ (by omega) (Int.natCast_nonneg _) hb0_hi (Int.natCast_nonneg _) hb1_hi
      have hpin1 : ∀ c : Fin (N + 1),
          let p0 : Int := if pin R c 0 = true then (beta 0 : Int) else 0
          let p1 : Int := if pin R c 1 = true then (beta 1 : Int) else 0
          |uStar - (p0 + p1)| ≤ (rho c : Int) ∧ |vStar - (p0 - p1)| ≤ (rho c : Int) := fun c =>
        ⟨m2_pin_round (k : Int) U uStar _ (rho c : Int) hkZ huS (hpin_UV c).1,
         m2_pin_round (k : Int) V vStar _ (rho c : Int) hkZ hvS (hpin_UV c).2⟩
      let y1 : Fin 2 → Nat := fun j => if j = 0 then ((uStar + vStar) / 2).toNat else ((uStar - vStar) / 2).toNat
      have hy1_0 : (y1 0 : Int) = (uStar + vStar) / 2 := by simp [y1]; omega
      have hy1_1 : (y1 1 : Int) = (uStar - vStar) / 2 := by simp [y1]; omega
      have hpoly1 : InStarPolytope N 2 R rho beta 1 y1 := by
        refine ⟨fun j => ?_, fun c => ?_⟩
        · fin_cases j <;> simp [y1] <;> omega
        · have hpc := hpin1 c
          dsimp only at hpc
          unfold l1; rw [Fin.sum_univ_two]
          set p0 : Int := if pin R c 0 = true then (beta 0 : Int) else 0
          set p1 : Int := if pin R c 1 = true then (beta 1 : Int) else 0
          have hA : ((Nat.dist (y1 0) (if pin R c 0 = true then 1 * beta 0 else 0) : Nat) : Int) =
              |(y1 0 : Int) - p0| := by
            rw [nat_dist_cast_int]; dsimp [p0]; cases pin R c 0 <;> simp
          have hB : ((Nat.dist (y1 1) (if pin R c 1 = true then 1 * beta 1 else 0) : Nat) : Int) =
              |(y1 1 : Int) - p1| := by
            rw [nat_dist_cast_int]; dsimp [p1]; cases pin R c 1 <;> simp
          have hsumZ : |(y1 0 : Int) - p0| + |(y1 1 : Int) - p1| ≤ (rho c : Int) := by
            have h1' : 2 * ((y1 0 : Int) - p0) = (uStar - (p0 + p1)) + (vStar - (p0 - p1)) := by omega
            have h2' : 2 * ((y1 1 : Int) - p1) = (uStar - (p0 + p1)) - (vStar - (p0 - p1)) := by omega
            have hU := abs_le.mp hpc.1
            have hV := abs_le.mp hpc.2
            rcases le_total ((y1 0 : Int) - p0) 0 with hA0 | hA0 <;>
              rcases le_total ((y1 1 : Int) - p1) 0 with hB0 | hB0
            · rw [abs_of_nonpos hA0, abs_of_nonpos hB0]; omega
            · rw [abs_of_nonpos hA0, abs_of_nonneg hB0]; omega
            · rw [abs_of_nonneg hA0, abs_of_nonpos hB0]; omega
            · rw [abs_of_nonneg hA0, abs_of_nonneg hB0]; omega
          have hcast : ((Nat.dist (y1 0) (if pin R c 0 = true then 1 * beta 0 else 0) +
              Nat.dist (y1 1) (if pin R c 1 = true then 1 * beta 1 else 0) : Nat) : Int) ≤
              ((1 * rho c : Nat) : Int) := by
            push_cast; rw [hA, hB]; linarith
          exact_mod_cast hcast
      exact h1 ((star_full_cube_iff_polytope R hR rho beta 1).mpr ⟨y1, hpoly1⟩)
    · rintro ⟨t, rfl⟩
      have h2t : t + t = 2 * t := by omega
      rw [h2t]; exact heven t

end R2Classification

end Emergence.LaminarAndSemigroup
