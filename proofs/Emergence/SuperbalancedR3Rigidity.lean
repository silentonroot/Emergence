module

public import Emergence.FractionalContraction
public import Emergence.ParityLocking
public import Emergence.MMI
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Balanced Geodesic Support, Overlap Law, and Superbalanced `R ≤ 3` Rigidity (`Emergence.SuperbalancedR3Rigidity`)

Machine-checked Lean 4 formalization of Captain Wave `CW-20261210-P37` Rank 2 (with all red-team
corrections enforced: NO spurious extra `b'_j` factor in geodesic support, explicit `GraphValid` /
`RealCert` hypothesis, explicit sharpness controls):

1. **Balanced Geodesic Support & Inclusion Capacity (`balanced_geodesic_support_counts`,
   `balanced_geodesic_support_real`, `balanced_inclusion_capacity_counts`,
   `balanced_inclusion_capacity_real`):**
   For any canonicalized (purifier-`O`, `∀ i, O ∉ L i` and `∀ j, O ∉ R j`) balanced HEI:
   - Any word `x ≤ pin L c` lies on the `ℓ₁` geodesic `[pin L O, pin L c]`. Therefore every
     scale-`k` `Counts.Cert` (or `RealCert`) forces `C.value x j = 0` whenever `c ∉ R j` AND
     `∑ j, C.value x j = k * wordWt a x` (respectively `∑ j, C.value x j = ∑_{x i} a i`).
   - Consequently, for any nonempty `S : Finset (Fin p)`, every word `x` with
     `∀ i, x i = true → S ⊆ L i` satisfies `∑_{x i} a i ≤ ∑_{S ⊆ R j} b' j`.
2. **Balanced Overlap Law & Antipodal Disjoint Polarization (`balanced_overlap_law_counts`,
   `balanced_overlap_law_real`, `balanced_antipodal_disjoint_counts`):**
   Specializing to `S = {c1, c2}` yields `∑_{c1,c2 ∈ L i} a i ≤ ∑_{c1,c2 ∈ R j} b' j`; if `c1, c2`
   never co-occur on the RHS and `∀ i, 0 < a i`, they never co-occur on the LHS.
3. **Superbalanced `R ≤ 3` Rigidity (`superbalanced_r3_trivial_of_realCert`,
   `superbalanced_r3_trivial`):**
   Every canonicalized (purifier-`O`), superbalanced (`∀ c1 c2, distance a (pin L c1) (pin L c2) =
   distance b' (pin R c1) (pin R c2)`), universally RT-valid (`GraphValid L R a b'`) HEI with
   `R = 3` (`J = Fin 3`, covering `R ≤ 3` by setting unused `b' j = 0`) is **identically trivial**:
   for every nonempty region `S : Finset (Fin p)`,
   `∑ i, (if L i = S then a i else 0) = ∑ j, (if R j = S then b' j else 0)`.
   - Proof via colour-signature collapse onto populated atoms `K ⊆ {0,1}³ \ {0}` (using only active
     `b' j ≠ 0`), halfspace inclusion from `balanced_inclusion_capacity_real`, upset monotonicity
     from superbalancedness, elimination of the 3 Y-shaped upsets `Y_j` via `bal + overlap`, and
     maximum-cardinality linear independence of the 7-set intersection lattice `{W_J}`.
   - Historical antecedents: Deza–Laurent (1997) / Hayden–Headrick–Maloney (2013) (`HEC_3 = SA + MMI`).
4. **Sharpness Controls (`superbalanced_r3_requires_valid`, `superbalanced_r4_nontrivial_mmi`):**
   - Reverse-MMI (`R = 3`) is superbalanced and purifier-`O` yet non-trivial (proving `GraphValid`
     cannot be dropped).
   - MMI (`R = 4`) is superbalanced, purifier-`O`, and `GraphValid` yet non-trivial (proving
     `R ≤ 3` is sharp). -/

@[expose] public section
namespace Emergence.SuperbalancedR3Rigidity

open Weighted Counts ParityLocking Fractional
open scoped BigOperators

/-! ## Section 1 · Balance Definitions & Geodesic Support -/

section GeodesicSupport

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

/-- Single-party balance (Nat weights): every colour `c` has equal LHS and RHS weight. -/
def BalancedNat (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) : Prop :=
  ∀ c : Fin p, (∑ i : I, if c ∈ L i then a i else 0) = ∑ j : J, if c ∈ R j then b' j else 0

/-- Single-party balance (NNReal weights): every colour `c` has equal LHS and RHS weight. -/
def BalancedNN (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (b' : J → NNReal) : Prop :=
  ∀ c : Fin p, (∑ i : I, if c ∈ L i then a i else 0) = ∑ j : J, if c ∈ R j then b' j else 0

/-- Superbalanced (NNReal weights): every Bell-pair graph `(c1, c2)` has zero slack. -/
def SuperbalancedNN (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (b' : J → NNReal) : Prop :=
  ∀ c1 c2 : Fin p, distance a (pin L c1) (pin L c2) = distance b' (pin R c1) (pin R c2)

theorem balancedNat_imp_mod2Balanced {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} (hbal : BalancedNat L R a b') :
    Mod2Balanced L R a b' := by
  intro c
  have hc := hbal c
  have hL : (∑ i : I, if pin L c i then a i else 0) = ∑ i : I, if c ∈ L i then a i else 0 := by
    apply Finset.sum_congr rfl; intro i _; simp [pin]
  have hR : (∑ j : J, if pin R c j then b' j else 0) = ∑ j : J, if c ∈ R j then b' j else 0 := by
    apply Finset.sum_congr rfl; intro j _; simp [pin]
  rw [hL, hR, hc]
  omega

theorem superbalancedNN_imp_balancedNN {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {b' : J → NNReal} {O : Fin p}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hsb : SuperbalancedNN L R a b') : BalancedNN L R a b' := by
  intro c
  have h := hsb c O
  have hL : distance a (pin L c) (pin L O) = ∑ i : I, if c ∈ L i then a i else 0 := by
    unfold distance
    apply Finset.sum_congr rfl; intro i _
    simp [pin, hOL i]
  have hR : distance b' (pin R c) (pin R O) = ∑ j : J, if c ∈ R j then b' j else 0 := by
    unfold distance
    apply Finset.sum_congr rfl; intro j _
    simp [pin, hOR j]
  rwa [hL, hR] at h

/-- **Balanced Geodesic Support (`Counts.Cert`):**
For any canonicalized (purifier-`O`) balanced HEI and any word `x` supported on `pin L c`,
every `Counts.Cert` vanishes off `{j | c ∈ R j}` and preserves total weight `k * wordWt a x`. -/
theorem balanced_geodesic_support_counts {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat} {O : Fin p}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNat L R a b')
    (C : Cert L R a b' D k) {x : I → Bool} (hx : D x) {c : Fin p}
    (hsupp : ∀ i, x i = true → c ∈ L i) :
    (∀ j, c ∉ R j → C.value x j = 0) ∧ (∑ j : J, C.value x j) = k * wordWt a x := by
  have hconO := C.contracts (pin L O) (C.pin_mem O) x hx
  have hconC := C.contracts x hx (pin L c) (C.pin_mem c)
  have hdO : distance a (pin L O) x = wordWt a x := by
    unfold distance wordWt
    apply Finset.sum_congr rfl; intro i _
    simp only [pin, hOL i, decide_false]
    cases x i <;> simp
  have hd_sum : wordWt a x + distance a x (pin L c) = ∑ i : I, if c ∈ L i then a i else 0 := by
    unfold wordWt distance
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases hxi : x i = true
    · have hci : c ∈ L i := hsupp i hxi
      simp [hxi, pin, hci]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      by_cases hci : c ∈ L i <;> simp [hxf, pin, hci]
  have hl1O : l1 (C.value (pin L O)) (C.value x) = ∑ j : J, C.value x j := by
    unfold l1
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary O j]
    simp [pin, hOR j, Nat.dist]
  have hl1C : l1 (C.value x) (C.value (pin L c)) =
      ∑ j : J, if c ∈ R j then k * b' j - C.value x j else C.value x j := by
    unfold l1
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary c j]
    have hbj := C.bound x hx j
    by_cases hcj : c ∈ R j
    · simp only [pin, hcj, decide_true, ↓reduceIte, Nat.dist]; omega
    · simp only [pin, hcj, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.dist]; omega
  have h_out_add :
      (∑ j : J, C.value x j) + (∑ j : J, if c ∈ R j then k * b' j - C.value x j else C.value x j) =
      (∑ j : J, if c ∈ R j then k * b' j else 0) +
      2 * (∑ j : J, if c ∈ R j then 0 else C.value x j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hbj := C.bound x hx j
    by_cases hcj : c ∈ R j <;> simp only [hcj, ↓reduceIte] <;> omega
  have h_rhs_eq : (∑ j : J, if c ∈ R j then k * b' j else 0) =
      k * (∑ i : I, if c ∈ L i then a i else 0) := by
    rw [hbal c, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp
  rw [hl1O, hdO] at hconO
  rw [hl1C] at hconC
  have hsum_le :
      (∑ j : J, C.value x j) +
      (∑ j : J, if c ∈ R j then k * b' j - C.value x j else C.value x j) ≤
      k * (wordWt a x + distance a x (pin L c)) := by
    rw [Nat.mul_add]; exact Nat.add_le_add hconO hconC
  rw [h_out_add, hd_sum, h_rhs_eq] at hsum_le
  have hoff_zero : (∑ j : J, if c ∈ R j then 0 else C.value x j) = 0 := by omega
  have htightO : (∑ j : J, C.value x j) = k * wordWt a x := by
    have h_ge : k * (wordWt a x + distance a x (pin L c)) ≤
        (∑ j : J, C.value x j) +
        (∑ j : J, if c ∈ R j then k * b' j - C.value x j else C.value x j) := by
      rw [h_out_add, hd_sum, h_rhs_eq]; omega
    rw [Nat.mul_add] at h_ge
    omega
  refine ⟨?_, htightO⟩
  intro j hj
  have hle : (if c ∈ R j then 0 else C.value x j) ≤
      ∑ j' : J, if c ∈ R j' then 0 else C.value x j' :=
    Finset.single_le_sum (f := fun j' => if c ∈ R j' then 0 else C.value x j')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  simp only [hj, ↓reduceIte] at hle
  omega

/-- **Balanced Geodesic Support (`RealCert`):**
Real-valued counterpart of `balanced_geodesic_support_counts` (no extra `β j` factor). -/
theorem balanced_geodesic_support_real {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal} {O : Fin p}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNN L R a β)
    (C : RealCert L R a β) {x : I → Bool} {c : Fin p}
    (hsupp : ∀ i, x i = true → c ∈ L i) :
    (∀ j, c ∉ R j → C.value x j = 0) ∧
      (∑ j : J, C.value x j) = ∑ i : I, if x i then (a i : ℝ) else 0 := by
  have hconO := C.contracts (pin L O) x
  have hconC := C.contracts x (pin L c)
  have hdO : realDistance a (pin L O) x = ∑ i : I, if x i then (a i : ℝ) else 0 := by
    unfold realDistance distance
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [pin, hOL i, decide_false]
    cases x i <;> simp
  have hd_sum :
      (∑ i : I, if x i then (a i : ℝ) else 0) + realDistance a x (pin L c) =
      ∑ i : I, if c ∈ L i then (a i : ℝ) else 0 := by
    unfold realDistance distance
    rw [NNReal.coe_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    by_cases hxi : x i = true
    · have hci : c ∈ L i := hsupp i hxi
      simp [hxi, pin, hci]
    · have hxf : x i = false := Bool.eq_false_iff.mpr hxi
      by_cases hci : c ∈ L i <;> simp [hxf, pin, hci]
  have hl1O : (∑ j : J, |C.value (pin L O) j - C.value x j|) = ∑ j : J, C.value x j := by
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary O j]
    simp only [pin, hOR j, decide_false, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
    exact abs_of_nonneg (C.bounds x j).1
  have hl1C : (∑ j : J, |C.value x j - C.value (pin L c) j|) =
      ∑ j : J, if c ∈ R j then (β j : ℝ) - C.value x j else C.value x j := by
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary c j]
    have ⟨hlo, hhi⟩ := C.bounds x j
    by_cases hcj : c ∈ R j
    · simp only [pin, hcj, decide_true, ↓reduceIte]
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [pin, hcj, decide_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
      exact abs_of_nonneg hlo
  have h_out_add :
      (∑ j : J, C.value x j) + (∑ j : J, if c ∈ R j then (β j : ℝ) - C.value x j else C.value x j) =
      (∑ j : J, if c ∈ R j then (β j : ℝ) else 0) +
      2 * (∑ j : J, if c ∈ R j then (0 : ℝ) else C.value x j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases hcj : c ∈ R j <;> simp only [hcj, ↓reduceIte] <;> ring
  have h_rhs_eq : (∑ j : J, if c ∈ R j then (β j : ℝ) else 0) =
      ∑ i : I, if c ∈ L i then (a i : ℝ) else 0 := by
    have hbc := congrArg (fun r : NNReal => (r : ℝ)) (hbal c)
    simp only [NNReal.coe_sum] at hbc
    have hL : (∑ i : I, ((if c ∈ L i then a i else 0 : NNReal) : ℝ)) =
        ∑ i : I, if c ∈ L i then (a i : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    have hR : (∑ j : J, ((if c ∈ R j then β j else 0 : NNReal) : ℝ)) =
        ∑ j : J, if c ∈ R j then (β j : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
    rw [← hL, ← hR, hbc]
  rw [hl1O, hdO] at hconO
  rw [hl1C] at hconC
  have hsum_le :
      (∑ j : J, if c ∈ R j then (β j : ℝ) else 0) +
      2 * (∑ j : J, if c ∈ R j then (0 : ℝ) else C.value x j) ≤
      (∑ j : J, if c ∈ R j then (β j : ℝ) else 0) := by
    rw [← h_out_add, h_rhs_eq, ← hd_sum]
    linarith
  have hoff_nonneg : 0 ≤ ∑ j : J, if c ∈ R j then (0 : ℝ) else C.value x j :=
    Finset.sum_nonneg fun j _ => by split_ifs; exact le_rfl; exact (C.bounds x j).1
  have hoff_zero : (∑ j : J, if c ∈ R j then (0 : ℝ) else C.value x j) = 0 := by linarith
  have htightO : (∑ j : J, C.value x j) = ∑ i : I, if x i then (a i : ℝ) else 0 := by
    have h_eq : (∑ j : J, C.value x j) +
        (∑ j : J, if c ∈ R j then (β j : ℝ) - C.value x j else C.value x j) =
        (∑ i : I, if x i then (a i : ℝ) else 0) + realDistance a x (pin L c) := by
      rw [h_out_add, hoff_zero, mul_zero, add_zero, h_rhs_eq, ← hd_sum]
    linarith
  refine ⟨?_, htightO⟩
  intro j hj
  have hle : (if c ∈ R j then (0 : ℝ) else C.value x j) ≤
      ∑ j' : J, if c ∈ R j' then (0 : ℝ) else C.value x j' :=
    Finset.single_le_sum (f := fun j' => if c ∈ R j' then (0 : ℝ) else C.value x j')
      (fun j' _ => by split_ifs; exact le_rfl; exact (C.bounds x j').1) (Finset.mem_univ j)
  have hge := (C.bounds x j).1
  simp only [hj, ↓reduceIte] at hle
  linarith

/-- **Balanced Inclusion Capacity (`Counts.Cert`):**
For any nonempty `S` and word `x` supported on `{i | S ⊆ L i}`, `wordWt a x ≤ ∑_{S ⊆ R j} b' j`. -/
theorem balanced_inclusion_capacity_counts {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat} {O : Fin p}
    (hk : 0 < k) (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNat L R a b')
    (C : Cert L R a b' D k) {x : I → Bool} (hx : D x) {S : Finset (Fin p)}
    (hS : S.Nonempty) (hsupp : ∀ i, x i = true → S ⊆ L i) :
    wordWt a x ≤ ∑ j : J, if S ⊆ R j then b' j else 0 := by
  obtain ⟨c0, hc0⟩ := hS
  have hgeo0 := balanced_geodesic_support_counts hOL hOR hbal C hx
    (fun i hi => hsupp i hi hc0)
  have hle : k * wordWt a x ≤ k * (∑ j : J, if S ⊆ R j then b' j else 0) := by
    rw [← hgeo0.2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hSR : S ⊆ R j
    · simp only [hSR, ↓reduceIte]; exact C.bound x hx j
    · simp only [hSR, ↓reduceIte, mul_zero]
      have ⟨c, hcS, hcR⟩ := Finset.not_subset.mp hSR
      have hgeoc := balanced_geodesic_support_counts hOL hOR hbal C hx
        (fun i hi => hsupp i hi hcS)
      rw [hgeoc.1 j hcR]
  exact Nat.le_of_mul_le_mul_left hle hk

/-- **Balanced Inclusion Capacity (`RealCert`):**
For any nonempty `S`, `∑_{S ⊆ L i} a i ≤ ∑_{S ⊆ R j} β j`. -/
theorem balanced_inclusion_capacity_real {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal} {O : Fin p}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNN L R a β)
    (C : RealCert L R a β) {S : Finset (Fin p)} (hS : S.Nonempty) :
    (∑ i : I, if S ⊆ L i then (a i : ℝ) else 0) ≤ ∑ j : J, if S ⊆ R j then (β j : ℝ) else 0 := by
  let x : I → Bool := fun i => decide (S ⊆ L i)
  have hsupp : ∀ i, x i = true → S ⊆ L i := fun i hi => of_decide_eq_true hi
  obtain ⟨c0, hc0⟩ := hS
  have hgeo0 := balanced_geodesic_support_real hOL hOR hbal C (x := x)
    (fun i hi => hsupp i hi hc0)
  have hLHS : (∑ i : I, if S ⊆ L i then (a i : ℝ) else 0) =
      ∑ i : I, if x i then (a i : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro i _; simp [x]
  rw [hLHS, ← hgeo0.2]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hSR : S ⊆ R j
  · simp only [hSR, ↓reduceIte]; exact (C.bounds x j).2
  · simp only [hSR, ↓reduceIte]
    have ⟨c, hcS, hcR⟩ := Finset.not_subset.mp hSR
    have hgeoc := balanced_geodesic_support_real hOL hOR hbal C (x := x)
      (fun i hi => hsupp i hi hcS)
    rw [hgeoc.1 j hcR]

/-! ## Section 2 · Balanced Overlap Law & Disjoint Polarization -/

omit [Fintype I] in
/-- The co-inclusion word `x_S(i) = decide (S ⊆ L i)` is always in `realizable L` when `S` is
nonempty. -/
theorem coInclusion_realizable (L : I → Finset (Fin p)) {S : Finset (Fin p)} (hS : S.Nonempty) :
    realizable L (fun i => decide (S ⊆ L i)) := by
  obtain ⟨c0, hc0⟩ := hS
  refine ⟨?_, ?_⟩
  · intro i1 i2 h1 h2
    exact ⟨c0, Finset.mem_inter.mpr ⟨(of_decide_eq_true h1) hc0, (of_decide_eq_true h2) hc0⟩⟩
  · intro i1 i2 h1 hsub
    exact decide_eq_true ((of_decide_eq_true h1).trans hsub)

/-- **Balanced Overlap Law (`Counts.Cert` on `realizable L`):**
For every pair of colours `c1, c2`, LHS co-occurrence weight is bounded above by RHS co-occurrence
weight. -/
theorem balanced_overlap_law_counts {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat} {O : Fin p}
    (hk : 0 < k) (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNat L R a b')
    (C : Cert L R a b' (realizable L) k) (c1 c2 : Fin p) :
    (∑ i : I, if c1 ∈ L i ∧ c2 ∈ L i then a i else 0) ≤
      ∑ j : J, if c1 ∈ R j ∧ c2 ∈ R j then b' j else 0 := by
  let S : Finset (Fin p) := {c1, c2}
  have hS : S.Nonempty := ⟨c1, by simp [S]⟩
  have hcap := balanced_inclusion_capacity_counts hk hOL hOR hbal C
    (x := fun i => decide (S ⊆ L i)) (coInclusion_realizable L hS) hS
    (fun i hi => of_decide_eq_true hi)
  have hsub_iff : ∀ T : Finset (Fin p), (S ⊆ T) ↔ (c1 ∈ T ∧ c2 ∈ T) := by
    intro T; simp [S, Finset.insert_subset_iff]
  have hL : wordWt a (fun i => decide (S ⊆ L i)) =
      ∑ i : I, if c1 ∈ L i ∧ c2 ∈ L i then a i else 0 := by
    unfold wordWt; apply Finset.sum_congr rfl; intro i _; simp [hsub_iff]
  have hR : (∑ j : J, if S ⊆ R j then b' j else 0) =
      ∑ j : J, if c1 ∈ R j ∧ c2 ∈ R j then b' j else 0 := by
    apply Finset.sum_congr rfl; intro j _; simp [hsub_iff]
  rwa [hL, hR] at hcap

/-- **Balanced Overlap Law (`RealCert`):** -/
theorem balanced_overlap_law_real {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal} {O : Fin p}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNN L R a β)
    (C : RealCert L R a β) (c1 c2 : Fin p) :
    (∑ i : I, if c1 ∈ L i ∧ c2 ∈ L i then (a i : ℝ) else 0) ≤
      ∑ j : J, if c1 ∈ R j ∧ c2 ∈ R j then (β j : ℝ) else 0 := by
  let S : Finset (Fin p) := {c1, c2}
  have hS : S.Nonempty := ⟨c1, by simp [S]⟩
  have hcap := balanced_inclusion_capacity_real hOL hOR hbal C hS
  have hsub_iff : ∀ T : Finset (Fin p), (S ⊆ T) ↔ (c1 ∈ T ∧ c2 ∈ T) := by
    intro T; simp [S, Finset.insert_subset_iff]
  simpa only [hsub_iff] using hcap

/-- **Balanced Antipodal Disjoint Polarization:**
If `∀ i, 0 < a i` and two colours `c1, c2` never co-occur on the RHS, they never co-occur on the
LHS. -/
theorem balanced_antipodal_disjoint_counts {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat} {O : Fin p}
    (hk : 0 < k) (ha : ∀ i, 0 < a i) (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hbal : BalancedNat L R a b')
    (C : Cert L R a b' (realizable L) k) {c1 c2 : Fin p}
    (hanti : ∀ j, ¬ (c1 ∈ R j ∧ c2 ∈ R j)) :
    ∀ i, ¬ (c1 ∈ L i ∧ c2 ∈ L i) := by
  have hov := balanced_overlap_law_counts hk hOL hOR hbal C c1 c2
  have hR0 : (∑ j : J, if c1 ∈ R j ∧ c2 ∈ R j then b' j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp [hanti j]
  rw [hR0] at hov
  intro i hi
  have hle : a i ≤ ∑ i' : I, if c1 ∈ L i' ∧ c2 ∈ L i' then a i' else 0 := by
    have := Finset.single_le_sum (f := fun i' => if c1 ∈ L i' ∧ c2 ∈ L i' then a i' else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simpa [hi] using this
  have hpos := ha i
  omega

end GeodesicSupport

/-! ## Section 3 · Superbalanced `R ≤ 3` Rigidity Theorem -/

section SuperbalancedR3

/-- Bitwise partial order on `Fin 3 → Bool`. -/
def bitLe (u v : Fin 3 → Bool) : Prop :=
  ∀ j : Fin 3, u j = true → v j = true

/-- The halfspace `{v ∈ K | v j = true}`. -/
def halfspace (K : Finset (Fin 3 → Bool)) (j : Fin 3) : Finset (Fin 3 → Bool) :=
  K.filter fun v => v j = true

/-- Intersection of coordinate halfspaces indexed by a nonempty mask `M : Finset (Fin 3)`. -/
def interHalf (K : Finset (Fin 3 → Bool)) (M : Finset (Fin 3)) : Finset (Fin 3 → Bool) :=
  K.filter fun v => ∀ j ∈ M, v j = true

/-- The 7-element intersection lattice `{interHalf K M | M ⊆ Fin 3, M ≠ ∅}` (nonempty subsets). -/
def inInterLattice (K : Finset (Fin 3 → Bool)) (U : Finset (Fin 3 → Bool)) : Prop :=
  ∃ M : Finset (Fin 3), M.Nonempty ∧ U = interHalf K M

/-- Zero vector in `Fin 3 → Bool`. -/
private def e000 : Fin 3 → Bool := ![false, false, false]

private lemma fin3_ne_four {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_third_eq {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- **Core Lattice Linear Independence Lemma:**
Any real-valued function `δ` supported on nonempty elements of the 7-set intersection lattice
`inInterLattice K` whose single-point and pair sums over `K` all vanish MUST vanish identically. -/
private theorem interLattice_delta_zero (K : Finset (Fin 3 → Bool))
    (_hK0 : e000 ∉ K)
    (δ : Finset (Fin 3 → Bool) → ℝ)
    (hsupp : ∀ U, δ U ≠ 0 → U.Nonempty ∧ inInterLattice K U)
    (h1 : ∀ u ∈ K, (∑ U : Finset (Fin 3 → Bool), if u ∈ U then δ U else 0) = 0)
    (h2 : ∀ u ∈ K, ∀ v ∈ K, (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then δ U else 0) = 0) :
    ∀ U, δ U = 0 := by
  by_contra hne
  push Not at hne
  let S : Finset (Finset (Fin 3 → Bool)) := Finset.univ.filter fun U => δ U ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨U0, hU0⟩ := hne
    exact ⟨U0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU0⟩⟩
  obtain ⟨Ustar, hUstarS, hmax⟩ := Finset.exists_max_image S Finset.card hSne
  have hUstar_ne : δ Ustar ≠ 0 := (Finset.mem_filter.mp hUstarS).2
  have ⟨hUstar_nonempty, M, hMne, hUstar_eq⟩ := hsupp Ustar hUstar_ne
  -- Helper: if `U'` is in the lattice with `Ustar ⊆ U'` and `δ U' ≠ 0`, then `U' = Ustar`.
  have h_no_strict : ∀ U', Ustar ⊆ U' → δ U' ≠ 0 → U' = Ustar := by
    intro U' hsub hne'
    have hcard_le : U'.card ≤ Ustar.card :=
      hmax U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
    exact (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  -- Helper: if every `U'` with `δ U' ≠ 0` and `P U'` equals `Ustar`, and `P Ustar` holds,
  -- then `∑ U, if P U then δ U else 0 = δ Ustar`.
  have h_isolate : ∀ (P : Finset (Fin 3 → Bool) → Prop) [DecidablePred P],
      P Ustar → (∀ U', δ U' ≠ 0 → P U' → U' = Ustar) →
      (∑ U : Finset (Fin 3 → Bool), if P U then δ U else 0) = δ Ustar := by
    intro P _ hPUstar honly
    rw [Finset.sum_eq_single Ustar]
    · simp [hPUstar]
    · intro U' _ hU'ne
      split_ifs with hP
      · by_contra hdz
        exact hU'ne (honly U' hdz hP)
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ Ustar) hnot
  -- Case 1: there is a single witness `u ∈ Ustar` whose coordinate mask is contained in `M`,
  -- i.e. `∀ U' ∈ interLattice, u ∈ U' → Ustar ⊆ U'`.
  -- Actually even simpler: define `Jstar := {j : Fin 3 | ∀ v ∈ Ustar, v j = true}`.
  -- Then `Ustar = interHalf K Jstar`, and `Jstar.Nonempty` (since `M ⊆ Jstar`).
  let Jstar : Finset (Fin 3) := Finset.univ.filter fun j => ∀ v ∈ Ustar, v j = true
  have hMJ : M ⊆ Jstar := by
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rw [hUstar_eq, interHalf, Finset.mem_filter] at hv
    exact hv.2 j hj
  have hUstar_J : Ustar = interHalf K Jstar := by
    apply Finset.Subset.antisymm
    · intro v hv
      rw [interHalf, Finset.mem_filter]
      refine ⟨?_, fun j hj => (Finset.mem_filter.mp hj).2 v hv⟩
      rw [hUstar_eq, interHalf, Finset.mem_filter] at hv
      exact hv.1
    · intro v hv
      rw [hUstar_eq, interHalf, Finset.mem_filter]
      rw [interHalf, Finset.mem_filter] at hv
      exact ⟨hv.1, fun j hj => hv.2 j (hMJ hj)⟩
  -- For any `U' = interHalf K M'` containing a point `u ∈ K` whose true-coords equal `Jstar`:
  -- every `j ∈ M'` has `u j = true`, so `j ∈ Jstar`, hence `M' ⊆ Jstar`, hence `Ustar ⊆ U'`!
  let uJ : Fin 3 → Bool := fun j => decide (j ∈ Jstar)
  by_cases huJ : uJ ∈ K
  · have huJ_in : uJ ∈ Ustar := by
      rw [hUstar_J, interHalf, Finset.mem_filter]
      exact ⟨huJ, fun j hj => decide_eq_true hj⟩
    have hsum := h_isolate (fun U => uJ ∈ U) huJ_in (by
      intro U' hne' hu'
      obtain ⟨_, M', _, hU'eq⟩ := hsupp U' hne'
      have hM'sub : M' ⊆ Jstar := by
        intro j hj
        rw [hU'eq, interHalf, Finset.mem_filter] at hu'
        exact of_decide_eq_true (hu'.2 j hj)
      have hsub : Ustar ⊆ U' := by
        intro v hv
        rw [hUstar_J, interHalf, Finset.mem_filter] at hv
        rw [hU'eq, interHalf, Finset.mem_filter]
        exact ⟨hv.1, fun j hj => hv.2 j (hM'sub hj)⟩
      exact h_no_strict U' hsub hne')
    rw [h1 uJ huJ] at hsum
    exact hUstar_ne hsum.symm
  · -- `uJ ∉ K`! Since `Ustar` is nonempty and `Jstar` is the EXACT common true-coords of `Ustar`,
    -- `Jstar` MUST have size 1 (if `|Jstar| = 3`, `uJ = e111` is the ONLY point in `interHalf K Jstar`,
    -- contradicting `Ustar.Nonempty`; if `|Jstar| = 2`, say `{j1, j2}`, the only points in `interHalf`
    -- are `uJ` and `e111`, so `uJ ∉ K` would force `Ustar = {e111}`, forcing `|Jstar| = 3`!).
    -- When `|Jstar| = 1`, say `Jstar = {j0}`, `uJ ∉ K` and maximality of `Jstar` force BOTH
    -- weight-2 points above `uJ` to lie in `Ustar`, and ANY `U' = interHalf K M'` containing both
    -- satisfies `M' ⊆ {j0} = Jstar`, hence `Ustar ⊆ U'`!
    have hpair : ∃ u ∈ K, ∃ v ∈ K, u ∈ Ustar ∧ v ∈ Ustar ∧
        (∀ j : Fin 3, u j = true ∧ v j = true → j ∈ Jstar) := by
      -- For each `j ∉ Jstar`, there exists `w ∈ Ustar` with `w j = false`.
      -- Because `|Fin 3| = 3` and `Jstar.Nonempty`, `|Fin 3 \ Jstar| ≤ 2`!
      have hcard_pos : 1 ≤ Jstar.card :=
        Finset.one_le_card.mpr (hMne.mono hMJ)
      -- Pick the two (or fewer) coordinates outside `Jstar`.
      by_cases hJ3 : Jstar = Finset.univ
      · exfalso
        obtain ⟨w, hw⟩ := hUstar_nonempty
        rw [hUstar_J, interHalf, Finset.mem_filter] at hw
        have hw_eq : w = uJ := by
          funext j
          have hj : j ∈ Jstar := by rw [hJ3]; exact Finset.mem_univ j
          simp [uJ, hj, hw.2 j hj]
        exact huJ (hw_eq ▸ hw.1)
      · have ⟨j1, hj1⟩ : ∃ j1 : Fin 3, j1 ∉ Jstar := by
          by_contra hall; push Not at hall
          exact hJ3 (Finset.eq_univ_iff_forall.mpr hall)
        have ⟨u, huU, huj1⟩ : ∃ u ∈ Ustar, u j1 = false := by
          have hnot := (Finset.mem_filter.not.mp hj1)
          push Not at hnot
          obtain ⟨u, huU, huj⟩ := hnot (Finset.mem_univ j1)
          exact ⟨u, huU, Bool.eq_false_iff.mpr huj⟩
        by_cases hJ2 : ∃ j2 : Fin 3, j2 ≠ j1 ∧ j2 ∉ Jstar
        · obtain ⟨j2, hj2ne, hj2⟩ := hJ2
          have ⟨v, hvU, hvj2⟩ : ∃ v ∈ Ustar, v j2 = false := by
            have hnot := (Finset.mem_filter.not.mp hj2)
            push Not at hnot
            obtain ⟨v, hvU, hvj⟩ := hnot (Finset.mem_univ j2)
            exact ⟨v, hvU, Bool.eq_false_iff.mpr hvj⟩
          have huK : u ∈ K := by rw [hUstar_J, interHalf, Finset.mem_filter] at huU; exact huU.1
          have hvK : v ∈ K := by rw [hUstar_J, interHalf, Finset.mem_filter] at hvU; exact hvU.1
          refine ⟨u, huK, v, hvK, huU, hvU, ?_⟩
          intro j ⟨huj, hvj⟩
          by_contra hjnot
          -- Three distinct coordinates `j1, j2, j` all outside `Jstar`, contradicting `Jstar.Nonempty`!
          obtain ⟨j0, hj0⟩ := hMne.mono hMJ
          have h01 : j0 ≠ j1 := fun h => hj1 (h ▸ hj0)
          have h02 : j0 ≠ j2 := fun h => hj2 (h ▸ hj0)
          have h0j : j0 ≠ j  := fun h => hjnot (h ▸ hj0)
          have hj1j : j ≠ j1 := fun h => by rw [h, huj1] at huj; cases huj
          have hj2j : j ≠ j2 := fun h => by rw [h, hvj2] at hvj; cases hvj
          exact fin3_ne_four h01 h02 h0j hj2ne.symm hj1j.symm hj2j.symm
        · -- `j1` is the UNIQUE coordinate outside `Jstar`, so `u = uJ`, contradicting `huJ`!
          exfalso
          have hu_eq : u = uJ := by
            funext j
            by_cases hj : j ∈ Jstar
            · rw [hUstar_J, interHalf, Finset.mem_filter] at huU
              simp [uJ, hj, huU.2 j hj]
            · have hjeq : j = j1 := by
                by_contra hne1
                exact hJ2 ⟨j, hne1, hj⟩
              subst hjeq
              simp [uJ, hj1, huj1]
          have huK : u ∈ K := by rw [hUstar_J, interHalf, Finset.mem_filter] at huU; exact huU.1
          exact huJ (hu_eq ▸ huK)
    obtain ⟨u, huK, v, hvK, huU, hvU, huvJ⟩ := hpair
    have hsum := h_isolate (fun U => u ∈ U ∧ v ∈ U) ⟨huU, hvU⟩ (by
      intro U' hne' ⟨hu', hv'⟩
      obtain ⟨_, M', _, hU'eq⟩ := hsupp U' hne'
      have hM'sub : M' ⊆ Jstar := by
        intro j hj
        rw [hU'eq, interHalf, Finset.mem_filter] at hu' hv'
        exact huvJ j ⟨hu'.2 j hj, hv'.2 j hj⟩
      have hsub : Ustar ⊆ U' := by
        intro w hw
        rw [hUstar_J, interHalf, Finset.mem_filter] at hw
        rw [hU'eq, interHalf, Finset.mem_filter]
        exact ⟨hw.1, fun j hj => hw.2 j (hM'sub hj)⟩
      exact h_no_strict U' hsub hne')
    rw [h2 u huK v hvK] at hsum
    exact hUstar_ne hsum.symm

/-- **Pure Atom-Level Superbalanced `R = 3` Rigidity Theorem:**
On any `K ⊆ {0,1}³ \ {0}`, any nonnegative `α` on nonempty subsets of `K` and `β : Fin 3 → ℝ`
satisfying halfspace-inclusion support, single-party balance, and pairwise overlap equality MUST
satisfy `α U = ∑ j, if halfspace K j = U then β j else 0` for every nonempty `U`. -/
private theorem superbalanced_r3_atom_trivial (K : Finset (Fin 3 → Bool)) (hK0 : e000 ∉ K)
    (α : Finset (Fin 3 → Bool) → ℝ) (β : Fin 3 → ℝ)
    (hα_nn : ∀ U, 0 ≤ α U)
    (hα_supp : ∀ U, α U ≠ 0 → U.Nonempty ∧ U ⊆ K ∧ ∃ j : Fin 3, U ⊆ halfspace K j)
    (hbal1 : ∀ u ∈ K, (∑ U : Finset (Fin 3 → Bool), if u ∈ U then α U else 0) =
        ∑ j : Fin 3, if u j = true then β j else 0)
    (hbal2 : ∀ u ∈ K, ∀ v ∈ K,
        (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then α U else 0) =
        ∑ j : Fin 3, if u j = true ∧ v j = true then β j else 0) :
    ∀ U : Finset (Fin 3 → Bool), U.Nonempty →
      α U = ∑ j : Fin 3, if halfspace K j = U then β j else 0 := by
  -- Step 1: Monotonicity (every `U` with `α U ≠ 0` is an upset in `(K, bitLe)`).
  have hupset : ∀ U, α U ≠ 0 → ∀ u ∈ U, ∀ v ∈ K, bitLe u v → v ∈ U := by
    intro U hUne u huU v hvK huv
    have hUsub : U ⊆ K := (hα_supp U hUne).2.1
    have huK : u ∈ K := hUsub huU
    have hdiff : (∑ U' : Finset (Fin 3 → Bool), if u ∈ U' ∧ v ∉ U' then α U' else 0) = 0 := by
      have h1 := hbal1 u huK
      have h2 := hbal2 u huK v hvK
      have hL : (∑ U' : Finset (Fin 3 → Bool), if u ∈ U' ∧ v ∉ U' then α U' else 0) +
          (∑ U' : Finset (Fin 3 → Bool), if u ∈ U' ∧ v ∈ U' then α U' else 0) =
          ∑ U' : Finset (Fin 3 → Bool), if u ∈ U' then α U' else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro U' _
        by_cases hu' : u ∈ U' <;> by_cases hv' : v ∈ U' <;> simp [hu', hv']
      have hR : (∑ j : Fin 3, if u j = true ∧ v j = true then β j else 0) =
          ∑ j : Fin 3, if u j = true then β j else 0 := by
        apply Finset.sum_congr rfl; intro j _
        by_cases huj : u j = true
        · simp [huj, huv j huj]
        · simp [huj]
      linarith
    by_contra hvnot
    have hle : α U ≤ ∑ U' : Finset (Fin 3 → Bool), if u ∈ U' ∧ v ∉ U' then α U' else 0 := by
      have := Finset.single_le_sum
        (f := fun U' => if u ∈ U' ∧ v ∉ U' then α U' else 0)
        (fun U' _ => by split_ifs; exact hα_nn U'; exact le_rfl)
        (Finset.mem_univ U)
      simpa [huU, hvnot] using this
    have hpos : 0 < α U := lt_of_le_of_ne (hα_nn U) (Ne.symm hUne)
    linarith
  -- Step 2: Every `U` with `α U ≠ 0` lies in `inInterLattice K`!
  -- Any upset `U ⊆ halfspace K j0` not in `inInterLattice K` must be `Y_{j0} = (halfspace K j0).erase (e_{j0})`
  -- with `e_{j0} ∈ K` and both weight-2 vertices above `e_{j0}` in `U`, which has `α(Y_{j0}) = 0` by
  -- subtracting `bal(e_{j0})` from `overlap(w1, w2)`.
  have hinLat : ∀ U, α U ≠ 0 → inInterLattice K U := by
    intro U hUne
    obtain ⟨hUne', hUsub, j0, hUj0⟩ := hα_supp U hUne
    let M : Finset (Fin 3) := Finset.univ.filter fun j => U ⊆ halfspace K j
    have hj0M : j0 ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUj0⟩
    have hMne : M.Nonempty := ⟨j0, hj0M⟩
    have hUsub_int : U ⊆ interHalf K M := by
      intro v hv
      rw [interHalf, Finset.mem_filter]
      refine ⟨hUsub hv, fun j hj => ?_⟩
      have hvj := (Finset.mem_filter.mp hj).2 hv
      exact (Finset.mem_filter.mp hvj).2
    by_cases hEq : U = interHalf K M
    · exact ⟨M, hMne, hEq⟩
    · -- `U` is a STRICT subset of `interHalf K M`!
      exfalso
      obtain ⟨w0, hw0_int, hw0_notU⟩ := Finset.ssubset_iff_subset_ne.mpr ⟨hUsub_int, hEq⟩
        |> fun h => Finset.exists_of_ssubset h
      rw [interHalf, Finset.mem_filter] at hw0_int
      -- If `w0` were maximal enough, `M` must have size 1 and `w0` must be the unique weight-1
      -- vertex `eM` of `M`, while `U` contains both weight-2 vertices `u1, u2` above `w0`!
      let eM : Fin 3 → Bool := fun j => decide (j ∈ M)
      -- First: for any `w ∈ interHalf K M`, `bitLe eM w`!
      have heM_le : ∀ w ∈ interHalf K M, bitLe eM w := by
        intro w hw j hj
        rw [interHalf, Finset.mem_filter] at hw
        exact hw.2 j (of_decide_eq_true hj)
      -- Claim: `w0 = eM`!
      have hw0_eq : w0 = eM := by
        by_contra hne_w0
        -- There is `j1 ∉ M` with `w0 j1 = true`.
        have ⟨j1, hj1notM, hw0j1⟩ : ∃ j1 : Fin 3, j1 ∉ M ∧ w0 j1 = true := by
          by_contra hall; push Not at hall
          apply hne_w0
          funext j
          by_cases hj : j ∈ M
          · simp [eM, hj, hw0_int.2 j hj]
          · simp [eM, hj, Bool.eq_false_iff.mpr (hall j hj)]
        -- Since `j1 ∉ M`, `U ⊈ halfspace K j1`, so ∃ `u ∈ U` with `u j1 = false`!
        have ⟨u, huU, huj1⟩ : ∃ u ∈ U, u j1 = false := by
          have hnot := (Finset.mem_filter.not.mp hj1notM)
          push Not at hnot
          obtain ⟨u, huU, hunot⟩ := Finset.not_subset.mp (hnot (Finset.mem_univ j1))
          refine ⟨u, huU, Bool.eq_false_iff.mpr ?_⟩
          intro htrue
          exact hunot (Finset.mem_filter.mpr ⟨hUsub huU, htrue⟩)
        -- Look at `j0 ∈ M`, `j1 ∉ M`, and the 3rd coordinate `j2`:
        -- Since `u ∈ U ⊆ interHalf K M` and `w0 ∈ interHalf K M`, both have `true` on `M`.
        -- If `u ≤ w0`, then by `hupset`, `w0 ∈ U`, contradicting `hw0_notU`!
        -- So there is `j2` with `u j2 = true` and `w0 j2 = false`.
        -- Notice `j2 ∉ M` (since `w0 j2 = false`) and `j2 ≠ j1` (since `u j1 = false`).
        -- Wait: then `M = {j0}`, `u = {j0, j2}` (since `u j1 = false`!), `w0 = {j0, j1}` (since `w0 j2 = false`!)!
        -- WAIT: if `w0 = {j0, j1}` and `j2 ∉ M`, there is `u' ∈ U` with `u' j2 = false`!
        -- Then `u' ∈ interHalf K M` has `u' j0 = true, u' j2 = false`, so `u' ≤ w0` (`{j0, j1}`)!!
        -- By `hupset`, `w0 ∈ U`, CONTRADICTION!!
        have h_u_not_le : ¬ bitLe u w0 := fun hle => hw0_notU (hupset U hUne u huU w0 hw0_int.1 hle)
        unfold bitLe at h_u_not_le; push Not at h_u_not_le
        obtain ⟨j2, huj2, hw0j2⟩ := h_u_not_le
        have hj2notM : j2 ∉ M := fun h => hw0j2 (hw0_int.2 j2 h)
        have hj2ne1 : j2 ≠ j1 := fun h => by rw [h, huj1] at huj2; cases huj2
        -- Since `j2 ∉ M`, ∃ `u' ∈ U` with `u' j2 = false`!
        have ⟨u', hu'U, hu'j2⟩ : ∃ u' ∈ U, u' j2 = false := by
          have hnot := (Finset.mem_filter.not.mp hj2notM)
          push Not at hnot
          obtain ⟨u', hu'U, hu'not⟩ := Finset.not_subset.mp (hnot (Finset.mem_univ j2))
          refine ⟨u', hu'U, Bool.eq_false_iff.mpr ?_⟩
          intro htrue
          exact hu'not (Finset.mem_filter.mpr ⟨hUsub hu'U, htrue⟩)
        have hu'_le_w0 : bitLe u' w0 := by
          intro j hu'j
          by_cases hjM : j ∈ M
          · exact hw0_int.2 j hjM
          · by_cases hj1eq : j = j1
            · exact hj1eq ▸ hw0j1
            · have hjeq2 : j = j2 := by
                have h01 : j0 ≠ j1 := fun h => hj1notM (h ▸ hj0M)
                have h02 : j0 ≠ j2 := fun h => hj2notM (h ▸ hj0M)
                have h0j : j0 ≠ j  := fun h => hjM (h ▸ hj0M)
                exact fin3_third_eq h01 h02 hj2ne1.symm h0j.symm hj1eq
              rw [hjeq2, hu'j2] at hu'j; cases hu'j
        exact hw0_notU (hupset U hUne u' hu'U w0 hw0_int.1 hu'_le_w0)
      -- Now `w0 = eM ∈ K`, AND `eM ∉ U`!
      -- Moreover, `M` must be `{j0}` (size 1): if `|M| = 3`, `interHalf K M ⊆ {e111} = {eM}`, impossible
      -- since `U ⊂ interHalf K M` and `U.Nonempty`; if `|M| = 2`, the other coord `j1 ∉ M` has `u ∈ U`
      -- with `u j1 = false`, forcing `u = eM ∈ U`, contradiction!
      -- Let `j1, j2` be the two coordinates outside `M = {j0}`.
      have hM_sing : M = {j0} := by
        apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hj0M)
        intro j hj
        rw [Finset.mem_singleton]
        by_contra hne0
        -- `|M| ≥ 2`! Either `M = univ` or ∃ unique `j1 ∉ M`.
        by_cases hMu : M = Finset.univ
        · obtain ⟨u, huU⟩ := hUne'
          have hu_int := hUsub_int huU
          rw [interHalf, Finset.mem_filter] at hu_int
          have hu_eq : u = w0 := by
            rw [hw0_eq]; funext r
            have hr : r ∈ M := by rw [hMu]; exact Finset.mem_univ r
            simp [eM, hr, hu_int.2 r hr]
          exact hw0_notU (hu_eq ▸ huU)
        · obtain ⟨j1, hj1notM⟩ : ∃ j1 : Fin 3, j1 ∉ M := by
            by_contra hall; push Not at hall
            exact hMu (Finset.eq_univ_iff_forall.mpr hall)
          have ⟨u, huU, huj1⟩ : ∃ u ∈ U, u j1 = false := by
            have hnot := (Finset.mem_filter.not.mp hj1notM)
            push Not at hnot
            obtain ⟨u, huU, hunot⟩ := Finset.not_subset.mp (hnot (Finset.mem_univ j1))
            refine ⟨u, huU, Bool.eq_false_iff.mpr ?_⟩
            intro htrue; exact hunot (Finset.mem_filter.mpr ⟨hUsub huU, htrue⟩)
          have hu_int := hUsub_int huU
          rw [interHalf, Finset.mem_filter] at hu_int
          have hu_eq : u = w0 := by
            rw [hw0_eq]; funext r
            by_cases hrM : r ∈ M
            · simp [eM, hrM, hu_int.2 r hrM]
            · have hr1 : r = j1 := by
                have h01 : j0 ≠ j1 := fun h => hj1notM (h ▸ hj0M)
                have hj1' : j ≠ j1 := fun h => hj1notM (h ▸ hj)
                have h0r : j0 ≠ r  := fun h => hrM (h ▸ hj0M)
                have hjr : j ≠ r   := fun h => hrM (h ▸ hj)
                exact fin3_third_eq (Ne.symm hne0) h01 hj1' h0r.symm hjr.symm
              subst hr1; simp [eM, hj1notM, huj1]
          exact hw0_notU (hu_eq ▸ huU)
      -- Now `M = {j0}`, `w0 = eM ∈ K`, `w0 ∉ U`, and for each `r ≠ j0`, `r ∉ M`, so ∃ `u_r ∈ U`
      -- with `u_r r = false`. Let the two other coordinates be `j1, j2`.
      have ⟨j1, j2, h01, h02, h12⟩ :
          ∃ j1 j2 : Fin 3, j0 ≠ j1 ∧ j0 ≠ j2 ∧ j1 ≠ j2 := by
        fin_cases j0
        · exact ⟨1, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 2, by decide, by decide, by decide⟩
        · exact ⟨0, 1, by decide, by decide, by decide⟩
      have hj1notM : j1 ∉ M := by rw [hM_sing, Finset.mem_singleton]; exact h01.symm
      have hj2notM : j2 ∉ M := by rw [hM_sing, Finset.mem_singleton]; exact h02.symm
      have ⟨u1, hu1U, hu1j1⟩ : ∃ u ∈ U, u j1 = false := by
        have hnot := (Finset.mem_filter.not.mp hj1notM)
        push Not at hnot
        obtain ⟨u, huU, hunot⟩ := Finset.not_subset.mp (hnot (Finset.mem_univ j1))
        refine ⟨u, huU, Bool.eq_false_iff.mpr ?_⟩
        intro htrue; exact hunot (Finset.mem_filter.mpr ⟨hUsub huU, htrue⟩)
      have ⟨u2, hu2U, hu2j2⟩ : ∃ u ∈ U, u j2 = false := by
        have hnot := (Finset.mem_filter.not.mp hj2notM)
        push Not at hnot
        obtain ⟨u, huU, hunot⟩ := Finset.not_subset.mp (hnot (Finset.mem_univ j2))
        refine ⟨u, huU, Bool.eq_false_iff.mpr ?_⟩
        intro htrue; exact hunot (Finset.mem_filter.mpr ⟨hUsub huU, htrue⟩)
      -- Now check: `w0 ∈ U'` (with `α U' ≠ 0`) forces `U' = halfspace K j0`, AND `u1, u2 ∈ U'`
      -- forces `U' ⊆ halfspace K j0` (which includes both `halfspace K j0` and `U`!).
      -- Comparing `bal(w0)` and `overlap(u1, u2)` immediately forces `α U = 0`!
      have hu1K : u1 ∈ K := hUsub hu1U
      have hu2K : u2 ∈ K := hUsub hu2U
      have hu1_j0 : u1 j0 = true := (Finset.mem_filter.mp (hUj0 hu1U)).2
      have hu2_j0 : u2 j0 = true := (Finset.mem_filter.mp (hUj0 hu2U)).2
      have hu1_j2 : u1 j2 = true := by
        by_contra hf
        have hu1f : u1 j2 = false := Bool.eq_false_iff.mpr hf
        have hle : u1 = w0 := by
          rw [hw0_eq]; funext r
          by_cases hr0 : r = j0
          · subst hr0; simp [eM, hj0M, hu1_j0]
          · by_cases hr1 : r = j1
            · subst hr1; simp [eM, hj1notM, hu1j1]
            · have hr2 : r = j2 := fin3_third_eq h01 h02 h12 hr0 hr1
              subst hr2; simp [eM, hj2notM, hu1f]
        exact hw0_notU (hle ▸ hu1U)
      have hu2_j1 : u2 j1 = true := by
        by_contra hf
        have hu2f : u2 j1 = false := Bool.eq_false_iff.mpr hf
        have hle : u2 = w0 := by
          rw [hw0_eq]; funext r
          by_cases hr0 : r = j0
          · subst hr0; simp [eM, hj0M, hu2_j0]
          · by_cases hr2 : r = j2
            · subst hr2; simp [eM, hj2notM, hu2j2]
            · have hr1 : r = j1 := fin3_third_eq h02 h01 h12.symm hr0 hr2
              subst hr1; simp [eM, hj1notM, hu2f]
        exact hw0_notU (hle ▸ hu2U)
      -- For every `U'` with `α U' ≠ 0`, `w0 ∈ U' → u1 ∈ U' ∧ u2 ∈ U'` (since `w0 ≤ u1` and `w0 ≤ u2`!).
      have hw0_le_u1 : bitLe w0 u1 := by
        rw [hw0_eq]; intro r hr
        have hr0 : r = j0 := by
          have := of_decide_eq_true hr; rw [hM_sing, Finset.mem_singleton] at this; exact this
        exact hr0 ▸ hu1_j0
      have hw0_le_u2 : bitLe w0 u2 := by
        rw [hw0_eq]; intro r hr
        have hr0 : r = j0 := by
          have := of_decide_eq_true hr; rw [hM_sing, Finset.mem_singleton] at this; exact this
        exact hr0 ▸ hu2_j0
      -- Meanwhile, the RHS of `bal(w0)` and `overlap(u1, u2)` BOTH equal `β j0`!
      have hRHS1 : (∑ j : Fin 3, if w0 j = true then β j else 0) = β j0 := by
        rw [Finset.sum_eq_single j0]
        · rw [hw0_eq]; simp [eM, hj0M]
        · intro j _ hne; rw [hw0_eq]
          have hnotM : j ∉ M := by rw [hM_sing, Finset.mem_singleton]; exact hne
          simp [eM, hnotM]
        · intro h; exact absurd (Finset.mem_univ j0) h
      have hRHS2 : (∑ j : Fin 3, if u1 j = true ∧ u2 j = true then β j else 0) = β j0 := by
        rw [Finset.sum_eq_single j0]
        · simp [hu1_j0, hu2_j0]
        · intro j _ hne
          by_cases hj1' : j = j1
          · subst hj1'; simp [hu1j1]
          · have hj2' : j = j2 := fin3_third_eq h01 h02 h12 hne hj1'
            subst hj2'; simp [hu2j2]
        · intro h; exact absurd (Finset.mem_univ j0) h
      have h1w := hbal1 w0 hw0_int.1
      have h2u := hbal2 u1 hu1K u2 hu2K
      rw [hRHS1] at h1w
      rw [hRHS2] at h2u
      -- Every `U'` has `(if w0 ∈ U' then α U' else 0) + (if U' = U then α U else 0) ≤ (if u1 ∈ U' ∧ u2 ∈ U' then α U' else 0)`!
      have hsum_le :
          (∑ U' : Finset (Fin 3 → Bool), if w0 ∈ U' then α U' else 0) + α U ≤
          ∑ U' : Finset (Fin 3 → Bool), if u1 ∈ U' ∧ u2 ∈ U' then α U' else 0 := by
        have hUeq : α U = ∑ U' : Finset (Fin 3 → Bool), if U' = U then α U' else 0 := by
          simp
        rw [hUeq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun U' _ => ?_
        by_cases hU'eq : U' = U
        · subst hU'eq; simp [hw0_notU, hu1U, hu2U]
        · by_cases hw' : w0 ∈ U'
          · by_cases hα0 : α U' = 0
            · simp [hU'eq, hw', hα0]
            · have hu1' := hupset U' hα0 w0 hw' u1 hu1K hw0_le_u1
              have hu2' := hupset U' hα0 w0 hw' u2 hu2K hw0_le_u2
              simp [hU'eq, hw', hu1', hu2']
          · simp only [hU'eq, hw', ↓reduceIte, add_zero]
            split_ifs
            · exact hα_nn U'
            · exact le_rfl
      have hpos : 0 < α U := lt_of_le_of_ne (hα_nn U) (Ne.symm hUne)
      linarith
  -- Step 3: Apply `interLattice_delta_zero` to `δ U := α U - ∑ j, if halfspace K j = U then β j else 0`!
  let δ : Finset (Fin 3 → Bool) → ℝ := fun U =>
    if U.Nonempty then α U - ∑ j : Fin 3, if halfspace K j = U then β j else 0 else 0
  have hδ_supp : ∀ U, δ U ≠ 0 → U.Nonempty ∧ inInterLattice K U := by
    intro U hne
    by_cases hUne : U.Nonempty
    · refine ⟨hUne, ?_⟩
      by_cases hα0 : α U ≠ 0
      · exact hinLat U hα0
      · push Not at hα0
        have hβne : (∑ j : Fin 3, if halfspace K j = U then β j else 0) ≠ 0 := by
          intro hz; apply hne; simp [δ, hUne, hα0, hz]
        have ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβne
        have hEq : halfspace K j = U := by
          by_contra hneq; exact hj (by simp [hneq])
        refine ⟨{j}, Finset.singleton_nonempty j, ?_⟩
        rw [← hEq]; unfold halfspace interHalf
        ext v; simp
    · exfalso; exact hne (by simp [δ, hUne])
  have hδ1 : ∀ u ∈ K, (∑ U : Finset (Fin 3 → Bool), if u ∈ U then δ U else 0) = 0 := by
    intro u huK
    have hL : (∑ U : Finset (Fin 3 → Bool), if u ∈ U then δ U else 0) =
        (∑ U : Finset (Fin 3 → Bool), if u ∈ U then α U else 0) -
        ∑ U : Finset (Fin 3 → Bool), if u ∈ U then (∑ j : Fin 3, if halfspace K j = U then β j else 0) else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro U _
      by_cases huU : u ∈ U
      · have hUne : U.Nonempty := ⟨u, huU⟩
        simp [δ, huU, hUne]
      · simp [huU]
    have hR : (∑ U : Finset (Fin 3 → Bool),
        if u ∈ U then (∑ j : Fin 3, if halfspace K j = U then β j else 0) else 0) =
        ∑ j : Fin 3, if u j = true then β j else 0 := by
      calc (∑ U : Finset (Fin 3 → Bool),
              if u ∈ U then (∑ j : Fin 3, if halfspace K j = U then β j else 0) else 0)
          = ∑ U : Finset (Fin 3 → Bool), ∑ j : Fin 3,
              if u ∈ U ∧ halfspace K j = U then β j else 0 := by
            apply Finset.sum_congr rfl; intro U _
            by_cases huU : u ∈ U
            · simp [huU]
            · simp [huU]
        _ = ∑ j : Fin 3, ∑ U : Finset (Fin 3 → Bool),
              if u ∈ U ∧ halfspace K j = U then β j else 0 := Finset.sum_comm
        _ = ∑ j : Fin 3, if u j = true then β j else 0 := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single (halfspace K j)]
            · simp [halfspace, huK]
            · intro U _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, hbal1 u huK, sub_self]
  have hδ2 : ∀ u ∈ K, ∀ v ∈ K,
      (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then δ U else 0) = 0 := by
    intro u huK v hvK
    have hL : (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then δ U else 0) =
        (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then α U else 0) -
        ∑ U : Finset (Fin 3 → Bool),
          if u ∈ U ∧ v ∈ U then (∑ j : Fin 3, if halfspace K j = U then β j else 0) else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro U _
      by_cases huv : u ∈ U ∧ v ∈ U
      · have hUne : U.Nonempty := ⟨u, huv.1⟩
        simp [δ, huv, hUne]
      · simp [huv]
    have hR : (∑ U : Finset (Fin 3 → Bool),
        if u ∈ U ∧ v ∈ U then (∑ j : Fin 3, if halfspace K j = U then β j else 0) else 0) =
        ∑ j : Fin 3, if u j = true ∧ v j = true then β j else 0 := by
      calc (∑ U : Finset (Fin 3 → Bool),
              if u ∈ U ∧ v ∈ U then (∑ j : Fin 3, if halfspace K j = U then β j else 0) else 0)
          = ∑ U : Finset (Fin 3 → Bool), ∑ j : Fin 3,
              if (u ∈ U ∧ v ∈ U) ∧ halfspace K j = U then β j else 0 := by
            apply Finset.sum_congr rfl; intro U _
            by_cases huv : u ∈ U ∧ v ∈ U <;> simp [huv]
        _ = ∑ j : Fin 3, ∑ U : Finset (Fin 3 → Bool),
              if (u ∈ U ∧ v ∈ U) ∧ halfspace K j = U then β j else 0 := Finset.sum_comm
        _ = ∑ j : Fin 3, if u j = true ∧ v j = true then β j else 0 := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_eq_single (halfspace K j)]
            · simp [halfspace, huK, hvK]
            · intro U _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, hbal2 u huK v hvK, sub_self]
  have hzero := interLattice_delta_zero K hK0 δ hδ_supp hδ1 hδ2
  intro U hUne
  have hz := hzero U
  simp only [δ, hUne, ↓reduceIte] at hz
  linarith

/-- **Superbalanced `R ≤ 3` Rigidity Theorem (from `RealCert`):**
Every canonicalized (purifier-`O`), superbalanced HEI with `R = 3` admitting a `RealCert` is
identically trivial on all nonempty regions `S`. -/
theorem superbalanced_r3_trivial_of_realCert {I : Type} [Fintype I] {p : Nat} {O : Fin p}
    {L : I → Finset (Fin p)} {R : Fin 3 → Finset (Fin p)}
    {a : I → NNReal} {β : Fin 3 → NNReal}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hsb : SuperbalancedNN L R a β)
    (C : RealCert L R a β) :
    ∀ S : Finset (Fin p), S.Nonempty →
      (∑ i : I, if L i = S then a i else 0) = ∑ j : Fin 3, if R j = S then β j else 0 := by
  classical
  -- Active signature of each colour `c` (ignoring `β j = 0` coordinates).
  let sig : Fin p → (Fin 3 → Bool) := fun c j => decide (β j ≠ 0 ∧ c ∈ R j)
  let atom : (Fin 3 → Bool) → Finset (Fin p) := fun v => Finset.univ.filter fun c => sig c = v
  let K : Finset (Fin 3 → Bool) := Finset.univ.filter fun v => v ≠ e000 ∧ (atom v).Nonempty
  have hK0 : e000 ∉ K := by simp [K]
  have hsigO : sig O = e000 := by
    funext j; fin_cases j <;> simp [sig, e000, hOR]
  -- If `sig c1 = sig c2`, then for every `i` with `a i ≠ 0`, `c1 ∈ L i ↔ c2 ∈ L i`.
  have hsame_sig : ∀ c1 c2 : Fin p, sig c1 = sig c2 → ∀ i : I, a i ≠ 0 → (c1 ∈ L i ↔ c2 ∈ L i) := by
    intro c1 c2 hsig i hai
    have hdR : distance β (pin R c1) (pin R c2) = 0 := by
      unfold distance
      apply Finset.sum_eq_zero; intro j _
      by_cases hβj : β j = 0
      · simp [hβj]
      · have h := congrFun hsig j
        simp only [sig, hβj, ne_eq, not_false_eq_true, true_and] at h
        have hiff : (c1 ∈ R j) ↔ (c2 ∈ R j) := by
          simpa [decide_eq_decide] using h
        simp [pin, hiff]
    have hdL : distance a (pin L c1) (pin L c2) = 0 := by rw [hsb c1 c2, hdR]
    unfold distance at hdL
    have hterm := (Finset.sum_eq_zero_iff.mp hdL) i (Finset.mem_univ i)
    by_contra hdiff
    have hne : pin L c1 i ≠ pin L c2 i := by
      simp only [pin, ne_eq, decide_eq_decide]; exact hdiff
    simp [hne, hai] at hterm
  -- Reconstruction map `lift U := ⋃_{v ∈ U} atom v` for `U ⊆ K`.
  let lift : Finset (Fin 3 → Bool) → Finset (Fin p) := fun U =>
    Finset.univ.filter fun c => sig c ∈ U
  have hlift_inj : ∀ U1 U2 : Finset (Fin 3 → Bool), U1 ⊆ K → U2 ⊆ K → lift U1 = lift U2 → U1 = U2 := by
    intro U1 U2 h1 h2 heq
    ext v
    constructor <;> intro hv
    · have hvK := h1 hv
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hvK).2.2
      have hsigc : sig c = v := (Finset.mem_filter.mp hc).2
      have hc1 : c ∈ lift U1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsigc.symm ▸ hv⟩
      rw [heq] at hc1
      exact hsigc ▸ (Finset.mem_filter.mp hc1).2
    · have hvK := h2 hv
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hvK).2.2
      have hsigc : sig c = v := (Finset.mem_filter.mp hc).2
      have hc2 : c ∈ lift U2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsigc.symm ▸ hv⟩
      rw [← heq] at hc2
      exact hsigc ▸ (Finset.mem_filter.mp hc2).2
  -- Every active `L i` (`a i ≠ 0`) equals `lift (U_of_L i)` for `U_of_L i := K.filter (fun v => ∃ c ∈ atom v, c ∈ L i)`.
  have hL_is_lift : ∀ i : I, a i ≠ 0 →
      ∃ U : Finset (Fin 3 → Bool), U ⊆ K ∧ L i = lift U := by
    intro i hai
    let U : Finset (Fin 3 → Bool) := K.filter fun v => ∃ c, sig c = v ∧ c ∈ L i
    refine ⟨U, Finset.filter_subset _ _, ?_⟩
    ext c
    simp only [lift, Finset.mem_filter, Finset.mem_univ, true_and, U, K]
    constructor
    · intro hcL
      have hne0 : sig c ≠ e000 := by
        intro h0
        have := (hsame_sig c O (h0.trans hsigO.symm) i hai).mp hcL
        exact hOL i this
      exact ⟨⟨hne0, ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩, ⟨c, rfl, hcL⟩⟩
    · intro ⟨_, ⟨c', hsig', hc'L⟩⟩
      exact (hsame_sig c' c hsig' i hai).mp hc'L
  -- Every active `R j` (`β j ≠ 0`) equals `lift (halfspace K j)`.
  have hR_is_lift : ∀ j : Fin 3, β j ≠ 0 → R j = lift (halfspace K j) := by
    intro j hβj
    ext c
    simp only [lift, halfspace, K, atom, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcR
      have hjtrue : sig c j = true := decide_eq_true ⟨hβj, hcR⟩
      have hne0 : sig c ≠ e000 := by
        intro h0; have := congrFun h0 j; rw [hjtrue] at this; fin_cases j <;> simp [e000] at this
      exact ⟨⟨hne0, ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩, hjtrue⟩
    · intro ⟨_, hjtrue⟩
      exact (of_decide_eq_true hjtrue).2
  -- Define atom-level weights `α U := ∑_{i : L i = lift U} (a i : ℝ)` for `U ⊆ K, U ≠ ∅`.
  let α : Finset (Fin 3 → Bool) → ℝ := fun U =>
    if U.Nonempty ∧ U ⊆ K then ∑ i : I, if L i = lift U then (a i : ℝ) else 0 else 0
  let βr : Fin 3 → ℝ := fun j => (β j : ℝ)
  have hbalNN := superbalancedNN_imp_balancedNN hOL hOR hsb
  have hα_nn : ∀ U, 0 ≤ α U := by
    intro U; simp only [α]; split_ifs
    · exact Finset.sum_nonneg fun i _ => by split_ifs; exact (a i).coe_nonneg; exact le_rfl
    · exact le_rfl
  -- Halfspace inclusion support from `balanced_inclusion_capacity_real`!
  have hα_supp : ∀ U, α U ≠ 0 → U.Nonempty ∧ U ⊆ K ∧ ∃ j : Fin 3, U ⊆ halfspace K j := by
    intro U hne
    have hcond : U.Nonempty ∧ U ⊆ K := by
      by_contra hc; exact hne (by simp [α, hc])
    refine ⟨hcond.1, hcond.2, ?_⟩
    have hS_ne : (lift U).Nonempty := by
      obtain ⟨v, hvU⟩ := hcond.1
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp (hcond.2 hvU)).2.2
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.symm ▸ hvU⟩⟩
    have hcap := balanced_inclusion_capacity_real hOL hOR hbalNN C hS_ne
    have hpos : 0 < α U := lt_of_le_of_ne (hα_nn U) (Ne.symm hne)
    have hle_cap : α U ≤ ∑ i : I, if lift U ⊆ L i then (a i : ℝ) else 0 := by
      simp only [α, hcond, and_self, ↓reduceIte]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (by rw [h1]) h2
      · exact (a i).coe_nonneg
      · exact le_rfl
    have hRpos : 0 < ∑ j : Fin 3, if lift U ⊆ R j then (β j : ℝ) else 0 := by linarith
    have ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hRpos)
    have hβj : β j ≠ 0 := by
      intro hz; apply hj; split_ifs <;> simp [hz]
    have hsubR : lift U ⊆ R j := by
      by_contra hns; exact hj (by simp [hns])
    refine ⟨j, ?_⟩
    intro v hvU
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp (hcond.2 hvU)).2.2
    have hsigc : sig c = v := (Finset.mem_filter.mp hc).2
    have hcR : c ∈ R j := hsubR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsigc.symm ▸ hvU⟩)
    exact Finset.mem_filter.mpr ⟨hcond.2 hvU, hsigc ▸ decide_eq_true ⟨hβj, hcR⟩⟩
  -- Helper: evaluate `∑_{U : u ∈ U} α U` = `∑_{i : rep ∈ L i} a i` for any `u ∈ K` and `rep ∈ atom u`.
  have hsum1 : ∀ (u : Fin 3 → Bool) (hu : u ∈ K) (c : Fin p) (hc : sig c = u),
      (∑ U : Finset (Fin 3 → Bool), if u ∈ U then α U else 0) =
      ∑ i : I, if c ∈ L i then (a i : ℝ) else 0 := by
    intro u hu c hc
    calc (∑ U : Finset (Fin 3 → Bool), if u ∈ U then α U else 0)
        = ∑ U : Finset (Fin 3 → Bool), ∑ i : I,
            if (u ∈ U ∧ U ⊆ K) ∧ L i = lift U then (a i : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro U _
          by_cases huU : u ∈ U
          · have hUne : U.Nonempty := ⟨u, huU⟩
            by_cases hUK : U ⊆ K <;> simp [α, huU, hUne, hUK]
          · simp [huU]
      _ = ∑ i : I, ∑ U : Finset (Fin 3 → Bool),
            if (u ∈ U ∧ U ⊆ K) ∧ L i = lift U then (a i : ℝ) else 0 := Finset.sum_comm
      _ = ∑ i : I, if c ∈ L i then (a i : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hai : a i = 0
          · simp [hai]
          · obtain ⟨Ui, hUiK, hLi⟩ := hL_is_lift i hai
            rw [Finset.sum_eq_single Ui]
            · have hiff : u ∈ Ui ↔ c ∈ L i := by
                rw [hLi]; dsimp only [lift]; rw [Finset.mem_filter]; simp [hc]
              simp [hUiK, hLi, hiff]
            · intro U _ hUne
              split_ifs with hcond
              · exfalso
                exact hUne (hlift_inj U Ui hcond.1.2 hUiK (hcond.2.symm.trans hLi))
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
  have hsum2 : ∀ (u v : Fin 3 → Bool) (hu : u ∈ K) (hv : v ∈ K) (c1 c2 : Fin p)
      (hc1 : sig c1 = u) (hc2 : sig c2 = v),
      (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then α U else 0) =
      ∑ i : I, if c1 ∈ L i ∧ c2 ∈ L i then (a i : ℝ) else 0 := by
    intro u v hu hv c1 c2 hc1 hc2
    calc (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then α U else 0)
        = ∑ U : Finset (Fin 3 → Bool), ∑ i : I,
            if ((u ∈ U ∧ v ∈ U) ∧ U ⊆ K) ∧ L i = lift U then (a i : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro U _
          by_cases huv : u ∈ U ∧ v ∈ U
          · have hUne : U.Nonempty := ⟨u, huv.1⟩
            by_cases hUK : U ⊆ K <;> simp [α, huv, hUne, hUK]
          · simp [huv]
      _ = ∑ i : I, ∑ U : Finset (Fin 3 → Bool),
            if ((u ∈ U ∧ v ∈ U) ∧ U ⊆ K) ∧ L i = lift U then (a i : ℝ) else 0 := Finset.sum_comm
      _ = ∑ i : I, if c1 ∈ L i ∧ c2 ∈ L i then (a i : ℝ) else 0 := by
          apply Finset.sum_congr rfl; intro i _
          by_cases hai : a i = 0
          · simp [hai]
          · obtain ⟨Ui, hUiK, hLi⟩ := hL_is_lift i hai
            rw [Finset.sum_eq_single Ui]
            · have hiff1 : u ∈ Ui ↔ c1 ∈ L i := by rw [hLi]; dsimp only [lift]; rw [Finset.mem_filter]; simp [hc1]
              have hiff2 : v ∈ Ui ↔ c2 ∈ L i := by rw [hLi]; dsimp only [lift]; rw [Finset.mem_filter]; simp [hc2]
              simp [hUiK, hLi, hiff1, hiff2]
            · intro U _ hUne
              split_ifs with hcond
              · exfalso
                exact hUne (hlift_inj U Ui hcond.1.2 hUiK (hcond.2.symm.trans hLi))
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
  -- Verify `hbal1` and `hbal2` on `K`.
  have hbal1 : ∀ u ∈ K, (∑ U : Finset (Fin 3 → Bool), if u ∈ U then α U else 0) =
      ∑ j : Fin 3, if u j = true then βr j else 0 := by
    intro u hu
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hu).2.2
    have hsigc : sig c = u := (Finset.mem_filter.mp hc).2
    rw [hsum1 u hu c hsigc]
    have hbc := congrArg (fun r : NNReal => (r : ℝ)) (hbalNN c)
    simp only [NNReal.coe_sum] at hbc
    have hLcast : (∑ i : I, if c ∈ L i then (a i : ℝ) else 0) =
        ∑ i : I, ((if c ∈ L i then a i else 0 : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    rw [hLcast, hbc]
    apply Finset.sum_congr rfl; intro j _
    by_cases hβj : β j = 0
    · simp [βr, hβj]
    · have hiff : u j = true ↔ c ∈ R j := by
        rw [← hsigc]; simp [sig, hβj]
      by_cases hcr : c ∈ R j <;> simp [βr, hiff, hcr]
  have hbal2 : ∀ u ∈ K, ∀ v ∈ K,
      (∑ U : Finset (Fin 3 → Bool), if u ∈ U ∧ v ∈ U then α U else 0) =
      ∑ j : Fin 3, if u j = true ∧ v j = true then βr j else 0 := by
    intro u hu v hv
    obtain ⟨c1, hc1⟩ := (Finset.mem_filter.mp hu).2.2
    obtain ⟨c2, hc2⟩ := (Finset.mem_filter.mp hv).2.2
    have hsig1 : sig c1 = u := (Finset.mem_filter.mp hc1).2
    have hsig2 : sig c2 = v := (Finset.mem_filter.mp hc2).2
    rw [hsum2 u v hu hv c1 c2 hsig1 hsig2]
    -- Use `2 * overlap = bal(c1) + bal(c2) - dist(c1, c2)` on both LHS and RHS!
    have h1 := congrArg (fun r : NNReal => (r : ℝ)) (hbalNN c1)
    have h2 := congrArg (fun r : NNReal => (r : ℝ)) (hbalNN c2)
    have hd := congrArg (fun r : NNReal => (r : ℝ)) (hsb c1 c2)
    simp only [distance, NNReal.coe_sum] at h1 h2 hd
    have hL2 : 2 * (∑ i : I, if c1 ∈ L i ∧ c2 ∈ L i then (a i : ℝ) else 0) =
        (∑ i : I, ((if c1 ∈ L i then a i else 0 : NNReal) : ℝ)) +
        (∑ i : I, ((if c2 ∈ L i then a i else 0 : NNReal) : ℝ)) -
        (∑ i : I, ((if pin L c1 i = pin L c2 i then 0 else a i : NNReal) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases h1i : c1 ∈ L i <;> by_cases h2i : c2 ∈ L i <;> simp [pin, h1i, h2i]; ring
    have hR2 : 2 * (∑ j : Fin 3, if u j = true ∧ v j = true then βr j else 0) =
        (∑ j : Fin 3, ((if c1 ∈ R j then β j else 0 : NNReal) : ℝ)) +
        (∑ j : Fin 3, ((if c2 ∈ R j then β j else 0 : NNReal) : ℝ)) -
        (∑ j : Fin 3, ((if pin R c1 j = pin R c2 j then 0 else β j : NNReal) : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases hβj : β j = 0
      · simp [βr, hβj]
      · have hi1 : u j = true ↔ c1 ∈ R j := by rw [← hsig1]; simp [sig, hβj]
        have hi2 : v j = true ↔ c2 ∈ R j := by rw [← hsig2]; simp [sig, hβj]
        by_cases h1j : c1 ∈ R j <;> by_cases h2j : c2 ∈ R j <;>
          simp [βr, pin, hi1, hi2, h1j, h2j]; ring
    linarith
  have hatom := superbalanced_r3_atom_trivial K hK0 α βr hα_nn hα_supp hbal1 hbal2
  -- Step 4: Lift atom-level equality back to EVERY nonempty `S : Finset (Fin p)`!
  intro S hSne
  -- Coerce to `ℝ` and apply `NNReal.coe_injective`.
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum]
  have hLcast : (∑ i : I, ((if L i = S then a i else 0 : NNReal) : ℝ)) =
      ∑ i : I, if L i = S then (a i : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  have hRcast : (∑ j : Fin 3, ((if R j = S then β j else 0 : NNReal) : ℝ)) =
      ∑ j : Fin 3, if R j = S then (β j : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hLcast, hRcast]
  by_cases hS_lift : ∃ U : Finset (Fin 3 → Bool), U.Nonempty ∧ U ⊆ K ∧ S = lift U
  · obtain ⟨U, hUne, hUK, hSeq⟩ := hS_lift
    have hEq := hatom U hUne
    simp only [α, hUne, hUK, and_self, ↓reduceIte] at hEq
    rw [hSeq, hEq]
    apply Finset.sum_congr rfl; intro j _
    by_cases hβj : β j = 0
    · simp [βr, hβj]
    · have hRj := hR_is_lift j hβj
      have hiff : halfspace K j = U ↔ R j = lift U := by
        rw [hRj]
        exact ⟨fun h => by rw [h], fun h => hlift_inj _ _ (Finset.filter_subset _ _) hUK h⟩
      simp [βr, hiff]
  · -- Neither any active `L i` nor any active `R j` can equal `S`!
    have hL0 : (∑ i : I, if L i = S then (a i : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases hai : a i = 0
      · simp [hai]
      · split_ifs with hLiS
        · exfalso
          obtain ⟨U, hUK, hLi⟩ := hL_is_lift i hai
          have hUne : U.Nonempty := by
            obtain ⟨c, hcS⟩ := hSne
            rw [← hLiS, hLi] at hcS; dsimp only [lift] at hcS; rw [Finset.mem_filter] at hcS
            exact ⟨sig c, hcS.2⟩
          exact hS_lift ⟨U, hUne, hUK, hLiS.symm.trans hLi⟩
        · rfl
    have hR0 : (∑ j : Fin 3, if R j = S then (β j : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hβj : β j = 0
      · simp [hβj]
      · split_ifs with hRjS
        · exfalso
          have hRj := hR_is_lift j hβj
          have hUne : (halfspace K j).Nonempty := by
            obtain ⟨c, hcS⟩ := hSne
            rw [← hRjS, hRj] at hcS; dsimp only [lift] at hcS; rw [Finset.mem_filter] at hcS
            exact ⟨sig c, hcS.2⟩
          exact hS_lift ⟨halfspace K j, hUne, Finset.filter_subset _ _, hRjS.symm.trans hRj⟩
        · rfl
    rw [hL0, hR0]

/-- **Superbalanced `R ≤ 3` Rigidity Theorem (from `GraphValid`):**
Every canonicalized (purifier-`O`), superbalanced, universally RT-valid HEI with `R ≤ 3` RHS terms
is identically trivial on every nonempty region `S`. -/
theorem superbalanced_r3_trivial {I : Type} [Fintype I] {p : Nat} {O : Fin p}
    {L : I → Finset (Fin p)} {R : Fin 3 → Finset (Fin p)}
    {a : I → NNReal} {β : Fin 3 → NNReal}
    (hOL : ∀ i, O ∉ L i) (hOR : ∀ j, O ∉ R j)
    (hsb : SuperbalancedNN L R a β)
    (hval : GraphValid L R a β) :
    ∀ S : Finset (Fin p), S.Nonempty →
      (∑ i : I, if L i = S then a i else 0) = ∑ j : Fin 3, if R j = S then β j else 0 :=
  let ⟨C⟩ := graph_valid_real L R a β hval
  superbalanced_r3_trivial_of_realCert hOL hOR hsb C

/-! ## Section 4 · Sharpness Controls (`GraphValid` Required & `R = 4` MMI Sharp) -/

/-- Reverse-MMI LHS regions on 4 parties (`0, 1, 2` and purifier `O = 3`): `{0}, {1}, {2}, {0,1,2}`. -/
def revMmiL : Fin 4 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {0, 1, 2}

/-- Reverse-MMI RHS regions on 4 parties (`R = 3`): `{0,1}, {0,2}, {1,2}`. -/
def revMmiR : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 2}

/-- **Sharpness Control 1 (`superbalanced_r3_requires_valid`):**
Reverse-MMI (`R = 3`) is purifier-`O` and `SuperbalancedNN` yet non-trivial, proving `GraphValid`
cannot be dropped from `superbalanced_r3_trivial`. -/
theorem superbalanced_r3_requires_valid :
    (∀ i, (3 : Fin 4) ∉ revMmiL i) ∧
    (∀ j, (3 : Fin 4) ∉ revMmiR j) ∧
    SuperbalancedNN revMmiL revMmiR (fun _ => 1) (fun _ => 1) ∧
    (∑ i : Fin 4, if revMmiL i = ({0} : Finset (Fin 4)) then (1 : NNReal) else 0) ≠
      (∑ j : Fin 3, if revMmiR j = ({0} : Finset (Fin 4)) then (1 : NNReal) else 0) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro c1 c2
    unfold distance
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    fin_cases c1 <;> fin_cases c2 <;> simp [pin, revMmiL, revMmiR]
  · rw [Fin.sum_univ_four, Fin.sum_univ_three]
    have h1 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0} := by decide
    have h2 : ({0, 1} : Finset (Fin 4)) ≠ {0} := by decide
    have h3 : ({0, 2} : Finset (Fin 4)) ≠ {0} := by decide
    have h4 : ({1, 2} : Finset (Fin 4)) ≠ {0} := by decide
    simp [revMmiL, revMmiR, h1, h2, h3, h4]

/-- **Sharpness Control 2 (`superbalanced_r4_nontrivial_mmi`):**
MMI (`R = 4`, `L = revMmiR`, `R = revMmiL`) is purifier-`O`, `SuperbalancedNN`, and universally
`GraphValid`, yet non-trivial, proving `R ≤ 3` is sharp. -/
theorem superbalanced_r4_nontrivial_mmi :
    (∀ i, (3 : Fin 4) ∉ revMmiR i) ∧
    (∀ j, (3 : Fin 4) ∉ revMmiL j) ∧
    SuperbalancedNN revMmiR revMmiL (fun _ => 1) (fun _ => 1) ∧
    GraphValid revMmiR revMmiL (fun _ => 1) (fun _ => 1) ∧
    (∑ i : Fin 3, if revMmiR i = ({0, 1} : Finset (Fin 4)) then (1 : NNReal) else 0) ≠
      (∑ j : Fin 4, if revMmiL j = ({0, 1} : Finset (Fin 4)) then (1 : NNReal) else 0) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro c1 c2
    unfold distance
    rw [Fin.sum_univ_three, Fin.sum_univ_four]
    fin_cases c1 <;> fin_cases c2 <;> simp [pin, revMmiL, revMmiR]
  · intro t b g
    have hm := Emergence.MMI.inequality g {0} {1} {2} (by decide) (by decide) (by decide)
    have h01 : ({0} : Finset (Fin 4)) ∪ {1} = {0, 1} := by decide
    have h12 : ({1} : Finset (Fin 4)) ∪ {2} = {1, 2} := by decide
    have h02 : ({0} : Finset (Fin 4)) ∪ {2} = {0, 2} := by decide
    have h012 : ({0, 1} : Finset (Fin 4)) ∪ {2} = {0, 1, 2} := by decide
    rw [h01, h12, h02, h012] at hm
    have hL : (∑ i : Fin 3, (1 : NNReal) * g.entropy (revMmiR i)) =
        g.entropy {0, 1} + g.entropy {1, 2} + g.entropy {0, 2} := by
      rw [Fin.sum_univ_three]; simp [revMmiR]; ring
    have hR : (∑ j : Fin 4, (1 : NNReal) * g.entropy (revMmiL j)) =
        g.entropy {0} + g.entropy {1} + g.entropy {2} + g.entropy {0, 1, 2} := by
      rw [Fin.sum_univ_four]; simp [revMmiL]
    rw [hL, hR]
    exact hm
  · rw [Fin.sum_univ_three, Fin.sum_univ_four]
    have h1 : ({0, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
    have h2 : ({1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
    have h3 : ({0} : Finset (Fin 4)) ≠ {0, 1} := by decide
    have h4 : ({1} : Finset (Fin 4)) ≠ {0, 1} := by decide
    have h5 : ({2} : Finset (Fin 4)) ≠ {0, 1} := by decide
    have h6 : ({0, 1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
    simp [revMmiL, revMmiR, h1, h2, h3, h4, h5, h6]

end SuperbalancedR3

end Emergence.SuperbalancedR3Rigidity
