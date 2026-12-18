module

public import Emergence.Counts
public import Emergence.ParityLocking
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Chvátal–Flow Exact Cutting-Plane Proof Calculus (`Emergence.ChvatalFlow`)

Machine-checked Lean 4 formalization of Phase XXIX Objective A3 (advancing Rank 6 from
`CHVATAL_FLOW_EXPERIMENTAL_SPEC.md` into a formally verified, Lean-checkable integer
proof system):

1. **Exact Inference Semantics (`LinIneq`, `CGStep`, `ValidCGStep`, `ValidCGDerivation`, `ValidCGRefutation`):**
   Sparse nonnegative rational combinations `∑ (idx, λ) ∈ step.mults` of prior linear integer
   inequalities `⟨a_s, x⟩ ≤ b_s` whose combined LHS is exact integer (`∀ j, ∑ λ_s * a_s j = a' j`)
   and whose RHS is rounded down via exact `⌊∑ λ_s * b_s⌋`.
2. **Soundness of Cutting-Plane Operations & Composition (`cgStep_sound`, `cgDerivation_sound`,
   `cgRefutation_sound`, `cgDerivation_append`, `cgRefutation_of_append`):**
   Every valid CG step preserves satisfaction on `ℤ^n`; every valid CG refutation (`a_final = 0`,
   `b_final ≤ -1`) proves `∀ x : Fin n → ℤ, ¬ SatisfiesAll base x`. Derivations compose cleanly
   via `cgDerivation_append`.
3. **Native Contraction-Map Provenance (`countsCertBase`, `countsCert_satisfies_base`,
   `chvatalFlow_refutes_countsCert`):**
   For ANY native HEI `(L, R, a, b')`, scale `k`, finite domain list `W : List (I → Bool)` inside
   `D`, and finite edge list `E : List (Fin W.length × Fin W.length)`, constructs the explicit
   native linear inequality base `countsCertBase` (box bounds, native pins, `ℓ₁` epigraph, and
   contraction budgets) and proves that ANY valid CG refutation of `countsCertBase` certifies
   `IsEmpty (Counts.Cert L R a b' D k)`.
4. **Checkerboard Lattice Applicability (`checkerboardParityIneqs`, `chvatalFlow_refutes_mod2Balanced_of_checkerboard`):**
   Combines `ParityLocking.exists_cert_iff_exists_checkerboard_cert` with `ChvatalFlow` to prove
   that augmenting `countsCertBase` with exact mod-2 checkerboard parity equations
   `∑_j f(w,j) - 2*q(w) = k * wordWt a w (mod 2)` is lossless for every `Mod2Balanced` HEI
   (`1 ≤ k`, `∃ r0, 1 ≤ b' r0`), so any checkerboard CG refutation rules out ALL unrestricted
   `Counts.Cert L R a b' D k`.
5. **Verified Separation Beyond Affine-Hull Period (`d_aff = 1`) & Positive/Negative Controls:**
   - `cf_pos1_parity_refutes`: Rank-1 odd-cycle / parity cut refutation (`0 ≤ -1`).
   - `cf_pos2_daff1_refutes` & `cf_pos2_real_feasible`: Full-dimensional `d_aff = 1` interval
     polytope `{2y ≤ 1, -3y ≤ -1}` (matching `Q_4` at `k = 1`, where `Spec = ⟨2,3⟩`) is strictly
     real-feasible (`y = 5/12`) yet integer-refuted by a verified rank-1 CG certificate.
   - `cf_pos3_rank2_daff1_refutes` & `cf_pos3_real_feasible`: Genuine **rank-2** CG refutation
     on a 2D full-dimensional diamond (`x+y ∈ [1/2, 3/2]`, `|x-y| ≤ 1/2`) strictly satisfied over
     `ℝ` at `(1/2, 1/2)` (hence `d_aff = 1`, zero implicit equalities!).
   - Corrupted-certificate rejection controls: `cf_neg1a_negative_mult_rejected` (rejects `-1/2`),
     `cf_neg1b_nonint_lhs_rejected` (rejects non-integer LHS `1/2`), and
     `cf_neg2_feasible_cannot_refute` (proves NO valid CG refutation exists for a feasible system). -/

@[expose] public section
namespace Emergence.ChvatalFlow

open Weighted Counts ParityLocking
open scoped BigOperators

/-! ## Section 1 · Exact Linear Integer Inequalities and Chvátal–Gomory Semantics -/

/-- A linear integer inequality `∑ j, a j * x j ≤ b` on `ℤ^n`. -/
structure LinIneq (n : Nat) where
  lhs : Fin n → ℤ
  rhs : ℤ

/-- Satisfaction of a linear integer inequality at `x : Fin n → ℤ`. -/
def LinIneq.Satisfied {n : Nat} (ineq : LinIneq n) (x : Fin n → ℤ) : Prop :=
  (∑ j : Fin n, ineq.lhs j * x j) ≤ ineq.rhs

/-- Satisfaction of every inequality in a list `base`. -/
def SatisfiesAll {n : Nat} (base : List (LinIneq n)) (x : Fin n → ℤ) : Prop :=
  ∀ ineq ∈ base, ineq.Satisfied x

/-- A single Chvátal–Gomory cutting-plane inference step referencing prior rows by index. -/
structure CGStep (n : Nat) where
  mults : List (Nat × ℚ)
  out : LinIneq n

/-- Exact rational LHS combination of `step.mults` over available `rows`. -/
def combLHS {n : Nat} (rows : List (LinIneq n)) (mults : List (Nat × ℚ)) (j : Fin n) : ℚ :=
  (mults.map fun (idx, lam) =>
    match rows[idx]? with
    | some r => lam * (r.lhs j : ℚ)
    | none => 0).sum

/-- Exact rational RHS combination of `step.mults` over available `rows`. -/
def combRHS {n : Nat} (rows : List (LinIneq n)) (mults : List (Nat × ℚ)) : ℚ :=
  (mults.map fun (idx, lam) =>
    match rows[idx]? with
    | some r => lam * (r.rhs : ℚ)
    | none => 0).sum

/-- Validity predicate for a single Chvátal–Gomory step:
1. Every multiplier is nonnegative (`0 ≤ lam`) and references an in-bounds prior row (`idx < rows.length`).
2. The combined rational LHS is exact integer matching `step.out.lhs`.
3. `step.out.rhs` is at least the floor of the combined rational RHS (in particular `⌊combRHS⌋` is valid). -/
def ValidCGStep {n : Nat} (rows : List (LinIneq n)) (step : CGStep n) : Prop :=
  (∀ p ∈ step.mults, p.1 < rows.length ∧ 0 ≤ p.2) ∧
  (∀ j : Fin n, combLHS rows step.mults j = (step.out.lhs j : ℚ)) ∧
  ⌊combRHS rows step.mults⌋ ≤ step.out.rhs

/-- Sequential validity of a Chvátal–Gomory derivation `steps` starting from `base`. -/
def ValidCGDerivation {n : Nat} : List (LinIneq n) → List (CGStep n) → Prop
  | _, [] => True
  | rows, s :: rest => ValidCGStep rows s ∧ ValidCGDerivation (rows ++ [s.out]) rest

/-- Final list of inequalities produced by executing `steps` from `base`. -/
def runDerivation {n : Nat} : List (LinIneq n) → List (CGStep n) → List (LinIneq n)
  | rows, [] => rows
  | rows, s :: rest => runDerivation (rows ++ [s.out]) rest

/-- A Chvátal–Gomory refutation certificate of `base`: a valid derivation whose terminal row
is `0 ≤ b` with `b ≤ -1`. -/
def ValidCGRefutation {n : Nat} (base : List (LinIneq n)) (steps : List (CGStep n)) : Prop :=
  ValidCGDerivation base steps ∧
  ∃ last : LinIneq n,
    (runDerivation base steps).getLast? = some last ∧
    (∀ j : Fin n, last.lhs j = 0) ∧
    last.rhs ≤ -1

/-! ## Section 2 · Soundness & Certificate Composition -/

private lemma comb_eval_eq {n : Nat} (rows : List (LinIneq n)) (mults : List (Nat × ℚ))
    (x : Fin n → ℤ) :
    (∑ j : Fin n, combLHS rows mults j * (x j : ℚ)) =
      (mults.map fun (idx, lam) =>
        match rows[idx]? with
        | some r => lam * ((∑ j : Fin n, r.lhs j * x j : ℤ) : ℚ)
        | none => 0).sum := by
  induction mults with
  | nil => simp [combLHS]
  | cons p ps ih =>
    rcases p with ⟨idx, lam⟩
    simp only [combLHS, List.map_cons, List.sum_cons]
    have hadd :
        (∑ j : Fin n,
          ((match rows[idx]? with | some r => lam * (r.lhs j : ℚ) | none => 0) +
            combLHS rows ps j) * (x j : ℚ)) =
        (∑ j : Fin n,
          (match rows[idx]? with | some r => lam * (r.lhs j : ℚ) | none => 0) * (x j : ℚ)) +
        (∑ j : Fin n, combLHS rows ps j * (x j : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    change (∑ j : Fin n,
          ((match rows[idx]? with | some r => lam * (r.lhs j : ℚ) | none => 0) +
            combLHS rows ps j) * (x j : ℚ)) = _
    rw [hadd, ih]
    congr 1
    cases hr : rows[idx]? with
    | none => simp
    | some r =>
      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring

private lemma comb_eval_le_rhs {n : Nat} (rows : List (LinIneq n)) (mults : List (Nat × ℚ))
    (x : Fin n → ℤ)
    (hsat : SatisfiesAll rows x)
    (hmult : ∀ p ∈ mults, p.1 < rows.length ∧ 0 ≤ p.2) :
    (∑ j : Fin n, combLHS rows mults j * (x j : ℚ)) ≤ combRHS rows mults := by
  rw [comb_eval_eq]
  induction mults with
  | nil => simp [combRHS]
  | cons p ps ih =>
    rcases p with ⟨idx, lam⟩
    have hp := hmult (idx, lam) (List.mem_cons_self)
    have hps : ∀ q ∈ ps, q.1 < rows.length ∧ 0 ≤ q.2 :=
      fun q hq => hmult q (List.mem_cons_of_mem _ hq)
    simp only [combRHS, List.map_cons, List.sum_cons]
    have htail := ih hps
    have hhead :
        (match rows[idx]? with
         | some r => lam * ((∑ j : Fin n, r.lhs j * x j : ℤ) : ℚ)
         | none => 0) ≤
        (match rows[idx]? with
         | some r => lam * (r.rhs : ℚ)
         | none => 0) := by
      cases hr : rows[idx]? with
      | none => exact le_refl 0
      | some r =>
        have hmem : r ∈ rows := List.mem_of_getElem? hr
        have hr_sat : (∑ j : Fin n, r.lhs j * x j) ≤ r.rhs := hsat r hmem
        have hr_q : ((∑ j : Fin n, r.lhs j * x j : ℤ) : ℚ) ≤ (r.rhs : ℚ) := by
          exact_mod_cast hr_sat
        exact mul_le_mul_of_nonneg_left hr_q hp.2
    exact add_le_add hhead htail

/-- **Single-Step Chvátal–Gomory Soundness (`cgStep_sound`):**
Every valid CG step derived from satisfied integer inequalities is satisfied at `x : Fin n → ℤ`. -/
theorem cgStep_sound {n : Nat} {rows : List (LinIneq n)} {step : CGStep n}
    (hvalid : ValidCGStep rows step) {x : Fin n → ℤ} (hsat : SatisfiesAll rows x) :
    step.out.Satisfied x := by
  rcases hvalid with ⟨hmult, hlhs, hrhs⟩
  have hle : (∑ j : Fin n, combLHS rows step.mults j * (x j : ℚ)) ≤ combRHS rows step.mults :=
    comb_eval_le_rhs rows step.mults x hsat hmult
  have hcast :
      (((∑ j : Fin n, step.out.lhs j * x j : ℤ) : ℚ)) =
        ∑ j : Fin n, combLHS rows step.mults j * (x j : ℚ) := by
    simp only [Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [hlhs j]
  have hq : (((∑ j : Fin n, step.out.lhs j * x j : ℤ) : ℚ)) ≤ combRHS rows step.mults := by
    rw [hcast]; exact hle
  have hfl : (∑ j : Fin n, step.out.lhs j * x j) ≤ ⌊combRHS rows step.mults⌋ :=
    Int.le_floor.mpr hq
  exact le_trans hfl hrhs

/-- **Derivation Soundness (`cgDerivation_sound`):**
Every inequality in `runDerivation base steps` is satisfied at every integer solution of `base`. -/
theorem cgDerivation_sound {n : Nat} {base : List (LinIneq n)} {steps : List (CGStep n)}
    (hvalid : ValidCGDerivation base steps) {x : Fin n → ℤ} (hsat : SatisfiesAll base x) :
    SatisfiesAll (runDerivation base steps) x := by
  induction steps generalizing base with
  | nil => simpa [runDerivation] using hsat
  | cons s rest ih =>
    rcases hvalid with ⟨hs, hrest⟩
    have hout : s.out.Satisfied x := cgStep_sound hs hsat
    have hsat' : SatisfiesAll (base ++ [s.out]) x := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hsat r h1
      · simp only [List.mem_singleton] at h2; rw [h2]; exact hout
    exact ih hrest hsat'

/-- **Chvátal–Gomory Refutation Soundness (`cgRefutation_sound`):**
A valid CG refutation proves there is NO integer point `x : Fin n → ℤ` satisfying `base`. -/
theorem cgRefutation_sound {n : Nat} {base : List (LinIneq n)} {steps : List (CGStep n)}
    (href : ValidCGRefutation base steps) :
    ∀ x : Fin n → ℤ, ¬ SatisfiesAll base x := by
  rcases href with ⟨hvalid, last, hlast, hzero, hneg⟩
  intro x hsat
  have hall := cgDerivation_sound hvalid hsat
  have hmem : last ∈ runDerivation base steps := List.mem_of_getLast? hlast
  have hlast_sat : (∑ j : Fin n, last.lhs j * x j) ≤ last.rhs := hall last hmem
  have hsum0 : (∑ j : Fin n, last.lhs j * x j) = 0 := by
    apply Finset.sum_eq_zero; intro j _; rw [hzero j, zero_mul]
  omega

/-- **Certificate Composition (`runDerivation_append`, `cgDerivation_append`):**
Sequential derivations compose directly by list concatenation. -/
theorem runDerivation_append {n : Nat} (base : List (LinIneq n))
    (s1 s2 : List (CGStep n)) :
    runDerivation base (s1 ++ s2) = runDerivation (runDerivation base s1) s2 := by
  induction s1 generalizing base with
  | nil => rfl
  | cons s rest ih => simpa [runDerivation] using ih (base ++ [s.out])

theorem cgDerivation_append {n : Nat} {base : List (LinIneq n)} {s1 s2 : List (CGStep n)}
    (h1 : ValidCGDerivation base s1)
    (h2 : ValidCGDerivation (runDerivation base s1) s2) :
    ValidCGDerivation base (s1 ++ s2) := by
  induction s1 generalizing base with
  | nil => simpa [runDerivation] using h2
  | cons s rest ih =>
    rcases h1 with ⟨hs, hrest⟩
    exact ⟨hs, ih hrest h2⟩

theorem cgRefutation_of_append {n : Nat} {base : List (LinIneq n)} {s1 s2 : List (CGStep n)}
    (h1 : ValidCGDerivation base s1)
    (h2 : ValidCGRefutation (runDerivation base s1) s2) :
    ValidCGRefutation base (s1 ++ s2) := by
  rcases h2 with ⟨hv2, last, hlast, hz, hneg⟩
  refine ⟨cgDerivation_append h1 hv2, last, ?_, hz, hneg⟩
  rw [runDerivation_append]; exact hlast

/-! ## Section 3 · Native `Counts.Cert` Provenance & Checkerboard Lattice Bridge -/

section NativeContraction

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

/-- Basis vector `e_v` on `Fin n`. -/
def unitVec (n : Nat) (v : Fin n) (c : ℤ) : Fin n → ℤ :=
  fun j => if j = v then c else 0

/-- Two-term sparse vector `c₁ e_{v₁} + c₂ e_{v₂}` on `Fin n`. -/
def pairVec (n : Nat) (v1 v2 : Fin n) (c1 c2 : ℤ) : Fin n → ℤ :=
  fun j => (if j = v1 then c1 else 0) + (if j = v2 then c2 else 0)

/-- Three-term sparse vector `c₁ e_{v₁} + c₂ e_{v₂} + c₃ e_{v₃}` on `Fin n`. -/
def tripleVec (n : Nat) (v1 v2 v3 : Fin n) (c1 c2 c3 : ℤ) : Fin n → ℤ :=
  fun j => (if j = v1 then c1 else 0) + (if j = v2 then c2 else 0) + (if j = v3 then c3 else 0)

private lemma sum_unitVec {n : Nat} (v : Fin n) (c : ℤ) (x : Fin n → ℤ) :
    (∑ j : Fin n, unitVec n v c j * x j) = c * x v := by
  unfold unitVec
  rw [Finset.sum_eq_single v]
  · simp
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ v) h

private lemma sum_tripleVec {n : Nat} (v1 v2 v3 : Fin n) (c1 c2 c3 : ℤ) (x : Fin n → ℤ) :
    (∑ j : Fin n, tripleVec n v1 v2 v3 c1 c2 c3 j * x j) =
      c1 * x v1 + c2 * x v2 + c3 * x v3 := by
  unfold tripleVec
  have hsplit : ∀ j : Fin n,
      ((if j = v1 then c1 else 0) + (if j = v2 then c2 else 0) + (if j = v3 then c3 else 0)) * x j =
      (if j = v1 then c1 * x j else 0) + (if j = v2 then c2 * x j else 0) + (if j = v3 then c3 * x j else 0) := by
    intro j; split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Total variable count for the native `Counts.Cert` integer linear system on `nw` words,
`nr` RHS coordinates (`J = Fin nr`), and `ne` ordered edges:
- `0 .. nw*nr - 1`: `f(w, r)`
- `nw*nr .. (nw+ne)*nr - 1`: `z(e, r)` (`ℓ₁` epigraph variables). -/
abbrev nativeDim (nw nr ne : Nat) : Nat := (nw + ne) * nr

/-- Index of `f(w, r)` inside `Fin (nativeDim nw nr ne)`. -/
def fVar {nw nr ne : Nat} (w : Fin nw) (r : Fin nr) : Fin (nativeDim nw nr ne) :=
  ⟨w.val * nr + r.val, by
    have hw := w.isLt; have hr := r.isLt
    have : (w.val + 1) * nr ≤ (nw + ne) * nr := Nat.mul_le_mul_right nr (by omega)
    nlinarith⟩

/-- Index of `z(e, r)` inside `Fin (nativeDim nw nr ne)`. -/
def zVar {nw nr ne : Nat} (e : Fin ne) (r : Fin nr) : Fin (nativeDim nw nr ne) :=
  ⟨(nw + e.val) * nr + r.val, by
    have he := e.isLt; have hr := r.isLt
    have : (nw + e.val + 1) * nr ≤ (nw + ne) * nr := Nat.mul_le_mul_right nr (by omega)
    nlinarith⟩

/-- Evaluation vector `x_C : Fin (nativeDim nw nr ne) → ℤ` induced by a native `Counts.Cert` `C`
on word list `W : Fin nw → (I → Bool)` and edge list `E : Fin ne → Fin nw × Fin nw`. -/
def certToIntVec {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (C : Cert L R a b' D k) : Fin (nativeDim nw nr ne) → ℤ :=
  fun idx =>
    have hnr : 0 < nr := Nat.pos_of_ne_zero fun h0 => by
      have hlt : idx.val < (nw + ne) * nr := idx.isLt
      have hm : (nw + ne) * nr = 0 := by rw [h0, Nat.mul_zero]
      omega
    if h : idx.val < nw * nr then
      let w : Fin nw := ⟨idx.val / nr, (Nat.div_lt_iff_lt_mul hnr).mpr h⟩
      let r : Fin nr := ⟨idx.val % nr, Nat.mod_lt _ hnr⟩
      (C.value (W w) r : ℤ)
    else
      let eIdx := (idx.val - nw * nr) / nr
      have he : eIdx < ne := by
        have hlt := idx.isLt
        have hmul : nativeDim nw nr ne = nw * nr + ne * nr := Nat.add_mul nw ne nr
        have hsub : idx.val - nw * nr < ne * nr := by omega
        exact (Nat.div_lt_iff_lt_mul hnr).mpr hsub
      let r : Fin nr := ⟨(idx.val - nw * nr) % nr, Nat.mod_lt _ hnr⟩
      let ep := E ⟨eIdx, he⟩
      |(C.value (W ep.1) r : ℤ) - (C.value (W ep.2) r : ℤ)|

private lemma certToIntVec_fVar {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (C : Cert L R a b' D k) (w : Fin nw) (r : Fin nr) :
    certToIntVec W E C (fVar w r) = (C.value (W w) r : ℤ) := by
  have hlt : w.val * nr + r.val < nw * nr := by
    have hw := w.isLt; have hr := r.isLt
    have : (w.val + 1) * nr ≤ nw * nr := Nat.mul_le_mul_right nr hw
    nlinarith
  have hnr : 0 < nr := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
  unfold certToIntVec fVar
  simp only [hlt, ↓reduceDIte]
  have hdiv : (w.val * nr + r.val) / nr = w.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnr, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : (w.val * nr + r.val) % nr = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hw_eq : (⟨(w.val * nr + r.val) / nr, (Nat.div_lt_iff_lt_mul hnr).mpr hlt⟩ : Fin nw) = w :=
    Fin.ext hdiv
  have hr_eq : (⟨(w.val * nr + r.val) % nr, Nat.mod_lt _ hnr⟩ : Fin nr) = r :=
    Fin.ext hmod
  rw [hw_eq, hr_eq]

private lemma certToIntVec_zVar {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (C : Cert L R a b' D k) (e : Fin ne) (r : Fin nr) :
    certToIntVec W E C (zVar e r) = |(C.value (W (E e).1) r : ℤ) - (C.value (W (E e).2) r : ℤ)| := by
  have hge : ¬ ((nw + e.val) * nr + r.val < nw * nr) := by
    rw [Nat.add_mul]; omega
  have hnr : 0 < nr := Nat.pos_of_ne_zero (by intro h0; have := r.isLt; omega)
  unfold certToIntVec zVar
  simp only [hge, ↓reduceDIte]
  have hsub : (nw + e.val) * nr + r.val - nw * nr = e.val * nr + r.val := by
    rw [Nat.add_mul]; omega
  have hdiv : ((nw + e.val) * nr + r.val - nw * nr) / nr = e.val := by
    rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hnr, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  have hmod : ((nw + e.val) * nr + r.val - nw * nr) % nr = r.val := by
    rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have h1 : ∀ (h_e : ((nw + e.val) * nr + r.val - nw * nr) / nr < ne)
      (h_r : ((nw + e.val) * nr + r.val - nw * nr) % nr < nr),
      |(C.value (W (E ⟨((nw + e.val) * nr + r.val - nw * nr) / nr, h_e⟩).1)
          ⟨((nw + e.val) * nr + r.val - nw * nr) % nr, h_r⟩ : ℤ) -
       (C.value (W (E ⟨((nw + e.val) * nr + r.val - nw * nr) / nr, h_e⟩).2)
          ⟨((nw + e.val) * nr + r.val - nw * nr) % nr, h_r⟩ : ℤ)| =
      |(C.value (W (E e).1) r : ℤ) - (C.value (W (E e).2) r : ℤ)| := by
    intro h_e h_r
    have he_eq : (⟨((nw + e.val) * nr + r.val - nw * nr) / nr, h_e⟩ : Fin ne) = e := Fin.ext hdiv
    have hr_eq : (⟨((nw + e.val) * nr + r.val - nw * nr) % nr, h_r⟩ : Fin nr) = r := Fin.ext hmod
    rw [he_eq, hr_eq]
  exact h1 _ _

/-- Explicit native base inequality system `ℬ₀` for a `Counts.Cert` on finite word set `W`
and edge list `E`, with native boundary pins at indices `pinIdx : List (Fin p × Fin nw)`
witnessing `W w = pin L c`. -/
def countsCertBase {nw nr ne : Nat}
    (R : Fin nr → Finset (Fin p))
    (a : I → Nat) (b' : Fin nr → Nat) (k : Nat)
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (pinIdx : List (Fin p × Fin nw)) : List (LinIneq (nativeDim nw nr ne)) :=
  let N := nativeDim nw nr ne
  -- 1. Box bounds: -f(w,r) ≤ 0 and f(w,r) ≤ k * b' r
  let boxRows : List (LinIneq N) :=
    (List.finRange nw).flatMap fun w =>
      (List.finRange nr).flatMap fun r =>
        [ ⟨unitVec N (fVar w r) (-1), 0⟩,
          ⟨unitVec N (fVar w r) 1, (k * b' r : ℤ)⟩ ]
  -- 2. Native boundary pins: f(w, r) ≤ v_{c,r} and -f(w, r) ≤ -v_{c,r}
  let pinRows : List (LinIneq N) :=
    pinIdx.flatMap fun (c, w) =>
      (List.finRange nr).flatMap fun r =>
        let v : ℤ := if pin R c r then (k * b' r : ℤ) else 0
        [ ⟨unitVec N (fVar w r) 1, v⟩,
          ⟨unitVec N (fVar w r) (-1), -v⟩ ]
  -- 3. ℓ₁ epigraph: ±(f(u,r) - f(v,r)) - z(e,r) ≤ 0
  let epiRows : List (LinIneq N) :=
    (List.finRange ne).flatMap fun e =>
      (List.finRange nr).flatMap fun r =>
        let u := (E e).1; let v := (E e).2
        [ ⟨tripleVec N (fVar u r) (fVar v r) (zVar e r) 1 (-1) (-1), 0⟩,
          ⟨tripleVec N (fVar u r) (fVar v r) (zVar e r) (-1) 1 (-1), 0⟩ ]
  -- 4. Contraction budget: ∑_r z(e, r) ≤ k * d_a(W u, W v)
  let capRows : List (LinIneq N) :=
    (List.finRange ne).map fun e =>
      let u := (E e).1; let v := (E e).2
      ⟨fun idx => if ∃ r : Fin nr, zVar e r = idx then 1 else 0,
       (k * distance a (W u) (W v) : ℤ)⟩
  boxRows ++ pinRows ++ epiRows ++ capRows

private lemma zVar_inj {nw nr ne : Nat} (e : Fin ne) {r1 r2 : Fin nr}
    (h : zVar (nw := nw) e r1 = zVar (nw := nw) e r2) : r1 = r2 := by
  have hv : (nw + e.val) * nr + r1.val = (nw + e.val) * nr + r2.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- Every native `Counts.Cert` satisfies every inequality in `countsCertBase`. -/
theorem countsCert_satisfies_base {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (pinIdx : List (Fin p × Fin nw))
    (hW : ∀ w : Fin nw, D (W w))
    (hPins : ∀ cw ∈ pinIdx, W cw.2 = pin L cw.1)
    (C : Cert L R a b' D k) :
    SatisfiesAll (countsCertBase R a b' k W E pinIdx) (certToIntVec W E C) := by
  intro ineq hineq
  unfold countsCertBase at hineq
  simp only [List.mem_append] at hineq
  rcases hineq with ((hbox | hpin) | hepi) | hcap
  · -- Box bounds
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hbox
    rcases hbox with ⟨w, r, rfl | rfl⟩
    · unfold LinIneq.Satisfied; dsimp only
      rw [sum_unitVec, certToIntVec_fVar]; omega
    · unfold LinIneq.Satisfied; dsimp only
      rw [sum_unitVec, certToIntVec_fVar]
      have hb := C.bound (W w) (hW w) r
      omega
  · -- Pin bounds
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hpin
    rcases hpin with ⟨⟨c, w⟩, hcw, r, rfl | rfl⟩
    · unfold LinIneq.Satisfied; dsimp only
      rw [sum_unitVec, certToIntVec_fVar, hPins (c, w) hcw, C.boundary]
      split_ifs <;> omega
    · unfold LinIneq.Satisfied; dsimp only
      rw [sum_unitVec, certToIntVec_fVar, hPins (c, w) hcw, C.boundary]
      split_ifs <;> omega
  · -- ℓ₁ epigraph
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hepi
    rcases hepi with ⟨e, r, rfl | rfl⟩
    · unfold LinIneq.Satisfied; dsimp only
      rw [sum_tripleVec, certToIntVec_fVar, certToIntVec_fVar, certToIntVec_zVar]
      have := le_abs_self ((C.value (W (E e).1) r : ℤ) - (C.value (W (E e).2) r : ℤ))
      omega
    · unfold LinIneq.Satisfied; dsimp only
      rw [sum_tripleVec, certToIntVec_fVar, certToIntVec_fVar, certToIntVec_zVar]
      have := neg_le_abs ((C.value (W (E e).1) r : ℤ) - (C.value (W (E e).2) r : ℤ))
      omega
  · -- Contraction budget
    simp only [List.mem_map, List.mem_finRange, true_and] at hcap
    rcases hcap with ⟨e, rfl⟩
    unfold LinIneq.Satisfied; dsimp only
    have hsum_eq :
        (∑ idx : Fin (nativeDim nw nr ne),
          (if ∃ r : Fin nr, zVar e r = idx then (1 : ℤ) else 0) * certToIntVec W E C idx) =
        ∑ r : Fin nr, |(C.value (W (E e).1) r : ℤ) - (C.value (W (E e).2) r : ℤ)| := by
      have h1 :
          (∑ idx : Fin (nativeDim nw nr ne),
            (if ∃ r : Fin nr, zVar e r = idx then (1 : ℤ) else 0) * certToIntVec W E C idx) =
          ∑ idx ∈ Finset.univ.image (zVar (nw := nw) e), certToIntVec W E C idx := by
        have hmul : ∀ idx : Fin (nativeDim nw nr ne),
            (if ∃ r : Fin nr, zVar e r = idx then (1 : ℤ) else 0) * certToIntVec W E C idx =
            if ∃ r : Fin nr, zVar e r = idx then certToIntVec W E C idx else 0 := by
          intro idx; split_ifs <;> ring
        simp_rw [hmul]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt : (Finset.univ.filter fun idx : Fin (nativeDim nw nr ne) => ∃ r : Fin nr, zVar e r = idx) =
            Finset.univ.image (zVar (nw := nw) e) := by
          ext idx; simp
        rw [hfilt]
      rw [h1, Finset.sum_image (fun r1 _ r2 _ h => zVar_inj e h)]
      apply Finset.sum_congr rfl; intro r _
      exact certToIntVec_zVar W E C e r
    rw [hsum_eq]
    have hcon := C.contracts (W (E e).1) (hW (E e).1) (W (E e).2) (hW (E e).2)
    have hnat_int :
        (∑ r : Fin nr, |(C.value (W (E e).1) r : ℤ) - (C.value (W (E e).2) r : ℤ)|) =
          (l1 (C.value (W (E e).1)) (C.value (W (E e).2)) : ℤ) := by
      unfold l1; rw [Nat.cast_sum]
      apply Finset.sum_congr rfl; intro r _
      unfold Nat.dist
      by_cases hle : C.value (W (E e).2) r ≤ C.value (W (E e).1) r
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    rw [hnat_int]
    exact_mod_cast hcon

/-- **Main Native Chvátal–Flow Soundness Theorem (`chvatalFlow_refutes_countsCert`):**
Any valid CG refutation of `countsCertBase` certifies that NO native `Counts.Cert L R a b' D k`
exists (unrestricted scale-`k` infeasibility!). -/
theorem chvatalFlow_refutes_countsCert {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (pinIdx : List (Fin p × Fin nw))
    (hW : ∀ w : Fin nw, D (W w))
    (hPins : ∀ cw ∈ pinIdx, W cw.2 = pin L cw.1)
    {steps : List (CGStep (nativeDim nw nr ne))}
    (href : ValidCGRefutation (countsCertBase R a b' k W E pinIdx) steps) :
    IsEmpty (Cert L R a b' D k) := by
  refine ⟨fun C => ?_⟩
  exact cgRefutation_sound href (certToIntVec W E C) (countsCert_satisfies_base W E pinIdx hW hPins C)

/-- Variable count for checkerboard-augmented native system: adds `nw` integer parity-quotient
variables `q(w) ∈ ℤ` encoding `∑_r f(w, r) + k * wordWt a (W w) = 2 * q(w)`. -/
abbrev checkerboardDim (nw nr ne : Nat) : Nat := nativeDim nw nr ne + nw

/-- Lift an inequality from `nativeDim` into `checkerboardDim` by padding zero coefficients on `q`. -/
def liftIneq {nw nr ne : Nat} (ineq : LinIneq (nativeDim nw nr ne)) :
    LinIneq (checkerboardDim nw nr ne) where
  lhs idx := if h : idx.val < nativeDim nw nr ne then ineq.lhs ⟨idx.val, h⟩ else 0
  rhs := ineq.rhs

/-- Exact checkerboard parity equations `∑_r f(w, r) - 2*q(w) = -(k * wordWt a (W w))` (both `≤` and `≥`). -/
def checkerboardParityRows {nw nr ne : Nat}
    (a : I → Nat) (k : Nat) (W : Fin nw → (I → Bool)) :
    List (LinIneq (checkerboardDim nw nr ne)) :=
  let N0 := nativeDim nw nr ne
  let N := checkerboardDim nw nr ne
  (List.finRange nw).flatMap fun w =>
    let qIdx : Fin N := ⟨N0 + w.val, by change nativeDim nw nr ne + w.val < nativeDim nw nr ne + nw; omega⟩
    let rhsVal : ℤ := -((k * wordWt a (W w) : Nat) : ℤ)
    let lhsPos : Fin N → ℤ := fun idx =>
      if idx = qIdx then -2
      else if ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = idx.val then 1
      else 0
    [ ⟨lhsPos, rhsVal⟩, ⟨fun idx => -lhsPos idx, -rhsVal⟩ ]

/-- Checkerboard-augmented base system `ℬ_chk = lift(ℬ₀) ++ checkerboardParityRows`. -/
def checkerboardBase {nw nr ne : Nat}
    (R : Fin nr → Finset (Fin p))
    (a : I → Nat) (b' : Fin nr → Nat) (k : Nat)
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (pinIdx : List (Fin p × Fin nw)) : List (LinIneq (checkerboardDim nw nr ne)) :=
  (countsCertBase R a b' k W E pinIdx).map liftIneq ++ checkerboardParityRows a k W

/-- Augmented integer vector `(f, z, q)` for a parity-locked certificate (`certParity = 0` on `D`). -/
def certToCheckerboardVec {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (C : Cert L R a b' D k) : Fin (checkerboardDim nw nr ne) → ℤ :=
  fun idx =>
    if h : idx.val < nativeDim nw nr ne then
      certToIntVec W E C ⟨idx.val, h⟩
    else
      let w : Fin nw := ⟨idx.val - nativeDim nw nr ne, by have := idx.isLt; unfold checkerboardDim at this; omega⟩
      (((outSum (C.value (W w)) + k * wordWt a (W w)) / 2 : Nat) : ℤ)

private lemma fVar_inj_r {nw nr ne : Nat} (w : Fin nw) {r1 r2 : Fin nr}
    (h : (fVar (nw := nw) (ne := ne) w r1).val = (fVar (nw := nw) (ne := ne) w r2).val) : r1 = r2 := by
  dsimp [fVar] at h; exact Fin.ext (by omega)

/-- **Checkerboard Chvátal–Flow Soundness (`chvatalFlow_refutes_mod2Balanced_of_checkerboard`):**
For ANY `Mod2Balanced` HEI (`1 ≤ k`, `∃ r0, 1 ≤ b' r0`), a valid CG refutation of the
checkerboard-augmented system `checkerboardBase` certifies `IsEmpty (Counts.Cert L R a b' D k)`
for ALL unrestricted certificates (losslessly via `ParityLocking`)! -/
theorem chvatalFlow_refutes_mod2Balanced_of_checkerboard {nw nr ne : Nat}
    {L : I → Finset (Fin p)} {R : Fin nr → Finset (Fin p)}
    {a : I → Nat} {b' : Fin nr → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (W : Fin nw → (I → Bool)) (E : Fin ne → Fin nw × Fin nw)
    (pinIdx : List (Fin p × Fin nw))
    (hW : ∀ w : Fin nw, D (W w))
    (hPins : ∀ cw ∈ pinIdx, W cw.2 = pin L cw.1)
    (hbal : Mod2Balanced L R a b')
    (hk : 1 ≤ k) (r0 : Fin nr) (hr0 : 1 ≤ b' r0)
    {steps : List (CGStep (checkerboardDim nw nr ne))}
    (href : ValidCGRefutation (checkerboardBase R a b' k W E pinIdx) steps) :
    IsEmpty (Cert L R a b' D k) := by
  refine ⟨fun C0 => ?_⟩
  -- Losslessly normalize C0 to a checkerboard parity-locked certificate C!
  have hnorm : ∃ C : Cert L R a b' D k, ∀ x, D x → certParity a k C.value x = 0 :=
    (exists_cert_iff_exists_checkerboard_cert hbal ⟨r0, hr0⟩ hk).mp ⟨C0⟩
  rcases hnorm with ⟨C, hlock⟩
  apply cgRefutation_sound href (certToCheckerboardVec W E C)
  intro ineq hineq
  unfold checkerboardBase at hineq
  rcases List.mem_append.mp hineq with hbase | hpar
  · -- Lifted base rows
    rcases List.mem_map.mp hbase with ⟨r0_ineq, hr0_mem, rfl⟩
    have hsat0 := countsCert_satisfies_base W E pinIdx hW hPins C r0_ineq hr0_mem
    unfold LinIneq.Satisfied liftIneq; dsimp only
    have hsum_lift :
        (∑ idx : Fin (checkerboardDim nw nr ne),
          (if h : idx.val < nativeDim nw nr ne then r0_ineq.lhs ⟨idx.val, h⟩ else 0) *
            certToCheckerboardVec W E C idx) =
        ∑ j : Fin (nativeDim nw nr ne), r0_ineq.lhs j * certToIntVec W E C j := by
      let f_emb : Fin (nativeDim nw nr ne) → Fin (checkerboardDim nw nr ne) :=
        fun j => ⟨j.val, by change j.val < nativeDim nw nr ne + nw; have := j.isLt; omega⟩
      have hsub :
          (∑ idx : Fin (checkerboardDim nw nr ne),
            (if h : idx.val < nativeDim nw nr ne then r0_ineq.lhs ⟨idx.val, h⟩ else 0) *
              certToCheckerboardVec W E C idx) =
          ∑ idx ∈ Finset.univ.image f_emb,
            (if h : idx.val < nativeDim nw nr ne then r0_ineq.lhs ⟨idx.val, h⟩ else 0) *
              certToCheckerboardVec W E C idx := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro idx _ hnot
        have hge : ¬ (idx.val < nativeDim nw nr ne) := by
          intro hlt; apply hnot
          exact Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hge]
      rw [hsub, Finset.sum_image (g := f_emb) (fun j1 _ j2 _ h => Fin.ext (congrArg (Fin.val (n := checkerboardDim nw nr ne)) h))]
      apply Finset.sum_congr rfl; intro j _
      have hlt : (f_emb j).val < nativeDim nw nr ne := j.isLt
      simp only [hlt, ↓reduceDIte]
      unfold certToCheckerboardVec
      simp only [hlt, ↓reduceDIte]
      rfl
    rw [hsum_lift]; exact hsat0
  · -- Checkerboard parity rows
    unfold checkerboardParityRows at hpar
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hpar
    rcases hpar with ⟨w, rfl | rfl⟩ <;>
    · -- Compute the exact sum ∑_r f(w, r) - 2*q(w)
      have hpar0 : (outSum (C.value (W w)) + k * wordWt a (W w)) % 2 = 0 := hlock (W w) (hW w)
      have h2div : 2 * ((outSum (C.value (W w)) + k * wordWt a (W w)) / 2) =
          outSum (C.value (W w)) + k * wordWt a (W w) := by omega
      let N0 := nativeDim nw nr ne
      let N := checkerboardDim nw nr ne
      let qIdx : Fin N := ⟨N0 + w.val, by change nativeDim nw nr ne + w.val < nativeDim nw nr ne + nw; omega⟩
      have hsum_pos :
          (∑ idx : Fin N,
            (if idx = qIdx then (-2 : ℤ)
             else if ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = idx.val then 1
             else 0) * certToCheckerboardVec W E C idx) =
          -((k * wordWt a (W w) : Nat) : ℤ) := by
        have hq_not_f : ∀ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val ≠ qIdx.val := by
          intro r
          have hlt := (fVar (nw := nw) (ne := ne) w r).isLt
          change (fVar (nw := nw) (ne := ne) w r).val ≠ N0 + w.val
          omega
        have hsplit : ∀ idx : Fin N,
            (if idx = qIdx then (-2 : ℤ)
             else if ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = idx.val then 1
             else 0) * certToCheckerboardVec W E C idx =
            (if idx = qIdx then (-2 : ℤ) * certToCheckerboardVec W E C idx else 0) +
            (if ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = idx.val then certToCheckerboardVec W E C idx else 0) := by
          intro idx
          by_cases hq : idx = qIdx
          · subst hq
            have hnex : ¬ ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = qIdx.val := by
              rintro ⟨r, hr⟩; exact hq_not_f r hr
            simp [hnex]
          · simp only [hq, ↓reduceIte, zero_add]
            split_ifs <;> ring
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        -- Evaluate q term
        have hq_val : certToCheckerboardVec W E C qIdx =
            (((outSum (C.value (W w)) + k * wordWt a (W w)) / 2 : Nat) : ℤ) := by
          unfold certToCheckerboardVec qIdx N0
          have hnotlt : ¬ (nativeDim nw nr ne + w.val < nativeDim nw nr ne) := by omega
          simp only [hnotlt, ↓reduceDIte]
          have hw_eq : (⟨nativeDim nw nr ne + w.val - nativeDim nw nr ne, by have := w.isLt; omega⟩ : Fin nw) = w :=
            Fin.ext (by dsimp only; omega)
          rw [hw_eq]
        -- Evaluate f sum
        let f_emb : Fin nr → Fin N := fun r => ⟨(fVar (nw := nw) (ne := ne) w r).val, by
          change (fVar (nw := nw) (ne := ne) w r).val < nativeDim nw nr ne + nw
          have := (fVar (nw := nw) (ne := ne) w r).isLt; omega⟩
        have hfilt :
            (Finset.univ.filter fun idx : Fin N => ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = idx.val) =
            Finset.univ.image f_emb := by
          ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f_emb]
          constructor
          · rintro ⟨r, hr⟩; exact ⟨r, Fin.ext hr⟩
          · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
        have hf_sum :
            (∑ idx : Fin N, if ∃ r : Fin nr, (fVar (nw := nw) (ne := ne) w r).val = idx.val
              then certToCheckerboardVec W E C idx else 0) = (outSum (C.value (W w)) : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt]
          rw [Finset.sum_image (g := f_emb) (fun r1 _ r2 _ h => fVar_inj_r (ne := ne) w (congrArg (Fin.val (n := N)) h))]
          unfold outSum; rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro r _
          unfold f_emb certToCheckerboardVec
          have hlt := (fVar (nw := nw) (ne := ne) w r).isLt
          simp only [hlt, ↓reduceDIte]
          exact certToIntVec_fVar W E C w r
        rw [hq_val, hf_sum]
        have h2div_z : (2 : ℤ) * (((outSum (C.value (W w)) + k * wordWt a (W w)) / 2 : Nat) : ℤ) =
            (outSum (C.value (W w)) : ℤ) + ((k * wordWt a (W w) : Nat) : ℤ) := by exact_mod_cast h2div
        omega
      unfold LinIneq.Satisfied; dsimp only
      first
      | (rw [hsum_pos])
      | (have hneg_sum : ∀ f : Fin N → ℤ, (∑ idx : Fin N, -f idx * certToCheckerboardVec W E C idx) =
            -(∑ idx : Fin N, f idx * certToCheckerboardVec W E C idx) := by
            intro f; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro idx _; ring
         rw [hneg_sum, hsum_pos])

end NativeContraction

/-! ## Section 4 · Verified Positive Controls (Including Separation Beyond `d_aff = 1`)
and Corrupted-Certificate Negative Controls -/

/-- **Positive Control `CF-POS-1` (Rank-1 Parity / Odd-Cycle Cut):**
`x₀ + x₁ ≤ 1`, `x₀ + x₂ ≤ 1`, `x₁ + x₂ ≤ 1`, `-2(x₀ + x₁ + x₂) ≤ -3`. -/
def cfPos1Base : List (LinIneq 3) :=
  [ ⟨![1, 1, 0], 1⟩,
    ⟨![1, 0, 1], 1⟩,
    ⟨![0, 1, 1], 1⟩,
    ⟨![-2, -2, -2], -3⟩ ]

def cfPos1Steps : List (CGStep 3) :=
  [ ⟨[(0, 1/2), (1, 1/2), (2, 1/2)], ⟨![1, 1, 1], 1⟩⟩,
    ⟨[(3, 1/2)], ⟨![-1, -1, -1], -2⟩⟩,
    ⟨[(4, 1), (5, 1)], ⟨![0, 0, 0], -1⟩⟩ ]

private lemma checkMult_ok {n : Nat} {rows : List (LinIneq n)} {idx : Nat} {lam : ℚ}
    (h1 : idx < rows.length) (h2 : 0 ≤ lam) : idx < rows.length ∧ 0 ≤ lam := ⟨h1, h2⟩

theorem cf_pos1_parity_refutes : ValidCGRefutation cfPos1Base cfPos1Steps := by
  refine ⟨⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩, ⟨![0, 0, 0], -1⟩, rfl, ?_, by decide⟩
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos1Base], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num [cfPos1Base]
    · norm_num [combRHS, cfPos1Base]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos1Base, cfPos1Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos1Base]
    · norm_num [combRHS, cfPos1Base, cfPos1Steps]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos1Base, cfPos1Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num [cfPos1Base]
    · norm_num [combRHS, cfPos1Base, cfPos1Steps]
  · intro j; fin_cases j <;> rfl

/-- **Positive Control `CF-POS-2` (Full-Dimensional `d_aff = 1`, `Q_4`-Style `⟨2, 3⟩` Interval at `k = 1`):**
`2y ≤ 1` and `-3y ≤ -1` has strict real interior (`y = 5/12`), hence `d_aff = 1` (zero implicit equalities),
yet is integer-refuted by an exact Chvátal–Flow certificate. -/
def cfPos2Base : List (LinIneq 1) :=
  [ ⟨![2], 1⟩, ⟨![-3], -1⟩ ]

def cfPos2Steps : List (CGStep 1) :=
  [ ⟨[(0, 1/2)], ⟨![1], 0⟩⟩,
    ⟨[(1, 1/3)], ⟨![-1], -1⟩⟩,
    ⟨[(2, 1), (3, 1)], ⟨![0], -1⟩⟩ ]

theorem cf_pos2_real_strictly_feasible :
    ∃ y : ℚ, 2 * y < 1 ∧ -3 * y < -1 := ⟨5/12, by norm_num, by norm_num⟩

theorem cf_pos2_daff1_refutes : ValidCGRefutation cfPos2Base cfPos2Steps := by
  refine ⟨⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩, ⟨![0], -1⟩, rfl, ?_, by decide⟩
  · refine ⟨?_, fun j => by fin_cases j; norm_num [combLHS, cfPos2Base], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos2Base]
    · norm_num [combRHS, cfPos2Base]
  · refine ⟨?_, fun j => by fin_cases j; norm_num [combLHS, cfPos2Base, cfPos2Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos2Base]
    · norm_num [combRHS, cfPos2Base, cfPos2Steps]
  · refine ⟨?_, fun j => by fin_cases j; norm_num [combLHS, cfPos2Base, cfPos2Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num [cfPos2Base]
    · norm_num [combRHS, cfPos2Base, cfPos2Steps]
  · intro j; fin_cases j; rfl

/-- **Positive Control `CF-POS-3` (Genuine Rank-2 Chvátal–Gomory Refutation with `d_aff = 1`):**
2D full-dimensional diamond `x + y ∈ [1/2, 3/2]`, `|x - y| ≤ 1/2` containing the strict interior
real point `(1/2, 1/2)` (strict slack on ALL 4 base inequalities → `d_aff = 1`!), certified
integer-empty via 4 rank-1 cuts followed by 2 rank-2 cuts and terminal `0 ≤ -1`. -/
def cfPos3Base : List (LinIneq 2) :=
  [ ⟨![-2, -2], -1⟩,
    ⟨![2, 2], 3⟩,
    ⟨![2, -2], 1⟩,
    ⟨![-2, 2], 1⟩ ]

def cfPos3Steps : List (CGStep 2) :=
  [ ⟨[(0, 1/2)], ⟨![-1, -1], -1⟩⟩,
    ⟨[(1, 1/2)], ⟨![1, 1], 1⟩⟩,
    ⟨[(2, 1/2)], ⟨![1, -1], 0⟩⟩,
    ⟨[(3, 1/2)], ⟨![-1, 1], 0⟩⟩,
    ⟨[(5, 1/2), (6, 1/2)], ⟨![1, 0], 0⟩⟩,
    ⟨[(4, 1/2), (7, 1/2)], ⟨![-1, 0], -1⟩⟩,
    ⟨[(8, 1), (9, 1)], ⟨![0, 0], -1⟩⟩ ]

theorem cf_pos3_real_strictly_feasible :
    ∃ x y : ℚ, -2 * x - 2 * y < -1 ∧ 2 * x + 2 * y < 3 ∧ 2 * x - 2 * y < 1 ∧ -2 * x + 2 * y < 1 :=
  ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem cf_pos3_rank2_daff1_refutes : ValidCGRefutation cfPos3Base cfPos3Steps := by
  refine ⟨⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩⟩⟩⟩, ⟨![0, 0], -1⟩, rfl, ?_, by decide⟩
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base, cfPos3Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base, cfPos3Steps]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base, cfPos3Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base, cfPos3Steps]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base, cfPos3Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base, cfPos3Steps]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base, cfPos3Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base, cfPos3Steps]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base, cfPos3Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base, cfPos3Steps]
  · refine ⟨?_, fun j => by fin_cases j <;> norm_num [combLHS, cfPos3Base, cfPos3Steps], ?_⟩
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num [cfPos3Base]
    · norm_num [combRHS, cfPos3Base, cfPos3Steps]
  · intro j; fin_cases j <;> rfl

/-- **Negative Control `CF-NEG-1a`:** Rejects a negative multiplier `λ = -1/2`. -/
theorem cf_neg1a_negative_mult_rejected :
    ¬ ValidCGStep cfPos2Base ⟨[(0, -1/2)], ⟨![-1], -1⟩⟩ := by
  intro ⟨hmult, _, _⟩
  have h := (hmult (0, -1/2) (List.mem_cons_self)).2
  norm_num at h

/-- **Negative Control `CF-NEG-1b`:** Rejects a non-integer combined LHS (`1/2 ≠ k`). -/
theorem cf_neg1b_nonint_lhs_rejected (k : ℤ) :
    ¬ ValidCGStep cfPos2Base ⟨[(0, 1/4)], ⟨![k], 0⟩⟩ := by
  intro ⟨_, hlhs, _⟩
  have h := hlhs 0
  simp only [combLHS, cfPos2Base, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, List.getElem?_cons_zero, Matrix.cons_val_zero] at h
  have h2 : (1 : ℚ) = 2 * (k : ℚ) := by linarith
  have h2i : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

/-- **Negative Control `CF-NEG-2`:** No valid CG refutation can exist for a feasible integer system
(`2y ≤ 2`, `-3y ≤ -2`, satisfied at `y = 1`, matching `Q_4` at `k = 2`). -/
def cfNeg2FeasibleBase : List (LinIneq 1) :=
  [ ⟨![2], 2⟩, ⟨![-3], -2⟩ ]

theorem cf_neg2_feasible_cannot_refute (steps : List (CGStep 1)) :
    ¬ ValidCGRefutation cfNeg2FeasibleBase steps := by
  intro href
  apply cgRefutation_sound href ![1]
  intro ineq hineq
  simp only [cfNeg2FeasibleBase, List.mem_cons, List.not_mem_nil, or_false] at hineq
  rcases hineq with rfl | rfl <;> (unfold LinIneq.Satisfied; decide)

end Emergence.ChvatalFlow
