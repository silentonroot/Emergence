module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact Almost-Submodular Binary Fusion via Vertex-Cover Conditioning (`Emergence.ExactBinaryFusion`)

Machine-checked Lean 4 formalization of the exact binary fusion conditioning theorem used in
Phase XXXI (`f7_qpbo_branch.c`) and Emergence Intelligence Cycle 23 (`ei/exact_fusion.py`).

## Scope & Literature Separation
Conditioning on a vertex cover `C` of the non-submodular (supermodular) edges of a quadratic
pseudo-Boolean energy to reduce exact global minimization to `2^|C|` pure submodular `s-t`
min-cuts is an established parameterized reduction in pseudo-Boolean optimization and MRF
inference (Hammer–Hansen–Simeone 1984; Boros–Hammer–Sun 1991; Kolmogorov–Rother 2007).
This module provides a self-contained, kernel-checked foundation for:
1. Exact integer submodular `s-t` cut decomposition (`submodular_cut_decomp`).
2. Exact energy preservation under conditioning on a cover `C` (`restrictEnergy_eval_eq`).
3. Pure submodularity of every conditioned branch when `C` covers all supermodular edges
   (`restrictEnergy_all_submodular`).
4. Soundness of exact branch-and-bound / branch-and-cut optimality certificates
   (`exact_mvc_branch_optimality`).
5. Exact preservation of all single-vertex native contraction constraints (pins, box bounds,
   certified pinboxes, and pin-balls) under feasibility-filtered binary fusion
   (`contraction_fusion_preserves_feas`).
-/

@[expose] public section

namespace Emergence
namespace ExactBinaryFusion

/-- Integer indicator `0`/`1` for a Boolean assignment. -/
def b2i (b : Bool) : Int := if b then 1 else 0

/-- A pairwise integer energy term over two binary variables `u, v : Fin n`. -/
structure PairwiseTerm (n : Nat) where
  u : Fin n
  v : Fin n
  c00 : Int
  c10 : Int
  c01 : Int
  c11 : Int
  deriving DecidableEq, Repr

/-- Exact evaluation of a pairwise term on `x : Fin n → Bool`. -/
def PairwiseTerm.eval {n : Nat} (e : PairwiseTerm n) (x : Fin n → Bool) : Int :=
  match x e.u, x e.v with
  | false, false => e.c00
  | true,  false => e.c10
  | false, true  => e.c01
  | true,  true  => e.c11

/-- Supermodularity defect `δ = c00 + c11 - c10 - c01`. Submodular iff `δ ≤ 0`. -/
def PairwiseTerm.delta {n : Nat} (e : PairwiseTerm n) : Int :=
  e.c00 + e.c11 - e.c10 - e.c01

/-- A pairwise term is submodular iff `c00 + c11 ≤ c10 + c01` (equivalently `δ ≤ 0`). -/
def PairwiseTerm.isSubmodular {n : Nat} (e : PairwiseTerm n) : Prop :=
  e.c00 + e.c11 ≤ e.c10 + e.c01

instance {n : Nat} (e : PairwiseTerm n) : Decidable e.isSubmodular :=
  inferInstanceAs (Decidable (e.c00 + e.c11 ≤ e.c10 + e.c01))

/-- Exact algebraic submodular `s-t` cut identity (used in `f7_qpbo_branch.c` and `ei/exact_fusion.py`):
    `e.eval x = c00 + (c10 - c00)*x_u + (c11 - c10)*x_v + (-δ)*(1 - x_u)*x_v`. -/
theorem submodular_cut_decomp {n : Nat} (e : PairwiseTerm n) (x : Fin n → Bool) :
    e.eval x =
      e.c00 + (e.c10 - e.c00) * b2i (x e.u) + (e.c11 - e.c10) * b2i (x e.v) +
        (-e.delta) * b2i (!x e.u && x e.v) := by
  cases hu : x e.u <;> cases hv : x e.v
  · simp [PairwiseTerm.eval, b2i, hu, hv]
  · simp [PairwiseTerm.eval, PairwiseTerm.delta, b2i, hu, hv]; ring
  · simp [PairwiseTerm.eval, b2i, hu, hv]
  · simp [PairwiseTerm.eval, b2i, hu, hv]

/-- For a submodular term, the directed cut capacity `w = -δ` is nonnegative. -/
theorem submodular_cut_cap_nonneg {n : Nat} {e : PairwiseTerm n} (h : e.isSubmodular) :
    0 ≤ -e.delta := by
  unfold PairwiseTerm.isSubmodular at h
  unfold PairwiseTerm.delta
  linarith

/-- A general integer binary pairwise energy function over `n` Boolean variables. -/
structure PairwiseEnergy (n : Nat) where
  const : Int
  unary : Fin n → Int
  edges : List (PairwiseTerm n)

/-- Exact integer evaluation of a `PairwiseEnergy` on `x : Fin n → Bool`. -/
def PairwiseEnergy.eval {n : Nat} (E : PairwiseEnergy n) (x : Fin n → Bool) : Int :=
  E.const + (Finset.univ.sum fun i => E.unary i * b2i (x i)) +
    (E.edges.map fun e => e.eval x).sum

/-- `C : Fin n → Bool` is a vertex cover of the non-submodular edges of `E` iff every edge
    with `¬ e.isSubmodular` has at least one endpoint in `C`. -/
def isVertexCoverOfSupermodular {n : Nat} (C : Fin n → Bool) (E : PairwiseEnergy n) : Prop :=
  ∀ e ∈ E.edges, ¬ e.isSubmodular → C e.u = true ∨ C e.v = true

/-- Exact evaluation of a single edge when `C` is substituted by `σ`:
    - both endpoints in `C`: pure constant `e.eval σ`;
    - only `u ∈ C`: constant + unary on `v`;
    - only `v ∈ C`: constant + unary on `u`;
    - neither in `C`: kept as a pairwise edge. -/
def foldTerm {n : Nat} (C σ : Fin n → Bool) (e : PairwiseTerm n) :
    Int × (Fin n → Int) × Option (PairwiseTerm n) :=
  match C e.u, C e.v with
  | true, true =>
      (e.eval σ, fun _ => 0, none)
  | true, false =>
      let c0 := if σ e.u then e.c10 else e.c00
      let c1 := if σ e.u then e.c11 else e.c01
      (c0, fun i => if i = e.v then c1 - c0 else 0, none)
  | false, true =>
      let c0 := if σ e.v then e.c01 else e.c00
      let c1 := if σ e.v then e.c11 else e.c10
      (c0, fun i => if i = e.u then c1 - c0 else 0, none)
  | false, false =>
      (0, fun _ => 0, some e)

/-- Exact evaluation of `foldTerm` agrees with `e.eval x` whenever `x` agrees with `σ` on `C`. -/
theorem foldTerm_eval_eq {n : Nat} (C σ x : Fin n → Bool) (e : PairwiseTerm n)
    (hagree : ∀ i, C i = true → x i = σ i) :
    let r := foldTerm C σ e
    r.1 + (Finset.univ.sum fun i => r.2.1 i * b2i (x i)) +
      (match r.2.2 with | none => 0 | some e' => e'.eval x) = e.eval x := by
  dsimp only [foldTerm]
  cases hcu : C e.u <;> cases hcv : C e.v
  · simp
  · have hxv : x e.v = σ e.v := hagree e.v hcv
    have hsum : (Finset.univ.sum fun i => (if i = e.u then (if σ e.v then e.c11 else e.c10) - (if σ e.v then e.c01 else e.c00) else 0) * b2i (x i)) =
        ((if σ e.v then e.c11 else e.c10) - (if σ e.v then e.c01 else e.c00)) * b2i (x e.u) := by
      rw [Finset.sum_eq_single e.u]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ e.u) h
    simp only [hsum, add_zero]
    cases hxu : x e.u <;> cases hsv : σ e.v <;>
      simp [PairwiseTerm.eval, b2i, hxu, hxv, hsv]
  · have hxu : x e.u = σ e.u := hagree e.u hcu
    have hsum : (Finset.univ.sum fun i => (if i = e.v then (if σ e.u then e.c11 else e.c01) - (if σ e.u then e.c10 else e.c00) else 0) * b2i (x i)) =
        ((if σ e.u then e.c11 else e.c01) - (if σ e.u then e.c10 else e.c00)) * b2i (x e.v) := by
      rw [Finset.sum_eq_single e.v]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ e.v) h
    simp only [hsum, add_zero]
    cases hsu : σ e.u <;> cases hxv : x e.v <;>
      simp [PairwiseTerm.eval, b2i, hxu, hsu, hxv]
  · have hxu : x e.u = σ e.u := hagree e.u hcu
    have hxv : x e.v = σ e.v := hagree e.v hcv
    simp [PairwiseTerm.eval, hxu, hxv]

/-- Fold a list of pairwise terms under conditioning `(C, σ)` into a residual `PairwiseEnergy`. -/
def foldEdges {n : Nat} (C σ : Fin n → Bool) : List (PairwiseTerm n) → PairwiseEnergy n
  | [] => ⟨0, fun _ => 0, []⟩
  | e :: es =>
      let r := foldTerm C σ e
      let rest := foldEdges C σ es
      { const := r.1 + rest.const
        unary := fun i => r.2.1 i + rest.unary i
        edges := match r.2.2 with | none => rest.edges | some e' => e' :: rest.edges }

theorem foldEdges_eval_eq {n : Nat} (C σ x : Fin n → Bool) (es : List (PairwiseTerm n))
    (hagree : ∀ i, C i = true → x i = σ i) :
    (foldEdges C σ es).eval x = (es.map fun e => e.eval x).sum := by
  induction es with
  | nil =>
      simp [foldEdges, PairwiseEnergy.eval]
  | cons e es ih =>
      have hterm := foldTerm_eval_eq C σ x e hagree
      simp only [foldEdges, PairwiseEnergy.eval, List.map_cons, List.sum_cons] at ih ⊢
      have hsum : (Finset.univ.sum fun i => ((foldTerm C σ e).2.1 i + (foldEdges C σ es).unary i) * b2i (x i)) =
          (Finset.univ.sum fun i => (foldTerm C σ e).2.1 i * b2i (x i)) +
          (Finset.univ.sum fun i => (foldEdges C σ es).unary i * b2i (x i)) := by
        rw [← Finset.sum_add_distrib]
        congr 1; ext i; ring
      rw [hsum]
      cases hopt : (foldTerm C σ e).2.2 with
      | none =>
          simp only [hopt] at hterm ⊢
          linarith
      | some e' =>
          simp only [hopt, List.map_cons, List.sum_cons] at hterm ⊢
          linarith

theorem foldEdges_mem_edges {n : Nat} (C σ : Fin n → Bool) (es : List (PairwiseTerm n))
    {e' : PairwiseTerm n} (hm : e' ∈ (foldEdges C σ es).edges) :
    e' ∈ es ∧ C e'.u = false ∧ C e'.v = false := by
  induction es with
  | nil =>
      simp [foldEdges] at hm
  | cons e es ih =>
      simp only [foldEdges] at hm
      cases hopt : (foldTerm C σ e).2.2 with
      | none =>
          rw [hopt] at hm
          obtain ⟨hmem, h1, h2⟩ := ih hm
          exact ⟨List.mem_cons_of_mem e hmem, h1, h2⟩
      | some e0 =>
          rw [hopt] at hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | htail
          · unfold foldTerm at hopt
            cases hcu : C e.u <;> cases hcv : C e.v <;> simp [hcu, hcv] at hopt
            subst hopt
            exact ⟨List.mem_cons_self, hcu, hcv⟩
          · obtain ⟨hmem, h1, h2⟩ := ih htail
            exact ⟨List.mem_cons_of_mem e hmem, h1, h2⟩

/-- Conditioned energy obtained by substituting `x_i = σ i` for all `i` with `C i = true`
    (retaining only edges with both endpoints outside `C`). -/
def restrictEnergy {n : Nat} (E : PairwiseEnergy n) (C σ : Fin n → Bool) : PairwiseEnergy n :=
  let fe := foldEdges C σ E.edges
  { const := E.const + (Finset.univ.sum fun i => if C i then E.unary i * b2i (σ i) else 0) + fe.const
    unary := fun i => (if C i then 0 else E.unary i) + fe.unary i
    edges := fe.edges }

/-- **Theorem 1 (`restrictEnergy_eval_eq`):** For every assignment `x` agreeing with `σ` on `C`,
    the conditioned energy `(restrictEnergy E C σ).eval x` equals `E.eval x` identically in `ℤ`. -/
theorem restrictEnergy_eval_eq {n : Nat} (E : PairwiseEnergy n) (C σ x : Fin n → Bool)
    (hagree : ∀ i, C i = true → x i = σ i) :
    (restrictEnergy E C σ).eval x = E.eval x := by
  have hfe := foldEdges_eval_eq C σ x E.edges hagree
  unfold restrictEnergy PairwiseEnergy.eval at hfe ⊢
  have hun : (Finset.univ.sum fun i => ((if C i then 0 else E.unary i) + (foldEdges C σ E.edges).unary i) * b2i (x i)) =
      (Finset.univ.sum fun i => if C i then 0 else E.unary i * b2i (x i)) +
      (Finset.univ.sum fun i => (foldEdges C σ E.edges).unary i * b2i (x i)) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i
    cases C i
    · simp; ring
    · simp
  have hsplit : (Finset.univ.sum fun i => if C i then E.unary i * b2i (σ i) else 0) +
      (Finset.univ.sum fun i => if C i then 0 else E.unary i * b2i (x i)) =
      (Finset.univ.sum fun i => E.unary i * b2i (x i)) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i
    cases hci : C i
    · simp
    · simp [hagree i hci]
  linarith

/-- **Theorem 2 (`restrictEnergy_all_submodular`):** If `C` is a vertex cover of the
    non-submodular edges of `E`, then EVERY pairwise edge remaining in `restrictEnergy E C σ`
    is submodular. -/
theorem restrictEnergy_all_submodular {n : Nat} {E : PairwiseEnergy n} {C : Fin n → Bool}
    (hcov : isVertexCoverOfSupermodular C E) (σ : Fin n → Bool) :
    ∀ e ∈ (restrictEnergy E C σ).edges, e.isSubmodular := by
  intro e hm
  obtain ⟨hmem, hcu, hcv⟩ := foldEdges_mem_edges C σ E.edges hm
  by_contra hns
  have hc := hcov e hmem hns
  rcases hc with h | h <;> simp [hcu, hcv] at h

/-- **Theorem 3 (`exact_mvc_branch_optimality`):** Soundness of exact branch-and-cut /
    branch-and-bound optimality certificates over a cover `C`. If for every assignment `σ` on `C`,
    `lb σ` is a valid lower bound on `(restrictEnergy E C σ).eval x` for all `x` agreeing with
    `σ` on `C`, and `x*` achieves `E.eval x* ≤ lb σ` for every `σ`, then `x*` is a **global
    minimizer** of `E` over all `2^n` Boolean assignments! -/
theorem exact_mvc_branch_optimality {n : Nat} (E : PairwiseEnergy n) (C : Fin n → Bool)
    (lb : (Fin n → Bool) → Int) (xstar : Fin n → Bool)
    (hlb : ∀ σ x, (∀ i, C i = true → x i = σ i) → lb σ ≤ (restrictEnergy E C σ).eval x)
    (hbest : ∀ σ, E.eval xstar ≤ lb σ) :
    ∀ x : Fin n → Bool, E.eval xstar ≤ E.eval x := by
  intro x
  have h1 : E.eval xstar ≤ lb x := hbest x
  have h2 : lb x ≤ (restrictEnergy E C x).eval x := hlb x x (fun _ _ => rfl)
  have h3 : (restrictEnergy E C x).eval x = E.eval x :=
    restrictEnergy_eval_eq E C x x (fun _ _ => rfl)
  linarith

/-- Binary fusion map between base `V0` and donor `V1` driven by selector `x : W → Bool`. -/
def fuseMap {W Vec : Type*} (V0 V1 : W → Vec) (x : W → Bool) (z : W) : Vec :=
  if x z then V1 z else V0 z

/-- **Theorem 4 (`contraction_fusion_preserves_feas`):** Feasibility-filtered binary fusion
    preserves ANY family of single-vertex native constraints (exact pins, box ranges `[0, B_r]`,
    certified pinboxes `[LO, HI]`, and all native `ℓ₁` pin-balls): if `V0` is feasible
    everywhere and `x z = false` whenever `V1 z` is infeasible, then `fuseMap V0 V1 x` is
    feasible everywhere. -/
theorem contraction_fusion_preserves_feas {W Vec : Type*}
    (Feas : W → Vec → Prop) (V0 V1 : W → Vec) (x : W → Bool)
    (h0 : ∀ z, Feas z (V0 z))
    (hfilt : ∀ z, x z = true → Feas z (V1 z)) :
    ∀ z, Feas z (fuseMap V0 V1 x z) := by
  intro z
  unfold fuseMap
  cases hx : x z
  · exact h0 z
  · exact hfilt z hx

/-! ## `2^|C|`-Domain Invariance & Signed-Graph Switching (Phase XXXII A2 / A5) -/

/-- `foldTerm` depends on `σ` only through its restriction to `C`. -/
theorem foldTerm_eq_of_agree {n : Nat} (C σ σ' : Fin n → Bool) (e : PairwiseTerm n)
    (h : ∀ i, C i = true → σ i = σ' i) :
    foldTerm C σ e = foldTerm C σ' e := by
  unfold foldTerm
  cases hcu : C e.u <;> cases hcv : C e.v
  · rfl
  · simp [h e.v hcv]
  · simp [h e.u hcu]
  · simp [PairwiseTerm.eval, h e.u hcu, h e.v hcv]

theorem foldEdges_eq_of_agree {n : Nat} (C σ σ' : Fin n → Bool) (es : List (PairwiseTerm n))
    (h : ∀ i, C i = true → σ i = σ' i) :
    foldEdges C σ es = foldEdges C σ' es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [foldEdges, foldTerm_eq_of_agree C σ σ' e h, ih]

/-- **Theorem 5 (`restrictEnergy_eq_of_agree_on_cover`):** Explicit `2^|C|`-domain invariance:
    `restrictEnergy E C σ` depends ONLY on `σ|_C`, so a `2^|C|`-table indexed by assignments
    on `C` lifts uniquely to all `σ : Fin n → Bool`. -/
theorem restrictEnergy_eq_of_agree_on_cover {n : Nat} (E : PairwiseEnergy n)
    (C σ σ' : Fin n → Bool) (h : ∀ i, C i = true → σ i = σ' i) :
    restrictEnergy E C σ = restrictEnergy E C σ' := by
  unfold restrictEnergy
  rw [foldEdges_eq_of_agree C σ σ' E.edges h]
  have hsum : (Finset.univ.sum fun i => if C i then E.unary i * b2i (σ i) else 0) =
      (Finset.univ.sum fun i => if C i then E.unary i * b2i (σ' i) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    cases hci : C i
    · rfl
    · simp [h i hci]
  rw [hsum]

/-- Complement Boolean assignment `x` on the switching subset `S : Fin n → Bool`. -/
def applySwitch {n : Nat} (S x : Fin n → Bool) (i : Fin n) : Bool :=
  xor (S i) (x i)

theorem applySwitch_involutive {n : Nat} (S x : Fin n → Bool) (i : Fin n) :
    applySwitch S (applySwitch S x) i = x i := by
  unfold applySwitch
  cases S i <;> cases x i <;> rfl

/-- Pairwise term obtained by complementing variables in `S`. -/
def switchTerm {n : Nat} (S : Fin n → Bool) (e : PairwiseTerm n) : PairwiseTerm n :=
  { u := e.u
    v := e.v
    c00 := match S e.u, S e.v with
           | false, false => e.c00 | true, false => e.c10 | false, true => e.c01 | true, true => e.c11
    c10 := match S e.u, S e.v with
           | false, false => e.c10 | true, false => e.c00 | false, true => e.c11 | true, true => e.c01
    c01 := match S e.u, S e.v with
           | false, false => e.c01 | true, false => e.c11 | false, true => e.c00 | true, true => e.c10
    c11 := match S e.u, S e.v with
           | false, false => e.c11 | true, false => e.c01 | false, true => e.c10 | true, true => e.c00 }

theorem switchTerm_eval_eq {n : Nat} (S x : Fin n → Bool) (e : PairwiseTerm n) :
    (switchTerm S e).eval (applySwitch S x) = e.eval x := by
  unfold switchTerm PairwiseTerm.eval applySwitch
  cases S e.u <;> cases S e.v <;> cases x e.u <;> cases x e.v <;> rfl

/-- **Signed-Graph Switching Sign-Flip Identity (`switchTerm_delta_flip`):**
    Complementing `S` negates `δ` on every edge crossing the cut `δ(S)` (`S u ≠ S v`) and
    preserves `δ` on every edge inside `S` or outside `S` (`S u = S v`). -/
theorem switchTerm_delta_flip {n : Nat} (S : Fin n → Bool) (e : PairwiseTerm n) :
    (switchTerm S e).delta = if S e.u = S e.v then e.delta else -e.delta := by
  unfold switchTerm PairwiseTerm.delta
  cases S e.u <;> cases S e.v <;> simp <;> ring

/-- Energy obtained by complementing variables on `S : Fin n → Bool`. -/
def switchEnergy {n : Nat} (E : PairwiseEnergy n) (S : Fin n → Bool) : PairwiseEnergy n :=
  { const := E.const + (Finset.univ.sum fun i => if S i then E.unary i else 0)
    unary := fun i => if S i then -E.unary i else E.unary i
    edges := E.edges.map (switchTerm S) }

/-- **Theorem 6 (`switchEnergy_eval_eq`):** Variable complementation on `S` is an exact
    isometry of the binary energy landscape on `{0, 1}^n` in `ℤ`. -/
theorem switchEnergy_eval_eq {n : Nat} (E : PairwiseEnergy n) (S x : Fin n → Bool) :
    (switchEnergy E S).eval (applySwitch S x) = E.eval x := by
  unfold switchEnergy PairwiseEnergy.eval
  have hedges : ((E.edges.map (switchTerm S)).map fun e => e.eval (applySwitch S x)).sum =
      (E.edges.map fun e => e.eval x).sum := by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    exact switchTerm_eval_eq S x e
  have hun : (Finset.univ.sum fun i => if S i then E.unary i else 0) +
      (Finset.univ.sum fun i => (if S i then -E.unary i else E.unary i) * b2i (applySwitch S x i)) =
      (Finset.univ.sum fun i => E.unary i * b2i (x i)) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext i
    unfold applySwitch b2i
    cases S i <;> cases x i <;> simp
  linarith

/-- **Theorem 7 (`switchEnergy_all_submodular_of_balanced`):** If `S` is a signed-graph
    2-coloring of `E` (same color across submodular edges, opposite color across supermodular
    edges), then EVERY edge of `switchEnergy E S` is submodular (`τ_switch = 0`). -/
theorem switchEnergy_all_submodular_of_balanced {n : Nat} {E : PairwiseEnergy n}
    {S : Fin n → Bool}
    (hbal : ∀ e ∈ E.edges, (e.isSubmodular → S e.u = S e.v) ∧ (¬ e.isSubmodular → S e.u ≠ S e.v)) :
    ∀ e' ∈ (switchEnergy E S).edges, e'.isSubmodular := by
  intro e' hm
  simp only [switchEnergy, List.mem_map] at hm
  obtain ⟨e, he, rfl⟩ := hm
  have hflip := switchTerm_delta_flip S e
  have hcase := hbal e he
  by_cases hs : e.isSubmodular
  · have heq : S e.u = S e.v := hcase.1 hs
    simp only [heq, ite_true] at hflip
    unfold PairwiseTerm.delta at hflip
    unfold PairwiseTerm.isSubmodular at hs ⊢
    linarith
  · have hne : S e.u ≠ S e.v := hcase.2 hs
    simp only [hne, ite_false] at hflip
    unfold PairwiseTerm.delta at hflip
    unfold PairwiseTerm.isSubmodular at hs ⊢
    linarith

end ExactBinaryFusion
end Emergence
