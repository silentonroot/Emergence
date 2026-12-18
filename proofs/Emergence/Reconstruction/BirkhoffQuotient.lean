module

public import Emergence.Reconstruction.BirkhoffLinearization
public import Emergence.ChvatalFlow
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-! # Multi-Graph Quotient Birkhoff–Order Polytope & Chvátal–Flow Bridge (`Emergence.Reconstruction.BirkhoffQuotient`)

Machine-checked Lean 4 formalization of Phase XXXIV P3, lifting single-graph
`BirkhoffLinearization` (`Emergence.Reconstruction.BirkhoffLinearization`) across an arbitrary
family `ℱ` of tight RT graphs for an HEI `(L, R, a, b')` and bridging directly into
`Emergence.ChvatalFlow`:

1. **Multi-Graph Coordinate-`j` Birkhoff Preorder & SCC Equivalence (`MultiPQStep`, `MultiPQLe`, `MultiPQSCC`):**
   For ANY indexed family `ℱ` of tight RT graph witnesses for `(L, R, a, b')`, defines the transitive
   multi-graph coordinate-`j` PQ preorder `MultiPQLe ℱ j` and its strongly connected component
   equivalence `MultiPQSCC ℱ j`.
2. **Universal Multi-Graph Monotonicity & SCC Collapse (`multiPQLe_monotone_real`, `multiPQSCC_eq_real`,
   `multiPQLe_monotone_counts`, `multiPQSCC_eq_counts`):**
   Every `RealCert` and every scale-`k` (`0 < k`) full-cube `Counts.Cert` is order-preserving on
   `MultiPQLe ℱ j` and assigns **identical** coordinate values across every multi-graph SCC
   (`MultiPQSCC ℱ j x y → C.value x j = C.value y j`), regardless of min-cut ties.
3. **Absolute-Value-Free Quotient Birkhoff–Order Linear Base (`birkhoffQuotientBase`):**
   For ANY finite word list `W`, finite verified list of `MultiPQLe` inequalities `pqEdges`, and
   finite verified list of positive-edge tight-graph Birkhoff hyperplanes `blEdges`, constructs the
   exact integer linear system `birkhoffQuotientBase` with **ZERO auxiliary `|·|` epigraph variables**
   (living purely on `W.length * Fintype.card J` integer variables!).
4. **Quotient Birkhoff–Order to Chvátal–Flow Refutation Bridge (`birkhoffQuotient_chvatalFlow_refutes_counts`):**
   Every scale-`k` (`0 < k`) full-cube `Counts.Cert` satisfies `birkhoffQuotientBase`, so ANY valid
   `ChvatalFlow.ValidCGRefutation` of `birkhoffQuotientBase` certifies
   `IsEmpty (Counts.Cert L R a b' (fun _ => True) k)`. -/

@[expose] public section
namespace Emergence.Reconstruction.BirkhoffQuotient

open Finset Emergence.Weighted Emergence.Counts Emergence.Fractional
open Emergence.Reconstruction.BipolarPQStiemke
open Emergence.Reconstruction.BirkhoffLinearization
open Emergence.ChvatalFlow
open scoped BigOperators

section MultiGraphPQ

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

/-- A tight RT graph witness for an integer-weighted HEI `(L, R, a, b')`. -/
structure TightGraphWitness (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) where
  t : Nat
  b : Nat
  g : RTGraph p t b
  bulk : I → Finset (Fin b)
  hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i)
  htight : ∑ j, ((b' j : Nat) : NNReal) * g.entropy (R j) =
           ∑ i, ((a i : Nat) : NNReal) * g.entropy (L i)

/-- Single-graph coordinate-`j` Birkhoff preorder step induced by a family `ℱ` of tight graphs. -/
def MultiPQStep {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b') (j : J) (x y : I → Bool) : Prop :=
  ∃ idx : ι, ∃ u v : Vertex (ℱ idx).t (ℱ idx).b,
    word (ℱ idx).g L (ℱ idx).bulk u = x ∧
    word (ℱ idx).g L (ℱ idx).bulk v = y ∧
    VertexPQLe (ℱ idx).g (R j) u v

/-- Reflexive-transitive multi-graph Birkhoff preorder on coordinate `j`. -/
def MultiPQLe {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b') (j : J) : (I → Bool) → (I → Bool) → Prop :=
  Relation.ReflTransGen (MultiPQStep ℱ j)

/-- Multi-graph strongly connected component (SCC) equivalence on coordinate `j`. -/
def MultiPQSCC {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b') (j : J) (x y : I → Bool) : Prop :=
  MultiPQLe ℱ j x y ∧ MultiPQLe ℱ j y x

/-- **Universal Multi-Graph Birkhoff Monotonicity (`RealCert`):**
Every `RealCert` is monotone along the full transitive multi-graph preorder `MultiPQLe ℱ j`. -/
theorem multiPQLe_monotone_real
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b')
    (C : RealCert L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)))
    (j : J) {x y : I → Bool} (hxy : MultiPQLe ℱ j x y) :
    C.value x j ≤ C.value y j := by
  induction hxy with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨idx, u, v, rfl, rfl, hpq⟩
    exact le_trans ih (vertex_pq_monotone_real C (ℱ idx).g (ℱ idx).bulk (ℱ idx).hmin (ℱ idx).htight j hpq)

/-- **Universal Multi-Graph SCC Collapse (`RealCert`):**
Words in the same multi-graph SCC on coordinate `j` receive IDENTICAL values in EVERY `RealCert`. -/
theorem multiPQSCC_eq_real
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b')
    (C : RealCert L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)))
    (j : J) {x y : I → Bool} (hscc : MultiPQSCC ℱ j x y) :
    C.value x j = C.value y j :=
  le_antisymm (multiPQLe_monotone_real ℱ C j hscc.1) (multiPQLe_monotone_real ℱ C j hscc.2)

private noncomputable def countsToRealCert {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat} (hk : 0 < k)
    (C : Cert L R a b' (fun _ => True) k) :
    RealCert L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)) where
  value x j := (C.value x j : ℝ) / (k : ℝ)
  bounds x j := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hb : (C.value x j : ℝ) ≤ (k : ℝ) * (b' j : ℝ) := by exact_mod_cast C.bound x trivial j
    exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hkR), (div_le_iff₀ hkR).mpr (by rw [mul_comm]; exact hb)⟩
  boundary c j := by
    have hkR : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
    rw [C.boundary c j]
    split_ifs <;> simp [hkR]
  contracts x y := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hc : (l1 (C.value x) (C.value y) : ℝ) ≤ (k : ℝ) * ((distance a x y : Nat) : ℝ) := by
      exact_mod_cast C.contracts x trivial y trivial
    have hsum : (∑ j : J, |(C.value x j : ℝ) / (k : ℝ) - (C.value y j : ℝ) / (k : ℝ)|) =
        (l1 (C.value x) (C.value y) : ℝ) / (k : ℝ) := by
      unfold l1; push_cast; rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro j _
      rw [← sub_div, abs_div, abs_of_pos hkR]
      congr 1; unfold Nat.dist
      by_cases hle : C.value y j ≤ C.value x j
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
        have : C.value x j - C.value y j + (C.value y j - C.value x j) = C.value x j - C.value y j := by omega
        rw [this, Nat.cast_sub hle]
      · have hlt : C.value x j ≤ C.value y j := by omega
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlt)), neg_sub]
        have : C.value x j - C.value y j + (C.value y j - C.value x j) = C.value y j - C.value x j := by omega
        rw [this, Nat.cast_sub hlt]
    have hd : realDistance (fun i => (a i : NNReal)) x y = ((distance a x y : Nat) : ℝ) := by
      unfold realDistance distance; push_cast
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    rw [hsum, hd, div_le_iff₀ hkR]; linarith

/-- **Universal Multi-Graph Birkhoff Monotonicity (`Counts.Cert`):**
Every scale-`k` (`0 < k`) full-cube `Counts.Cert` is monotone along `MultiPQLe ℱ j`. -/
theorem multiPQLe_monotone_counts
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type} {k : Nat} (hk : 0 < k)
    (ℱ : ι → TightGraphWitness L R a b')
    (C : Cert L R a b' (fun _ => True) k)
    (j : J) {x y : I → Bool} (hxy : MultiPQLe ℱ j x y) :
    C.value x j ≤ C.value y j := by
  have hr := multiPQLe_monotone_real ℱ (countsToRealCert hk C) j hxy
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  dsimp [countsToRealCert] at hr
  have hle : (C.value x j : ℝ) ≤ (C.value y j : ℝ) := by
    have := (div_le_div_iff_of_pos_right hkR).mp hr; exact this
  exact_mod_cast hle

/-- **Universal Multi-Graph SCC Collapse (`Counts.Cert`):**
Words in the same multi-graph SCC on coordinate `j` receive IDENTICAL integer values at EVERY
scale `k ≥ 1`. -/
theorem multiPQSCC_eq_counts
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type} {k : Nat} (hk : 0 < k)
    (ℱ : ι → TightGraphWitness L R a b')
    (C : Cert L R a b' (fun _ => True) k)
    (j : J) {x y : I → Bool} (hscc : MultiPQSCC ℱ j x y) :
    C.value x j = C.value y j :=
  le_antisymm (multiPQLe_monotone_counts hk ℱ C j hscc.1) (multiPQLe_monotone_counts hk ℱ C j hscc.2)

/-! ## Section 2 · Absolute-Value-Free Quotient Birkhoff–Order Base & Chvátal–Flow Bridge -/

/-- A verified multi-graph PQ inequality `(i1, i2, j)` on word list `W`. -/
structure VerifiedPQEdge {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b') (W : List (I → Bool)) where
  u : Fin W.length
  v : Fin W.length
  j : J
  hle : MultiPQLe ℱ j (W.get u) (W.get v)

/-- A verified positive-weight Birkhoff edge hyperplane between two words of `W`. -/
structure VerifiedBirkhoffEdge {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b') (W : List (I → Bool)) where
  idx : ι
  e : Edge (ℱ idx).t (ℱ idx).b NNReal
  he : e ∈ (ℱ idx).g.edges
  hw : (0 : ℝ) < (e.weight : ℝ)
  u : Fin W.length
  v : Fin W.length
  hu : word (ℱ idx).g L (ℱ idx).bulk e.left = W.get u
  hv : word (ℱ idx).g L (ℱ idx).bulk e.right = W.get v

def varIdx {m r : Nat} (w : Fin m) (j : Fin r) : Fin (m * r) :=
  ⟨w.1 * r + j.1, by
    calc w.1 * r + j.1 < w.1 * r + r := Nat.add_lt_add_left j.2 _
      _ = (w.1 + 1) * r := (Nat.succ_mul _ _).symm
      _ ≤ m * r := Nat.mul_le_mul_right r w.2⟩

/-- Evaluation vector `x_C : Fin (W.length * r) → ℤ` of a `Counts.Cert` on word list `W`
(ZERO auxiliary absolute-value variables!). -/
def evalCountsVec {r : Nat} {L : I → Finset (Fin p)} {R : Fin r → Finset (Fin p)}
    {a : I → Nat} {b' : Fin r → Nat} {k : Nat}
    (W : List (I → Bool)) (C : Cert L R a b' (fun _ => True) k) : Fin (W.length * r) → ℤ :=
  fun q =>
    if hr : 0 < r then
      let wi : Fin W.length := ⟨q.1 / r, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.2 (Nat.mul_comm _ _))⟩
      let ji : Fin r := ⟨q.1 % r, Nat.mod_lt q.1 hr⟩
      (C.value (W.get wi) ji : ℤ)
    else 0

private lemma evalCountsVec_varIdx {r : Nat} {L : I → Finset (Fin p)} {R : Fin r → Finset (Fin p)}
    {a : I → Nat} {b' : Fin r → Nat} {k : Nat}
    (W : List (I → Bool)) (C : Cert L R a b' (fun _ => True) k)
    (w : Fin W.length) (j : Fin r) :
    evalCountsVec W C (varIdx w j) = (C.value (W.get w) j : ℤ) := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  unfold evalCountsVec varIdx
  split_ifs
  have hdiv : (w.1 * r + j.1) / r = w.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt j.2]; omega
  have hmod : (w.1 * r + j.1) % r = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  simp [hdiv, hmod]

/-- Construct the **absolute-value-free** Quotient Birkhoff–Order linear inequality base
for `(W, pqEdges, blEdges)` on `W.length * r` integer variables:
- Box bounds `0 ≤ f(w, j) ≤ k * b' j`
- Multi-graph PQ monotonicity `f(u, j) - f(v, j) ≤ 0`
- Multi-graph Birkhoff edge hyperplanes (`± ∑ birkhoffEdgeSign * (f(u, j) - f(v, j)) ≤ ± k * d_a`). -/
noncomputable def birkhoffQuotientBase {r : Nat}
    {L : I → Finset (Fin p)} {R : Fin r → Finset (Fin p)}
    {a : I → Nat} {b' : Fin r → Nat} {ι : Type}
    (ℱ : ι → TightGraphWitness L R a b') (W : List (I → Bool)) (k : Nat)
    (pqEdges : List (VerifiedPQEdge ℱ W))
    (blEdges : List (VerifiedBirkhoffEdge ℱ W)) : List (LinIneq (W.length * r)) :=
  let boxLo : List (LinIneq (W.length * r)) :=
    (List.finRange W.length).flatMap fun w =>
      (List.finRange r).map fun j =>
        ⟨fun q => if q = varIdx w j then -1 else 0, 0⟩
  let boxHi : List (LinIneq (W.length * r)) :=
    (List.finRange W.length).flatMap fun w =>
      (List.finRange r).map fun j =>
        ⟨fun q => if q = varIdx w j then 1 else 0, ((k * b' j : Nat) : ℤ)⟩
  let pqIneqs : List (LinIneq (W.length * r)) :=
    pqEdges.map fun pe =>
      ⟨fun q =>
        (if q = varIdx pe.u pe.j then 1 else 0) + (if q = varIdx pe.v pe.j then -1 else 0), 0⟩
  let blLe : List (LinIneq (W.length * r)) :=
    blEdges.map fun be =>
      ⟨fun q =>
        ∑ j : Fin r, birkhoffEdgeSign (ℱ be.idx).g (R j) be.e *
          ((if q = varIdx be.u j then 1 else 0) - (if q = varIdx be.v j then 1 else 0)),
        ((k * distance a (W.get be.u) (W.get be.v) : Nat) : ℤ)⟩
  let blGe : List (LinIneq (W.length * r)) :=
    blEdges.map fun be =>
      ⟨fun q =>
        ∑ j : Fin r, -(birkhoffEdgeSign (ℱ be.idx).g (R j) be.e) *
          ((if q = varIdx be.u j then 1 else 0) - (if q = varIdx be.v j then 1 else 0)),
        -(((k * distance a (W.get be.u) (W.get be.v) : Nat) : ℤ))⟩
  boxLo ++ boxHi ++ pqIneqs ++ blLe ++ blGe

/-- Every scale-`k` (`0 < k`) full-cube `Counts.Cert` satisfies every inequality in
`birkhoffQuotientBase`! -/
theorem countsCert_satisfies_birkhoffQuotientBase {r : Nat}
    {L : I → Finset (Fin p)} {R : Fin r → Finset (Fin p)}
    {a : I → Nat} {b' : Fin r → Nat} {ι : Type} {k : Nat} (hk : 0 < k)
    (ℱ : ι → TightGraphWitness L R a b') (W : List (I → Bool))
    (pqEdges : List (VerifiedPQEdge ℱ W))
    (blEdges : List (VerifiedBirkhoffEdge ℱ W))
    (C : Cert L R a b' (fun _ => True) k) :
    SatisfiesAll (birkhoffQuotientBase ℱ W k pqEdges blEdges) (evalCountsVec W C) := by
  intro ineq hineq
  unfold birkhoffQuotientBase at hineq
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hineq
  rcases hineq with ((((⟨w, _, ⟨j, _, rfl⟩⟩ | ⟨w, _, ⟨j, _, rfl⟩⟩) | ⟨pe, _, rfl⟩) | ⟨be, _, rfl⟩) | ⟨be, _, rfl⟩)
  · -- boxLo: -f(w, j) ≤ 0
    unfold LinIneq.Satisfied
    simp [Finset.sum_ite_eq', evalCountsVec_varIdx]
  · -- boxHi: f(w, j) ≤ k * b' j
    unfold LinIneq.Satisfied
    simp [Finset.sum_ite_eq', evalCountsVec_varIdx]
    exact_mod_cast C.bound (W.get w) trivial j
  · -- pqIneqs: f(u, j) - f(v, j) ≤ 0
    unfold LinIneq.Satisfied
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, neg_mul, zero_mul,
               Finset.sum_ite_eq', Finset.mem_univ, ite_true, evalCountsVec_varIdx]
    have hle := multiPQLe_monotone_counts hk ℱ C pe.j pe.hle
    have hleZ : (C.value (W.get pe.u) pe.j : ℤ) ≤ (C.value (W.get pe.v) pe.j : ℤ) := by exact_mod_cast hle
    linarith
  · -- blLe: ∑ s_j (f(u,j) - f(v,j)) ≤ k * d_a(u, v)
    unfold LinIneq.Satisfied
    have hswap :
        (∑ q : Fin (W.length * r),
          (∑ j : Fin r, birkhoffEdgeSign (ℱ be.idx).g (R j) be.e *
            ((if q = varIdx be.u j then (1 : ℤ) else 0) - (if q = varIdx be.v j then 1 else 0))) *
          evalCountsVec W C q) =
        ∑ j : Fin r, birkhoffEdgeSign (ℱ be.idx).g (R j) be.e *
          ((C.value (W.get be.u) j : ℤ) - (C.value (W.get be.v) j : ℤ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
                 Finset.sum_ite_eq', Finset.mem_univ, ite_true, evalCountsVec_varIdx]
    rw [hswap]
    have heq := birkhoff_edge_linearization_counts hk C (ℱ be.idx).g (ℱ be.idx).bulk
      (ℱ be.idx).hmin (ℱ be.idx).htight be.he be.hw
    rw [be.hu, be.hv] at heq
    exact le_of_eq heq
  · -- blGe: - ∑ s_j (f(u,j) - f(v,j)) ≤ -(k * d_a(u, v))
    unfold LinIneq.Satisfied
    have hswap :
        (∑ q : Fin (W.length * r),
          (∑ j : Fin r, -(birkhoffEdgeSign (ℱ be.idx).g (R j) be.e) *
            ((if q = varIdx be.u j then (1 : ℤ) else 0) - (if q = varIdx be.v j then 1 else 0))) *
          evalCountsVec W C q) =
        -(∑ j : Fin r, birkhoffEdgeSign (ℱ be.idx).g (R j) be.e *
          ((C.value (W.get be.u) j : ℤ) - (C.value (W.get be.v) j : ℤ))) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      congr 1
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
                 Finset.sum_ite_eq', Finset.mem_univ, ite_true, evalCountsVec_varIdx]
    rw [hswap]
    have heq := birkhoff_edge_linearization_counts hk C (ℱ be.idx).g (ℱ be.idx).bulk
      (ℱ be.idx).hmin (ℱ be.idx).htight be.he be.hw
    rw [be.hu, be.hv] at heq
    linarith

/-- **Quotient Birkhoff–Order to Chvátal–Flow Refutation Bridge (`birkhoffQuotient_chvatalFlow_refutes_counts`):**
ANY valid Chvátal–Gomory refutation of the absolute-value-free Quotient Birkhoff–Order base
certifies `IsEmpty (Counts.Cert L R a b' (fun _ => True) k)` for completely unrestricted full-cube
contraction maps at scale `k ≥ 1`. -/
theorem birkhoffQuotient_chvatalFlow_refutes_counts {r : Nat}
    {L : I → Finset (Fin p)} {R : Fin r → Finset (Fin p)}
    {a : I → Nat} {b' : Fin r → Nat} {ι : Type} {k : Nat} (hk : 0 < k)
    (ℱ : ι → TightGraphWitness L R a b') (W : List (I → Bool))
    (pqEdges : List (VerifiedPQEdge ℱ W))
    (blEdges : List (VerifiedBirkhoffEdge ℱ W))
    (steps : List (CGStep (W.length * r)))
    (href : ValidCGRefutation (birkhoffQuotientBase ℱ W k pqEdges blEdges) steps) :
    IsEmpty (Cert L R a b' (fun _ => True) k) :=
  ⟨fun C =>
    cgRefutation_sound href
      (evalCountsVec W C) (countsCert_satisfies_birkhoffQuotientBase hk ℱ W pqEdges blEdges C)⟩

end MultiGraphPQ

end Emergence.Reconstruction.BirkhoffQuotient
