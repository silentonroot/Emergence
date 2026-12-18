module

public import Emergence.Graph
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.BigOperators.Fin

/-! The unit-coefficient case of Bao et al., Theorem 8, for coloured terminal graphs. -/
@[expose] public section

namespace Emergence.Contraction

abbrev Word (n : Nat) := Fin n → Bool

/-- The regions on one side of an inequality determine the word for each terminal colour. -/
def occurrence {p n : Nat} (regions : Fin n → Finset (Fin p)) (colour : Fin p) : Word n :=
  fun i => decide (colour ∈ regions i)

variable {p t b : Nat} (g : RTGraph p t b)

/-- The word at a vertex records its side in each chosen cut. -/
def cutWord {n : Nat} (regions : Fin n → Finset (Fin p)) (bulk : Fin n → Finset (Fin b))
    (v : Vertex t b) : Word n :=
  fun i => g.side (regions i) (bulk i) v

private theorem edge_cost {n : Nat} (x y : Word n) (weight : NNReal) :
    (∑ i, if x i = y i then 0 else weight) = hammingDist x y • weight := by
  rw [hammingDist, ← Finset.sum_const, Finset.sum_filter]
  simp

/-- Count crossings first by cut, then by edge. Each differing bit charges the edge once. -/
theorem sum_cutWeight {n : Nat} (regions : Fin n → Finset (Fin p))
    (bulk : Fin n → Finset (Fin b)) :
    ∑ i, g.cutWeight (regions i) (bulk i) =
      (g.edges.map fun e =>
        hammingDist (cutWord g regions bulk e.left) (cutWord g regions bulk e.right) • e.weight).sum := by
  unfold Graph.cutWeight
  induction g.edges with
  | nil => simp
  | cons e edges ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [← edge_cost]
    rfl

/-- Boundary agreement and Hamming non-expansion give an inequality on every finite graph.
The output entropy sum is on the left of ≤. All entropy coefficients are one. -/
theorem sound {m n : Nat} (inputs : Fin m → Finset (Fin p)) (outputs : Fin n → Finset (Fin p))
    (f : Word m → Word n)
    (contracts : ∀ x y, hammingDist (f x) (f y) ≤ hammingDist x y)
    (boundary : ∀ c, f (occurrence inputs c) = occurrence outputs c) :
    ∑ j, g.entropy (outputs j) ≤ ∑ i, g.entropy (inputs i) := by
  choose bulk minimal using fun i => g.exists_min_cut (inputs i)
  let x := cutWord g inputs bulk
  let mapped (j : Fin n) := Finset.univ.filter fun v : Fin b => f (x (.inr v)) j = true
  have mapped_word (v : Vertex t b) : cutWord g outputs mapped v = f (x v) := by
    funext j
    cases v with
    | inl v => exact (congrFun (boundary (g.colour v)) j).symm
    | inr v => simp [cutWord, Graph.side, mapped]
  calc
    (∑ j, g.entropy (outputs j)) ≤ ∑ j, g.cutWeight (outputs j) (mapped j) :=
      Finset.sum_le_sum fun j _ => g.entropy_le_cut _ _
    _ ≤ ∑ i, g.cutWeight (inputs i) (bulk i) := by
      rw [sum_cutWeight, sum_cutWeight]
      simp_rw [mapped_word]
      induction g.edges with
      | nil => exact le_rfl
      | cons e es ih =>
        exact add_le_add (nsmul_le_nsmul_left (zero_le : 0 ≤ e.weight) (contracts (x e.left) (x e.right))) ih
    _ = ∑ i, g.entropy (inputs i) := Finset.sum_congr rfl fun i _ => minimal i

end Emergence.Contraction
