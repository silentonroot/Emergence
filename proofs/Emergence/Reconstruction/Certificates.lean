module

public import Emergence.Reconstruction.Moves

/-! # Finite certificates for reconstruction (Phase 2, W3.2)

`entropy_cast` transfers a minimum-cut computation with natural weights, done by `decide`, to
the real-weighted model `RTGraph`.

`NonConfluent` is the smallest pair found by the W3.2 confluence test
(`experiments/reconstruction/w3_2_confluence.py`, seed 1). Both graphs have terminals
A, B, C, O, one interior vertex of degree four, and one extra terminal–terminal edge: A–C in
`g₁` and B–O in `g₂`. They are entropy equivalent. Outside Lean, both engines check that each
graph is tight and contraction-closed and has no interior vertex of degree ≤ 3, so the
candidate normal form of `src/emergence/normal_form.py` is not canonical. -/
@[expose] public section

namespace Emergence.Reconstruction

open Emergence

variable {p t b : Nat}

/-- The same graph with natural weights read as nonnegative reals. -/
def castW (g : Graph p t b Nat) : RTGraph p t b :=
  ⟨g.colour, g.edges.map fun e => ⟨e.left, e.right, (e.weight : NNReal)⟩⟩

theorem sum_cast (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (es : List (Edge t b Nat)) :
    (es.map fun e => term c X B ⟨e.left, e.right, (e.weight : NNReal)⟩).sum =
      (((es.map fun e => if sd c X B e.left = sd c X B e.right then 0 else e.weight).sum : Nat) :
        NNReal) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]
    unfold term
    split_ifs <;> simp

theorem cutWeight_cast (g : Graph p t b Nat) (X : Finset (Fin p)) (B : Finset (Fin b)) :
    (castW g).cutWeight X B = (g.cutWeight X B : NNReal) := by
  obtain ⟨c, es⟩ := g
  have h1 : (castW ⟨c, es⟩).cutWeight X B =
      (es.map fun e => term c X B ⟨e.left, e.right, (e.weight : NNReal)⟩).sum := by
    rw [castW, cutWeight_eq, List.map_map]; rfl
  have h2 : (⟨c, es⟩ : Graph p t b Nat).cutWeight X B =
      (es.map fun e => if sd c X B e.left = sd c X B e.right then 0 else e.weight).sum := by
    unfold Graph.cutWeight
    congr 1
  rw [h1, h2, sum_cast]

/-- Minimum-cut entropy commutes with the cast ℕ → ℝ≥0. -/
theorem entropy_cast (g : Graph p t b Nat) (X : Finset (Fin p)) :
    (castW g).entropy X = (g.entropy X : NNReal) := by
  apply le_antisymm
  · obtain ⟨B, hB⟩ := g.exists_min_cut X
    calc (castW g).entropy X ≤ (castW g).cutWeight X B := (castW g).entropy_le_cut X B
      _ = (g.entropy X : NNReal) := by rw [cutWeight_cast, hB]
  · obtain ⟨B, hB⟩ := (castW g).exists_min_cut X
    rw [← hB, cutWeight_cast]
    exact_mod_cast g.entropy_le_cut X B

/-- Natural-weight graphs with equal entropy functions are equivalent as `RTGraph`s. -/
theorem equiv_of_nat {t₁ b₁ t₂ b₂ : Nat} (g : Graph p t₁ b₁ Nat) (h : Graph p t₂ b₂ Nat)
    (e : ∀ X, g.entropy X = h.entropy X) : EntropyEquiv (castW g) (castW h) := by
  intro X
  rw [entropy_cast, entropy_cast, e X]

namespace NonConfluent

/-- Terminals 0, 1, 2, 3 are A, B, C, O. Interior vertex 0 is the centre. -/
def g₁ : Graph 4 4 1 Nat :=
  ⟨id, [⟨.inl 0, .inl 2, 2⟩, ⟨.inl 0, .inr 0, 6⟩, ⟨.inl 1, .inr 0, 8⟩, ⟨.inl 2, .inr 0, 4⟩,
    ⟨.inl 3, .inr 0, 8⟩]⟩

def g₂ : Graph 4 4 1 Nat :=
  ⟨id, [⟨.inl 0, .inr 0, 8⟩, ⟨.inl 1, .inl 3, 3⟩, ⟨.inl 1, .inr 0, 5⟩, ⟨.inl 2, .inr 0, 6⟩,
    ⟨.inl 3, .inr 0, 5⟩]⟩

def regions : List (Finset (Fin 4)) :=
  [{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

/-- Both graphs have the vector (8, 8, 6, 14, 10, 14, 8) in the order A, B, C, AB, AC, BC, ABC. -/
theorem vectors : regions.map g₁.entropy = [8, 8, 6, 14, 10, 14, 8] ∧
    regions.map g₂.entropy = [8, 8, 6, 14, 10, 14, 8] := by decide

theorem nat_equal : ∀ X : Finset (Fin 4), g₁.entropy X = g₂.entropy X := by decide

/-- The two graphs are entropy equivalent for every region, purifier included. -/
theorem equiv : EntropyEquiv (castW g₁) (castW g₂) := equiv_of_nat g₁ g₂ nat_equal

/-- Negative control: removing the B–O edge from `g₂` changes S(B). -/
theorem control : (⟨id, [⟨.inl 0, .inr 0, 8⟩, ⟨.inl 1, .inr 0, 5⟩, ⟨.inl 2, .inr 0, 6⟩,
    ⟨.inl 3, .inr 0, 5⟩]⟩ : Graph 4 4 1 Nat).entropy {1} ≠ g₁.entropy {1} := by decide

/-- One cut value per single-edge deletion, retaining multiplicities and forgetting edge labels. -/
def singleDeletionReadings (g : Graph p t b Nat) (X : Finset (Fin p)) : Multiset Nat :=
  Multiset.ofList <| (List.range g.edges.length).map fun i =>
    let card := { g with edges := g.edges.eraseIdx i }
    card.entropy X

/-- For the fixed W3.2 pair, reading only A after each deletion distinguishes the graphs. -/
theorem deletion_at_A :
    (∀ X : Finset (Fin 4), g₁.entropy X = g₂.entropy X) ∧
    singleDeletionReadings g₁ {0} = Multiset.ofList [2, 6, 8, 8, 8] ∧
    singleDeletionReadings g₂ {0} = Multiset.ofList [0, 8, 8, 8, 8] ∧
    singleDeletionReadings g₁ {0} ≠ singleDeletionReadings g₂ {0} := by
  exact ⟨nat_equal, by decide, by decide, by decide⟩

end NonConfluent

end Emergence.Reconstruction
