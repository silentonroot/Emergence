module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.NNReal.Defs

/-! Terminal cut entropy in the model of Bao et al., Definition 2.
Use nonnegative real weights for the static graph model and natural weights for executable fixtures.
A colour may label several terminals. The selected colours determine their sides.
Only the sides of the bulk vertices vary in the minimum. -/
@[expose] public section

namespace Emergence

abbrev Vertex (t b : Nat) := Sum (Fin t) (Fin b)

structure Edge (t b : Nat) (W : Type) where
  left : Vertex t b
  right : Vertex t b
  weight : W

structure Graph (p t b : Nat) (W : Type) where
  colour : Fin t → Fin p
  edges : List (Edge t b W)

/-- The finite graph model with nonnegative real capacities used in the static cone. -/
abbrev RTGraph (p t b : Nat) := Graph p t b NNReal

namespace Graph

variable {p t b : Nat} {W : Type} (g : Graph p t b W)

def side (region : Finset (Fin p)) (bulk : Finset (Fin b)) : Vertex t b → Bool
  | .inl v => decide (g.colour v ∈ region)
  | .inr v => decide (v ∈ bulk)

theorem side_compl (region : Finset (Fin p)) (bulk : Finset (Fin b)) (v : Vertex t b) :
    g.side regionᶜ bulkᶜ v = !g.side region bulk v := by
  cases v <;> simp [side]

variable [AddMonoid W]

def cutWeight (region : Finset (Fin p)) (bulk : Finset (Fin b)) : W :=
  (g.edges.map fun e =>
    if g.side region bulk e.left = g.side region bulk e.right then 0 else e.weight).sum

theorem cutWeight_compl (region : Finset (Fin p)) (bulk : Finset (Fin b)) :
    g.cutWeight regionᶜ bulkᶜ = g.cutWeight region bulk := by
  simp [cutWeight, side_compl]

variable [LinearOrder W]

def costs (region : Finset (Fin p)) : Finset W :=
  Finset.univ.image (g.cutWeight region)

theorem costs_nonempty (region : Finset (Fin p)) : (g.costs region).Nonempty :=
  Finset.univ_nonempty.image _

def entropy (region : Finset (Fin p)) : W :=
  (g.costs region).min' (g.costs_nonempty region)

theorem entropy_le_cut (region : Finset (Fin p)) (bulk : Finset (Fin b)) :
    g.entropy region ≤ g.cutWeight region bulk :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨bulk, Finset.mem_univ _, rfl⟩)

theorem exists_min_cut (region : Finset (Fin p)) :
    ∃ bulk, g.cutWeight region bulk = g.entropy region := by
  obtain ⟨bulk, _, h⟩ := Finset.mem_image.mp
    (Finset.min'_mem (g.costs region) (g.costs_nonempty region))
  exact ⟨bulk, h⟩

/-- Swapping both sides of a cut includes the purifier in the complementary region. -/
theorem entropy_compl (region : Finset (Fin p)) : g.entropy regionᶜ = g.entropy region := by
  have oneWay (s : Finset (Fin p)) : g.entropy sᶜ ≤ g.entropy s := by
    obtain ⟨bulk, h⟩ := g.exists_min_cut s
    calc
      g.entropy sᶜ ≤ g.cutWeight sᶜ bulkᶜ := g.entropy_le_cut _ _
      _ = g.entropy s := (g.cutWeight_compl s bulk).trans h
  exact le_antisymm (oneWay region) (by simpa using oneWay regionᶜ)

end Graph

theorem rt_purification {p t b : Nat} (g : RTGraph p t b) (region : Finset (Fin p)) :
    g.entropy regionᶜ = g.entropy region :=
  g.entropy_compl region

end Emergence
