module

public import Emergence.Contraction
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! Monogamy of mutual information, Bao et al. (2015), Theorem 8 and Table 2. -/
@[expose] public section

namespace Emergence.MMI

open Contraction

/-- Table 2 in printed order. Columns are AB, BC, AC on input and A, B, C, ABC on output. -/
def table (x : Word 3) : Word 4 :=
  match x 0, x 1, x 2 with
  | false, false, false => ![false, false, false, false]
  | false, false, true  => ![false, false, false, true]
  | false, true,  false => ![false, false, false, true]
  | false, true,  true  => ![false, false, true,  true]
  | true,  false, false => ![false, false, false, true]
  | true,  false, true  => ![true,  false, false, true]
  | true,  true,  false => ![false, true,  false, true]
  | true,  true,  true  => ![false, false, false, true]

theorem table_contracts :
    ∀ x y, hammingDist (table x) (table y) ≤ hammingDist x y := by decide

/-- For disjoint regions a terminal belongs to at most one of A, B and C.
The all-false pattern covers the purifier and every unused colour. -/
def BoundaryCorrect (f : Word 3 → Word 4) : Prop :=
  ∀ a b c : Bool, ¬ (a = true ∧ b = true) → ¬ (a = true ∧ c = true) →
    ¬ (b = true ∧ c = true) →
    f ![a || b, b || c, a || c] = ![a, b, c, a || b || c]

theorem table_boundary : BoundaryCorrect table := by unfold BoundaryCorrect; decide

/-- MMI for arbitrary disjoint sets of terminal colours and nonnegative real edge weights. -/
theorem inequality {p t b : Nat} (g : RTGraph p t b) (A B C : Finset (Fin p))
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    g.entropy A + g.entropy B + g.entropy C + g.entropy (A ∪ B ∪ C) ≤
      g.entropy (A ∪ B) + g.entropy (B ∪ C) + g.entropy (A ∪ C) := by
  let inputs := ![A ∪ B, B ∪ C, A ∪ C]
  let outputs := ![A, B, C, A ∪ B ∪ C]
  have boundary (k : Fin p) : table (occurrence inputs k) = occurrence outputs k := by
    let a := decide (k ∈ A)
    let b := decide (k ∈ B)
    let c := decide (k ∈ C)
    have hin : occurrence inputs k = ![a || b, b || c, a || c] := by
      funext i
      fin_cases i <;> simp [occurrence, inputs, a, b, c]
    have hout : occurrence outputs k = ![a, b, c, a || b || c] := by
      funext i
      fin_cases i <;> simp [occurrence, outputs, a, b, c, Bool.or_assoc]
    rw [hin, hout]
    apply table_boundary
    · simpa [a, b] using (fun h => Finset.disjoint_left.mp hAB h.1 h.2 : ¬ (k ∈ A ∧ k ∈ B))
    · simpa [a, c] using (fun h => Finset.disjoint_left.mp hAC h.1 h.2 : ¬ (k ∈ A ∧ k ∈ C))
    · simpa [b, c] using (fun h => Finset.disjoint_left.mp hBC h.1 h.2 : ¬ (k ∈ B ∧ k ∈ C))
  simpa [inputs, outputs, Fin.sum_univ_succ, add_assoc] using
    Contraction.sound g inputs outputs table table_contracts boundary

end Emergence.MMI
