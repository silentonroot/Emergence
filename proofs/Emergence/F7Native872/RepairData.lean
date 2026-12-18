module
public import Emergence.F7Native872.Witness
import Mathlib.Tactic.FinCases

/-! The two changed rows and the new center in the Phase XII 873-word TSV. -/
@[expose] public section
namespace Emergence.F7.Native872.RepairData
open Weighted Counts

def oldIndex : Fin 2 → Fin 872 := ![41, 42]

def extraWord (a : Fin 3) : X := fun i => (![106630, 106631, 73862] a : Nat).testBit i.val

def extraLabel : Fin 3 → Fin 24 → Nat :=
  ![![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,1,4,2],
    ![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,2,0,0,1,4,2],
    ![0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,0,0,1,4,2]]

/-- Work in small independent kernel reductions. The last block wraps around
after the last row; every index is covered by its quotient and remainder. -/
private def index (b : Fin 28) (i : Fin 32) : Fin 872 :=
  ⟨(32 * b.val + i.val) % 872, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 65536 in
private theorem slices (b : Fin 28) : ∀ i : Fin 32, ∀ a : Fin 3,
    (∀ k : Fin 2, index b i ≠ oldIndex k) →
    l1 (extraLabel a) (label (index b i)) ≤ distance alpha (extraWord a) (word (index b i)) := by
  fin_cases b <;> decide +kernel

theorem cross (a : Fin 3) (s : Fin 872) (h : ∀ k : Fin 2, s ≠ oldIndex k) :
    l1 (extraLabel a) (label s) ≤ distance alpha (extraWord a) (word s) := by
  let b : Fin 28 := ⟨s.val / 32, by have := s.isLt; omega⟩
  let i : Fin 32 := ⟨s.val % 32, Nat.mod_lt _ (by decide)⟩
  have eq : index b i = s := by
    apply Fin.ext
    change (32 * (s.val / 32) + s.val % 32) % 872 = s.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt s.isLt]
  simpa only [eq] using slices b i a (by simpa only [eq] using h)

end Emergence.F7.Native872.RepairData
