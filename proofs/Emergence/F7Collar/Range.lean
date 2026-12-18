module
public import Emergence.F7Collar.Data

@[expose] public section
namespace Emergence.F7.Collar

abbrev InRange (start count : Nat) : Prop := ∀ i : Fin count, table.rowMask (start + i.val) = 0

theorem combine {start m n : Nat} (left : InRange start m) (right : InRange (start + m) n) :
    InRange start (m + n) := by
  intro i
  by_cases h : i.val < m
  · exact left ⟨i.val, h⟩
  · have hi := i.isLt
    have r := right ⟨i.val - m, by omega⟩
    simpa only [Fin.val_mk, show start + m + (i.val - m) = start + i.val by omega] using r

end Emergence.F7.Collar
