module
public import Emergence.F7Table
import Mathlib.Order.Fin.Basic

/-! # Checking distinct table words by simultaneous comparison of adjacent rows -/

@[expose] public section
namespace Emergence.F7.Table
open Native872

/-- Bit t compares the input mask at t+1 to that at t. Mask off the last row. -/
def orderMask {n : Nat} (T : Table (n + 1)) : Nat :=
  let cs := List.ofFn T.input
  greaterCols (cs.map (fun c => c >>> 1)) cs 0 &&& (2 ^ n - 1)

private theorem shifted (t : Nat) (cs : List Nat) :
    colValue t (cs.map (fun c => c >>> 1)) = colValue (t+1) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, colValue, Nat.testBit_shiftRight, Nat.add_comm 1 t, ih]

private def asNat (bits : List Bool) : Nat := bits.foldr (fun b r => b.toNat + 2 * r) 0

private theorem decode (t : Nat) (cs : List Nat) :
    colValue t cs = asNat (cs.map (fun c => c.testBit t)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact congrArg (fun n => (c.testBit t).toNat + 2 * n) ih

/-- The set comparison bits certify that adjacent masks increase strictly.
Thus no two indexed inputs coincide. -/
theorem injective_of_orderMask {n : Nat} (T : Table (n + 1))
    (h : T.orderMask = 2 ^ n - 1) : Function.Injective T.word := by
  let cs := List.ofFn T.input
  have ordered : StrictMono (fun s : Fin (n+1) => colValue s.val cs) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hm : (2^n - 1 : Nat).testBit i.val = true :=
      (Nat.testBit_two_pow_sub_one n i.val).trans (decide_eq_true i.isLt)
    have hi := congrArg (fun k : Nat => k.testBit i.val) h
    change (greaterCols (cs.map (fun c => c >>> 1)) cs 0 &&& (2^n-1)).testBit i.val =
      (2^n-1 : Nat).testBit i.val at hi
    rw [Nat.testBit_and, hm, Bool.and_true] at hi
    have ht := (greater_spec i.val _ cs 0).mp hi
    change colValue i.val cs < colValue (i.val + 1) cs
    simpa only [shifted, Nat.zero_testBit, Bool.false_eq_true, and_false, or_false] using ht
  intro a b eq
  apply ordered.injective
  show colValue a.val cs = colValue b.val cs
  rw [decode, decode]
  apply congrArg asNat
  simp only [cs, List.map_ofFn]
  exact congrArg List.ofFn eq

end Emergence.F7.Table
