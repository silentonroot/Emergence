module
public import Emergence.F7
@[expose] public section
namespace Emergence.F7.Native872

/-- Decode the bits belonging to a single target, in little-endian order. -/
def colValue (t : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (a.testBit t).toNat + 2 * colValue t as

/-- Parallel binary increment, propagating carry only on targets needing it. -/
def addColumn (x : Nat) : List Nat → List Nat
  | [] => if x = 0 then [] else [x]
  | a :: as => if x = 0 then a :: as else (a ^^^ x) :: addColumn (a &&& x) as

theorem value_add (t x : Nat) (as : List Nat) :
    colValue t (addColumn x as) = (x.testBit t).toNat + colValue t as := by
  induction as generalizing x with
  | nil =>
    by_cases hx : x = 0 <;> simp [addColumn, colValue, hx]
  | cons a as ih =>
    by_cases hx : x = 0
    · simp [hx, addColumn]
    · simp only [addColumn, ite_eq_right hx, colValue, ih, Nat.testBit_and, Nat.testBit_xor]
      cases a.testBit t <;> cases x.testBit t <;> simp ; omega

def sumColumns (cs : List Nat) := cs.foldr addColumn []

theorem value_sum (t : Nat) (cs : List Nat) :
    colValue t (sumColumns cs) = (cs.map fun c => (c.testBit t).toNat).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact (value_add t c (sumColumns cs)).trans (congrArg (_ + ·) ih)

/-- Update an unsigned comparison using the next, more significant pair of bits. -/
def nextBit (x y prev : Nat) : Nat :=
  let diff := x ^^^ y
  (x &&& diff) ||| (prev ^^^ (prev &&& diff))

private theorem nextBit_spec (t x y prev : Nat) :
    (nextBit x y prev).testBit t =
      if x.testBit t = y.testBit t then prev.testBit t else x.testBit t := by
  simp only [nextBit, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit t <;> cases y.testBit t <;> cases prev.testBit t <;> rfl

def greaterCols : List Nat → List Nat → Nat → Nat
  | [], [], prev => prev
  | [], y :: ys, prev => greaterCols [] ys (nextBit 0 y prev)
  | x :: xs, [], prev => greaterCols xs [] (nextBit x 0 prev)
  | x :: xs, y :: ys, prev => greaterCols xs ys (nextBit x y prev)
termination_by xs ys _ => xs.length + ys.length

theorem greater_spec (t : Nat) (xs ys : List Nat) (prev : Nat) :
    (greaterCols xs ys prev).testBit t = true ↔
      colValue t ys < colValue t xs ∨ (colValue t ys = colValue t xs ∧ prev.testBit t = true) := by
  induction xs, ys, prev using greaterCols.induct with
  | case1 prev => simp [greaterCols, colValue]
  | case2 y ys prev ih =>
    rw [greaterCols, ih, nextBit_spec]
    simp only [colValue, Nat.zero_testBit]
    cases y.testBit t <;> cases prev.testBit t <;> simp
  | case3 x xs prev ih =>
    rw [greaterCols, ih, nextBit_spec]
    simp only [colValue, Nat.zero_testBit]
    cases x.testBit t <;> cases prev.testBit t <;> simp <;> omega
  | case4 x xs y ys prev ih =>
    rw [greaterCols, ih, nextBit_spec]
    simp only [colValue]
    cases x.testBit t <;> cases y.testBit t <;> cases prev.testBit t <;> simp <;> omega

theorem le_of_columns (lhs rhs : List Nat)
    (h : greaterCols (sumColumns lhs) (sumColumns rhs) 0 = 0) (t : Nat) :
    (lhs.map fun c => (c.testBit t).toNat).sum ≤ (rhs.map fun c => (c.testBit t).toNat).sum := by
  rw [← value_sum, ← value_sum]
  by_contra! hgt
  have hb := (greater_spec t _ _ 0).2 (Or.inl hgt)
  simp [h] at hb

end Emergence.F7.Native872
