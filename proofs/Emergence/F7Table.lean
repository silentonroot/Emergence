module

public import Emergence.F7Native872.Columns

/-! # Finite column-encoded certificates for native F7

Bit `s` in a column describes row `s`. Each input has one column. Each output
coordinate is a list of binary columns whose sum gives its count. A zero
comparison mask for every source row certifies all pairs of rows. -/

@[expose] public section
namespace Emergence.F7

structure Table (n : Nat) where
  input : Fin 20 → Nat
  output : Fin 24 → List Nat
  pinIndex : Fin 8 → Fin n

namespace Table
open Weighted Counts
variable {n : Nat}

def word (T : Table n) (s : Fin n) : X := fun i => (T.input i).testBit s.val

def count (s : Fin n) (cols : List Nat) : Nat := (cols.map fun c => (c.testBit s.val).toNat).sum

def label (T : Table n) (s : Fin n) (j : Fin 24) : Nat := count s (T.output j)

def domain (T : Table n) (x : X) : Prop := ∃ s, T.word s = x

def inputColumns (T : Table n) : List Nat :=
  (List.ofFn fun i => List.replicate (alpha i) (T.input i)).flatten

def outputColumns (T : Table n) : List Nat := (List.ofFn T.output).flatten

def disagree (n anchor column : Nat) : Nat :=
  if column.testBit anchor then (2^n - 1) ^^^ column else column

/-- Bit `t` records whether the output column distance to row `t` exceeds the
weighted input distance. Only bits at indices below the table size are used. -/
def rowMask (T : Table n) (anchor : Nat) : Nat :=
  Native872.greaterCols (Native872.sumColumns (T.outputColumns.map (disagree n anchor)))
    (Native872.sumColumns (T.inputColumns.map (disagree n anchor))) 0

structure Checked (T : Table n) : Prop where
  rows : ∀ s : Fin n, T.rowMask s.val = 0
  widths : ∀ j, (T.output j).length = beta j
  pinWords : ∀ c, T.word (T.pinIndex c) = pin L c
  pinLabels : ∀ c j, T.label (T.pinIndex c) j = if pin R c j then beta j else 0

private def different (s t : Fin n) (c : Nat) : Nat :=
  if c.testBit s.val = c.testBit t.val then 0 else 1

private theorem disagree_bit (s t : Fin n) (c : Nat) :
    ((disagree n s.val c).testBit t.val).toNat = different s t c := by
  have hm : (2^n - 1 : Nat).testBit t.val = true :=
    (Nat.testBit_two_pow_sub_one n t.val).trans (decide_eq_true t.isLt)
  unfold disagree different
  cases hs : c.testBit s.val <;> cases ht : c.testBit t.val <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.testBit_xor, hm, ht] <;> rfl

private theorem block_dist (s t : Fin n) (cs : List Nat) :
    Nat.dist (count s cs) (count t cs) ≤ (cs.map (different s t)).sum := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    let a := (c.testBit s.val).toNat
    let b := (c.testBit t.val).toNat
    change Nat.dist (a + count s cs) (b + count t cs) ≤ different s t c + _
    calc
      _ ≤ Nat.dist (a + count s cs) (b + count s cs) +
          Nat.dist (b + count s cs) (b + count t cs) := Nat.dist.triangle_inequality _ _ _
      _ = Nat.dist a b + Nat.dist (count s cs) (count t cs) := by
        rw [Nat.dist_add_add_right, Nat.dist_add_add_left]
      _ ≤ _ := Nat.add_le_add (by
        dsimp [a, b, different]
        cases c.testBit s.val <;> cases c.testBit t.val <;> decide) ih

private theorem grouped {k : Nat} (blocks : Fin k → List Nat) (f : Nat → Nat) :
    ((List.ofFn blocks).flatten.map f).sum = ∑ i, ((blocks i).map f).sum := by
  simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

private theorem decode (s t : Fin n) (ls : List Nat) :
    ((ls.map (disagree n s.val)).map (fun c => (c.testBit t.val).toNat)).sum =
      (ls.map (different s t)).sum := by
  simp only [List.map_map]
  congr 2
  funext c
  exact disagree_bit s t c

private theorem input_distance (T : Table n) (s t : Fin n) :
    (T.inputColumns.map (different s t)).sum = distance alpha (T.word s) (T.word t) := by
  rw [inputColumns, grouped]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.map_replicate, List.sum_replicate_nat, different, word]
  split <;> rename_i h <;> simp [h]

/-- Decode a zero comparison mask at one anchor into its native contraction inequalities. -/
theorem pair_of_row (T : Table n) (s t : Fin n) (h : T.rowMask s.val = 0) :
    l1 (T.label s) (T.label t) ≤ distance alpha (T.word s) (T.word t) := by
  have hb := Native872.le_of_columns _ _ h t.val
  rw [decode s t, decode s t, input_distance] at hb
  apply LE.le.trans _ hb
  rw [outputColumns, grouped]
  exact Finset.sum_le_sum fun j _ => block_dist s t (T.output j)

private theorem count_bound (s : Fin n) (cs : List Nat) : count s cs ≤ cs.length := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih =>
    change (c.testBit s.val).toNat + count s cs ≤ cs.length + 1
    cases c.testBit s.val <;> simp <;> omega

/-- Off the declared domain choose zero. On it choose any indexed row above the word. -/
noncomputable def value (T : Table n) (x : X) : Fin 24 → Nat := by
  classical
  exact if hx : T.domain x then T.label hx.choose else fun _ => 0

private theorem value_word (T : Table n) (h : T.Checked) (s : Fin n) :
    T.value (T.word s) = T.label s := by
  classical
  have hx : T.domain (T.word s) := ⟨s, rfl⟩
  simp only [value, dite_eq_left hx]
  have hp := T.pair_of_row hx.choose s (h.rows hx.choose)
  rw [hx.choose_spec] at hp
  simp only [distance, ite_true, Finset.sum_const_zero] at hp
  funext j
  apply Nat.eq_of_dist_eq_zero
  apply Nat.eq_zero_of_le_zero
  exact (Finset.single_le_sum (fun k _ =>
    Nat.zero_le (Nat.dist (T.label hx.choose k) (T.label s k))) (Finset.mem_univ j)).trans hp

/-- Checked input and output columns give a pinned count certificate at scale one. -/
noncomputable def certificate (T : Table n) (h : T.Checked) :
    Cert L R alpha beta T.domain 1 where
  value := T.value
  pin_mem c := ⟨T.pinIndex c, h.pinWords c⟩
  bound x hx j := by
    obtain ⟨s, rfl⟩ := hx
    rw [value_word T h, one_mul, ← h.widths]
    exact count_bound s (T.output j)
  boundary c j := by
    rw [← h.pinWords c, value_word T h, one_mul]
    exact h.pinLabels c j
  contracts x hx y hy := by
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    rw [value_word T h, value_word T h, one_mul]
    exact T.pair_of_row s t (h.rows s)

/-- The count certificate recovers every displayed row, including coincident input words. -/
theorem certificate_labels (T : Table n) (h : T.Checked) (s : Fin n) :
    (T.certificate h).value (T.word s) = T.label s :=
  value_word T h s

end Table
end Emergence.F7
