module
public import Emergence.F7Native872.Checks

/-! # Native, scale-one F7 witness on the 872 indexed input words

Each source column is a bit set indexed by row. Summing the output columns
inside a block recovers an integer count. -/
@[expose] public section
namespace Emergence.F7.Native872
open Weighted Counts

set_option exponentiation.threshold 1024

def word (s : Fin 872) : X := fun i => (inputCol i).testBit s.val

def count (s : Fin 872) (cols : List Nat) : Nat :=
  (cols.map fun c => (c.testBit s.val).toNat).sum

def label (s : Fin 872) (j : Fin 24) : Nat := count s (outputCols j)

def domain (x : X) : Prop := ∃ s, word s = x

private def diffBit (s t : Fin 872) (c : Nat) : Nat :=
  if c.testBit s.val = c.testBit t.val then 0 else 1

private theorem disagree_bit (s t : Fin 872) (c : Nat) :
    ((disagree s.val c).testBit t.val).toNat = diffBit s t c := by
  have hm : (2^872 - 1 : Nat).testBit t.val = true :=
    (Nat.testBit_two_pow_sub_one 872 t.val).trans (decide_eq_true t.isLt)
  unfold disagree diffBit
  cases hs : c.testBit s.val <;> cases ht : c.testBit t.val <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.testBit_xor, hm, ht] <;> rfl

private theorem block_dist (s t : Fin 872) (cols : List Nat) :
    Nat.dist (count s cols) (count t cols) ≤ (cols.map (diffBit s t)).sum := by
  induction cols with
  | nil => change Nat.dist 0 0 ≤ 0; decide
  | cons c cs ih =>
    let a := (c.testBit s.val).toNat
    let b := (c.testBit t.val).toNat
    change Nat.dist (a + count s cs) (b + count t cs) ≤ diffBit s t c + _
    calc
      _ ≤ Nat.dist (a + count s cs) (b + count s cs) +
          Nat.dist (b + count s cs) (b + count t cs) := Nat.dist.triangle_inequality _ _ _
      _ = Nat.dist a b + Nat.dist (count s cs) (count t cs) := by
        rw [Nat.dist_add_add_right, Nat.dist_add_add_left]
      _ ≤ _ := Nat.add_le_add (by
        dsimp [a, b, diffBit]
        cases c.testBit s.val <;> cases c.testBit t.val <;> decide) ih

private theorem grouped {n : Nat} (cs : Fin n → List Nat) (f : Nat → Nat) :
    ((List.ofFn cs).flatten.map f).sum = ∑ i, ((cs i).map f).sum := by
  simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]

private theorem decode (s t : Fin 872) (ls : List Nat) :
    ((ls.map (disagree s.val)).map (fun c => (c.testBit t.val).toNat)).sum =
      (ls.map (diffBit s t)).sum := by
  simp only [List.map_map]
  congr 2
  funext c
  exact disagree_bit s t c

private theorem out_bound (s t : Fin 872) :
    l1 (label s) (label t) ≤ (outputList.map (diffBit s t)).sum := by
  rw [outputList, grouped]
  exact Finset.sum_le_sum fun j _ => block_dist s t (outputCols j)

private theorem input_dist (s t : Fin 872) :
    (inputList.map (diffBit s t)).sum = distance alpha (word s) (word t) := by
  rw [inputList, grouped]
  apply Finset.sum_congr rfl
  intro i _
  simp only [List.map_replicate, List.sum_replicate_nat, diffBit, word]
  split <;> rename_i h <;> simp [h]

private theorem count_bound (s : Fin 872) (cols : List Nat) : count s cols ≤ cols.length := by
  induction cols with
  | nil => exact le_rfl
  | cons c cs ih =>
    change (c.testBit s.val).toNat + count s cs ≤ cs.length + 1
    cases c.testBit s.val <;> simp <;> omega

private theorem widths (j : Fin 24) : (outputCols j).length = beta j := by revert j; decide

private theorem pair_of_check (s t : Fin 872)
    (h : greaterCols (sumColumns (outputList.map (disagree s.val)))
                     (sumColumns (inputList.map (disagree s.val))) 0 = 0) :
    l1 (label s) (label t) ≤ distance alpha (word s) (word t) := by
  have hb := le_of_columns _ _ h t.val
  rw [decode s t, decode s t, input_dist] at hb
  exact (out_bound s t).trans hb

set_option maxRecDepth 20000 in
theorem pin_word (c : Fin 8) : word (pinRow c) = pin L c := by
  funext i
  revert c i
  decide +kernel

set_option maxRecDepth 20000 in
private theorem pin_label (c : Fin 8) (j : Fin 24) :
    label (pinRow c) j = if pin R c j then beta j else 0 := by
  revert c j
  decide +kernel

/-- Choose an indexed row over a given input word. Equal input words have equal
labels by the checked contraction bound, so the choice is immaterial. -/
noncomputable def value (x : X) : Fin 24 → Nat := by
  classical
  exact if h : domain x then label h.choose else fun _ => 0

private theorem value_of_pair
    (hp : ∀ s t : Fin 872, l1 (label s) (label t) ≤ distance alpha (word s) (word t))
    (s : Fin 872) : value (word s) = label s := by
  classical
  have hx : domain (word s) := ⟨s, rfl⟩
  simp only [value, dite_eq_left hx]
  have h := hp hx.choose s
  rw [hx.choose_spec] at h
  simp only [distance, ite_true, Finset.sum_const_zero] at h
  funext j
  apply Nat.eq_of_dist_eq_zero
  apply Nat.eq_zero_of_le_zero
  exact (Finset.single_le_sum (fun k _ => Nat.zero_le (Nat.dist (label hx.choose k) (label s k)))
    (Finset.mem_univ j)).trans h

/-- Every pair of native rows satisfies the original weighted input distance
bound, with its 24 output counts compared in L1. -/
theorem pair_bound (s t : Fin 872) :
    l1 (label s) (label t) ≤ distance alpha (word s) (word t) :=
  pair_of_check s t (row_bound s)

/-- An integer certificate at scale one on the recorded input words. -/
noncomputable def certificate : Cert L R alpha beta domain 1 where
  value := value
  pin_mem c := ⟨pinRow c, pin_word c⟩
  bound x hx j := by
    obtain ⟨s, rfl⟩ := hx
    rw [value_of_pair pair_bound, one_mul, ← widths]
    exact count_bound s (outputCols j)
  boundary c j := by
    rw [← pin_word c, value_of_pair pair_bound, one_mul]
    exact pin_label c j
  contracts x hx y hy := by
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    rw [value_of_pair pair_bound, value_of_pair pair_bound, one_mul]
    exact pair_bound s t

/-- Each indexed label in the table is the certificate value at its recorded word. -/
theorem certificate_labels (s : Fin 872) : certificate.value (word s) = label s :=
  value_of_pair pair_bound s

end Emergence.F7.Native872
