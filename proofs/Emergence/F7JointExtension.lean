module
public import Emergence.F7

/-! A fixed restriction on the eight pins and six auxiliary words. Either
additional word can be added separately. Their prescribed neighbourhoods
are incompatible with a simultaneous extension at scale one. -/
@[expose] public section
namespace Emergence.F7.Joint
open Weighted Counts
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def masks : Fin 16 → ℕ := ![15367, 445561, 979841, 742810, 1010274, 894636, 1022292, 0, 365066, 885258, 888842, 366090, 886282, 890442, 889354, 890378]
def label : Fin 16 → Fin 24 → ℕ := ![
  ![0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 3, 0, 0, 0, 0, 2],
  ![3, 0, 0, 0, 0, 0, 2, 0, 0, 3, 3, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 4, 2],
  ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 1, 3, 1, 1, 0, 4, 2],
  ![0, 0, 3, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 3, 0, 1, 0, 1, 0, 1, 1, 1, 4, 2],
  ![0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 1, 0, 3, 1, 0, 1, 4, 2],
  ![0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 3, 0, 3, 0, 1, 1, 0, 1, 1, 1, 4, 2],
  ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 3, 0, 1, 0, 0, 3, 0, 1, 1, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 4, 2],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 4, 2]]

def word (i : Fin 16) : X := fun j => (masks i).testBit j.val
def pinIndex (c : Fin 8) : Fin 16 := c.castLE (by decide)
def base (x : X) := ∃ i : Fin 16, i.val < 14 ∧ word i = x
def target (s : Bool) : Fin 16 := if s then 15 else 14
def patch (s : Bool) (x : X) := base x ∨ x = word (target s)
def agrees (f : X → Fin 24 → ℕ) := ∀ i : Fin 16, i.val < 14 → f (word i) = label i

private theorem pinWord (c : Fin 8) : word (pinIndex c) = pin L c := by
  funext j
  revert c j
  decide +kernel

private theorem pinLabel (c : Fin 8) (j : Fin 24) :
    label (pinIndex c) j = if pin R c j then beta j else 0 := by
  revert c j
  decide +kernel

private theorem bounds (i : Fin 16) (j : Fin 24) : label i j ≤ beta j := by
  revert i j
  decide +kernel

private theorem pairs (i j : Fin 16) :
    i.val < 14 ∨ j.val < 14 ∨ i = j →
    l1 (label i) (label j) ≤ distance alpha (word i) (word j) := by
  revert i j
  decide +kernel

private theorem inj : Function.Injective word := by
  intro i j h
  have check : ∀ a b : Fin 16, (∀ k : Fin 20, word a k = word b k) → a = b := by
    decide +kernel
  exact check i j (congrFun h)

open Classical in
noncomputable def val (x : X) : Fin 24 → ℕ :=
  if h : ∃ i, word i = x then label h.choose else 0

theorem val_word (i : Fin 16) : val (word i) = label i := by
  have h : ∃ j, word j = word i := ⟨i,rfl⟩
  unfold val
  rw [dite_eq_left h, inj h.choose_spec]

theorem separate (s : Bool) : ∃ C : Cert L R alpha beta (patch s) 1, agrees C.value := by
  have row : ∀ x, patch s x → ∃ i, (i.val < 14 ∨ i = target s) ∧ word i = x := by
    rintro x (⟨i,hi,e⟩|e)
    · exact ⟨i,Or.inl hi,e⟩
    · exact ⟨_,Or.inr rfl,e.symm⟩
  refine ⟨⟨val, fun c => Or.inl ⟨pinIndex c,c.isLt.trans_le (by decide),pinWord c⟩,
    ?_, ?_, ?_⟩, fun i _ => val_word i⟩
  · intro x hx j
    obtain ⟨i,_,rfl⟩ := row _ hx
    rw [val_word, one_mul]
    exact bounds i j
  · intro c j
    rw [← pinWord c, val_word, pinLabel, one_mul]
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := row _ hx
    obtain ⟨j,hj,rfl⟩ := row _ hy
    rw [val_word, val_word, one_mul]
    apply pairs
    exact hi.elim Or.inl (fun a => Or.inr (hj.elim Or.inl (fun b => Or.inr (a.trans b.symm))))

def first (s : Bool) : Fin 16 := if s then 11 else 8
def second (s : Bool) : Fin 16 := if s then 12 else 9
def third (s : Bool) : Fin 16 := if s then 13 else 10

def useSecond (s : Bool) (j : Fin 24) : Bool :=
  j == 21 || j == (if s then 15 else 20)

def cost (s : Bool) (j : Fin 24) : ℕ :=
  Nat.dist (label (if useSecond s j then first s else second s) j) (label (third s) j)

private theorem median (s : Bool) (j : Fin 24) :
    label (target s) j = label (if useSecond s j then second s else first s) j := by
  revert s j
  decide +kernel

theorem lower (s : Bool) (v : Fin 24 → ℕ) :
    l1 v (label (target s)) + 5 ≤
    l1 v (label (first s)) + l1 v (label (second s)) + l1 v (label (third s)) := by
  have hc : ∑ j, cost s j = 5 := by revert s; decide +kernel
  rw [← hc]
  simp only [l1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have tri (a b : ℕ) : Nat.dist a b ≤ Nat.dist (v j) a + Nat.dist (v j) b := by
    rw [Nat.dist_comm (v j) a]
    exact Nat.dist.triangle_inequality _ _ _
  rw [median]
  unfold cost
  split
  · exact (Nat.add_le_add_left (tri _ _) _).trans_eq (by ac_rfl)
  · exact (Nat.add_le_add_left (tri _ _) _).trans_eq (by ac_rfl)

theorem forced {D : X → Prop} (C : Cert L R alpha beta D 1) (h : agrees C.value)
    (hb : ∀ x, base x → D x) (s : Bool) (hs : D (word (target s))) :
    C.value (word (target s)) = label (target s) := by
  let v := C.value (word (target s))
  have edge (i : Fin 16) (hi : i.val < 14) :
      l1 v (label i) ≤ distance alpha (word (target s)) (word i) := by
    rw [← h i hi]
    exact (C.contracts _ hs _ (hb _ ⟨i,hi,rfl⟩)).trans_eq (one_mul _)
  have cert : (first s).val < 14 ∧ (second s).val < 14 ∧ (third s).val < 14 ∧
      distance alpha (word (target s)) (word (first s)) +
      distance alpha (word (target s)) (word (second s)) +
      distance alpha (word (target s)) (word (third s)) = 5 := by
    have all : ∀ t : Bool, (first t).val < 14 ∧ (second t).val < 14 ∧ (third t).val < 14 ∧
        distance alpha (word (target t)) (word (first t)) +
        distance alpha (word (target t)) (word (second t)) +
        distance alpha (word (target t)) (word (third t)) = 5 := by decide +kernel
    exact all s
  obtain ⟨ha,hj,hk,he⟩ := cert
  have bound := (lower s v).trans ((Nat.add_le_add
    (Nat.add_le_add (edge _ ha) (edge _ hj)) (edge _ hk)).trans_eq he)
  have hz : l1 v (label (target s)) ≤ 0 :=
    Nat.le_of_add_le_add_right (bound.trans_eq (Nat.zero_add 5).symm)
  funext j
  apply Nat.eq_of_dist_eq_zero
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun i =>
    Nat.dist (v i) (label (target s) i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hz)

theorem no_joint {D : X → Prop} (C : Cert L R alpha beta D 1)
    (hb : ∀ x, base x → D x) (ht : ∀ s, D (word (target s))) : ¬ agrees C.value := by
  intro h
  have e := C.contracts _ (ht false) _ (ht true)
  rw [forced C h hb false (ht false), forced C h hb true (ht true), one_mul] at e
  exact (by decide +kernel : ¬ l1 (label (target false)) (label (target true)) ≤
    distance alpha (word (target false)) (word (target true))) e

theorem two_word_obstruction :
    (∀ s, ∃ C : Cert L R alpha beta (patch s) 1, agrees C.value) ∧
    ¬ ∃ C : Cert L R alpha beta (fun x => patch false x ∨ patch true x) 1, agrees C.value := by
  refine ⟨separate, ?_⟩
  rintro ⟨C,h⟩
  exact no_joint C (fun _ hx => Or.inl (Or.inl hx)) (fun s => by
    cases s
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)) h

end Emergence.F7.Joint
