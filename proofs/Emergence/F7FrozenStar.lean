module

public import Emergence.F7

/-! # A nonextendible four-neighbor labeling at F7 scale one

The twelve labeled words are the rows of `certificates/f7/full/f7-p11-star12.tsv`,
reordered as the four neighbors followed by the eight pins A through O. Input
coordinate zero is the least significant bit of the mask. -/

@[expose] public section
namespace Emergence.F7.FrozenStar
open Weighted Counts

def bits (mask : Nat) : X := fun i => mask.testBit i.val

def masks : Fin 12 → Nat :=
  ![24664, 17496, 9304, 549976, 15367, 445561, 979841, 742810, 1010274, 894636, 1022292, 0]

def word (s : Fin 12) : X := bits (masks s)
def center : X := bits 25688

def label : Fin 12 → Fin 24 → Nat :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,4,2],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,1,4,2],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,1,4,2],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,1,0,1,4,2],
    ![0,0,0,0,0,0,2,2,2,0,0,0,0,0,0,1,1,1,3,0,0,0,0,2],
    ![3,0,0,0,0,0,2,0,0,3,3,0,0,0,0,1,1,0,0,1,1,1,4,2],
    ![0,2,0,0,0,0,0,0,0,0,0,3,3,0,0,0,0,1,3,1,1,0,4,2],
    ![0,0,3,0,0,0,0,2,0,0,0,3,0,3,0,1,0,1,0,1,1,1,4,2],
    ![0,0,0,2,0,0,0,0,0,3,0,0,0,0,3,0,1,0,3,1,0,1,4,2],
    ![0,0,0,0,3,0,0,0,2,0,0,0,3,0,3,0,1,1,0,1,1,1,4,2],
    ![0,0,0,0,0,2,0,0,0,0,3,0,0,3,0,1,0,0,3,0,1,1,4,2],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

def domain (x : X) : Prop := ∃ s, word s = x

def pinRow (c : Fin 8) : Fin 12 := ⟨c.val + 4, Nat.add_lt_add_right c.isLt 4⟩
def neighbor (i : Fin 4) : Fin 12 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

set_option maxRecDepth 10000 in
theorem pin_word (c : Fin 8) : word (pinRow c) = pin L c := by
  funext i
  revert c i
  decide

set_option maxRecDepth 10000 in
private theorem pin_label (c : Fin 8) (j : Fin 24) :
    label (pinRow c) j = if pin R c j then beta j else 0 := by
  revert c j
  decide

set_option maxRecDepth 10000 in
private theorem label_bound (s : Fin 12) (j : Fin 24) : label s j ≤ beta j := by
  revert s j
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem pair_bound (s t : Fin 12) : l1 (label s) (label t) ≤ distance alpha (word s) (word t) := by
  revert s t
  decide

set_option maxRecDepth 10000 in
private theorem words_injective : Function.Injective word := by
  have h : ∀ s t : Fin 12, (∀ i, word s i = word t i) → s = t := by decide
  exact fun _ _ he => h _ _ (congrFun he)

noncomputable def value (x : X) : Fin 24 → Nat := by
  classical
  exact if h : domain x then label h.choose else fun _ => 0

private theorem value_word (s : Fin 12) : value (word s) = label s := by
  classical
  have hx : domain (word s) := ⟨s, rfl⟩
  simp only [value, dite_eq_left hx]
  exact congrArg label (words_injective hx.choose_spec)

/-- A native count certificate on the twelve-word domain, with the recorded labels. -/
noncomputable def certificate : Cert L R alpha beta domain 1 where
  value := value
  pin_mem c := ⟨pinRow c, pin_word c⟩
  bound x hx j := by
    obtain ⟨s, rfl⟩ := hx
    rw [value_word, one_mul]
    exact label_bound s j
  boundary c j := by
    rw [← pin_word c, value_word, one_mul]
    exact pin_label c j
  contracts x hx y hy := by
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    rw [value_word, value_word, one_mul]
    exact pair_bound s t

theorem certificate_labels (s : Fin 12) : certificate.value (word s) = label s := value_word s

/-- In coordinates 16 and 17 pair rows 0,2 and 1,3. In the other coordinates pair
rows 0,1 and 2,3. -/
private def paired (j : Fin 24) : Nat :=
  if j = 16 ∨ j = 17 then Nat.dist (label 0 j) (label 2 j) + Nat.dist (label 1 j) (label 3 j)
  else Nat.dist (label 0 j) (label 1 j) + Nat.dist (label 2 j) (label 3 j)

private theorem via (v a b : Nat) : Nat.dist a b ≤ Nat.dist v a + Nat.dist v b := by
  rw [Nat.dist_comm v a]
  exact Nat.dist.triangle_inequality _ _ _

/-- Every prospective center has total distance at least nine to the four labels. -/
theorem center_lower (v : Fin 24 → Nat) :
    9 ≤ l1 v (label 0) + l1 v (label 1) + l1 v (label 2) + l1 v (label 3) := by
  have total : ∑ j, paired j = 9 := by decide
  rw [← total]
  simp only [l1, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold paired
  split
  · exact (Nat.add_le_add (via (v j) (label 0 j) (label 2 j))
      (via (v j) (label 1 j) (label 3 j))).trans_eq (by ac_rfl)
  · exact (Nat.add_le_add (via (v j) (label 0 j) (label 1 j))
      (via (v j) (label 2 j) (label 3 j))).trans_eq (by ac_rfl)

/-- Native weighted distances from mask 25688 to the four named masks. -/
theorem center_budgets (i : Fin 4) :
    distance alpha center (word (neighbor i)) = ![2, 2, 1, 2] i := by
  revert i
  decide

/-- The four closed L1 balls of native edge radii have empty intersection. -/
theorem no_center_value :
    ¬ ∃ v : Fin 24 → Nat, ∀ i : Fin 4, l1 v (label (neighbor i)) ≤
        distance alpha center (word (neighbor i)) := by
  rintro ⟨v, hv⟩
  have edges (i : Fin 4) : l1 v (label (neighbor i)) ≤ ![2, 2, 1, 2] i :=
    (hv i).trans_eq (center_budgets i)
  have upper : l1 v (label 0) + l1 v (label 1) + l1 v (label 2) + l1 v (label 3) ≤ 7 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (edges 0) (edges 1)) (edges 2)) (edges 3)
  exact (by decide : ¬ 9 ≤ 7) ((center_lower v).trans upper)

/-- No scale-one certificate on any domain containing this star agrees on the
four neighbor labels, even if all other labels may vary. -/
theorem no_agree_on_star {D : X → Prop} (C : Cert L R alpha beta D 1)
    (hc : D center) (hn : ∀ i, D (word (neighbor i))) :
    ¬ ∀ i, C.value (word (neighbor i)) = label (neighbor i) := by
  intro hagree
  apply no_center_value
  refine ⟨C.value center, ?_⟩
  intro i
  rw [← hagree i]
  simpa only [one_mul] using C.contracts center hc _ (hn i)

/-- The twelve-word certificate has no extension to its domain plus mask 25688. -/
theorem certificate_nonextendible :
    ¬ ∃ C : Cert L R alpha beta (fun x => domain x ∨ x = center) 1,
      ∀ x, domain x → C.value x = certificate.value x := by
  rintro ⟨C, h⟩
  apply no_agree_on_star C (Or.inr rfl) (fun i => Or.inl ⟨neighbor i, rfl⟩)
  exact fun i => (h _ ⟨neighbor i, rfl⟩).trans (certificate_labels (neighbor i))

end Emergence.F7.FrozenStar
