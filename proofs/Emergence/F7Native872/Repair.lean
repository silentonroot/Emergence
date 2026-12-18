module

public import Emergence.F7Native872.Distinct
public import Emergence.F7Native872.Extension
public import Emergence.F7Native872.RepairData

/-! # Replacing two of the original labels and adjoining mask 73862

The three displayed labels overwrite masks 106630 and 106631 and give the value
at the new center. The original 872-row map supplies all other labels. -/
@[expose] public section
namespace Emergence.F7.Native872.Repair
open Weighted Counts RepairData

private theorem extra_injective : Function.Injective extraWord := by
  have h : ∀ a b : Fin 3, (∀ i, extraWord a i = extraWord b i) → a = b := by decide +kernel
  exact fun _ _ he => h _ _ (congrFun he)

theorem replacement_words (k : Fin 2) : extraWord k.castSucc = word (oldIndex k) := by
  funext i
  revert k i
  decide +kernel

theorem new_word : extraWord 2 = extensionCenter := by
  funext i
  revert i
  decide +kernel

private theorem avoid_extra (s : Fin 872) (hs : ∀ k, s ≠ oldIndex k) :
    ¬ ∃ a, extraWord a = word s := by
  rintro ⟨a, h⟩
  revert h
  refine Fin.lastCases ?_ (fun k => ?_) a
  · intro h
    exact center_outside ⟨s, h.symm.trans new_word⟩
  · intro h
    exact hs k (distinctWords ((replacement_words k).symm.trans h)).symm

private theorem classify (x : X) (hx : domain x ∨ x = extensionCenter) :
    (∃ a, extraWord a = x) ∨ ∃ s : Fin 872, (∀ k, s ≠ oldIndex k) ∧ word s = x := by
  classical
  by_cases extra : ∃ a, extraWord a = x
  · exact Or.inl extra
  · rcases hx with ⟨s, hs⟩ | hx
    · refine Or.inr ⟨s, fun k h => ?_, hs⟩
      exact extra ⟨k.castSucc, (replacement_words k).trans ((congrArg word h.symm).trans hs)⟩
    · exact (extra ⟨2, new_word.trans hx.symm⟩).elim

/-- The explicit replacement map. -/
noncomputable def repairedValue (x : X) : Fin 24 → Nat := by
  classical
  exact if h : ∃ a, extraWord a = x then extraLabel h.choose else Native872.certificate.value x

private theorem at_extra (a : Fin 3) : repairedValue (extraWord a) = extraLabel a := by
  classical
  have h : ∃ b, extraWord b = extraWord a := ⟨a, rfl⟩
  simp only [repairedValue, dite_eq_left h]
  exact congrArg extraLabel (extra_injective h.choose_spec)

private theorem at_retained (s : Fin 872) (hs : ∀ k, s ≠ oldIndex k) :
    repairedValue (word s) = label s := by
  classical
  simpa only [repairedValue, dite_eq_right (avoid_extra s hs)] using (certificate_labels s)

private theorem extra_pair (a b : Fin 3) :
    l1 (extraLabel a) (extraLabel b) ≤ distance alpha (extraWord a) (extraWord b) := by
  revert a b
  decide +kernel

private theorem extra_box (a : Fin 3) (j : Fin 24) : extraLabel a j ≤ beta j := by
  revert a j
  decide +kernel

private theorem pin_retained (c : Fin 8) (k : Fin 2) : pinRow c ≠ oldIndex k := by
  revert c k
  decide +kernel

private theorem l1_symm (u v : Fin 24 → Nat) : l1 u v = l1 v u := by
  exact Finset.sum_congr rfl fun j _ => Nat.dist_comm _ _

private theorem input_symm (u v : X) : distance alpha u v = distance alpha v u := by
  unfold distance
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> cases v i <;> rfl

private theorem all_pairs
    (crossing : ∀ a s, (∀ k, s ≠ oldIndex k) →
      l1 (extraLabel a) (label s) ≤ distance alpha (extraWord a) (word s))
    (x y : X) (hx : domain x ∨ x = extensionCenter) (hy : domain y ∨ y = extensionCenter) :
    l1 (repairedValue x) (repairedValue y) ≤ distance alpha x y := by
  rcases classify x hx with ⟨a, rfl⟩ | ⟨s, hs, rfl⟩ <;>
    rcases classify y hy with ⟨b, rfl⟩ | ⟨t, ht, rfl⟩
  · simpa only [at_extra] using extra_pair a b
  · simpa only [at_extra, at_retained t ht] using crossing a t ht
  · rw [at_retained s hs, at_extra, l1_symm, input_symm]
    exact crossing b s hs
  · simpa only [at_retained s hs, at_retained t ht] using pair_bound s t

/-- The scale-one native F7 certificate on all of the old words and the new center. -/
noncomputable def certificate :
    Cert L R alpha beta (fun x => domain x ∨ x = extensionCenter) 1 where
  value := repairedValue
  pin_mem c := Or.inl (Native872.certificate.pin_mem c)
  bound x hx j := by
    rcases classify x hx with ⟨a, rfl⟩ | ⟨s, hs, rfl⟩
    · simpa only [at_extra, one_mul] using extra_box a j
    · rw [at_retained s hs, ← certificate_labels]
      exact Native872.certificate.bound _ ⟨s, rfl⟩ _
  boundary c j := by
    rw [← pin_word c, at_retained _ (pin_retained c), ← certificate_labels, pin_word]
    exact Native872.certificate.boundary c j
  contracts x hx y hy := by
    simpa only [one_mul] using all_pairs RepairData.cross x y hx hy

/-- Both replacement values and the new center value are the displayed integer rows. -/
theorem certificate_extra (a : Fin 3) : certificate.value (extraWord a) = extraLabel a :=
  at_extra a

/-- Every indexed row outside the two named old indices retains its original label. -/
theorem certificate_retained (s : Fin 872) (hs : ∀ k, s ≠ oldIndex k) :
    certificate.value (word s) = Native872.certificate.value (word s) :=
  (at_retained s hs).trans (certificate_labels s).symm

/-- Each of the two designated old rows actually changes its value. -/
theorem certificate_changes (k : Fin 2) :
    certificate.value (word (oldIndex k)) ≠ Native872.certificate.value (word (oldIndex k)) := by
  have different (a : Fin 2) : extraLabel a.castSucc 16 ≠ label (oldIndex a) 16 := by
    revert a
    decide +kernel
  rw [certificate_labels, ← replacement_words, certificate_extra]
  exact fun eq => different k (congrFun eq 16)

end Emergence.F7.Native872.Repair
