module

public import Emergence.F7Native872.Extension

/-! # Two individually forced edits at scale one

The F7 colour pins force the recorded labels at masks 603278, 10242 and 0.
Together with the constraints at 73862 these rule out each of the old labels
at masks 106630 and 106631 separately. -/

@[expose] public section
namespace Emergence.F7.Native872
open Weighted Counts

private def auxRow : Fin 2 → Fin 872 := ![276, 6]

/-- A pair of pinned words certifying each auxiliary coordinate. -/
private def firstPin : Fin 2 → Fin 24 → Fin 8 :=
  ![![0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,3,0],
    ![0,0,0,0,0,0,4,4,4,0,0,0,0,0,0,4,0,4,0,0,0,0,0,0]]
private def secondPin : Fin 2 → Fin 24 → Fin 8 :=
  ![![3,3,5,3,3,3,5,3,5,3,3,5,3,5,3,3,5,3,5,5,5,5,5,3],
    ![4,4,4,7,4,4,7,7,7,7,4,4,4,4,7,7,4,7,4,7,4,7,7,4]]

private theorem pin_data (r : Fin 2) (j : Fin 24) :
    let c := firstPin r j
    let d := secondPin r j
    let z := word (auxRow r)
    distance alpha (pin L c) z + distance alpha z (pin L d) = distance alpha (pin L c) (pin L d) ∧
    (if pin R c j then beta j else 0) = label (auxRow r) j ∧
    (if pin R d j then beta j else 0) = label (auxRow r) j := by
  revert r j
  decide +kernel

private theorem lock_coordinate {D : X → Prop} (C : Cert L R alpha beta D 1)
    (c d : Fin 8) (z : X) (hz : D z) (j : Fin 24) (b : Nat)
    (geo : distance alpha (pin L c) z + distance alpha z (pin L d) = distance alpha (pin L c) (pin L d))
    (left : C.value (pin L c) j = b) (right : C.value (pin L d) j = b) :
    C.value z j = b := by
  obtain ⟨hu, hv⟩ := box_forced C c d hz geo
  have eq : l1 (C.value (pin L c)) (C.value (pin L d)) =
      l1 (C.value (pin L c)) (C.value z) + l1 (C.value z) (C.value (pin L d)) := by
    rw [pins_l1, ← bell_zero, hu, hv, one_mul, one_mul, one_mul, geo]
  simp only [l1, ← Finset.sum_add_distrib] at eq
  have coord := (Finset.sum_eq_sum_iff_of_le
    (fun i _ => Nat.dist.triangle_inequality (C.value (pin L c) i) (C.value z i)
      (C.value (pin L d) i))).mp eq j (Finset.mem_univ _)
  rw [left, right, Nat.dist_self] at coord
  exact Nat.eq_of_dist_eq_zero ((Nat.add_eq_zero_iff.mp coord.symm).2)

private theorem aux_forced {D : X → Prop} (C : Cert L R alpha beta D 1)
    (r : Fin 2) (hr : D (word (auxRow r))) : C.value (word (auxRow r)) = label (auxRow r) := by
  funext j
  obtain ⟨geo, hc, hd⟩ := pin_data r j
  apply lock_coordinate C (firstPin r j) (secondPin r j) _ hr j _ geo
  · exact (C.boundary _ _).trans (by simpa only [one_mul] using hc)
  · exact (C.boundary _ _).trans (by simpa only [one_mul] using hd)

private theorem zero_forced {D : X → Prop} (C : Cert L R alpha beta D 1) :
    C.value (word 0) = label 0 := by
  funext j
  have a := C.boundary 7 j
  have b := certificate.boundary 7 j
  rw [← pin_word 7] at a b
  exact a.trans (b.symm.trans (congrFun (certificate_labels (pinRow 7)) j))

/-- Labels at auxiliary masks 603278, 0 and 10242 follow from the native pins. -/
theorem auxiliary_labels {D : X → Prop} (C : Cert L R alpha beta D 1)
    (h1 : D (word 276)) (h2 : D (word 6)) :
    C.value (word 276) = label 276 ∧ C.value (word 0) = label 0 ∧ C.value (word 6) = label 6 :=
  ⟨aux_forced C 0 h1, zero_forced C, aux_forced C 1 h2⟩

private def paired42 (j : Fin 24) : Nat :=
  if j = 8 ∨ j = 15 ∨ j = 17 ∨ j = 19 ∨ j = 21 ∨ j = 22 then
    Nat.dist (label 42 j) (label 0 j) + Nat.dist (label 276 j) (label 6 j)
  else
    Nat.dist (label 42 j) (label 276 j) + Nat.dist (label 0 j) (label 6 j)

private theorem through (p x y : Nat) : Nat.dist x y ≤ Nat.dist p x + Nat.dist p y := by
  rw [Nat.dist_comm p x]
  exact Nat.dist.triangle_inequality _ _ _

private theorem lower42 (v : Fin 24 → Nat) :
    32 ≤ l1 v (label 42) + l1 v (label 276) + l1 v (label 0) + l1 v (label 6) := by
  have total : ∑ j, paired42 j = 32 := by decide +kernel
  rw [← total]
  simp only [l1, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold paired42
  split
  · exact (Nat.add_le_add (through (v j) (label 42 j) (label 0 j))
      (through (v j) (label 276 j) (label 6 j))).trans_eq (by ac_rfl)
  · exact (Nat.add_le_add (through (v j) (label 42 j) (label 276 j))
      (through (v j) (label 0 j) (label 6 j))).trans_eq (by ac_rfl)

/-- At scale one, the two old labels are individually impossible throughout any
domain containing the recorded rows and the new center. All non-pin labels in
the candidate certificate are initially unrestricted. -/
theorem forced_edits {D : X → Prop} (C : Cert L R alpha beta D 1)
    (rows : ∀ s : Fin 872, D (word s)) (hc : D extensionCenter) :
    C.value (word 41) ≠ label 41 ∧ C.value (word 42) ≠ label 42 := by
  obtain ⟨h276, h0, h6⟩ := auxiliary_labels C (rows 276) (rows 6)
  have ball (s : Fin 872) (fixed : C.value (word s) = label s) :
      l1 (C.value extensionCenter) (label s) ≤ distance alpha extensionCenter (word s) := by
    rw [← fixed]
    simpa only [one_mul] using C.contracts _ hc _ (rows s)
  have a : l1 (C.value extensionCenter) (label 276) ≤ 7 :=
    (ball 276 h276).trans_eq (extension_radii 1)
  have b : l1 (C.value extensionCenter) (label 0) ≤ 11 :=
    (ball 0 h0).trans_eq (extension_radii 2)
  have c : l1 (C.value extensionCenter) (label 6) ≤ 9 :=
    (ball 6 h6).trans_eq (extension_radii 3)
  constructor
  · intro assumed
    have e : l1 (C.value extensionCenter) (label 41) ≤ 1 :=
      (ball 41 assumed).trans_eq (extension_radii 0)
    have sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e a) b) c
    exact (by decide : ¬ 30 ≤ 28) ((extension_lower _).trans sum)
  · intro assumed
    have cap : distance alpha extensionCenter (word 42) = 3 := by decide +kernel
    have e := (ball 42 assumed).trans_eq cap
    have sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e a) b) c
    exact (by decide : ¬ 32 ≤ 30) ((lower42 _).trans sum)

theorem full_forced_edits (C : Cert L R alpha beta Full 1) :
    C.value (word 41) ≠ label 41 ∧ C.value (word 42) ≠ label 42 :=
  forced_edits C (fun _ => trivial) trivial

end Emergence.F7.Native872
