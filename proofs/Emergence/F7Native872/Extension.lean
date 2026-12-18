module

public import Emergence.F7Native872.Witness

/-! # A one-word obstruction for the 872-row scale-one certificate

For the fixed outputs at rows 41, 276, 0 and 6, the four radii allowed at
input mask 73862 sum to 28. Coordinatewise triangle inequalities force a sum
of at least 30. -/

@[expose] public section
namespace Emergence.F7.Native872
open Weighted Counts

def extensionCenter : X := fun i => (73862 : Nat).testBit i.val

def fixedRow : Fin 4 → Fin 872 := ![41, 276, 0, 6]

/-- The literal input masks are recorded in least-significant-bit-first order. -/
theorem fixedRow_words (k : Fin 4) :
    word (fixedRow k) = fun i => (![106630, 603278, 0, 10242] k : Nat).testBit i.val := by
  funext i
  revert k i
  decide +kernel

/-- Native F7 distances to mask 73862 in table order 41, 276, 0, 6. -/
theorem extension_radii (k : Fin 4) :
    distance alpha extensionCenter (word (fixedRow k)) = ![1, 7, 11, 9] k := by
  revert k
  decide +kernel

private def pairedCost (j : Fin 24) : Nat :=
  if j = 8 ∨ j = 17 ∨ j = 19 ∨ j = 21 ∨ j = 22 then
    Nat.dist (label 41 j) (label 0 j) + Nat.dist (label 276 j) (label 6 j)
  else
    Nat.dist (label 41 j) (label 276 j) + Nat.dist (label 0 j) (label 6 j)

private theorem through_center (p x y : Nat) : Nat.dist x y ≤ Nat.dist p x + Nat.dist p y := by
  rw [Nat.dist_comm p x]
  exact Nat.dist.triangle_inequality _ _ _

/-- The fixed coordinate pairings require total distance at least 30 from any center. -/
theorem extension_lower (v : Fin 24 → Nat) :
    30 ≤ l1 v (label 41) + l1 v (label 276) + l1 v (label 0) + l1 v (label 6) := by
  have cost : ∑ j, pairedCost j = 30 := by decide +kernel
  rw [← cost]
  simp only [l1, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold pairedCost
  split
  · exact (Nat.add_le_add (through_center (v j) (label 41 j) (label 0 j))
      (through_center (v j) (label 276 j) (label 6 j))).trans_eq (by ac_rfl)
  · exact (Nat.add_le_add (through_center (v j) (label 41 j) (label 276 j))
      (through_center (v j) (label 0 j) (label 6 j))).trans_eq (by ac_rfl)

theorem no_extension_value :
    ¬ ∃ v : Fin 24 → Nat, ∀ k : Fin 4,
      l1 v (label (fixedRow k)) ≤ distance alpha extensionCenter (word (fixedRow k)) := by
  rintro ⟨v, hv⟩
  have balls (k : Fin 4) : l1 v (label (fixedRow k)) ≤ ![1, 7, 11, 9] k :=
    (hv k).trans_eq (extension_radii k)
  have upper : l1 v (label 41) + l1 v (label 276) + l1 v (label 0) + l1 v (label 6) ≤ 28 :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (balls 0) (balls 1)) (balls 2)) (balls 3)
  exact (by decide : ¬ 30 ≤ 28) ((extension_lower v).trans upper)

private theorem no_agreement {D : X → Prop} (C : Cert L R alpha beta D 1)
    (hc : D extensionCenter) (hm : ∀ k : Fin 4, D (word (fixedRow k))) :
    ¬ ∀ k : Fin 4, C.value (word (fixedRow k)) = label (fixedRow k) := by
  intro agrees
  apply no_extension_value
  refine ⟨C.value extensionCenter, fun k => ?_⟩
  rw [← agrees k]
  simpa only [one_mul] using C.contracts extensionCenter hc _ (hm k)

/-- Any full-cube scale-one map changes a displayed fixed label. -/
theorem no_full_agreement (C : Cert L R alpha beta Full 1) :
    ¬ ∀ k : Fin 4, C.value (word (fixedRow k)) = label (fixedRow k) :=
  no_agreement C trivial (fun _ => trivial)

/-- The tested center is genuinely outside the 872-word domain. -/
theorem center_outside : ¬ domain extensionCenter := by
  intro hc
  exact no_agreement certificate hc (fun k => ⟨fixedRow k, rfl⟩)
    (fun k => certificate_labels (fixedRow k))

/-- The concrete 872-row assignment cannot be extended by the one new word. -/
theorem certificate_nonextendible :
    ¬ ∃ C : Cert L R alpha beta (fun x => domain x ∨ x = extensionCenter) 1,
      ∀ x, domain x → C.value x = certificate.value x := by
  rintro ⟨C, agrees⟩
  apply no_agreement C (Or.inr rfl) (fun k => Or.inl ⟨fixedRow k, rfl⟩)
  exact fun k => (agrees _ ⟨fixedRow k, rfl⟩).trans (certificate_labels (fixedRow k))

end Emergence.F7.Native872
