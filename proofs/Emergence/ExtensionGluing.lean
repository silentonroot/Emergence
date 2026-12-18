module

public import Emergence.Cube

@[expose] public section
namespace Emergence.Counts
open Weighted

variable {I J τ : Type} [Fintype I] [Fintype J] {p k : ℕ}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → ℕ} {b : J → ℕ} {D : τ → (I → Bool) → Prop}

/-- The test concerns the input geometry alone. A patch need not be convex. -/
def Routes (a : I → ℕ) (D : τ → (I → Bool) → Prop) : Prop :=
  ∀ i j x y, D i x → D j y → ∃ z, D i z ∧ D j z ∧
    distance a x z + distance a z y = distance a x y

/-- Every compatible tuple lifts under Routes, including its specified values on
the entire patches. Off-domain choices carry no information. -/
theorem patch_extension_iff [Nonempty τ] (C : ∀ i, Cert L R a b (D i) k)
    (route : Routes a D) :
    (∃ F : Cert L R a b (fun x => ∃ i, D i x) k, ∀ i x, D i x → F.value x = (C i).value x) ↔
    ∀ i j x, D i x → D j x → (C i).value x = (C j).value x := by
  classical
  constructor
  · rintro ⟨F,h⟩ i j x hi hj
    exact (h i x hi).symm.trans (h j x hj)
  intro agree
  let f := fun x => if h : ∃ i, D i x then (C h.choose).value x else 0
  have hf : ∀ i x, D i x → f x = (C i).value x := by
    intro i x hx
    have h : ∃ j, D j x := ⟨i,hx⟩
    unfold f
    rw [dite_eq_left h]
    exact agree _ _ _ h.choose_spec hx
  let t : τ := Classical.arbitrary τ
  refine ⟨⟨f, fun c => ⟨t, (C t).pin_mem c⟩, ?_, ?_, ?_⟩, hf⟩
  · rintro x ⟨i,hi⟩ j
    rw [hf i x hi]
    exact (C i).bound x hi j
  · intro c j
    rw [hf t _ ((C t).pin_mem c)]
    exact (C t).boundary c j
  · rintro x ⟨i,hi⟩ y ⟨j,hj⟩
    obtain ⟨z,hzi,hzj,he⟩ := route i j x y hi hj
    rw [hf i x hi, hf j y hj, ← he, Nat.mul_add]
    apply (l1_triangle _ ((C i).value z) _).trans
    apply Nat.add_le_add ((C i).contracts x hi z hzi)
    rw [agree i j z hzi hzj]
    exact (C j).contracts z hzj y hj

end Emergence.Counts
