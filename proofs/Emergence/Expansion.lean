module

public import Emergence.Counts

@[expose] public section
namespace Emergence.Counts
open Weighted
variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

def compress (b : J → Nat) (v : Slots b → Bool) (j : J) : Nat :=
  ∑ s : Fin (b j), (v ⟨j,s⟩).toNat

omit [Fintype J] in
theorem compress_bound (b : J → Nat) (v : Slots b → Bool) (j : J) : compress b v j ≤ b j := by
  calc
    _ ≤ ∑ _ : Fin (b j), 1 := Finset.sum_le_sum fun s _ => by cases v ⟨j,s⟩ <;> decide
    _ = _ := by simp

private theorem dist_sum_bits {H : Type} (u v : H → Bool) (s : Finset H) :
    Nat.dist (∑ i ∈ s, (u i).toNat) (∑ i ∈ s, (v i).toNat) ≤
      ∑ i ∈ s, (if u i = v i then 0 else 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    cases u i <;> cases v i <;> simp [Nat.dist] at * <;> omega

theorem compress_contracts (b : J → Nat) (u v : Slots b → Bool) :
    l1 (compress b u) (compress b v) ≤ distance (fun _ => (1 : Nat)) u v := by
  unfold l1 distance compress
  rw [Fintype.sum_sigma]
  exact Finset.sum_le_sum fun j _ => dist_sum_bits (fun s => u ⟨j,s⟩) (fun s => v ⟨j,s⟩) _

/-- A contraction on the fully expanded cube restricts to the input diagonal.
Counting the output blocks gives the most permissive fixed-scale count representation. -/
def of_expanded (L : I → Finset (Fin p)) (R : J → Finset (Fin p)) (a : I → Nat) (b : J → Nat)
    (f : (Slots a → Bool) → Slots b → Bool)
    (boundary : ∀ c, f (fun s => pin L c s.1) = fun s => pin R c s.1)
    (lip : ∀ x y, distance (fun _ => (1 : Nat)) (f x) (f y) ≤ distance (fun _ => (1 : Nat)) x y) :
    Cert L R a b (fun _ => True) 1 where
  value x := compress b (f (fun s => x s.1))
  pin_mem _ := trivial
  bound x _ j := by simpa using compress_bound b (f (fun s => x s.1)) j
  boundary c j := by
    rw [boundary]
    unfold compress
    cases h : pin R c j <;> simp [h]
  contracts x _ y _ := by
    simpa [diagonal_distance] using
      (compress_contracts b _ _).trans (lip (fun s => x s.1) (fun s => y s.1))

def Cert.restrict {L : I → Finset (Fin p)} {R : J → Finset (Fin p)} {a b D k}
    (C : Cert L R a b D k) (E : (I → Bool) → Prop) (sub : ∀ x, E x → D x)
    (pins : ∀ c, E (pin L c)) : Cert L R a b E k where
  value := C.value
  pin_mem := pins
  bound x hx := C.bound x (sub x hx)
  boundary := C.boundary
  contracts x hx y hy := C.contracts x (sub x hx) y (sub y hy)

end Emergence.Counts
