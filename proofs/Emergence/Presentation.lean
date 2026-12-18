module

public import Emergence.Expansion

/-! Changing how each fixed coefficient is partitioned into repeated weighted terms. -/
@[expose] public section
namespace Emergence.Counts
open Weighted
variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

private theorem block_count_le {H : Type} (s : Finset H) (w : H → Nat) (x y : H → Bool) :
    Nat.dist (∑ i ∈ s, if x i then w i else 0) (∑ i ∈ s, if y i then w i else 0) ≤
      ∑ i ∈ s, (if x i = y i then 0 else w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    cases x i <;> cases y i <;> simp [Nat.dist] at * <;> omega

/-- Every pinned contraction between partitioned presentations induces a merged-input count map.
The sums of the parts in each block specify the presentation exactly. -/
def of_presentation (L : I → Finset (Fin p)) (R : J → Finset (Fin p)) (a : I → Nat) (b : J → Nat)
    (k : Nat) (m : I → Nat) (n : J → Nat) (w : Slots m → Nat) (v : Slots n → Nat)
    (ha : ∀ i, ∑ s : Fin (m i), w ⟨i,s⟩ = k * a i)
    (hb : ∀ j, ∑ s : Fin (n j), v ⟨j,s⟩ = k * b j)
    (f : (Slots m → Bool) → Slots n → Bool)
    (pins : ∀ c, f (fun s => pin L c s.1) = fun s => pin R c s.1)
    (lip : ∀ x y, distance v (f x) (f y) ≤ distance w x y) :
    Cert L R a b (fun _ => True) k where
  value x j := ∑ s : Fin (n j), if f (fun h => x h.1) ⟨j,s⟩ then v ⟨j,s⟩ else 0
  pin_mem _ := trivial
  bound x _ j := by
    rw [← hb]
    apply Finset.sum_le_sum
    intro s _
    split <;> simp
  boundary c j := by
    simp only [pins]
    cases pin R c j <;> simp [hb]
  contracts x _ y _ := by
    let dx (s : Slots m) := x s.1
    let dy (s : Slots m) := y s.1
    calc
      _ ≤ distance v (f dx) (f dy) := by
        unfold distance l1
        rw [Fintype.sum_sigma]
        exact Finset.sum_le_sum fun j _ =>
          block_count_le _ (fun s => v ⟨j,s⟩) (fun s => f dx ⟨j,s⟩) (fun s => f dy ⟨j,s⟩)
      _ ≤ distance w dx dy := lip dx dy
      _ = _ := by
        simp only [distance, Fintype.sum_sigma, Finset.mul_sum, dx, dy]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : x i = y i
        · simp [h]
        · simp [h, ha]

end Emergence.Counts

namespace Emergence.Weighted
variable {I J : Type} [Fintype I] [Fintype J]

theorem distance_scale (w : I → NNReal) (k : NNReal) (x y : I → Bool) :
    distance (fun i => k * w i) x y = k * distance w x y := by
  simp only [distance, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

/-- With one Boolean coordinate per term on both sides, even the same map works at every
positive uniform scale. Changing the number of available integer counts changes this question. -/
theorem boolean_scale_iff (a : I → NNReal) (b : J → NNReal)
    (D : (I → Bool) → Prop) (f : (I → Bool) → J → Bool) {k : NNReal} (hk : 0 < k) :
    (∀ x, D x → ∀ y, D y → distance (fun j => k * b j) (f x) (f y) ≤
      distance (fun i => k * a i) x y) ↔
    ∀ x, D x → ∀ y, D y → distance b (f x) (f y) ≤ distance a x y := by
  simp only [distance_scale, mul_le_mul_iff_right₀ hk]

end Emergence.Weighted
