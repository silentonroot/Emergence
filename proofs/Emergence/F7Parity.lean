module
public import Emergence.F7Rescue
@[expose] public section
namespace Emergence.F7.Stage7
open Weighted Counts
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
def front : Finset (Fin 24) := {0,1,2,3}

private theorem partialSum (f : Fin 24 → ℕ) :
    ∑ j ∈ front, f j = f 0 + (f 1 + (f 2 + f 3)) := by
  unfold front
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

private theorem balance {a b c d k : ℕ}
    (h : Nat.dist a k + (Nat.dist b k + (c+d)) ≤ k*2) : c+d ≤ a+b := by
  have ha := Nat.dist_tri_left a k
  have hb := Nat.dist_tri_left b k
  have t := Nat.add_le_add ha hb
  omega

theorem rigidity {k : ℕ} {z : Y} (h : Extension k z) :
    ∀ j, 2 * z j = k * twice j := by
  let f (i : Fin 16) (j : Fin 24) := Nat.dist (z j) (k * prescribed i j)
  have bound (i : Fin 16) (hi : 8 ≤ i.val) :
      ∑ j, f i j ≤ k*2 := by
    have r : ∀ a : Fin 16, 8 ≤ a.val → distance alpha center (word a) = 2 := by decide +kernel
    have e := h.2 i
    unfold fits at e
    rw [r i hi] at e
    exact e
  have four (i : Fin 16) (hi : 8 ≤ i.val) :
      f i 0 + (f i 1 + (f i 2 + f i 3)) ≤ k*2 := by
    rw [← partialSum]
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ front)).trans (bound i hi)
  have low := four 8 (by decide)
  have high := four 15 (by decide)
  have p := four 9 (by decide)
  have q := four 10 (by decide)
  have r := four 11 (by decide)
  have s := four 12 (by decide)
  have t := four 13 (by decide)
  have u := four 14 (by decide)
  change Nat.dist (z 0) (k * 0) + (Nat.dist (z 1) (k * 0) + (Nat.dist (z 2) (k * 0) + Nat.dist (z 3) (k * 0))) ≤ k*2 at low
  change Nat.dist (z 0) (k * 1) + (Nat.dist (z 1) (k * 1) + (Nat.dist (z 2) (k * 0) + Nat.dist (z 3) (k * 0))) ≤ k*2 at p
  change Nat.dist (z 0) (k * 1) + (Nat.dist (z 1) (k * 0) + (Nat.dist (z 2) (k * 1) + Nat.dist (z 3) (k * 0))) ≤ k*2 at q
  change Nat.dist (z 0) (k * 0) + (Nat.dist (z 1) (k * 1) + (Nat.dist (z 2) (k * 1) + Nat.dist (z 3) (k * 0))) ≤ k*2 at r
  change Nat.dist (z 0) (k * 1) + (Nat.dist (z 1) (k * 0) + (Nat.dist (z 2) (k * 0) + Nat.dist (z 3) (k * 1))) ≤ k*2 at s
  change Nat.dist (z 0) (k * 0) + (Nat.dist (z 1) (k * 1) + (Nat.dist (z 2) (k * 0) + Nat.dist (z 3) (k * 1))) ≤ k*2 at t
  change Nat.dist (z 0) (k * 0) + (Nat.dist (z 1) (k * 0) + (Nat.dist (z 2) (k * 1) + Nat.dist (z 3) (k * 1))) ≤ k*2 at u
  change Nat.dist (z 0) (k * 1) + (Nat.dist (z 1) (k * 1) + (Nat.dist (z 2) (k * 1) + Nat.dist (z 3) (k * 1))) ≤ k*2 at high
  simp only [Nat.mul_zero, Nat.mul_one, Nat.dist_zero_right] at low high p q r s t u
  have total : z 0 + (z 1 + (z 2 + z 3)) = k*2 := by
    have a := Nat.add_le_add (Nat.dist_tri_left (z 0) k) (Nat.dist_tri_left (z 1) k)
    have b := Nat.add_le_add (Nat.dist_tri_left (z 2) k) (Nat.dist_tri_left (z 3) k)
    omega
  have ab : z 0 + z 1 = z 2 + z 3 := le_antisymm
    (balance (k := k) (by omega)) (balance p)
  have ac : z 0 + z 2 = z 1 + z 3 := by
    apply le_antisymm
    · apply balance (k := k)
      omega
    · apply balance (k := k)
      omega
  have bc : z 1 + z 2 = z 0 + z 3 := by
    apply le_antisymm
    · apply balance (k := k)
      omega
    · apply balance (k := k)
      omega
  have half : 2*z 0 = k ∧ 2*z 1 = k ∧ 2*z 2 = k ∧ 2*z 3 = k := by omega
  intro j
  by_cases hj : j ∈ front
  · simp only [front, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact half.1.trans (Nat.mul_one k).symm
    · exact half.2.1.trans (Nat.mul_one k).symm
    · exact half.2.2.1.trans (Nat.mul_one k).symm
    · exact half.2.2.2.trans (Nat.mul_one k).symm
  have e : ∑ i ∈ insert j front, f 8 i ≤ k*2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (bound 8 (by decide))
  rw [Finset.sum_insert hj, partialSum] at e
  have eq : f 8 0 + (f 8 1 + (f 8 2 + f 8 3)) = k*2 := by
    change Nat.dist (z 0) (k*0) + (Nat.dist (z 1) (k*0) + (Nat.dist (z 2) (k*0) + Nat.dist (z 3) (k*0))) = k*2
    simpa only [Nat.mul_zero, Nat.dist_zero_right] using total
  rw [eq] at e
  have zero : f 8 j = 0 := by omega
  have tail : ∀ i, i ∉ front → twice i = 2 * prescribed 8 i := by decide +kernel
  rw [Nat.eq_of_dist_eq_zero zero, tail j hj, mul_left_comm]

theorem spectrum (k : ℕ) : (∃ z, Extension k z) ↔ 2 ∣ k := by
  constructor
  · rintro ⟨z,h⟩
    have e : 2 * z 0 = k * 1 := rigidity h 0
    exact ⟨z 0, by rw [← e.trans (Nat.mul_one k)]⟩
  · rintro ⟨m,rfl⟩
    rw [mul_comm 2 m]
    refine ⟨fun j => m * twice j, fun j => ?_, fun i => ?_⟩
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left m (doubled.1 j)
    · unfold fits
      simp only [l1, mul_assoc, Nat.dist_mul_left, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left m (doubled.2 i)

def enlarged (x : X) := domain word x ∨ x = center

theorem nativeExtension (k : ℕ) (z : Y) : Extension k z ↔
    ∃ C : Cert L R alpha beta enlarged k, C.value center = z ∧
      ∀ i j, C.value (word i) j = k * prescribed i j := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := restriction
    let v : X → Y := fun x => if x = center then z else fun j => k * C.value x j
    have atC : v center = z := ite_eq_left rfl
    have off (i) : word i ≠ center := by
      have check : ∀ a, ∃ j, word a j ≠ center j := by decide +kernel
      obtain ⟨j,hj⟩ := check i
      exact fun e => hj (congrFun e j)
    have atW (i) : v (word i) = fun j => k * prescribed i j := by
      unfold v
      rw [ite_eq_right (off i),hC]
    refine ⟨⟨v,fun c => Or.inl (C.pin_mem c),?_,?_,?_⟩,atC,fun i => congrFun (atW i)⟩
    · rintro _ (⟨i,rfl⟩|rfl) j
      · unfold v
        rw [ite_eq_right (off i)]
        simpa only [one_mul] using Nat.mul_le_mul_left k (C.bound _ ⟨i,rfl⟩ j)
      · rw [atC]; exact h.1 j
    · intro c j
      obtain ⟨i,hi⟩ := C.pin_mem c
      have hn : pin L c ≠ center := hi ▸ off i
      unfold v
      rw [ite_eq_right hn,C.boundary,one_mul]
      split <;> simp only [Nat.mul_zero]
    · rintro _ (⟨i,rfl⟩|rfl) _ (⟨l,rfl⟩|rfl)
      · unfold v
        rw [ite_eq_right (off i),ite_eq_right (off l)]
        simpa only [Cert.scale,mul_one] using (C.scale k).contracts _ ⟨i,rfl⟩ _ ⟨l,rfl⟩
      · rw [atC,atW]
        have e : distance alpha (word i) center = distance alpha center (word i) := by
          unfold distance
          exact Finset.sum_congr rfl fun j _ => by simp only [@eq_comm Bool (word i j) (center j)]
        rw [e]
        apply le_trans (le_of_eq (Finset.sum_congr rfl (fun j _ => Nat.dist_comm _ _)))
        exact h.2 i
      · rw [atC,atW]; exact h.2 l
      · simp only [l1,Nat.dist_self,Finset.sum_const_zero,Nat.zero_le]
  · rintro ⟨C,rfl,h⟩
    refine ⟨C.bound _ (Or.inr rfl),fun i => ?_⟩
    have e := C.contracts _ (Or.inr rfl) _ (Or.inl ⟨i,rfl⟩)
    rw [funext (h i)] at e
    exact e
end Emergence.F7.Stage7
