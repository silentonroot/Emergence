module
public import Emergence.OmegaStage8Native
import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Emergence.RoundingStar
open F7 Weighted Counts Profile Finset
def word (w : ℕ) : X := fun i => w.testBit i.val
def center := word 688133
def leaf : Fin 4 → X := ![word 688197,word 704517,word 655365,word 692229]
def row (i : Fin 4) : Fin 24 → ℕ :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0, ![0,0,1,1] i,0, ![0,0,0,1] i, ![2,1,1,2] i,0,0,0,4,2]
def allP : Fin 24 → Bool := fun _ => true
def minusY : Fin 24 → Bool := fun j => decide (j ≠ 18)

theorem scale (v : Fin 24 → ℕ) (b : Fin 24 → Bool) (k : ℕ) :
    signed b (fun j => k * v j) = (k:ℤ) * signed b v := by
  unfold signed
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem twice (v : Fin 24 → ℕ) :
    signed allP v - signed minusY v = 2 * (v 18 : ℤ) := by
  unfold signed
  rw [← sum_sub_distrib,sum_eq_single 18]
  · simp [allP,minusY,two_mul]
  · intro j _ hj
    simp [allP,minusY,hj]
  · simp

theorem parity {k : ℕ} (C : Cert L R alpha beta Full k)
    (fixed : ∀ i, C.value (leaf i) = fun j => k * row i j) : 2 ∣ k := by
  let f := C.value center
  have upper (i) (s) : signed s f ≤
      (k : ℤ) * ((((distance alpha center (leaf i) : ℕ) : ℕ) : ℤ) + signed s (row i)) := by
    have b := (signs _ _ _).mp (C.contracts center trivial (leaf i) trivial) s
    rw [fixed,scale,Nat.cast_mul,← mul_add] at b
    exact b
  have lower (i) (s) : (k : ℤ) * (signed s (row i) -
      (((distance alpha (leaf i) center : ℕ) : ℕ) : ℤ)) ≤ signed s f := by
    have b := (signs _ _ _).mp (C.contracts (leaf i) trivial center trivial) s
    rw [fixed,scale,Nat.cast_mul] at b
    rw [mul_sub]
    exact sub_le_iff_le_add'.mpr b
  have a : signed allP f = (k:ℤ) * 8 :=
    le_antisymm (upper 1 allP) (lower 3 allP)
  have b : signed minusY f = (k:ℤ) * 5 :=
    le_antisymm (upper 0 minusY) (lower 2 minusY)
  have h := twice f
  rw [a,b] at h
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(f 18:ℤ) - k,?_⟩
  rw [Nat.cast_ofNat]
  linear_combination h

def agrees (U : X → Fin 24 → ℕ) := ∀ i j, U (leaf i) j = 4 * row i j
def rounding (U : X → Fin 24 → ℕ) (g : X → Fin 24 → ℕ) :=
  ∀ x j, U x j / 4 ≤ g x j ∧ g x j ≤ (U x j + 3) / 4

theorem no_round (U) (h : agrees U) (C : Cert L R alpha beta Full 1) :
    ¬ rounding U C.value := by
  intro r
  apply (show ¬ (2:ℕ) ∣ 1 by decide)
  apply parity C
  intro i
  funext j
  have k := r (leaf i) j
  rw [h i j,Nat.mul_div_cancel_left _ (by decide : 0 < 4),
    Nat.mul_add_div (by decide : 0 < 4)] at k
  exact (le_antisymm k.2 k.1).trans (one_mul _).symm

theorem no_offset (U) (h : agrees U) (C : Cert L R alpha beta Full 1)
    (t : X → Fin 24 → Fin 4) : ¬ ∀ x j, C.value x j = (U x j + (t x j).val) / 4 := by
  intro e
  apply no_round U h C
  intro x j
  rw [e]
  exact ⟨Nat.div_le_div_right (Nat.le_add_right _ _),Nat.div_le_div_right
    (Nat.add_le_add_left (Nat.le_of_lt_succ (t x j).isLt) _)⟩
end Emergence.RoundingStar

namespace Emergence.RoundingStar
open F7 Weighted Counts Profile Finset
def minusX : Fin 24 → Bool := fun j => decide (j ≠ 15)
theorem twiceX (v : Fin 24 → ℕ) :
    signed allP v - signed minusX v = 2 * (v 15 : ℤ) := by
  unfold signed
  rw [← sum_sub_distrib,sum_eq_single 15]
  · simp [allP,minusX,two_mul]
  · intro j _ hj
    simp [allP,minusX,hj]
  · simp

def group : Fin 4 → Finset ℕ :=
  ![{688197,688645,950277},{704517,753669},{655365,557061,163845},{692229,692485}]

theorem release {k : ℕ} (C : Cert L R alpha beta Full k) (odd : ¬ 2 ∣ k) :
    (∀ w ∈ group 2, (k:ℤ) * (7 - ((distance alpha center (word w) : ℕ) : ℤ)) <
      signed minusX (C.value (word w))) ∨
    (∀ w ∈ group 3, signed allP (C.value (word w)) <
      (k:ℤ) * (8 + ((distance alpha (word w) center : ℕ) : ℤ))) ∨
    (∀ w ∈ group 1, (k:ℤ) * (8 - ((distance alpha center (word w) : ℕ) : ℤ)) <
      signed allP (C.value (word w))) ∨
    (∀ w ∈ group 0, signed minusX (C.value (word w)) <
      (k:ℤ) * (7 + ((distance alpha (word w) center : ℕ) : ℤ))) := by
  let f := C.value center
  have up (s) (m : ℤ) (h : (k:ℤ)*m < signed s f) (w : ℕ) :
      (k:ℤ) * (m - ((distance alpha center (word w) : ℕ) : ℤ)) < signed s (C.value (word w)) := by
    have b := (signs _ _ _).mp (C.contracts center trivial (word w) trivial) s
    rw [Nat.cast_mul] at b
    rw [mul_sub]
    exact sub_lt_iff_lt_add'.mpr (h.trans_le b)
  have down (s) (m : ℤ) (h : signed s f < (k:ℤ)*m) (w : ℕ) :
      signed s (C.value (word w)) < (k:ℤ) * (m + ((distance alpha (word w) center : ℕ) : ℤ)) := by
    have b := (signs _ _ _).mp (C.contracts (word w) trivial center trivial) s
    rw [Nat.cast_mul] at b
    rw [mul_add,add_comm]
    exact b.trans_lt (add_lt_add_right h _)
  by_cases a : (k:ℤ)*7 < signed minusX f
  · exact .inl fun w _ => up _ _ a w
  by_cases b : signed allP f < (k:ℤ)*8
  · exact .inr (.inl fun w _ => down _ _ b w)
  by_cases c : (k:ℤ)*8 < signed allP f
  · exact .inr (.inr (.inl fun w _ => up _ _ c w))
  by_cases d : signed minusX f < (k:ℤ)*7
  · exact .inr (.inr (.inr fun w _ => down _ _ d w))
  have h := twiceX f
  rw [le_antisymm (le_of_not_gt c) (le_of_not_gt b),
    le_antisymm (le_of_not_gt a) (le_of_not_gt d)] at h
  exfalso
  apply odd
  apply Int.natCast_dvd_natCast.mp
  refine ⟨(f 15:ℤ),?_⟩
  rw [Nat.cast_ofNat]
  linear_combination h
end Emergence.RoundingStar
