module
public import Emergence.HalfCore
public import Emergence.F7Equivariant
import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Emergence.SplitSix
open F7 Weighted Counts HalfCore Finset
abbrev J := Fin 24
abbrev I := Fin 6
abbrev Lab := J → ℕ
def w : I → X := fun i => RoundingStar.word (![2706,2711,2771,2774,68566,742810] i)

def score (P N : Finset J) (x y : Lab) : ℤ :=
  ∑ j ∈ P, if j ∈ N then (y j : ℤ) - x j else (x j : ℤ) - y j

theorem bound (C : C2) (i l : I) (P N : Finset J) :
    score P N (C.value (w i)) (C.value (w l)) ≤
      ((2 * distance alpha (w i) (w l) : ℕ) : ℤ) := by
  let x := C.value (w i)
  let y := C.value (w l)
  apply le_trans _ (Int.ofNat_le.mpr (C.contracts _ trivial _ trivial))
  unfold l1
  rw [Nat.cast_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ P)
    (fun _ _ _ => Int.natCast_nonneg _))
  apply sum_le_sum
  intro j _
  have h := Nat.dist_tri_left (x j) (y j)
  have h' := Nat.dist_tri_left' (x j) (y j)
  change (if j ∈ N then (y j : ℤ) - x j else (x j : ℤ) - y j) ≤ (Nat.dist (x j) (y j) : ℤ)
  split <;> omega

variable {U : I → Lab} {C D : C2}
def splitAt (U : I → Lab) (C D : C2) :=
  ∀ i j, C.value (w i) j + D.value (w i) j = U i j

theorem tight (h : splitAt U C D) (i l : I) (P N : Finset J) (k : ℤ)
    (d : ((2 * distance alpha (w i) (w l) : ℕ) : ℤ) = k)
    (t : score P N (U i) (U l) = k + k) :
    score P N (C.value (w i)) (C.value (w l)) = k := by
  have e : score P N (C.value (w i)) (C.value (w l)) +
      score P N (D.value (w i)) (D.value (w l)) = k + k := by
    rw [← t,score,score,score,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← h i j,← h l j,Nat.cast_add,Nat.cast_add]
    split <;> exact sub_add_sub_comm _ _ _ _
  have a := bound C i l P N
  have b := bound D i l P N
  rw [d] at a b
  exact le_antisymm a (le_of_add_le_add_right (e.ge.trans (add_le_add_right b _)))

theorem tie (h : splitAt U C D) (i l : I) (P N : Finset J) (k : ℤ)
    (d : ((2 * distance alpha (w i) (w l) : ℕ) : ℤ) = k)
    (t : score P N (U i) (U l) = k + k) (j : J)
    (g : U i j = U l j) (m : j ∉ P) (n : j ∉ N) :
    C.value (w i) j = C.value (w l) j := by
  have f : score (insert j P) N (U i) (U l) = k+k := by
    rw [score,sum_insert m,ite_eq_right n,g,sub_self,zero_add]
    exact t
  have b := tight h i l _ _ _ d f
  rw [score,sum_insert m,ite_eq_right n,← score,tight h i l P N k d t] at b
  exact Int.ofNat_inj.mp (sub_eq_zero.mp (add_right_cancel (b.trans (zero_add k).symm)))

theorem wall (h : splitAt U C D) (i : I) (j : J) (v : ℕ)
    (u : U i j = v+v) (e : v = 0 ∨ v = 2 * beta j) : C.value (w i) j = v := by
  have a := C.bound (w i) trivial j
  have b := D.bound (w i) trivial j
  have t := (h i j).trans u
  rcases e with rfl|rfl
  · exact Nat.eq_zero_of_add_eq_zero_right t
  · exact le_antisymm a (le_of_add_le_add_right (t.ge.trans (add_le_add_right b _)))

-- generated
def data : I → Lab := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 16, 8],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 0, 1, 1, 16, 8],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 4, 1, 1, 1, 12, 8],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 4, 1, 1, 1, 12, 8],
![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 4, 0, 1, 4, 16, 8],
![0, 0, 12, 0, 0, 0, 0, 8, 0, 0, 0, 12, 0, 12, 0, 4, 0, 4, 0, 4, 4, 4, 16, 8]]
theorem impossible (F G : C2) (h : splitAt data F G) : False := by
  have w1_15 := wall h 1 15 2 (by decide) (by decide)
  have w1_16 := wall h 1 16 2 (by decide) (by decide)
  have w1_17 := wall h 1 17 2 (by decide) (by decide)
  have w1_19 := wall h 1 19 0 (by decide) (by decide)
  have w0_16 := wall h 0 16 0 (by decide) (by decide)
  have w0_17 := wall h 0 17 0 (by decide) (by decide)
  have w0_18 := wall h 0 18 0 (by decide) (by decide)
  have t2_15 := tie h 2 0 {16,18,22} {22} 6 (by decide) (by decide) 15 (by decide) (by decide) (by decide)
  have t2_19 := tie h 2 0 {16,18,22} {22} 6 (by decide) (by decide) 19 (by decide) (by decide) (by decide)
  have w2_16 := wall h 2 16 2 (by decide) (by decide)
  have w0_22 := wall h 0 22 8 (by decide) (by decide)
  have t2_18 := tie h 2 1 {15,17,19,22} {15,17,22} 6 (by decide) (by decide) 18 (by decide) (by decide) (by decide)
  have w2_17 := wall h 2 17 0 (by decide) (by decide)
  have w1_22 := wall h 1 22 8 (by decide) (by decide)
  have t3_19 := tie h 3 0 {15,17,18,22} {22} 6 (by decide) (by decide) 19 (by decide) (by decide) (by decide)
  have t3_21 := tie h 3 0 {15,17,18,22} {22} 6 (by decide) (by decide) 21 (by decide) (by decide) (by decide)
  have w3_15 := wall h 3 15 2 (by decide) (by decide)
  have t3_18 := tie h 3 1 {16,17,19,22} {16,17,22} 6 (by decide) (by decide) 18 (by decide) (by decide) (by decide)
  have w3_16 := wall h 3 16 0 (by decide) (by decide)
  have w4_19 := wall h 4 19 0 (by decide) (by decide)
  have w4_21 := wall h 4 21 2 (by decide) (by decide)
  have w4_22 := wall h 4 22 8 (by decide) (by decide)
  have w5_2 := wall h 5 2 6 (by decide) (by decide)
  have w5_7 := wall h 5 7 4 (by decide) (by decide)
  have w5_11 := wall h 5 11 6 (by decide) (by decide)
  have w5_13 := wall h 5 13 6 (by decide) (by decide)
  have w5_15 := wall h 5 15 2 (by decide) (by decide)
  have w5_17 := wall h 5 17 2 (by decide) (by decide)
  have w5_19 := wall h 5 19 2 (by decide) (by decide)
  have w5_20 := wall h 5 20 2 (by decide) (by decide)
  have w5_21 := wall h 5 21 2 (by decide) (by decide)
  have w0_2 := wall h 0 2 0 (by decide) (by decide)
  have w0_7 := wall h 0 7 0 (by decide) (by decide)
  have w0_11 := wall h 0 11 0 (by decide) (by decide)
  have w0_13 := wall h 0 13 0 (by decide) (by decide)
  have ab := tight h 1 0 {15,16,17,18,19} {19} 8 (by decide) (by decide)
  have ac := tight h 2 0 {16,18,22} {22} 6 (by decide) (by decide)
  have bc := tight h 2 1 {15,17,19,22} {15,17,22} 6 (by decide) (by decide)
  have ad := tight h 3 0 {15,17,18,22} {22} 6 (by decide) (by decide)
  have bd := tight h 3 1 {16,17,19,22} {16,17,22} 6 (by decide) (by decide)
  have de := tight h 4 3 {19,21,22} {19} 4 (by decide) (by decide)
  have pa := tight h 5 0 {2,7,11,13,15,17,19,20,21} ∅ 30 (by decide) (by decide)
  simp [score,w1_15,w1_16,w1_17,w1_19,w0_16,w0_17,w0_18,t2_15,t2_19,w2_16,w0_22,t2_18,w2_17,w1_22,t3_19,t3_21,w3_15,t3_18,w3_16,w4_19,w4_21,w4_22,w5_2,w5_7,w5_11,w5_13,w5_15,w5_17,w5_19,w5_20,w5_21,w0_2,w0_7,w0_11,w0_13] at ab ac bc ad bd de pa
  have id : 3 * (F.value (w 0) 15 : ℤ) + F.value (w 0) 20 = 2 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -2 * pa - ab + 2 * ac - 2 * bc + 2 * de - ad - bd
  have cap := h 0 20
  change F.value (w 0) 20 + G.value (w 0) 20 = 1 at cap
  have le := Nat.le.intro cap
  by_cases a : F.value (w 0) 15 = 0
  · rw [a,Nat.cast_zero,mul_zero,zero_add] at id
    exact (show ¬ (2:ℤ) ≤ 1 by decide) (id ▸ (show (F.value (w 0) 20 : ℤ) ≤ 1 by exact_mod_cast le))
  · have ge : (1:ℤ) ≤ F.value (w 0) 15 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr a
    have big := (mul_le_mul_of_nonneg_left ge (by decide : (0:ℤ) ≤ 3)).trans
      (le_add_of_nonneg_right (Int.natCast_nonneg (F.value (w 0) 20)))
    rw [id] at big
    exact (show ¬ (3:ℤ)*1 ≤ 2 by decide) big

theorem no_four (A B C D : Cert L R alpha beta Full 1)
    (h : ∀ i j, A.value (w i) j + B.value (w i) j +
      (C.value (w i) j + D.value (w i) j) = data i j) : False :=
  impossible (A.add B) (C.add D) h
end Emergence.SplitSix
