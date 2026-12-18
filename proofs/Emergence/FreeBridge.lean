module
public import Emergence.SignedStar
public import Emergence.SpectrumBound
import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Emergence.FreeBridge
open NativeTail NativeMinor Weighted Slack Finset SignedStar F7
def y : X := fun i => decide (i ∈ ({0,11,13,14,18} : Finset (Fin 20)))
def link (s : Fin 24 → Bool) : Facet (Fin 20) 8 24 :=
  .inr (.inr (.inr (⟨y,trivial⟩,⟨center,trivial⟩,s)))

theorem outside : ∀ c d : Fin 8, distance alpha (pin L c) y +
    distance alpha y (pin L d) ≠ distance alpha (pin L c) (pin L d) := by decide

theorem tight (u : Lift (Fin 20) 24) (hu : feasible (sys L R alpha beta) u)
    (i : Fin 4) (hi : i = 1 ∨ i = 2) :
    sys L R alpha beta (spoke L (colors i) y (signs i)) u = 0 ∧
    sys L R alpha beta (link (signs i)) u = 0 := by
  have path : distance alpha (pin L (colors i)) center =
      distance alpha (pin L (colors i)) y + distance alpha y center := by
    rcases hi with rfl|rfl <;> decide
  have e : sys L R alpha beta (spoke L (colors i) y (signs i)) u +
      sys L R alpha beta (link (signs i)) u = 0 := by
    have h := forced u hu i
    simp only [sys,spoke,link,rows,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply,nsmul_eq_mul,path,Nat.cast_add,add_mul] at h ⊢
    linear_combination h
  exact (add_eq_zero_iff_of_nonneg (hu _) (hu _)).mp e

theorem coupled (u : Lift (Fin 20) 24) (hu : feasible (sys L R alpha beta) u) :
    ∑ j ∈ ({19,20,22} : Finset (Fin 24)), (u.2 y j - u.2 center j) = height u := by
  have one (i : Fin 4) (hi : i = 1 ∨ i = 2) :
      ∑ j, sign (signs i) j * (u.2 y j - u.2 center j) = height u := by
    have h := (tight u hu i hi).2
    have d : distance alpha y center = 1 := by decide
    simp only [sys,link,rows,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply,nsmul_eq_mul,d,Nat.cast_one,one_mul,expand] at h
    simp only [mul_sub,sum_sub_distrib]
    linear_combination -h
  let T : Finset (Fin 24) := {19,20,22}
  have s : ∀ j, sign (signs 1) j + sign (signs 2) j = if j ∈ T then 2 else 0 := by
    unfold T
    decide
  have h := congrArg₂ (· + ·) (one 1 (.inl rfl)) (one 2 (.inr rfl))
  rw [← sum_add_distrib] at h
  simp only [← add_mul,s,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← mul_sum] at h
  change ∑ j ∈ T, (u.2 y j - u.2 center j) = height u
  rw [← two_mul] at h
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) h

def label (j : Fin 24) := localLabel j + if j = 22 then 1 else 0
theorem compatible :
    (∀ j, label j ≤ beta j) ∧ ∀ i : Fin 4, i = 1 ∨ i = 2 →
      ((distance alpha (pin L (colors i)) y : ℕ) : ℤ) +
        (∑ j, sign (signs i) j * (label j : ℤ)) = endpoint R beta (colors i) (signs i) ∧
      (∑ j, sign (signs i) j * ((label j : ℤ) - localLabel j)) =
        ((distance alpha y center : ℕ) : ℤ) := by decide

open scoped Classical
open Residue Counts in
theorem cutoff {I : Type} [Fintype I] {p d : ℕ} (L : I → Finset (Fin p))
    (R : Fin d → Finset (Fin p)) (alpha : I → ℕ) (beta : Fin d → ℕ)
    (ref : Nonempty (Cert L R alpha beta (fun _ => True) 4)) :
    ∃ q : ℕ, 0 < q ∧ q ∣ 4 ∧
      (∀ n, formalLevel L R alpha beta (fun _ => True) n ↔ q ∣ n) ∧
      ∀ n ≥ Fintype.card (Facet I p d) * 4 * limit I d,
        Nonempty (Cert L R alpha beta (fun _ => True) n) ↔ q ∣ n := by
  have dec := decode L R alpha beta (fun _ => True) (fun _ => trivial)
  obtain ⟨q,hq,dv,h,t⟩ := quantitative (sys L R alpha beta) height (shrink L R alpha beta)
    ⟨.inl (),rfl⟩ 4 (by decide) ((dec 4).mpr ref)
  exact ⟨q,hq,dv,h,fun n hn => (dec n).symm.trans (t _ hn)⟩
end Emergence.FreeBridge

namespace Emergence.FreeBridge
open NativeTail NativeMinor Weighted Slack Finset SignedStar F7

theorem second (u : Lift (Fin 20) 24) (hu : feasible (sys L R alpha beta) u) :
    ∀ i, sys L R alpha beta (spoke L (colors i) y (signs i)) u = 0 :=
  balance _ _ _ _ colors y signs (by decide) (by decide) u hu

theorem second_one : ∀ i,
    ((distance alpha (pin L (colors i)) y : ℕ) : ℤ) +
      (∑ j, sign (signs i) j * (label j : ℤ)) = endpoint R beta (colors i) (signs i) := by
  decide

theorem relation (a b c d : ℚ) :
    (∀ j, a * sign (signs 0) j + b * sign (signs 1) j +
      c * sign (signs 2) j + d * sign (signs 3) j = 0) ↔ a = d ∧ b = d ∧ c = d := by
  constructor
  · intro h
    have x : a * (1:ℚ) + b * 1 + c * (-1) + d * (-1) = 0 := by
      simpa [sign,signs] using h 0
    have y' : a * (1:ℚ) + b * (-1) + c * 1 + d * (-1) = 0 := by
      simpa [sign,signs] using h 1
    have z : a * (-1:ℚ) + b * 1 + c * 1 + d * (-1) = 0 := by
      simpa [sign,signs] using h 19
    exact ⟨by linear_combination (x+y')/2,by linear_combination (x+z)/2,
      by linear_combination (y'+z)/2⟩
  · rintro ⟨rfl,rfl,rfl⟩ j
    have e : ∀ i, sign (signs 0) i + sign (signs 1) i +
      sign (signs 2) i + sign (signs 3) i = 0 := by decide
    rw [← mul_add,← mul_add,← mul_add,← Int.cast_add,← Int.cast_add,← Int.cast_add,
      e,Int.cast_zero,mul_zero]
end Emergence.FreeBridge
