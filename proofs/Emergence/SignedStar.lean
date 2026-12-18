module
public import Emergence.NativeMinor
@[expose] public section
namespace Emergence.SignedStar
open NativeTail NativeMinor Weighted Slack Finset
variable {I : Type} [Fintype I] {p d : ℕ}
variable (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p))
    (a : I → ℕ) (b : Fin d → ℕ)

def sign (s : Fin d → Bool) (j : Fin d) : ℤ := if s j then 1 else -1

def endpoint (c : Fin p) (s : Fin d → Bool) :=
  ∑ j, sign s j * ((if pin R c j then b j else 0 : ℕ) : ℤ)

def spoke (c : Fin p) (z : Word I) (s : Fin d → Bool) : Facet I p d :=
  .inr (.inr (.inr (⟨pin L c,trivial⟩,⟨z,trivial⟩,s)))

omit [Fintype I] in
theorem expand (x : Word I) (s : Fin d → Bool) (u : Lift I d) :
    dir x s u = ∑ j, sign s j * u.2 x j := by
  rw [dir,AddMonoidHom.finsetSum_apply]
  apply sum_congr rfl
  intro j _
  cases h : s j <;> simp [sign,h,axis]

theorem atPin (u : Lift I d) (hu : feasible (sys L R a b) u) (c : Fin p) (s : Fin d → Bool) :
    dir (pin L c) s u = endpoint R b c s * height u := by
  rw [expand,endpoint,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  let v := ((if pin R c j then b j else 0) • (height : Lift I d →+ ℤ)) u
  have upper : 0 ≤ -(u.2 (pin L c) j - v) := hu (.inr (.inr (.inl (c,j,false))))
  have lower : 0 ≤ u.2 (pin L c) j - v := hu (.inr (.inr (.inl (c,j,true))))
  have eq := sub_eq_zero.mp (le_antisymm (neg_nonneg.mp upper) lower)
  unfold v at eq
  rw [eq,AddMonoidHom.smul_apply,nsmul_eq_mul,mul_assoc]

theorem balance {m : ℕ} (c : Fin m → Fin p) (z : Word I) (s : Fin m → Fin d → Bool)
    (cancel : ∀ j, ∑ i, sign (s i) j = 0)
    (cost : ∑ i, ((distance a (pin L (c i)) z : ℕ) : ℤ) = ∑ i, endpoint R b (c i) (s i))
    (u : Lift I d) (hu : feasible (sys L R a b) u) :
    ∀ i, sys L R a b (spoke L (c i) z (s i)) u = 0 := by
  have sum0 : ∑ i, sys L R a b (spoke L (c i) z (s i)) u = 0 := by
    have zero : ∑ i, dir z (s i) u = 0 := by
      simp only [expand]
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by rw [← sum_mul,cancel,zero_mul]
    simp only [sys,spoke,rows,AddMonoidHom.sub_apply,AddMonoidHom.add_apply,
      AddMonoidHom.smul_apply,nsmul_eq_mul,atPin L R a b u hu]
    rw [sum_sub_distrib,sum_add_distrib,zero,add_zero,← sum_mul,← sum_mul,cost,sub_self]
  exact fun i => (sum_eq_zero_iff_of_nonneg (fun j _ => hu (spoke L (c j) z (s j)))).mp
    sum0 i (mem_univ _)

open F7
def colors : Fin 4 → Fin 8 := ![0,1,2,7]
def center : X := fun i => decide (i ∈ ({0,11,13,18} : Finset (Fin 20)))
def signs : Fin 4 → Fin 24 → Bool :=
  ![fun j => decide (j ∉ ({19,20,22} : Finset (Fin 24))),
    fun j => decide (j ∉ ({1,11,12,17,18} : Finset (Fin 24))),
    fun j => decide (j ∈ ({1,11,12,17,18,19,20,22} : Finset (Fin 24))),
    fun _ => false]

theorem outside : ∀ c d : Fin 8, distance alpha (pin F7.L c) center +
    distance alpha center (pin F7.L d) ≠ distance alpha (pin F7.L c) (pin F7.L d) := by
  decide

theorem forced (u : Lift (Fin 20) 24) (hu : feasible (sys F7.L F7.R alpha beta) u) :
    ∀ i, sys F7.L F7.R alpha beta (spoke F7.L (colors i) center (signs i)) u = 0 :=
  balance _ _ _ _ colors center signs (by decide) (by decide) u hu


def localLabel : Fin 24 → ℕ :=
  ![3,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0]

theorem four_only :
    (∀ j, localLabel j ≤ beta j) ∧ ∀ i,
    ((distance alpha (pin F7.L (colors i)) center : ℕ) : ℤ) +
      (∑ j, sign (signs i) j * (localLabel j : ℤ)) =
        endpoint F7.R beta (colors i) (signs i) := by decide
end Emergence.SignedStar
