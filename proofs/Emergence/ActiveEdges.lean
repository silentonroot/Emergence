module
public import Emergence.ActiveHeight
import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Emergence.ActiveEdges
open NativeTail NativeMinor Slack Finset Weighted
variable {d : ℕ}

def term (b : Bool) (x : ℤ) := if b then x else -x
def slope (x y : ℤ) := if x = 0 then |y| else if x > 0 then y else -y
def cost (s : Fin d → Bool) (x : Fin d → ℤ) := ∑ j, term (s j) (x j)

theorem compressed (x y : Fin d → ℤ) (b : ℤ) :
    (∀ s, cost s x = ∑ j, |x j| → cost s y ≤ b) ↔ ∑ j, slope (x j) (y j) ≤ b := by
  constructor
  · intro h
    let s := fun j => decide (if x j = 0 then y j ≥ 0 else x j > 0)
    have hx : cost s x = ∑ j, |x j| := by
      apply sum_congr rfl
      intro j _
      rcases lt_trichotomy (x j) 0 with t|t|t
      · simp [term,s,t.ne,not_lt.mpr t.le,abs_of_neg t]
      · simp [term,s,t]
      · simp [term,s,t.ne',t,abs_of_pos t]
    have hy : cost s y = ∑ j, slope (x j) (y j) := by
      apply sum_congr rfl
      intro j _
      by_cases e : x j = 0
      · rcases lt_or_ge (y j) 0 with t|t
        · simp [term,s,e,slope,not_le.mpr t,abs_of_neg t]
        · simp [term,s,e,slope,t,abs_of_nonneg t]
      · simp [term,s,slope,e]
    exact hy ▸ h s hx
  · intro h s he
    have le (j) (_ : j ∈ (univ : Finset (Fin d))) : term (s j) (x j) ≤ |x j| := by
      unfold term
      split
      · exact le_abs_self _
      · exact neg_le_abs _
    have eq := (sum_eq_sum_iff_of_le le).mp he
    apply le_trans _ h
    apply sum_le_sum
    intro j hj
    have e := eq j hj
    rcases lt_trichotomy (x j) 0 with t|t|t
    · rw [abs_of_neg t] at e
      have k : s j = false := by
        cases hs : s j
        · rfl
        · simp [term,hs] at e
          exact (t.not_ge (e.symm ▸ neg_nonneg.mpr t.le)).elim
      simp [term,k,slope,t.ne,not_lt.mpr t.le]
    · rw [t]
      simp only [slope,ite_true,term]
      split
      · exact le_abs_self _
      · exact neg_le_abs _
    · rw [abs_of_pos t] at e
      have k : s j = true := by
        cases hs : s j
        · simp [term,hs] at e
          exact (t.not_ge (e ▸ neg_nonpos.mpr t.le)).elim
        · rfl
      simp [term,k,slope,t.ne',t]

variable {I : Type} [Fintype I] {p : ℕ}
variable (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p)) (a : I → ℕ) (b : Fin d → ℕ)
open scoped Classical

def near (x y : Word I) := ∃ i, ∀ j, j ≠ i → x j = y j
def selected : Facet I p d → Prop
  | .inr (.inr (.inr (x,y,_))) => near x.val y.val
  | _ => True

def test (i : Subtype (selected (I := I) (p := p) (d := d))) := sys L R a b i.val

theorem paths (u : Lift I d) :
    feasible (test L R a b) u ↔ feasible (sys L R a b) u := by
  refine ⟨fun h i => ?_,fun h i => h i.val⟩
  rcases i with i|i|i|⟨x,y,s⟩
  · exact h ⟨.inl i,trivial⟩
  · exact h ⟨.inr (.inl i),trivial⟩
  · exact h ⟨.inr (.inr (.inl i)),trivial⟩
  let mix (T : Finset I) (i : I) := if i ∈ T then y.val i else x.val i
  have chain (T : Finset I) :
      dir x.val s u ≤ (↑(∑ i ∈ T, if x.val i = y.val i then 0 else a i) : ℤ) * height u +
        dir (mix T) s u := by
    induction T using Finset.induction_on with
    | empty => simp [mix]
    | @insert i T hi ih =>
      rw [sum_insert hi,Nat.cast_add,add_mul]
      have e : near (mix T) (mix (insert i T)) := by
        exact ⟨i,fun j hj => by simp [mix,hj]⟩
      have k : distance a (mix T) (mix (insert i T)) =
          if x.val i = y.val i then 0 else a i := by
        unfold distance
        rw [sum_eq_single i]
        · simp [mix,hi]
        · intro j _ hj
          simp [mix,hj]
        · simp
      have r := h ⟨.inr (.inr (.inr (⟨mix T,trivial⟩,⟨mix (insert i T),trivial⟩,s))),e⟩
      change 0 ≤ (distance a (mix T) (mix (insert i T)) • (height : Lift I d →+ ℤ)) u +
        dir (mix (insert i T)) s u - dir (mix T) s u at r
      rw [k,AddMonoidHom.smul_apply,nsmul_eq_mul] at r
      rw [add_comm (_ * height u) (_ * height u),add_assoc]
      exact ih.trans (add_le_add_right (sub_nonneg.mp r) _)
  change 0 ≤ (distance a x.val y.val • (height : Lift I d →+ ℤ)) u + dir y.val s u - dir x.val s u
  rw [AddMonoidHom.smul_apply,nsmul_eq_mul,sub_nonneg]
  simpa [mix,distance] using chain univ

theorem edge_equiv (u z : Lift I d) (h : feasible (sys L R a b) u) :
    Active.dir (test L R a b) u z ↔ Active.dir (sys L R a b) u z := by
  rw [Active.repair (test L R a b) u ((paths L R a b u).mpr h) z,Active.repair _ _ h z]
  exact exists_congr fun _ => paths _ _ _ _ _


theorem active_signs (x y : Fin d → ℤ) (c r : ℤ) (h : ∑ j, |x j| ≤ c) :
    (∀ s, c - cost s x = 0 → 0 ≤ r - cost s y) ↔
    (∑ j, |x j| = c → ∑ j, slope (x j) (y j) ≤ r) := by
  constructor
  · intro ok eq
    apply (compressed _ _ _).mp
    intro s hs
    exact sub_nonneg.mp (ok s (sub_eq_zero.mpr (eq.symm.trans hs.symm)))
  · intro ok s hs
    have le : cost s x ≤ ∑ j, |x j| := by
      apply sum_le_sum
      intro j _
      unfold term
      split
      · exact le_abs_self _
      · exact neg_le_abs _
    have eq := le_antisymm h ((sub_eq_zero.mp hs).trans_le le)
    exact sub_nonneg.mpr ((compressed _ _ _).mpr (ok eq) s
      ((sub_eq_zero.mp hs).symm.trans eq.symm))

def delta (x y : Word I) (u : Lift I d) (j : Fin d) := u.2 y j - u.2 x j

theorem edge_row (x y : Word I) (t : Fin d → Bool) (u : Lift I d) :
    sys L R a b (.inr (.inr (.inr (⟨y,trivial⟩,⟨x,trivial⟩,t)))) u =
      ((distance a y x : ℕ) : ℤ) * height u - cost t (delta x y u) := by
  change (distance a y x • (height : Lift I d →+ ℤ)) u + dir x t u - dir y t u = _
  rw [AddMonoidHom.smul_apply,nsmul_eq_mul,add_sub_assoc,← neg_sub,← sub_eq_add_neg]
  congr 1
  rw [dir,dir,AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  cases t j <;> simp [term,axis,delta,sub_eq_add_neg,add_comm]


theorem pair (x y : Word I) (u z : Lift I d) (hu : feasible (sys L R a b) u) :
    (∀ t, sys L R a b (.inr (.inr (.inr (⟨y,trivial⟩,⟨x,trivial⟩,t)))) u = 0 →
      0 ≤ sys L R a b (.inr (.inr (.inr (⟨y,trivial⟩,⟨x,trivial⟩,t)))) z) ↔
    (∑ j, |delta x y u j| = ((distance a y x : ℕ) : ℤ)*height u →
      ∑ j, slope (delta x y u j) (delta x y z j) ≤ ((distance a y x : ℕ) : ℤ)*height z) := by
  simp only [edge_row]
  apply active_signs
  let t := fun j => decide (0 ≤ delta x y u j)
  have k := hu (.inr (.inr (.inr (⟨y,trivial⟩,⟨x,trivial⟩,t))))
  rw [edge_row,sub_nonneg] at k
  apply le_trans _ k
  apply sum_le_sum
  intro j _
  rcases lt_or_ge (delta x y u j) 0 with h|h
  · simp [t,term,not_le.mpr h,abs_of_neg h]
  · simp [t,term,h,abs_of_nonneg h]

end Emergence.ActiveEdges
