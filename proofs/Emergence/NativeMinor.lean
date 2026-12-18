module
public import Emergence.ActiveMinor
import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace Emergence.NativeMinor
open NativeTail Weighted Counts Minor Slack Finset
variable {I : Type} [Fintype I] {p d : ℕ}
abbrev Col (I : Type) (d : ℕ) := Word I × Fin d
abbrev Facet (I : Type) (p d : ℕ) := Row (fun _ : Word I => True) p d

open scoped Classical
def unit (j : Col I d) : Lift I d :=
  (0,fun x k => if x = j.1 ∧ k = j.2 then 1 else 0)

def labels (u : Lift I d) (j : Col I d) := u.2 j.1 j.2

theorem combine (u : Lift I d) (s : Lift I d →+ ℤ) :
    s u = s (1,0) * u.1 + (fun j => s (unit j)) ⬝ᵥ labels u := by
  classical
  have eq : u.1 • ((1,0) : Lift I d) + ∑ j, labels u j • unit j = u := by
    apply Prod.ext
    · rw [Prod.fst_add,Prod.smul_fst,Prod.fst_sum]
      simp [unit]
    · ext x k
      rw [Prod.snd_add,Prod.smul_snd,Prod.snd_sum,Pi.add_apply,Finset.sum_apply,
        Pi.add_apply,Finset.sum_apply,sum_eq_single (x,k)]
      · simp [unit,labels]
      · rintro ⟨y,l⟩ _ hne
        have h : ¬(x = y ∧ k = l) := fun h => hne (Prod.ext h.1.symm h.2.symm)
        simp [unit,h]
      · simp
  calc
    _ = s (u.1 • ((1,0) : Lift I d) + ∑ j, labels u j • unit j) := congrArg s eq.symm
    _ = _ := by
      rw [map_add,map_zsmul,zsmul_eq_mul,mul_comm,map_sum]
      congr 1
      exact sum_congr rfl fun j _ => by rw [map_zsmul,zsmul_eq_mul,mul_comm,Int.cast_id]

theorem single (x : Word I) (t : Fin d → Bool) (j : Col I d) :
    dir x t (unit j) = if x = j.1 then (if t j.2 then 1 else -1) else 0 := by
  classical
  rw [dir,AddMonoidHom.finsetSum_apply,sum_eq_single j.2]
  · by_cases h : x = j.1 <;> cases t j.2 <;> simp [axis,unit,h]
  · intro k _ hk
    split <;> simp [axis,unit,hk]
  · simp

variable (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p))
    (a : I → ℕ) (b : Fin d → ℕ)
abbrev sys := rows L R a b (fun _ => True)
def coeff (i : Facet I p d) (j : Col I d) := sys L R a b i (unit j)
def offset (i : Facet I p d) := sys L R a b i (1,0)

theorem small (i : Facet I p d) (j : Col I d) : |coeff L R a b i j| ≤ 1 := by
  classical
  rcases i with _|⟨x,k,t⟩|⟨c,k,t⟩|⟨x,y,t⟩
  · exact (abs_zero (α := ℤ)).le.trans zero_le_one
  · cases t <;> simp [coeff,sys,rows,axis,height,unit] <;> split <;> simp
  · cases t <;> simp [coeff,sys,rows,axis,height,unit] <;> split_ifs <;> simp
  · change |(_ • (height : Lift I d →+ ℤ)) (unit j) + dir y.val t (unit j) -
        dir x.val t (unit j)| ≤ 1
    rw [AddMonoidHom.smul_apply,show height (unit j) = 0 from rfl,smul_zero,zero_add,single,single]
    split_ifs <;> simp

theorem box : boxed (coeff L R a b) := by
  classical
  intro v h
  obtain ⟨⟨x,k⟩,hx⟩ := Function.ne_iff.mp h
  change v (x,k) ≠ 0 at hx
  rcases lt_or_gt_of_ne hx with hn|hp
  · refine ⟨.inr (.inl (⟨x,trivial⟩,k,false)),?_⟩
    simpa [coeff,sys,rows,axis,unit,dotProduct, Fintype.sum_prod_type,ite_and] using hn
  · refine ⟨.inr (.inl (⟨x,trivial⟩,k,true)),?_⟩
    simpa [coeff,sys,rows,axis,unit,height,dotProduct,Fintype.sum_prod_type,ite_and] using hp


abbrev limit (I : Type) [Fintype I] (d : ℕ) := (Fintype.card (Col I d)).factorial
def normed (u : Lift I d) := fun j => (labels u j : ℝ) / (u.1 : ℝ)

theorem norm_eq (u : Lift I d) (hu : 0 < u.1) (i : Facet I p d) :
    slack (coeff L R a b) (offset L R a b) (normed u) i =
      (sys L R a b i u : ℝ) / (u.1 : ℝ) := by
  have ne : (u.1:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [combine u (sys L R a b i)]
  unfold slack normed dotProduct coeff offset
  push_cast
  rw [add_div,mul_div_cancel_right₀ _ ne]
  simp only [div_eq_mul_inv,sum_mul,mul_assoc]

theorem convertStrict (t : Facet I p d) (x : Col I d → ℝ)
    (hx : positive (coeff L R a b) (offset L R a b) t x) :
    ∃ u, feasible (sys L R a b) u ∧ 0 < u.1 ∧ u.1 ≤ (limit I d : ℤ) ∧
      0 < sys L R a b t u ∧ ∀ i, slack (coeff L R a b) (offset L R a b) x i = 0 →
        sys L R a b i u = 0 := by
  obtain ⟨k,hk,hb,z,hz,ht,h0⟩ := strict _ _ _ (box L R a b) (small L R a b) x hx
  let u : Lift I d := (k,fun w j => z (w,j))
  have eq (i) : sys L R a b i u = offset L R a b i * k + coeff L R a b i ⬝ᵥ z :=
    combine u _
  exact ⟨u,fun i => (eq i).symm ▸ hz i,(show (0:ℤ) < k by exact_mod_cast hk),Int.ofNat_le.mpr hb,
    (eq t).symm ▸ ht,fun i h => (eq i).trans (h0 i h)⟩

theorem tight (t : Facet I p d) :
    (∃ x, positive (coeff L R a b) (offset L R a b) t x) ↔
      ∃ u, feasible (sys L R a b) u ∧ 0 < u.1 ∧ u.1 ≤ (limit I d : ℤ) ∧
        0 < sys L R a b t u := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,hu,hk,hb,ht,_⟩ := convertStrict L R a b t x h
    exact ⟨u,hu,hk,hb,ht⟩
  · rintro ⟨u,h,hk,_,ht⟩
    have hp : 0 < (u.1:ℝ) := by exact_mod_cast hk
    refine ⟨normed u,fun i => ?_,?_⟩
    · rw [norm_eq _ _ _ _ u hk]
      exact div_nonneg (Int.cast_nonneg (h i)) hp.le
    · rw [norm_eq _ _ _ _ u hk]
      exact div_pos (Int.cast_pos.mpr ht) hp

theorem shrink (u : Lift I d) (h : feasible (sys L R a b) u) (hk : 0 < height u) :
    ∃ v, feasible (sys L R a b) v ∧ 0 < height v ∧ height v ≤ (limit I d : ℤ) ∧
      ∀ i, sys L R a b i u = 0 → sys L R a b i v = 0 := by
  have hp : 0 < (u.1:ℝ) := Int.cast_pos.mpr hk
  have ht : positive (coeff L R a b) (offset L R a b) (.inl ()) (normed u) := by
    constructor
    · intro i
      rw [norm_eq _ _ _ _ u hk]
      exact div_nonneg (Int.cast_nonneg (h i)) hp.le
    · rw [norm_eq _ _ _ _ u hk]
      exact div_pos hp hp
  obtain ⟨v,hv,hk',hb,_,hz⟩ := convertStrict _ _ _ _ _ _ ht
  exact ⟨v,hv,hk',hb,fun i hi => hz i (by rw [norm_eq _ _ _ _ u hk,hi,Int.cast_zero,zero_div])⟩

theorem tight_all (t : Facet I p d)
    (pos : ∃ w, feasible (sys L R a b) w ∧ 0 < height w) :
    (∃ x, positive (coeff L R a b) (offset L R a b) t x) ↔
      ∃ u, feasible (sys L R a b) u ∧ 0 < sys L R a b t u := by
  constructor
  · rw [tight]
    rintro ⟨u,hu,_,_,ht⟩
    exact ⟨u,hu,ht⟩
  · rintro ⟨u,hu,ht⟩
    obtain ⟨w,hw,hp⟩ := pos
    have hp' : 0 < ((w+u).1:ℝ) := Int.cast_pos.mpr (add_pos_of_pos_of_nonneg hp (hu (.inl ())))
    have hk : 0 < (w+u).1 := Int.cast_pos.mp hp'
    refine ⟨normed (w+u),fun i => ?_,?_⟩
    · rw [norm_eq _ _ _ _ _ hk]
      exact div_nonneg (Int.cast_nonneg (Slack.add hw hu i)) hp'.le
    · rw [norm_eq _ _ _ _ _ hk,map_add]
      exact div_pos (Int.cast_pos.mpr (add_pos_of_nonneg_of_pos (hw _) ht)) hp'

end Emergence.NativeMinor
