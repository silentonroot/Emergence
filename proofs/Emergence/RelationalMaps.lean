module
public import Emergence.Directional
public import Emergence.ResidueBound
@[expose] public section
noncomputable section
namespace Emergence.RelationalMaps
open Directional Progression Emergence.Dyadic OmegaStage4Generative
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem ext (L K : E I →ₗ[ℝ] E J) (h : ∀ x, L (inc x) = K (inc x)) : L = K := by
  classical
  apply LinearMap.ext
  intro y
  let e (i : I) : D I := Pi.single i (zInvPInt 2 1)
  have eq : ∑ i, y i • inc (e i) = y := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [inc,e,v,Marked.emb,zInvPInt]
    · intro i _ hi
      change y i * v (e i j) = 0
      rw [show e i j = 0 from Pi.single_eq_of_ne hi.symm _,map_zero,mul_zero]
    · simp
  conv_lhs => rw [← eq,map_sum]
  conv_rhs => rw [← eq,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

def preserves (F : D I → D J) := ∀ x z y, mid x z y → mid (F x) (F z) (F y)

omit [Fintype J] in
theorem extend (F : D I → D J) (hf : preserves F) :
    ∃! L : E I →ₗ[ℝ] E J, ∀ x, inc (F x) = L (inc x) + inc (F 0) := by
  classical
  have add (x y) : F x + F y = F (x+y) + F 0 := by
    obtain ⟨z,h,_⟩ := middle x y
    exact (hf x z y h).trans (Eq.symm (hf (x+y) z 0 (by unfold mid; rw [add_zero]; exact h)))
  let g : D I →+ D J := {
    toFun := fun x => F x - F 0
    map_zero' := sub_self _
    map_add' := fun x y => by
      rw [sub_add_sub_comm,add,sub_add_eq_sub_sub,add_sub_cancel_right] }
  let e (i : I) (t : G) : D I := Pi.single i t
  have axis (i) (t) : inc (g (e i t)) = v t • inc (g (e i (zInvPInt 2 1))) := by
    funext j
    let f : G →+ G := {
      toFun := fun a => g (e i a) j
      map_zero' := by simp [e]
      map_add' := fun a b => by simp [e,Pi.single_add] }
    exact (Marked.endo 2 f t).trans (mul_comm _ _)
  let L : E I →ₗ[ℝ] E J := {
    toFun := fun x => ∑ i, x i • inc (g (e i (zInvPInt 2 1)))
    map_add' := fun x y => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := fun c x => by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
      RingHom.id_apply,Finset.smul_sum] }
  have act (x) : inc (F x) = L (inc x) + inc (F 0) := by
    have eq : ∑ i, e i (x i) = x := by
      ext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp [e]
      · exact fun i _ hi => Pi.single_eq_of_ne hi.symm _
      · simp
    apply sub_eq_iff_eq_add.mp
    rw [← map_sub]
    change inc (g x) = _
    conv_lhs => rw [← eq,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => axis i (x i)
  exact ⟨L,act,fun K hk => ext K L fun x => add_right_cancel ((hk x).symm.trans (act x))⟩

theorem covariance (F : D I ≃ D J) (hf : preserves F) (hg : preserves F.symm) :
    ∃ L : E I ≃ₗ[ℝ] E J, (∀ x, inc (F x) = L (inc x) + inc (F 0)) ∧
      ∀ V : Submodule ℝ (E I), ∀ S, F '' S ∈ tube (V.map L.toLinearMap) ↔ S ∈ tube V := by
  obtain ⟨A,ha,_⟩ := extend F hf
  obtain ⟨B,hb,_⟩ := extend F.symm hg
  have left : B.comp A = LinearMap.id := by
    apply ext
    intro x
    have eq := hb (F x)
    rw [F.symm_apply_apply,ha,map_add,add_assoc,← hb,F.symm_apply_apply,map_zero,add_zero] at eq
    exact eq.symm
  have right : A.comp B = LinearMap.id := by
    apply ext
    intro x
    have eq := ha (F.symm x)
    rw [F.apply_symm_apply,hb,map_add,add_assoc,← ha,F.apply_symm_apply,map_zero,add_zero] at eq
    exact eq.symm
  let L : E I ≃ₗ[ℝ] E J := { A with
    invFun := B
    left_inv := fun x => LinearMap.congr_fun left x
    right_inv := fun y => LinearMap.congr_fun right y }
  refine ⟨L,ha,fun V S => ⟨fun h => ?_,(transport V (V.map A) A _ _ ha).mpr le_rfl S⟩⟩
  have sub : (V.map A).map B ≤ V := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [show B (A x) = x from LinearMap.congr_fun left x]
  have k := (transport (V.map A) V B _ _ hb).mpr sub _ h
  rwa [Set.image_image,show (fun x => F.symm (F x)) = id from funext F.symm_apply_apply,
    Set.image_id] at k
end Emergence.RelationalMaps

namespace Emergence.RationalRepair
open Slack
variable {G I V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]

theorem hull (s : I → G →+ ℤ) (e : G →+ V) (inj : Function.Injective e) (z : G) :
    e z ∈ Submodule.span ℚ (e '' {x | feasible s x}) ↔
      ∃ x, feasible s x ∧ feasible s (x+z) := by
  have nn (x) (hx : feasible s x) (n : ℕ) : feasible s (n • x) := by
    intro i
    rw [map_nsmul,nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (hx i)
  constructor
  · intro hz
    let P := fun v : V => ∃ n : ℕ, 0 < n ∧ ∃ x y, feasible s x ∧ feasible s y ∧
      n • v = e y - e x
    have zero : feasible s 0 := fun i => (map_zero (s i)).ge
    have lift : P (e z) := by
      refine Submodule.span_induction (p := fun v _ => P v) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y,hy,rfl⟩
        exact ⟨1,one_pos,0,y,zero,hy,by rw [one_smul,map_zero,sub_zero]⟩
      · exact ⟨1,one_pos,0,0,zero,zero,by rw [one_smul,sub_self]⟩
      · rintro v w _ _ ⟨n,hn,x,y,hx,hy,k⟩ ⟨m,hm,a,b,ha,hb,l⟩
        refine ⟨m*n,mul_pos hm hn,m • x+n • a,m • y+n • b,Slack.add (nn _ hx _) (nn _ ha _),
          Slack.add (nn _ hy _) (nn _ hb _),?_⟩
        rw [smul_add,mul_smul,k,mul_comm,mul_smul,l,smul_sub,smul_sub,map_add,map_add,
          map_nsmul,map_nsmul,map_nsmul,map_nsmul,sub_add_sub_comm]
      · rintro q v _ ⟨n,hn,x,y,hx,hy,k⟩
        have eq : (q.den*n) • (q • v) = q.num • (e y - e x) := by
          rw [← k,mul_smul,smul_comm n q,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
            Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
        refine ⟨q.den*n,mul_pos q.den_pos hn,?_⟩
        rcases Int.natAbs_eq_iff.mp (show q.num.natAbs = q.num.natAbs from rfl) with h|h
        · refine ⟨_,_,nn _ hx q.num.natAbs,nn _ hy q.num.natAbs,?_⟩
          rw [h] at eq
          rw [eq,natCast_zsmul,smul_sub,map_nsmul,map_nsmul]
        · refine ⟨_,_,nn _ hy q.num.natAbs,nn _ hx q.num.natAbs,?_⟩
          rw [h] at eq
          rw [eq,neg_smul,natCast_zsmul,smul_sub,neg_sub,map_nsmul,map_nsmul]
    obtain ⟨n,hn,x,y,hx,hy,eq⟩ := lift
    have he : x+n • z = y := inj (by rw [map_add,map_nsmul,eq,add_sub_cancel])
    exact ⟨x,hx,Residue.saturated s x z n hn hx (he.symm ▸ hy)⟩
  · rintro ⟨x,hx,hy⟩
    have he : e z = e (x+z) - e x := by rw [map_add,add_sub_cancel_left]
    rw [he]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_,hy,rfl⟩) (Submodule.subset_span ⟨_,hx,rfl⟩)

end Emergence.RationalRepair
