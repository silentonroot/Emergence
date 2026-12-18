module
public import Emergence.OmegaStage6
@[expose] public section
namespace Emergence.Classes
open OmegaStage4Generative OmegaStage5StructuralInformation OmegaStage6
variable {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
def cls (f : BQMap G B) : BQEnd G B := Quotient.mk (bqSetoid G B) f
def defect (f : BQMap G B) (x y : G) := f.toFun (x+y) - f.toFun x - f.toFun y

theorem criterion (f : BQMap G B) : IsStrictlyExactifiable B f ↔
    ∃ H : AddSubgroup G, (H : Set G) ∈ B.sets ∧ ∀ x y, defect f x y ∈ H := by
  rw [exactifiable_iff_defect_subgroup_bounded]
  constructor
  · exact fun h => ⟨_,h,fun x y => AddSubgroup.subset_closure ⟨x,y,rfl⟩⟩
  · rintro ⟨H,hH,h⟩
    have sub : AddSubgroup.closure {d | ∃ x y, d = defect f x y} ≤ H := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨x,y,rfl⟩
      exact h x y
    exact B.subset_mem sub hH

theorem interior {f : BQMap G B} (hf : IsStrictlyExactifiable B f)
    {S : Set G} (hs : S ∈ (subgroupInterior B).sets) :
    f.toFun '' S ∈ (subgroupInterior B).sets := by
  obtain ⟨H,hH,hS⟩ := hs
  obtain ⟨K,hK,φ,e⟩ := hf
  let q := QuotientAddGroup.mk' K
  refine ⟨(H.map φ).comap q, B.subset_mem ?_ (B.add_mem (f.bornologous hH) hK),?_⟩
  · rintro a ⟨x,hx,he⟩
    have h : a - f.toFun x ∈ K := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q a - (QuotientAddGroup.mk (f.toFun x) : G ⧸ K) = 0
      rw [e,he,sub_self]
    exact ⟨(f.toFun x,a-f.toFun x),⟨⟨x,hx,rfl⟩,h⟩,add_sub_cancel _ _⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hS hx,(e x).symm⟩

theorem compose {f g : BQMap G B} (hf : IsStrictlyExactifiable B f)
    (hg : IsStrictlyExactifiable B g) : IsStrictlyExactifiable B (f.comp g) := by
  obtain ⟨K,hK,hgk⟩ := (criterion g).mp hg
  obtain ⟨M,hM,hm⟩ := interior hf (S := K) ⟨K,hK,Set.Subset.rfl⟩
  obtain ⟨H,hH,h⟩ := (criterion f).mp hf
  refine (criterion _).mpr ⟨H ⊔ M,sup_subgroup_mem hH hM,fun x y => ?_⟩
  have he : defect (f.comp g) x y =
      defect f (g.toFun x + g.toFun y) (defect g x y) +
      defect f (g.toFun x) (g.toFun y) + f.toFun (defect g x y) := by
    have eq : g.toFun x + g.toFun y + defect g x y = g.toFun (x+y) := by unfold defect; abel
    unfold defect BQMap.comp
    unfold defect at eq
    dsimp only
    rw [eq]
    abel
  rw [he]
  exact (H ⊔ M).add_mem (AddSubgroup.mem_sup_left (H.add_mem (h _ _) (h _ _)))
    (AddSubgroup.mem_sup_right (hm ⟨_,hgk x y,rfl⟩))

theorem exact {f : BQMap G B} (h : ∀ x y, f.toFun (x+y) = f.toFun x + f.toFun y) :
    IsStrictlyExactifiable B f := by
  refine (criterion _).mpr ⟨⊥,bot_subgroup_mem B,fun x y => ?_⟩
  rw [defect,h,add_sub_cancel_left,sub_self]
  exact zero_mem _

def X (B : GroupBornologyIdeal G) : Subring (BQEnd G B) where
  carrier := {a | ∃ f, IsStrictlyExactifiable B f ∧ cls f = a}
  zero_mem' := ⟨BQMap.zero B, exact (fun _ _ => (zero_add _).symm),rfl⟩
  one_mem' := ⟨BQMap.id B, exact (fun _ _ => rfl),rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_, compose hf hg,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    obtain ⟨H,hH,h⟩ := (criterion f).mp hf
    obtain ⟨K,hK,k⟩ := (criterion g).mp hg
    refine ⟨f.add g,(criterion _).mpr ⟨H ⊔ K,sup_subgroup_mem hH hK,fun x y => ?_⟩,rfl⟩
    have e : defect (f.add g) x y = defect f x y + defect g x y := by
      simp only [defect,BQMap.add]; abel
    rw [e]
    exact (H ⊔ K).add_mem (AddSubgroup.mem_sup_left (h x y)) (AddSubgroup.mem_sup_right (k x y))
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨H,hH,h⟩ := (criterion f).mp hf
    refine ⟨f.neg,(criterion _).mpr ⟨H,hH,fun x y => ?_⟩,rfl⟩
    have e : defect f.neg x y = -defect f x y := by simp only [defect,BQMap.neg]; abel
    rw [e]
    exact H.neg_mem (h x y)

theorem membership (f : BQMap G B) : cls f ∈ X B ↔ IsExactifiableModBounded B f := by
  constructor
  · rintro ⟨g,⟨K,hK,φ,e⟩,hg⟩
    have eq : BQEquiv f g := Quotient.exact hg.symm
    obtain ⟨D,hD,h⟩ := eq
    refine ⟨K,hK,φ,D,hD,fun x => ⟨_,h x,?_⟩⟩
    rw [sub_sub_cancel,e]
  · rintro ⟨K,hK,φ,D,hD,h⟩
    choose d hd he using h
    let u := fun x => f.toFun x - d x
    have diff (x y) : u (x+y) - u x - u y ∈ K := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change (QuotientAddGroup.mk (u (x+y)) : G ⧸ K) - QuotientAddGroup.mk (u x) -
        QuotientAddGroup.mk (u y) = 0
      unfold u
      rw [he,he,he,map_add,add_sub_cancel_left,sub_self]
    let g : BQMap G B := {
      toFun := u
      bornologous := by
        intro S hS
        apply B.subset_mem _ (B.sub_mem (f.bornologous hS) hD)
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨(f.toFun x,d x),⟨⟨x,hx,rfl⟩,hd x⟩,rfl⟩
      defect_bounded := ⟨K,hK,diff⟩ }
    have eq : BQEquiv f g := by
      refine ⟨D,hD,fun x => ?_⟩
      change f.toFun x - (f.toFun x - d x) ∈ D
      rw [sub_sub_cancel]
      exact hd x
    exact ⟨g,⟨K,hK,φ,he⟩,(Quotient.sound (s := bqSetoid G B) eq).symm⟩

theorem obstruction : cls halfFloorBQMap ∉ X (finBorn ℤ).toGroupBornologyIdeal :=
  fun h => archimedean_half_not_exactifiable ((membership _).mp h)

theorem full (hs : subgroupClosure B = B) (a : BQEnd G B) : a ∈ X B := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep a
  exact ⟨f,strict_of_sat B hs f,rfl⟩
end Emergence.Classes
