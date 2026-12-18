module
public import Emergence.RelationalMaps
@[expose] public section
noncomputable section
namespace Emergence.Displacements
open Directional Progression RelationalMaps OmegaStage4Generative
variable {I J : Type}

def same (a b c d : D I) := ∃ z, mid b z c ∧ mid a z d
theorem displacement (a b c d : D I) : same a b c d ↔ b-a = d-c := by
  constructor
  · rintro ⟨z,h,g⟩
    exact sub_eq_sub_iff_add_eq_add.mpr ((show b+c = a+d from h.trans g.symm).trans (add_comm a d))
  · intro h
    obtain ⟨z,k,_⟩ := middle b c
    exact ⟨z,k,((sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm d a)).symm.trans k⟩

def shift (v : D I) : Equiv.Perm (D I) where
  toFun x := v+x
  invFun x := x-v
  left_inv x := add_sub_cancel_left v x
  right_inv x := by dsimp only; rw [add_comm,sub_add_cancel]

theorem action (a b x y : D I) : same a b x y ↔ shift (b-a) x = y :=
  (displacement _ _ _ _).trans eq_sub_iff_add_eq

def intrinsic (F : Equiv.Perm (D I)) := ∀ x y, same x (F x) y (F y)
theorem recovery (F : Equiv.Perm (D I)) : intrinsic F ↔ ∃! v, F = shift v := by
  constructor
  · intro h
    refine ⟨F 0 - 0,Equiv.ext fun x => ((action _ _ _ _).mp (h 0 x)).symm,?_⟩
    intro v e
    rw [e,sub_zero]
    exact (add_zero v).symm
  · rintro ⟨v,rfl,_⟩ x y
    rw [displacement]
    change v+x-x = v+y-y
    rw [add_sub_cancel_right,add_sub_cancel_right]

theorem compose (a b : D I) : shift (a+b) = shift a * shift b :=
  Equiv.ext fun x => add_assoc a b x

theorem half (a : D I) : ∃! b, shift b * shift b = shift a := by
  have inj : Function.Injective (shift (I := I)) := by
    intro x y e
    have h : x+0 = y+0 := congrArg (fun f : Equiv.Perm (D I) => f 0) e
    simpa using h
  obtain ⟨z,h,_⟩ := middle a 0
  have e : a = z+z := (add_zero a).symm.trans h
  refine ⟨z,by dsimp only; rw [← compose,← e],?_⟩
  intro w hw
  rw [← compose] at hw
  funext i
  apply Marked.emb_inj 2
  have r := congrArg (Marked.emb 2) (congrFun ((inj hw).trans e) i)
  rw [Pi.add_apply,Pi.add_apply,map_add,map_add,← two_mul,← two_mul] at r
  exact mul_left_cancel₀ two_ne_zero r

theorem transport (F : D I → D J) (hf : preserves F) (a b x : D I) :
    F (shift (b-a) x) = shift (F b-F a) (F x) := by
  obtain ⟨z,h,k⟩ := (action a b x _).mpr rfl
  exact ((action _ _ _ _).mp ⟨F z,hf _ _ _ h,hf _ _ _ k⟩).symm

theorem directions [Fintype I] (F : D I → D J) (hf : preserves F) :
    ∃! L : E I →ₗ[ℝ] E J, ∀ a b, inc (F b-F a) = L (inc (b-a)) := by
  obtain ⟨L,h,uniq⟩ := RelationalMaps.extend F hf
  refine ⟨L,fun a b => ?_,fun K g => uniq K fun x => ?_⟩
  · rw [map_sub,h b,h a,add_sub_add_right_eq_sub,map_sub,map_sub]
  · have e := g 0 x
    rw [map_sub,sub_zero] at e
    exact sub_eq_iff_eq_add.mp e
end Emergence.Displacements
