module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
@[expose] public section
namespace Emergence.Calibration

abbrev Q := Bool × Bool
def w (b : ℕ) (x y : Q) := (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else b)
def edge (x y : Q) := w 1 x y = 1
def flip (b : Bool) (x : Q) : Q := if b then (!x.1,x.2) else (x.1,!x.2)
def metric (d : Q → Q → ℝ) := (∀ x y, 0 ≤ d x y) ∧
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z)

theorem weighted (b : ℕ) (hb : b = 1 ∨ b = 2) :
    metric (fun x y => w b x y) ∧ ∀ i x y, w b (flip i x) (flip i y) = w b x y := by
  have t : (∀ x y, w b x y = 0 ↔ x = y) ∧ (∀ x y, w b x y = w b y x) ∧
      (∀ x y z, w b x z ≤ w b x y + w b y z) ∧
      ∀ i x y, w b (flip i x) (flip i y) = w b x y := by
    rcases hb with rfl|rfl <;> decide
  exact ⟨⟨fun _ _ => Nat.cast_nonneg _,fun x y => by rw [Nat.cast_eq_zero]; exact t.1 x y,
    fun x y => congrArg Nat.cast (t.2.1 x y),fun x y z => by rw [← Nat.cast_add]; exact Nat.cast_le.mpr (t.2.2.1 x y z)⟩,t.2.2.2⟩

theorem ambiguity : (∀ x y, edge x y ↔ ∃ i, flip i x = y) ∧
    ¬ ∃ F : (Q → Q → Prop) → (Bool → Q → Q) → Q → Q → ℕ,
      F edge flip = w 1 ∧ F edge flip = w 2 := by
  refine ⟨by unfold edge; decide,?_⟩
  rintro ⟨F,h,g⟩
  exact (by decide : w 1 (false,false) (false,true) ≠ w 2 (false,false) (false,true))
    (congrFun (congrFun (h.symm.trans g) _) _)

noncomputable def root (x y : Q) := Real.sqrt (w 1 x y)
theorem snowflake : metric root := by
  obtain ⟨nn,z,s,t⟩ := (weighted 1 (Or.inl rfl)).1
  refine ⟨fun _ _ => Real.sqrt_nonneg _,fun x y => (Real.sqrt_eq_zero (nn x y)).trans (z x y),
    fun x y => congrArg Real.sqrt (s x y),fun x y v => ?_⟩
  apply (Real.sqrt_le_sqrt (t x y v)).trans
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  rw [add_sq,Real.sq_sqrt (nn x y),Real.sq_sqrt (nn y v)]
  exact add_le_add_left (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) _

theorem symmetries (f : Q → Q) :
    (∀ x y, root (f x) (f y) = root x y) ↔ ∀ x y, w 1 (f x) (f y) = w 1 x y := by
  unfold root
  simp only [Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_inj]

theorem nonscalar : ¬ ∃ c : ℝ, ∀ x y, root x y = c * w 1 x y := by
  rintro ⟨c,h⟩
  have e := h (false,false) (false,true)
  have d := h (false,false) (true,true)
  norm_num [root,w] at e d
  rw [← e,one_mul] at d
  have bad := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [d] at bad
  norm_num at bad

theorem geodesic (d : Q → Q → ℝ) (c : ℝ) (z : ∀ x, d x x = 0)
    (u : ∀ x y, edge x y → d x y = c)
    (g : ∀ x y v, edge x y → edge y v → x ≠ v → d x v = d x y + d y v) :
    ∀ x y, d x y = c * w 1 x y := by
  have casesQ : ∀ x y, x = y ∨ w 1 x y = 1 ∨
      (w 1 x y = 2 ∧ ∃ v, w 1 x v = 1 ∧ w 1 v y = 1 ∧ x ≠ y) := by decide
  intro x y
  rcases casesQ x y with rfl|h|⟨h,v,a,b,n⟩
  · simp only [z,w,ite_true,Nat.add_zero,Nat.cast_zero,mul_zero]
  · rw [u _ _ h,h,Nat.cast_one,mul_one]
  · rw [g x v y a b n,u _ _ a,u _ _ b,h,Nat.cast_ofNat,mul_two]
end Emergence.Calibration
