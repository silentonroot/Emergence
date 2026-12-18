module
public import Emergence.OmegaStage8Native
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section
namespace Emergence.Minor
open Matrix Finset
variable {I J : Type} [Fintype I] [Fintype J]

theorem square (r : I → J → ℝ) (ker : ∀ v : J → ℝ, (∀ i, r i ⬝ᵥ v = 0) → v = 0) :
    ∃ a : J → I, Function.Injective (Matrix.of (r ∘ a)).mulVec := by
  classical
  obtain ⟨K,b,hb,hsp,hli⟩ := exists_linearIndependent' ℝ r
  let := Fintype.ofInjective b hb
  have test (v : J → ℝ) (h : ∀ k, r (b k) ⬝ᵥ v = 0) : v = 0 := by
    apply ker
    intro i
    have hi : r i ∈ Submodule.span ℝ (Set.range (r ∘ b)) := by
      rw [hsp]
      exact Submodule.subset_span (Set.mem_range_self i)
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ v = 0) ?_ (zero_dotProduct _) ?_ ?_ hi
    · rintro _ ⟨k,rfl⟩
      exact h k
    · intro x y _ _ hx hy
      rw [add_dotProduct,hx,hy,zero_add]
    · intro c x _ hx
      rw [smul_dotProduct,hx,smul_zero]
  have inj : Function.Injective (Matrix.of (r ∘ b)).mulVecLin := by
    intro x y h
    apply sub_eq_zero.mp
    apply test
    intro i
    rw [dotProduct_sub,sub_eq_zero]
    exact congrFun h i
  have card : Fintype.card J = Fintype.card K := by
    apply le_antisymm
    · simpa using LinearMap.finrank_le_finrank_of_injective inj
    · simpa using hli.fintype_card_le_finrank
  let e := Fintype.equivOfCardEq card
  refine ⟨b ∘ e,fun x y h => inj ?_⟩
  ext k
  obtain ⟨j,rfl⟩ := e.surjective k
  exact congrFun h j

def slack (A : I → J → ℤ) (b : I → ℤ) (x : J → ℝ) (i : I) :=
  (b i : ℝ) + (fun j => (A i j : ℝ)) ⬝ᵥ x

def positive (A : I → J → ℤ) (b : I → ℤ) (t : I) (x : J → ℝ) :=
  (∀ i, 0 ≤ slack A b x i) ∧ 0 < slack A b x t

def boxed (A : I → J → ℤ) := ∀ v : J → ℝ, v ≠ 0 →
  ∃ i, (fun j => (A i j : ℝ)) ⬝ᵥ v < 0

theorem vertex (A : I → J → ℤ) (b : I → ℤ) (t : I) (box : boxed A)
    (x : J → ℝ) (hx : positive A b t x) :
    ∃ y, positive A b t y ∧ (∀ i, slack A b x i = 0 → slack A b y i = 0) ∧
      ∃ a : J → I, (∀ j, slack A b y (a j) = 0) ∧
        Function.Injective (Matrix.of (fun i j => (A (a i) j : ℝ))).mulVec := by
  classical
  let r := fun i j => (A i j : ℝ)
  let act := fun z => univ.filter (fun i => slack A b z i = 0)
  let good := fun z => positive A b t z ∧ act x ⊆ act z
  let C := (range (Fintype.card I + 1)).filter (fun n => ∃ z, good z ∧ (act z).card = n)
  have mem (z) (h : good z) : (act z).card ∈ C :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),z,h,rfl⟩
  obtain ⟨n,hn,hm⟩ := C.exists_max_image id ⟨_,mem x ⟨hx,Subset.rfl⟩⟩
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp hn).2
  have active (z i) : i ∈ act z ↔ slack A b z i = 0 := by simp [act]
  refine ⟨y,hy.1,fun i hi => (active y i).mp (hy.2 ((active x i).mpr hi)),?_⟩
  have stop (v : J → ℝ) (hv : ∀ i ∈ act y, r i ⬝ᵥ v = 0)
      (ht : 0 ≤ r t ⬝ᵥ v) : v = 0 := by
    by_contra ne
    obtain ⟨i,hi⟩ := box v ne
    let D := univ.filter (fun i => r i ⬝ᵥ v < 0)
    obtain ⟨k,hk,hmin⟩ := D.exists_min_image (fun j => slack A b y j / -(r j ⬝ᵥ v))
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have hk' := (mem_filter.mp hk).2
    let c := slack A b y k / -(r k ⬝ᵥ v)
    have hc : 0 ≤ c := div_nonneg (hy.1.1 k) (neg_nonneg.mpr hk'.le)
    let z := y + c • v
    have eq (j) : slack A b z j = slack A b y j + c * (r j ⬝ᵥ v) := by
      unfold slack z r
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul,add_assoc]
    have sub : act y ⊆ act z := by
      intro j hj
      rw [active,eq,hv j hj,mul_zero,add_zero]
      exact (active _ _).mp hj
    have hz : good z := by
      refine ⟨⟨fun j => ?_,?_⟩,hy.2.trans sub⟩
      · rw [eq]
        rcases lt_or_ge (r j ⬝ᵥ v) 0 with neg|pos
        · have h := (le_div_iff₀ (neg_pos.mpr neg)).mp
            (show c ≤ _ from hmin j (mem_filter.mpr ⟨mem_univ _,neg⟩))
          rw [mul_neg] at h
          exact neg_le_iff_add_nonneg.mp h
        · exact add_nonneg (hy.1.1 _) (mul_nonneg hc pos)
      · rw [eq]
        exact add_pos_of_pos_of_nonneg hy.1.2 (mul_nonneg hc ht)
    have kz : k ∈ act z := by
      rw [active,eq,← eq_neg_iff_add_eq_zero,← mul_neg]
      exact (div_mul_cancel₀ _ (neg_pos.mpr hk').ne').symm
    exact (card_lt_card (show act y ⊂ act z from
      ⟨sub,fun h => hk'.ne (hv _ (h kz))⟩)).not_ge (hm _ (mem z hz))
  obtain ⟨a,ha⟩ := square (fun i : ↥(act y) => r i.val) (by
    intro v hv
    rcases le_total 0 (r t ⬝ᵥ v) with h|h
    · exact stop v (fun i hi => hv ⟨i,hi⟩) h
    · apply neg_eq_zero.mp
      apply stop
      · intro i hi
        rw [dotProduct_neg,hv ⟨i,hi⟩,neg_zero]
      · rw [dotProduct_neg]
        exact neg_nonneg.mpr h)
  exact ⟨fun j => (a j).val,fun j => (active _ _).mp (a j).property,ha⟩


omit [Fintype I] in
theorem denom [DecidableEq J] (M : Matrix J J ℤ) (c : J → ℤ)
    (bound : ∀ i j, |M i j| ≤ 1)
    (inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix M).mulVec)
    (y : J → ℝ) (eq : (Int.castRingHom ℝ).mapMatrix M *ᵥ y = fun i => (c i : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (Fintype.card J).factorial ∧
      ∃ z : J → ℤ, ∀ j, (z j : ℝ) = (k : ℝ) * y j := by
  let f := Int.castRingHom ℝ
  have ne : M.det ≠ 0 := by
    intro h
    have hn := ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp inj)).ne_zero
    exact hn ((f.map_det M).symm.trans ((congrArg f h).trans (map_zero f)))
  refine ⟨M.det.natAbs,Int.natAbs_pos.mpr ne,?_,?_⟩
  · apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs,det_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm J, (1:ℤ) := by
        apply sum_le_sum
        intro σ _
        have k : |∏ i, M (σ i) i| ≤ 1 := by
          rw [abs_prod]
          simpa using (prod_le_prod₀ (s := univ) (f := fun i => |M (σ i) i|) (g := fun _ => (1:ℤ)) (fun _ _ => abs_nonneg _) (fun _ _ => bound _ _))
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simpa [h] using k
      _ = _ := by simp [Fintype.card_perm]
  · let z := M.adjugate *ᵥ c
    have he : (fun i => (z i : ℝ)) = (M.det : ℝ) • y := by
      calc
        _ = f.mapMatrix M.adjugate *ᵥ (fun i => (c i : ℝ)) := by
          ext i
          simp [z,mulVec,dotProduct,f]
        _ = _ := by
          rw [← eq,mulVec_mulVec,← map_mul,adjugate_mul]
          have e : f.mapMatrix (M.det • (1 : Matrix J J ℤ)) =
              (M.det : ℝ) • (1 : Matrix J J ℝ) := by
            ext i j
            change ((M.det * (1 : Matrix J J ℤ) i j : ℤ) : ℝ) = (M.det : ℝ) * (1 : Matrix J J ℝ) i j
            simp [Matrix.one_apply]
          rw [e,smul_mulVec,one_mulVec]
    rcases Int.natAbs_eq_iff.mp (show M.det.natAbs = M.det.natAbs from rfl) with h|h
    · refine ⟨z,fun j => ?_⟩
      have k : (z j : ℝ) = (M.det : ℝ) * y j := congrFun he j
      rw [h,Int.cast_natCast] at k
      exact k
    · refine ⟨-z,fun j => ?_⟩
      have k : (z j : ℝ) = (M.det : ℝ) * y j := congrFun he j
      rw [h,Int.cast_neg,Int.cast_natCast,neg_mul] at k
      rw [Pi.neg_apply,Int.cast_neg,k,neg_neg]

theorem strict (A : I → J → ℤ) (b : I → ℤ) (t : I) (box : boxed A)
    (bound : ∀ i j, |A i j| ≤ 1) (x : J → ℝ) (hx : positive A b t x) :
    ∃ k : ℕ, 0 < k ∧ k ≤ (Fintype.card J).factorial ∧ ∃ z : J → ℤ,
      (∀ i, 0 ≤ b i * k + A i ⬝ᵥ z) ∧ 0 < b t * k + A t ⬝ᵥ z ∧
      ∀ i, slack A b x i = 0 → b i * k + A i ⬝ᵥ z = 0 := by
  classical
  obtain ⟨y,hy,hsub,a,hact,hinj⟩ := vertex A b t box x hx
  let M : Matrix J J ℤ := Matrix.of (A ∘ a)
  obtain ⟨k,hk,hb,z,hz⟩ := denom M (fun i => -b (a i)) (fun i => bound (a i)) hinj y (by
    ext i
    rw [Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right (hact i))
  have he (i) : ((b i * (k:ℤ) + A i ⬝ᵥ z : ℤ) : ℝ) = (k:ℝ) * slack A b y i := by
    unfold slack dotProduct
    rw [mul_add,mul_sum]
    push_cast
    congr 1
    · exact mul_comm _ _
    · apply sum_congr rfl
      intro j _
      rw [hz,mul_left_comm]
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨k,hk,hb,z,fun i => ?_,?_,fun i hi => ?_⟩
  · exact Int.cast_nonneg_iff (R := ℝ) |>.mp ((he i).symm ▸ mul_nonneg hp.le (hy.1 i))
  · exact Int.cast_pos (R := ℝ) |>.mp ((he t).symm ▸ mul_pos hp hy.2)
  · apply Int.cast_injective (α := ℝ)
    rw [he,hsub i hi,mul_zero,Int.cast_zero]


end Emergence.Minor
