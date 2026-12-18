module
public import Emergence.OmegaStage8Progression
public import Emergence.OmegaStage8Exact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
@[expose] public section
namespace Emergence.Dyadic
open OmegaStage4Generative Progression
abbrev G := ZInvP 2
abbrev v := Marked.emb 2
def convex {A : Type*} (M : Relation3 A) (T : Set A) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z, M x z y → z ∈ T
def basis {A : Type*} (M : Relation3 A) (B : Set (Set A)) :=
  ∀ S ∈ B, ∃ T ∈ B, S ⊆ T ∧ convex M T
def ball (r : ℝ) := {x : G | |v x| ≤ r}

theorem arch_basis : basis mid (archBorn 2).sets := by
  rintro S ⟨n,hn⟩
  refine ⟨ball n,⟨n,fun _ h => h⟩,hn,?_⟩
  intro x hx y hy z hz
  have e := congrArg v hz
  rw [map_add,map_add] at e
  change |v z| ≤ (n : ℝ)
  have t := (abs_add_le (v x) (v y)).trans (add_le_add
    (show |v x| ≤ (n : ℝ) from hx) (show |v y| ≤ (n : ℝ) from hy))
  rw [e,← two_mul,abs_mul,abs_of_pos zero_lt_two,← two_mul] at t
  exact (mul_le_mul_iff_right₀ zero_lt_two).mp t

theorem grid (T : Set G) (h : convex mid T) (N : ℕ)
    (base : ∀ a : ℤ, |(a : ℝ)| ≤ N → zInvPInt 2 a ∈ T)
    (k : ℕ) (x : G) (hx : |v x| ≤ N) (a : ℤ) (e : (2:ℝ)^k * v x = a) : x ∈ T := by
  induction k generalizing x a with
  | zero =>
    rw [pow_zero,one_mul] at e
    have eq : x = zInvPInt 2 a := Marked.emb_inj 2 (by simpa [v,Marked.emb,zInvPInt] using e)
    exact eq.symm ▸ base a (e ▸ hx)
  | succ k ih =>
    obtain ⟨b,hb,hu⟩ : ∃ b : ℤ, |(b : ℝ)| ≤ N ∧ |v x + v x - b| ≤ N := by
      rcases le_total 0 (v x) with hp|hn
      · refine ⟨N,by simp,?_⟩
        rw [Int.cast_natCast,abs_le]
        exact ⟨by linear_combination 2*hp,by linear_combination 2*(abs_le.mp hx).2⟩
      · refine ⟨-(N:ℤ),by simp,?_⟩
        rw [Int.cast_neg,Int.cast_natCast,abs_le]
        exact ⟨by linear_combination 2*(abs_le.mp hx).1,by linear_combination 2*hn⟩
    let y := zInvPInt 2 b
    have ev : v y = b := by simp [y,v,Marked.emb,zInvPInt]
    apply h y (base b hb) (x+x-y) _ x (add_sub_cancel _ _)
    apply ih _ _ (a - 2^k*b)
    · rw [map_sub,map_add,ev,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      rw [← e,pow_succ]; ring
    · rw [map_sub,map_add,ev]; exact hu

structure Basic {A : Type*} (M : Relation3 A) (B : Set (Set A)) : Prop where
  fin : ∀ {S : Set A}, S.Finite → S ∈ B
  down : ∀ {S T : Set A}, S ⊆ T → T ∈ B → S ∈ B
  enlarge : basis M B

structure Regular {A : Type*} (M : Relation3 A) (B : Set (Set A)) : Prop extends Basic M B where
  properSet : Set.univ ∉ B
  join : ∀ {S T}, S ∈ B → T ∈ B → S ∪ T ∈ B
  reflect : ∀ o, ∀ {S}, S ∈ B → {y | ∃ x ∈ S, M x o y} ∈ B

theorem basic_balls {B : Set (Set G)} (hb : Basic mid B) (n : ℕ) : ball n ∈ B := by
  let F := zInvPInt 2 '' Set.Icc (-(n:ℤ)) (n:ℤ)
  have fin : F.Finite := (Set.finite_Icc _ _).image _
  obtain ⟨T,hT,hF,h⟩ := hb.enlarge F (hb.fin fin)
  have base (a : ℤ) (ha : |(a : ℝ)| ≤ n) : zInvPInt 2 a ∈ T :=
    hF ⟨a,by exact_mod_cast (abs_le.mp ha),rfl⟩
  apply hb.down _ hT
  intro x hx
  obtain ⟨k,a,e⟩ := x.property
  apply grid T h n base k x hx a
  change (2:ℝ)^k * (x.val : ℝ) = _
  rw [e]
  push_cast
  exact mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)

theorem least {B : Set (Set G)} (hb : Basic mid B) : (archBorn 2).sets ⊆ B := by
  rintro S ⟨n,h⟩
  exact hb.down (show S ⊆ ball n from h) (basic_balls hb n)

theorem balls (B : CoveringGroupBornology G) (hb : basis mid B.sets) (n : ℕ) :
    ball n ∈ B.sets :=
  basic_balls ⟨B.finite_mem,B.subset_mem,hb⟩ n

theorem half (a b : G) : ∃ z, mid a z b := by
  obtain ⟨k,m,h⟩ := (a+b).property
  refine ⟨zInvPMk 2 m (k+1),Subtype.ext ?_⟩
  change (a+b).val = (m : ℚ)/(2:ℚ)^(k+1)+(m : ℚ)/(2:ℚ)^(k+1)
  rw [h]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem cover (T : Set G) (h : convex mid T) (x : G) (n : ℕ)
    (a b : G) (ha : a ∈ T) (hb : b ∈ T)
    (l : v a ≤ v x) (r : v x ≤ v b) (w : v b - v a ≤ (2:ℝ)^n) :
    ∃ y ∈ T, |v (x-y)| ≤ 1 := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero] at w
    exact ⟨a,ha,by rw [map_sub,abs_of_nonneg (sub_nonneg.mpr l)]; exact (sub_le_sub r (le_refl (v a))).trans w⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := half a b
    have eq := congrArg v hz
    rw [map_add,map_add] at eq
    rw [pow_succ] at w
    rcases le_total (v x) (v z) with t|t
    · exact ih a z ha (h _ ha _ hb _ hz) l t (by linear_combination w/2 - eq/2)
    · exact ih z b (h _ ha _ hb _ hz) hb t r (by linear_combination w/2 + eq/2)


theorem proper : Set.univ ∉ (archBorn 2).sets := by
  rintro ⟨m,h⟩
  have t := h (zInvPInt 2 (m+1)) (Set.mem_univ _)
  change |((((m : ℤ)+1 : ℤ) : ℚ) : ℝ)| ≤ (m:ℝ) at t
  push_cast at t
  exact (not_le_of_gt (lt_add_one _)) ((le_abs_self _).trans t)

theorem regular_of_group (B : CoveringGroupBornology G) (hb : basis mid B.sets)
    (hp : Set.univ ∉ B.sets) : Regular mid B.sets := by
  refine ⟨⟨B.finite_mem,B.subset_mem,hb⟩,hp,B.union_mem,?_⟩
  intro o S hs
  apply B.subset_mem _ (B.sub_mem (B.singleton_mem (o+o)) hs)
  rintro y ⟨x,hx,e⟩
  exact ⟨(o+o,x),⟨rfl,hx⟩,sub_eq_iff_eq_add.mpr (by rw [add_comm y]; exact e.symm)⟩

theorem intrinsic (B : Set (Set G)) : Regular mid B ↔ B = (archBorn 2).sets := by
  constructor
  · intro hb
    apply Set.Subset.antisymm _ (least hb.toBasic)
    intro S hs
    have unit : ball 1 ∈ B := by simpa using basic_balls hb.toBasic 1
    obtain ⟨T,hT,sub,h⟩ := hb.enlarge _ (hb.join (hb.join hs (hb.reflect 0 hs)) unit)
    by_contra unbounded
    apply hb.properSet
    refine hb.down ?_ hT
    intro z _
    let x := z+z
    obtain ⟨n,hn⟩ := exists_nat_ge |v x|
    obtain ⟨y,hy,large⟩ : ∃ y ∈ S, ¬ |v y| ≤ n := by
      by_contra! bad
      exact unbounded ⟨n,bad⟩
    have le := hn.trans (le_of_not_ge large)
    have hy' : y ∈ T := sub (Or.inl (Or.inl hy))
    have hn' : -y ∈ T := sub (Or.inl (Or.inr ⟨y,hy,by unfold mid; rw [add_neg_cancel,zero_add]⟩))
    obtain ⟨b,hb',ha',eq⟩ : ∃ b ∈ T, -b ∈ T ∧ v b = |v y| := by
      rcases le_total 0 (v y) with pos|neg
      · exact ⟨y,hy',hn',(abs_of_nonneg pos).symm⟩
      · exact ⟨-y,hn',by rwa [neg_neg],by rw [map_neg,abs_of_nonpos neg]⟩
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (v b - v (-b)) (one_lt_two : (1:ℝ)<2)
    rw [← eq,abs_le] at le
    obtain ⟨a,ha,r⟩ := cover T h x m (-b) b ha' hb' (by rw [map_neg]; exact le.1) le.2 hm.le
    exact h a ha (x-a) (sub (Or.inr r)) z (add_sub_cancel _ _)
  · rintro rfl
    exact regular_of_group _ arch_basis proper

theorem uniqueness (B : CoveringGroupBornology G) (hb : basis mid B.sets)
    (hp : Set.univ ∉ B.sets) : B.sets = (archBorn 2).sets :=
  (intrinsic _).mp (regular_of_group B hb hp)

theorem classify (B : CoveringGroupBornology G) :
    basis mid B.sets ↔ B.sets = (archBorn 2).sets ∨ B.sets = Set.univ := by
  constructor
  · intro h
    by_cases hp : Set.univ ∈ B.sets
    · exact Or.inr (Set.eq_univ_of_forall fun _ => B.subset_mem (Set.subset_univ _) hp)
    · exact Or.inl (uniqueness B h hp)
  · rintro (e|e)
    · rw [e]; exact arch_basis
    · rw [e]
      exact fun S _ => ⟨Set.univ,trivial,Set.subset_univ S,fun _ _ _ _ _ _ => trivial⟩

theorem derived_maps (B : CoveringGroupBornology G) (hb : basis mid B.sets)
    (hp : Set.univ ∉ B.sets) (f : G → G) :
    bounded mid 0 (errors mid 0 f) ↔ ∃ F : BQMap G B.toGroupBornologyIdeal, F.toFun = f := by
  apply recover (ZInvP 2).subtype (fun _ _ h => Subtype.ext h)
  intro S
  change S ∈ B.sets ↔ _
  rw [uniqueness B hb hp]
  rfl

theorem derived_real (B : CoveringGroupBornology G) (hb : basis mid B.sets)
    (hp : Set.univ ∉ B.sets) : Nonempty (BQEnd G B.toGroupBornologyIdeal ≃+* ℝ) := by
  have e : B.toGroupBornologyIdeal = (archBorn 2).toGroupBornologyIdeal := by
    ext S
    exact Set.ext_iff.mp (uniqueness B hb hp) S
  rw [e]
  exact bqEnd_ZInvP_arch_ringEquiv_real 2


theorem finite_fails : ¬ basis mid (finBorn G).sets := by
  intro h
  have fin : (ball 1).Finite := by simpa using (show (ball ((1:ℕ):ℝ)).Finite from balls (finBorn G) h 1)
  let f := fun n : ℕ => zInvPMk 2 1 n
  have val (n : ℕ) : v (f n) = 1/(2:ℝ)^n := by simp [f,zInvPMk,v,Marked.emb]
  have inj : Function.Injective f := by
    intro a b e
    have t := congrArg v e
    rw [val,val,one_div,one_div,inv_inj] at t
    exact (pow_right_strictMono₀ (one_lt_two : (1:ℝ)<2)).injective t
  have sub : Set.range f ⊆ ball 1 := by
    rintro _ ⟨n,rfl⟩
    change |v (f n)| ≤ 1
    rw [val,abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (one_le_pow₀ (one_le_two : (1:ℝ)≤2)) (by positivity)
  exact (Set.infinite_range_of_injective inj) (fin.subset sub)

end Emergence.Dyadic
