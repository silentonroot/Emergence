module
public import Emergence.OmegaStage7Classes
import all Emergence.OmegaStage4Generative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
@[expose] public section
namespace Emergence.Progression
open OmegaStage4Generative
variable {A : Type*}
abbrev Relation3 (A : Type*) := A → A → A → Prop

def plus (M : Relation3 A) (o x y z : A) :=
  ∃ a b, M o x a ∧ M o y b ∧ M a z b

def walk (M : Relation3 A) (o x : A) : ℕ → A → Prop
  | 0, z => z = o
  | n+1, z => ∃ y, walk M o x n y ∧ plus M o y x z

def inside (M : Relation3 A) (o x u : A) :=
  ∃ n m : ℕ, 0 < n ∧ m ≤ n ∧ ∃ v w,
    walk M o x n v ∧ walk M o u m w ∧ (v = w ∨ M v o w)

def bounded (M : Relation3 A) (o : A) (S : Set A) := ∃ u, ∀ x ∈ S, inside M o x u

variable {G : Type*} [AddCommGroup G]
def mid : Relation3 G := fun a x b => a+b = x+x

theorem addition (cancel : ∀ a b : G, a+a = b+b → a = b) (x y z : G) :
    plus mid 0 x y z ↔ x+y=z := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    unfold mid at *
    rw [zero_add] at ha hb
    rw [ha,hb] at h
    exact cancel _ _ ((by abel : x+y+(x+y) = x+x+(y+y)).trans h)
  · rintro rfl
    exact ⟨x+x,y+y,zero_add _,zero_add _,by unfold mid; abel⟩

theorem walks (cancel : ∀ a b : G, a+a = b+b → a = b) (x : G) (n : ℕ) (z : G) :
    walk mid 0 x n z ↔ z = n • x := by
  induction n generalizing z with
  | zero => rw [walk,zero_smul]
  | succ n ih =>
    rw [walk,succ_nsmul]
    constructor
    · rintro ⟨y,hy,h⟩
      rw [← (ih y).mp hy]
      exact ((addition cancel y x z).mp h).symm
    · rintro rfl
      exact ⟨_,(ih _).mpr rfl,(addition cancel _ _ _).mpr rfl⟩

theorem cancelQ (v : G →+ ℚ) (inj : Function.Injective v) :
    ∀ a b : G, a+a=b+b → a=b := by
  intro a b e
  apply inj
  have h := congrArg v e
  rw [map_add,map_add,← two_mul,← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

theorem radial (v : G →+ ℚ) (inj : Function.Injective v) (x u : G) :
    inside mid 0 x u ↔ |v x| ≤ |v u| := by
  have c := cancelQ v inj
  constructor
  · rintro ⟨n,m,hn,hm,a,b,ha,hb,h⟩
    have e : |v a| = |v b| := by
      rcases h with rfl|h
      · rfl
      · unfold mid at h
        rw [zero_add,← eq_neg_iff_add_eq_zero] at h
        rw [h,map_neg,abs_neg]
    rw [(walks c _ _ _).mp ha,(walks c _ _ _).mp hb,map_nsmul,map_nsmul,
        nsmul_eq_mul,nsmul_eq_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0 : ℚ) ≤ n),
        abs_of_nonneg (Nat.cast_nonneg m : (0 : ℚ) ≤ m)] at e
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0 : ℚ) < n)).mp
      (e.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (abs_nonneg _)))
  · intro h
    by_cases hu : v u = 0
    · rw [hu,abs_zero,abs_nonpos_iff] at h
      have hx := inj (h.trans v.map_zero.symm)
      exact ⟨1,0,by decide,by decide,_,_,(walks c _ _ _).mpr rfl,(walks c _ _ _).mpr rfl,
        Or.inl (by rw [hx,one_smul,zero_smul])⟩
    let q := v x / v u
    have eq : (q.den : ℚ) * v x = (q.num : ℚ) * v u := by
      have hq : (q.num : ℚ) / q.den = v x / v u := Rat.num_div_den q
      exact (mul_comm _ _).trans ((div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz) hu).mp hq).symm
    have bound : q.num.natAbs ≤ q.den := by
      have e := congrArg abs eq
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at e
      have t := (mul_le_mul_iff_left₀ (abs_pos.mpr hu)).mp
        (e.symm.trans_le (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
      apply (Nat.cast_le (α := ℤ)).mp
      rw [Int.natCast_natAbs]
      exact_mod_cast t
    refine ⟨q.den,q.num.natAbs,q.den_pos,bound,_,_,(walks c _ _ _).mpr rfl,
      (walks c _ _ _).mpr rfl,?_⟩
    by_cases hn : 0 ≤ q.num
    · left
      apply inj
      rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,eq]
      congr 1
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hn]
    · right
      unfold mid
      apply inj
      rw [map_add,map_add,map_zero,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,eq]
      have neg : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
        rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hn),Int.cast_neg]
      rw [neg,neg_mul,add_neg_cancel,zero_add]

theorem arch (v : G →+ ℚ) (inj : Function.Injective v) (S : Set G) :
    bounded mid 0 S ↔ ∃ M : ℕ, ∀ x ∈ S, |(v x : ℝ)| ≤ M := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨n,hn⟩ := exists_nat_ge |(v u : ℝ)|
    refine ⟨n,fun x hx => le_trans ?_ hn⟩
    exact_mod_cast (radial v inj x u).mp (hu x hx)
  · rintro ⟨n,hn⟩
    by_cases h : ∃ u, v u ≠ 0
    · obtain ⟨u,hu⟩ := h
      obtain ⟨m,hm⟩ := exists_nat_ge ((n : ℚ) / |v u|)
      refine ⟨m • u,fun x hx => (radial v inj _ _).mpr ?_⟩
      rw [map_nsmul,nsmul_eq_mul,abs_mul (m : ℚ),abs_of_nonneg (Nat.cast_nonneg m : (0 : ℚ) ≤ m)]
      exact (show |v x| ≤ (n : ℚ) by exact_mod_cast hn x hx).trans
        ((div_le_iff₀ (abs_pos.mpr hu)).mp hm)
    · refine ⟨0,fun x _ => (radial v inj _ _).mpr ?_⟩
      rw [show v x = 0 from by_contra fun hx => h ⟨x,hx⟩,map_zero]

theorem automatic (v : G →+ ℚ) (inj : Function.Injective v) (f : G → G)
    (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x y, |(v (f (x+y)) : ℝ) - v (f x) - v (f y)| ≤ C)
    (S : Set G) (hs : bounded mid 0 S) : bounded mid 0 (f '' S) := by
  obtain ⟨L,hl,_⟩ := hyers_ulam_exists (fun x => (v (f x) : ℝ)) C hC h
  obtain ⟨u,hu⟩ := hs
  obtain ⟨k,hk⟩ := exists_nat_ge (C + |L u|)
  apply (arch v inj _).mpr
  refine ⟨k,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have t : |L x| ≤ |L u| := by
    obtain ⟨n,m,hn,hm,a,b,ha,hb,e⟩ := hu x hx
    have hL : |L a| = |L b| := by
      rcases e with rfl|e
      · rfl
      · unfold mid at e
        rw [zero_add,← eq_neg_iff_add_eq_zero] at e
        rw [e,map_neg,abs_neg]
    rw [(walks (cancelQ v inj) _ _ _).mp ha,(walks (cancelQ v inj) _ _ _).mp hb,
      map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,abs_mul,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n),abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)] at hL
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
      (hL.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (abs_nonneg _)))
  have tri := abs_add_le ((v (f x) : ℝ) - L x) (L x)
  rw [sub_add_cancel] at tri
  exact tri.trans ((add_le_add (hl x) t).trans hk)

def errors (M : Relation3 A) (o : A) (f : A → A) : Set A :=
  {d | ∃ x y z w, plus M o x y z ∧ plus M o (f x) (f y) w ∧ plus M o w d (f z)}

theorem error_iff (v : G →+ ℚ) (inj : Function.Injective v) (f : G → G) (d : G) :
    d ∈ errors mid 0 f ↔ ∃ x y, d = f (x+y) - f x - f y := by
  have h := addition (cancelQ v inj)
  constructor
  · rintro ⟨x,y,z,w,hz,hw,he⟩
    rw [h] at hz hw he
    rw [← hz,← hw] at he
    exact ⟨x,y,by rw [← he]; abel⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨x,y,x+y,f x+f y,(h _ _ _).mpr rfl,(h _ _ _).mpr rfl,(h _ _ _).mpr (by abel)⟩

theorem recover (v : G →+ ℚ) (inj : Function.Injective v)
    (B : GroupBornologyIdeal G)
    (hb : ∀ S : Set G, S ∈ B.sets ↔ ∃ M : ℕ, ∀ x ∈ S, |(v x : ℝ)| ≤ M)
    (f : G → G) :
    bounded mid 0 (errors mid 0 f) ↔ ∃ F : BQMap G B, F.toFun = f := by
  have e (S : Set G) := (arch v inj S).trans (hb S).symm
  constructor
  · intro h
    obtain ⟨M,hM⟩ := (arch v inj _).mp h
    have t (x y : G) := (error_iff v inj f _).mpr ⟨x,y,rfl⟩
    refine ⟨⟨f,?_,⟨_,(e _).mp h,t⟩⟩,rfl⟩
    intro S hs
    apply (e _).mp
    apply automatic v inj f M (Nat.cast_nonneg M) _ S ((e _).mpr hs)
    intro x y
    simpa only [map_sub,Rat.cast_sub] using hM _ (t x y)
  · rintro ⟨F,rfl⟩
    obtain ⟨D,hD,hd⟩ := F.defect_bounded
    refine (e _).mpr (B.subset_mem ?_ hD)
    intro d h
    obtain ⟨x,y,rfl⟩ := (error_iff v inj _ _).mp h
    exact hd x y

theorem arch_maps (p : ℕ) (f : ZInvP p → ZInvP p) :
    bounded mid 0 (errors mid 0 f) ↔
      ∃ F : BQMap (ZInvP p) (archBorn p).toGroupBornologyIdeal, F.toFun = f :=
  recover (ZInvP p).subtype (fun _ _ h => Subtype.ext h) _ (fun _ => Iff.rfl) f

end Emergence.Progression
