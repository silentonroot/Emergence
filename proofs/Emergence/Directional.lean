module
public import Emergence.OmegaStage8Dyadic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Emergence.Directional
open Emergence.Dyadic Progression OmegaStage4Generative
variable {I : Type} [Fintype I]
abbrev D (I : Type) := I → G
abbrev E (I : Type) := I → ℝ
def inc : D I →+ E I where
  toFun x i := v (x i)
  map_zero' := funext fun _ => map_zero v
  map_add' x y := funext fun i => map_add v (x i) (y i)

def tube (V : Submodule ℝ (E I)) : Set (Set (D I)) :=
  {S | ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ S, ∃ y ∈ V, ‖inc x - y‖ ≤ R}

def visible (S : Set (D I)) : Submodule ℝ (Module.Dual ℝ (E I)) where
  carrier := {f | ∃ R : ℝ, ∀ x ∈ S, |f (inc x)| ≤ R}
  zero_mem' := ⟨0,fun _ _ => le_of_eq (abs_zero)⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x hx => (abs_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))⟩
  smul_mem' := by
    rintro c f ⟨a,ha⟩
    refine ⟨(abs c * a),fun x hx => ?_⟩
    change |c * f (inc x)| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha x hx) (abs_nonneg _)

theorem detect (V : Submodule ℝ (E I)) (S : Set (D I)) :
    S ∈ tube V ↔ V.dualAnnihilator ≤ visible S := by
  constructor
  · rintro ⟨R,_,h⟩ f hf
    let g := LinearMap.toContinuousLinearMap f
    refine ⟨‖g‖ * R,fun x hx => ?_⟩
    obtain ⟨y,hy,ht⟩ := h x hx
    have t := (g.le_opNorm (inc x-y)).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    change ‖f (inc x-y)‖ ≤ _ at t
    rwa [map_sub,(Submodule.mem_dualAnnihilator f).mp hf y hy,sub_zero,Real.norm_eq_abs] at t
  · intro h
    obtain ⟨W,c⟩ := V.exists_isCompl
    let P := W.projection V c.symm
    have b (i : I) : ∃ R : ℝ, ∀ x ∈ S, |P (inc x) i| ≤ R := by
      change (LinearMap.comp (LinearMap.proj i) P) ∈ visible S
      apply h
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro y hy
      have ker : LinearMap.ker P = V := Submodule.ker_projection c.symm
      have z : P y = 0 := LinearMap.mem_ker.mp (by rw [ker]; exact hy)
      exact congrFun z i
    choose R hR using b
    obtain ⟨r,hr⟩ := (Set.finite_range R).bddAbove
    refine ⟨max r 0,le_max_right _ _,fun x hx =>
      ⟨_,Submodule.sub_projection_mem c.symm (inc x),?_⟩⟩
    rw [sub_sub_cancel]
    apply (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (hR i x hx).trans ((hr (Set.mem_range_self i)).trans (le_max_left _ _))

omit [Fintype I] in
theorem middle (x y : D I) : ∃ z, mid x z y ∧ inc z = (2:ℝ)⁻¹ • (inc x + inc y) := by
  choose z hz using fun i => half (x i) (y i)
  have e : x+y=z+z := funext hz
  refine ⟨z,e,?_⟩
  rw [← map_add,e,map_add,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

theorem boxes {B : Set (Set (D I))} (h : Basic mid B) (r : ℝ) :
    {x | ‖inc x‖ ≤ r} ∈ B := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_ge r
  let F := zInvPInt 2 '' Set.Icc (-(n:ℤ)) (n:ℤ)
  have fin : F.Finite := (Set.finite_Icc _ _).image _
  obtain ⟨T,hT,sub,ht⟩ := h.enlarge _ (h.fin (Set.Finite.pi' (fun _ : I => fin)))
  have aux (s : Finset I) (x : D I) (hx : ∀ i, |v (x i)| ≤ n)
      (fixed : ∀ i, i ∉ s → x i ∈ F) : x ∈ T := by
    induction s using Finset.induction_on generalizing x with
    | empty => exact sub (fun i => fixed i (Finset.notMem_empty _))
    | @insert i s _ ih =>
      let U := {u | Function.update x i u ∈ T}
      have hu : convex mid U := by
        intro a ha b hb z he
        apply ht _ ha _ hb _
        funext j
        by_cases e : j = i
        · subst j; simp only [Pi.add_apply, Function.update_self]; exact he
        · simp only [Pi.add_apply,Function.update_of_ne e]
      have base (a : ℤ) (ha : |(a:ℝ)| ≤ n) : zInvPInt 2 a ∈ U := by
        apply ih
        · intro j
          by_cases e : j = i
          · subst j; simpa [v,Marked.emb,zInvPInt] using ha
          · rw [Function.update_of_ne e]; exact hx j
        · intro j hj
          by_cases e : j = i
          · subst j; rw [Function.update_self]; exact ⟨a,by exact_mod_cast abs_le.mp ha,rfl⟩
          · rw [Function.update_of_ne e]; exact fixed j (by simp [e,hj])
      obtain ⟨k,a,e⟩ := (x i).property
      have mem := grid U hu n base k (x i) (hx i) a (by
        change (2:ℝ)^k * ((x i).val : ℝ) = _
        rw [e]; push_cast
        exact mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero))
      change Function.update x i (x i) ∈ T at mem
      rwa [Function.update_eq_self] at mem
  apply h.down _ hT
  intro x hx
  apply aux Finset.univ x _ (fun i hi => (hi (Finset.mem_univ i)).elim)
  intro i
  exact (norm_le_pi_norm (inc x) i).trans ((show ‖inc x‖ ≤ r from hx).trans hn)


theorem realHull {T : Set (D I)} (ht : convex mid T) :
    Convex ℝ (closure (inc '' T)) := by
  let U := closure (inc '' T)
  have halve (x y : E I) (hx : x ∈ U) (hy : y ∈ U) : (2:ℝ)⁻¹ • (x+y) ∈ U := by
    refine map_mem_closure₂ (f := fun a b : E I => (2:ℝ)⁻¹ • (a+b))
      (by unfold Function.uncurry; fun_prop) hx hy ?_
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    obtain ⟨z,hz,e⟩ := middle a b
    exact ⟨z,ht _ ha _ hb _ hz,e⟩
  intro x hx y hy a b ha hb hab
  have approx (n : ℕ) (t : ℝ) (l : 0 ≤ t) (r : t ≤ 1) :
      ∃ z ∈ U, ‖(1-t) • x + t • y - z‖ ≤ (2:ℝ)⁻¹ ^ n * ‖y-x‖ := by
    induction n generalizing t with
    | zero =>
      refine ⟨x,hx,?_⟩
      rw [show (1-t) • x + t • y - x = t • (y-x) by module,
          norm_smul,Real.norm_eq_abs,abs_of_nonneg l,pow_zero]
      exact mul_le_mul_of_nonneg_right r (norm_nonneg _)
    | succ n ih =>
      obtain ⟨u,hu,hr,w,hw,eq⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ ∃ w ∈ U,
          (1-t) • x + t • y = (2:ℝ)⁻¹ • (w+((1-u) • x + u • y)) := by
        rcases le_total (2*t) 1 with h|h
        · exact ⟨2*t,mul_nonneg zero_le_two l,h,x,hx,by module⟩
        · exact ⟨2*t-1,sub_nonneg.mpr h,by linear_combination 2*r,y,hy,by module⟩
      obtain ⟨z,hz,e⟩ := ih u hu hr
      refine ⟨_,halve w z hw hz,?_⟩
      rw [eq,← smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ)<2⁻¹),pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left e (by positivity)
  change _ ∈ U
  rw [← (show IsClosed U from isClosed_closure).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < ‖y-x‖+1 by positivity))
    (show (2:ℝ)⁻¹ < 1 by norm_num)
  have ea : a = 1-b := eq_sub_of_add_eq hab
  obtain ⟨z,hz,e⟩ := approx n b hb (by rw [← hab]; exact le_add_of_nonneg_left ha)
  refine ⟨z,hz,?_⟩
  rw [dist_eq_norm,ea]
  exact e.trans_lt ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans_lt ((lt_div_iff₀ (by positivity)).mp hn))


structure Admissible (B : Set (Set (D I))) : Prop extends Basic mid B where
  join : ∀ {S T}, S ∈ B → T ∈ B → S ∪ T ∈ B
  reflect : ∀ o, ∀ {S}, S ∈ B → {y | ∃ x ∈ S, mid x o y} ∈ B

theorem minTest {B : Set (Set (D I))} (h : Admissible B) :
    ∃ S ∈ B, ∀ A ∈ B, visible S ≤ visible A := by
  classical
  have ex : ∃ n, ∃ S ∈ B, Module.finrank ℝ (visible S) = n :=
    ⟨_,∅,h.fin Set.finite_empty,rfl⟩
  obtain ⟨S,hs,e⟩ := Nat.find_spec ex
  refine ⟨S,hs,?_⟩
  intro A ha
  have l : visible (S ∪ A) ≤ visible S := by
    rintro f ⟨r,hr⟩
    exact ⟨r,fun x hx => hr x (Or.inl hx)⟩
  have eq := Submodule.eq_of_le_of_finrank_le l
    (e.le.trans (Nat.find_min' ex ⟨_,h.join hs ha,rfl⟩))
  rw [← eq]
  rintro f ⟨r,hr⟩
  exact ⟨r,fun x hx => hr x (Or.inr hx)⟩

theorem hull_contains {T S : Set (D I)} (ht : convex mid T) (hz : 0 ∈ T)
    (sub : S ⊆ T) (neg : ∀ x ∈ S, -x ∈ T) :
    ((visible S).dualCoannihilator : Set (E I)) ⊆ closure (inc '' T) := by
  intro y hy
  by_contra bad
  obtain ⟨f,u,b,e⟩ := geometric_hahn_banach_closed_point (realHull ht) isClosed_closure bad
  have pos := b _ (subset_closure (Set.mem_image_of_mem inc hz))
  rw [map_zero,map_zero] at pos
  have vis : f.toLinearMap ∈ visible S := by
    refine ⟨u,fun x hx => abs_le.mpr ⟨?_,(b _ (subset_closure
      (Set.mem_image_of_mem inc (sub hx)))).le⟩⟩
    have nh := b _ (subset_closure (Set.mem_image_of_mem inc (neg x hx)))
    rw [map_neg,map_neg] at nh
    exact neg_le.mp nh.le
  have eq : f y = 0 := (Submodule.mem_dualCoannihilator _).mp hy _ vis
  exact (pos.trans e).ne eq.symm

theorem forced {B : Set (Set (D I))} (h : Admissible B) {S : Set (D I)} (hs : S ∈ B) :
    tube (visible S).dualCoannihilator ⊆ B := by
  rintro A ⟨r,hr,ha⟩
  have b := boxes h.toBasic (2*r+1)
  have n := h.reflect 0 hs
  obtain ⟨T,ht,j,c⟩ := h.enlarge _ (h.join (h.join hs n) b)
  have ball {x : D I} (hx : ‖inc x‖ ≤ 2*r+1) : x ∈ T := j (Or.inr hx)
  have z : (0 : D I) ∈ T := ball (by rw [map_zero,norm_zero]; positivity)
  have k := hull_contains (S := S) c z (fun _ hx => j (Or.inl (Or.inl hx)))
    (fun x hx => j (Or.inl (Or.inr ⟨x,hx,by unfold mid; rw [add_neg_cancel,zero_add]⟩)))
  apply h.down _ ht
  intro x hx
  obtain ⟨y,hy,e⟩ := ha x hx
  obtain ⟨_,⟨a,ha',rfl⟩,d⟩ := Metric.mem_closure_iff.mp
    (k ((visible S).dualCoannihilator.add_mem hy hy)) 1 zero_lt_one
  rw [dist_eq_norm] at d
  apply c a ha' (x+x-a) _ x (add_sub_cancel _ _)
  apply ball
  rw [map_sub,map_add,show inc x+inc x-inc a=(inc x-y+(inc x-y))+(y+y-inc a) by abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans ((add_le_add e e).trans_eq (two_mul _).symm)) d.le)

theorem represent {B : Set (Set (D I))} (h : Admissible B) :
    ∃ V, B = tube V := by
  obtain ⟨S,hs,hmin⟩ := minTest h
  refine ⟨_,Set.Subset.antisymm ?_ (forced h hs)⟩
  intro A ha
  rw [detect,Subspace.dualCoannihilator_dualAnnihilator_eq]
  exact hmin A ha


theorem tube_laws (V : Submodule ℝ (E I)) : Admissible (tube V) := by
  classical
  constructor
  · constructor
    · intro S hs
      rw [detect]
      intro f _
      obtain ⟨r,hr⟩ := (hs.image (fun x => |f (inc x)|)).bddAbove
      exact ⟨r,fun _ hx => hr (Set.mem_image_of_mem _ hx)⟩
    · rintro S T sub ⟨r,hr,h⟩
      exact ⟨r,hr,fun x hx => h x (sub hx)⟩
    · intro S hs
      rw [detect] at hs
      have b (f : V.dualAnnihilator) : ∃ r, ∀ x ∈ S, |f.val (inc x)| ≤ r :=
        hs f.property
      choose r hr using b
      let T := {x : D I | ∀ f : V.dualAnnihilator, |f.val (inc x)| ≤ r f}
      refine ⟨T,(detect V T).mpr ?_,fun x hx f => hr f x hx,?_⟩
      · intro f hf
        exact ⟨r ⟨f,hf⟩,fun _ hx => hx ⟨f,hf⟩⟩
      · intro x hx y hy z hz f
        have e := congrArg (fun t => f.val (inc t)) hz
        rw [map_add,map_add,map_add,map_add] at e
        have d := (abs_add_le _ _).trans (add_le_add (hx f) (hy f))
        rw [e,← two_mul,abs_mul,abs_of_pos zero_lt_two,← two_mul] at d
        exact (mul_le_mul_iff_right₀ zero_lt_two).mp d
  · rintro S T ⟨r,hr,h⟩ ⟨s,_,k⟩
    refine ⟨max r s,hr.trans (le_max_left _ _),?_⟩
    rintro x (hx|hx)
    · obtain ⟨v,hv,d⟩ := h x hx
      exact ⟨v,hv,d.trans (le_max_left _ _)⟩
    · obtain ⟨v,hv,d⟩ := k x hx
      exact ⟨v,hv,d.trans (le_max_right _ _)⟩
  · intro o S hs
    rw [detect] at hs ⊢
    intro f hf
    obtain ⟨r,hr⟩ := (show ∃ r, ∀ x ∈ S, |f (inc x)| ≤ r from hs hf)
    refine ⟨|f (inc (o+o))| + r,?_⟩
    rintro y ⟨x,hx,e⟩
    have eq : y = o+o-x := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)
    rw [eq,map_sub,map_sub]
    exact (abs_sub _ _).trans (add_le_add le_rfl (hr x hx))

def rounded (y : E I) : D I := fun i => zInvPInt 2 ⌊y i⌋

theorem round_err (y : E I) : ‖inc (rounded y) - y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have e : inc (rounded y) i = (⌊y i⌋:ℝ) := by simp [inc,rounded,v,Marked.emb,zInvPInt]
  rw [Pi.sub_apply,e,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
  rw [neg_sub]
  exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le

theorem tube_order (V W : Submodule ℝ (E I)) : tube V ⊆ tube W ↔ V ≤ W := by
  constructor
  · intro sub y hy
    by_contra bad
    obtain ⟨f,nf,k⟩ := Submodule.exists_le_ker_of_notMem bad
    let u (n : ℕ) := rounded ((n:ℝ) • y)
    have hv : Set.range u ∈ tube V := by
      refine ⟨1,zero_le_one,?_⟩
      rintro _ ⟨n,rfl⟩
      exact ⟨_,V.smul_mem (n:ℝ) hy,round_err _⟩
    have hw := (detect W _).mp (sub hv)
    have hf : f ∈ W.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr
      (fun _ h => LinearMap.mem_ker.mp (k h))
    obtain ⟨r,hr⟩ := (show ∃ r, ∀ x ∈ Set.range u, |f (inc x)| ≤ r from hw hf)
    let g := LinearMap.toContinuousLinearMap f
    have pos := abs_pos.mpr nf
    obtain ⟨n,hn⟩ := exists_nat_gt ((r+‖g‖)/|f y|)
    have e := (g.le_opNorm (inc (u n) - (n:ℝ) • y)).trans
      (mul_le_mul_of_nonneg_left (round_err _) (norm_nonneg _))
    change ‖f (inc (u n) - (n:ℝ) • y)‖ ≤ ‖g‖ * 1 at e
    rw [map_sub,Real.norm_eq_abs,mul_one] at e
    have t := (abs_sub (f (inc (u n))) (f (inc (u n))-f ((n:ℝ) • y))).trans
      (add_le_add (hr _ (Set.mem_range_self n)) e)
    rw [sub_sub_cancel,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at t
    exact (not_lt_of_ge t) ((div_lt_iff₀ pos).mp hn)
  · rintro h S ⟨r,hr,b⟩
    refine ⟨r,hr,fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := b x hx
    exact ⟨y,h hy,e⟩

theorem classification (B : Set (Set (D I))) :
    Admissible B ↔ ∃! V, B = tube V := by
  constructor
  · intro h
    obtain ⟨V,rfl⟩ := represent h
    exact ⟨V,rfl,fun W eq => le_antisymm ((tube_order _ _).mp eq.ge)
      ((tube_order _ _).mp eq.le)⟩
  · rintro ⟨V,rfl,_⟩
    exact tube_laws V


theorem full : tube (⊤ : Submodule ℝ (E I)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro S
  exact ⟨0,le_rfl,fun x _ => ⟨inc x,trivial,by rw [sub_self,norm_zero]⟩⟩

theorem proper_iff (V : Submodule ℝ (E I)) :
    Set.univ ∉ tube V ↔ V ≠ ⊤ := by
  constructor
  · rintro h rfl
    exact h (by rw [full]; trivial)
  · intro h e
    apply h
    exact top_unique ((tube_order _ _).mp
      (fun A _ => (tube_laws V).down (Set.subset_univ A) e))

theorem regular (B : Set (Set (D I))) :
    Regular mid B ↔ ∃ V ≠ (⊤ : Submodule ℝ (E I)), B = tube V := by
  constructor
  · intro h
    obtain ⟨V,rfl⟩ := represent (B := B) ⟨h.toBasic,h.join,h.reflect⟩
    exact ⟨V,(proper_iff V).mp h.properSet,rfl⟩
  · rintro ⟨V,h,rfl⟩
    exact ⟨(tube_laws V).toBasic,(proper_iff V).mpr h,(tube_laws V).join,(tube_laws V).reflect⟩

theorem meets {J : Sort*} (V : J → Submodule ℝ (E I)) :
    tube (⨅ j, V j) = ⋂ j, tube (V j) := by
  ext S
  rw [Set.mem_iInter]
  constructor
  · intro h j
    exact (tube_order _ _).mpr (iInf_le V j) h
  · intro h
    apply (detect _ _).mpr
    have k : (visible S).dualCoannihilator ≤ ⨅ j, V j := by
      apply le_iInf
      intro j
      have hh := (detect _ _).mp (h j)
      intro v hv
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V j)]
      exact (Submodule.mem_dualCoannihilator v).mpr
        (fun f hf => (Submodule.mem_dualCoannihilator v).mp hv f (hh hf))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := visible S)]
    intro f hf
    exact (Submodule.mem_dualAnnihilator f).mpr
      (fun x hx => (Submodule.mem_dualAnnihilator f).mp hf x (k hx))

theorem joins {J : Sort*} (V : J → Submodule ℝ (E I)) {B : Set (Set (D I))}
    (h : Admissible B) : tube (⨆ j, V j) ⊆ B ↔ ∀ j, tube (V j) ⊆ B := by
  obtain ⟨W,rfl⟩ := represent h
  simp only [tube_order,iSup_le_iff]

variable {J : Type} [Fintype J]

theorem transport (V : Submodule ℝ (E I)) (W : Submodule ℝ (E J))
    (L : E I →ₗ[ℝ] E J) (b : E J) (F : D I → D J)
    (act : ∀ x, inc (F x) = L (inc x) + b) :
    (∀ S ∈ tube V, F '' S ∈ tube W) ↔ V.map L ≤ W := by
  constructor
  · intro h
    rintro _ ⟨y,hy,rfl⟩
    by_contra bad
    obtain ⟨f,nf,k⟩ := Submodule.exists_le_ker_of_notMem bad
    let u (n : ℕ) := rounded ((n:ℝ) • y)
    have hv : Set.range u ∈ tube V := by
      refine ⟨1,zero_le_one,?_⟩
      rintro _ ⟨n,rfl⟩
      exact ⟨_,V.smul_mem (n:ℝ) hy,round_err _⟩
    have hf : f ∈ W.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr
      (fun _ h => LinearMap.mem_ker.mp (k h))
    obtain ⟨r,hr⟩ := (show ∃ r, ∀ x ∈ F '' Set.range u, |f (inc x)| ≤ r from
      (detect _ _).mp (h _ hv) hf)
    let g := LinearMap.toContinuousLinearMap (f.comp L)
    have pos := abs_pos.mpr nf
    obtain ⟨n,hn⟩ := exists_nat_gt ((r+|f b|+‖g‖)/|f (L y)|)
    have e := (g.le_opNorm (inc (u n) - (n:ℝ) • y)).trans
      (mul_le_mul_of_nonneg_left (round_err _) (norm_nonneg _))
    change ‖f (L (inc (u n) - (n:ℝ) • y))‖ ≤ ‖g‖ * 1 at e
    rw [map_sub,map_sub,Real.norm_eq_abs,mul_one] at e
    have hu := hr _ (Set.mem_image_of_mem F (Set.mem_range_self n))
    rw [act,map_add] at hu
    have d := (abs_sub _ _).trans (add_le_add hu (le_refl |f b|))
    rw [add_sub_cancel_right] at d
    have t := (abs_sub _ _).trans (add_le_add d e)
    rw [sub_sub_cancel,map_smul,map_smul,smul_eq_mul,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)] at t
    exact (not_lt_of_ge t) ((div_lt_iff₀ pos).mp hn)
  · intro sub S hs
    rw [detect] at hs ⊢
    intro f hf
    have k : f.comp L ∈ V.dualAnnihilator := (Submodule.mem_dualAnnihilator _).mpr
      (fun x hx => (Submodule.mem_dualAnnihilator _).mp hf _ (sub ⟨x,hx,rfl⟩))
    obtain ⟨r,hr⟩ := (show ∃ r, ∀ x ∈ S, |f (L (inc x))| ≤ r from hs k)
    refine ⟨r + |f b|,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [act,map_add]
    exact (abs_add_le _ _).trans (add_le_add (hr x hx) le_rfl)


theorem rigidity {K : Type} (B : Set (Set (D I))) (h : Regular mid B)
    (L : K → E I →ₗ[ℝ] E I) (F : K → D I → D I) (b : K → E I)
    (act : ∀ k x, inc (F k x) = L k (inc x) + b k)
    (inv : ∀ k, ∀ S ∈ B, F k '' S ∈ B)
    (irr : ∀ V : Submodule ℝ (E I), (∀ k, V.map (L k) ≤ V) → V = ⊥ ∨ V = ⊤) :
    B = tube ⊥ := by
  obtain ⟨V,hV,rfl⟩ := (regular B).mp h
  exact congrArg tube ((irr V (fun k => (transport V V _ _ _ (act k)).mp (inv k))).resolve_right hV)

def pointwise : Set (Set (D ℕ)) :=
  {S | ∀ i, ∃ r : ℝ, ∀ x ∈ S, |v (x i)| ≤ r}

theorem pointwise_regular : Regular mid pointwise := by
  constructor
  · constructor
    · intro S hs i
      obtain ⟨r,hr⟩ := (hs.image (fun x => |v (x i)|)).bddAbove
      exact ⟨r,fun _ hx => hr (Set.mem_image_of_mem _ hx)⟩
    · intro S T sub h i
      obtain ⟨r,hr⟩ := h i
      exact ⟨r,fun x hx => hr x (sub hx)⟩
    · intro S hs
      choose r hr using (show ∀ i, ∃ r : ℝ, ∀ x ∈ S, |v (x i)| ≤ r from hs)
      refine ⟨{x | ∀ i, |v (x i)| ≤ r i},fun i => ⟨r i,fun _ hx => hx i⟩,
        fun x hx i => hr i x hx,?_⟩
      intro x hx y hy z hz i
      have e := congrArg v (congrFun (show x+y=z+z from hz) i)
      simp only [Pi.add_apply,map_add] at e
      have d := (abs_add_le _ _).trans (add_le_add (hx i) (hy i))
      rw [e,← two_mul,abs_mul,abs_of_pos zero_lt_two,← two_mul] at d
      exact (mul_le_mul_iff_right₀ zero_lt_two).mp d
  · intro h
    obtain ⟨r,hr⟩ := h 0
    obtain ⟨n,hn⟩ := exists_nat_gt r
    exact hn.not_ge (by simpa [v,Marked.emb,zInvPInt] using hr (fun _ => zInvPInt 2 n) trivial)
  · intro S T hs ht i
    obtain ⟨r,hr⟩ := hs i
    obtain ⟨s,hk⟩ := ht i
    exact ⟨max r s,fun x hx => hx.elim (fun h => le_max_of_le_left (hr x h))
      (fun h => le_max_of_le_right (hk x h))⟩
  · intro o S hs i
    obtain ⟨r,hr⟩ := hs i
    refine ⟨|v ((o+o) i)| + r,?_⟩
    rintro y ⟨x,hx,e⟩
    have eq : y = o+o-x := eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)
    rw [eq,Pi.sub_apply,map_sub]
    exact (abs_sub _ _).trans (add_le_add le_rfl (hr x hx))

def uniformTube (V : Submodule ℝ (E ℕ)) : Set (Set (D ℕ)) :=
  {S | ∃ R : ℝ, ∀ x ∈ S, ∃ y ∈ V, ∀ i, |v (x i) - y i| ≤ R}

theorem infinite_failure (V : Submodule ℝ (E ℕ)) : pointwise ≠ uniformTube V := by
  intro eq
  have hzero (y : E ℕ) (hy : y ∈ V) (i : ℕ) : y i = 0 := by
    let a (n : ℕ) := rounded ((n:ℝ) • y)
    have err (n : ℕ) (j : ℕ) : |v (a n j) - ((n:ℝ) • y) j| ≤ 1 := by
      let t := ((n:ℝ) • y) j
      have e : v (a n j) = (⌊t⌋:ℝ) := by simp [a,rounded,t,v,Marked.emb,zInvPInt]
      rw [e,abs_of_nonpos (sub_nonpos.mpr (Int.floor_le t)),neg_sub]
      exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)).le
    have ht : Set.range a ∈ pointwise := by
      rw [eq]
      refine ⟨1,?_⟩
      rintro _ ⟨n,rfl⟩
      exact ⟨_,V.smul_mem (n:ℝ) hy,err n⟩
    obtain ⟨r,hr⟩ := ht i
    by_contra hn
    obtain ⟨n,h⟩ := exists_nat_gt ((r+1)/|y i|)
    have k := (abs_sub _ _).trans (add_le_add (hr _ (Set.mem_range_self n)) (err n i))
    rw [sub_sub_cancel,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at k
    exact ((div_lt_iff₀ (abs_pos.mpr hn)).mp h).not_ge k
  let x : D ℕ := fun i => zInvPInt 2 i
  have hx := pointwise_regular.fin (Set.finite_singleton x)
  rw [eq] at hx
  obtain ⟨r,hr⟩ := hx
  obtain ⟨y,hy,h⟩ := hr x rfl
  obtain ⟨n,hn⟩ := exists_nat_gt r
  exact hn.not_ge (by simpa [hzero y hy,x,v,Marked.emb,zInvPInt] using h n)

end Emergence.Directional
