module
public import Emergence.OmegaStage8Exact
import all Emergence.OmegaStage5StructuralInformation
import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Emergence.Generative
open OmegaStage4Generative OmegaStage5StructuralInformation Classes Marked
variable (p : ℕ) [hp : Fact p.Prime]
abbrev FB := (finBorn (ZInvP p)).toGroupBornologyIdeal
abbrev Mixed := BQEnd (ZInvP p) (FB p) ≃+* ℝ × ℚ_[p]
def diag (q : ZInvP p) : ℝ × ℚ_[p] := (emb p q, q.val)

def multiply (q : ZInvP p) : ZInvP p →+ ZInvP p where
  toFun := (times p q).toFun
  map_zero' := Subtype.ext (mul_zero q.val)
  map_add' x y := Subtype.ext (mul_add q.val x.val y.val)

def finiteMap {G : Type} [AddCommGroup G] (L : G →+ G) :
    BQMap G (finBorn G).toGroupBornologyIdeal where
  toFun := L
  bornologous := fun {S} h => Set.Finite.image L (show S.Finite from h)
  defect_bounded := by
    refine ⟨{0},Set.finite_singleton _,fun x y => ?_⟩
    rw [Set.mem_singleton_iff,sub_sub,sub_eq_zero,map_add]

theorem mixed (e : Mixed p) (r : ℝ × ℚ_[p]) :
    (∃ a ∈ X (FB p), e a = r) ↔ ∃ q, diag p q = r := by
  have rate (f : BQMap (ZInvP p) (FB p)) (q : ZInvP p)
      (h : ∀ x, emb p (f.toFun x) = emb p q * emb p x) : e (cls f) = diag p q := by
    obtain ⟨k,m,hm⟩ := q.property
    have eq : emb p q = (m : ℝ) / (p : ℝ)^k := by
      change (q.val : ℝ) = _
      rw [hm]; push_cast; rfl
    have nz : (p : ℝ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have num := scalar f m (p^k) (fun x => by
      apply emb_inj p
      rw [map_nsmul,map_zsmul,nsmul_eq_mul,zsmul_eq_mul,h,eq,Nat.cast_pow,← mul_assoc,
        mul_div_cancel₀ _ nz])
    have z := congrArg e num
    rw [map_mul,map_natCast,map_intCast] at z
    apply Prod.ext
    · change _ = emb p q
      rw [eq,eq_div_iff nz,mul_comm]
      simpa using congrArg Prod.fst z
    · change _ = (q.val : ℚ_[p])
      rw [hm,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_intCast,
        eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),mul_comm]
      simpa using congrArg Prod.snd z
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨f,rfl,L,h⟩ := lift ha (emb p) (emb_inj p) (by
      intro S hs
      obtain ⟨r,hr⟩ := ((show S.Finite from hs).image (fun x => |emb p x|)).bddAbove
      exact ⟨r,fun _ hx => hr (Set.mem_image_of_mem _ hx)⟩)
    exact ⟨_,(rate f (L (zInvPInt p 1)) (fun x => (congrArg (emb p) (h x)).trans (endo p L x))).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨cls (finiteMap (multiply p q)),⟨_,Classes.exact (map_add (multiply p q)),rfl⟩,
      rate _ q (fun x => Rat.cast_mul q.val x.val)⟩

def joint (r : ℝ × ℚ_[p]) : Prop :=
  ∃ L : ZInvP p →+ ZInvP p, (∀ x, emb p (L x) = r.1 * emb p x) ∧
    ∀ x, ((L x).val : ℚ_[p]) = r.2 * (x.val : ℚ_[p])

theorem realizes (e : Mixed p) (r : ℝ × ℚ_[p]) :
    joint p r ↔ ∃ a ∈ X (FB p), e a = r := by
  rw [mixed]
  constructor
  · rintro ⟨L,h,k⟩
    refine ⟨L (zInvPInt p 1),Prod.ext ?_ ?_⟩
    · change emb p _ = _
      rw [h]
      simp [emb,zInvPInt]
    · change ((L _).val : ℚ_[p]) = _
      rw [k]
      simp [zInvPInt]
  · rintro ⟨q,rfl⟩
    exact ⟨multiply p q,fun x => Rat.cast_mul q.val x.val,fun x => Rat.cast_mul q.val x.val⟩

theorem split_signs :
    joint p (1,1) ∧ joint p (-1,-1) ∧ ¬ joint p (1,-1) := by
  refine ⟨⟨AddMonoidHom.id _,by simp,by simp⟩,⟨-AddMonoidHom.id _,by simp,?_⟩,?_⟩
  · intro x
    change ((-x.val : ℚ) : ℚ_[p]) = (-1 : ℚ_[p]) * _
    rw [Rat.cast_neg,neg_one_mul]
  · rintro ⟨L,h,k⟩
    have id (x) := emb_inj p ((h x).trans (one_mul _))
    have t := k (zInvPInt p 1)
    rw [id] at t
    simp [zInvPInt] at t
    exact two_ne_zero (α := ℚ_[p]) (by rw [one_add_one_eq_two.symm]; exact eq_neg_iff_add_eq_zero.mp t)


theorem change (e : Mixed p) (a : BQEnd (ZInvP p) (PB p) ≃+* ℝ) :
    ∃! f : X (FB p) →+* X (PB p), Function.Bijective f ∧
      ∀ x, a (f x).val = (e x.val).1 := by
  let g := (RingHom.fst ℝ ℚ_[p]).comp (e.toRingHom.comp (X (FB p)).subtype)
  have hg (x : X (FB p)) : ∃ q, diag p q = e x.val :=
    (mixed p e _).mp ⟨_,x.property,rfl⟩
  have mem (x) : a.symm (g x) ∈ X (PB p) := by
    obtain ⟨q,hq⟩ := hg x
    obtain ⟨y,hy,k⟩ := (localized p a (g x)).mpr ⟨q,congrArg Prod.fst hq⟩
    rwa [← k,RingEquiv.symm_apply_apply]
  let f := (a.symm.toRingHom.comp g).codRestrict (X (PB p)) mem
  have fe (x) : a (f x).val = (e x.val).1 := a.apply_symm_apply (g x)
  refine ⟨f,⟨⟨?_,?_⟩,fe⟩,?_⟩
  · intro x y h
    obtain ⟨q,hq⟩ := hg x
    obtain ⟨t,ht⟩ := hg y
    have he : emb p q = emb p t := by
      change (diag p q).1 = (diag p t).1
      rw [hq,ht,← fe,← fe,h]
    exact Subtype.ext (e.injective (hq.symm.trans ((congrArg (diag p) (emb_inj p he)).trans ht)))
  · intro y
    obtain ⟨q,hq⟩ := (localized p a _).mp ⟨_,y.property,rfl⟩
    obtain ⟨x,hx,k⟩ := (mixed p e _).mpr ⟨q,rfl⟩
    refine ⟨⟨x,hx⟩,Subtype.ext (a.injective ?_)⟩
    rw [fe]
    exact (congrArg Prod.fst k).trans hq
  · intro j hj
    exact RingHom.ext fun x => Subtype.ext (a.injective ((hj.2 x).trans (fe x).symm))

theorem distinct : FB p ≠ PB p := by
  intro h
  obtain ⟨a⟩ := bqEnd_ZInvP_arch_ringEquiv_real p
  obtain ⟨e⟩ := bqEnd_ZInvP_fin_ringEquiv_prod p
  change Mixed p at e
  unfold Mixed at e
  rw [h] at e
  let g := e.symm.trans a
  have he := map_mul g (1,0) (0,1)
  rw [show ((1,0) : ℝ × ℚ_[p]) * (0,1) = 0 by ext <;> simp,map_zero] at he
  rcases mul_eq_zero.mp he.symm with k|k
  · exact one_ne_zero (α := ℝ) (congrArg Prod.fst (g.injective (k.trans g.map_zero.symm)))
  · exact one_ne_zero (α := ℚ_[p]) (congrArg Prod.snd (g.injective (k.trans g.map_zero.symm)))

abbrev ideal (A : AddSubgroup ℚ) := (finBorn A).toGroupBornologyIdeal

theorem probe (A : AddSubgroup ℚ) : (∃ x : X (ideal A), (p : X (ideal A)) * x = 1) ↔
    ∀ x : A, ∃ y : A, p • y = x := by
  constructor
  · rintro ⟨⟨a,ha⟩,h⟩
    let v := (Rat.castHom ℝ).toAddMonoidHom.comp A.subtype
    have inj : Function.Injective v := fun _ _ k => Subtype.ext (Rat.cast_injective (α := ℝ) k)
    have b (S : Set A) (hs : S ∈ (ideal A).sets) : ∃ r : ℝ, ∀ x ∈ S, |v x| ≤ r := by
      obtain ⟨r,hr⟩ := ((show S.Finite from hs).image (fun x => |v x|)).bddAbove
      exact ⟨r,fun _ hx => hr (Set.mem_image_of_mem _ hx)⟩
    have eq : (p : BQEnd A (ideal A)) * a = 1 := congrArg Subtype.val h
    obtain ⟨f,rfl,L,hL⟩ := lift ha v inj b
    rw [BQEnd.natCast_eq_mk_nsmulMap] at eq
    obtain ⟨S,hS,hdef⟩ := Quotient.exact eq
    let d : A →+ A := p • L - AddMonoidHom.id _
    have sub : (d.range : Set A) ⊆ S := by
      rintro _ ⟨x,rfl⟩
      change p • L x - x ∈ S
      rw [← hL]
      exact hdef x
    intro x
    exact ⟨L x,sub_eq_zero.mp (rigid (B := ideal A) v inj b d.range
      ((ideal A).subset_mem sub hS) (d x) ⟨x,rfl⟩)⟩
  · intro h
    choose l hl using h
    have inj : Function.Injective (fun x : A => p • x) := by
      intro x y k
      apply Subtype.ext
      have t : p • x.val = p • y.val := congrArg Subtype.val k
      rw [nsmul_eq_mul,nsmul_eq_mul] at t
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) t
    let L : A →+ A := {
      toFun := l
      map_zero' := inj ((hl 0).trans (smul_zero p).symm)
      map_add' := fun x y => inj (by change p • l (x+y) = p • (l x+l y); rw [smul_add,hl,hl,hl]) }
    refine ⟨⟨cls (finiteMap L),⟨_,Classes.exact (map_add L),rfl⟩⟩,Subtype.ext ?_⟩
    have k := scalar (finiteMap L) 1 p (fun x => (hl x).trans (one_zsmul x).symm)
    rw [Int.cast_one] at k
    exact k

theorem recover (P : Finset ℕ) :
    (∃ x : X (ideal (ZInvPSet P)), (p : X (ideal (ZInvPSet P))) * x = 1) ↔ p ∈ P := by
  rw [probe]
  have nz : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · intro h
    obtain ⟨y,hy⟩ := h ⟨1,zInvPSet_one_mem P⟩
    have k : p • y.val = (1 : ℚ) := congrArg Subtype.val hy
    rw [nsmul_eq_mul] at k
    by_contra hn
    apply y.property _ hp.out hn
    rw [show y.val = (p:ℚ)⁻¹ from (inv_eq_of_mul_eq_one_right k).symm,
      Rat.den_inv_of_ne_zero nz]
    simp
  · intro h x
    have mem : (p:ℚ)⁻¹ ∈ ZInvPSet P := by simpa using zInvPSet_inv_pow_mem P h hp.out 1
    refine ⟨⟨(p:ℚ)⁻¹ * x.val,?_⟩,Subtype.ext ?_⟩
    · intro q hq hn hd
      exact (hq.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd _ _))).elim
        (mem q hq hn) (x.property q hq hn)
    · change p • ((p:ℚ)⁻¹ * x.val) = x.val
      rw [nsmul_eq_mul,mul_inv_cancel_left₀ nz]


theorem classify (P Q : Finset ℕ) (hP : ∀ r ∈ P, r.Prime) (hQ : ∀ r ∈ Q, r.Prime) :
    Nonempty (X (ideal (ZInvPSet P)) ≃+* X (ideal (ZInvPSet Q))) ↔ P = Q := by
  have transfer (U V : Finset ℕ) (e : X (ideal (ZInvPSet U)) ≃+* X (ideal (ZInvPSet V)))
      (h : ∀ r ∈ U, r.Prime) : U ⊆ V := by
    intro r hr
    let : Fact r.Prime := ⟨h r hr⟩
    obtain ⟨x,hx⟩ := (recover r U).mpr hr
    refine (recover r V).mp ⟨e x,?_⟩
    simpa using congrArg e hx
  constructor
  · rintro ⟨e⟩
    exact Finset.Subset.antisymm (transfer _ _ e hP) (transfer _ _ e.symm hQ)
  · rintro rfl
    exact ⟨RingEquiv.refl _⟩

end Emergence.Generative
