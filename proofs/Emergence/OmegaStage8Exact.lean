module
public import Emergence.OmegaStage7Classes
import all Emergence.OmegaStage4Generative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
@[expose] public section
namespace Emergence.Marked
open OmegaStage4Generative OmegaStage5StructuralInformation Classes
variable {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}

theorem rigid (v : G →+ ℝ) (inj : Function.Injective v)
    (bounded : ∀ S ∈ B.sets, ∃ M : ℝ, ∀ x ∈ S, |v x| ≤ M)
    (H : AddSubgroup G) (hH : (H : Set G) ∈ B.sets) (x : G) (hx : x ∈ H) : x = 0 := by
  obtain ⟨M,h⟩ := bounded _ hH
  by_contra hn
  have pos := abs_pos.mpr (show v x ≠ 0 from fun e => hn (inj (e.trans v.map_zero.symm)))
  obtain ⟨n,hn'⟩ := exists_nat_gt (M / |v x|)
  have t := h _ (H.nsmul_mem hx n)
  rw [map_nsmul,nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at t
  exact (not_lt_of_ge t) ((div_lt_iff₀ pos).mp hn')

theorem lift {a : BQEnd G B} (ha : a ∈ X B) (v : G →+ ℝ) (inj : Function.Injective v)
    (bounded : ∀ S ∈ B.sets, ∃ M : ℝ, ∀ x ∈ S, |v x| ≤ M) :
    ∃ f : BQMap G B, cls f = a ∧ ∃ L : G →+ G, ∀ x, f.toFun x = L x := by
  obtain ⟨f,hf,e⟩ := ha
  obtain ⟨H,hH,h⟩ := (criterion _).mp hf
  have add (x y) : f.toFun (x+y) = f.toFun x + f.toFun y := by
    have he := rigid (B := B) v inj bounded H hH _ (h x y)
    rw [defect,sub_sub,sub_eq_zero] at he
    exact he
  have z := add 0 0
  rw [zero_add] at z
  exact ⟨f,e,⟨⟨f.toFun, by exact (add_left_cancel ((add_zero _).trans z)).symm⟩,add⟩,fun _ => rfl⟩

private theorem scalarNat (f : BQMap G B) (m n : ℕ)
    (h : ∀ x, n • f.toFun x = m • x) : (n : BQEnd G B) * cls f = m := by
  rw [BQEnd.natCast_eq_mk_nsmulMap,BQEnd.natCast_eq_mk_nsmulMap]
  change cls ((BQEnd.nsmulMap B n).comp f) = cls (BQEnd.nsmulMap B m)
  apply Quotient.sound
  refine ⟨{0},B.zero_mem,fun x => ?_⟩
  change n • f.toFun x - m • x = 0
  exact sub_eq_zero.mpr (h x)

theorem scalar (f : BQMap G B) (m : ℤ) (n : ℕ)
    (h : ∀ x, n • f.toFun x = m • x) : (n : BQEnd G B) * cls f = m := by
  cases m with
  | ofNat t => simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using
      scalarNat f t n (fun x => by rw [h]; simp)
  | negSucc t =>
    have e := scalarNat f.neg (t+1) n (fun x => by
      change n • (-f.toFun x) = _
      rw [smul_neg,h,negSucc_zsmul,neg_neg])
    change (n : BQEnd G B) * -cls f = ↑(t+1 : ℕ) at e
    rw [mul_neg,neg_eq_iff_eq_neg] at e
    simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one] using e

abbrev ZB := (finBorn ℤ).toGroupBornologyIdeal
abbrev PB (p : ℕ) := (archBorn p).toGroupBornologyIdeal
theorem integers (e : BQEnd ℤ ZB ≃+* ℝ) (r : ℝ) :
    (∃ a ∈ X ZB, e a = r) ↔ ∃ m : ℤ, (m : ℝ) = r := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    let v := (Int.castRingHom ℝ).toAddMonoidHom
    have b (S : Set ℤ) (h : S ∈ ZB.sets) : ∃ M : ℝ, ∀ x ∈ S, |v x| ≤ M := by
      obtain ⟨M,hM⟩ := (Set.Finite.image (fun x => |v x|) (show S.Finite from h)).bddAbove
      exact ⟨M,fun _ hx => hM (Set.mem_image_of_mem _ hx)⟩
    obtain ⟨f,rfl,L,h⟩ := lift ha v (fun _ _ he => Int.cast_injective (α := ℝ) he) b
    have eq := scalar f (L 1) 1 (fun x => by
      rw [one_smul,h,zsmul_eq_mul,mul_comm]
      simpa only [zsmul_eq_mul,mul_one,Int.cast_id] using (map_zsmul L x 1))
    rw [Nat.cast_one,one_mul] at eq
    exact ⟨L 1,by rw [eq,map_intCast]⟩
  · rintro ⟨m,rfl⟩
    exact ⟨m,by change (m : BQEnd ℤ ZB) ∈ (X ZB).toAddSubgroup; simpa only [zsmul_eq_mul,mul_one] using (X ZB).toAddSubgroup.zsmul_mem (X ZB).one_mem m,map_intCast e m⟩

variable (p : ℕ) [hp : Fact p.Prime]
def emb : ZInvP p →+ ℝ := {
  toFun := fun x => x.val
  map_zero' := Rat.cast_zero
  map_add' := fun x y => Rat.cast_add x.val y.val }
omit hp in
theorem emb_inj : Function.Injective (emb p) :=
  fun _ _ h => Subtype.ext (Rat.cast_injective (α := ℝ) h)

theorem endo (L : ZInvP p →+ ZInvP p) (x : ZInvP p) :
    emb p (L x) = emb p (L (zInvPInt p 1)) * emb p x :=
  addMonoidHom_ZInvP_eq_mul p ((emb p).comp L) x

def times (q : ZInvP p) : BQMap (ZInvP p) (PB p) where
  toFun x := ⟨q.val*x.val,by
    obtain ⟨k,a,ha⟩ := q.property
    obtain ⟨l,b,hb⟩ := x.property
    exact ⟨k+l,a*b,by rw [ha,hb,pow_add,div_mul_div_comm,Int.cast_mul]⟩⟩
  bornologous := by
    rintro S ⟨M,h⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (|(q.val : ℝ)| * M)
    refine ⟨n,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change |((q.val*x.val : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)).trans hn
  defect_bounded := by
    refine ⟨{0},(PB p).zero_mem,fun x y => ?_⟩
    rw [Set.mem_singleton_iff,sub_sub,sub_eq_zero]
    exact Subtype.ext (mul_add q.val x.val y.val)

theorem localized (e : BQEnd (ZInvP p) (PB p) ≃+* ℝ) (r : ℝ) :
    (∃ a ∈ X (PB p), e a = r) ↔ ∃ q : ZInvP p, emb p q = r := by
  have rate (f : BQMap (ZInvP p) (PB p)) (q : ZInvP p)
      (h : ∀ x, emb p (f.toFun x) = emb p q * emb p x) : e (cls f) = emb p q := by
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
    rw [map_mul,map_natCast,map_intCast,Nat.cast_pow] at z
    rw [eq,eq_div_iff nz,mul_comm]
    exact z
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨f,rfl,L,h⟩ := lift ha (emb p) (emb_inj p) (by
      rintro S ⟨M,h⟩; exact ⟨M,h⟩)
    exact ⟨_,(rate f (L (zInvPInt p 1)) (fun x => (congrArg (emb p) (h x)).trans (endo p L x))).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨cls (times p q),⟨_,Classes.exact (fun x y => Subtype.ext (mul_add q.val x.val y.val)),rfl⟩,
      rate _ q (fun x => Rat.cast_mul q.val x.val)⟩

theorem no_inverse (x : X ZB) : (p : X ZB) * x ≠ 1 := by
  intro h
  obtain ⟨e⟩ := bqEnd_Z_fin_ringEquiv_real
  obtain ⟨m,hm⟩ := (integers e (e x.val)).mp ⟨_,x.property,rfl⟩
  let f := e.toRingHom.comp (X ZB).subtype
  have he := congrArg f h
  rw [map_mul,map_natCast,map_one] at he
  change (p : ℝ) * e x.val = 1 at he
  rw [← hm] at he
  have hd : (p : ℤ) ∣ 1 := ⟨m,by exact_mod_cast he.symm⟩
  exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hd))

theorem has_inverse : ∃ x : X (PB p), (p : X (PB p)) * x = 1 := by
  obtain ⟨e⟩ := bqEnd_ZInvP_arch_ringEquiv_real p
  obtain ⟨a,ha,eq⟩ := (localized p e _).mpr ⟨zInvPMk p 1 1,rfl⟩
  refine ⟨⟨a,ha⟩,Subtype.ext (e.injective ?_)⟩
  change e ((p : BQEnd (ZInvP p) (PB p)) * a) = e 1
  rw [map_mul,map_natCast,eq,map_one]
  change (p : ℝ) * (((1 : ℚ) / (p : ℚ)^1 : ℚ) : ℝ) = 1
  rw [pow_one,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]

theorem collision :
    Nonempty (BQEnd ℤ ZB ≃+* BQEnd (ZInvP p) (PB p)) ∧
    ¬ Nonempty (X ZB ≃+* X (PB p)) := by
  obtain ⟨e⟩ := bqEnd_Z_fin_ringEquiv_real
  obtain ⟨g⟩ := bqEnd_ZInvP_arch_ringEquiv_real p
  refine ⟨⟨e.trans g.symm⟩,?_⟩
  rintro ⟨a⟩
  obtain ⟨x,h⟩ := has_inverse p
  have bad := congrArg a.symm h
  rw [map_mul,map_natCast,map_one] at bad
  exact no_inverse p _ bad
end Emergence.Marked
