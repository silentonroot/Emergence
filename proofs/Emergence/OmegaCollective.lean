module

public import Emergence.OmegaStage5StructuralInformation
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Emergence.OmegaStage4Generative Emergence.OmegaStage5StructuralInformation Filter

namespace Emergence.OmegaCollective

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Seq := (p : Nat.Primes) → ℤ_[p.val]

section Local
variable (p : Nat.Primes)

def integral (x : ℚ) := ‖(x : ℚ_[p.val])‖ ≤ 1

theorem int_iff (x : ℚ) : integral p x ↔ ¬ p.val ∣ x.den := by
  refine ⟨fun h => ?_, Padic.norm_rat_le_one⟩
  exact p.property.coprime_iff_not_dvd.mp
    (PadicInt.norm_natCast_eq_one_iff.mp (PadicInt.isUnit_iff.mp
      (PadicInt.isUnit_den (p := p.val) x h)))

abbrev K := (PadicInt.subring p.val).toAddSubgroup
abbrev proj := QuotientAddGroup.mk' (K p)

theorem proj_eq (x y : ℚ_[p.val]) :
    proj p x = proj p y ↔ ‖x-y‖ ≤ 1 := by
  rw [← sub_eq_zero, ← map_sub]
  exact QuotientAddGroup.eq_zero_iff _

theorem proj_zero (x : ℚ_[p.val]) : proj p x = 0 ↔ ‖x‖ ≤ 1 := QuotientAddGroup.eq_zero_iff _

def models (f : ℚ → ℚ) (a : ℤ_[p.val]) :=
  ∀ x : ℚ, proj p (f x) = proj p (a.val * x)

/-- All finite systems of local constraints have a common scalar,
obtained by evaluating at the reciprocal of a common denominator. -/
theorem local_scalar (f : ℚ → ℚ) (h1 : integral p (f 1))
    (hd : ∀ x y, integral p (f (x+y) - f x - f y)) :
    ∃ a, models p f a := by
  let F : ℚ →+ ℚ_[p.val] ⧸ K p := AddMonoidHom.mk'
    (fun x => proj p (f x)) (by
      intro x y
      rw [← map_add, proj_eq]
      have h := hd x y
      unfold integral at h
      rw [Rat.cast_sub, Rat.cast_sub, sub_sub] at h
      exact h)
  let T := fun x : ℚ => {a : ℤ_[p.val] | ‖(f x : ℚ_[p.val]) - a.val * x‖ ≤ 1}
  have hc : ∀ x, IsClosed (T x) := fun x =>
    isClosed_le (continuous_const.sub (continuous_subtype_val.mul continuous_const)).norm continuous_const
  have hf : ∀ u : Finset ℚ, (Set.univ ∩ ⋂ x ∈ u, T x).Nonempty := by
    intro u
    let d := ∏ x ∈ u, x.den
    have dn : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => x.den_nz)
    let t : ℚ := 1 / d
    have dt : (d : ℤ) • t = (1 : ℚ) := by
      rw [zsmul_eq_mul, Int.cast_natCast, show t = (1 : ℚ) / d from rfl,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr dn)]
    let b : ℚ_[p.val] := d * (f t : ℚ_[p.val])
    have hb : ‖b‖ ≤ 1 := by
      have he := map_zsmul F (d : ℤ) t
      rw [dt] at he
      change proj p (f 1) = (d : ℤ) • proj p (f t) at he
      rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast] at he
      apply (proj_zero p b).mp
      exact he.symm.trans ((proj_zero p _).mpr h1)
    refine ⟨⟨b, hb⟩, Set.mem_univ _, Set.mem_iInter.mpr fun x =>
      Set.mem_iInter.mpr fun hx => ?_⟩
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem Rat.den hx
    have hdx : (x : ℚ) * d = ((x.num * (m : ℤ) : ℤ) : ℚ) := by
      change d = x.den * m at hm
      rw [hm, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
    have he := map_zsmul F (x.num * (m : ℤ)) t
    have ht : (x.num * (m : ℤ)) • t = x := by
      rw [zsmul_eq_mul, ← hdx, mul_assoc]
      rw [zsmul_eq_mul, Int.cast_natCast] at dt
      rw [dt, mul_one]
    rw [ht] at he
    change proj p (f x) = (x.num * (m : ℤ)) • proj p (f t) at he
    rw [← map_zsmul, zsmul_eq_mul, ← Rat.cast_intCast, ← hdx,
      Rat.cast_mul, Rat.cast_natCast] at he
    apply (proj_eq p _ _).mp
    change proj p (f x) = proj p (b * x)
    unfold b; rw [mul_comm _ (x : ℚ_[p.val]), ← mul_assoc]
    exact he
  obtain ⟨a, _, ha⟩ := isCompact_univ.inter_iInter_nonempty T hc hf
  exact ⟨a, fun x => (proj_eq p _ _).mpr (Set.mem_iInter.mp ha x)⟩

theorem scalar_unique {a b : ℤ_[p.val]}
    (h : ∀ x : ℚ, proj p (a.val * x) = proj p (b.val * x)) : a = b := by
  apply Subtype.ext
  by_contra hn
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    (inv_lt_one_of_one_lt₀ hp)
  have ht := (proj_eq p _ _).mp (h (1 / (p.val : ℚ)^k))
  rw [← sub_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
    norm_mul, norm_div, norm_one, norm_pow, Padic.norm_p, ← mul_div_assoc, mul_one] at ht
  exact hk.not_ge ((div_le_iff₀ (pow_pos (inv_pos.mpr (lt_trans zero_lt_one hp)) k)).mp ht
    |>.trans_eq (one_mul _))

/-- A single local coset has a rational representative integral everywhere else. -/
theorem local_rep (z : ℚ_[p.val]) :
    ∃ y : ℚ, proj p y = proj p z ∧ ∀ q : Nat.Primes, q ≠ p → integral q y := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖z‖ hp
  have hn : (p.val : ℚ_[p.val]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  let u : ℤ_[p.val] := ⟨z * (p.val : ℚ_[p.val])^k, by
    rw [PadicInt.mem_subring_iff, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos (lt_trans zero_lt_one hp) _)).mpr hk.le⟩
  refine ⟨(u.appr k : ℚ) / (p.val : ℚ)^k, ?_, ?_⟩
  · apply (proj_eq p _ _).mpr
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast,
      div_sub' hn, mul_comm _ z, norm_div, norm_pow, Padic.norm_p, inv_pow,
      div_le_one (inv_pos.mpr (pow_pos (lt_trans zero_lt_one hp) _)), norm_sub_rev]
    have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr (PadicInt.appr_spec k u)
    rw [zpow_neg, zpow_natCast] at h
    exact h
  · intro q hq
    have hc := q.property.coprime_iff_not_dvd.mpr
      (show ¬ q.val ∣ p.val from fun h =>
        hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp h)))
    unfold integral
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast, norm_div,
      norm_pow, Padic.norm_natCast_eq_one_iff.mpr hc, one_pow, div_one]
    exact (u.appr k : ℤ_[q.val]).property

end Local

theorem exceptional (x : ℚ) : {p : Nat.Primes | ¬ integral p x}.Finite := by
  apply (x.den.primeFactors.finite_toSet.preimage
    (f := fun p : Nat.Primes => p.val) Subtype.val_injective.injOn).subset
  intro p h
  exact Nat.mem_primeFactors.mpr ⟨p.property, Classical.byContradiction fun hn => h ((int_iff p x).mpr hn), x.den_nz⟩

theorem simultaneous (a : Seq) (x : ℚ) :
    ∃ y : ℚ, ∀ p, proj p y = proj p ((a p).val * x) := by
  classical
  choose y hy using fun p => local_rep p ((a p).val * x)
  let S := (exceptional x).toFinset
  refine ⟨∑ q ∈ S, y q, fun p => ?_⟩
  rw [Rat.cast_sum, map_sum, Finset.sum_eq_single p]
  · exact (hy p).1
  · intro q _ hn
    exact (proj_zero p _).mpr ((hy q).2 p (Ne.symm hn))
  · intro h
    rw [(hy p).1]
    have hx : integral p x := by
      by_contra hn
      exact h ((exceptional x).mem_toFinset.mpr hn)
    apply (proj_zero p _).mpr
    exact (PadicInt.subring p.val).mul_mem (a p).property hx

variable (L : Filter Nat.Primes) (hl : L ≤ cofinite)

/-- L is the dual filter of the ideal of exceptional sets. -/
def born (hl : L ≤ cofinite) : CoveringGroupBornology ℚ where
  sets := {S | ∀ᶠ p in L, ∀ x ∈ S, integral p x}
  zero_mem := Eventually.of_forall fun p x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    exact (proj_zero p _).mp (by rw [Rat.cast_zero, map_zero])
  subset_mem h hs := Eventually.mono hs fun _ h' x hx => h' x (h hx)
  union_mem h g := Eventually.mono (Eventually.and h g) fun _ hg x hx =>
    Or.elim hx (hg.1 x) (hg.2 x)
  neg_mem h := Eventually.mono h fun p hp _ ⟨x, hx, e⟩ => by
    rw [← e]
    unfold integral
    rw [Rat.cast_neg, norm_neg]
    exact hp x hx
  add_mem h g := Eventually.mono (Eventually.and h g) fun p hg _ ⟨⟨x,y⟩, ⟨hx,hy⟩, e⟩ => by
    rw [← e]
    change integral p (x+y)
    unfold integral
    rw [Rat.cast_add]
    exact (Padic.nonarchimedean _ _).trans (max_le (hg.1 x hx) (hg.2 y hy))
  singleton_mem x := Eventually.mono ((eventually_cofinite.mpr (exceptional x)).filter_mono hl)
    fun _ h y hy => (Set.mem_singleton_iff.mp hy).symm ▸ h

abbrev B (hl : L ≤ cofinite) := (born L hl).toGroupBornologyIdeal

theorem support_iff (S : Set ℚ) :
    S ∈ (B L hl).sets ↔ ∀ᶠ p in L, ∀ x ∈ S, ¬ p.val ∣ x.den :=
  eventually_congr (Eventually.of_forall fun p => forall_congr' fun x =>
    forall_congr' fun _ => int_iff p x)

theorem cofinite_born : B cofinite le_rfl = finSuppBornQ.toGroupBornologyIdeal := by
  classical
  ext S
  rw [support_iff, eventually_cofinite]
  constructor
  · intro h
    refine ⟨h.toFinset.image Subtype.val, fun x hx p hp hd =>
      Finset.mem_image.mpr ⟨⟨p,hp⟩, h.mem_toFinset.mpr ?_, rfl⟩⟩
    exact fun g => g x hx hd
  · rintro ⟨F, h⟩
    apply (F.finite_toSet.preimage (f := fun p : Nat.Primes => p.val)
      Subtype.val_injective.injOn).subset
    intro p hp
    by_contra hn
    exact hp (fun x hx hd => hn (h x hx p.val p.property hd))

def liftFun (a : Seq) (x : ℚ) := (simultaneous a x).choose

theorem lift_spec (a : Seq) (p : Nat.Primes) : models p (liftFun a) (a p) :=
  fun x => (simultaneous a x).choose_spec p

def liftMap (hl : L ≤ cofinite) (a : Seq) : BQMap ℚ (B L hl) where
  toFun := liftFun a
  bornologous h := Eventually.mono h fun p hp _ ⟨x, hx, e⟩ => by
    rw [← e]
    apply (proj_zero p _).mp
    rw [lift_spec a p x]
    exact (proj_zero p _).mpr ((PadicInt.subring p.val).mul_mem (a p).property (hp x hx))
  defect_bounded := by
    refine ⟨{x | ∀ p, integral p x}, Eventually.of_forall (fun p x h => h p), fun x y p => ?_⟩
    apply (proj_zero p _).mp
    rw [Rat.cast_sub, Rat.cast_sub, map_sub, map_sub, lift_spec a p (x+y),
      lift_spec a p x, lift_spec a p y, Rat.cast_add, mul_add, map_add,
      add_sub_cancel_left, sub_self]

theorem equivalent (f g : BQMap ℚ (B L hl)) :
    BQEquiv f g ↔ ∀ᶠ p in L, ∀ x, proj p (f.toFun x) = proj p (g.toFun x) := by
  constructor
  · rintro ⟨D, hd, h⟩
    refine Eventually.mono hd fun p hp x => (proj_eq p _ _).mpr ?_
    have ht := hp _ (h x)
    unfold integral at ht
    rw [Rat.cast_sub] at ht
    exact ht
  · intro h
    refine ⟨Set.range (fun x => f.toFun x - g.toFun x), ?_, fun x => ⟨x, rfl⟩⟩
    refine h.mono fun p hp _ ⟨x, e⟩ => ?_
    rw [← e]
    unfold integral
    rw [Rat.cast_sub]
    exact (proj_eq p _ _).mp (hp x)

def action (hl : L ≤ cofinite) : Seq →+* BQEnd ℚ (B L hl) where
  toFun a := Quotient.mk _ (liftMap L hl a)
  map_zero' := by
    apply Quotient.sound
    apply (equivalent L hl _ _).mpr
    refine Eventually.of_forall fun p x => ?_
    change proj p (liftFun 0 x) = proj p ((0 : ℚ) : ℚ_[p.val])
    rw [lift_spec 0 p x, Rat.cast_zero]
    change proj p (0 * _) = _
    rw [zero_mul]
  map_one' := by
    apply Quotient.sound
    apply (equivalent L hl _ _).mpr
    refine Eventually.of_forall fun p x => ?_
    change proj p (liftFun 1 x) = proj p x
    rw [lift_spec 1 p x]
    change proj p (1 * _) = _
    rw [one_mul]
  map_add' a b := by
    apply Quotient.sound
    apply (equivalent L hl _ _).mpr
    refine Eventually.of_forall fun p x => ?_
    change proj p (liftFun (a+b) x) = proj p (↑(liftFun a x + liftFun b x) : ℚ_[p.val])
    rw [lift_spec (a+b) p x, Rat.cast_add, map_add, lift_spec a p x, lift_spec b p x]
    change proj p (((a p).val + (b p).val) * _) = _
    rw [add_mul, map_add]
  map_mul' a b := by
    apply Quotient.sound
    apply (equivalent L hl _ _).mpr
    refine Eventually.of_forall fun p x => ?_
    change proj p (liftFun (a*b) x) = proj p (liftFun a (liftFun b x))
    rw [lift_spec (a*b) p x, lift_spec a p (liftFun b x)]
    change proj p ((a p).val * (b p).val * _) = _
    rw [mul_assoc, proj_eq, ← mul_sub]
    exact (PadicInt.subring p.val).mul_mem (a p).property
      ((proj_eq p _ _).mp (lift_spec b p x).symm)

theorem onto : Function.Surjective (action L hl) := by
  intro z
  refine Quotient.inductionOn z fun f => ?_
  obtain ⟨D, hd, hf⟩ := f.defect_bounded
  have h1 : ∀ᶠ p in L, integral p (f.toFun 1) :=
    (eventually_cofinite.mpr (exceptional _)).filter_mono hl
  have h : ∀ᶠ p in L, ∃ a, models p f.toFun a :=
    h1.and hd |>.mono fun p hp => local_scalar p f.toFun hp.1
      (fun x y => hp.2 _ (hf x y))
  classical
  let a : Seq := fun p => if he : ∃ b, models p f.toFun b then he.choose else 0
  refine ⟨a, Quotient.sound ((equivalent L hl (liftMap L hl a) f).mpr ?_)⟩
  refine h.mono fun p hp x => (lift_spec a p x).trans ?_
  have ha : models p f.toFun (a p) := by
    unfold a
    rw [dite_eq_left hp]
    exact hp.choose_spec
  exact (ha x).symm

theorem kernel (a : Seq) : a ∈ RingHom.ker (action L hl) ↔ ∀ᶠ p in L, a p = 0 := by
  rw [RingHom.mem_ker, ← map_zero (action L hl)]
  change Quotient.mk _ (liftMap L hl a) = Quotient.mk _ (liftMap L hl 0) ↔ _
  rw [Quotient.eq]
  change BQEquiv _ _ ↔ _
  rw [equivalent]
  apply eventually_congr
  refine Eventually.of_forall fun p => ⟨fun h => ?_, fun h x => ?_⟩
  · exact scalar_unique p (a := a p) (b := (0 : Seq) p) fun x =>
      (lift_spec a p x).symm.trans ((h x).trans (lift_spec 0 p x))
  · change proj p (liftFun a x) = proj p (liftFun 0 x)
    rw [lift_spec a p x, lift_spec 0 p x, h]
    rfl

def reconstruction (hl : L ≤ cofinite) :
    BQEnd ℚ (B L hl) ≃+* Seq ⧸ RingHom.ker (action L hl) :=
  (RingHom.quotientKerEquivOfSurjective (onto L hl)).symm

theorem finite_support_reconstruction :
    ∃ J : Ideal Seq, (∀ a : Seq, a ∈ J ↔ {p | a p ≠ 0}.Finite) ∧
      Nonempty (BQEnd ℚ finSuppBornQ.toGroupBornologyIdeal ≃+* Seq ⧸ J) := by
  refine ⟨RingHom.ker (action cofinite le_rfl), fun a =>
    (kernel cofinite le_rfl a).trans eventually_cofinite, ?_⟩
  rw [← cofinite_born]
  exact ⟨reconstruction cofinite le_rfl⟩

theorem same (a b : Seq) :
    action L hl a = action L hl b ↔ ∀ᶠ p in L, a p = b p := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, kernel]
  exact eventually_congr (Eventually.of_forall fun p => sub_eq_zero)

open Classical in
def flag (S : Set Nat.Primes) : Seq := fun p => if p ∈ S then 1 else 0

def bit (hl : L ≤ cofinite) (S : Set Nat.Primes) := action L hl (flag S)

theorem bit_eq (S T : Set Nat.Primes) :
    bit L hl S = bit L hl T ↔ ∀ᶠ p in L, (p ∈ S ↔ p ∈ T) := by
  classical
  unfold bit
  rw [same]
  apply eventually_congr
  refine Eventually.of_forall fun p => ?_
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;> simp only [flag, hs, ht,
    ite_true, ite_false, iff_self, true_iff, false_iff, not_not, one_ne_zero, zero_ne_one]

theorem bit_inter (S T : Set Nat.Primes) :
    bit L hl (S ∩ T) = bit L hl S * bit L hl T := by
  unfold bit
  rw [← map_mul]
  apply congrArg
  funext p
  by_cases hs : p ∈ S <;> by_cases ht : p ∈ T <;>
    simp only [Pi.mul_apply, flag, Set.mem_inter_iff, hs, ht, and_self, and_false, false_and,
      ite_true, ite_false, zero_mul, one_mul]

theorem bit_compl (S : Set Nat.Primes) :
    bit L hl Sᶜ = 1 - bit L hl S := by
  unfold bit
  rw [← map_one (action L hl), ← map_sub]
  apply congrArg
  funext p
  by_cases hs : p ∈ S <;>
    simp only [Pi.sub_apply, Pi.one_apply, flag, Set.mem_compl_iff, hs, not_true,
      not_false_eq_true, ite_true, ite_false, sub_zero, sub_self]

theorem idempotents (x : BQEnd ℚ (B L hl)) :
    x*x = x ↔ ∃ S, x = bit L hl S := by
  classical
  constructor
  · obtain ⟨a, rfl⟩ := onto L hl x
    rw [← map_mul, same]
    intro h
    refine ⟨{p | a p = 1}, (same L hl _ _).mpr (h.mono fun p hp => ?_)⟩
    change a p = if a p = 1 then 1 else 0
    split
    · assumption
    · exact (mul_eq_zero.mp (show a p * (a p - 1) = 0 by
        rw [mul_sub, mul_one]; exact sub_eq_zero.mpr hp)).resolve_right
          (fun he => ‹a p ≠ 1› (sub_eq_zero.mp he))
  · rintro ⟨S, rfl⟩
    rw [← bit_inter, Set.inter_self]

def scale (hl : L ≤ cofinite) (r : ℚ) : BQMap ℚ (B L hl) where
  toFun x := r*x
  bornologous h := Eventually.mono
      (((eventually_cofinite.mpr (exceptional r)).filter_mono hl).and h)
      fun p hp _ ⟨x,hx,e⟩ => by
    rw [← e]
    unfold integral
    rw [Rat.cast_mul]
    exact (PadicInt.subring p.val).mul_mem hp.1 (hp.2 x hx)
  defect_bounded := ⟨{0}, (B L hl).zero_mem, fun x y => by
    rw [mul_add, add_sub_cancel_left, sub_self]; exact rfl⟩

def rational (hl : L ≤ cofinite) : ℚ →+* BQEnd ℚ (B L hl) where
  toFun r := Quotient.mk _ (scale L hl r)
  map_zero' := Quotient.sound (show BQEquiv (scale L hl 0) (BQMap.zero _) from
    ⟨_, (B L hl).zero_mem, fun x => by
      change 0*x - 0 = (0 : ℚ); rw [zero_mul, sub_zero]⟩)
  map_one' := Quotient.sound (show BQEquiv (scale L hl 1) (BQMap.id _) from
    ⟨_, (B L hl).zero_mem, fun x => by
      change 1*x - x = (0 : ℚ); rw [one_mul, sub_self]⟩)
  map_add' r s := Quotient.sound
    (show BQEquiv (scale L hl (r+s)) (BQMap.add (scale L hl r) (scale L hl s)) from
      ⟨_, (B L hl).zero_mem, fun x => sub_eq_zero.mpr (add_mul r s x)⟩)
  map_mul' r s := Quotient.sound
    (show BQEquiv (scale L hl (r*s)) (BQMap.comp (scale L hl r) (scale L hl s)) from
      ⟨_, (B L hl).zero_mem, fun x => sub_eq_zero.mpr (mul_assoc r s x)⟩)

theorem rational_injective [L.NeBot] : Function.Injective (rational L hl) := by
  have hn : (1 : BQEnd ℚ (B L hl)) ≠ 0 := by
    rw [← map_one (action L hl), ← map_zero (action L hl), ne_eq, same]
    intro h
    obtain ⟨p,hp⟩ := h.exists
    exact one_ne_zero (α := ℤ_[p.val]) hp
  let : Nontrivial (BQEnd ℚ (B L hl)) := ⟨1,0,hn⟩
  exact (rational L hl).injective


theorem saturated : subgroupClosure (B L hl) = B L hl := by
  ext S
  refine ⟨?_, fun h => (subgroupInterior_le_self_le_closure _).2.1 h⟩
  rintro ⟨A,ha,hs⟩
  refine Eventually.mono ha fun p hp x hx => ?_
  let H := (K p).comap (Rat.castHom ℚ_[p.val]).toAddMonoidHom
  exact (AddSubgroup.closure_le (K := H)).mpr (fun y hy => hp y hy) (hs hx)

theorem recover (S : Set Nat.Primes) :
    (fun p : Nat.Primes => (1 : ℚ) / p.val) '' Sᶜ ∈ (B L hl).sets ↔ S ∈ L := by
  rw [support_iff]
  constructor
  · intro h
    refine mem_of_superset h fun p hp => ?_
    by_contra hn
    have hd := hp _ ⟨p, hn, rfl⟩
    change ¬ p.val ∣ ((1 : ℚ) / p.val).den at hd
    rw [one_div, Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero)] at hd
    exact hd (by simp)
  · intro h
    refine Eventually.mono (show ∀ᶠ p in L, p ∈ S from h) fun p hp _ ⟨q,hq,e⟩ => ?_
    rw [← e]
    change ¬ p.val ∣ ((1 : ℚ) / q.val).den
    rw [one_div, Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr q.property.ne_zero)]
    simp only [Rat.num_natCast, Int.natAbs_natCast]
    · exact fun hd => hq ((Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd) :
        p = q) ▸ hp)

theorem order (M : Filter Nat.Primes) (hm : M ≤ cofinite) :
    (B L hl).sets ⊆ (B M hm).sets ↔ M ≤ L := by
  refine ⟨fun h S hs => (recover M hm S).mp (h ((recover L hl S).mpr hs)), ?_⟩
  exact fun h _ hs => Eventually.filter_mono h hs

theorem commutes (x y : BQEnd ℚ (B L hl)) : x*y = y*x := by
  obtain ⟨a,rfl⟩ := onto L hl x
  obtain ⟨b,rfl⟩ := onto L hl y
  rw [← map_mul, ← map_mul, mul_comm a b]

theorem reduced (x : BQEnd ℚ (B L hl)) (n : ℕ) (h : x^n = 0) : x = 0 := by
  obtain ⟨a,rfl⟩ := onto L hl x
  rw [← map_pow, ← RingHom.mem_ker, kernel] at h
  rw [← RingHom.mem_ker, kernel]
  exact h.mono fun p hp => eq_zero_of_pow_eq_zero (show (a p)^n = 0 from hp)

theorem units (a : Seq) : IsUnit (action L hl a) ↔ ∀ᶠ p in L, IsUnit (a p) := by
  classical
  constructor
  · intro h
    obtain ⟨b,hb⟩ := onto L hl (↑(h.unit⁻¹))
    have he : action L hl (a*b) = action L hl 1 := by
      rw [map_mul, hb, map_one]
      exact h.unit.val_inv
    exact ((same L hl _ _).mp he).mono fun p hp =>
      isUnit_iff_exists_inv.mpr ⟨b p, hp⟩
  · intro h
    let b : Seq := fun p => if hu : IsUnit (a p) then a p else 1
    have hb : ∀ p, IsUnit (b p) := fun p => by
      unfold b
      split
      · assumption
      · exact isUnit_one
    choose c hc using fun p => isUnit_iff_exists_inv.mp (hb p)
    have hu : IsUnit b := isUnit_iff_exists_inv.mpr ⟨c, funext hc⟩
    have he : action L hl a = action L hl b :=
      (same L hl _ _).mpr (h.mono fun p hp => (ite_eq_left hp).symm)
    rw [he]
    exact hu.map _

end Emergence.OmegaCollective
