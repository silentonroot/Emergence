module
public import Emergence.OmegaStage7Blocks
import all Emergence.OmegaStage5StructuralInformation
@[expose] public section
namespace Emergence.Blocks
open OmegaStage4Generative OmegaStage5StructuralInformation OmegaStage6
variable {G : Type*} [AddCommGroup G] {ι : Type} [DecidableEq ι]
theorem finiteMeet (a : ℕ → G) (ha : Rapid a) (D : ι → Set ℕ) (hd : ∀ i, 0 ∉ D i)
    (I : Finset ι) (hi : I.Nonempty) :
    (meet (fun i => gen a (D i)) I).sets = (gen a {t | ∀ i ∈ I, t ∈ D i}).sets := by
  ext S
  constructor
  · intro h
    induction I using Finset.induction_on with
    | empty => exact False.elim (hi.ne_empty rfl)
    | @insert i I _ ih =>
      by_cases e : I.Nonempty
      · have u := ih e (fun j => h ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
        have eq : {t | ∀ j ∈ insert i I, t ∈ D j} = D i ∩ {t | ∀ j ∈ I, t ∈ D j} := by
          ext; simp
        obtain ⟨j,hj⟩ := e
        rw [eq,← binary (C := D i) (D := {t | ∀ j ∈ I, t ∈ D j}) ha (hd i)
          (fun h => hd j (h j hj))]
        exact ⟨h ⟨i,Finset.mem_insert_self _ _⟩,u⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp e]
        rw [show {t | ∀ j ∈ insert i (∅ : Finset ι), t ∈ D j} = D i by ext; simp]
        exact h ⟨i,Finset.mem_insert_self _ _⟩
  · exact fun h i => mono (C := {t | ∀ j ∈ I, t ∈ D j}) a (fun _ ht => ht i.val i.property) h

variable {P : Finset ℕ}
theorem classify (hP : ∀ p ∈ P, p.Prime) (B : CoveringGroupBornology (ZInvPSet P))
    (J : Finset ℕ) (hj : J ⊆ P) (upper : B.sets ⊆ (primeBorn P J hP).sets)
    (lower : ∀ p ∈ J, ∃ S ∈ B.sets, ∀ n : ℕ, ∃ x ∈ S, p^(n+1) ∣ x.val.den) :
    subgroupClosure B.toGroupBornologyIdeal = (primeBorn P J hP).toGroupBornologyIdeal := by
  let T : CoveringGroupBornology (ZInvPSet P) := {
    toGroupBornologyIdeal := subgroupClosure B.toGroupBornologyIdeal
    singleton_mem := fun x => ⟨_, B.singleton_mem x,AddSubgroup.subset_closure⟩ }
  have sat : subgroupClosure T.toGroupBornologyIdeal = T.toGroupBornologyIdeal := by
    ext S
    constructor
    · rintro ⟨A,⟨D,hD,ha⟩,h⟩
      exact ⟨D,hD,h.trans ((AddSubgroup.closure_le (K := AddSubgroup.closure D)).mpr ha)⟩
    · exact fun h => ⟨S,h,AddSubgroup.subset_closure⟩
  obtain ⟨K,⟨hk,e⟩,_⟩ := (finite_prime_saturated_classification P hP).1 T sat
  have hkj : K ⊆ J := by
    apply ((finite_prime_saturated_classification P hP).2 K J hk hj).mpr
    rw [← e]
    rintro S ⟨A,hA,h⟩
    exact (primeBorn P J hP).subset_mem h
      (closure_mem_of_sat (primeBorn_saturated P J hP) (upper hA))
  have hjk : J ⊆ K := by
    intro p hp
    by_contra hn
    obtain ⟨S,hS,hs⟩ := lower p hp
    have u : S ∈ T.toGroupBornologyIdeal.sets := ⟨S,hS,AddSubgroup.subset_closure⟩
    rw [e] at u
    obtain ⟨n,h⟩ := u p (hj hp) hn
    obtain ⟨x,hx,hx'⟩ := hs n
    exact h x hx hx'
  rw [Finset.Subset.antisymm hjk hkj]
  exact e

noncomputable def term (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ↥P) (t : ℕ) : ZInvPSet P :=
  ⟨((2 : ℤ)^(t^2) : ℤ) + 1/((b t).val : ℚ)^t,by
    intro r hr hn hd
    rw [Rat.intCast_add_den] at hd
    exact zInvPSet_inv_pow_mem P (b t).property (hP _ (b t).property) t r hr hn hd⟩

theorem termDen (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ↥P) (t : ℕ) :
    (term hP b t).val.den = (b t).val^t := by
  change (((2 : ℤ)^(t^2) : ℤ) + 1/((b t).val : ℚ)^t : ℚ).den = _
  rw [Rat.intCast_add_den,one_div,← Nat.cast_pow,
    Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero _ (hP _ (b t).property).ne_zero))]
  simp

theorem rapidTerm (hP : ∀ p ∈ P, p.Prime) (b : ℕ → ↥P) : Rapid (term hP b) := by
  let v : ZInvPSet P →+ ℝ := { toFun := fun x => (x.val : ℝ)
                               map_zero' := by change ((0 : ℚ) : ℝ) = 0; exact Rat.cast_zero
                               map_add' := fun x y => Rat.cast_add x.val y.val }
  have e (t) : v (term hP b t) = 2^(t^2) + 1/((b t).val : ℝ)^t := by simp [v,term]
  refine ⟨v,2,le_rfl,?_,?_⟩
  · intro t _
    rw [e,Nat.cast_ofNat]
    exact lt_add_of_pos_right _ (div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr (hP _ (b t).property).pos) _))
  · intro t _
    rw [e,Nat.cast_ofNat]
    have h : (1 : ℝ) ≤ ((b t).val : ℝ)^t :=
      one_le_pow₀ (by exact_mod_cast (hP _ (b t).property).one_lt.le)
    exact add_le_add_right (div_le_one_of_le₀ h (zero_le_one.trans h)) _

open scoped Classical
variable [Fintype ι]
noncomputable def absorbed (P : Finset ℕ) (A : ℕ → Finset ι → Prop) (I : Finset ι) :=
  P.filter fun p => ¬ A p I

theorem simultaneous (hP : ∀ p ∈ P, p.Prime) (A : ℕ → Finset ι → Prop)
    (up : ∀ p ∈ P, ∀ I J, I ⊆ J → A p I → A p J) :
    ∃ B : ι → CoveringGroupBornology (ZInvPSet P), ∀ I : Finset ι, I.Nonempty →
      subgroupClosure (meet B I) = (primeBorn P (absorbed P A I) hP).toGroupBornologyIdeal := by
  classical
  by_cases h : P.Nonempty
  · let Q := ↥P × Finset ι
    have inst : Nonempty Q := ⟨⟨h.choose,h.choose_spec⟩,∅⟩
    let e := Fintype.equivFin Q
    let tag (t : ℕ) := Function.invFun (fun q => (e q).val) (Nat.unpair (t-1)).1
    have back (q : Q) (n : ℕ) : tag (Nat.pair (e q).val n + 1) = q := by
      unfold tag
      rw [Nat.add_sub_cancel,Nat.unpair_pair]
      exact Function.leftInverse_invFun (Fin.val_injective.comp e.injective) q
    let b := fun t => (tag t).1
    let a := term hP b
    let D := fun i => {t : ℕ | 0 < t ∧ i ∈ (tag t).2 ∧ ¬ A (b t).val (tag t).2}
    let B := fun i => gen a (D i)
    refine ⟨B,fun I hi => ?_⟩
    let C := {t | ∀ i ∈ I, t ∈ D i}
    have eq : (meet B I).sets = (gen a C).sets :=
      finiteMeet _ (rapidTerm hP b) D (fun _ u => Nat.lt_irrefl _ u.1) I hi
    apply classify hP (iInterBorn (fun i : {i // i ∈ I} => B i.val)) _ (Finset.filter_subset _ _)
    · change (meet B I).sets ⊆ _
      rw [eq]
      apply (covBornGen_minimal _).2
      intro p hp hn
      refine ⟨0,?_⟩
      rintro _ ⟨t,ht,rfl⟩ hd
      change p^(0+1) ∣ (term hP b t).val.den at hd
      rw [pow_one,termDen] at hd
      have ep := (Nat.prime_dvd_prime_iff_eq (hP _ hp) (hP _ (b t).property)).mp
        ((hP _ hp).dvd_of_dvd_pow hd)
      obtain ⟨i,hi⟩ := hi
      apply hn
      refine Finset.mem_filter.mpr ⟨hp,fun hu => (ht i hi).2.2 ?_⟩
      exact up _ (b t).property I _ (fun j hj => (ht j hj).2.1) (ep ▸ hu)
    · intro p hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      refine ⟨a '' C,?_,fun n => ?_⟩
      · change a '' C ∈ (meet B I).sets
        rw [eq]
        exact (covBornGen_minimal _).1
      · let q : Q := (⟨p,hp⟩,I)
        let t := Nat.pair (e q).val n + 1
        have et : tag t = q := back q n
        have eb : (b t).val = p := congrArg (fun q : Q => q.1.val) et
        refine ⟨a t,⟨t,?_,rfl⟩,?_⟩
        · intro i hI
          change 0 < t ∧ i ∈ (tag t).2 ∧ ¬ A (b t).val (tag t).2
          rw [et,eb]
          exact ⟨Nat.succ_pos _,hI,hn⟩
        · unfold a
          rw [termDen,eb]
          exact pow_dvd_pow p (Nat.succ_le_succ (Nat.right_le_pair _ _))
  · refine ⟨fun _ => topBorn _,fun I _ => ?_⟩
    ext S
    exact iff_of_true ⟨S,fun _ => Set.mem_univ _,AddSubgroup.subset_closure⟩
      (fun p hp => False.elim (h ⟨p,hp⟩))

theorem product (hP : ∀ p ∈ P, p.Prime) (A : ℕ → Finset ι → Prop)
    (up : ∀ p ∈ P, ∀ I J, I ⊆ J → A p I → A p J) :
    ∃ B : ι → CoveringGroupBornology (ZInvPSet P), ∀ I : Finset ι, I.Nonempty →
    Nonempty (BQEnd (ZInvPSet P) (subgroupClosure (meet B I)) ≃+*
      ∀ q : {p // p ∈ P ∧ p ∉ absorbed P A I}, @Padic q.val ⟨hP q.val q.property.1⟩) := by
  obtain ⟨B,h⟩ := simultaneous hP A up
  refine ⟨B,fun I hi => ?_⟩
  rw [h I hi]
  exact bqEnd_ZInvPSet_ringEquiv_prod _ _ _
end Emergence.Blocks
