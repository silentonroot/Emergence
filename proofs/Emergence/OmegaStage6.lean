module

public import Emergence.OmegaStage5StructuralInformation

@[expose] public section

open Emergence.OmegaStage4Generative Emergence.OmegaStage5StructuralInformation

namespace Emergence.OmegaStage6

variable {G : Type*} [AddCommGroup G] {ι : Type*}

def meet (B : ι → CoveringGroupBornology G) (I : Finset ι) : GroupBornologyIdeal G :=
  (iInterBorn (fun i : {i // i ∈ I} => B i.val)).toGroupBornologyIdeal

def survives (B : ι → CoveringGroupBornology G) (I : Finset ι) : Prop :=
  ¬ Subsingleton (BQEnd G (subgroupClosure (meet B I)))

theorem survives_mono (B : ι → CoveringGroupBornology G) {I J : Finset ι}
    (h : I ⊆ J) (hi : survives B I) : survives B J := by
  intro hj
  obtain ⟨A, hA, hU⟩ := (BQEnd.bqEnd_subsingleton_iff _).mp hj
  exact hi ((BQEnd.bqEnd_subsingleton_iff _).mpr
    ⟨A, fun i => hA ⟨i.val, h i.property⟩, hU⟩)

theorem empty_fails (B : ι → CoveringGroupBornology G) : ¬ survives B ∅ := by
  intro h
  exact h ((BQEnd.bqEnd_subsingleton_iff _).mpr
    ((subgroupInterior_le_self_le_closure (meet B ∅)).2.1
      (fun i => False.elim (Finset.notMem_empty _ i.property))))

/-- Each factor is assigned to all participants outside its forbidden set. -/
def regroup {n : ℕ} (T : Fin n → CoveringGroupBornology G) (U : Fin n → Finset ι)
    (i : ι) : CoveringGroupBornology G :=
  iInterBorn (fun j : {j // i ∉ U j} => T j.val)

theorem regroup_meet {n : ℕ} (T : Fin n → CoveringGroupBornology G)
    (U : Fin n → Finset ι) (I : Finset ι) (J : Finset (Fin n))
    (hj : ∀ j, j ∈ J ↔ ¬ I ⊆ U j) :
    meet (regroup T U) I = meet T J := by
  ext S
  constructor
  · intro h j
    by_contra hn
    apply (hj j.val).mp j.property
    intro i hi
    by_contra hu
    exact hn (h ⟨i, hi⟩ ⟨j.val, hu⟩)
  · intro h i j
    exact h ⟨j.val, (hj j.val).mpr (fun hs => j.property (hs i.property))⟩

theorem realize_clauses (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    (U : Fin n → Finset ι) :
    ∃ B : ι → CoveringGroupBornology (ZInvP p), ∀ I : Finset ι,
      ((∀ j, ¬ I ⊆ U j) →
        Nonempty (BQEnd (ZInvP p) (subgroupClosure (meet B I)) ≃+* ℚ_[p])) ∧
      ((∃ j, I ⊆ U j) → Subsingleton (BQEnd (ZInvP p) (subgroupClosure (meet B I)))) := by
  classical
  obtain ⟨T, hp, _, _, hf⟩ := multiway_joint_information_threshold p n hn
  refine ⟨regroup T U, fun I => ?_⟩
  let J := Finset.univ.filter (fun j => ¬ I ⊆ U j)
  have hj : ∀ j, j ∈ J ↔ ¬ I ⊆ U j :=
    fun j => ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
  rw [regroup_meet T U I J hj]
  constructor
  · intro h
    have he : meet T J = (iInterBorn T).toGroupBornologyIdeal := by
      ext S
      exact ⟨fun hs j => hs ⟨j, (hj j).mpr (h j)⟩, fun hs j => hs j.val⟩
    rw [he]
    exact hf
  · rintro ⟨j, h⟩
    have hne : J ≠ Finset.univ := fun e =>
      (hj j).mp (e.symm ▸ Finset.mem_univ j) h
    unfold meet
    rw [hp J hne]
    exact (BQEnd.bqEnd_subsingleton_iff _).mpr trivial

/-- Redundant clauses permit uniform treatment of both constant patterns. -/
theorem universal_survival (p : ℕ) [Fact p.Prime] (r : ℕ) (A : Finset (Fin r) → Prop)
    (up : ∀ {I J}, I ⊆ J → A I → A J) :
    ∃ B : Fin r → CoveringGroupBornology (ZInvP p), ∀ I : Finset (Fin r), I.Nonempty →
      (A I → Nonempty (BQEnd (ZInvP p) (subgroupClosure (meet B I)) ≃+* ℚ_[p])) ∧
      (¬ A I → Subsingleton (BQEnd (ZInvP p) (subgroupClosure (meet B I)))) := by
  classical
  let X := Finset (Fin r) × Bool
  let e := Fintype.equivFin X
  have hn : 2 ≤ Fintype.card X := by
    have hi : Function.Injective (fun b : Bool => ((∅ : Finset (Fin r)), b)) :=
      fun _ _ h => congrArg Prod.snd h
    exact Fintype.card_bool ▸ Fintype.card_le_of_injective _ hi
  let U := fun j => if A (e.symm j).1 then ∅ else (e.symm j).1
  obtain ⟨B, hb⟩ := realize_clauses p hn U
  refine ⟨B, fun I hI => ⟨fun ha => (hb I).1 ?_, fun ha => (hb I).2 ?_⟩⟩
  · intro j h
    unfold U at h
    split at h
    · exact hI.ne_empty (Finset.eq_empty_of_forall_notMem fun _ hx => Finset.notMem_empty _ (h hx))
    · exact ‹¬ A (e.symm j).1› (up h ha)
  · refine ⟨e (I, false), ?_⟩
    unfold U
    rw [e.symm_apply_apply, ite_eq_right ha]

/-- A bounded correction into the zero homomorphism suffices for bounded images. -/
theorem bounded_mod (B : GroupBornologyIdeal G) (f : BQMap G B)
    (h : Set.range f.toFun ∈ B.sets) : IsExactifiableModBounded B f := by
  refine ⟨⊥, bot_subgroup_mem B, 0, _, h, fun x => ⟨f.toFun x, ⟨x, rfl⟩, ?_⟩⟩
  rw [sub_self]
  rfl

theorem strict_of_sat (B : GroupBornologyIdeal G) (hs : subgroupClosure B = B)
    (f : BQMap G B) : IsStrictlyExactifiable B f := by
  obtain ⟨D, hd, hf⟩ := f.defect_bounded
  apply (exactifiable_iff_defect_subgroup_bounded B f).mpr
  apply closure_mem_of_sat hs
  apply B.subset_mem _ hd
  rintro _ ⟨x, y, rfl⟩
  exact hf x y

/-- Probe a bounded A by the identity on A extended by zero.
A translate outside A and A-A exposes every element of A as a negative defect. -/
theorem sat_iff_bounded_strict (B : GroupBornologyIdeal G) :
    subgroupClosure B = B ↔
      ∀ f : BQMap G B, Set.range f.toFun ∈ B.sets → IsStrictlyExactifiable B f := by
  classical
  refine ⟨fun hs f _ => strict_of_sat B hs f, fun ht => ?_⟩
  ext S
  refine ⟨?_, fun h => (subgroupInterior_le_self_le_closure B).2.1 h⟩
  rintro ⟨A, ha, hS⟩
  let D := (fun t : G × G => t.1 - t.2) '' (A ×ˢ A)
  have hd : D ∈ B.sets := B.sub_mem ha ha
  by_cases hall : ∀ y, y ∈ A ∪ D
  · exact B.subset_mem (fun x _ => hall x) (B.union_mem ha hd)
  obtain ⟨y, hy⟩ := not_forall.mp hall
  let g : G → G := fun x => if x ∈ A then x else 0
  have hg : Set.range g ∈ B.sets := by
    apply B.subset_mem _ (B.union_mem ha B.zero_mem)
    rintro _ ⟨x, rfl⟩
    unfold g
    split
    · exact Or.inl ‹x ∈ A›
    · exact Or.inr rfl
  let f : BQMap G B := {
    toFun := g
    bornologous := fun _ => B.subset_mem (Set.image_subset_range _ _) hg
    defect_bounded := ⟨_, B.sub_mem (B.sub_mem hg hg) hg, fun a b =>
      ⟨(g (a+b) - g a, g b), ⟨⟨(g (a+b), g a), ⟨⟨a+b, rfl⟩, ⟨a, rfl⟩⟩, rfl⟩,
        ⟨b, rfl⟩⟩, rfl⟩⟩ }
  obtain ⟨K, hk, φ, hφ⟩ := ht f hg
  apply B.subset_mem (hS.trans ((AddSubgroup.closure_le (K := K)).mpr ?_)) hk
  intro x hx
  have hx' : f.toFun x = x := ite_eq_left hx
  have hy' : f.toFun y = 0 := ite_eq_right (fun h => hy (Or.inl h))
  have hxy : f.toFun (x+y) = 0 := ite_eq_right (fun h => hy (Or.inr
    ⟨(x+y, x), ⟨h, hx⟩, add_sub_cancel_left x y⟩))
  have he := hφ (x+y)
  rw [map_add, ← hφ x, ← hφ y, hx', hy', hxy] at he
  change (0 : G ⧸ K) = QuotientAddGroup.mk x + 0 at he
  rw [add_zero] at he
  exact (QuotientAddGroup.eq_zero_iff x).mp he.symm

theorem strict_separation (B : GroupBornologyIdeal G) (h : subgroupClosure B ≠ B) :
    ∃ f : BQMap G B, Set.range f.toFun ∈ B.sets ∧
      IsExactifiableModBounded B f ∧ ¬ IsStrictlyExactifiable B f := by
  obtain ⟨f, hf⟩ := not_forall.mp (mt (sat_iff_bounded_strict B).mpr h)
  obtain ⟨hr, hn⟩ := not_imp.mp hf
  exact ⟨f, hr, bounded_mod B f hr, hn⟩


section Infinite
abbrev Free := ℕ →₀ ℤ
def modulus (i : ℕ) := (i+1)*2+1

/-- Beyond a common cutoff every coordinate must admit a short residue representative. -/
def residueBorn (n : ℕ) : CoveringGroupBornology Free where
  sets := {S | ∃ k : ℕ, ∀ i ≥ k, ∀ x ∈ S, ∃ a : ℤ, a.natAbs ≤ k ∧
    (modulus i : ℤ) ∣ x i - (2 : ℤ)^n * a}
  zero_mem := ⟨0, fun _ _ x hx => ⟨0, le_rfl, by
    rw [Set.mem_singleton_iff.mp hx, Finsupp.zero_apply, mul_zero, sub_zero]
    exact dvd_zero _⟩⟩
  subset_mem h := fun ⟨k,hk⟩ => ⟨k, fun i hi x hx => hk i hi x (h hx)⟩
  union_mem := by
    rintro A C ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, fun i hi x hx => ?_⟩
    rcases hx with h|h
    · obtain ⟨a,ha,hd⟩ := hk i ((Nat.le_add_right k l).trans hi) x h
      exact ⟨a,ha.trans (Nat.le_add_right k l),hd⟩
    · obtain ⟨a,ha,hd⟩ := hl i ((Nat.le_add_left l k).trans hi) x h
      exact ⟨a,ha.trans (Nat.le_add_left l k),hd⟩
  neg_mem := by
    rintro A ⟨k,hk⟩
    refine ⟨k, fun i hi _ ⟨x,hx,e⟩ => ?_⟩
    obtain ⟨a,ha,hd⟩ := hk i hi x hx
    refine ⟨-a, (Int.natAbs_neg a).trans_le ha, ?_⟩
    rw [← e, Finsupp.neg_apply, mul_neg, neg_sub_neg, ← neg_sub]
    exact dvd_neg.mpr hd
  add_mem := by
    rintro A C ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨k+l, fun i hi _ ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩ => ?_⟩
    obtain ⟨a,ha,hd⟩ := hk i ((Nat.le_add_right k l).trans hi) x hx
    obtain ⟨b,hb,he⟩ := hl i ((Nat.le_add_left l k).trans hi) y hy
    refine ⟨a+b,(Int.natAbs_add_le a b).trans (Nat.add_le_add ha hb), ?_⟩
    rw [← e]
    change _ ∣ (x+y) i - _
    rw [Finsupp.add_apply, mul_add, add_sub_add_comm]
    exact dvd_add hd he
  singleton_mem x := by
    refine ⟨x.support.sup id + 1, fun i hi y hy => ⟨0, Nat.zero_le _, ?_⟩⟩
    have hn : i ∉ x.support := fun h => Nat.not_le_of_gt hi (Finset.le_sup (f := id) h)
    rw [Set.mem_singleton_iff.mp hy, Finsupp.notMem_support_iff.mp hn, mul_zero, sub_zero]
    exact dvd_zero _

noncomputable def generators (n : ℕ) : Set Free :=
  Set.range (fun i : ℕ => Finsupp.single i ((2 : ℤ)^n)) ∪
  Set.range (fun i : ℕ => Finsupp.single i (modulus i : ℤ))

theorem generators_mem {n j : ℕ} (h : j ≤ n) : generators n ∈ (residueBorn j).sets := by
  refine ⟨2^(n-j), fun i _ x hx => ?_⟩
  rcases hx with ⟨k,rfl⟩|⟨k,rfl⟩
  · by_cases he : k = i
    · subst k
      refine ⟨2^(n-j), by rw [Int.natAbs_pow]; exact le_rfl, ?_⟩
      rw [Finsupp.single_eq_same, ← pow_add, Nat.add_sub_of_le h, sub_self]
      exact dvd_zero _
    · refine ⟨0,Nat.zero_le _,?_⟩
      rw [Finsupp.single_eq_of_ne (Ne.symm he), mul_zero, sub_zero]
      exact dvd_zero _
  · refine ⟨0,Nat.zero_le _,?_⟩
    rw [mul_zero, sub_zero]
    by_cases he : k = i
    · subst k
      rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm he)]
      exact dvd_zero _

theorem generators_span (n : ℕ) (x : Free) : x ∈ AddSubgroup.closure (generators n) := by
  let H := AddSubgroup.closure (generators n)
  have unit : ∀ i, Finsupp.single i (1 : ℤ) ∈ H := by
    intro i
    have ha : Finsupp.single i ((2 : ℤ)^n) ∈ H :=
      AddSubgroup.subset_closure (Or.inl ⟨i,rfl⟩)
    have hb : Finsupp.single i (modulus i : ℤ) ∈ H :=
      AddSubgroup.subset_closure (Or.inr ⟨i,rfl⟩)
    have hc : Nat.Coprime (2^n) (modulus i) :=
      Nat.Coprime.pow_left n ((Nat.coprime_mul_right_add_right 2 1 (i+1)).mpr
        (Nat.coprime_one_right _))
    have e := Nat.gcd_eq_gcd_ab (2^n) (modulus i)
    rw [hc.gcd_eq_one, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_comm (modulus i : ℤ)] at e
    rw [e, Finsupp.single_add, ← smul_eq_mul, ← smul_eq_mul,
      ← Finsupp.smul_single, ← Finsupp.smul_single]
    exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)
  induction x using Finsupp.induction with
  | zero => exact H.zero_mem
  | single_add i b f _ _ ih =>
    apply H.add_mem _ ih
    have h := H.zsmul_mem (unit i) b
    rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h
    exact h

theorem finite_vanish (I : Finset ℕ) : ¬ survives residueBorn I := by
  intro h
  apply h
  apply (BQEnd.bqEnd_subsingleton_iff _).mpr
  exact ⟨generators (I.sup id), fun j => generators_mem (Finset.le_sup (f := id) j.property),
    fun x _ => generators_span _ x⟩

theorem infinite_survival :
    ¬ Subsingleton (BQEnd Free (subgroupClosure (iInterBorn residueBorn).toGroupBornologyIdeal)) := by
  intro h
  obtain ⟨A,ha,hu⟩ := (BQEnd.bqEnd_subsingleton_iff _).mp h
  obtain ⟨k,hk⟩ := ha 0
  obtain ⟨l,hl⟩ := ha k
  let i := k + 2^k*l + l
  have hik : k ≤ i := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hil : l ≤ i := Nat.le_add_left _ _
  have him : i < modulus i := Nat.lt_succ_of_le
    ((Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ (by exact Nat.succ_pos 1)))
  let H : AddSubgroup Free := {
    carrier := {x | (modulus i : ℤ) ∣ x i}
    zero_mem' := dvd_zero _
    add_mem' := fun hx hy => dvd_add hx hy
    neg_mem' := fun hx => dvd_neg.mpr hx }
  have hs : A ⊆ (H : Set Free) := by
    intro x hx
    obtain ⟨a,ha',da⟩ := hk i hik x hx
    obtain ⟨b,hb,db⟩ := hl i hil x hx
    rw [pow_zero, one_mul] at da
    have d := dvd_sub db da
    rw [sub_sub_sub_cancel_left] at d
    have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
      apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.add_le_add ha' (Nat.mul_le_mul_left (2^k) hb)).trans_lt
        ((Nat.le_add_right _ l).trans_lt him))
    have dz : (2 : ℤ)^k ∣ a := ⟨b, sub_eq_zero.mp e⟩
    have az := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dz (by
      rw [Int.natAbs_pow]; exact ha'.trans_lt Nat.lt_two_pow_self)
    rw [az,sub_zero] at da
    exact da
  have ht := (AddSubgroup.closure_le (K := H)).mpr hs
    (hu (Set.mem_univ (Finsupp.single i (1 : ℤ))))
  change (modulus i : ℤ) ∣ Finsupp.single i (1 : ℤ) i at ht
  rw [Finsupp.single_eq_same] at ht
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ht (by
    rw [Int.natAbs_natCast]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left 2 (Nat.succ_pos i) |>.trans' (Nat.le_succ 1)))
  exact one_ne_zero he

end Infinite

theorem mandatory_clause {τ : Type*} (U : τ → Finset ι) (A : Finset ι → Prop)
    (h : ∀ I, A I ↔ ∀ j, ¬ I ⊆ U j) (M : Finset ι) (hm : ¬ A M)
    (maximal : ∀ I, M ⊆ I → ¬ A I → I = M) : M ∈ Set.range U := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt (h M).mpr hm)
  exact ⟨j, maximal _ (not_not.mp hj) (fun hu => (h _).mp hu j (Finset.Subset.refl _))⟩

theorem sat_iff_all_strict (B : GroupBornologyIdeal G) :
    subgroupClosure B = B ↔ ∀ f : BQMap G B, IsStrictlyExactifiable B f :=
  ⟨strict_of_sat B, fun h => (sat_iff_bounded_strict B).mpr (fun f _ => h f)⟩

end Emergence.OmegaStage6
