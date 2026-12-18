module
public import Emergence.OmegaStage6
import all Emergence.OmegaStage5StructuralInformation
@[expose] public section
namespace Emergence.Blocks
open OmegaStage4Generative OmegaStage5StructuralInformation
variable {G : Type*} [AddCommGroup G] {a : ℕ → G} {C D : Set ℕ}
abbrev gen (a : ℕ → G) (C : Set ℕ) := covBornGen (a '' C)
def Rapid (a : ℕ → G) := ∃ (v : G →+ ℝ) (p : ℕ), 2 ≤ p ∧
  (∀ t ≥ 1, (p : ℝ)^(t^2) < v (a t)) ∧ (∀ t ≥ 1, v (a t) ≤ (p : ℝ)^(t^2)+1)

private theorem small (v : G →+ ℝ) {F : Set G} (hf : F.Finite) :
    ∃ n : ℕ, ∀ f ∈ F, |v f| ≤ (n : ℝ) := by
  obtain ⟨r,h⟩ := (hf.image (fun f => |v f|)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge r
  exact ⟨n,fun f hF => (h (Set.mem_image_of_mem _ hF)).trans hn⟩

theorem disjoint (ha : Rapid a) (hc : 0 ∉ C) (hd : 0 ∉ D) (h : Disjoint C D)
    {S : Set G} (hC : S ∈ (gen a C).sets) (hD : S ∈ (gen a D).sets) : S.Finite := by
  classical
  obtain ⟨v,p,hp,lo,hi⟩ := ha
  obtain ⟨k,F,hF,hS⟩ := hC
  obtain ⟨l,H,hH,hT⟩ := hD
  obtain ⟨m,hm⟩ := small v hF
  obtain ⟨n,hn⟩ := small v hH
  let N := 2*(k+l)+(n+m)+2
  let Box : Set (Fin N → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-(k : ℤ)) (k : ℤ))
  have hf : Box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  let eval : G × (Fin N → ℤ) → G := fun q => q.1 + ∑ t : Fin N, q.2 t • a t.val
  refine ((hF.prod hf).image eval).subset fun x hx => ?_
  obtain ⟨⟨f,u⟩,⟨hFf,hu⟩,e⟩ := hS hx
  obtain ⟨⟨g,w⟩,⟨hHg,hw⟩,e'⟩ := hT hx
  obtain ⟨c,sc,bc,rfl⟩ := mem_minkowskiPow_symGen_iff a C k hu
  obtain ⟨b,sb,bb,rfl⟩ := mem_minkowskiPow_symGen_iff a D l hw
  let U := c.support ∪ b.support
  have sub : (c-b).support ⊆ U := Finsupp.support_sub
  have size : ∑ t ∈ (c-b).support, ((c-b) t).natAbs ≤ k+l := by
    have bound : ∑ t ∈ (c-b).support, ((c-b) t).natAbs ≤
        ∑ t ∈ U, ((c t).natAbs + (b t).natAbs) := by
      apply (Finset.sum_le_sum_of_subset sub).trans
      exact Finset.sum_le_sum fun t _ => by
        simpa [sub_eq_add_neg] using
          Int.natAbs_add_le (c t) (-(b t))
    rw [Finset.sum_add_distrib,
      ← Finset.sum_subset Finset.subset_union_left (fun t _ hns => by simp [Finsupp.notMem_support_iff.mp hns]),
      ← Finset.sum_subset Finset.subset_union_right (fun t _ hns => by simp [Finsupp.notMem_support_iff.mp hns])] at bound
    exact bound.trans (Nat.add_le_add bc bb)
  have eq : ∑ t ∈ (c-b).support, ((c-b) t : ℝ) * v (a t) = v g - v f := by
    rw [Finset.sum_subset sub (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht])]
    simp only [Finsupp.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
    rw [← Finset.sum_subset Finset.subset_union_left (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht]),
        ← Finset.sum_subset Finset.subset_union_right (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht])]
    have he := congrArg v (e.trans e'.symm)
    simp only [map_add,map_sum,map_zsmul,zsmul_eq_mul] at he
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (v f),he,add_comm])
  have bd : |∑ t ∈ (c-b).support, ((c-b) t : ℝ) * v (a t)| ≤ ((n+m : ℕ) : ℝ) := by
    rw [eq,Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hn g hHg) (hm f hFf))
  have zero : (c-b) 0 = 0 := by
    rw [Finsupp.sub_apply,Finsupp.notMem_support_iff.mp (fun hh => hc (sc 0 hh)),
      Finsupp.notMem_support_iff.mp (fun hh => hd (sb 0 hh)),sub_zero]
  have cut := rapidGrowth_coeff_zero_of_ge p hp (fun t => v (a t)) lo hi (k+l) (n+m) (c-b) zero size bd
  refine ⟨(f,fun t : Fin N => c t.val),⟨hFf,fun t _ => ?_⟩,?_⟩
  · have hle : (c t.val).natAbs ≤ k := by
      by_cases ht : t.val ∈ c.support
      · exact (Finset.single_le_sum (f := fun s => (c s).natAbs) (fun _ _ => Nat.zero_le _) ht).trans bc
      · rw [Finsupp.notMem_support_iff.mp ht]; exact Nat.zero_le _
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · have subN : c.support ⊆ Finset.range N := by
      intro t ht
      apply Finset.mem_range.mpr
      by_contra! hle
      have hb := Finsupp.notMem_support_iff.mp (show t ∉ b.support from
        fun hh => Set.disjoint_left.mp h (sc t ht) (sb t hh))
      have hz := cut t hle
      rw [Finsupp.sub_apply,hb,sub_zero] at hz
      exact Finsupp.mem_support_iff.mp ht hz
    dsimp only [eval]
    rw [← e]
    change _ = f + ∑ t ∈ c.support, c t • a t
    rw [Finset.sum_subset subN (fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht]),
        ← Fin.sum_univ_eq_sum_range]

theorem mono (a : ℕ → G) (h : C ⊆ D) : (gen a C).sets ⊆ (gen a D).sets :=
  (covBornGen_minimal _).2 _ ((gen a D).subset_mem (Set.image_mono h) (covBornGen_minimal _).1)

private theorem splitWord (k : ℕ) {u : G} (hu : u ∈ minkowskiPow (symGen G (a '' C)) k) :
    ∃ v ∈ minkowskiPow (symGen G (a '' (C ∩ D))) k,
    ∃ w ∈ minkowskiPow (symGen G (a '' (C \ D))) k, v+w = u := by
  induction k generalizing u with
  | zero => exact ⟨0,rfl,0,rfl,(zero_add _).trans (Set.mem_singleton_iff.mp hu).symm⟩
  | succ k ih =>
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := hu
    obtain ⟨v,hv,w,hw,rfl⟩ := ih hx
    have choice : y ∈ symGen G (a '' (C ∩ D)) ∨ y ∈ symGen G (a '' (C \ D)) := by
      rcases hy with (⟨t,ht,rfl⟩ | ⟨_,⟨t,ht,rfl⟩,rfl⟩) | hz
      · by_cases h : t ∈ D
        · exact Or.inl (Or.inl (Or.inl ⟨t,⟨ht,h⟩,rfl⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨t,⟨ht,h⟩,rfl⟩))
      · by_cases h : t ∈ D
        · exact Or.inl (Or.inl (Or.inr ⟨_,⟨t,⟨ht,h⟩,rfl⟩,rfl⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨_,⟨t,⟨ht,h⟩,rfl⟩,rfl⟩))
      · exact Or.inl (Or.inr hz)
    rcases choice with h|h
    · exact ⟨v+y,⟨(v,y),⟨hv,h⟩,rfl⟩,w,minkowskiPow_mono (Or.inr rfl) (Nat.le_succ k) hw,
        add_right_comm v y w⟩
    · exact ⟨v,minkowskiPow_mono (Or.inr rfl) (Nat.le_succ k) hv,w+y,⟨(w,y),⟨hw,h⟩,rfl⟩,
        (add_assoc v w y).symm⟩

private theorem power (a : ℕ → G) (C : Set ℕ) (k : ℕ) :
    minkowskiPow (symGen G (a '' C)) k ∈ (gen a C).sets := by
  have h := (covBornGen_minimal (a '' C)).1
  induction k with
  | zero => exact (gen a C).zero_mem
  | succ _ ih => exact (gen a C).add_mem ih ((gen a C).union_mem
      ((gen a C).union_mem h ((gen a C).neg_mem h)) (gen a C).zero_mem)

theorem binary (ha : Rapid a) (hc : 0 ∉ C) (hd : 0 ∉ D) :
    (gen a C).sets ∩ (gen a D).sets = (gen a (C ∩ D)).sets := by
  ext S
  constructor
  · rintro ⟨⟨k,F,hF,hs⟩,hD⟩
    let B := gen a (C ∩ D)
    let U := (fun p : G × G => p.1+p.2) '' (F ×ˢ minkowskiPow (symGen G (a '' (C ∩ D))) k)
    have hu : U ∈ B.sets := B.add_mem (B.finite_mem hF) (power _ _ _)
    let V := minkowskiPow (symGen G (a '' (C \ D))) k ∩
      (fun p : G × G => p.1-p.2) '' (S ×ˢ U)
    have hv : V.Finite := disjoint (C := C \ D) (D := D) ha (fun h => hc h.1) hd
      (Set.disjoint_left.mpr fun _ h => h.2)
      ((gen a _).subset_mem Set.inter_subset_left (power _ _ _))
      ((gen a D).subset_mem Set.inter_subset_right ((gen a D).sub_mem hD (mono a Set.inter_subset_right hu)))
    refine B.subset_mem ?_ (B.add_mem hu (B.finite_mem hv))
    intro x hx
    obtain ⟨⟨f,u⟩,⟨hf,h⟩,e⟩ := hs hx
    obtain ⟨v,hv,w,hw,rfl⟩ := splitWord (D := D) k h
    have he : f+v+w=x := (add_assoc _ _ _).trans e
    have hm : f+v ∈ U := ⟨(f,v),⟨hf,hv⟩,rfl⟩
    exact ⟨(f+v,w),⟨hm,hw,⟨(x,f+v),⟨hx,hm⟩,by change x-(f+v)=w; rw [← he,add_sub_cancel_left]⟩⟩,he⟩
  · exact fun h => ⟨mono a Set.inter_subset_left h,mono a Set.inter_subset_right h⟩

def idx (K : Finset ℕ) := {t : ℕ | 0 < t ∧ (Nat.unpair (t-1)).1 ∈ K}
theorem inc (a : ℕ → G) {K H : Finset ℕ} (h : K ⊆ H) :
    (gen a (idx K)).sets ⊆ (gen a (idx H)).sets := mono a fun _ ht => ⟨ht.1,h ht.2⟩

def joinB (a : ℕ → G) (J : Set ℕ) : CoveringGroupBornology G where
  sets := {S | ∃ K : Finset ℕ, ↑K ⊆ J ∧ S ∈ (gen a (idx K)).sets}
  zero_mem := ⟨∅,by simp,(gen a (idx ∅)).zero_mem⟩
  singleton_mem x := ⟨∅,by simp,(gen a (idx ∅)).singleton_mem x⟩
  subset_mem h := fun ⟨K,hK,u⟩ => ⟨K,hK,(gen a _).subset_mem h u⟩
  neg_mem := fun ⟨K,hK,u⟩ => ⟨K,hK,(gen a _).neg_mem u⟩
  union_mem := fun ⟨K,hK,u⟩ ⟨H,hH,v⟩ => ⟨K ∪ H,by rw [Finset.coe_union]; exact Set.union_subset hK hH,
    (gen a _).union_mem (inc a Finset.subset_union_left u) (inc a Finset.subset_union_right v)⟩
  add_mem := fun ⟨K,hK,u⟩ ⟨H,hH,v⟩ => ⟨K ∪ H,by rw [Finset.coe_union]; exact Set.union_subset hK hH,
    (gen a _).add_mem (inc a Finset.subset_union_left u) (inc a Finset.subset_union_right v)⟩

theorem meetJoin (ha : Rapid a) {I : Type*} [Nonempty I] (J : I → Set ℕ) :
    (iInterBorn (fun i => joinB a (J i))).sets = (joinB a (⋂ i, J i)).sets := by
  classical
  ext S
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨K,_,u⟩ := h i
    suffices ∀ L : Finset ℕ, S ∈ (gen a (idx L)).sets → S ∈ (joinB a (⋂ i, J i)).sets from this K u
    intro L
    induction L using Finset.strongInductionOn with
    | _ L ih =>
      intro v
      by_cases ok : (L : Set ℕ) ⊆ ⋂ i, J i
      · exact ⟨L,ok,v⟩
      obtain ⟨j,hj,hn⟩ := Set.not_subset.mp ok
      rw [Set.mem_iInter] at hn
      obtain ⟨t,ht⟩ := not_forall.mp hn
      obtain ⟨H,hH,w⟩ := h t
      have both : S ∈ (gen a (idx L ∩ idx H)).sets := by
        rw [← binary (C := idx L) (D := idx H) ha (fun e => Nat.lt_irrefl _ e.1) (fun e => Nat.lt_irrefl _ e.1)]
        exact ⟨v,w⟩
      apply ih _ (Finset.erase_ssubset hj)
      refine mono a ?_ both
      intro n hn
      exact ⟨hn.1.1,Finset.mem_erase.mpr ⟨fun e => ht (e ▸ hH hn.2.2),hn.1.2⟩⟩
  · rintro ⟨K,hK,u⟩ i
    exact ⟨K,hK.trans (Set.iInter_subset _ i),u⟩

noncomputable def seq (p t : ℕ) : ZInvP p :=
  zInvPInt p (2 ^ (t^2)) + zInvPMk p 1 (Nat.unpair (t-1)).2

theorem growth (p : ℕ) [hp : Fact p.Prime] : Rapid (seq p) := by
  let v : ZInvP p →+ ℝ := { toFun := fun x => (x.val : ℝ)
                            map_zero' := by change ((0 : ℚ) : ℝ) = 0; exact Rat.cast_zero
                            map_add' := fun x y => Rat.cast_add x.val y.val }
  have e (t) : v (seq p t) = 2^(t^2) + 1/(p : ℝ)^(Nat.unpair (t-1)).2 := by
    simp [v,seq,zInvPInt,zInvPMk]
  refine ⟨v,2,le_rfl,?_,?_⟩
  · intro t _
    rw [e,Nat.cast_ofNat]
    exact lt_add_of_pos_right _ (div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr hp.out.pos) _))
  · intro t _
    rw [e,Nat.cast_ofNat]
    have h : (1 : ℝ) ≤ (p : ℝ)^(Nat.unpair (t-1)).2 :=
      one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
    exact add_le_add_right (div_le_one_of_le₀ h (zero_le_one.trans h)) _

noncomputable def omission (p i : ℕ) := joinB (seq p) {j | j ≠ i}

theorem proper (p : ℕ) (I : Set ℕ) (hi : I ≠ Set.univ) :
    subgroupClosure (iInterBorn (fun i : I => omission p i)).toGroupBornologyIdeal =
      (topBorn (ZInvP p)).toGroupBornologyIdeal := by
  obtain ⟨j,hj⟩ : ∃ j, j ∉ I := not_forall.mp (fun h => hi (Set.eq_univ_of_forall h))
  let A := seq p '' idx {j}
  let B := iInterBorn (fun i : I => omission p i)
  have ha : A ∈ B.sets := by
    intro i
    refine ⟨{j},?_,(covBornGen_minimal _).1⟩
    intro x hx
    have e := Finset.mem_singleton.mp hx
    exact fun h => hj ((e.symm.trans h).symm ▸ i.property)
  ext S
  simp only [topBorn,Set.mem_univ,iff_true]
  refine ⟨A ∪ {zInvPInt p 1}, B.union_mem ha (B.singleton_mem _),fun x _ => ?_⟩
  rcases x with ⟨q,n,b,hq⟩
  let t := Nat.pair j n + 1
  have e : Nat.unpair (t-1) = (j,n) := Nat.unpair_pair j n
  have h : seq p t ∈ AddSubgroup.closure (A ∪ {zInvPInt p 1}) :=
    AddSubgroup.subset_closure (Or.inl ⟨t,⟨Nat.succ_pos _,by rw [e]; exact Finset.mem_singleton_self _⟩,rfl⟩)
  have one : zInvPInt p 1 ∈ AddSubgroup.closure (A ∪ {zInvPInt p 1}) :=
    AddSubgroup.subset_closure (Or.inr rfl)
  have inv : zInvPMk p 1 n = seq p t - ((2 : ℤ) ^ (t ^ 2)) • zInvPInt p 1 := by
    ext; simp [seq,e,zInvPInt,zInvPMk]
  have eq : (⟨q,⟨n,b,hq⟩⟩ : ZInvP p) = b • zInvPMk p 1 n := by
    ext; change q = (b • zInvPMk p 1 n).val; simp [zInvPMk,hq]; ring
  rw [eq,inv]
  exact zsmul_mem (sub_mem h (zsmul_mem one _)) b

theorem complete (p : ℕ) [Fact p.Prime] :
    (iInterBorn (omission p)).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal ∧
    Nonempty (BQEnd (ZInvP p) (subgroupClosure (iInterBorn (omission p)).toGroupBornologyIdeal) ≃+* ℚ_[p]) := by
  have e : (iInterBorn (omission p)).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal := by
    ext S
    constructor
    · intro h
      have hh := (meetJoin (growth p) (fun i : ℕ => {j | j ≠ i})) ▸
        (show S ∈ (iInterBorn (fun i : ℕ => joinB (seq p) {j | j ≠ i})).sets from h)
      obtain ⟨K,hK,u⟩ := hh
      apply (covBornGen_minimal _).2 (finBorn _) _ u
      apply Set.Finite.image
      apply Set.finite_empty.subset
      intro n hn
      exact False.elim (Set.mem_iInter.mp (hK hn.2) _ rfl)
    · exact (iInterBorn (omission p)).finite_mem
  refine ⟨e,?_⟩
  rw [e,(subgroupClosure_ZInvP_trinity p).2.2]
  exact bqEnd_ZInvP_padic_ringEquiv_Qp p
end Emergence.Blocks
