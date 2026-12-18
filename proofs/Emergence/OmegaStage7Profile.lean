module
public import Emergence.OmegaStage6
public import Emergence.F7JointExtension
@[expose] public section
namespace Emergence.Profile
open OmegaStage4Generative OmegaStage5StructuralInformation OmegaStage6
variable {W I : Type*}
def joint (P : I → W → Prop) := ∃ w, ∀ i, P i w
def deficit (P : I → W → Prop) := (∀ i, ∃ w, P i w) ∧ ¬ joint P

theorem compress {Q : Type*} [Fintype Q] (T : Finset I) (ht : T.Nonempty)
    (cost : I → Q → ℤ) :
    ∃ S ⊆ T, S.card ≤ Fintype.card Q ∧ ∀ score : Q → ℤ,
      (∀ i ∈ S, ∀ q, score q ≤ cost i q) ↔ ∀ i ∈ T, ∀ q, score q ≤ cost i q := by
  classical
  choose pick hp hm using fun q => T.exists_min_image (fun i => cost i q) ht
  refine ⟨Finset.univ.image pick, ?_, Finset.card_image_le.trans_eq Finset.card_univ, ?_⟩
  · intro i hi
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hi
    exact hp q
  · intro score
    constructor
    · intro h i hi q
      exact (h _ (Finset.mem_image_of_mem pick (Finset.mem_univ q)) q).trans (hm q i hi)
    · intro h i hi
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hi
      exact h _ (hp q)

variable {G : Type*} [AddCommGroup G]
abbrev Generator (A : Set G) := {D : Set G // A ⊆ (AddSubgroup.closure D : Set G)}
def accepts (B : I → CoveringGroupBornology G) (A : Set G) (i : I) (w : Generator A) :=
  w.val ∈ (B i).sets

theorem saturation (B : I → CoveringGroupBornology G) (A : Set G) :
    joint (accepts B A) ↔ A ∈ (subgroupClosure (iInterBorn B).toGroupBornologyIdeal).sets := by
  constructor
  · rintro ⟨⟨D,h⟩,u⟩
    exact ⟨D,u,h⟩
  · rintro ⟨D,u,h⟩
    exact ⟨⟨D,h⟩,u⟩

theorem loss (B : I → CoveringGroupBornology G) (A : Set G) :
    deficit (accepts B A) ↔
      (∀ i, A ∈ (subgroupClosure (B i).toGroupBornologyIdeal).sets) ∧
      A ∉ (subgroupClosure (iInterBorn B).toGroupBornologyIdeal).sets := by
  unfold deficit
  rw [saturation]
  apply and_congr_left
  intro _
  constructor
  · intro h i
    obtain ⟨⟨D,hD⟩,u⟩ := h i
    exact ⟨D,u,hD⟩
  · intro h i
    obtain ⟨D,u,hD⟩ := h i
    exact ⟨⟨D,hD⟩,u⟩

theorem countable :
    (∀ S : Finset ℕ, ∃ w : Generator (Set.univ : Set Free), ∀ i ∈ S,
      accepts residueBorn Set.univ i w) ∧ deficit (accepts residueBorn Set.univ) := by
  have finite (S : Finset ℕ) : ∃ w : Generator (Set.univ : Set Free), ∀ i ∈ S,
      accepts residueBorn Set.univ i w :=
    ⟨⟨generators (S.sup id),fun x _ => generators_span _ x⟩,
      fun _ hi => generators_mem (Finset.le_sup (f := id) hi)⟩
  refine ⟨finite,fun i => ?_,fun h => infinite_survival ((BQEnd.bqEnd_subsingleton_iff _).mpr
    ((saturation _ _).mp h))⟩
  obtain ⟨w,hw⟩ := finite {i}
  exact ⟨w,hw i (Finset.mem_singleton_self i)⟩

open F7 F7.Joint Weighted Counts
def patchTest : Option Bool → (X → Fin 24 → ℕ) → Prop
  | some s, v => agrees v ∧ ∃ C : Cert L R alpha beta (patch s) 1, C.value = v
  | none, v => l1 (v (word (target false))) (v (word (target true))) ≤
      distance alpha (word (target false)) (word (target true))

theorem native :
    (∃ v, ∀ s, patchTest (some s) v) ∧ deficit patchTest := by
  have both : ∀ s, patchTest (some s) val := by
    intro s
    obtain ⟨C,h⟩ := separate s
    have eq : ∀ x, patch s x → val x = C.value x := by
      rintro x (⟨i,hi,rfl⟩|rfl)
      · exact (val_word i).trans (h i hi).symm
      · exact (val_word _).trans (forced C h (fun _ u => Or.inl u) s (Or.inr rfl)).symm
    refine ⟨fun i _ => val_word i, ⟨val,C.pin_mem,?_,?_,?_⟩,rfl⟩
    · intro x hx j
      rw [eq x hx]
      exact C.bound x hx j
    · intro c j
      rw [eq _ (C.pin_mem c)]
      exact C.boundary c j
    · intro x hx y hy
      rw [eq x hx,eq y hy]
      exact C.contracts x hx y hy
  refine ⟨⟨val,both⟩,?_,?_⟩
  · rintro (_|s)
    · exact ⟨fun _ _ => 0,by unfold patchTest; simp only [l1,Nat.dist_self,Finset.sum_const_zero,Nat.zero_le]⟩
    · exact ⟨val,both s⟩
  · rintro ⟨v,h⟩
    have e (s) : v (word (target s)) = label (target s) := by
      obtain ⟨ha,C,rfl⟩ := h (some s)
      exact forced C ha (fun _ u => Or.inl u) s (Or.inr rfl)
    have bad := h none
    simp only [patchTest] at bad
    rw [e,e] at bad
    exact (by decide +kernel : ¬ l1 (label (target false)) (label (target true)) ≤
      distance alpha (word (target false)) (word (target true))) bad

theorem union_iff : joint patchTest ↔
    ∃ C : Cert L R alpha beta (fun x => patch false x ∨ patch true x) 1, agrees C.value :=
  iff_of_false native.2.2 two_word_obstruction.2

variable {d m : ℕ}
def signed (b : Fin d → Bool) (x : Fin d → ℕ) : ℤ :=
  ∑ j, if b j then (x j : ℤ) else -(x j : ℤ)

theorem signs (x y : Fin d → ℕ) (r : ℕ) :
    l1 x y ≤ r ↔ ∀ b, signed b x ≤ (r : ℤ) + signed b y := by
  constructor
  · intro h b
    apply sub_le_iff_le_add.mp
    refine le_trans ?_ (Int.ofNat_le.mpr h)
    unfold signed l1
    rw [← Finset.sum_sub_distrib, Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := Nat.dist_tri_left (x j) (y j)
    have h2 := Nat.dist_tri_left' (x j) (y j)
    split <;> omega
  · intro h
    let b : Fin d → Bool := fun j => decide (y j ≤ x j)
    have e : (l1 x y : ℤ) = signed b x - signed b y := by
      unfold signed l1
      rw [← Finset.sum_sub_distrib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : y j ≤ x j
      · rw [Nat.dist_eq_sub_of_le_right hj, Nat.cast_sub hj]
        simp only [b,decide_eq_true hj,ite_true]
      · rw [Nat.dist_eq_sub_of_le (le_of_not_ge hj), Nat.cast_sub (le_of_not_ge hj)]
        simp only [b,decide_eq_false hj,Bool.false_eq_true,ite_false]
        omega
    exact Int.ofNat_le.mp (e.trans_le (sub_le_iff_le_add.mpr (h b)))

def fiber (T : Finset I) (u : I → Fin d → ℕ) (r : I → Fin m → ℕ)
    (z : Fin m → Fin d → ℕ) := ∀ i ∈ T, ∀ a, l1 (z a) (u i) ≤ r i a

theorem preserve (T : Finset I) (ht : T.Nonempty) (u : I → Fin d → ℕ) (r : I → Fin m → ℕ) :
    ∃ S ⊆ T, S.card ≤ m * 2^d ∧ ∀ z, fiber S u r z ↔ fiber T u r z := by
  let cost (i : I) (q : Fin m × (Fin d → Bool)) := (r i q.1 : ℤ) + signed q.2 (u i)
  obtain ⟨S,hs,hc,h⟩ := compress T ht cost
  refine ⟨S,hs,by simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using hc,?_⟩
  intro z
  constructor
  · intro hz i hi a
    apply (signs _ _ _).mpr
    intro b
    exact (h (fun q => signed q.2 (z q.1))).mp
      (fun j hj q => (signs _ _ _).mp (hz j hj q.1) q.2) i hi (a,b)
  · exact fun hz i hi => hz i (hs hi)

theorem detection (P : I → W → Prop) (D : Finset W)
    (hd : ∀ w, ∃ v ∈ D, ∀ i, P i w → P i v) (hn : ¬ joint P) :
    ∃ S : Finset I, S.card ≤ D.card ∧ ¬ ∃ w, ∀ i ∈ S, P i w := by
  classical
  have fails (v : W) : ∃ i, ¬ P i v := not_forall.mp fun h => hn ⟨v,h⟩
  choose bad hb using fails
  refine ⟨D.image bad,Finset.card_image_le,?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨v,hv,ha⟩ := hd w
  exact hb v (ha _ (hw _ (Finset.mem_image_of_mem _ hv)))

theorem unbounded :
    ¬ ∃ D : Finset (Generator (Set.univ : Set Free)), ∀ w, ∃ v ∈ D, ∀ i,
      accepts residueBorn Set.univ i w → accepts residueBorn Set.univ i v := by
  rintro ⟨D,hd⟩
  obtain ⟨S,_,h⟩ := detection _ D hd countable.2.2
  exact h (countable.1 S)
end Emergence.Profile
