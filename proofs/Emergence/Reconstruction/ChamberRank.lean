module

public import Emergence.Reconstruction.ChamberDim
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # T2 with rank theory: smallest equation families and `finrank` (Phase 2, Q1′)

* `card_le_of_witnesses` (abstract). Let `fs i` be functionals with dual witnesses
  (`fs i (w j) = 0` for `i ≠ j`, and `fs i (w i) ≠ 0`). If the functionals `gs` vanishing on a
  combination of the witnesses force every `fs i` to vanish on it, then `#ι ≤ #κ`. The proof
  uses rank–nullity: a linear map `ℝ^ι → ℝ^κ` with `#κ < #ι` has a nonzero kernel vector.
* No dominant leg:
  - `family_sufficient`, `family_card`: the family `F` of singletons and light pairs is
    sufficient and has `n + #light pairs` members;
  - `card_le_of_sufficient`: every sufficient family of regions has at least that many;
  - so `F` is a smallest sufficient family.
* Dominant leg `k`:
  - `familyD_sufficient` and `card_le_of_sufficientD`: singletons `i ≠ k` together with pairs
    avoiding `k` form a smallest sufficient family;
  - `singletonD_needed`, `pairD_needed`: its witnesses.
* `finrank_K`, `finrank_K_dominant`: the kernel, as a `Submodule`, has `finrank` equal to the
  number of heavy pairs, or `n`.

All statements are local to one chamber. -/

@[expose] public section

namespace Emergence.Reconstruction.ChamberRank
open Finset Module Emergence.Reconstruction.PairLight Emergence.Reconstruction.ChamberKernel
  Emergence.Reconstruction.ChamberDim

variable {n : ℕ}

/-! ## The abstract counting lemma -/

theorem card_le_of_witnesses {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (fs : ι → V →ₗ[ℝ] ℝ) (gs : κ → V →ₗ[ℝ] ℝ) (w : ι → V)
    (hoff : ∀ i j, i ≠ j → fs i (w j) = 0) (hdiag : ∀ i, fs i (w i) ≠ 0)
    (hsuff : ∀ c : ι → ℝ, (∀ q, gs q (∑ j, c j • w j) = 0) → ∀ i, fs i (∑ j, c j • w j) = 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  by_contra hlt
  rw [not_le] at hlt
  let T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun c q => gs q (∑ j, c j • w j)
      map_add' := fun a b => by
        funext q; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext q; simp [Finset.mul_sum, mul_assoc] }
  have hfr : finrank ℝ (κ → ℝ) < finrank ℝ (ι → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hlt
  obtain ⟨c, hcker, hc0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hfr)
  apply hc0
  have hz : ∀ q, gs q (∑ j, c j • w j) = 0 := fun q => congrFun (LinearMap.mem_ker.mp hcker) q
  funext i
  have h := hsuff c hz i
  rw [map_sum, Finset.sum_eq_single i] at h
  · simp only [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (hdiag i)
  · intro j _ hji; simp [hoff i j (Ne.symm hji)]
  · simp

/-! ## The ambient space, `phi` as a functional, and `InP` under combinations -/

/-- Legs and edge tables. -/
abbrev Amb (n : ℕ) := (Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- `phi` as a linear functional on `Amb n`. -/
noncomputable def phiL (s : Fin n → ℝ) (X : Finset (Fin n)) : Amb n →ₗ[ℝ] ℝ where
  toFun v := phi s v.1 v.2 X
  map_add' a b := by
    simp only [phi, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; ring
  map_smul' c a := by
    simp only [phi, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      RingHom.id_apply]; ring

lemma InP_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (w : ι → Amb n) (hw : ∀ j, InP (w j).2) :
    InP (∑ j, c j • w j).2 := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hw j).1 x y]
  · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by rw [(hw j).2 x, mul_zero]

/-! ## No dominant leg: a smallest sufficient family -/

section NoDominant

variable (s : Fin n → ℝ)

/-- Light pairs `i < j`. -/
noncomputable def Lp : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ 2 * (s p.1 + s p.2) < ∑ k, s k

/-- Singletons and light pairs. -/
noncomputable def family : Finset (Finset (Fin n)) :=
  (univ.image fun i : Fin n => ({i} : Finset (Fin n))) ∪ ((Lp s).image fun p => {p.1, p.2})

lemma pair_inj {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : ({a, b} : Finset (Fin n)) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset (Fin n)) := h ▸ by simp
  have hb : b ∈ ({c, d} : Finset (Fin n)) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact absurd (h1.trans h2.symm) hab.ne
  · exact ⟨h1, h2⟩
  · have : d < c := by rw [← h1, ← h2]; exact hab
    exact absurd hcd (lt_asymm this)
  · exact absurd (h1.trans h2.symm) hab.ne

theorem family_card : (family s).card = n + (Lp s).card := by
  unfold family
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Finset.singleton_injective, card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn]
    intro p hp q hq hpq
    have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.1
    have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.1
    obtain ⟨h1, h2⟩ := pair_inj hp' hq' hpq
    exact Prod.ext h1 h2
  · rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨p, hp, hpX⟩ := Finset.mem_image.mp hX'
    have hne := (Finset.mem_filter.mp hp).2.1.ne
    have := congrArg Finset.card hpX
    rw [Finset.card_pair hne, Finset.card_singleton] at this
    exact absurd this (by norm_num)

theorem family_sufficient (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (hdom : ∀ i, 2 * s i < ∑ k, s k) (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : InP μ)
    (h : ∀ X ∈ family s, phi s σ μ X = 0) : ∀ X, phi s σ μ X = 0 := by
  apply kernel_of_family s hs hstrict hdom σ μ hμ.1
  · intro i; exact h _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩))
  · intro a b hab hlt
    rcases lt_or_gt_of_ne hab with hlt' | hlt'
    · apply h; apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨mem_univ _, hlt', hlt⟩, rfl⟩
    · rw [Finset.pair_comm]; apply h; apply Finset.mem_union_right
      exact Finset.mem_image.mpr
        ⟨(b, a), Finset.mem_filter.mpr ⟨mem_univ _, hlt', by linarith⟩, rfl⟩

/-- Cardinality minimality: every sufficient family has at least `n + #light pairs` regions. -/
theorem card_le_of_sufficient (hdom : ∀ i, 2 * s i < ∑ k, s k) (G : Finset (Finset (Fin n)))
    (hG : ∀ σ μ, InP μ → (∀ X ∈ G, phi s σ μ X = 0) → ∀ X, phi s σ μ X = 0) :
    n + (Lp s).card ≤ G.card := by
  classical
  have hLp : ∀ p ∈ Lp s, p.1 < p.2 ∧ 2 * (s p.1 + s p.2) < ∑ k, s k :=
    fun p hp => (Finset.mem_filter.mp hp).2
  let ι := Fin n ⊕ {p // p ∈ Lp s}
  let region : ι → Finset (Fin n)
    | .inl i => {i}
    | .inr p => {p.1.1, p.1.2}
  have wit : ∀ y : ι, ∃ v : Amb n, InP v.2 ∧ phi s v.1 v.2 (region y) ≠ 0 ∧
      ∀ y', y' ≠ y → phi s v.1 v.2 (region y') = 0 := by
    intro y
    rcases y with i | ⟨⟨a, b⟩, hp⟩
    · obtain ⟨σ, μ, hμ, h0, h1, h2⟩ := singleton_needed s hdom i
      refine ⟨(σ, μ), hμ, h0, fun y' hy' => ?_⟩
      rcases y' with x | ⟨⟨c, d⟩, hq⟩
      · exact h1 x (fun e => hy' (by rw [e]))
      · exact h2 c d (hLp _ hq).1.ne (hLp _ hq).2
    · obtain ⟨hab, hl⟩ := hLp _ hp
      obtain ⟨σ, μ, hμ, h0, h1, h2⟩ := pair_needed s hdom hab.ne hl
      refine ⟨(σ, μ), hμ, h0, fun y' hy' => ?_⟩
      rcases y' with x | ⟨⟨c, d⟩, hq⟩
      · exact h1 x
      · obtain ⟨hcd, hl'⟩ := hLp _ hq
        apply h2 c d hcd.ne hl'
        · rintro ⟨rfl, rfl⟩; exact hy' rfl
        · rintro ⟨rfl, rfl⟩; exact absurd (hab.trans hcd) (lt_irrefl _)
  choose w hwP hw0 hw1 using wit
  have key := card_le_of_witnesses (fun y => phiL s (region y))
    (fun q : {X // X ∈ G} => phiL s q.1) w
    (fun i j hij => hw1 j i hij) (fun i => hw0 i) (fun c hc i => by
      have hP := InP_sum c w hwP
      exact hG _ _ hP (fun X hX => hc ⟨X, hX⟩) (region i))
  simpa [ι, Fintype.card_sum, Fintype.card_coe] using key

/-- The singleton-plus-light-pair family is a smallest sufficient family. -/
theorem family_smallest (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (hdom : ∀ i, 2 * s i < ∑ k, s k) :
    (∀ σ μ, InP μ → (∀ X ∈ family s, phi s σ μ X = 0) → ∀ X, phi s σ μ X = 0) ∧
      ∀ G : Finset (Finset (Fin n)),
        (∀ σ μ, InP μ → (∀ X ∈ G, phi s σ μ X = 0) → ∀ X, phi s σ μ X = 0) →
          (family s).card ≤ G.card :=
  ⟨fun σ μ hμ h => family_sufficient s hs hstrict hdom σ μ hμ h,
    fun G hG => (family_card s).symm ▸ card_le_of_sufficient s hdom G hG⟩

end NoDominant

/-! ## Dominant leg: a smallest sufficient family -/

section Dominant

variable (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (k : Fin n) (hk : ∑ j, s j < 2 * s k)
include hs hk

/-- The forward half of `kernel_iff_dominant` uses only singletons `i ≠ k` and pairs
avoiding `k`. -/
theorem familyD_sufficient (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : InP μ)
    (h1 : ∀ i, i ≠ k → phi s σ μ {i} = 0)
    (h2 : ∀ i j, i ≠ k → j ≠ k → i ≠ j → phi s σ μ {i, j} = 0) : ∀ X, phi s σ μ X = 0 := by
  have hsing : ∀ i, i ≠ k → σ i = -(∑ j, μ i j - μ i i) := fun i hi => by
    have := h1 i hi
    rw [phi_single s σ μ i (light_eq_of_not_mem s hs k hk {i} (by simpa using Ne.symm hi))] at this
    linarith
  have hA : ∀ i j, i ≠ k → j ≠ k → i ≠ j → μ i j = 0 := fun i j hi hj hij => by
    have hp := light_eq_of_not_mem s hs k hk {i, j} (by simp [Ne.symm hi, Ne.symm hj])
    have := h2 i j hi hj hij
    rw [phi_pair s σ μ hij hp, hsing i hi, hsing j hj, hμ.1 j i] at this
    linarith
  apply (kernel_iff_dominant s hs k hk σ μ hμ.1).mpr
  refine ⟨hA, fun i hi => ?_⟩
  rw [hsing i hi]
  have hsum : ∑ j, μ i j = ∑ j ∈ ({i, k} : Finset (Fin n)), μ i j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hA i j hi hj.2 (Ne.symm hj.1)
  rw [hsum, Finset.sum_pair hi]
  ring

lemma phiD_one (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : InP μ) {i : Fin n} (hi : i ≠ k) :
    phi s σ μ {i} = ∑ j, μ i j + σ i := by
  rw [phi_single s σ μ i (light_eq_of_not_mem s hs k hk {i} (by simpa using Ne.symm hi)),
    hμ.2 i]; ring

lemma phiD_two (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : InP μ) {a b : Fin n}
    (ha : a ≠ k) (hb : b ≠ k) (hab : a ≠ b) :
    phi s σ μ {a, b} = phi s σ μ {a} + phi s σ μ {b} - 2 * μ a b := by
  rw [phi_pair s σ μ hab (light_eq_of_not_mem s hs k hk {a, b} (by simp [Ne.symm ha, Ne.symm hb])),
    phiD_one s hs k hk σ μ hμ ha, phiD_one s hs k hk σ μ hμ hb, hμ.1 b a, hμ.2 a, hμ.2 b]; ring

theorem singletonD_needed {i : Fin n} (hi : i ≠ k) :
    ∃ σ μ, InP μ ∧ phi s σ μ {i} ≠ 0 ∧ (∀ x, x ≠ k → x ≠ i → phi s σ μ {x} = 0) ∧
      ∀ a b, a ≠ k → b ≠ k → a ≠ b → phi s σ μ {a, b} = 0 := by
  let μ : Fin n → Fin n → ℝ := fun x y =>
    if (x = i ∨ y = i) ∧ x ≠ y ∧ x ≠ k ∧ y ≠ k then 1 / 2 else 0
  let σ : Fin n → ℝ := fun x => (if x = i then 1 else 0) - ∑ j, μ x j
  have hμ : InP μ := by
    refine ⟨fun x y => ?_, fun x => by simp [μ]⟩
    simp only [μ]; congr 1; apply propext
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1.symm, Ne.symm h2, h4, h3⟩
  have h1 : ∀ x, x ≠ k → phi s σ μ {x} = if x = i then 1 else 0 := fun x hx => by
    rw [phiD_one s hs k hk σ μ hμ hx]; simp only [σ]; ring
  refine ⟨σ, μ, hμ, by rw [h1 i hi]; simp, fun x hx hxi => by rw [h1 x hx]; simp [hxi],
    fun a b ha hb hab => ?_⟩
  rw [phiD_two s hs k hk σ μ hμ ha hb hab, h1 a ha, h1 b hb]
  by_cases hai : a = i
  · subst hai; simp [μ, hab, ha, hb, Ne.symm hab]
  · by_cases hbi : b = i
    · subst hbi; simp [μ, hab, ha, hb]
    · simp [μ, hai, hbi]

theorem pairD_needed {a b : Fin n} (ha : a ≠ k) (hb : b ≠ k) (hab : a ≠ b) :
    ∃ σ μ, InP μ ∧ phi s σ μ {a, b} ≠ 0 ∧ (∀ x, x ≠ k → phi s σ μ {x} = 0) ∧
      ∀ c d, c ≠ k → d ≠ k → c ≠ d → ¬ (c = a ∧ d = b) → ¬ (c = b ∧ d = a) →
        phi s σ μ {c, d} = 0 := by
  let μ : Fin n → Fin n → ℝ := fun x y => if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then -1 / 2 else 0
  let σ : Fin n → ℝ := fun x => -(∑ j, μ x j)
  have hμ : InP μ := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [μ]; congr 1; apply propext; tauto
    · simp only [μ]
      have : ¬ ((x = a ∧ x = b) ∨ (x = b ∧ x = a)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hab (by rw [← h1, ← h2])
      simp [this]
  have h1 : ∀ x, x ≠ k → phi s σ μ {x} = 0 := fun x hx => by
    rw [phiD_one s hs k hk σ μ hμ hx]; simp only [σ]; ring
  refine ⟨σ, μ, hμ, ?_, h1, fun c d hc hd hcd hn1 hn2 => ?_⟩
  · rw [phiD_two s hs k hk σ μ hμ ha hb hab, h1 a ha, h1 b hb]; simp [μ]
  · rw [phiD_two s hs k hk σ μ hμ hc hd hcd, h1 c hc, h1 d hd]
    simp [μ, hn1, hn2]

/-- Pairs `i < j` avoiding `k`. -/
noncomputable def LpD : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k

/-- Cardinality minimality, dominant leg: every sufficient family has at least
`(n - 1) + #pairs avoiding k` regions, which is the size of the family of
`familyD_sufficient`. -/
theorem card_le_of_sufficientD (G : Finset (Finset (Fin n)))
    (hG : ∀ σ μ, InP μ → (∀ X ∈ G, phi s σ μ X = 0) → ∀ X, phi s σ μ X = 0) :
    (n - 1) + (LpD k).card ≤ G.card := by
  classical
  have hL : ∀ p ∈ LpD k, p.1 < p.2 ∧ p.1 ≠ k ∧ p.2 ≠ k := fun p hp => (Finset.mem_filter.mp hp).2
  let ι := {i : Fin n // i ≠ k} ⊕ {p // p ∈ LpD k}
  let region : ι → Finset (Fin n)
    | .inl i => {i.1}
    | .inr p => {p.1.1, p.1.2}
  have wit : ∀ y : ι, ∃ v : Amb n, InP v.2 ∧ phi s v.1 v.2 (region y) ≠ 0 ∧
      ∀ y', y' ≠ y → phi s v.1 v.2 (region y') = 0 := by
    intro y
    rcases y with ⟨i, hi⟩ | ⟨⟨a, b⟩, hp⟩
    · obtain ⟨σ, μ, hμ, h0, h1, h2⟩ := singletonD_needed s hs k hk hi
      refine ⟨(σ, μ), hμ, h0, fun y' hy' => ?_⟩
      rcases y' with ⟨x, hx⟩ | ⟨⟨c, d⟩, hq⟩
      · exact h1 x hx (fun e => hy' (by subst e; rfl))
      · obtain ⟨hcd, hc, hd⟩ := hL _ hq; exact h2 c d hc hd hcd.ne
    · obtain ⟨hab, ha, hb⟩ := hL _ hp
      obtain ⟨σ, μ, hμ, h0, h1, h2⟩ := pairD_needed s hs k hk ha hb hab.ne
      refine ⟨(σ, μ), hμ, h0, fun y' hy' => ?_⟩
      rcases y' with ⟨x, hx⟩ | ⟨⟨c, d⟩, hq⟩
      · exact h1 x hx
      · obtain ⟨hcd, hc, hd⟩ := hL _ hq
        apply h2 c d hc hd hcd.ne
        · rintro ⟨rfl, rfl⟩; exact hy' rfl
        · rintro ⟨rfl, rfl⟩; exact absurd (hab.trans hcd) (lt_irrefl _)
  choose w hwP hw0 hw1 using wit
  have key := card_le_of_witnesses (fun y => phiL s (region y))
    (fun q : {X // X ∈ G} => phiL s q.1) w
    (fun i j hij => hw1 j i hij) (fun i => hw0 i) (fun c hc i => by
      have hP := InP_sum c w hwP
      exact hG _ _ hP (fun X hX => hc ⟨X, hX⟩) (region i))
  have hcard : Fintype.card {i : Fin n // i ≠ k} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simpa [ι, Fintype.card_sum, Fintype.card_coe, hcard] using key

end Dominant

/-! ## `finrank` restatements -/

/-- The kernel as a submodule of `Amb n`. -/
noncomputable def K (s : Fin n → ℝ) : Submodule ℝ (Amb n) where
  carrier := {v | Ker s v.1 v.2}
  add_mem' := by
    rintro a b ⟨⟨ha1, ha2⟩, ha⟩ ⟨⟨hb1, hb2⟩, hb⟩
    refine ⟨⟨fun i j => by simp [ha1 i j, hb1 i j], fun i => by simp [ha2 i, hb2 i]⟩,
      fun X => ?_⟩
    have := (phiL s X).map_add a b
    simp only [phiL, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, ha X, hb X, add_zero]
  zero_mem' := by
    refine ⟨⟨fun i j => by simp, fun i => by simp⟩, fun X => ?_⟩
    have := (phiL s X).map_zero
    simpa [phiL] using this
  smul_mem' := by
    rintro c a ⟨⟨ha1, ha2⟩, ha⟩
    refine ⟨⟨fun i j => by simp [ha1 i j], fun i => by simp [ha2 i]⟩, fun X => ?_⟩
    have := (phiL s X).map_smul c a
    simp only [phiL, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at this
    rw [this, ha X, mul_zero]

/-- No dominant leg: `finrank` of the kernel is the number of heavy pairs. -/
theorem finrank_K (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (hdom : ∀ i, 2 * s i < ∑ k, s k) : finrank ℝ (K s) = (Hv s).card := by
  let e : K s ≃ₗ[ℝ] ({p // p ∈ Hv s} → ℝ) :=
    { toFun := fun v => coords s (v : Amb n).2
      map_add' := fun a b => by funext p; simp [coords]
      map_smul' := fun c a => by funext p; simp [coords]
      invFun := fun c => ⟨(sigL s c, muL s c), param_mem s hs hstrict c⟩
      left_inv := fun v => by
        obtain ⟨h1, h2⟩ := param_surj s hs hstrict hdom v.2
        exact Subtype.ext (Prod.ext h1.symm h2.symm)
      right_inv := fun c => param_inj s c }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Dominant leg: `finrank` of the kernel is `n`. -/
theorem finrank_K_dominant (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (k : Fin n)
    (hk : ∑ j, s j < 2 * s k) : finrank ℝ (K s) = n := by
  let e : K s ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v => coordsD k (v : Amb n).1 (v : Amb n).2
      map_add' := fun a b => by funext x; by_cases hx : x = k <;> simp [coordsD, hx]
      map_smul' := fun c a => by funext x; by_cases hx : x = k <;> simp [coordsD, hx]
      invFun := fun c => ⟨(sigD k c, muD k c), paramD_mem k s hs hk c⟩
      left_inv := fun v => by
        obtain ⟨h1, h2⟩ := paramD_surj k s hs hk v.2
        exact Subtype.ext (Prod.ext h1.symm h2.symm)
      right_inv := fun c => paramD_inj k c }
  rw [e.finrank_eq, Module.finrank_fin_fun]

end Emergence.Reconstruction.ChamberRank
