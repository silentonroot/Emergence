module

public import Emergence.Reconstruction.PairLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # T2: the kernel of the chamber entropy map, for any number of terminals (Phase 2, Q1′)

On a chamber of the legs `s` (fixed light side of every region) the one-vertex entropy
`PairLight.ent` is affine (`ent_sub`), with linear part `phi s`. This module classifies
`ker (phi s)` exactly.

* `kernel_iff` (no dominant leg). `(σ, μ)` is in the kernel iff `μ` vanishes on every light
  pair and `σ i = -Σ_{j≠i} μ i j`. So the free coordinates are the values of `μ` on heavy pairs,
  and the kernel is spanned by the transfer directions of `PairLight.absorb`
  (`transfer_mem`).
* `kernel_of_family`. Singleton and light-pair equations already imply every other equation.
* `kernel_iff_dominant` (a leg `k` with `2 s k > Σ s`). `μ` vanishes off the star at `k`,
  `σ i = -μ i k` for `i ≠ k`, and `σ k` is free.
* `heavy_inter`. Two heavy pairs intersect (`s ≥ 0`).

This is a statement about one chamber. It does not classify global fibres.
Human proof: `reports/phase2/T2-kernel.md`. -/

@[expose] public section

namespace Emergence.Reconstruction.ChamberKernel
open Finset Emergence.Reconstruction.PairLight

variable {n : ℕ}

/-- The light side of `X`: `X` if `2 s(X) < Σ s`, otherwise `Xᶜ`. -/
noncomputable def light (s : Fin n → ℝ) (X : Finset (Fin n)) : Finset (Fin n) :=
  if 2 * ∑ i ∈ X, s i < ∑ k, s k then X else Xᶜ

/-- The linear part of `ent` on the chamber of `s`. -/
noncomputable def phi (s σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  (∑ i ∈ X, ∑ j ∈ Xᶜ, μ i j) + ∑ i ∈ light s X, σ i

lemma min_eq_light (s : Fin n → ℝ) (X : Finset (Fin n)) :
    min (∑ i ∈ X, s i) (∑ i ∈ Xᶜ, s i) = ∑ i ∈ light s X, s i := by
  have hc := sum_compl' s X
  unfold light
  split_ifs with h
  · exact min_eq_left (by linarith)
  · exact min_eq_right (by linarith)

lemma light_lt (s : Fin n → ℝ) (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (X : Finset (Fin n)) : 2 * ∑ i ∈ light s X, s i < ∑ k, s k := by
  have hc := sum_compl' s X
  have hne := hstrict X
  unfold light
  split_ifs with h
  · exact h
  · rw [hc]
    have : ∑ k, s k < 2 * ∑ i ∈ X, s i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    linarith

lemma light_cases (s : Fin n → ℝ) (X : Finset (Fin n)) : light s X = X ∨ light s X = Xᶜ := by
  unfold light; split_ifs <;> simp

lemma cut_compl (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i) (X : Finset (Fin n)) :
    ∑ i ∈ Xᶜ, ∑ j ∈ Xᶜᶜ, μ i j = ∑ i ∈ X, ∑ j ∈ Xᶜ, μ i j := by
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hμ j i

/-- `phi` written over the light side. -/
lemma phi_light (s σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i)
    (X : Finset (Fin n)) :
    phi s σ μ X = ∑ i ∈ light s X, (∑ j ∈ (light s X)ᶜ, μ i j + σ i) := by
  rw [Finset.sum_add_distrib]
  unfold phi
  rcases light_cases s X with h | h <;> rw [h]
  rw [cut_compl μ hμ X]

/-- Objective 1: on a chamber, `ent` is affine with linear part `phi s`. -/
theorem ent_sub (s s' : Fin n → ℝ) (l l' : Fin n → Fin n → ℝ) (X : Finset (Fin n))
    (hsame : light s' X = light s X) :
    ent s' l' X - ent s l X = phi s (fun i => s' i - s i) (fun i j => l' i j - l i j) X := by
  unfold ent phi
  rw [min_eq_light, min_eq_light, hsame]
  simp only [Finset.sum_sub_distrib]
  ring

lemma pair_le_light (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (L : Finset (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (hi : i ∈ L) (hj : j ∈ L) : s i + s j ≤ ∑ k ∈ L, s k := by
  have hsub : ({i, j} : Finset (Fin n)) ⊆ L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hs k)
  rwa [Finset.sum_pair hij] at this

lemma phi_single (s σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (i : Fin n)
    (hi : light s {i} = {i}) : phi s σ μ {i} = (∑ j, μ i j - μ i i) + σ i := by
  unfold phi
  rw [hi, Finset.sum_singleton, Finset.sum_singleton, sum_compl', Finset.sum_singleton]

lemma phi_pair (s σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b)
    (h : light s {a, b} = {a, b}) :
    phi s σ μ {a, b} = (∑ j, μ a j - (μ a a + μ a b)) + (∑ j, μ b j - (μ b a + μ b b))
      + (σ a + σ b) := by
  unfold phi
  rw [h, Finset.sum_pair hab, Finset.sum_pair hab, sum_compl', sum_compl',
    Finset.sum_pair hab, Finset.sum_pair hab]

/-! ## No dominant leg -/

section NoDominant

/-- Objective 2: the singleton and light-pair equations eliminate the terminal-edge
perturbation on light pairs and determine `σ`. -/
theorem elim (s : Fin n → ℝ) (hdom : ∀ i, 2 * s i < ∑ k, s k)
    (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i)
    (h1 : ∀ i, phi s σ μ {i} = 0)
    (h2 : ∀ a b, a ≠ b → 2 * (s a + s b) < ∑ k, s k → phi s σ μ {a, b} = 0) :
    (∀ a b, a ≠ b → 2 * (s a + s b) < ∑ k, s k → μ a b = 0) ∧
      (∀ i, σ i = -(∑ j, μ i j - μ i i)) := by
  have hsing : ∀ i, light s {i} = {i} := fun i => by
    unfold light; rw [ite_eq_left_iff.mpr (fun h => absurd (by simpa using hdom i) h)]
  have hB : ∀ i, σ i = -(∑ j, μ i j - μ i i) := fun i => by
    have := h1 i; rw [phi_single s σ μ i (hsing i)] at this; linarith
  refine ⟨fun a b hab hlt => ?_, hB⟩
  have hp : light s {a, b} = {a, b} := by
    unfold light
    rw [ite_eq_left_iff.mpr (fun h => absurd (by rwa [Finset.sum_pair hab]) h)]
  have := h2 a b hab hlt
  rw [phi_pair s σ μ hab hp, hB a, hB b, hμ b a] at this
  linarith

/-- Objective 5 (sufficiency): the two conditions put `(σ, μ)` in the kernel. Only `s ≥ 0`
and strictness are used here. -/
theorem suff (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i)
    (hA : ∀ a b, a ≠ b → 2 * (s a + s b) < ∑ k, s k → μ a b = 0)
    (hB : ∀ i, σ i = -(∑ j, μ i j - μ i i)) (X : Finset (Fin n)) : phi s σ μ X = 0 := by
  rw [phi_light s σ μ hμ X]
  have hL := light_lt s hstrict X
  apply Finset.sum_eq_zero
  intro i hi
  have h1 : ∑ j ∈ light s X, μ i j = μ i i := by
    apply Finset.sum_eq_single_of_mem i hi
    intro j hj hji
    apply hA i j (Ne.symm hji)
    have := pair_le_light s hs (light s X) (Ne.symm hji) hi hj
    linarith
  have h2 : ∑ j, μ i j = ∑ j ∈ light s X, μ i j + ∑ j ∈ (light s X)ᶜ, μ i j :=
    (Finset.sum_add_sum_compl (light s X) _).symm
  rw [hB i, h2, h1]
  ring

/-- Theorem A: exact symbolic classification of the kernel when no leg is dominant. -/
theorem kernel_iff (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (hdom : ∀ i, 2 * s i < ∑ k, s k)
    (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i) :
    (∀ X, phi s σ μ X = 0) ↔
      (∀ a b, a ≠ b → 2 * (s a + s b) < ∑ k, s k → μ a b = 0) ∧
        (∀ i, σ i = -(∑ j, μ i j - μ i i)) :=
  ⟨fun h => elim s hdom σ μ hμ (fun _ => h _) (fun _ _ _ _ => h _),
    fun h => suff s hs hstrict σ μ hμ h.1 h.2⟩

/-- Objective 7: singletons and light pairs form a sufficient family. -/
theorem kernel_of_family (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (hdom : ∀ i, 2 * s i < ∑ k, s k)
    (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i)
    (h1 : ∀ i, phi s σ μ {i} = 0)
    (h2 : ∀ a b, a ≠ b → 2 * (s a + s b) < ∑ k, s k → phi s σ μ {a, b} = 0) :
    ∀ X, phi s σ μ X = 0 :=
  let h := elim s hdom σ μ hμ h1 h2
  suff s hs hstrict σ μ hμ h.1 h.2

end NoDominant

/-- Objective 4: the transfer direction of a heavy pair lies in the kernel. -/
theorem transfer_mem (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    {a b : Fin n} (hab : a ≠ b) (hheavy : ∑ k, s k < 2 * (s a + s b)) (X : Finset (Fin n)) :
    phi s (fun i => -((if i = a then 1 else 0) + (if i = b then 1 else 0)))
      (fun i j => (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)) X = 0 := by
  apply suff s hs hstrict
  · intro i j; by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : i = b <;>
      by_cases h4 : j = a <;> simp_all
  · intro i j hij hlt
    have hP : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> linarith
    have e1 : ¬ (i = a ∧ j = b) := fun h => hP (Or.inl h)
    have e2 : ¬ (i = b ∧ j = a) := fun h => hP (Or.inr h)
    simp only [e1, e2, ite_false, add_zero]
  · intro i
    simp only [Finset.sum_add_distrib]
    by_cases h1 : i = a <;> by_cases h3 : i = b <;> simp_all [Ne.symm hab]

/-! ## Dominant leg -/

section Dominant

variable (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (k : Fin n) (hk : ∑ j, s j < 2 * s k)
include hs hk

lemma not_mem_light (X : Finset (Fin n)) : k ∉ light s X := by
  have hc := sum_compl' s X
  unfold light
  split_ifs with h
  · intro hkX
    have := Finset.single_le_sum (fun j _ => hs j) hkX
    linarith
  · intro hkX
    rw [Finset.mem_compl] at hkX
    have hsub : insert k X ⊆ Finset.univ := Finset.subset_univ _
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hs j)
    rw [Finset.sum_insert hkX] at this
    linarith

lemma light_eq_of_not_mem (X : Finset (Fin n)) (hX : k ∉ X) : light s X = X := by
  rcases light_cases s X with h | h
  · exact h
  · have := not_mem_light s hs k hk X
    rw [h, Finset.mem_compl] at this
    exact absurd (not_not.mp this) hX

/-- Theorem B: exact classification of the kernel when leg `k` is dominant. `σ k` does not
appear, so the kernel has the `n` free coordinates `σ k` and `μ i k` (`i ≠ k`). -/
theorem kernel_iff_dominant (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : ∀ i j, μ i j = μ j i) :
    (∀ X, phi s σ μ X = 0) ↔
      (∀ i j, i ≠ k → j ≠ k → i ≠ j → μ i j = 0) ∧ (∀ i, i ≠ k → σ i = -μ i k) := by
  constructor
  · intro h
    have hsing : ∀ i, i ≠ k → σ i = -(∑ j, μ i j - μ i i) := fun i hi => by
      have := h {i}
      rw [phi_single s σ μ i (light_eq_of_not_mem s hs k hk {i} (by simpa using Ne.symm hi))] at this
      linarith
    have hA : ∀ i j, i ≠ k → j ≠ k → i ≠ j → μ i j = 0 := fun i j hi hj hij => by
      have hp := light_eq_of_not_mem s hs k hk {i, j} (by simp [Ne.symm hi, Ne.symm hj])
      have := h {i, j}
      rw [phi_pair s σ μ hij hp, hsing i hi, hsing j hj, hμ j i] at this
      linarith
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
  · rintro ⟨hA, hB⟩ X
    rw [phi_light s σ μ hμ X]
    have hkL := not_mem_light s hs k hk X
    apply Finset.sum_eq_zero
    intro i hi
    have hik : i ≠ k := fun h => hkL (h ▸ hi)
    have hsum : ∑ j ∈ (light s X)ᶜ, μ i j = μ i k := by
      apply Finset.sum_eq_single_of_mem k (by simpa using hkL)
      intro j hj hjk
      have hji : j ≠ i := fun h => (Finset.mem_compl.mp hj) (h ▸ hi)
      exact hA i j hik hjk (Ne.symm hji)
    rw [hsum, hB i hik]
    ring

end Dominant

/-- Objective 3: with nonnegative legs, two heavy pairs share a terminal. -/
theorem heavy_inter (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) {a b c d : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : ∑ k, s k < 2 * (s a + s b)) (h2 : ∑ k, s k < 2 * (s c + s d)) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hac, had, hbc, hbd⟩ := hne
  have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hs j)
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd] at this
  linarith

/-- Lemma 2: a nonempty, pairwise intersecting family of 2-sets (given as a symmetric
irreflexive relation) is a star or lies inside a triangle. -/
theorem star_or_triangle {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (hsym : ∀ a b, R a b → R b a) (hirr : ∀ a, ¬ R a a)
    (hint : ∀ a b c d, R a b → R c d → a = c ∨ a = d ∨ b = c ∨ b = d)
    {a b : α} (hab : R a b) :
    (∃ v, ∀ p q, R p q → p = v ∨ q = v) ∨
      (∃ x y z, ∀ p q, R p q → (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z)) := by
  have ha_ne_b : a ≠ b := fun h => hirr a (h ▸ hab)
  by_cases hA : ∀ p q, R p q → p = a ∨ q = a
  · exact Or.inl ⟨a, hA⟩
  by_cases hB : ∀ p q, R p q → p = b ∨ q = b
  · exact Or.inl ⟨b, hB⟩
  simp only [not_forall, not_or] at hA hB
  obtain ⟨c, d, hcd, hca, hda⟩ := hA
  obtain ⟨e, f, hef, heb, hfb⟩ := hB
  -- {c, d} avoids a, so it contains b; call the other end d'
  obtain ⟨d', hbd', hd'a, hd'b⟩ : ∃ d', R b d' ∧ d' ≠ a ∧ d' ≠ b := by
    rcases hint a b c d hab hcd with h | h | h | h
    · exact absurd h.symm hca
    · exact absurd h.symm hda
    · subst h; exact ⟨d, hcd, hda, fun h => hirr _ (h ▸ hcd)⟩
    · subst h; exact ⟨c, hsym _ _ hcd, hca, fun h => hirr _ (h ▸ hcd)⟩
  -- {e, f} avoids b, so it contains a; its other end meets {b, d'}, so it is d'
  have had' : R a d' := by
    rcases hint a b e f hab hef with h | h | h | h
    · subst h
      rcases hint b d' a f hbd' hef with g | g | g | g
      · exact absurd g ha_ne_b.symm
      · exact absurd g.symm hfb
      · exact absurd g hd'a
      · subst g; exact hef
    · subst h
      rcases hint b d' e a hbd' hef with g | g | g | g
      · exact absurd g.symm heb
      · exact absurd g ha_ne_b.symm
      · subst g; exact hsym _ _ hef
      · exact absurd g hd'a
    · exact absurd h.symm heb
    · exact absurd h.symm hfb
  refine Or.inr ⟨a, b, d', fun p q hpq => ?_⟩
  have h1 := hint a b p q hab hpq
  have h2 := hint a d' p q had' hpq
  have h3 := hint b d' p q hbd' hpq
  have hpq' : p ≠ q := fun h => hirr p (h ▸ hpq)
  constructor
  · by_contra hp
    simp only [not_or] at hp
    obtain ⟨hpa, hpb, hpd⟩ := hp
    rcases h1 with g | g | g | g <;> rcases h2 with k | k | k | k <;>
      rcases h3 with m | m | m | m <;> simp_all
  · by_contra hq
    simp only [not_or] at hq
    obtain ⟨hqa, hqb, hqd⟩ := hq
    rcases h1 with g | g | g | g <;> rcases h2 with k | k | k | k <;>
      rcases h3 with m | m | m | m <;> simp_all

/-- Heavy pairs of nonnegative legs form a star or lie inside a triangle. -/
theorem heavy_star_or_triangle (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) {a b : Fin n}
    (hab : a ≠ b) (h : ∑ k, s k < 2 * (s a + s b)) :
    (∃ v, ∀ p q, (p ≠ q ∧ ∑ k, s k < 2 * (s p + s q)) → p = v ∨ q = v) ∨
      (∃ x y z, ∀ p q, (p ≠ q ∧ ∑ k, s k < 2 * (s p + s q)) →
        (p = x ∨ p = y ∨ p = z) ∧ (q = x ∨ q = y ∨ q = z)) :=
  star_or_triangle (fun p q => p ≠ q ∧ ∑ k, s k < 2 * (s p + s q))
    (fun p q h => ⟨Ne.symm h.1, by linarith [h.2]⟩) (fun p h => h.1 rfl)
    (fun _ _ _ _ h1 h2 => heavy_inter s hs h1.1 h2.1 h1.2 h2.2) ⟨hab, h⟩

end Emergence.Reconstruction.ChamberKernel
