module

public import Emergence.Reconstruction.OneVertex
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # One-vertex identifiability for any number of terminals (Phase 2, Q1)

`ent s l X = Σ_{i∈X} Σ_{j∉X} l i j + min (s(X), s(Xᶜ))` is the entropy of a graph with one
interior vertex (legs `s`) and terminal edges given by a symmetric table `l`, on `n` terminals.
`bridge` proves this equals `(oneVertex s l).entropy` for five terminals.

* `unique_pair_light` (T1). For n ≥ 2, if every pair of legs of `s` carries strictly less than
  half the total, then the singleton and pair values of `ent` determine `s` and `l` off the
  diagonal. No sign or tightness condition is put on the competitor. The hypothesis is vacuous
  for n ≤ 4.
* `absorb`, `absorb_second` (T3). A heavy pair (2 (s a + s b) > W) yields a different
  one-vertex realization: move weight t from both legs to the edge a–b.
* `unique_in_chamber'` re-derives `OneVertex.unique_in_chamber` from T1.

Proof developed by a delegated agent (Q1-A) and adversarially audited
(`logs/phase2/q1-statement-audit.txt`). Literature: the five-terminal formulas are
Chaudhuri et al. (1997) Thm 3; general-n uniqueness was not found stated (targeted search). -/
-- The imported proof uses lemma names that this Mathlib deprecates; lints only, not soundness.
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

@[expose] public section

namespace Emergence.Reconstruction.PairLight
open Finset Emergence Emergence.Reconstruction Emergence.Reconstruction.OneVertex

variable {n : ℕ}

noncomputable def ent (s : Fin n → ℝ) (l : Fin n → Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  (∑ i ∈ X, ∑ j ∈ Xᶜ, l i j) + min (∑ i ∈ X, s i) (∑ i ∈ Xᶜ, s i)

lemma sum_compl' (f : Fin n → ℝ) (X : Finset (Fin n)) :
    ∑ i ∈ Xᶜ, f i = ∑ i, f i - ∑ i ∈ X, f i := by
  rw [eq_sub_iff_add_eq, Finset.sum_compl_add_sum]

lemma ent_single (s : Fin n → ℝ) (l : Fin n → Fin n → ℝ) (a : Fin n) :
    ent s l {a} = (∑ j, l a j - l a a) + min (s a) (∑ k, s k - s a) := by
  simp [ent, sum_compl']

lemma ent_pair (s : Fin n → ℝ) (l : Fin n → Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) :
    ent s l {a, b} = (∑ j, l a j - l a a - l a b) + (∑ j, l b j - l b a - l b b)
      + min (s a + s b) (∑ k, s k - (s a + s b)) := by
  simp only [ent, sum_compl', Finset.sum_pair hab]
  ring_nf


lemma double_sum (G : Fin n → Fin n → ℝ) (hG : ∀ i j, 0 ≤ G i j) (hsym : ∀ i j, G i j = G j i)
    (P : Finset (Fin n)) :
    2 * ∑ i ∈ P, ∑ j, G i j - ∑ i ∈ P, ∑ j ∈ P, G i j ≤ ∑ i, ∑ j, G i j := by
  have h1 : ∑ i, ∑ j, G i j = ∑ i ∈ P, ∑ j, G i j + ∑ i ∈ Pᶜ, ∑ j, G i j :=
    (Finset.sum_add_sum_compl P _).symm
  have h2 : ∑ i ∈ Pᶜ, ∑ j ∈ P, G i j ≤ ∑ i ∈ Pᶜ, ∑ j, G i j :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) (fun j _ _ => hG i j)
  have h3 : ∑ i ∈ Pᶜ, ∑ j ∈ P, G i j = ∑ j ∈ P, ∑ i, G j i - ∑ j ∈ P, ∑ i ∈ P, G j i := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_compl']
    simp only [hsym j]
  linarith

theorem unique_pair_light (hn : 2 ≤ n) (s s' : Fin n → ℝ) (l l' : Fin n → Fin n → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hl : ∀ i j, l i j = l j i) (hl' : ∀ i j, l' i j = l' j i)
    (hpl : ∀ i j, i ≠ j → 2 * (s i + s j) < ∑ k, s k)
    (h1 : ∀ a, ent s l {a} = ent s' l' {a})
    (h2 : ∀ a b, a ≠ b → ent s l {a, b} = ent s' l' {a, b}) :
    s = s' ∧ ∀ i j, i ≠ j → l i j = l' i j := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  set W := ∑ k, s k with hWdef
  set W' := ∑ k, s' k with hW'def
  -- partial sums of nonnegative legs
  have hpart : ∀ a b, a ≠ b → s' a + s' b ≤ W' := by
    intro a b hab
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, b} : Finset (Fin n)))
      (fun j _ _ => hs' j)
    rwa [Finset.sum_pair hab] at this
  have hW'0 : 0 ≤ W' := Finset.sum_nonneg fun j _ => hs' j
  -- singletons of the pair-light star are light
  have hlight : ∀ a, 2 * s a < W := by
    intro a
    obtain ⟨b, hb⟩ := exists_ne a
    have := hpl a b hb.symm
    linarith [hs b]
  -- competitor star quantities
  set m : Fin n → ℝ := fun a => min (s' a) (W' - s' a) with hm
  set mm : Fin n → Fin n → ℝ := fun a b => min (s' a + s' b) (W' - (s' a + s' b)) with hmm
  set I : Fin n → Fin n → ℝ := fun a b => m a + m b - mm a b with hI
  set G : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else I a b with hG
  -- singleton equations
  have e1 : ∀ a, (∑ j, l a j - l a a) + s a = (∑ j, l' a j - l' a a) + m a := by
    intro a
    have h := h1 a
    rw [ent_single, ent_single, min_eq_left (by linarith [hlight a])] at h
    exact h
  -- pair equations: l − l' = I / 2
  have e2 : ∀ a b, a ≠ b → l a b - l' a b = I a b / 2 := by
    intro a b hab
    have h := h2 a b hab
    rw [ent_pair _ _ hab, ent_pair _ _ hab, min_eq_left (by linarith [hpl a b hab])] at h
    have ha := e1 a
    have hb := e1 b
    rw [hl b a, hl' b a] at h
    simp only [hI, hmm]
    linarith
  have hGnn : ∀ a b, 0 ≤ G a b := by
    intro a b
    simp only [hG]
    split_ifs with hab
    · exact le_refl 0
    · simp only [hI, hm, hmm]
      have hp := hpart a b hab
      have ha := hs' a
      have hb := hs' b
      have k1 := min_le_left (s' a + s' b) (W' - (s' a + s' b))
      have k2 := min_le_right (s' a + s' b) (W' - (s' a + s' b))
      rcases min_choice (s' a) (W' - s' a) with u | u <;>
        rcases min_choice (s' b) (W' - s' b) with v | v <;>
        · rw [u, v]; linarith
  have hGsym : ∀ a b, G a b = G b a := by
    intro a b
    simp only [hG, hI, hmm]
    by_cases hab : a = b
    · subst hab; rfl
    · rw [if_neg hab, if_neg (Ne.symm hab), add_comm (s' b) (s' a)]
      ring
  -- Λ − Λ' = R / 2
  have eΛ : ∀ a, 2 * ((∑ j, l a j - l a a) - (∑ j, l' a j - l' a a)) = ∑ j, G a j := by
    intro a
    have hsum : ∑ j, (2 * (l a j - l' a j) - G a j) = 2 * (l a a - l' a a) := by
      rw [Finset.sum_eq_single a]
      · simp [hG]
      · intro j _ hj
        have := e2 a j (Ne.symm hj)
        simp only [hG, if_neg (Ne.symm hj)]
        linarith
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
    linarith
  have esa : ∀ a, 2 * s a = 2 * m a - ∑ j, G a j := by
    intro a; linarith [e1 a, eΛ a]
  have eW : 2 * W = 2 * ∑ a, m a - ∑ a, ∑ j, G a j := by
    rw [hWdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => esa a
  by_cases hk : ∃ k, W' < 2 * s' k
  · -- a heavy leg: the competitor is a Bell sum, which forces W ≤ 0
    exfalso
    obtain ⟨k, hk⟩ := hk
    have mj : ∀ j, j ≠ k → m j = s' j := by
      intro j hj
      have := hpart j k hj
      simp only [hm]; exact min_eq_left (by linarith)
    have mk : m k = W' - s' k := by
      simp only [hm]; exact min_eq_right (by linarith)
    have Gkj : ∀ j, j ≠ k → G k j = 2 * s' j := by
      intro j hj
      have hmmkj : mm k j = W' - (s' k + s' j) := by
        simp only [hmm]; exact min_eq_right (by linarith [hs' j])
      simp only [hG, if_neg (Ne.symm hj)]
      simp only [hI]
      rw [hmmkj, mk, mj j hj]; ring
    have hRk : ∑ j, G k j = 2 * W' - 2 * s' k := by
      have : ∑ j, (G k j - 2 * s' j) = - (2 * s' k) := by
        rw [Finset.sum_eq_single k]
        · simp [hG]
        · intro j _ hj; rw [Gkj j hj]; ring
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
      linarith
    have hm_sum : ∑ a, m a = 2 * W' - 2 * s' k := by
      have : ∑ a, (m a - s' a) = m k - s' k := by
        rw [Finset.sum_eq_single k]
        · intro j _ hj; rw [mj j hj]; ring
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [Finset.sum_sub_distrib] at this
      linarith
    have hds := double_sum G hGnn hGsym {k}
    simp only [Finset.sum_singleton] at hds
    have hGkk : G k k = 0 := by simp [hG]
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin n)
    have := hpl a b hab
    linarith [hs a, hs b]
  · -- no heavy leg
    push Not at hk
    have mt : ∀ a, m a = s' a := by
      intro a; simp only [hm]; exact min_eq_left (by linarith [hk a])
    have hm_sum : ∑ a, m a = W' := Finset.sum_congr rfl fun a _ => mt a
    have I0 : ∀ a b, a ≠ b → I a b = 0 := by
      intro a b hab
      by_contra hne
      have hpos : 0 < I a b := lt_of_le_of_ne (by simpa [hG, hab] using hGnn a b) (Ne.symm hne)
      have hIab : I a b = 2 * (s' a + s' b) - W' := by
        simp only [hI] at hpos ⊢
        rw [mt a, mt b] at hpos ⊢
        rcases min_choice (s' a + s' b) (W' - (s' a + s' b)) with u | u
        · simp only [hmm] at hpos ⊢; rw [u] at hpos; linarith
        · simp only [hmm]; rw [u]; ring
      have hds := double_sum G hGnn hGsym {a, b}
      rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab] at hds
      have hGab : G a b = I a b := by simp [hG, hab]
      have hGba : G b a = I a b := by rw [← hGsym]; exact hGab
      have hGaa : G a a = 0 := by simp [hG]
      have hGbb : G b b = 0 := by simp [hG]
      have := hpl a b hab
      have ea := esa a
      have eb := esa b
      rw [mt a] at ea
      rw [mt b] at eb
      rw [hm_sum] at eW
      linarith
    have G0 : ∀ a b, G a b = 0 := by
      intro a b
      by_cases hab : a = b
      · simp [hG, hab]
      · simp only [hG, if_neg hab]; exact I0 a b hab
    refine ⟨funext fun a => ?_, fun i j hij => ?_⟩
    · have := esa a; rw [mt a] at this; simp [G0] at this; linarith
    · have := e2 i j hij; rw [I0 i j hij] at this; linarith


lemma ind_sum (X : Finset (Fin n)) (a : Fin n) (t : ℝ) :
    ∑ i ∈ X, (if i = a then t else 0) = if a ∈ X then t else 0 := Finset.sum_ite_eq' X a _

lemma pair_le (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) {a b : Fin n} (hab : a ≠ b)
    (X : Finset (Fin n)) (ha : a ∈ X) (hb : b ∈ X) : s a + s b ≤ ∑ i ∈ X, s i := by
  have h : ({a, b} : Finset (Fin n)) ⊆ X := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have := Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => hs j)
  rwa [Finset.sum_pair hab] at this

theorem absorb (s : Fin n → ℝ) (l : Fin n → Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    {a b : Fin n} (hab : a ≠ b) (t : ℝ) (ht0 : 0 ≤ t) (ht : 2 * t ≤ 2 * (s a + s b) - ∑ k, s k)
    (X : Finset (Fin n)) :
    ent (fun i => s i - ((if i = a then t else 0) + (if i = b then t else 0)))
        (fun i j => l i j + ((if i = a then (if j = b then t else 0) else 0)
                           + (if i = b then (if j = a then t else 0) else 0))) X
      = ent s l X := by
  have hW : ∑ i ∈ X, s i + ∑ i ∈ Xᶜ, s i = ∑ k, s k := Finset.sum_add_sum_compl X s
  simp only [ent, Finset.sum_sub_distrib, Finset.sum_add_distrib, ind_sum,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_compl]
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · have hp := pair_le s hs hab X ha hb
    simp only [ha, hb, if_true, not_true_eq_false, if_false]
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · simp only [ha, hb, if_true, not_true_eq_false, if_false, not_false_eq_true]
    rw [show ∑ i ∈ X, s i - (t + 0) = ∑ i ∈ X, s i - t by ring,
      show ∑ i ∈ Xᶜ, s i - (0 + t) = ∑ i ∈ Xᶜ, s i - t by ring, min_sub_sub_right]
    ring
  · simp only [ha, hb, if_true, not_true_eq_false, if_false, not_false_eq_true]
    rw [show ∑ i ∈ X, s i - (0 + t) = ∑ i ∈ X, s i - t by ring,
      show ∑ i ∈ Xᶜ, s i - (t + 0) = ∑ i ∈ Xᶜ, s i - t by ring, min_sub_sub_right]
    ring
  · have hp := pair_le s hs hab Xᶜ (by simpa using ha) (by simpa using hb)
    simp only [ha, hb, if_true, not_true_eq_false, if_false, not_false_eq_true]
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    ring


/-- T3 as a genuine second preimage: for 0 < t ≤ min(s a, s b) inside the heavy-pair range, the
new legs are nonnegative and differ from `s`. -/
theorem absorb_second (s : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) (t : ℝ) (ht0 : 0 < t)
    (hta : t ≤ s a) (htb : t ≤ s b) :
    (∀ i, 0 ≤ s i → 0 ≤ s i - ((if i = a then t else 0) + (if i = b then t else 0))) ∧
      (fun i => s i - ((if i = a then t else 0) + (if i = b then t else 0))) ≠ s := by
  constructor
  · intro i hi
    by_cases ha : i = a
    · subst ha; simp [hab]; linarith
    · by_cases hb : i = b
      · subst hb; simp [ha]; linarith
      · simp [ha, hb, hi]
  · intro h
    have := congrFun h a
    simp [hab] at this
    linarith

/-- Symmetrization of an upper-triangular terminal-edge table. -/
noncomputable def Lsym (l : Fin 5 → Fin 5 → NNReal) : Fin 5 → Fin 5 → ℝ :=
  fun i j => if i < j then (l i j : ℝ) else if j < i then (l j i : ℝ) else 0

lemma Lsym_symm (l : Fin 5 → Fin 5 → NNReal) (i j : Fin 5) : Lsym l i j = Lsym l j i := by
  unfold Lsym
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · subst h; simp
  · simp [h, not_lt.mpr h.le]

lemma sum_over {n : ℕ} (X : Finset (Fin n)) (f : Fin n → ℝ) :
    ∑ i ∈ X, f i = ∑ i, if i ∈ X then f i else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext; simp

lemma ent_univ {n : ℕ} (s : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (X : Finset (Fin n)) :
    ent s L X = (∑ i, ∑ j, if i ∈ X then (if j ∈ X then 0 else L i j) else 0)
      + min (∑ i, if i ∈ X then s i else 0) (∑ i, if i ∈ X then 0 else s i) := by
  unfold ent
  rw [sum_over X, sum_over X, sum_over Xᶜ]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    split_ifs
    · rw [sum_over Xᶜ]; apply Finset.sum_congr rfl; intro j _; by_cases hj : j ∈ X <;> simp [hj]
    · simp
  · congr 1; apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ X <;> simp [hi]

set_option maxHeartbeats 4000000 in
lemma bridge (s : Fin 5 → NNReal) (l : Fin 5 → Fin 5 → NNReal) (X : Finset (Fin 5))
    (hX : X ∈ ({{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4},
      {2, 3}, {2, 4}, {3, 4}} : Finset (Finset (Fin 5)))) :
    ent (fun i => (s i : ℝ)) (Lsym l) X = ((oneVertex s l).entropy X : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hX
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rw [region_0] | rw [region_1] | rw [region_2] | rw [region_3] | rw [region_4]
    | rw [region_01] | rw [region_02] | rw [region_03] | rw [region_04] | rw [region_12]
    | rw [region_13] | rw [region_14] | rw [region_23] | rw [region_24] | rw [region_34]
  all_goals
    rw [ent_univ]
    simp (config := {decide := true}) only [Fin.sum_univ_five, Lsym, Finset.mem_insert,
      Finset.mem_singleton, if_true, if_false, add_zero, zero_add]
    simp only [min_def]
    split_ifs <;> linarith

set_option maxHeartbeats 4000000 in
/-- `OneVertex.unique_in_chamber` re-derived from the general `unique_pair_light` (n = 5). -/
theorem unique_in_chamber' (s s' : Fin 5 → NNReal) (l l' : Fin 5 → Fin 5 → NNReal)
    (hC : ∀ i j, i ≠ j → 2 * (s i + s j) < ∑ k, s k)
    (h : EntropyEquiv (oneVertex s l) (oneVertex s' l')) :
    s = s' ∧ ∀ i j, i < j → l i j = l' i j := by
  have hE : ∀ X, X ∈ ({{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3},
      {1, 4}, {2, 3}, {2, 4}, {3, 4}} : Finset (Finset (Fin 5))) →
      ent (fun i => (s i : ℝ)) (Lsym l) X = ent (fun i => (s' i : ℝ)) (Lsym l') X := by
    intro X hX
    rw [bridge s l X hX, bridge s' l' X hX]
    exact congrArg (fun x : NNReal => (x : ℝ)) (h X)
  have hC' : ∀ i j, i ≠ j → 2 * ((s i : ℝ) + s j) < ∑ k, (s k : ℝ) := by
    intro i j hij
    have := hC i j hij
    exact_mod_cast this
  obtain ⟨hs, hl⟩ := unique_pair_light (n := 5) (by norm_num) _ _ _ _
    (fun i => (s i).2) (fun i => (s' i).2) (Lsym_symm l) (Lsym_symm l') hC'
    (by intro a; apply hE; fin_cases a <;> decide)
    (by intro a b hab; apply hE; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide)
  refine ⟨funext fun i => NNReal.coe_injective (congrFun hs i), fun i j hij => ?_⟩
  have := hl i j (ne_of_lt hij)
  simp only [Lsym, if_pos hij] at this
  exact NNReal.coe_injective this

/-- Non-vacuity at n = 6: the unit star is pair-light, so the hypotheses of T1 are satisfiable
(with s = s', l = l' = 0, and also any s', l' produced by the theorem's hypotheses). -/
example : ∀ i j : Fin 6, i ≠ j →
    2 * ((fun _ => (1 : ℝ)) i + (fun _ => (1 : ℝ)) j) < ∑ k : Fin 6, (fun _ => (1 : ℝ)) k := by
  intro i j _; simp; norm_num

example : (1 : Fin 6 → ℝ) = 1 ∧ ∀ i j : Fin 6, i ≠ j → (0 : ℝ) = 0 :=
  unique_pair_light (n := 6) (by norm_num) 1 1 (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro i j _; simp; norm_num) (fun _ => rfl) (fun _ _ _ => rfl)


end Emergence.Reconstruction.PairLight
