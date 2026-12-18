module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Combinatorics.Colex
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Emergence.Reconstruction

/-!
# EI-029 hierarchy: r(k, T) = T for every k ≥ 2, T ≥ 3 (cycle 10, P6, formalization worker)

Self-contained. Namespace `EI029` below is a VERBATIM copy of `EI029.lean` (sha256 40adf1cc…, job formal9-8),
lines 79–936 (its module docstring is replaced by this header; nothing in it is re-proved or changed).
New material is in namespace `EI029H` at the end.

## STATEMENT AUDIT (Lean ↔ `knowledge/conjectures/EI-H-1.yaml`, `experiments/EI-029-hierarchy-family/README.md`)

MODEL (EI-H-1 `family`, `observables`).
* k-interior-vertex model on terminals `Fin T`   ↔ `KModel k T` with legs `w : Fin k → Fin T → ℝ`, interior edges
  `c : Fin k → Fin k → ℝ`, terminal edges `lam : Fin T → Fin T → ℝ`.
* nonnegative weights (G_k(T))                    ↔ `Admissible G` (all three ≥ 0). Zero weights are allowed, so
  `{G | Admissible G}` with `k` vertices is G_{≤k}(T) in the EI-H-1 sense ("G_k with zero-weight edges allowed").
* partition P, interior assignment                ↔ labelling `f : Fin T → Fin m` (`[NeZero m]`), placement
  `π : Fin k → Fin m`.
* cut weight                                      ↔ `kcost G f π = Lam lam f + Σ_v Σ_t w v t [f t ≠ π v]
                                                      + ½ Σ_{v,v'} c v v' [π v ≠ π v']` (`Lam` is EI029's ½ Σ λ[≠]).
* M(P)                                            ↔ `KM G f = min_π kcost G f π`.
PARTITION ENCODING (audit).
* `KM_comp_le`: for admissible G and ANY `e : Fin m → Fin m'`, `KM G (e ∘ f) ≤ KM G f` (coarsening/relabelling
  never increases M).
* `KM_same_partition`: if `f t = f s ↔ f' t = f' s` for all t, s (same induced partition, possibly different m, m'
  and possibly non-surjective), then `KM G f = KM G f'`. Hence M is a function of the induced partition only, and a
  non-surjective labelling with m labels has the M-value of its partition (≤ m blocks).
* `AgreeUpTo r G G'` := `∀ m [NeZero m], m ≤ r → ∀ f : Fin T → Fin m, KM G f = KM G' f`.
  Faithfulness: every such f induces a partition with ≤ m ≤ r blocks; every partition with b ≤ r blocks (b ≥ 1 for
  T ≥ 1) is induced by a surjective labelling with m = b. With `KM_same_partition`, AgreeUpTo r ↔ "equal M on all
  partitions with ≤ r blocks" (the ↔ itself is a meta-level statement; partitions are not a Lean type here).
* `AgreeAll G G'` := `∀ m [NeZero m] f, KM G f = KM G' f` ("equal M on all partitions").
* `rArity k T` := `sInf {r | ∀ G G', Admissible G → Admissible G' → AgreeUpTo r G G' → AgreeAll G G'}` ↔ r(k,T).
RESULTS.
* `agreeUpTo_T_all` (upper bound, any k, T ≥ 1): AgreeUpTo T ⟹ AgreeAll (each labelling has the M-value of a
  labelling into `Fin T`).
* (O2) `embed2 k v0 v1 p q b`: the EI029 two-vertex model with λ = 0, placed on interior vertices v0 ≠ v1, every other
  interior vertex isolated with all weights 0 (`embed2_isolated`). `KM_embed2`: `KM (embed2 …) f = M p q b f`.
* (O3) `Bn_eps0` = EI029-REMAINING item 2 VERBATIM (ε ∈ (0, ½], injective f: M' = M + ε). `Bn_eps0_noninj`:
  for every ε ≥ 0 (in particular (0, ½]) and non-injective f, M' = M. (`hn : 1 ≤ n` is kept as in the registered
  statement although unused: for n = 0 the hypotheses on j are contradictory.)
* (O1) `hierarchy`: ∀ k ≥ 2, T ≥ 3, ∃ admissible G, G' : KModel k T with AgreeUpTo (T − 1) G G' and ¬ AgreeAll G G'.
  Witness: B_{T−2} (h = 0, g = 1, j = 2, ε = ½) embedded by `embed2`. `hierarchy_sharp`: same pair, ¬ AgreeUpTo T.
  `rArity_eq`: rArity k T = T for k ≥ 2, T ≥ 3 (EI-H-1 status line "r(k,T) = T").
NEGATIVE CONTROLS.
* `NC_eps_sharp`: for B_1 (T = 3), j = 2 and EVERY ε > ½, on the finest partition `M' ≠ M + ε` (ε₀ = ½ is optimal).
* `NC_pad_nonzero`: a padding vertex with a nonzero leg (k = 3, T = 2, legs 1, 1 on vertex 2, all else 0) changes M on
  the finest partition (KM = 1 ≥ … vs. 0 for the two-vertex zero model = `KM (embed2 3 0 1 0 0 0)`).
* `NC_agreeUpTo_two`: the k = 2 hierarchy pair at T = 3 does NOT satisfy AgreeUpTo 3 (bound T − 1 cannot be raised).
NOT FORMALIZED: open-set robustness (README "Robustness"); general padding G_{k'} ↪ G_k for arbitrary k'-models
(only the two-vertex embedding is proved; it is all the lower bound needs, and the upper bound holds for every
admissible k-model, so rArity does not depend on it). See EI029Hierarchy-REMAINING.md.
-/

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EI029

/-! ## Generic finite-minimum lemmas (reusable) -/

section MinLemmas

variable {ι : Type*} [Fintype ι] [Nonempty ι]

lemma inf'_eq_at (c : ι → ℝ) (i0 : ι) (h : ∀ i, c i0 ≤ c i) :
    univ.inf' univ_nonempty c = c i0 :=
  le_antisymm (inf'_le _ (mem_univ _)) (le_inf' _ _ fun i _ => h i)

/-- L3: if every placement whose value changes is dominated, before and after the change, by an unchanged
placement whose value is at most its old value, then the minimum is unchanged (either sign of change). -/
theorem inf'_eq_of_dominated (c c' : ι → ℝ)
    (h : ∀ i, c' i ≠ c i → ∃ k, c' k = c k ∧ c k ≤ c i ∧ c k ≤ c' i) :
    univ.inf' univ_nonempty c' = univ.inf' univ_nonempty c := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ c univ_nonempty
  have hc : univ.inf' univ_nonempty c = c i := inf'_eq_at c i fun j => hi j (mem_univ j)
  rw [hc]
  apply le_antisymm
  · by_cases hci : c' i = c i
    · have : univ.inf' univ_nonempty c' ≤ c' i := inf'_le _ (mem_univ i)
      linarith
    · obtain ⟨k, hk1, hk2, -⟩ := h i hci
      have : univ.inf' univ_nonempty c' ≤ c' k := inf'_le _ (mem_univ k)
      linarith
  · refine le_inf' _ _ fun j _ => ?_
    by_cases hcj : c' j = c j
    · rw [hcj]; exact hi j (mem_univ j)
    · obtain ⟨k, -, -, hk3⟩ := h j hcj
      exact (hi k (mem_univ k)).trans hk3

/-- L3': a minimizer `i0` of `c` whose value rises by `ε`, while every other new value is `≥ c i0 + ε`. -/
theorem inf'_eq_shift (c c' : ι → ℝ) (i0 : ι) (ε : ℝ)
    (h0 : c' i0 = c i0 + ε) (hmin : ∀ i, c i0 ≤ c i) (hrest : ∀ i, i ≠ i0 → c i0 + ε ≤ c' i) :
    univ.inf' univ_nonempty c' = univ.inf' univ_nonempty c + ε := by
  rw [inf'_eq_at c i0 hmin, ← h0]
  apply inf'_eq_at c' i0
  intro i
  by_cases hi : i = i0
  · subst hi; exact le_rfl
  · rw [h0]; exact hrest i hi

theorem inf'_add_const (c : ι → ℝ) (a : ℝ) :
    univ.inf' univ_nonempty (fun i => a + c i) = a + univ.inf' univ_nonempty c := by
  obtain ⟨i, -, hi⟩ := exists_min_image univ c univ_nonempty
  rw [inf'_eq_at c i fun j => hi j (mem_univ j)]
  exact inf'_eq_at (fun i => a + c i) i fun j => by simpa using hi j (mem_univ j)

end MinLemmas

/-- Finitely many strict inequalities hold with a uniform positive slack (reusable). -/
theorem exists_slack {ι : Type*} [Fintype ι] (P : ι → Prop) (G : ι → ℝ) (h : ∀ i, P i → 0 < G i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ i, P i → κ ≤ G i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · refine ⟨univ.inf' univ_nonempty (fun i => if P i then G i else 1), ?_, ?_⟩
    · rw [lt_inf'_iff]
      intro i _
      split_ifs with hp
      · exact h i hp
      · exact one_pos
    · intro i hp
      have : univ.inf' univ_nonempty (fun i => if P i then G i else 1) ≤ (if P i then G i else 1) :=
        inf'_le _ (mem_univ i)
      rwa [ite_eq_left hp] at this

/-! ## The two-vertex model -/

section Model

variable {T m : ℕ}

/-- Indicator of inequality, `[a ≠ b]`. -/
noncomputable def neI {α : Type*} [DecidableEq α] (a b : α) : ℝ := if a = b then 0 else 1

/-- Cost of the placement `v₁ ∈ block AB.1`, `v₂ ∈ block AB.2` (λ omitted, see `ML`). -/
noncomputable def cost (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (AB : Fin m × Fin m) : ℝ :=
  ∑ t, p t * neI (f t) AB.1 + ∑ t, q t * neI (f t) AB.2 + b * neI AB.1 AB.2

/-- `M(P)`: minimum over the placements of the two interior vertices. -/
noncomputable def M [NeZero m] (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (cost p q b f)

/-- Terminal–terminal cut `Λ(P) = ½ Σ_{t,u} λ_tu [f t ≠ f u]`. -/
noncomputable def Lam (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin m) : ℝ :=
  (1 / 2 : ℝ) * ∑ t, ∑ s, lam t s * neI (f t) (f s)

/-- `M(P)` including the terminal edges λ. -/
noncomputable def ML [NeZero m] (p q : Fin T → ℝ) (b : ℝ) (lam : Fin T → Fin T → ℝ)
    (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (fun AB => Lam lam f + cost p q b f AB)

theorem ML_eq [NeZero m] (p q : Fin T → ℝ) (b : ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin m) :
    ML p q b lam f = Lam lam f + M p q b f :=
  inf'_add_const _ _

/-- Corollary 1.1: λ is irrelevant to every change of `M` in the `(p, q, b)` coordinates. -/
theorem ML_pert_sub [NeZero m] (p q p' q' : Fin T → ℝ) (b b' : ℝ) (lam : Fin T → Fin T → ℝ)
    (f : Fin T → Fin m) :
    ML p' q' b' lam f - ML p q b lam f = M p' q' b' f - M p q b f := by
  rw [ML_eq, ML_eq]; ring

/-- Block sum `w(A) = Σ_{f t = A} w t`. -/
noncomputable def blk (w : Fin T → ℝ) (f : Fin T → Fin m) (A : Fin m) : ℝ :=
  ∑ t ∈ univ.filter (fun t => f t = A), w t

lemma sum_mul_neI (w : Fin T → ℝ) (f : Fin T → Fin m) (A : Fin m) :
    ∑ t, w t * neI (f t) A = ∑ t, w t - blk w f A := by
  unfold blk neI
  rw [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> ring

lemma cost_eq (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (A B : Fin m) :
    cost p q b f (A, B) = (∑ t, p t - blk p f A) + (∑ t, q t - blk q f B) + b * neI A B := by
  simp only [cost, sum_mul_neI]

lemma cost_together (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (A : Fin m) :
    cost p q b f (A, A) = ∑ t, p t + ∑ t, q t - (blk p f A + blk q f A) := by
  rw [cost_eq]; simp only [neI, ite_true]; ring

lemma cost_sep (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) {A B : Fin m} (hAB : A ≠ B) :
    cost p q b f (A, B) = ∑ t, p t + ∑ t, q t - (blk p f A + blk q f B - b) := by
  rw [cost_eq]; simp only [neI, ite_eq_right hAB]; ring

/-- Lemma 1.3 (additive form), first inequality. -/
theorem sep_ineq_A (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) {A B : Fin m} (hAB : A ≠ B) :
    cost p q b f (A, B) - cost p q b f (A, A) = blk q f A - blk q f B + b := by
  rw [cost_sep p q b f hAB, cost_together]; ring

/-- Lemma 1.3 (additive form), second inequality. -/
theorem sep_ineq_B (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) {A B : Fin m} (hAB : A ≠ B) :
    cost p q b f (A, B) - cost p q b f (B, B) = blk p f B - blk p f A + b := by
  rw [cost_sep p q b f hAB, cost_together]; ring

/-- `w + ε e_j`. -/
noncomputable def bump (j : Fin T) (ε : ℝ) (w : Fin T → ℝ) : Fin T → ℝ :=
  fun t => w t + if t = j then ε else 0

/-- Lemma 1.2 (C-VIS), general form: valid for every `p, q, b`. -/
theorem cost_pert (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (j : Fin T) (ε : ℝ)
    (AB : Fin m × Fin m) :
    cost (bump j ε p) (bump j (-ε) q) (b + ε) f AB - cost p q b f AB
      = ε * (neI (f j) AB.1 - neI (f j) AB.2 + neI AB.1 AB.2) := by
  unfold cost bump
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

lemma pert_together (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (j : Fin T) (ε : ℝ) (A : Fin m) :
    cost (bump j ε p) (bump j (-ε) q) (b + ε) f (A, A) = cost p q b f (A, A) := by
  have := cost_pert p q b f j ε (A, A)
  simp only [neI, ite_true] at this
  linarith

lemma pert_jA (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (j : Fin T) (ε : ℝ) {A B : Fin m}
    (hAB : A ≠ B) (hj : f j = A) :
    cost (bump j ε p) (bump j (-ε) q) (b + ε) f (A, B) = cost p q b f (A, B) := by
  have := cost_pert p q b f j ε (A, B)
  have hjB : f j ≠ B := hj ▸ hAB
  simp only [neI, ite_eq_left hj, ite_eq_right hjB, ite_eq_right hAB] at this
  linarith

lemma pert_vis (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m) (j : Fin T) (ε : ℝ) {A B : Fin m}
    (hAB : A ≠ B) (hj : f j ≠ A) :
    cost (bump j ε p) (bump j (-ε) q) (b + ε) f (A, B)
      = cost p q b f (A, B) + ε * (1 + if f j = B then 1 else 0) := by
  have := cost_pert p q b f j ε (A, B)
  simp only [neI, ite_eq_right hj, ite_eq_right hAB] at this
  split_ifs at this ⊢ <;> linarith

/-- Partitions with fewer than `T` blocks are exactly the non-injective labellings. -/
theorem noninj_iff_card_lt (f : Fin T → Fin m) :
    ¬ Function.Injective f ↔ (univ.image f).card < T := by
  have hle : (univ.image f).card ≤ T := (card_image_le).trans (by simp)
  have hiff : (univ.image f).card = T ↔ Function.Injective f := by
    have := card_image_iff (s := (univ : Finset (Fin T))) (f := f)
    rw [card_univ, Fintype.card_fin, coe_univ, Set.injOn_univ] at this
    exact this
  constructor
  · intro hf; exact lt_of_le_of_ne hle (fun h => hf (hiff.1 h))
  · intro hlt hf; exact absurd (hiff.2 hf) hlt.ne

lemma blk_add (w w' : Fin T → ℝ) (f : Fin T → Fin m) (A : Fin m) :
    blk w f A + blk w' f A = blk (fun t => w t + w' t) f A := by
  unfold blk; rw [← sum_add_distrib]

lemma blk_pair_le (w : Fin T → ℝ) (hw : ∀ t, 0 ≤ w t) (f : Fin T → Fin m) (C : Fin m)
    {t1 t2 : Fin T} (h12 : t1 ≠ t2) (h1 : f t1 = C) (h2 : f t2 = C) :
    w t1 + w t2 ≤ blk w f C := by
  unfold blk
  have hs : ({t1, t2} : Finset (Fin T)) ⊆ univ.filter (fun t => f t = C) := by
    intro t ht
    rw [mem_insert, mem_singleton] at ht
    rw [mem_filter]
    rcases ht with rfl | rfl
    · exact ⟨mem_univ _, h1⟩
    · exact ⟨mem_univ _, h2⟩
  have := sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => hw t)
  rwa [sum_pair h12] at this

/-- For an injective labelling every block is empty or a singleton. -/
lemma blk_inj (f : Fin T → Fin m) (hf : Function.Injective f) (A : Fin m) :
    (∀ w : Fin T → ℝ, blk w f A = 0) ∨ ∃ t, f t = A ∧ ∀ w : Fin T → ℝ, blk w f A = w t := by
  by_cases hA : ∃ t, f t = A
  · obtain ⟨t, ht⟩ := hA
    right
    refine ⟨t, ht, fun w => ?_⟩
    have hfil : univ.filter (fun s => f s = A) = {t} := by
      ext s
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, hs⟩; exact hf (hs.trans ht.symm)
      · rintro rfl; exact ⟨mem_univ _, ht⟩
    unfold blk; rw [hfil, sum_singleton]
  · left
    intro w
    unfold blk
    refine sum_eq_zero fun s hs => ?_
    rw [mem_filter] at hs
    exact absurd ⟨s, hs.2⟩ hA

end Model

/-! ## The EI-029 instance -/

section Instance

variable {T m : ℕ}

/-- Leg profile: `H` at the terminal `a`, `u/2` on X = `{t ≠ h, g}`, 0 elsewhere. -/
noncomputable def legI (a h g : Fin T) (u : Fin T → ℝ) (H : ℝ) (t : Fin T) : ℝ :=
  (if t = a then H else 0) + (if t ≠ h ∧ t ≠ g then u t / 2 else 0)

/-- Legs of v₁: `p_h = H = b + μ`, `p_g = 0`, `p_x = u_x/2`. -/
noncomputable def pI (h g : Fin T) (u : Fin T → ℝ) (b μ : ℝ) : Fin T → ℝ := legI h h g u (b + μ)

/-- Legs of v₂: `q_h = 0`, `q_g = H = b + μ`, `q_x = u_x/2`. -/
noncomputable def qI (h g : Fin T) (u : Fin T → ℝ) (b μ : ℝ) : Fin T → ℝ := legI g h g u (b + μ)

/-- `Y = A ∩ X`. -/
def Ys (h g : Fin T) (f : Fin T → Fin m) (A : Fin m) : Finset (Fin T) :=
  univ.filter (fun t => f t = A ∧ t ≠ h ∧ t ≠ g)

/-- (a) -/
def HypA (h g : Fin T) (u : Fin T → ℝ) (S : ℝ) : Prop := ∀ t, t ≠ h → t ≠ g → u t < S

/-- (b) with slack κ (README strict (b) is `κ = 0`). -/
def HypB (h g : Fin T) (u : Fin T → ℝ) (S κ : ℝ) : Prop :=
  ∀ x y, x ≠ h → x ≠ g → y ≠ h → y ≠ g → x ≠ y → S + κ < u x + u y

/-- (c) with slack κ (README strict (c) is `κ = 0`). -/
def HypC (h g : Fin T) (u : Fin T → ℝ) (μ κ : ℝ) : Prop :=
  ∀ Y Z : Finset (Fin T), Disjoint Y Z → (∀ t ∈ Y, t ≠ h ∧ t ≠ g) → (∀ t ∈ Z, t ≠ h ∧ t ≠ g) →
    (Y.Nonempty ∨ Z.Nonempty) → 2 * μ + 2 * κ < |∑ t ∈ Y, u t - ∑ t ∈ Z, u t|

variable {h g : Fin T} {u : Fin T → ℝ} {b μ : ℝ}

lemma blk_legI (a : Fin T) (H : ℝ) (ha : ¬ (a ≠ h ∧ a ≠ g)) (f : Fin T → Fin m) (A : Fin m) :
    blk (legI a h g u H) f A = (if f a = A then H else 0) + (∑ t ∈ Ys h g f A, u t) / 2 := by
  have e1 : (if f a = A then H else 0) = ∑ t, if t = a then (if f t = A then H else 0) else 0 := by
    simp
  unfold blk Ys
  rw [e1, sum_filter, sum_filter, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold legI
  by_cases hta : t = a
  · have ha' : ¬ (t ≠ h ∧ t ≠ g) := by rw [hta]; exact ha
    rw [ite_eq_left hta, ite_eq_left hta, ite_eq_right ha', ite_eq_right (fun hh : f t = A ∧ t ≠ h ∧ t ≠ g => ha' hh.2)]
    split_ifs <;> ring
  · rw [ite_eq_right hta, ite_eq_right hta]
    by_cases h1 : f t = A
    · by_cases h2 : t ≠ h ∧ t ≠ g
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hh : f t = A ∧ t ≠ h ∧ t ≠ g => h2 hh.2)]; ring
    · rw [ite_eq_right h1, ite_eq_right (fun hh : f t = A ∧ t ≠ h ∧ t ≠ g => h1 hh.1)]; ring

lemma blk_pI (f : Fin T → Fin m) (A : Fin m) :
    blk (pI h g u b μ) f A = (if f h = A then b + μ else 0) + (∑ t ∈ Ys h g f A, u t) / 2 :=
  blk_legI h _ (fun hh => hh.1 rfl) f A

lemma blk_qI (f : Fin T → Fin m) (A : Fin m) :
    blk (qI h g u b μ) f A = (if f g = A then b + μ else 0) + (∑ t ∈ Ys h g f A, u t) / 2 :=
  blk_legI g _ (fun hh => hh.2 rfl) f A

lemma pI_h : pI h g u b μ h = b + μ := by simp [pI, legI]
lemma pI_g (hgh : h ≠ g) : pI h g u b μ g = 0 := by simp [pI, legI, hgh.symm]
lemma pI_x {t : Fin T} (h1 : t ≠ h) (h2 : t ≠ g) : pI h g u b μ t = u t / 2 := by
  simp [pI, legI, h1, h2]
lemma qI_h (hgh : h ≠ g) : qI h g u b μ h = 0 := by simp [qI, legI, hgh]
lemma qI_g : qI h g u b μ g = b + μ := by simp [qI, legI]
lemma qI_x {t : Fin T} (h1 : t ≠ h) (h2 : t ≠ g) : qI h g u b μ t = u t / 2 := by
  simp [qI, legI, h1, h2]

lemma legI_nonneg (a : Fin T) (H : ℝ) (hH : 0 ≤ H) (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t) (t : Fin T) :
    0 ≤ legI a h g u H t := by
  unfold legI
  have h1 : 0 ≤ (if t = a then H else 0) := by split_ifs <;> linarith
  have h2 : 0 ≤ (if t ≠ h ∧ t ≠ g then u t / 2 else 0) := by
    split_ifs with hx
    · linarith [hu t hx.1 hx.2]
    · exact le_refl 0
  linarith

lemma ite_bounds (P : Prop) [Decidable P] (H : ℝ) (hH : 0 ≤ H) :
    0 ≤ (if P then H else 0) ∧ (if P then H else 0) ≤ H := by
  split_ifs <;> constructor <;> linarith

/-- STEP 1 (combinatorial core). A separated placement that is within `κ` of every together-placement forces
`A = {h}`, `B = {g}` and the finest partition. -/
theorem sep_forces_finest (hgh : h ≠ g) (hμ : 0 < μ) {κ : ℝ} (hκ : 0 ≤ κ) (hb : μ + 2 * κ < b)
    (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (hB : HypB h g u (b + 2 * μ) κ) (hC : HypC h g u μ κ)
    (f : Fin T → Fin m) {A B : Fin m} (hAB : A ≠ B)
    (hle : ∀ C, cost (pI h g u b μ) (qI h g u b μ) b f (A, B)
                  ≤ cost (pI h g u b μ) (qI h g u b μ) b f (C, C) + κ) :
    f h = A ∧ f g = B ∧ (∀ t, t ≠ h → t ≠ g → f t ≠ A ∧ f t ≠ B) ∧ Function.Injective f := by
  set p := pI h g u b μ with hp
  set q := qI h g u b μ with hq
  have hH : 0 ≤ b + μ := by linarith
  -- Lemma 1.3 at C = A and C = B
  have i1 : blk q f A - blk q f B + b ≤ κ := by
    have := sep_ineq_A p q b f hAB; linarith [hle A]
  have i2 : blk p f B - blk p f A + b ≤ κ := by
    have := sep_ineq_B p q b f hAB; linarith [hle B]
  rw [hq, blk_qI, blk_qI] at i1
  rw [hp, blk_pI, blk_pI] at i2
  set a1 := ∑ t ∈ Ys h g f A, u t
  set a2 := ∑ t ∈ Ys h g f B, u t
  obtain ⟨gA0, gA1⟩ := ite_bounds (f g = A) (b + μ) hH
  obtain ⟨gB0, gB1⟩ := ite_bounds (f g = B) (b + μ) hH
  obtain ⟨hA0, hA1⟩ := ite_bounds (f h = A) (b + μ) hH
  obtain ⟨hB0, hB1⟩ := ite_bounds (f h = B) (b + μ) hH
  -- β = 2: h ∈ A and g ∈ B
  have fhA : f h = A := by
    by_contra hne
    rw [ite_eq_right hne] at i2
    linarith
  have fgB : f g = B := by
    by_contra hne
    rw [ite_eq_right hne] at i1
    linarith
  rw [ite_eq_left fhA, ite_eq_right (fun e => hAB (fhA.symm.trans e))] at i2
  rw [ite_eq_left fgB, ite_eq_right (fun e => hAB (e.symm.trans fgB))] at i1
  -- |u(Y) − u(Z)| ≤ 2μ + 2κ, so Y = Z = ∅ by (c)
  have habs : |a1 - a2| ≤ 2 * μ + 2 * κ := by
    rw [abs_le]; constructor <;> linarith
  have hYZ : ¬ ((Ys h g f A).Nonempty ∨ (Ys h g f B).Nonempty) := by
    intro hne
    have hdisj : Disjoint (Ys h g f A) (Ys h g f B) := by
      rw [disjoint_left]
      intro t htA htB
      simp only [Ys, mem_filter] at htA htB
      exact hAB (htA.2.1.symm.trans htB.2.1)
    have hmemA : ∀ t ∈ Ys h g f A, t ≠ h ∧ t ≠ g := by
      intro t ht; simp only [Ys, mem_filter] at ht; exact ht.2.2
    have hmemB : ∀ t ∈ Ys h g f B, t ≠ h ∧ t ≠ g := by
      intro t ht; simp only [Ys, mem_filter] at ht; exact ht.2.2
    have := hC _ _ hdisj hmemA hmemB hne
    linarith
  push Not at hYZ
  obtain ⟨hYA, hYB⟩ := hYZ
  have hX : ∀ t, t ≠ h → t ≠ g → f t ≠ A ∧ f t ≠ B := by
    intro t h1 h2
    constructor
    · intro hft
      have : t ∈ Ys h g f A := by simp only [Ys, mem_filter]; exact ⟨mem_univ _, hft, h1, h2⟩
      rw [hYA] at this; exact absurd this (notMem_empty t)
    · intro hft
      have : t ∈ Ys h g f B := by simp only [Ys, mem_filter]; exact ⟨mem_univ _, hft, h1, h2⟩
      rw [hYB] at this; exact absurd this (notMem_empty t)
  refine ⟨fhA, fgB, hX, ?_⟩
  -- injectivity: two X-terminals in one block C would give w(C) > S + κ
  intro t1 t2 heq
  by_contra hne
  have key : ∀ t, t ≠ h → t ≠ g → ∀ s, s ≠ t → f s = f t → (s ≠ h ∧ s ≠ g) := by
    intro t ht1 ht2 s hst hfs
    constructor
    · rintro rfl; exact (hX t ht1 ht2).1 (hfs.symm.trans fhA)
    · rintro rfl; exact (hX t ht1 ht2).2 (hfs.symm.trans fgB)
  have both : (t1 ≠ h ∧ t1 ≠ g) ∧ (t2 ≠ h ∧ t2 ≠ g) := by
    by_cases h1 : t1 ≠ h ∧ t1 ≠ g
    · exact ⟨h1, key t1 h1.1 h1.2 t2 (Ne.symm hne) heq.symm⟩
    · by_cases h2 : t2 ≠ h ∧ t2 ≠ g
      · exact ⟨key t2 h2.1 h2.2 t1 hne heq, h2⟩
      · exfalso
        have c1 : t1 = h ∨ t1 = g := by tauto
        have c2 : t2 = h ∨ t2 = g := by tauto
        rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl
        · exact hne rfl
        · exact hAB (fhA.symm.trans (heq.trans fgB))
        · exact hAB (fhA.symm.trans (heq.symm.trans fgB))
        · exact hne rfl
  obtain ⟨⟨a1h, a1g⟩, ⟨a2h, a2g⟩⟩ := both
  have hpq_nonneg : ∀ t, 0 ≤ p t + q t := fun t =>
    add_nonneg (legI_nonneg h _ hH hu t) (legI_nonneg g _ hH hu t)
  have hw := blk_pair_le (fun t => p t + q t) hpq_nonneg f (f t1) hne rfl heq.symm
  rw [← blk_add] at hw
  have hv1 : p t1 + q t1 = u t1 := by rw [hp, hq, pI_x a1h a1g, qI_x a1h a1g]; ring
  have hv2 : p t2 + q t2 = u t2 := by rw [hp, hq, pI_x a2h a2g, qI_x a2h a2g]; ring
  have hc := hle (f t1)
  rw [cost_sep p q b f hAB, cost_together] at hc
  have hpA : blk p f A = b + μ := by
    rw [hp, blk_pI, ite_eq_left fhA, hYA, sum_empty]; ring
  have hqB : blk q f B = b + μ := by
    rw [hq, blk_qI, ite_eq_left fgB, hYB, sum_empty]; ring
  have hb2 := hB t1 t2 a1h a1g a2h a2g hne
  linarith

/-- PART 1 with explicit slack: for every `ε ≥ −κ/2` and every non-injective labelling, `M` is unchanged. -/
theorem EI029_part1_slack [NeZero m] (hgh : h ≠ g) (hμ : 0 < μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : μ + 2 * κ < b) (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (hB : HypB h g u (b + 2 * μ) κ) (hC : HypC h g u μ κ)
    (j : Fin T) {ε : ℝ} (hε : -κ ≤ 2 * ε) (f : Fin T → Fin m) (hf : ¬ Function.Injective f) :
    M (bump j ε (pI h g u b μ)) (bump j (-ε) (qI h g u b μ)) (b + ε) f
      = M (pI h g u b μ) (qI h g u b μ) b f := by
  unfold M
  apply inf'_eq_of_dominated
  rintro ⟨A, B⟩ hne
  have hAB : A ≠ B := by
    rintro rfl; exact hne (pert_together _ _ _ _ _ _ _)
  have hjA : f j ≠ A := fun hj => hne (pert_jA _ _ _ _ _ _ hAB hj)
  have hex : ∃ C, cost (pI h g u b μ) (qI h g u b μ) b f (C, C) + κ
      < cost (pI h g u b μ) (qI h g u b μ) b f (A, B) := by
    by_contra hcon
    push Not at hcon
    exact hf (sep_forces_finest hgh hμ hκ hb hu hB hC f hAB hcon).2.2.2
  obtain ⟨C, hC'⟩ := hex
  refine ⟨(C, C), pert_together _ _ _ _ _ _ _, by linarith, ?_⟩
  rw [pert_vis _ _ _ _ _ _ hAB hjA]
  have : -κ ≤ ε * (1 + if f j = B then 1 else 0) := by
    split_ifs
    · linarith
    · linarith
  linarith

/-- PART 1 (README form): strict (b), (c) and `b > μ > 0` give a two-sided neighbourhood `ε ≥ −ε₁`. -/
theorem EI029_part1 (hgh : h ≠ g) (hμ : 0 < μ) (hb : μ < b)
    (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (hB : HypB h g u (b + 2 * μ) 0) (hC : HypC h g u μ 0) (j : Fin T) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, -ε₁ ≤ ε → ∀ (m : ℕ) [NeZero m] (f : Fin T → Fin m),
      ¬ Function.Injective f →
      M (bump j ε (pI h g u b μ)) (bump j (-ε) (qI h g u b μ)) (b + ε) f
        = M (pI h g u b μ) (qI h g u b μ) b f := by
  obtain ⟨κb, hκb, hκb'⟩ := exists_slack (ι := Fin T × Fin T)
    (fun xy => xy.1 ≠ h ∧ xy.1 ≠ g ∧ xy.2 ≠ h ∧ xy.2 ≠ g ∧ xy.1 ≠ xy.2)
    (fun xy => u xy.1 + u xy.2 - (b + 2 * μ))
    (fun xy hxy => by have := hB xy.1 xy.2 hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2.1 hxy.2.2.2.2; linarith)
  obtain ⟨κc, hκc, hκc'⟩ := exists_slack (ι := Finset (Fin T) × Finset (Fin T))
    (fun YZ => Disjoint YZ.1 YZ.2 ∧ (∀ t ∈ YZ.1, t ≠ h ∧ t ≠ g) ∧ (∀ t ∈ YZ.2, t ≠ h ∧ t ≠ g) ∧
      (YZ.1.Nonempty ∨ YZ.2.Nonempty))
    (fun YZ => |∑ t ∈ YZ.1, u t - ∑ t ∈ YZ.2, u t| - 2 * μ)
    (fun YZ hYZ => by have := hC YZ.1 YZ.2 hYZ.1 hYZ.2.1 hYZ.2.2.1 hYZ.2.2.2; linarith)
  set κ := min (min (κb / 2) (κc / 4)) ((b - μ) / 4) with hκdef
  have hκ0 : 0 < κ := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hκ1 : κ ≤ κb / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ κc / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hκ3 : κ ≤ (b - μ) / 4 := min_le_right _ _
  have hB' : HypB h g u (b + 2 * μ) κ := by
    intro x y h1 h2 h3 h4 h5
    have := hκb' (x, y) ⟨h1, h2, h3, h4, h5⟩
    simp only at this; linarith
  have hC' : HypC h g u μ κ := by
    intro Y Z h1 h2 h3 h4
    have := hκc' (Y, Z) ⟨h1, h2, h3, h4⟩
    simp only at this; linarith
  refine ⟨κ / 2, by linarith, fun ε hε m _ f hf => ?_⟩
  exact EI029_part1_slack hgh hμ hκ0.le (by linarith) hu hB' hC' j (by linarith) f hf

/-- PART 2: on the finest partition (injective labelling) `M` rises by exactly `ε` for `0 < ε ≤ ε₀`. -/
theorem EI029_part2 [NeZero m] (hgh : h ≠ g) (hμ : 0 < μ) (hb : μ < b)
    (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (j : Fin T) (hjh : j ≠ h) (hjg : j ≠ g) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ μ) (hε2 : ∀ t, t ≠ h → t ≠ g → ε ≤ b + 2 * μ - u t)
    (hε3 : ε ≤ b + 2 * μ - u j / 2 - μ)
    (f : Fin T → Fin m) (hf : Function.Injective f) :
    M (bump j ε (pI h g u b μ)) (bump j (-ε) (qI h g u b μ)) (b + ε) f
      = M (pI h g u b μ) (qI h g u b μ) b f + ε := by
  set p := pI h g u b μ with hp
  set q := qI h g u b μ with hq
  have hfhg : f h ≠ f g := fun e => hgh (hf e)
  have hjh' : f j ≠ f h := fun e => hjh (hf e)
  have hjg' : f j ≠ f g := fun e => hjg (hf e)
  -- per-terminal bounds
  have hH : 0 ≤ b + μ := by linarith
  have tb : ∀ t, p t ≤ b + μ ∧ q t ≤ b + μ ∧ p t + q t ≤ b + 2 * μ - ε := by
    intro t
    by_cases th : t = h
    · rw [th, hp, hq, pI_h, qI_h hgh]; refine ⟨le_refl _, hH, ?_⟩; linarith
    · by_cases tg : t = g
      · rw [tg, hp, hq, pI_g hgh, qI_g]; refine ⟨hH, le_refl _, ?_⟩; linarith
      · rw [hp, hq, pI_x th tg, qI_x th tg]
        have := hε2 t th tg
        refine ⟨by linarith, by linarith, by linarith⟩
  -- per-block bounds
  have bb : ∀ A, blk p f A ≤ b + μ ∧ blk q f A ≤ b + μ ∧ blk p f A + blk q f A ≤ b + 2 * μ - ε := by
    intro A
    rcases blk_inj f hf A with h0 | ⟨t, -, ht⟩
    · rw [h0 p, h0 q]; refine ⟨hH, hH, by linarith⟩
    · rw [ht p, ht q]; exact tb t
  have hpj : blk p f (f j) = u j / 2 := by
    rcases blk_inj f hf (f j) with h0 | ⟨t, ht, ht'⟩
    · have := h0 (fun s => if s = j then 1 else 0)
      unfold blk at this
      rw [sum_eq_single_of_mem j (by simp) (fun s _ hs => by simp [hs])] at this
      simp at this
    · rw [ht' p, hf ht, hp, pI_x hjh hjg]
  have hph : blk p f (f h) = b + μ := by
    rcases blk_inj f hf (f h) with h0 | ⟨t, ht, ht'⟩
    · have := h0 (fun s => if s = h then 1 else 0)
      unfold blk at this
      rw [sum_eq_single_of_mem h (by simp) (fun s _ hs => by simp [hs])] at this
      simp at this
    · rw [ht' p, hf ht, hp, pI_h]
  have hqg : blk q f (f g) = b + μ := by
    rcases blk_inj f hf (f g) with h0 | ⟨t, ht, ht'⟩
    · have := h0 (fun s => if s = g then 1 else 0)
      unfold blk at this
      rw [sum_eq_single_of_mem g (by simp) (fun s _ hs => by simp [hs])] at this
      simp at this
    · rw [ht' q, hf ht, hq, qI_g]
  have c0 : cost p q b f (f h, f g) = ∑ t, p t + ∑ t, q t - (b + 2 * μ) := by
    rw [cost_sep p q b f hfhg, hph, hqg]; ring
  unfold M
  apply inf'_eq_shift _ _ (f h, f g) ε
  · rw [pert_vis p q b f j ε hfhg hjh', ite_eq_right hjg']; ring
  · rintro ⟨A, B⟩
    rw [c0]
    by_cases hAB : A = B
    · rw [hAB, cost_together]; linarith [(bb B).2.2]
    · rw [cost_sep p q b f hAB]; linarith [(bb A).1, (bb B).2.1]
  · rintro ⟨A, B⟩ -
    rw [c0]
    by_cases hAB : A = B
    · rw [hAB, pert_together, cost_together]; linarith [(bb B).2.2]
    · by_cases hjA : f j = A
      · rw [pert_jA p q b f j ε hAB hjA, cost_sep p q b f hAB, ← hjA, hpj]
        linarith [(bb B).2.1]
      · rw [pert_vis p q b f j ε hAB hjA, cost_sep p q b f hAB]
        have : ε ≤ ε * (1 + if f j = B then 1 else 0) := by split_ifs <;> linarith
        linarith [(bb A).1, (bb B).2.1]

/-- MAIN: one `ε₀ > 0` such that for all `0 < ε ≤ ε₀` the perturbed model agrees with the original on every
partition with fewer than `T` blocks and differs (by exactly `ε`) on the finest one. -/
theorem EI029_main (hgh : h ≠ g) (hμ : 0 < μ) (hb : μ < b)
    (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (hA : HypA h g u (b + 2 * μ)) (hB : HypB h g u (b + 2 * μ) 0) (hC : HypC h g u μ 0)
    (j : Fin T) (hjh : j ≠ h) (hjg : j ≠ g) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (m : ℕ) [NeZero m] (f : Fin T → Fin m),
      (¬ Function.Injective f →
        M (bump j ε (pI h g u b μ)) (bump j (-ε) (qI h g u b μ)) (b + ε) f
          = M (pI h g u b μ) (qI h g u b μ) b f) ∧
      (Function.Injective f →
        M (bump j ε (pI h g u b μ)) (bump j (-ε) (qI h g u b μ)) (b + ε) f
          = M (pI h g u b μ) (qI h g u b μ) b f + ε) := by
  obtain ⟨κa, hκa, hκa'⟩ := exists_slack (ι := Fin T) (fun t => t ≠ h ∧ t ≠ g)
    (fun t => b + 2 * μ - u t) (fun t ht => by have := hA t ht.1 ht.2; linarith)
  have hj2 : 0 < b + 2 * μ - u j / 2 - μ := by
    have := hA j hjh hjg; have := hu j hjh hjg; linarith
  set ε₀ := min μ (min κa (b + 2 * μ - u j / 2 - μ))
  have e1 : ε₀ ≤ μ := min_le_left _ _
  have e2 : ε₀ ≤ κa := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε₀ ≤ b + 2 * μ - u j / 2 - μ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε₀, lt_min hμ (lt_min hκa hj2), fun ε hε hε0 m _ f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · exact EI029_part1_slack hgh hμ (le_refl 0) (by linarith) hu
      (by simpa using hB) (by simpa using hC) j (by linarith) f hf
  · exact EI029_part2 hgh hμ hb hu j hjh hjg hε (by linarith)
      (fun t h1 h2 => by have := hκa' t ⟨h1, h2⟩; linarith) (by linarith) f hf

/-- Corollary 2.1 content: for `T ≤ m` (so injective labellings exist) the two models are distinguished by
some labelling, and only by injective ones. -/
theorem EI029_separates (hgh : h ≠ g) (hμ : 0 < μ) (hb : μ < b)
    (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (hA : HypA h g u (b + 2 * μ)) (hB : HypB h g u (b + 2 * μ) 0) (hC : HypC h g u μ 0)
    (j : Fin T) (hjh : j ≠ h) (hjg : j ≠ g) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (m : ℕ) [NeZero m] (f : Fin T → Fin m),
        M (bump j ε (pI h g u b μ)) (bump j (-ε) (qI h g u b μ)) (b + ε) f
          ≠ M (pI h g u b μ) (qI h g u b μ) b f ↔ Function.Injective f) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := EI029_main hgh hμ hb hu hA hB hC j hjh hjg
  refine ⟨ε₀, hε₀, fun m _ f => ⟨fun hne => ?_, fun hf => ?_⟩⟩
  · by_contra hf; exact hne ((hmain ε₀ hε₀ le_rfl m f).1 hf)
  · rw [(hmain ε₀ hε₀ le_rfl m f).2 hf]; linarith

/-- Model admissibility: perturbed legs stay nonnegative for `|ε| ≤ u_j/2`. -/
theorem pert_nonneg (hb : 0 ≤ b + μ) (hu : ∀ t, t ≠ h → t ≠ g → 0 ≤ u t)
    (j : Fin T) (hjh : j ≠ h) (hjg : j ≠ g) {ε : ℝ} (hε1 : ε ≤ u j / 2) (hε2 : -(u j / 2) ≤ ε) (t : Fin T) :
    0 ≤ bump j ε (pI h g u b μ) t ∧ 0 ≤ bump j (-ε) (qI h g u b μ) t := by
  unfold bump
  by_cases htj : t = j
  · rw [htj, ite_eq_left rfl, ite_eq_left rfl, pI_x hjh hjg, qI_x hjh hjg]
    constructor <;> linarith
  · rw [ite_eq_right htj, ite_eq_right htj, add_zero, add_zero]
    exact ⟨legI_nonneg h _ hb hu t, legI_nonneg g _ hb hu t⟩

end Instance

/-! ## Negative controls (concrete counterexamples, verifier 8) -/

section Controls

/-- C1 instance: T = 4, h = 0, g = 1, X = {2, 3}, u = (·,·,3,4), μ = ½, b = 4 (S = 5, H = 9/2). -/
noncomputable def u1 : Fin 4 → ℝ := ![0, 0, 3, 4]

/-- P = {h, x₁} | {g, x₀}. -/
def f1 : Fin 4 → Fin 2 := ![0, 1, 1, 0]

lemma C1_hyps :
    (1 / 2 : ℝ) < 4 ∧ HypA (0 : Fin 4) 1 u1 (4 + 2 * (1 / 2)) ∧
    ¬ HypC (0 : Fin 4) 1 u1 (1 / 2) 0 ∧ ¬ Function.Injective f1 ∧
    (∀ x y : Fin 4, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y → (4 + 2 * (1 / 2) : ℝ) + 0 < u1 x + u1 y) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro t h1 h2
    fin_cases t <;> simp_all [u1]
    norm_num
  · intro hC
    have := hC {3} {2} (by simp) (by simp) (by simp) (Or.inl (singleton_nonempty _))
    simp [u1] at this
    norm_num at this
  · intro hinj
    have := hinj (a₁ := 1) (a₂ := 2) (by decide)
    exact absurd this (by decide)
  · intro x y h1 h2 h3 h4 h5
    fin_cases x <;> fin_cases y <;> simp_all [u1]
    norm_num

lemma C1_sum (Y : Finset (Fin 4)) (hY : ∀ t ∈ Y, t ≠ 0 ∧ t ≠ 1) :
    ∑ t ∈ Y, u1 t = (if (2 : Fin 4) ∈ Y then 3 else 0) + (if (3 : Fin 4) ∈ Y then 4 else 0) := by
  have e : ∑ t ∈ Y, u1 t = ∑ t, if t ∈ Y then u1 t else 0 := by
    rw [← sum_filter]; congr 1; ext t; simp
  have h0 : (0 : Fin 4) ∉ Y := fun h => (hY 0 h).1 rfl
  have h1 : (1 : Fin 4) ∉ Y := fun h => (hY 1 h).2 rfl
  rw [e, Fin.sum_univ_four]
  simp [h0, h1, u1]

lemma C1_nonempty (Y : Finset (Fin 4)) (hY : ∀ t ∈ Y, t ≠ 0 ∧ t ≠ 1) (hne : Y.Nonempty) :
    (2 : Fin 4) ∈ Y ∨ (3 : Fin 4) ∈ Y := by
  obtain ⟨t, ht⟩ := hne
  have := hY t ht
  fin_cases t
  · exact absurd rfl this.1
  · exact absurd rfl this.2
  · exact Or.inl ht
  · exact Or.inr ht

/-- C1 satisfies (c) NON-strictly (`2μ ≤ |u(Y) − u(Z)|`): only the strictness of (c) is violated. -/
lemma C1_c_nonstrict : ∀ Y Z : Finset (Fin 4), Disjoint Y Z → (∀ t ∈ Y, t ≠ 0 ∧ t ≠ 1) →
    (∀ t ∈ Z, t ≠ 0 ∧ t ≠ 1) → (Y.Nonempty ∨ Z.Nonempty) →
    2 * (1 / 2 : ℝ) ≤ |∑ t ∈ Y, u1 t - ∑ t ∈ Z, u1 t| := by
  intro Y Z hd hY hZ hne
  have key : ((2 : Fin 4) ∈ Y ∨ (3 : Fin 4) ∈ Y) ∨ ((2 : Fin 4) ∈ Z ∨ (3 : Fin 4) ∈ Z) := by
    rcases hne with hne | hne
    · exact Or.inl (C1_nonempty Y hY hne)
    · exact Or.inr (C1_nonempty Z hZ hne)
  have d2 : ¬ ((2 : Fin 4) ∈ Y ∧ (2 : Fin 4) ∈ Z) := fun hh => disjoint_left.1 hd hh.1 hh.2
  have d3 : ¬ ((3 : Fin 4) ∈ Y ∧ (3 : Fin 4) ∈ Z) := fun hh => disjoint_left.1 hd hh.1 hh.2
  rw [C1_sum Y hY, C1_sum Z hZ]
  by_cases a : (2 : Fin 4) ∈ Y <;> by_cases b : (3 : Fin 4) ∈ Y <;>
    by_cases c : (2 : Fin 4) ∈ Z <;> by_cases d : (3 : Fin 4) ∈ Z <;>
    simp only [a, b, c, d, ite_true, ite_false] <;>
    first
    | (exfalso; tauto)
    | (rcases abs_cases ((_ : ℝ) - _) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> linarith)

/-- C1: with (c) only at equality, part 1 FAILS for ε = −1/10 on the non-injective `f1`. -/
theorem C1_c_equality :
    M (bump 2 (-1 / 10) (pI (0 : Fin 4) 1 u1 4 (1 / 2))) (bump 2 (-(-1 / 10)) (qI 0 1 u1 4 (1 / 2)))
        (4 + (-1 / 10)) f1
      ≠ M (pI (0 : Fin 4) 1 u1 4 (1 / 2)) (qI 0 1 u1 4 (1 / 2)) 4 f1 := by
  have hlow : (15 / 2 : ℝ) ≤ M (pI (0 : Fin 4) 1 u1 4 (1 / 2)) (qI 0 1 u1 4 (1 / 2)) 4 f1 := by
    unfold M
    refine le_inf' _ _ ?_
    rintro ⟨A, B⟩ -
    fin_cases A <;> fin_cases B <;>
      simp [cost, pI, qI, legI, u1, f1, neI, Fin.sum_univ_four] <;> norm_num
  have hup : M (bump 2 (-1 / 10) (pI (0 : Fin 4) 1 u1 4 (1 / 2)))
      (bump 2 (-(-1 / 10)) (qI 0 1 u1 4 (1 / 2))) (4 + (-1 / 10)) f1 ≤ 73 / 10 := by
    unfold M
    refine (inf'_le _ (mem_univ ((0 : Fin 2), (1 : Fin 2)))).trans ?_
    simp [cost, bump, pI, qI, legI, u1, f1, neI, Fin.sum_univ_four]
    norm_num
  intro heq
  linarith

/-- C2 instance: T = 3, h = 0, g = 1, X = {2}, u₂ = 9 > S = 8 (b = 7, μ = ½). -/
noncomputable def u2 : Fin 3 → ℝ := ![0, 0, 9]

lemma C2_hyps : ¬ HypA (0 : Fin 3) 1 u2 (7 + 2 * (1 / 2)) ∧ (1 / 2 : ℝ) < 7 ∧
    Function.Injective (id : Fin 3 → Fin 3) := by
  refine ⟨fun hA => ?_, by norm_num, Function.injective_id⟩
  have := hA 2 (by decide) (by decide)
  simp [u2] at this; norm_num at this

/-- C2: without (a), part 2 FAILS on the finest partition: `M' ≠ M + ε` at ε = 1/10. -/
theorem C2_a_violated :
    M (bump 2 (1 / 10) (pI (0 : Fin 3) 1 u2 7 (1 / 2))) (bump 2 (-(1 / 10)) (qI 0 1 u2 7 (1 / 2)))
        (7 + 1 / 10) (id : Fin 3 → Fin 3)
      ≠ M (pI (0 : Fin 3) 1 u2 7 (1 / 2)) (qI 0 1 u2 7 (1 / 2)) 7 (id : Fin 3 → Fin 3) + 1 / 10 := by
  have hlow : (15 : ℝ) ≤ M (pI (0 : Fin 3) 1 u2 7 (1 / 2)) (qI 0 1 u2 7 (1 / 2)) 7 (id : Fin 3 → Fin 3) := by
    unfold M
    refine le_inf' _ _ ?_
    rintro ⟨A, B⟩ -
    fin_cases A <;> fin_cases B <;>
      simp [cost, pI, qI, legI, u2, neI, Fin.sum_univ_three] <;> norm_num
  have hup : M (bump 2 (1 / 10) (pI (0 : Fin 3) 1 u2 7 (1 / 2))) (bump 2 (-(1 / 10)) (qI 0 1 u2 7 (1 / 2)))
      (7 + 1 / 10) (id : Fin 3 → Fin 3) ≤ 15 := by
    unfold M
    refine (inf'_le _ (mem_univ ((2 : Fin 3), (2 : Fin 3)))).trans ?_
    simp [cost, bump, pI, qI, legI, u2, neI, Fin.sum_univ_three]
    norm_num
  intro heq
  linarith

/-! ## The explicit family B_n (Corollary 2.2): T = n + 2, h = 0, g = 1, x_i = i + 2 (i < n),
`u_{x_i} = 2^{n+1} + 2^{i+1}`, `μ = ½`, `b = 2^{n+2} − 1` (so `S = 2^{n+2}`). (a), (b) proved for all n;
(c) is the open obligation recorded in EI029-REMAINING.md. -/

noncomputable def Bu (n : ℕ) (t : Fin (n + 2)) : ℝ := 2 ^ (n + 1) + 2 ^ (t.val - 1)

lemma Bn_X {n : ℕ} {t : Fin (n + 2)} (h0 : t ≠ 0) (h1 : t ≠ 1) : 2 ≤ t.val := by
  have a : t.val ≠ 0 := fun h => h0 (Fin.ext (by simp [h]))
  have b : t.val ≠ 1 := fun h => h1 (Fin.ext (by simp [h]))
  omega

theorem Bn_a (n : ℕ) : HypA (0 : Fin (n + 2)) 1 (Bu n) ((2 ^ (n + 2) - 1) + 2 * (1 / 2)) := by
  intro t h0 h1
  have ht : t.val - 1 ≤ n := by have := t.isLt; omega
  have hpow : (2 : ℝ) ^ (t.val - 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) ht
  have hp : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n
  have e1 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  have e2 : (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n := by ring
  unfold Bu; rw [e1, e2]; linarith

theorem Bn_b (n : ℕ) : HypB (0 : Fin (n + 2)) 1 (Bu n) ((2 ^ (n + 2) - 1) + 2 * (1 / 2)) 0 := by
  intro x y _ _ _ _ _
  have hx : (0 : ℝ) < 2 ^ (x.val - 1) := pow_pos (by norm_num) _
  have hy : (0 : ℝ) < 2 ^ (y.val - 1) := pow_pos (by norm_num) _
  have e1 : (2 : ℝ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  unfold Bu; rw [e1]; linarith

/-- B_n reduces to (c): given (c) for B_n, the main theorem applies to B_n. -/
theorem Bn_main_of_c (n : ℕ) (hC : HypC (0 : Fin (n + 2)) 1 (Bu n) (1 / 2) 0)
    (j : Fin (n + 2)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (m : ℕ) [NeZero m] (f : Fin (n + 2) → Fin m),
      (¬ Function.Injective f →
        M (bump j ε (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
          (bump j (-ε) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) ((2 ^ (n + 2) - 1) + ε) f
          = M (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
              (2 ^ (n + 2) - 1) f) ∧
      (Function.Injective f →
        M (bump j ε (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
          (bump j (-ε) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) ((2 ^ (n + 2) - 1) + ε) f
          = M (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
              (2 ^ (n + 2) - 1) f + ε) := by
  have h4 : (4 : ℝ) ≤ 2 ^ (n + 2) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 n)
    norm_num at this ⊢; linarith
  have hu : ∀ t : Fin (n + 2), t ≠ 0 → t ≠ 1 → 0 ≤ Bu n t := fun t _ _ => by
    unfold Bu; positivity
  exact EI029_main zero_ne_one (by norm_num) (by linarith) hu (Bn_a n) (Bn_b n) hC j hj0 hj1

lemma int_gap (y z a c P : ℤ) (hP : 1 ≤ P) (ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (ha : a < P) (hc : c < P)
    (hac : a ≠ c) : 2 ≤ |(y - z) * (2 * P) + 2 * (a - c)| := by
  rcases lt_trichotomy (y - z) 0 with h | h | h
  · have hm := mul_le_mul_of_nonneg_right (show y - z ≤ -1 by linarith) (show (0 : ℤ) ≤ 2 * P by linarith)
    rw [abs_of_neg (by linarith)]; linarith
  · rw [h, zero_mul, zero_add]
    rcases lt_or_gt_of_ne hac with h1 | h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ y - z by linarith) (show (0 : ℤ) ≤ 2 * P by linarith)
    rw [abs_of_pos (by linarith)]; linarith

lemma Bn_sum (n : ℕ) (Y : Finset (Fin (n + 2))) (hY : ∀ t ∈ Y, t ≠ 0 ∧ t ≠ 1) :
    ∑ t ∈ Y, Bu n t = (Y.card : ℝ) * (2 * 2 ^ n)
      + 2 * ((∑ k ∈ Y.image (fun t : Fin (n + 2) => t.val - 2), 2 ^ k : ℕ) : ℝ) := by
  have e : ∀ t ∈ Y, Bu n t = 2 * 2 ^ n + 2 * (2 : ℝ) ^ (t.val - 2) := by
    intro t ht
    have h2 := Bn_X (hY t ht).1 (hY t ht).2
    unfold Bu
    rw [show t.val - 1 = (t.val - 2) + 1 by omega, pow_succ, pow_succ]; ring
  have hinj : Set.InjOn (fun t : Fin (n + 2) => t.val - 2) (Y : Set (Fin (n + 2))) := by
    intro x hx y hy hxy
    have hx2 := Bn_X (hY x hx).1 (hY x hx).2
    have hy2 := Bn_X (hY y hy).1 (hY y hy).2
    simp only at hxy
    exact Fin.ext (by omega)
  rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_image hinj]
  push_cast; ring

lemma Bn_img_lt (n : ℕ) (Y : Finset (Fin (n + 2))) (hY : ∀ t ∈ Y, t ≠ 0 ∧ t ≠ 1) :
    ∑ k ∈ Y.image (fun t : Fin (n + 2) => t.val - 2), 2 ^ k < 2 ^ n := by
  refine Nat.geomSum_lt (le_refl 2) fun k hk => ?_
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hk
  have h2 := Bn_X (hY t ht).1 (hY t ht).2
  have := t.isLt; omega

lemma Bn_img_mem (n : ℕ) (Y : Finset (Fin (n + 2))) (hY : ∀ t ∈ Y, t ≠ 0 ∧ t ≠ 1) (Z : Finset (Fin (n + 2)))
    (hZ : ∀ t ∈ Z, t ≠ 0 ∧ t ≠ 1) (t : Fin (n + 2)) (ht : t ∈ Y)
    (heq : Y.image (fun t : Fin (n + 2) => t.val - 2) = Z.image (fun t : Fin (n + 2) => t.val - 2)) :
    t ∈ Z := by
  have : t.val - 2 ∈ Z.image (fun t : Fin (n + 2) => t.val - 2) := heq ▸ mem_image_of_mem _ ht
  obtain ⟨s, hs, hst⟩ := mem_image.1 this
  have h1 := Bn_X (hY t ht).1 (hY t ht).2
  have h2 := Bn_X (hZ s hs).1 (hZ s hs).2
  have : s = t := Fin.ext (by omega)
  exact this ▸ hs

/-- (c) for B_n, all n (binary expansion uniqueness via `Finset.geomSum_injective`). -/
theorem Bn_c (n : ℕ) : HypC (0 : Fin (n + 2)) 1 (Bu n) (1 / 2) 0 := by
  intro Y Z hd hY hZ hne
  rw [Bn_sum n Y hY, Bn_sum n Z hZ]
  have ha := Bn_img_lt n Y hY
  have hc := Bn_img_lt n Z hZ
  set a := ∑ k ∈ Y.image (fun t : Fin (n + 2) => t.val - 2), 2 ^ k with ha_def
  set c := ∑ k ∈ Z.image (fun t : Fin (n + 2) => t.val - 2), 2 ^ k with hc_def
  have hac : a ≠ c := by
    intro h
    have himg := Finset.geomSum_injective (le_refl 2) h
    rcases hne with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact disjoint_left.1 hd ht (Bn_img_mem n Y hY Z hZ t ht himg)
    · exact disjoint_left.1 hd (Bn_img_mem n Z hZ Y hY t ht himg.symm) ht
  have hP : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have key := int_gap (Y.card : ℤ) (Z.card : ℤ) (a : ℤ) (c : ℤ) (2 ^ n) hP (by positivity) (by positivity)
    (by exact_mod_cast ha) (by exact_mod_cast hc) (fun h => hac (by exact_mod_cast h))
  have hcast : (Y.card : ℝ) * (2 * 2 ^ n) + 2 * (a : ℝ) - ((Z.card : ℝ) * (2 * 2 ^ n) + 2 * (c : ℝ))
      = ((((Y.card : ℤ) - Z.card) * (2 * 2 ^ n) + 2 * ((a : ℤ) - c) : ℤ) : ℝ) := by
    push_cast; ring
  rw [hcast]
  have hk : ((2 : ℤ) : ℝ) ≤ ((|((Y.card : ℤ) - Z.card) * (2 * 2 ^ n) + 2 * ((a : ℤ) - c)| : ℤ) : ℝ) :=
    Int.cast_le.2 key
  rw [Int.cast_abs] at hk
  push_cast at hk ⊢
  linarith

/-- Corollary 2.2 + Theorem EI-029 for the explicit family B_n (n ≥ 1, any j ∈ X). -/
theorem Bn_main (n : ℕ) (j : Fin (n + 2)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ (m : ℕ) [NeZero m] (f : Fin (n + 2) → Fin m),
      (¬ Function.Injective f →
        M (bump j ε (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
          (bump j (-ε) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) ((2 ^ (n + 2) - 1) + ε) f
          = M (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
              (2 ^ (n + 2) - 1) f) ∧
      (Function.Injective f →
        M (bump j ε (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
          (bump j (-ε) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) ((2 ^ (n + 2) - 1) + ε) f
          = M (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
              (2 ^ (n + 2) - 1) f + ε) :=
  Bn_main_of_c n (Bn_c n) j hj0 hj1

end Controls

end EI029

/-! # New material (cycle 10): k-vertex models, arity, hierarchy -/

namespace EI029H

open EI029

/-! ## k-interior-vertex models -/

/-- A graph model with `k` interior vertices on terminals `Fin T`. -/
structure KModel (k T : ℕ) where
  w : Fin k → Fin T → ℝ
  c : Fin k → Fin k → ℝ
  lam : Fin T → Fin T → ℝ

variable {k T : ℕ}

/-- Nonnegative weights. -/
def Admissible (G : KModel k T) : Prop :=
  (∀ v t, 0 ≤ G.w v t) ∧ (∀ v v', 0 ≤ G.c v v') ∧ (∀ t s, 0 ≤ G.lam t s)

/-- Cut weight of the placement `π` for the labelling `f`. -/
noncomputable def kcost {m : ℕ} (G : KModel k T) (f : Fin T → Fin m) (π : Fin k → Fin m) : ℝ :=
  Lam G.lam f + ∑ v, ∑ t, G.w v t * neI (f t) (π v)
    + (1 / 2 : ℝ) * ∑ v, ∑ v', G.c v v' * neI (π v) (π v')

/-- `M(P)` for a k-vertex model: minimum over placements. -/
noncomputable def KM {m : ℕ} [NeZero m] (G : KModel k T) (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (kcost G f)

/-- Agreement on all labellings with at most `r` labels (= all partitions with ≤ r blocks, see audit). -/
def AgreeUpTo (r : ℕ) (G G' : KModel k T) : Prop :=
  ∀ (m : ℕ) [NeZero m], m ≤ r → ∀ f : Fin T → Fin m, KM G f = KM G' f

/-- Agreement on all labellings (all partitions). -/
def AgreeAll (G G' : KModel k T) : Prop :=
  ∀ (m : ℕ) [NeZero m] (f : Fin T → Fin m), KM G f = KM G' f

/-- `r(k, T)` of EI-H-1. -/
noncomputable def rArity (k T : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ G G' : KModel k T, Admissible G → Admissible G' → AgreeUpTo r G G' → AgreeAll G G'}

lemma agreeUpTo_mono {r r' : ℕ} (h : r' ≤ r) {G G' : KModel k T} (hA : AgreeUpTo r G G') :
    AgreeUpTo r' G G' :=
  fun m _ hm f => hA m (hm.trans h) f

/-! ## M depends only on the induced partition -/

lemma neI_comp_le {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α → β) (a b : α) :
    neI (e a) (e b) ≤ neI a b := by
  unfold neI
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

lemma neI_symm {α : Type*} [DecidableEq α] (a b : α) : neI a b = neI b a := by
  unfold neI
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma kcost_comp_le {m m' : ℕ} (G : KModel k T) (hG : Admissible G) (e : Fin m → Fin m')
    (f : Fin T → Fin m) (π : Fin k → Fin m) :
    kcost G (fun t => e (f t)) (fun v => e (π v)) ≤ kcost G f π := by
  simp only [kcost, Lam]
  have h1 : ∑ t, ∑ s, G.lam t s * neI (e (f t)) (e (f s)) ≤ ∑ t, ∑ s, G.lam t s * neI (f t) (f s) :=
    sum_le_sum fun t _ => sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (neI_comp_le e _ _) (hG.2.2 t s)
  have h2 : ∑ v, ∑ t, G.w v t * neI (e (f t)) (e (π v)) ≤ ∑ v, ∑ t, G.w v t * neI (f t) (π v) :=
    sum_le_sum fun v _ => sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (neI_comp_le e _ _) (hG.1 v t)
  have h3 : ∑ v, ∑ v', G.c v v' * neI (e (π v)) (e (π v')) ≤ ∑ v, ∑ v', G.c v v' * neI (π v) (π v') :=
    sum_le_sum fun v _ => sum_le_sum fun v' _ => mul_le_mul_of_nonneg_left (neI_comp_le e _ _) (hG.2.1 v v')
  linarith

/-- Relabelling through any map (in particular coarsening) never increases `M`. -/
theorem KM_comp_le {m m' : ℕ} [NeZero m] [NeZero m'] (G : KModel k T) (hG : Admissible G)
    (e : Fin m → Fin m') (f : Fin T → Fin m) :
    KM G (fun t => e (f t)) ≤ KM G f :=
  le_inf' _ _ fun π _ => (inf'_le _ (mem_univ (fun v => e (π v)))).trans (kcost_comp_le G hG e f π)

/-- If `f` is finer than or equal to `f'`, then `M(f') ≤ M(f)`. -/
lemma KM_le_of_refines {m m' : ℕ} [NeZero m] [NeZero m'] (G : KModel k T) (hG : Admissible G)
    (f : Fin T → Fin m) (f' : Fin T → Fin m') (h : ∀ t s, f t = f s → f' t = f' s) :
    KM G f' ≤ KM G f := by
  classical
  let e : Fin m → Fin m' := fun a => if hx : ∃ t, f t = a then f' (Classical.choose hx) else 0
  have he : (fun t => e (f t)) = f' := by
    funext t
    have hx : ∃ s, f s = f t := ⟨t, rfl⟩
    simp only [e, dite_eq_left hx]
    exact h _ _ (Classical.choose_spec hx)
  rw [← he]
  exact KM_comp_le G hG e f

/-- `M` is a function of the induced partition only (any m, m'; surjectivity not needed). -/
theorem KM_same_partition {m m' : ℕ} [NeZero m] [NeZero m'] (G : KModel k T) (hG : Admissible G)
    (f : Fin T → Fin m) (f' : Fin T → Fin m') (h : ∀ t s, f t = f s ↔ f' t = f' s) :
    KM G f = KM G f' :=
  le_antisymm (KM_le_of_refines G hG f' f fun t s hts => (h t s).2 hts)
    (KM_le_of_refines G hG f f' fun t s hts => (h t s).1 hts)

/-- Every labelling has the partition of a labelling into `Fin T`. -/
lemma exists_relabel_T {m : ℕ} (f : Fin T → Fin m) (hT : 0 < T) :
    ∃ f₀ : Fin T → Fin T, ∀ t s, f t = f s ↔ f₀ t = f₀ s := by
  classical
  let e : Fin m → Fin T := fun a => if hx : ∃ t, f t = a then Classical.choose hx else ⟨0, hT⟩
  have hspec : ∀ t, f (e (f t)) = f t := by
    intro t
    have hx : ∃ s, f s = f t := ⟨t, rfl⟩
    simp only [e, dite_eq_left hx]
    exact Classical.choose_spec hx
  refine ⟨fun t => e (f t), fun t s => ⟨fun h => by simp only [h], fun h => ?_⟩⟩
  rw [← hspec t, ← hspec s]
  exact congrArg f h

/-- UPPER BOUND (any k, T ≥ 1): agreement on all labellings with ≤ T labels implies agreement everywhere. -/
theorem agreeUpTo_T_all (hT : 0 < T) (G G' : KModel k T) (hG : Admissible G) (hG' : Admissible G')
    (h : AgreeUpTo T G G') : AgreeAll G G' := by
  intro m _ f
  have : NeZero T := ⟨by omega⟩
  obtain ⟨f₀, hf₀⟩ := exists_relabel_T f hT
  rw [KM_same_partition G hG f f₀ hf₀, KM_same_partition G' hG' f f₀ hf₀]
  exact h T le_rfl f₀

/-! ## (O2) The two-vertex model as a k-vertex model with isolated zero-weight padding -/

/-- EI029's `(p, q, b)` on interior vertices `v0, v1`; λ = 0; all other interior vertices isolated (weight 0). -/
noncomputable def embed2 (k : ℕ) (v0 v1 : Fin k) (p q : Fin T → ℝ) (b : ℝ) : KModel k T where
  w v t := (if v = v0 then p t else 0) + (if v = v1 then q t else 0)
  c v v' := (if v' = v1 then (if v = v0 then b else 0) else 0) + (if v' = v0 then (if v = v1 then b else 0) else 0)
  lam _ _ := 0

lemma embed2_isolated (v0 v1 : Fin k) (p q : Fin T → ℝ) (b : ℝ) (v : Fin k) (h0 : v ≠ v0) (h1 : v ≠ v1) :
    (∀ t, (embed2 k v0 v1 p q b).w v t = 0) ∧
      ∀ v', (embed2 k v0 v1 p q b).c v v' = 0 ∧ (embed2 k v0 v1 p q b).c v' v = 0 := by
  refine ⟨fun t => by simp [embed2, h0, h1], fun v' => ⟨by simp [embed2, h0, h1], by simp [embed2, h0, h1]⟩⟩

lemma embed2_adm (v0 v1 : Fin k) (p q : Fin T → ℝ) (b : ℝ) (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t)
    (hb : 0 ≤ b) : Admissible (embed2 k v0 v1 p q b) := by
  refine ⟨fun v t => ?_, fun v v' => ?_, fun _ _ => le_refl 0⟩
  · simp only [embed2]; have := hp t; have := hq t; split_ifs <;> linarith
  · simp only [embed2]; split_ifs <;> linarith

lemma kcost_embed2 {m : ℕ} (v0 v1 : Fin k) (hv : v0 ≠ v1) (p q : Fin T → ℝ) (b : ℝ) (f : Fin T → Fin m)
    (π : Fin k → Fin m) :
    kcost (embed2 k v0 v1 p q b) f π = cost p q b f (π v0, π v1) := by
  have hL : Lam (embed2 k v0 v1 p q b).lam f = 0 := by simp [Lam, embed2]
  have hw : ∑ v, ∑ t, (embed2 k v0 v1 p q b).w v t * neI (f t) (π v)
      = ∑ t, p t * neI (f t) (π v0) + ∑ t, q t * neI (f t) (π v1) := by
    simp only [embed2]
    rw [Finset.sum_comm]
    simp [add_mul, ite_mul, sum_add_distrib]
  have hc : ∑ v, ∑ v', (embed2 k v0 v1 p q b).c v v' * neI (π v) (π v')
      = b * neI (π v0) (π v1) + b * neI (π v1) (π v0) := by
    simp only [embed2]
    simp [add_mul, ite_mul, sum_add_distrib]
  rw [kcost, hL, hw, hc, cost, neI_symm (π v1) (π v0)]
  ring

/-- (O2) The embedding preserves `M` for every labelling. -/
theorem KM_embed2 {m : ℕ} [NeZero m] (v0 v1 : Fin k) (hv : v0 ≠ v1) (p q : Fin T → ℝ) (b : ℝ)
    (f : Fin T → Fin m) : KM (embed2 k v0 v1 p q b) f = M p q b f := by
  have hfun : kcost (embed2 k v0 v1 p q b) f = fun π => cost p q b f (π v0, π v1) :=
    funext (kcost_embed2 v0 v1 hv p q b f)
  unfold KM M
  rw [hfun]
  apply le_antisymm
  · refine le_inf' _ _ fun AB _ => inf'_le_of_le _ (mem_univ (fun v => if v = v1 then AB.2 else AB.1)) ?_
    simp [hv]
  · exact le_inf' _ _ fun π _ => inf'_le _ (mem_univ (π v0, π v1))

/-! ## (O3) Explicit ε₀ = ½ for B_n -/

lemma Bu_le (n : ℕ) (t : Fin (n + 2)) : Bu n t ≤ 3 * 2 ^ n := by
  have ht : t.val - 1 ≤ n := by have := t.isLt; omega
  have hpow : (2 : ℝ) ^ (t.val - 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) ht
  have e1 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  unfold Bu; rw [e1]; linarith

lemma Bu_ge (n : ℕ) (t : Fin (n + 2)) : 2 * 2 ^ n ≤ Bu n t := by
  have : (0 : ℝ) < 2 ^ (t.val - 1) := pow_pos (by norm_num) _
  have e1 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  unfold Bu; rw [e1]; linarith

/-- EI029-REMAINING item 2, verbatim: ε₀ = ½ on the finest partition. -/
theorem Bn_eps0 (n : ℕ) (hn : 1 ≤ n) (j : Fin (n + 2)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (m : ℕ) [NeZero m] (f : Fin (n + 2) → Fin m) (hf : Function.Injective f) :
    M (bump j ε (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) (bump j (-ε) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
      ((2 ^ (n + 2) - 1) + ε) f
      = M (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
          (2 ^ (n + 2) - 1) f + ε := by
  have hP : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have e2 : (2 : ℝ) ^ (n + 2) = 4 * 2 ^ n := by ring
  have hu : ∀ t : Fin (n + 2), t ≠ 0 → t ≠ 1 → 0 ≤ Bu n t := fun t _ _ => by
    have := Bu_ge n t; have : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n; linarith
  refine EI029_part2 zero_ne_one (by norm_num) (by rw [e2]; linarith) hu j hj0 hj1 hε hε' ?_ ?_ f hf
  · intro t _ _
    have := Bu_le n t
    rw [e2]; linarith
  · have := Bu_le n j
    rw [e2]; linarith

/-- B_n, non-injective labellings: `M' = M` for every ε ≥ 0 (so on all of (0, ½]). -/
theorem Bn_eps0_noninj (n : ℕ) (j : Fin (n + 2)) {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) [NeZero m]
    (f : Fin (n + 2) → Fin m) (hf : ¬ Function.Injective f) :
    M (bump j ε (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) (bump j (-ε) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
      ((2 ^ (n + 2) - 1) + ε) f
      = M (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
          (2 ^ (n + 2) - 1) f := by
  have h4 : (4 : ℝ) ≤ 2 ^ (n + 2) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 n)
    norm_num at this ⊢; linarith
  have hu : ∀ t : Fin (n + 2), t ≠ 0 → t ≠ 1 → 0 ≤ Bu n t := fun t _ _ => by
    have := Bu_ge n t; have : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n; linarith
  exact EI029_part1_slack zero_ne_one (by norm_num) (le_refl 0) (by linarith) hu
    (by simpa using Bn_b n) (by simpa using Bn_c n) j (by linarith) f hf

/-! ## (O1) The hierarchy -/

/-- The separating pair: B_{T−2} (h = 0, g = 1, j = 2) and its ε = ½ perturbation, embedded in k vertices. -/
noncomputable def sepPair (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) : KModel k (n + 2) × KModel k (n + 2) :=
  (embed2 k ⟨0, by omega⟩ ⟨1, by omega⟩ (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))
      (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)) (2 ^ (n + 2) - 1),
    embed2 k ⟨0, by omega⟩ ⟨1, by omega⟩ (bump ⟨2, by omega⟩ (1 / 2) (pI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2)))
      (bump ⟨2, by omega⟩ (-(1 / 2)) (qI 0 1 (Bu n) (2 ^ (n + 2) - 1) (1 / 2))) ((2 ^ (n + 2) - 1) + 1 / 2))

lemma sepPair_props (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Admissible (sepPair k n hk hn).1 ∧ Admissible (sepPair k n hk hn).2 ∧
      AgreeUpTo (n + 1) (sepPair k n hk hn).1 (sepPair k n hk hn).2 ∧
      ¬ AgreeAll (sepPair k n hk hn).1 (sepPair k n hk hn).2 := by
  have hv : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  set j : Fin (n + 2) := ⟨2, by omega⟩ with hjdef
  have hj0 : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [hjdef] at this
  have hj1 : j ≠ 1 := by intro h; have := congrArg Fin.val h; simp [hjdef] at this
  have h4 : (4 : ℝ) ≤ 2 ^ (n + 2) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 n)
    norm_num at this ⊢; linarith
  have hu : ∀ t : Fin (n + 2), t ≠ 0 → t ≠ 1 → 0 ≤ Bu n t := fun t _ _ => by
    have := Bu_ge n t; have : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) n; linarith
  have hH : (0 : ℝ) ≤ (2 ^ (n + 2) - 1) + 1 / 2 := by linarith
  have hP : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have huj : (1 / 2 : ℝ) ≤ Bu n j / 2 := by have := Bu_ge n j; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact embed2_adm _ _ _ _ _ (fun t => legI_nonneg 0 _ hH hu t) (fun t => legI_nonneg 1 _ hH hu t)
      (by linarith)
  · exact embed2_adm _ _ _ _ _
      (fun t => (pert_nonneg hH hu j hj0 hj1 huj (by linarith) t).1)
      (fun t => (pert_nonneg hH hu j hj0 hj1 huj (by linarith) t).2) (by linarith)
  · intro m _ hm f
    have hf : ¬ Function.Injective f := fun hf => by
      have := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at this; omega
    simp only [sepPair]
    rw [KM_embed2 _ _ hv, KM_embed2 _ _ hv]
    exact (Bn_eps0_noninj n j (by norm_num) m f hf).symm
  · intro h
    have := h (n + 2) (id : Fin (n + 2) → Fin (n + 2))
    simp only [sepPair] at this
    rw [KM_embed2 _ _ hv, KM_embed2 _ _ hv, Bn_eps0 n hn j hj0 hj1 (by norm_num) le_rfl (n + 2) id
      Function.injective_id] at this
    linarith

/-- (O1) MAIN: for every k ≥ 2 and T ≥ 3 there are two admissible k-vertex models that agree on every partition
with at most T − 1 blocks but not on all partitions; i.e. r(k, T) > T − 1. -/
theorem hierarchy (k T : ℕ) (hk : 2 ≤ k) (hT : 3 ≤ T) :
    ∃ G G' : KModel k T, Admissible G ∧ Admissible G' ∧ AgreeUpTo (T - 1) G G' ∧ ¬ AgreeAll G G' := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨a, b, c, d⟩ := sepPair_props k n hk hn
  have e : n + 2 - 1 = n + 1 := by omega
  exact ⟨_, _, a, b, by rw [e]; exact c, d⟩

/-- The same pair does not agree up to T (the bound T − 1 is exact for this pair). -/
theorem hierarchy_sharp (k T : ℕ) (hk : 2 ≤ k) (hT : 3 ≤ T) :
    ∃ G G' : KModel k T, Admissible G ∧ Admissible G' ∧ AgreeUpTo (T - 1) G G' ∧ ¬ AgreeUpTo T G G' := by
  obtain ⟨G, G', a, b, c, d⟩ := hierarchy k T hk hT
  exact ⟨G, G', a, b, c, fun h => d (agreeUpTo_T_all (by omega) G G' a b h)⟩

/-- EI-H-1: r(k, T) = T for every k ≥ 2, T ≥ 3. -/
theorem rArity_eq (k T : ℕ) (hk : 2 ≤ k) (hT : 3 ≤ T) : rArity k T = T := by
  have hmem : T ∈ {r : ℕ | ∀ G G' : KModel k T, Admissible G → Admissible G' → AgreeUpTo r G G' →
      AgreeAll G G'} := fun G G' hG hG' h => agreeUpTo_T_all (by omega) G G' hG hG' h
  apply le_antisymm (Nat.sInf_le hmem)
  refine le_csInf ⟨T, hmem⟩ fun r hr => ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨G, G', a, b, c, d⟩ := hierarchy k T hk hT
  exact d (hr G G' a b (agreeUpTo_mono (by omega) c))

/-! ## Negative controls -/

/-- NC1: ε₀ = ½ is optimal for B_1: for every ε > ½ the finest-partition shift `M' = M + ε` FAILS. -/
theorem NC_eps_sharp {ε : ℝ} (hε : 1 / 2 < ε) :
    M (bump 2 ε (pI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2))) (bump 2 (-ε) (qI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2)))
      ((2 ^ (1 + 2) - 1) + ε) (id : Fin 3 → Fin 3)
      ≠ M (pI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2)) (qI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2))
          (2 ^ (1 + 2) - 1) (id : Fin 3 → Fin 3) + ε := by
  have hB : Bu 1 2 = 6 := by norm_num [Bu]
  have hlow : (13 : ℝ) ≤ M (pI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2)) (qI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2))
      (2 ^ (1 + 2) - 1) (id : Fin 3 → Fin 3) := by
    unfold M
    refine le_inf' _ _ ?_
    rintro ⟨A, B⟩ -
    fin_cases A <;> fin_cases B <;>
      simp [cost, pI, qI, legI, hB, neI, Fin.sum_univ_three] <;> norm_num
  have hup : M (bump 2 ε (pI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2)))
      (bump 2 (-ε) (qI 0 1 (Bu 1) (2 ^ (1 + 2) - 1) (1 / 2))) ((2 ^ (1 + 2) - 1) + ε) (id : Fin 3 → Fin 3)
      ≤ 27 / 2 := by
    unfold M
    refine (inf'_le _ (mem_univ ((0 : Fin 3), (0 : Fin 3)))).trans ?_
    simp [cost, bump, pI, qI, legI, hB, neI, Fin.sum_univ_three]
    norm_num
    linarith
  intro heq
  linarith

/-- NC2 model: k = 3, T = 2; the "padding" vertex 2 has legs of weight 1 to both terminals, all else 0
(i.e. `embed2 3 0 1 0 0 0` with the zero-weight condition on vertex 2 dropped). -/
noncomputable def padBad : KModel 3 2 where
  w v _ := if v = 2 then 1 else 0
  c _ _ := 0
  lam _ _ := 0

/-- NC2: without zero weights on the padding vertex, M-preservation fails (finest partition of T = 2). -/
theorem NC_pad_nonzero :
    KM padBad (id : Fin 2 → Fin 2) ≠ KM (embed2 3 0 1 (fun _ => 0) (fun _ => 0) 0) (id : Fin 2 → Fin 2) := by
  rw [KM_embed2 0 1 (by decide)]
  have hlow : (1 : ℝ) ≤ KM padBad (id : Fin 2 → Fin 2) := by
    unfold KM
    refine le_inf' _ _ fun π _ => ?_
    simp only [kcost, Lam, padBad, Fin.sum_univ_three, Fin.sum_univ_two]
    generalize π 2 = a
    fin_cases a <;> simp [neI]
  have hup : M (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 0) 0 (id : Fin 2 → Fin 2) ≤ 0 := by
    unfold M
    refine (inf'_le _ (mem_univ ((0 : Fin 2), (0 : Fin 2)))).trans ?_
    simp [cost]
  intro heq
  linarith

/-- NC3: the k = 2, T = 3 hierarchy pair does NOT agree up to 3 labels: AgreeUpTo (T−1) cannot be raised to T. -/
theorem NC_agreeUpTo_two :
    ¬ AgreeUpTo 3 (sepPair 2 1 le_rfl le_rfl).1 (sepPair 2 1 le_rfl le_rfl).2 := by
  obtain ⟨a, b, -, d⟩ := sepPair_props 2 1 le_rfl le_rfl
  exact fun h => d (agreeUpTo_T_all (by norm_num) _ _ a b h)

end EI029H

end Emergence.Reconstruction
