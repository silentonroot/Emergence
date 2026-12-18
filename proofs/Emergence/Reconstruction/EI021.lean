module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Emergence.Reconstruction

/-!
# EI-021 for one-interior-vertex graph models: coarse-graining, cut cancellation, final theorem.
Formalization candidate (cycle 8, formalization worker).

Self-contained: the namespace `EI021` below is a VERBATIM copy of the body of `EI021Core.lean`
(no `.olean` is built for the core, so it cannot be imported); `EI021Model.decomp` is a verbatim copy of
`EI021Decomp.decomp`. All new material is in namespace `EI021Model`.

## STATEMENT AUDIT (Lean ↔ mathematics of EI-021, `verification/cycle7/EI-021-STATEMENT.md`)

O1 MODEL.
* terminals `[T]`                              ↔ `Fin T`; legs `s : Fin T → ℝ`, `s ≥ 0` (hypothesis `hs`).
* terminal weights `λ`                         ↔ `lam : Fin T → Fin T → ℝ`. NO symmetry, NO sign hypothesis
  is used (stronger than the brief: `λ ≥ 0`, symmetric is not needed; diagonal irrelevant).
* a partition into `q` blocks                  ↔ a labelling `f : Fin T → Fin q` (`P_c = f⁻¹(c)`).
  Surjectivity (no empty block) is NOT assumed (stronger). `q ≥ 1` via `[NeZero q]`.
* `Λ(g) = ½ Σ_{t,u} λ_tu [g t ≠ g u]`             ↔ `Lam lam g` (= `Phi lam (fun t u => neI (g t) (g u))`).
* cut with the interior vertex on block `c`    ↔ `cutAt s lam g c = Lam lam g + Σ_t s t [g t ≠ c]`.
* `M(g) = min_c cut`                            ↔ `M s lam g = univ.inf' _ (cutAt s lam g)` (any arity `m ≥ 1`).
  (The option "v alone" costs `tot ≥` every block option and is omitted, as in the brief.)
* bipartite data `S(Y) = M({∪_{k∈Y}P_k, rest})`  ↔ `S2 s lam f Y = M s lam (two Y ∘ f)`, `Y : Finset (Fin q)`.
* 3-way data `M({R_ij, P_i, P_j})`              ↔ `S3 s lam f i j = M s lam (three i j ∘ f)`, where
  `three i j c = 0 if c = i, 1 if c = j, 2 otherwise` (so block `2` is `R_ij = ∪_{k≠i,j} P_k`).
O2 COARSE-GRAINING.
* block legs `x c = Σ_{f t = c} s t`, block weights `L c d = Σ_{f t=c, f u=d} λ_tu` ↔ `bx s f`, `bL lam f`.
* `M_comp`: `M s lam (G ∘ f) = M (bx s f) (bL lam f) G` for every `G : Fin q → Fin m` (Lemma 2 of the hand proof).
* `M_eq_max`: `M s lam g = Λ(g) + tot − x a` for a maximal block leg `a` (interior part depends on legs only).
O3 CUT CANCELLATION (block level, `x = bx s f`, `L = bL lam f`).
* `Lam_cancel`: `Λ{r} − Σ_{i<j∈U} Λ{i,j} + (q−3) Σ_{i∈U} Λ{i} = 0` (cut functions are quadratic).
* `Lam_three` : `2 Λ(three i j) = Λ(R_ij) + Λ{i} + Λ{j}`;  `Dhat_block`: `D̂({R_ij,P_i,P_j}) = δ_ij` exactly.
* `PsiData_eq`: the closed form `Ψ_r` evaluated on model data equals the pure-star `EI021.Psi x r`.
O4 FINAL THEOREM.
* `Ψ_r = −½[S(P_r) − Σ_{i<j∈U} S(P_i∪P_j) + (q−3) Σ_{i∈U} S(P_i)] + Σ_{i<j∈U} D̂({R_ij,P_i,P_j})`,
  `U = [q]∖r`, `D̂(Q) = M(Q) − ½ Σ_{B∈Q} S(B)`  ↔ `PsiData S2 S3 r` (literal strict sums `i < j`;
  `R_ij` ↔ `Rest i j = (univ.erase i).erase j`; `S(P_r)` ↔ `S2 {r}`; `(q:ℝ) − 3` real subtraction).
* `EI021_model`: `M(f) = ½ Σ_j S(P_j) + min_r Ψ_r` for EVERY `q ≥ 1` (the manuscript states `q ≥ 4`; the
  closed form is valid for all `q ≥ 1`: stronger).
* `EI021_completeness`: two models (any `T, T'`, legs `≥ 0`, any weights) whose `S2` agree on all unions of
  blocks and whose `S3` agree on all `i < j` have equal `M(f)`.
Negative controls (`C1_no_Dhat`, `C2_coeff_q2`): dropping the `D̂` term, or using `(q−2)` instead of `(q−3)`,
makes the formula FALSE on the concrete model `T = q = 4`, `s = (1,1,1,0)`, `λ = 0`, `f = id`.
-/

open Finset

set_option linter.unusedSectionVars false

/-! ## Verbatim copy of the body of EI021Core.lean (namespace EI021) -/

namespace EI021

variable {q : ℕ}

/-- `tot = Σ_i x i`. -/
noncomputable def tot (x : Fin q → ℝ) : ℝ := ∑ i, x i

/-- `h = tot / 2` (named `half` to avoid clashing with hypothesis names). -/
noncomputable def half (x : Fin q → ℝ) : ℝ := tot x / 2

/-- `U r = univ.erase r` (all legs except `r`). -/
abbrev U (r : Fin q) : Finset (Fin q) := univ.erase r

/-- Unordered pair sum over `s`, written as half of the ordered off-diagonal sum:
`pairSum s f = ½ Σ_{i∈s} Σ_{j∈s, j≠i} f i j`. For symmetric `f` this is `Σ_{i<j ∈ s} f i j`
(see `pairSum_eq_lt`). -/
noncomputable def pairSum (s : Finset (Fin q)) (f : Fin q → Fin q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s.erase i, f i j

/-- `ψ1 i = max 0 (x i − h)`. -/
noncomputable def psi1 (x : Fin q → ℝ) (i : Fin q) : ℝ := max 0 (x i - half x)

/-- `ψ2 i j = max 0 (x i + x j − h)`. -/
noncomputable def psi2 (x : Fin q → ℝ) (i j : Fin q) : ℝ := max 0 (x i + x j - half x)

/-- `δ i j = max 0 (h − max (tot − x i − x j) (max (x i) (x j)))`. -/
noncomputable def delta (x : Fin q → ℝ) (i j : Fin q) : ℝ :=
  max 0 (half x - max (tot x - x i - x j) (max (x i) (x j)))

/-- `Ψ r = (h − x r)^+ − Σ_{i<j∈U r} ψ2 + (q − 3) Σ_{i∈U r} ψ1 + Σ_{i<j∈U r} δ`. -/
noncomputable def Psi (x : Fin q → ℝ) (r : Fin q) : ℝ :=
  max 0 (half x - x r) - pairSum (U r) (psi2 x) + ((q : ℝ) - 3) * ∑ i ∈ U r, psi1 x i
    + pairSum (U r) (delta x)

/-- Star kernel centred at `a` with leg weights `c` (auxiliary, proof only). -/
def star (a : Fin q) (c : Fin q → ℝ) (i j : Fin q) : ℝ :=
  (if i = a then c j else 0) + (if j = a then c i else 0)

/-! ## Pair-sum calculus -/

section pair

variable (s : Finset (Fin q))

lemma pairSum_le_of_sub {f g F : Fin q → Fin q → ℝ}
    (hle : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j - g i j ≤ F i j) :
    pairSum s f - pairSum s g ≤ pairSum s F := by
  unfold pairSum
  rw [← mul_sub, ← sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine sum_le_sum fun i hi => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  exact hle i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm

lemma pairSum_congr {f g : Fin q → Fin q → ℝ}
    (heq : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i j = g i j) : pairSum s f = pairSum s g := by
  unfold pairSum
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact heq i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm

lemma pairSum_nonneg {f : Fin q → Fin q → ℝ} (h0 : ∀ i j, 0 ≤ f i j) : 0 ≤ pairSum s f := by
  unfold pairSum
  exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ => h0 i j)

/-- The pair sum of a star kernel is the sum of its leg weights (if the centre is in `s`). -/
lemma pairSum_star (a : Fin q) (c : Fin q → ℝ) :
    pairSum s (star a c) = if a ∈ s then ∑ j ∈ s.erase a, c j else 0 := by
  unfold pairSum star
  simp only [sum_add_distrib]
  split_ifs with ha
  · rw [← add_sum_erase s _ ha, ← add_sum_erase s _ ha]
    have h1 : ∑ i ∈ s.erase a, ∑ j ∈ s.erase i, (if i = a then c j else 0) = 0 :=
      sum_eq_zero fun i hi => by simp [ne_of_mem_erase hi]
    have h2 : ∑ j ∈ s.erase a, (if j = a then c a else 0) = 0 :=
      sum_eq_zero fun j hj => by simp [ne_of_mem_erase hj]
    have h3 : ∑ i ∈ s.erase a, ∑ j ∈ s.erase i, (if j = a then c i else 0)
        = ∑ i ∈ s.erase a, c i := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_ite_eq']
      have : a ∈ s.erase i := mem_erase.2 ⟨(ne_of_mem_erase hi).symm, ha⟩
      simp [this]
    have h4 : ∑ j ∈ s.erase a, (if a = a then c j else 0) = ∑ j ∈ s.erase a, c j := by simp
    rw [h1, h2, h3, h4]
    ring
  · have hne : ∀ i ∈ s, i ≠ a := fun i hi h => ha (h ▸ hi)
    have e1 : ∑ i ∈ s, ∑ j ∈ s.erase i, (if i = a then c j else 0) = 0 :=
      sum_eq_zero fun i hi => by simp [hne i hi]
    have e2 : ∑ i ∈ s, ∑ j ∈ s.erase i, (if j = a then c i else 0) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j hj => by simp [hne j (mem_of_mem_erase hj)]
    rw [e1, e2]
    ring

/-- For symmetric `f`, the ordered-half pair sum equals the strict pair sum `Σ_{i<j}`. -/
lemma pairSum_eq_lt (f : Fin q → Fin q → ℝ) (hf : ∀ i j, f i j = f j i) :
    pairSum s f = ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), f i j := by
  have hsplit : ∀ i, ∑ j ∈ s.erase i, f i j
      = ∑ j ∈ s, (if i < j then f i j else 0) + ∑ j ∈ s, (if j < i then f i j else 0) := by
    intro i
    rw [← sum_add_distrib, ← filter_ne', sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  have hB : ∑ i ∈ s, ∑ j ∈ s, (if j < i then f i j else 0)
      = ∑ i ∈ s, ∑ j ∈ s, (if i < j then f i j else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hf]
  unfold pairSum
  rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib, hB]
  simp only [sum_filter]
  ring

end pair

/-! ## Elementary facts about the legs -/

section legs

variable (x : Fin q → ℝ)

lemma two_half : 2 * half x = tot x := by unfold half; ring

lemma pair_le_tot (hx : ∀ i, 0 ≤ x i) {i j : Fin q} (hij : i ≠ j) : x i + x j ≤ tot x := by
  unfold tot
  have := sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ ({i, j} : Finset (Fin q)))
    (fun k _ _ => hx k)
  rwa [sum_pair hij] at this

lemma triple_le_tot (hx : ∀ i, 0 ≤ x i) {i j k : Fin q} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : x i + x j + x k ≤ tot x := by
  unfold tot
  have := sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ ({i, j, k} : Finset (Fin q)))
    (fun l _ _ => hx l)
  rwa [sum_insert (by simp [hij, hik]), sum_pair hjk, ← add_assoc] at this

lemma delta_nonneg (i j : Fin q) : 0 ≤ delta x i j := le_max_left _ _

lemma delta_ge {i j : Fin q} {M : ℝ} (h1 : tot x - x i - x j ≤ M) (h2 : x i ≤ M)
    (h3 : x j ≤ M) : half x - M ≤ delta x i j := by
  unfold delta
  have : max (tot x - x i - x j) (max (x i) (x j)) ≤ M := max_le h1 (max_le h2 h3)
  exact le_trans (by linarith) (le_max_right _ _)

lemma psi2_symm (i j : Fin q) : psi2 x i j = psi2 x j i := by
  unfold psi2; rw [add_comm]

lemma delta_symm (i j : Fin q) : delta x i j = delta x j i := by
  unfold delta; rw [max_comm (x i) (x j), sub_right_comm]

/-- Pairs avoiding the maximal leg: `ψ2 = δ` (the rest block `R ≥ x a` dominates). -/
lemma psi2_eq_delta_of_rest (hx : ∀ i, 0 ≤ x i) {a i j : Fin q} (ha : ∀ k, x k ≤ x a)
    (hia : i ≠ a) (hja : j ≠ a) (hij : i ≠ j) : psi2 x i j = delta x i j := by
  have ht := triple_le_tot x hx hij hia hja
  have hR : max (tot x - x i - x j) (max (x i) (x j)) = tot x - x i - x j :=
    max_eq_left (max_le (by linarith [ha i]) (by linarith [ha j]))
  unfold delta psi2
  rw [hR]
  congr 1
  linarith [two_half x]

lemma psi1_eq_zero (hx : ∀ i, 0 ≤ x i) {a i : Fin q} (ha : ∀ k, x k ≤ x a) (hia : i ≠ a) :
    psi1 x i = 0 := by
  have := pair_le_tot x hx hia
  unfold psi1
  exact max_eq_left (by linarith [ha i, two_half x])

/-- Gap of a pair through the maximal leg: `ψ2 a j − δ a j ≤ κ_j^+`, `κ_j = 2 x a + x j − tot`. -/
lemma gap_a {a j : Fin q} (ha : ∀ k, x k ≤ x a) :
    psi2 x a j - delta x a j ≤ max 0 (2 * x a + x j - tot x) := by
  have hK := le_max_right 0 (2 * x a + x j - tot x)
  have hK0 := le_max_left 0 (2 * x a + x j - tot x)
  have hd0 := delta_nonneg x a j
  have h2 := two_half x
  have : psi2 x a j ≤ delta x a j + max 0 (2 * x a + x j - tot x) := by
    unfold psi2
    refine max_le (by linarith) ?_
    rcases le_total (x a) (tot x - x a - x j) with hR | hR
    · have := delta_ge x (M := tot x - x a - x j) le_rfl hR (by linarith [ha j])
      linarith
    · have := delta_ge x (M := x a) hR le_rfl (ha j)
      linarith
  linarith

/-- Key bound: `Σ_{j ≠ a, r} κ_j^+ ≤ x a − x r` (non-dominant case). -/
lemma key_bound (hx : ∀ i, 0 ≤ x i) {a r : Fin q} (ha : ∀ k, x k ≤ x a)
    (hnd : 2 * x a ≤ tot x) (hra : r ≠ a) :
    ∑ j ∈ (U r).erase a, max 0 (2 * x a + x j - tot x) ≤ x a - x r := by
  have haU : a ∈ U r := mem_erase.2 ⟨hra.symm, mem_univ a⟩
  have hsum : ∑ j ∈ (U r).erase a, x j = tot x - x r - x a := by
    rw [sum_erase_eq_sub haU, sum_erase_eq_sub (mem_univ r)]
    rfl
  by_cases hex : ∃ j1 ∈ (U r).erase a, 0 < 2 * x a + x j1 - tot x
  · obtain ⟨j1, hj1, hpos⟩ := hex
    rw [← add_sum_erase _ _ hj1, max_eq_right hpos.le]
    have hle : ∑ j ∈ ((U r).erase a).erase j1, max 0 (2 * x a + x j - tot x)
        ≤ ∑ j ∈ ((U r).erase a).erase j1, x j :=
      sum_le_sum fun j _ => max_le (hx j) (by linarith)
    have hW1 : ∑ j ∈ ((U r).erase a).erase j1, x j = ∑ j ∈ (U r).erase a, x j - x j1 :=
      sum_erase_eq_sub hj1
    linarith
  · simp only [not_exists, not_and, not_lt] at hex
    rw [sum_eq_zero fun j hj => max_eq_left (hex j hj)]
    linarith [ha r]

end legs

/-! ## The three cases -/

/-- `Ψ a = (h − x a)^+` for a maximal leg `a` (both regimes). -/
theorem Psi_self (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) {a : Fin q} (ha : ∀ k, x k ≤ x a) :
    Psi x a = max 0 (half x - x a) := by
  have hP : pairSum (U a) (psi2 x) = pairSum (U a) (delta x) :=
    pairSum_congr _ fun i hi j hj hij =>
      psi2_eq_delta_of_rest x hx ha (ne_of_mem_erase hi) (ne_of_mem_erase hj) hij
  have hS : ∑ i ∈ U a, psi1 x i = 0 :=
    sum_eq_zero fun i hi => psi1_eq_zero x hx ha (ne_of_mem_erase hi)
  unfold Psi
  rw [hP, hS]
  ring

/-- Dominant regime (`tot ≤ 2 x a`), `r ≠ a`: `0 ≤ Ψ r`. -/
theorem Psi_ge_dom (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) {a r : Fin q} (ha : ∀ k, x k ≤ x a)
    (hdom : tot x ≤ 2 * x a) (hra : r ≠ a) : 0 ≤ Psi x r := by
  have haU : a ∈ U r := mem_erase.2 ⟨hra.symm, mem_univ a⟩
  have h2 := two_half x
  have hP : pairSum (U r) (psi2 x) = pairSum (U r) (star a (fun j => x a + x j - half x)) := by
    refine pairSum_congr _ fun i _ j _ hij => ?_
    unfold star psi2
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij), add_zero]
      exact max_eq_right (by linarith [hx j])
    · by_cases hja : j = a
      · subst hja
        rw [ite_eq_right hia, ite_eq_left rfl, zero_add, max_eq_right (by linarith [hx i])]
        ring
      · rw [ite_eq_right hia, ite_eq_right hja, add_zero]
        have := triple_le_tot x hx hij hia hja
        exact max_eq_left (by linarith)
  rw [pairSum_star, ite_eq_left haU] at hP
  have hS : ∑ i ∈ U r, psi1 x i = x a - half x := by
    rw [sum_eq_single_of_mem a haU fun i _ hia => psi1_eq_zero x hx ha hia]
    unfold psi1
    exact max_eq_right (by linarith)
  have hc : (((U r).erase a).card : ℝ) = (q : ℝ) - 2 := by
    have h1 : ((U r).erase a).card + 1 = (U r).card := card_erase_add_one haU
    have h3 : (U r).card + 1 = (univ : Finset (Fin q)).card :=
      card_erase_add_one (mem_univ r)
    rw [card_univ, Fintype.card_fin] at h3
    have h4 : ((U r).erase a).card + 2 = q := by omega
    have h5 : (((U r).erase a).card : ℝ) + 2 = q := by exact_mod_cast h4
    linarith
  have hW : ∑ j ∈ (U r).erase a, (x a + x j - half x)
      = ((q : ℝ) - 2) * (x a - half x) + (tot x - x r - x a) := by
    rw [sum_sub_distrib, sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul]
    rw [sum_erase_eq_sub haU, sum_erase_eq_sub (mem_univ r), hc]
    unfold tot
    ring
  have hδ := pairSum_nonneg (U r) (fun i j => delta_nonneg x i j)
  have hm : half x - x r ≤ max 0 (half x - x r) := le_max_right _ _
  have key : (half x - x r) - (((q : ℝ) - 2) * (x a - half x) + (tot x - x r - x a))
      + ((q : ℝ) - 3) * (x a - half x) = 2 * half x - tot x := by ring
  unfold Psi
  rw [hP, hW, hS]
  linarith

/-- Non-dominant regime (`2 x a ≤ tot`), `r ≠ a`: `h − x a ≤ Ψ r`. -/
theorem Psi_ge_nondom (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) {a r : Fin q} (ha : ∀ k, x k ≤ x a)
    (hnd : 2 * x a ≤ tot x) (hra : r ≠ a) : half x - x a ≤ Psi x r := by
  have haU : a ∈ U r := mem_erase.2 ⟨hra.symm, mem_univ a⟩
  have hgap : pairSum (U r) (psi2 x) - pairSum (U r) (delta x)
      ≤ pairSum (U r) (star a (fun j => max 0 (2 * x a + x j - tot x))) := by
    refine pairSum_le_of_sub _ fun i _ j _ hij => ?_
    unfold star
    by_cases hia : i = a
    · subst hia
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij), add_zero]
      exact gap_a x ha
    · by_cases hja : j = a
      · subst hja
        rw [ite_eq_right hia, ite_eq_left rfl, zero_add, psi2_symm, delta_symm]
        exact gap_a x ha
      · rw [ite_eq_right hia, ite_eq_right hja, add_zero]
        linarith [psi2_eq_delta_of_rest x hx ha hia hja hij]
  rw [pairSum_star, ite_eq_left haU] at hgap
  have hk := key_bound x hx ha hnd hra
  have h2 := two_half x
  have hS : ∑ i ∈ U r, psi1 x i = 0 :=
    sum_eq_zero fun i _ => by unfold psi1; exact max_eq_left (by linarith [ha i])
  have hm : half x - x r ≤ max 0 (half x - x r) := le_max_right _ _
  unfold Psi
  rw [hS]
  linarith

/-- Audit form: `Ψ` with genuine strict-pair sums `Σ_{i<j ∈ U r}`. -/
theorem Psi_eq_strict (x : Fin q → ℝ) (r : Fin q) :
    Psi x r = max 0 (half x - x r)
      - ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j), psi2 x i j
      + ((q : ℝ) - 3) * ∑ i ∈ U r, psi1 x i
      + ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j), delta x i j := by
  unfold Psi
  rw [pairSum_eq_lt _ _ (psi2_symm x), pairSum_eq_lt _ _ (delta_symm x)]

/-! ## Main theorem and corollary -/

/-- **EI-021 core.** For `x ≥ 0` and a maximal leg `a`:
`(∀ r, (h − x a)^+ ≤ Ψ r) ∧ Ψ a = (h − x a)^+`. -/
theorem main (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (a : Fin q) (ha : ∀ i, x i ≤ x a) :
    (∀ r, max 0 (half x - x a) ≤ Psi x r) ∧ Psi x a = max 0 (half x - x a) := by
  refine ⟨fun r => ?_, Psi_self x hx ha⟩
  by_cases hra : r = a
  · subst hra
    exact (Psi_self x hx ha).ge
  have h2 := two_half x
  rcases le_total (2 * x a) (tot x) with hnd | hdom
  · rw [max_eq_right (by linarith)]
    exact Psi_ge_nondom x hx ha hnd hra
  · rw [max_eq_left (by linarith)]
    exact Psi_ge_dom x hx ha hdom hra

/-- **Corollary.** `min_r Ψ r = (h − max_i x i)^+` (for `q ≥ 1`, `x ≥ 0`). -/
theorem min_Psi (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (hne : (univ : Finset (Fin q)).Nonempty) :
    univ.inf' hne (Psi x) = max 0 (half x - univ.sup' hne x) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ x hne
  have hsup : univ.sup' hne x = x a :=
    le_antisymm (sup'_le _ _ fun i _ => ha i (mem_univ i)) (le_sup' x (mem_univ a))
  have hm := main x hx a fun i => ha i (mem_univ i)
  rw [hsup]
  exact le_antisymm ((inf'_le _ (mem_univ a)).trans hm.2.le) (le_inf' _ _ fun r _ => hm.1 r)

end EI021

namespace EI021Model

open EI021

variable {T q m : ℕ}

/-! ## O1: the model -/

/-- `[a ≠ b]` as a real `0/1` indicator. -/
noncomputable def neI {α : Type*} [DecidableEq α] (a b : α) : ℝ := if a = b then 0 else 1

/-- Linear functional `Φ_L(F) = ½ Σ_{t,u} L t u * F t u`. -/
noncomputable def Phi (L : Fin T → Fin T → ℝ) (F : Fin T → Fin T → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t, ∑ u, L t u * F t u

/-- Terminal cut function `Λ(g) = ½ Σ_{t,u} lam t u [g t ≠ g u]`. -/
noncomputable def Lam (lam : Fin T → Fin T → ℝ) (g : Fin T → Fin m) : ℝ :=
  Phi lam (fun t u => neI (g t) (g u))

/-- Cut of the labelling `g` with the interior vertex placed in block `c`. -/
noncomputable def cutAt (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (g : Fin T → Fin m) (c : Fin m) : ℝ :=
  Lam lam g + ∑ t, s t * neI (g t) c

/-- Multiway cut `M(g) = min_c cutAt g c`. -/
noncomputable def M (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (g : Fin T → Fin m) [NeZero m] : ℝ :=
  univ.inf' ⟨0, mem_univ _⟩ (cutAt s lam g)

/-- Block legs `x c = Σ_{f t = c} s t`. -/
noncomputable def bx (s : Fin T → ℝ) (f : Fin T → Fin q) (c : Fin q) : ℝ :=
  ∑ t ∈ univ.filter (fun t => f t = c), s t

/-- Block weights `L c d = Σ_{f t = c} Σ_{f u = d} lam t u`. -/
noncomputable def bL (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q) (c d : Fin q) : ℝ :=
  ∑ t ∈ univ.filter (fun t => f t = c), ∑ u ∈ univ.filter (fun u => f u = d), lam t u

/-- Bipartition of the blocks: `Y ↦ 0`, complement `↦ 1`. -/
def two (Y : Finset (Fin q)) (c : Fin q) : Fin 2 := if c ∈ Y then 0 else 1

/-- Pair-isolating 3-partition `{P_i, P_j, R_ij}`: `i ↦ 0`, `j ↦ 1`, rest `↦ 2`. -/
def three (i j : Fin q) (c : Fin q) : Fin 3 := if c = i then 0 else if c = j then 1 else 2

/-- `R_ij = [q] ∖ {i, j}`. -/
def Rest (i j : Fin q) : Finset (Fin q) := (univ.erase i).erase j

/-- Bipartite data of the model: `S(∪_{k∈Y} P_k)`. -/
noncomputable def S2 (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q)
    (Y : Finset (Fin q)) : ℝ :=
  M s lam (fun t => two Y (f t))

/-- 3-way data of the model: `M({P_i, P_j, R_ij})`. -/
noncomputable def S3 (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q)
    (i j : Fin q) : ℝ :=
  M s lam (fun t => three i j (f t))

/-- Closed form `Ψ_r` written in data terms (literal strict pair sums `i < j`). -/
noncomputable def PsiData (S2 : Finset (Fin q) → ℝ) (S3 : Fin q → Fin q → ℝ) (r : Fin q) : ℝ :=
  -(1 / 2 : ℝ) * (S2 {r} - ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j), S2 {i, j}
      + ((q : ℝ) - 3) * ∑ i ∈ U r, S2 {i})
  + ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j),
      (S3 i j - (1 / 2 : ℝ) * (S2 (Rest i j) + S2 {i} + S2 {j}))

/-! ## Linear-functional calculus -/

lemma Phi_add (L F G : Fin T → Fin T → ℝ) :
    Phi L (fun c d => F c d + G c d) = Phi L F + Phi L G := by
  unfold Phi
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  ring

lemma Phi_sub (L F G : Fin T → Fin T → ℝ) :
    Phi L (fun c d => F c d - G c d) = Phi L F - Phi L G := by
  unfold Phi
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  ring

lemma Phi_smul (L F : Fin T → Fin T → ℝ) (a : ℝ) :
    Phi L (fun c d => a * F c d) = a * Phi L F := by
  simp only [Phi, mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

lemma Phi_zero (L F : Fin T → Fin T → ℝ) (h : ∀ c d, F c d = 0) : Phi L F = 0 := by
  unfold Phi
  simp [h]

lemma Phi_sum {ι : Type*} [DecidableEq ι] (L : Fin T → Fin T → ℝ) (s : Finset ι)
    (F : ι → Fin T → Fin T → ℝ) :
    Phi L (fun c d => ∑ i ∈ s, F i c d) = ∑ i ∈ s, Phi L (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [Phi]
  | insert a s ha ih =>
    rw [sum_insert ha]
    have e : (fun c d => ∑ i ∈ insert a s, F i c d) = fun c d => F a c d + ∑ i ∈ s, F i c d := by
      funext c d
      exact sum_insert ha
    rw [e, Phi_add, ih]

lemma pairSum_Phi (L : Fin q → Fin q → ℝ) (s : Finset (Fin q))
    (F : Fin q → Fin q → Fin q → Fin q → ℝ) :
    pairSum s (fun i j => Phi L (F i j)) = Phi L (fun c d => pairSum s (fun i j => F i j c d)) := by
  unfold pairSum
  rw [Phi_smul, Phi_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Phi_sum]

/-! ## Pair-sum algebra -/

lemma pairSum_lin (s : Finset (Fin q)) (F G : Fin q → Fin q → ℝ) (g : Fin q → ℝ) :
    pairSum s (fun i j => F i j + (g i + g j) - 2 * G i j)
      = pairSum s F + ((s.card : ℝ) - 1) * ∑ i ∈ s, g i - 2 * pairSum s G := by
  have hin : ∀ i ∈ s, ∑ j ∈ s.erase i, (F i j + (g i + g j) - 2 * G i j)
      = ∑ j ∈ s.erase i, F i j + ((s.card : ℝ) * g i + ∑ j ∈ s, g j - 2 * g i)
        - 2 * ∑ j ∈ s.erase i, G i j := by
    intro i hi
    have e : ∑ j ∈ s.erase i, (g i + g j) = ∑ j ∈ s, (g i + g j) - (g i + g i) :=
      sum_erase_eq_sub hi
    have e2 : ∑ j ∈ s, (g i + g j) = (s.card : ℝ) * g i + ∑ j ∈ s, g j := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have e3 : ∑ j ∈ s.erase i, (F i j + (g i + g j) - 2 * G i j)
        = ∑ j ∈ s.erase i, F i j + ∑ j ∈ s.erase i, (g i + g j) - 2 * ∑ j ∈ s.erase i, G i j := by
      rw [sum_sub_distrib, sum_add_distrib, mul_sum]
    rw [e3, e, e2]
    ring
  unfold pairSum
  rw [sum_congr rfl hin]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

lemma pairSum_formula (s : Finset (Fin q)) (A B : Fin q → ℝ) :
    pairSum s (fun i j => (A i + B i - 2 * (A i * B i)) + (A j + B j - 2 * (A j * B j))
      - 2 * (A i * B j + A j * B i))
    = ((s.card : ℝ) - 1) * (∑ i ∈ s, A i + ∑ i ∈ s, B i - 2 * ∑ i ∈ s, A i * B i)
      - 2 * ((∑ i ∈ s, A i) * (∑ i ∈ s, B i) - ∑ i ∈ s, A i * B i) := by
  have hin : ∀ i ∈ s, ∑ j ∈ s.erase i, ((A i + B i - 2 * (A i * B i))
      + (A j + B j - 2 * (A j * B j)) - 2 * (A i * B j + A j * B i))
      = (s.card : ℝ) * (A i + B i - 2 * (A i * B i))
        + (∑ j ∈ s, A j + ∑ j ∈ s, B j - 2 * ∑ j ∈ s, A j * B j)
        - 2 * (A i * ∑ j ∈ s, B j + (∑ j ∈ s, A j) * B i)
        - (2 * (A i + B i - 2 * (A i * B i)) - 4 * (A i * B i)) := by
    intro i hi
    rw [sum_erase_eq_sub hi]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
    ring
  unfold pairSum
  rw [sum_congr rfl hin]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul]
  ring

lemma card_U (r : Fin q) : (((U r).card : ℕ) : ℝ) = (q : ℝ) - 1 := by
  have h3 : (U r).card + 1 = (univ : Finset (Fin q)).card := card_erase_add_one (mem_univ r)
  rw [card_univ, Fintype.card_fin] at h3
  have h5 : ((U r).card : ℝ) + 1 = q := by exact_mod_cast h3
  linarith

/-! ## O2: coarse-graining and the leg part -/

lemma sum_fiber_mul (f : Fin T → Fin q) (a : Fin T → ℝ) (k : Fin q → ℝ) :
    ∑ t, a t * k (f t) = ∑ c, (∑ t ∈ univ.filter (fun t => f t = c), a t) * k c := by
  rw [← sum_fiberwise univ f (fun t => a t * k (f t))]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_filter.1 ht).2]

lemma Lam_comp (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q) (G : Fin q → Fin m) :
    Lam lam (fun t => G (f t)) = Lam (bL lam f) G := by
  unfold Lam Phi bL
  congr 1
  have h1 : ∀ t, ∑ u, lam t u * neI (G (f t)) (G (f u))
      = ∑ d, (∑ u ∈ univ.filter (fun u => f u = d), lam t u) * neI (G (f t)) (G d) :=
    fun t => sum_fiber_mul f (lam t) (fun d => neI (G (f t)) (G d))
  have h2 : ∀ d, ∑ t, (∑ u ∈ univ.filter (fun u => f u = d), lam t u) * neI (G (f t)) (G d)
      = ∑ c, (∑ t ∈ univ.filter (fun t => f t = c), ∑ u ∈ univ.filter (fun u => f u = d), lam t u)
          * neI (G c) (G d) :=
    fun d => sum_fiber_mul f (fun t => ∑ u ∈ univ.filter (fun u => f u = d), lam t u)
      (fun c => neI (G c) (G d))
  rw [sum_congr rfl fun t _ => h1 t, sum_comm, sum_congr rfl fun d _ => h2 d, sum_comm]

lemma cutAt_comp (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q)
    (G : Fin q → Fin m) (c : Fin m) :
    cutAt s lam (fun t => G (f t)) c = cutAt (bx s f) (bL lam f) G c := by
  unfold cutAt
  rw [Lam_comp]
  congr 1
  exact sum_fiber_mul f s (fun c' => neI (G c') c)

/-- **O2 / Lemma 2 (coarse-graining).** Every multiway cut of a labelling that factors through the
block map `f` equals the multiway cut of the merged (block) model. -/
theorem M_comp (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q)
    (G : Fin q → Fin m) [NeZero m] :
    M s lam (fun t => G (f t)) = M (bx s f) (bL lam f) G := by
  have h : cutAt s lam (fun t => G (f t)) = cutAt (bx s f) (bL lam f) G :=
    funext (cutAt_comp s lam f G)
  unfold M
  rw [h]

lemma sum_mul_neI (y : Fin m → ℝ) (c : Fin m) : ∑ c', y c' * neI c' c = ∑ c', y c' - y c := by
  have h : ∀ c', y c' * neI c' c = y c' - (if c' = c then y c' else 0) := by
    intro c'
    unfold neI
    split_ifs <;> ring
  rw [sum_congr rfl fun c' _ => h c', sum_sub_distrib, sum_ite_eq']
  simp

lemma sum_bx (s : Fin T → ℝ) (f : Fin T → Fin q) : ∑ c, bx s f c = tot s :=
  sum_fiberwise univ f s

lemma bx_nonneg (s : Fin T → ℝ) (hs : ∀ t, 0 ≤ s t) (f : Fin T → Fin q) (c : Fin q) :
    0 ≤ bx s f c :=
  sum_nonneg fun t _ => hs t

/-- **O2 (leg part).** `M(g) = Λ(g) + tot − x a` for a maximal block leg `a`
(block legs `x = bx s g`), i.e. `M(g) = Λ(g) + tot − max_c x c`. -/
theorem M_eq_max (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (g : Fin T → Fin m) [NeZero m]
    (a : Fin m) (ha : ∀ c, bx s g c ≤ bx s g a) :
    M s lam g = Lam lam g + tot s - bx s g a := by
  have hcut : ∀ c, cutAt s lam g c = Lam lam g + tot s - bx s g c := by
    intro c
    unfold cutAt
    have h1 : ∑ t, s t * neI (g t) c = ∑ c', bx s g c' * neI c' c :=
      sum_fiber_mul g s (fun c' => neI c' c)
    rw [h1, sum_mul_neI, sum_bx]
    ring
  unfold M
  apply le_antisymm
  · exact (inf'_le _ (mem_univ a)).trans (hcut a).le
  · exact le_inf' _ _ fun c _ => by rw [hcut c]; linarith [ha c]

/-! ## Block-level evaluation of the data -/

noncomputable def ind (Y : Finset (Fin q)) (c : Fin q) : ℝ := if c ∈ Y then 1 else 0
noncomputable def ec (c k : Fin q) : ℝ := if c = k then 1 else 0
noncomputable def xs (x : Fin q → ℝ) (Y : Finset (Fin q)) : ℝ := ∑ c, x c * ind Y c
noncomputable def chi2 (Y : Finset (Fin q)) (c d : Fin q) : ℝ := neI (two Y c) (two Y d)
/-- Block-model data. -/
noncomputable def s2b (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (Y : Finset (Fin q)) : ℝ :=
  M x L (two Y)
noncomputable def s3b (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (i j : Fin q) : ℝ :=
  M x L (three i j)

lemma f2_10 : (1 : Fin 2) ≠ 0 := by decide
lemma f3_01 : (0 : Fin 3) ≠ 1 := by decide
lemma f3_02 : (0 : Fin 3) ≠ 2 := by decide
lemma f3_12 : (1 : Fin 3) ≠ 2 := by decide

lemma inf'_fin2 (F : Fin 2 → ℝ) (h : (univ : Finset (Fin 2)).Nonempty) :
    univ.inf' h F = min (F 0) (F 1) := by
  apply le_antisymm
  · exact le_min (inf'_le _ (mem_univ 0)) (inf'_le _ (mem_univ 1))
  · exact le_inf' _ _ fun c _ => by fin_cases c <;> simp

lemma inf'_fin3 (F : Fin 3 → ℝ) (h : (univ : Finset (Fin 3)).Nonempty) :
    univ.inf' h F = min (F 0) (min (F 1) (F 2)) := by
  apply le_antisymm
  · exact le_min (inf'_le _ (mem_univ 0)) (le_min (inf'_le _ (mem_univ 1)) (inf'_le _ (mem_univ 2)))
  · exact le_inf' _ _ fun c _ => by fin_cases c <;> simp

lemma sum_x_ec (x : Fin q → ℝ) (i : Fin q) : ∑ c, x c * ec c i = x i := by
  simp [ec]

lemma sum_ec (c : Fin q) : ∑ j, ec c j = 1 := by simp [ec]

lemma sum_ec_U (c r : Fin q) : ∑ i ∈ U r, ec c i = 1 - ec c r := by
  rw [sum_erase_eq_sub (mem_univ r), sum_ec]

lemma ind_single (i c : Fin q) : ind {i} c = ec c i := by simp [ind, ec]

lemma ind_pair {i j : Fin q} (hij : i ≠ j) (c : Fin q) : ind {i, j} c = ec c i + ec c j := by
  by_cases hci : c = i
  · subst hci; simp [ind, ec, hij]
  · by_cases hcj : c = j
    · subst hcj; simp [ind, ec, hci]
    · simp [ind, ec, hci, hcj]

lemma ind_R {i j : Fin q} (hij : i ≠ j) (c : Fin q) : ind (Rest i j) c = 1 - ec c i - ec c j := by
  by_cases hci : c = i
  · subst hci; simp [ind, ec, Rest, hij]
  · by_cases hcj : c = j
    · subst hcj; simp [ind, ec, Rest, hci]
    · simp [ind, ec, Rest, hci, hcj]

lemma xs_single (x : Fin q → ℝ) (i : Fin q) : xs x {i} = x i := by
  unfold xs
  simp only [ind_single]
  exact sum_x_ec x i

lemma xs_pair (x : Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) : xs x {i, j} = x i + x j := by
  unfold xs
  simp only [ind_pair hij, mul_add, sum_add_distrib, sum_x_ec]

lemma xs_R (x : Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) : xs x (Rest i j) = tot x - x i - x j := by
  unfold xs
  simp only [ind_R hij, mul_sub, mul_one, sum_sub_distrib, sum_x_ec]
  rfl

lemma M_two (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (Y : Finset (Fin q)) :
    M x L (two Y) = Lam L (two Y) + min (tot x - xs x Y) (xs x Y) := by
  have c0 : cutAt x L (two Y) 0 = Lam L (two Y) + (tot x - xs x Y) := by
    unfold cutAt
    congr 1
    have h : ∀ c, x c * neI (two Y c) 0 = x c - x c * ind Y c := by
      intro c
      by_cases hc : c ∈ Y <;> simp [neI, two, ind, hc]
    rw [sum_congr rfl fun c _ => h c, sum_sub_distrib]
    rfl
  have c1 : cutAt x L (two Y) 1 = Lam L (two Y) + xs x Y := by
    unfold cutAt
    congr 1
    have h : ∀ c, x c * neI (two Y c) 1 = x c * ind Y c := by
      intro c
      by_cases hc : c ∈ Y <;> simp [neI, two, ind, hc, f2_10.symm]
    rw [sum_congr rfl fun c _ => h c]
    rfl
  have hM : M x L (two Y) = min (cutAt x L (two Y) 0) (cutAt x L (two Y) 1) := inf'_fin2 _ _
  rw [hM, c0, c1]
  exact min_add_add_left _ _ _

lemma M_three (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) :
    M x L (three i j) = Lam L (three i j) + min (tot x - x i) (min (tot x - x j) (x i + x j)) := by
  have p0 : ∀ c, x c * neI (three i j c) 0 = x c - x c * ec c i := by
    intro c
    by_cases hci : c = i
    · subst hci; simp [neI, three, ec]
    · by_cases hcj : c = j
      · subst hcj; simp [neI, three, ec, hci, f3_01.symm]
      · simp [neI, three, ec, hci, hcj, f3_02.symm]
  have p1 : ∀ c, x c * neI (three i j c) 1 = x c - x c * ec c j := by
    intro c
    by_cases hci : c = i
    · subst hci; simp [neI, three, ec, hij]
    · by_cases hcj : c = j
      · subst hcj; simp [neI, three, ec, hci]
      · simp [neI, three, ec, hci, hcj, f3_12.symm]
  have p2 : ∀ c, x c * neI (three i j c) 2 = x c * ec c i + x c * ec c j := by
    intro c
    by_cases hci : c = i
    · subst hci; simp [neI, three, ec, hij, f3_02]
    · by_cases hcj : c = j
      · subst hcj; simp [neI, three, ec, hci, f3_12]
      · simp [neI, three, ec, hci, hcj]
  have c0 : cutAt x L (three i j) 0 = Lam L (three i j) + (tot x - x i) := by
    unfold cutAt
    rw [sum_congr rfl fun c _ => p0 c, sum_sub_distrib, sum_x_ec]
    rfl
  have c1 : cutAt x L (three i j) 1 = Lam L (three i j) + (tot x - x j) := by
    unfold cutAt
    rw [sum_congr rfl fun c _ => p1 c, sum_sub_distrib, sum_x_ec]
    rfl
  have c2 : cutAt x L (three i j) 2 = Lam L (three i j) + (x i + x j) := by
    unfold cutAt
    rw [sum_congr rfl fun c _ => p2 c, sum_add_distrib, sum_x_ec, sum_x_ec]
  have hM : M x L (three i j)
      = min (cutAt x L (three i j) 0) (min (cutAt x L (three i j) 1) (cutAt x L (three i j) 2)) :=
    inf'_fin3 _ _
  rw [hM, c0, c1, c2, min_add_add_left, min_add_add_left]

/-! ## O3: cut cancellation (the Λ parts) -/

lemma chi_two (Y : Finset (Fin q)) (c d : Fin q) :
    chi2 Y c d = ind Y c + ind Y d - 2 * (ind Y c * ind Y d) := by
  by_cases hc : c ∈ Y <;> by_cases hd : d ∈ Y <;>
    simp [chi2, neI, two, ind, hc, hd, f2_10.symm]; norm_num

lemma chi2_single (i c d : Fin q) :
    chi2 {i} c d = ec c i + ec d i - 2 * (ec c i * ec d i) := by
  rw [chi_two, ind_single, ind_single]

lemma chi2_pair {i j : Fin q} (hij : i ≠ j) (c d : Fin q) :
    chi2 {i, j} c d = (ec c i + ec d i - 2 * (ec c i * ec d i))
      + (ec c j + ec d j - 2 * (ec c j * ec d j)) - 2 * (ec c i * ec d j + ec c j * ec d i) := by
  rw [chi_two, ind_pair hij, ind_pair hij]
  ring

lemma chi3 {i j : Fin q} (hij : i ≠ j) (c d : Fin q) :
    2 * neI (three i j c) (three i j d) = chi2 (Rest i j) c d + chi2 {i} c d + chi2 {j} c d := by
  simp only [chi_two, ind_R hij, ind_single]
  by_cases hci : c = i <;> by_cases hcj : c = j <;> by_cases hdi : d = i <;> by_cases hdj : d = j <;>
    simp_all [neI, three, ec, f3_02, f3_12, f3_01.symm, f3_02.symm, f3_12.symm] <;> norm_num

lemma bracket (r c d : Fin q) :
    chi2 {r} c d - pairSum (U r) (fun i j => chi2 {i, j} c d)
      + ((q : ℝ) - 3) * ∑ i ∈ U r, chi2 {i} c d = 0 := by
  have h1 : pairSum (U r) (fun i j => chi2 {i, j} c d)
      = pairSum (U r) (fun i j => (ec c i + ec d i - 2 * (ec c i * ec d i))
          + (ec c j + ec d j - 2 * (ec c j * ec d j)) - 2 * (ec c i * ec d j + ec c j * ec d i)) :=
    pairSum_congr _ fun i _ j _ hij => chi2_pair hij c d
  have h3 : ∑ i ∈ U r, chi2 {i} c d
      = ∑ i ∈ U r, ec c i + ∑ i ∈ U r, ec d i - 2 * ∑ i ∈ U r, ec c i * ec d i := by
    rw [sum_congr rfl fun i _ => chi2_single i c d, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [h1, pairSum_formula (U r) (ec c) (ec d), h3, chi2_single, sum_ec_U, sum_ec_U, card_U]
  ring

/-- **O3 (Λ cancellation).** `Λ{r} − Σ_{i<j∈U} Λ{i,j} + (q−3) Σ_{i∈U} Λ{i} = 0`
(pair sums written as `pairSum`; arbitrary weights `L`). -/
theorem Lam_cancel (L : Fin q → Fin q → ℝ) (r : Fin q) :
    Lam L (two {r}) - pairSum (U r) (fun i j => Lam L (two {i, j}))
      + ((q : ℝ) - 3) * ∑ i ∈ U r, Lam L (two {i}) = 0 := by
  have e1 : pairSum (U r) (fun i j => Lam L (two {i, j}))
      = Phi L (fun c d => pairSum (U r) (fun i j => chi2 {i, j} c d)) :=
    pairSum_Phi L (U r) (fun i j => chi2 {i, j})
  have e2 : ∑ i ∈ U r, Lam L (two {i}) = Phi L (fun c d => ∑ i ∈ U r, chi2 {i} c d) :=
    (Phi_sum L (U r) (fun i => chi2 {i})).symm
  have e3 : Lam L (two {r}) = Phi L (fun c d => chi2 {r} c d) := rfl
  rw [e1, e2, e3, ← Phi_smul, ← Phi_sub, ← Phi_add]
  exact Phi_zero L _ fun c d => bracket r c d

/-- **O3 (3-way Λ).** `2 Λ({P_i,P_j,R_ij}) = Λ(R_ij) + Λ(P_i) + Λ(P_j)`. -/
theorem Lam_three (L : Fin q → Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) :
    2 * Lam L (three i j) = Lam L (two (Rest i j)) + Lam L (two {i}) + Lam L (two {j}) := by
  have e : (fun c d => 2 * neI (three i j c) (three i j d))
      = fun c d => chi2 (Rest i j) c d + chi2 {i} c d + chi2 {j} c d :=
    funext₂ fun c d => chi3 hij c d
  have h1 : 2 * Lam L (three i j) = Phi L (fun c d => 2 * neI (three i j c) (three i j d)) :=
    (Phi_smul L (fun c d => neI (three i j c) (three i j d)) 2).symm
  rw [h1, e, Phi_add, Phi_add]
  rfl

lemma sum_chi2_single (c d : Fin q) : ∑ j, chi2 {j} c d = 2 * neI c d := by
  have h2 : ∑ j, ec c j * ec d j = 1 - neI c d := by
    unfold ec neI
    by_cases h : c = d
    · subst h; simp
    · simp [h]
  rw [sum_congr rfl fun j _ => chi2_single j c d, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_ec, sum_ec, h2]
  ring

lemma Lam_sum_single (L : Fin q → Fin q → ℝ) : ∑ j, Lam L (two {j}) = 2 * Lam L id := by
  have e1 : ∑ j, Lam L (two {j}) = Phi L (fun c d => ∑ j, chi2 {j} c d) :=
    (Phi_sum L univ (fun j => chi2 {j})).symm
  have e2 : (fun c d : Fin q => ∑ j, chi2 {j} c d) = fun c d : Fin q => 2 * neI c d :=
    funext₂ fun c d => sum_chi2_single c d
  rw [e1, e2, Phi_smul]
  rfl

/-! ## O3: the leg parts -/

lemma min_two_a (t y : ℝ) : min (t - y) y = y - 2 * max 0 (y - t / 2) := by
  rcases le_total y (t / 2) with h | h
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma min_two_b (t y : ℝ) : min (t - y) y = (t - y) - 2 * max 0 (t / 2 - y) := by
  rcases le_total y (t / 2) with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring

lemma leg3 (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ t) :
    min (t - a) (min (t - b) (a + b))
      - (1 / 2 : ℝ) * (min (t - (t - a - b)) (t - a - b) + min (t - a) a + min (t - b) b)
      = max 0 (t / 2 - max (t - a - b) (max a b)) := by
  have hc : t - (t - a - b) = a + b := by ring
  rw [hc]
  rcases le_total (t - a - b) (max a b) with hcm | hcm
  · rcases le_total b a with hba | hba
    · -- `a` is a maximal block
      have hca : t - a - b ≤ a := by rw [max_eq_left hba] at hcm; exact hcm
      have hM : max (t - a - b) (max a b) = a := by rw [max_eq_right hcm, max_eq_left hba]
      have e1 : min (t - a) (min (t - b) (a + b)) = t - a :=
        min_eq_left (le_min (show t - a ≤ t - b by linarith) (show t - a ≤ a + b by linarith))
      have e2 : min (a + b) (t - a - b) = t - a - b := min_eq_right (by linarith)
      have e3 : min (t - b) b = b := min_eq_right (by linarith)
      rw [hM, e1, e2, e3]
      rcases le_total (2 * a) t with hd | hd
      · rw [min_eq_right (show a ≤ t - a by linarith),
          max_eq_right (show (0 : ℝ) ≤ t / 2 - a by linarith)]
        ring
      · rw [min_eq_left (show t - a ≤ a by linarith), max_eq_left (show t / 2 - a ≤ 0 by linarith)]
        ring
    · -- `b` is a maximal block
      have hcb : t - a - b ≤ b := by rw [max_eq_right hba] at hcm; exact hcm
      have hM : max (t - a - b) (max a b) = b := by rw [max_eq_right hcm, max_eq_right hba]
      have e1 : min (t - a) (min (t - b) (a + b)) = t - b := by
        rw [min_eq_left (show t - b ≤ a + b by linarith), min_eq_right (show t - b ≤ t - a by linarith)]
      have e2 : min (a + b) (t - a - b) = t - a - b := min_eq_right (by linarith)
      have e3 : min (t - a) a = a := min_eq_right (by linarith)
      rw [hM, e1, e2, e3]
      rcases le_total (2 * b) t with hd | hd
      · rw [min_eq_right (show b ≤ t - b by linarith),
          max_eq_right (show (0 : ℝ) ≤ t / 2 - b by linarith)]
        ring
      · rw [min_eq_left (show t - b ≤ b by linarith), max_eq_left (show t / 2 - b ≤ 0 by linarith)]
        ring
  · -- the rest block `R_ij` is maximal
    have hM : max (t - a - b) (max a b) = t - a - b := max_eq_left hcm
    have hac : a ≤ t - a - b := (le_max_left a b).trans hcm
    have hbc : b ≤ t - a - b := (le_max_right a b).trans hcm
    have e1 : min (t - a) (min (t - b) (a + b)) = a + b := by
      rw [min_eq_right (show a + b ≤ t - b by linarith), min_eq_right (show a + b ≤ t - a by linarith)]
    have e3 : min (t - a) a = a := min_eq_right (by linarith)
    have e4 : min (t - b) b = b := min_eq_right (by linarith)
    rw [hM, e1, e3, e4]
    rcases le_total (t - a - b) (a + b) with hd | hd
    · rw [min_eq_right hd, max_eq_right (show (0 : ℝ) ≤ t / 2 - (t - a - b) by linarith)]
      ring
    · rw [min_eq_left hd, max_eq_left (show t / 2 - (t - a - b) ≤ 0 by linarith)]
      ring

lemma s2b_single (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (i : Fin q) :
    s2b x L {i} = Lam L (two {i}) + x i - 2 * psi1 x i := by
  unfold s2b
  rw [M_two, xs_single, min_two_a]
  unfold psi1 half
  ring

lemma s2b_single' (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (i : Fin q) :
    s2b x L {i} = Lam L (two {i}) + min (x i) (tot x - x i) := by
  unfold s2b
  rw [M_two, xs_single, min_comm]

lemma s2b_r (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (r : Fin q) :
    s2b x L {r} = Lam L (two {r}) + (tot x - x r) - 2 * max 0 (half x - x r) := by
  unfold s2b
  rw [M_two, xs_single, min_two_b]
  unfold half
  ring

lemma s2b_pair (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) {i j : Fin q} (hij : i ≠ j) :
    s2b x L {i, j} = Lam L (two {i, j}) + (x i + x j) - 2 * psi2 x i j := by
  unfold s2b
  rw [M_two, xs_pair x hij, min_two_a]
  unfold psi2 half
  ring

/-- **O3 (3-way data).** `D̂({R_ij, P_i, P_j}) = δ_ij` exactly (the Λ part cancels). -/
theorem Dhat_block (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (L : Fin q → Fin q → ℝ) {i j : Fin q}
    (hij : i ≠ j) :
    s3b x L i j - (1 / 2 : ℝ) * (s2b x L (Rest i j) + s2b x L {i} + s2b x L {j}) = delta x i j := by
  have h3 := Lam_three L hij
  have hl := leg3 (x i) (x j) (tot x) (hx i) (hx j) (pair_le_tot x hx hij)
  unfold s3b s2b
  rw [M_three x L hij, M_two, M_two, M_two, xs_R x hij, xs_single, xs_single]
  unfold delta half
  linarith

lemma Dsum_eq (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (L : Fin q → Fin q → ℝ) (r : Fin q) :
    ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j),
        (s3b x L i j - (1 / 2 : ℝ) * (s2b x L (Rest i j) + s2b x L {i} + s2b x L {j}))
      = pairSum (U r) (delta x) := by
  rw [pairSum_eq_lt _ _ (delta_symm x)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  exact Dhat_block x hx L (ne_of_lt (mem_filter.1 hj).2)

/-- **O3 (closed form = pure star).** On model data, `Ψ_r = EI021.Psi x r`. -/
theorem PsiData_eq (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (L : Fin q → Fin q → ℝ) (r : Fin q) :
    PsiData (s2b x L) (s3b x L) r = Psi x r := by
  have hsym : ∀ i j, s2b x L {i, j} = s2b x L {j, i} := fun i j => by rw [pair_comm]
  have e1 : ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j), s2b x L {i, j}
      = pairSum (U r) (fun i j => s2b x L {i, j}) :=
    (pairSum_eq_lt _ _ hsym).symm
  have e3 : pairSum (U r) (fun i j => s2b x L {i, j})
      = pairSum (U r) (fun i j => Lam L (two {i, j}) + (x i + x j) - 2 * psi2 x i j) :=
    pairSum_congr _ fun i _ j _ hij => s2b_pair x L hij
  have e4 : ∑ i ∈ U r, s2b x L {i}
      = ∑ i ∈ U r, Lam L (two {i}) + ∑ i ∈ U r, x i - 2 * ∑ i ∈ U r, psi1 x i := by
    rw [sum_congr rfl fun i _ => s2b_single x L i, sum_sub_distrib, sum_add_distrib, mul_sum]
  have e6 : ∑ i ∈ U r, x i = tot x - x r := sum_erase_eq_sub (mem_univ r)
  have hc := Lam_cancel L r
  unfold PsiData Psi
  rw [e1, Dsum_eq x hx L r, e3, pairSum_lin, e4, s2b_r, e6, card_U]
  linear_combination (-1 / 2 : ℝ) * hc

/-! ## O4: final theorem -/

/-- Copy of `EI021Decomp.decomp` (Lemma 1, leg part). -/
theorem decomp {k : ℕ} (y : Fin k → ℝ) (hy : ∀ i, 0 ≤ y i) (a : Fin k) (ha : ∀ i, y i ≤ y a) :
    (∑ i, y i) - y a
      = (1 / 2 : ℝ) * ∑ j, min (y j) ((∑ i, y i) - y j) + max 0 ((∑ i, y i) / 2 - y a) := by
  set tot := ∑ i, y i with htot
  have hpair : ∀ j, j ≠ a → y j + y a ≤ tot := by
    intro j hja
    have := sum_le_sum_of_subset_of_nonneg (f := y) (subset_univ ({j, a} : Finset (Fin k)))
      (fun l _ _ => hy l)
    rwa [sum_pair hja] at this
  have hrest : ∑ j ∈ univ.erase a, min (y j) (tot - y j) = tot - y a := by
    rw [sum_congr rfl fun j hj => min_eq_left (by linarith [hpair j (ne_of_mem_erase hj), ha j]),
      sum_erase_eq_sub (mem_univ a)]
  rw [← add_sum_erase _ _ (mem_univ a), hrest]
  rcases le_total (2 * y a) tot with hnd | hdom
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring

lemma M_id [NeZero q] (x : Fin q → ℝ) (L : Fin q → Fin q → ℝ) (a : Fin q) (ha : ∀ c, x c ≤ x a) :
    M x L id = Lam L id + tot x - x a := by
  have hcut : ∀ c, cutAt x L id c = Lam L id + tot x - x c := by
    intro c
    unfold cutAt
    have e : ∑ t, x t * neI (id t) c = ∑ t, x t * neI t c := rfl
    rw [e, sum_mul_neI]
    unfold tot
    ring
  unfold M
  apply le_antisymm
  · exact (inf'_le _ (mem_univ a)).trans (hcut a).le
  · exact le_inf' _ _ fun c _ => by rw [hcut c]; linarith [ha c]

/-- Block-level EI-021 (finest partition of the merged model). -/
theorem block_main [NeZero q] (x : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i) (L : Fin q → Fin q → ℝ) :
    M x L id = (1 / 2 : ℝ) * ∑ j, s2b x L {j}
      + univ.inf' ⟨0, mem_univ _⟩ (PsiData (s2b x L) (s3b x L)) := by
  obtain ⟨a, -, ha⟩ := exists_max_image (univ : Finset (Fin q)) x ⟨0, mem_univ _⟩
  have ha' : ∀ i, x i ≤ x a := fun i => ha i (mem_univ i)
  have hP : PsiData (s2b x L) (s3b x L) = Psi x := funext (PsiData_eq x hx L)
  have hm := main x hx a ha'
  have hinf : univ.inf' ⟨0, mem_univ _⟩ (Psi x) = max 0 (half x - x a) :=
    le_antisymm ((inf'_le _ (mem_univ a)).trans hm.2.le) (le_inf' _ _ fun r _ => hm.1 r)
  have hS : ∑ j, s2b x L {j} = 2 * Lam L id + ∑ j, min (x j) (tot x - x j) := by
    rw [sum_congr rfl fun j _ => s2b_single' x L j, sum_add_distrib, Lam_sum_single]
  have hdec : tot x - x a = (1 / 2 : ℝ) * ∑ j, min (x j) (tot x - x j) + max 0 (tot x / 2 - x a) :=
    decomp x hx a ha'
  rw [hP, hinf, hS, M_id x L a ha']
  unfold half
  linarith

lemma S2_eq [NeZero q] (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q) :
    S2 s lam f = s2b (bx s f) (bL lam f) :=
  funext fun Y => M_comp s lam f (two Y)

lemma S3_eq [NeZero q] (s : Fin T → ℝ) (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin q) :
    S3 s lam f = s3b (bx s f) (bL lam f) :=
  funext fun i => funext fun j => M_comp s lam f (three i j)

lemma PsiData_model [NeZero q] (s : Fin T → ℝ) (hs : ∀ t, 0 ≤ s t) (lam : Fin T → Fin T → ℝ)
    (f : Fin T → Fin q) (r : Fin q) :
    PsiData (S2 s lam f) (S3 s lam f) r = Psi (bx s f) r := by
  rw [S2_eq, S3_eq]
  exact PsiData_eq _ (bx_nonneg s hs f) _ r

/-- **EI-021 (O4), one-interior-vertex models.** For every model (`s ≥ 0`, arbitrary weights `lam`) and
every labelling `f : Fin T → Fin q` (`q ≥ 1`):
`M(f) = ½ Σ_j S(P_j) + min_r Ψ_r`, with `Ψ_r` the closed form in 2- and 3-way data. -/
theorem EI021_model [NeZero q] (s : Fin T → ℝ) (hs : ∀ t, 0 ≤ s t) (lam : Fin T → Fin T → ℝ)
    (f : Fin T → Fin q) :
    M s lam f = (1 / 2 : ℝ) * ∑ j, S2 s lam f {j}
      + univ.inf' ⟨0, mem_univ _⟩ (PsiData (S2 s lam f) (S3 s lam f)) := by
  have h1 : M s lam f = M (bx s f) (bL lam f) id := M_comp s lam f id
  rw [h1, S2_eq, S3_eq]
  exact block_main _ (bx_nonneg s hs f) _

lemma PsiData_congr3 (S2 : Finset (Fin q) → ℝ) (S3 S3' : Fin q → Fin q → ℝ)
    (h : ∀ i j, i < j → S3 i j = S3' i j) (r : Fin q) : PsiData S2 S3 r = PsiData S2 S3' r := by
  unfold PsiData
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  rw [h i j (mem_filter.1 hj).2]

/-- **Corollary ({2,3}-completeness).** Two one-vertex models whose bipartite data agree on all unions of
blocks and whose pair-isolating 3-way data agree have the same multiway cut `M(f)`. -/
theorem EI021_completeness [NeZero q] {T₁ T₂ : ℕ}
    (s : Fin T₁ → ℝ) (hs : ∀ t, 0 ≤ s t) (lam : Fin T₁ → Fin T₁ → ℝ) (f : Fin T₁ → Fin q)
    (s' : Fin T₂ → ℝ) (hs' : ∀ t, 0 ≤ s' t) (lam' : Fin T₂ → Fin T₂ → ℝ) (f' : Fin T₂ → Fin q)
    (h2 : ∀ Y, S2 s lam f Y = S2 s' lam' f' Y)
    (h3 : ∀ i j, i < j → S3 s lam f i j = S3 s' lam' f' i j) :
    M s lam f = M s' lam' f' := by
  rw [EI021_model s hs lam f, EI021_model s' hs' lam' f']
  have e2 : S2 s lam f = S2 s' lam' f' := funext h2
  have e3 : PsiData (S2 s' lam' f') (S3 s lam f) = PsiData (S2 s' lam' f') (S3 s' lam' f') :=
    funext (PsiData_congr3 _ _ _ h3)
  rw [e2, e3]

/-! ## Negative controls -/

/-- Mutilation 1: the `D̂` pair term dropped. -/
noncomputable def PsiNoD (S2 : Finset (Fin q) → ℝ) (r : Fin q) : ℝ :=
  -(1 / 2 : ℝ) * (S2 {r} - ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j), S2 {i, j}
      + ((q : ℝ) - 3) * ∑ i ∈ U r, S2 {i})

/-- Mutilation 2: coefficient `(q − 2)` instead of `(q − 3)`. -/
noncomputable def PsiQ2 (S2 : Finset (Fin q) → ℝ) (S3 : Fin q → Fin q → ℝ) (r : Fin q) : ℝ :=
  -(1 / 2 : ℝ) * (S2 {r} - ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j), S2 {i, j}
      + ((q : ℝ) - 2) * ∑ i ∈ U r, S2 {i})
  + ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j),
      (S3 i j - (1 / 2 : ℝ) * (S2 (Rest i j) + S2 {i} + S2 {j}))

/-- Generic refutation: if a candidate `V` undercuts `Ψ` at a maximal block, the formula with `V` fails. -/
theorem fails_if_lt [NeZero q] (s : Fin T → ℝ) (hs : ∀ t, 0 ≤ s t) (lam : Fin T → Fin T → ℝ)
    (f : Fin T → Fin q) (V : Fin q → ℝ) (a : Fin q) (ha : ∀ i, bx s f i ≤ bx s f a)
    (hV : V a < Psi (bx s f) a) :
    M s lam f ≠ (1 / 2 : ℝ) * ∑ j, S2 s lam f {j} + univ.inf' ⟨0, mem_univ _⟩ V := by
  intro h
  rw [EI021_model s hs lam f] at h
  have hP : PsiData (S2 s lam f) (S3 s lam f) = Psi (bx s f) := funext (PsiData_model s hs lam f)
  rw [hP] at h
  have hm := main (bx s f) (bx_nonneg s hs f) a ha
  have hge : Psi (bx s f) a ≤ univ.inf' ⟨0, mem_univ _⟩ (Psi (bx s f)) :=
    le_inf' _ _ fun r _ => by rw [hm.2]; exact hm.1 r
  have hle : univ.inf' ⟨0, mem_univ _⟩ V ≤ V a := inf'_le _ (mem_univ a)
  linarith

/-- Evaluation helper (verbatim from `EI021Controls.lean`). -/
lemma pairSum_U (r : Fin q) (f : Fin q → Fin q → ℝ) :
    pairSum (U r) f = (1 / 2 : ℝ) * ((∑ i, ∑ j, f i j - ∑ j, f r j) - ∑ i, f i r
      + f r r - (∑ i, f i i - f r r)) := by
  unfold pairSum
  congr 1
  rw [sum_congr rfl fun i hi => sum_erase_eq_sub (f := f i) hi]
  simp only [sum_sub_distrib, sum_erase_eq_sub, mem_univ]
  ring

lemma sum_U (r : Fin q) (g : Fin q → ℝ) : ∑ i ∈ U r, g i = ∑ i, g i - g r :=
  sum_erase_eq_sub (mem_univ r)

def s1 : Fin 4 → ℝ := ![1, 1, 1, 0]
def lam0 : Fin 4 → Fin 4 → ℝ := fun _ _ => 0

lemma bx_s1 : bx s1 (id : Fin 4 → Fin 4) = s1 := by
  funext c
  simp [bx, Finset.filter_eq']

lemma s1_nonneg : ∀ t, 0 ≤ s1 t := by
  intro t; fin_cases t <;> simp [s1]

lemma s1_max : ∀ i, bx s1 (id : Fin 4 → Fin 4) i ≤ bx s1 id 0 := by
  rw [bx_s1]; intro i; fin_cases i <;> simp [s1]

lemma Lam_lam0 {m' : ℕ} (G : Fin 4 → Fin m') : Lam (bL lam0 (id : Fin 4 → Fin 4)) G = 0 := by
  unfold Lam Phi bL lam0
  simp

lemma PsiData_split (S2 : Finset (Fin q) → ℝ) (S3 : Fin q → Fin q → ℝ) (r : Fin q) :
    PsiData S2 S3 r = PsiNoD S2 r + ∑ i ∈ U r, ∑ j ∈ (U r).filter (fun j => i < j),
      (S3 i j - (1 / 2 : ℝ) * (S2 (Rest i j) + S2 {i} + S2 {j})) := by
  unfold PsiData PsiNoD
  ring

lemma PsiQ2_split (S2 : Finset (Fin q) → ℝ) (S3 : Fin q → Fin q → ℝ) (r : Fin q) :
    PsiQ2 S2 S3 r = PsiData S2 S3 r - (1 / 2 : ℝ) * ∑ i ∈ U r, S2 {i} := by
  unfold PsiQ2 PsiData
  ring

lemma delta_s1 : pairSum (U (0 : Fin 4)) (delta s1) = 1 / 2 := by
  simp only [pairSum_U, delta, half, tot, Fin.sum_univ_four, s1]
  norm_num [max_def]

/-- **Control C1.** Dropping the `D̂` term makes the formula false (`T = q = 4`, `s = (1,1,1,0)`, `λ = 0`). -/
theorem C1_no_Dhat :
    M s1 lam0 (id : Fin 4 → Fin 4) ≠ (1 / 2 : ℝ) * ∑ j, S2 s1 lam0 id {j}
      + univ.inf' ⟨0, mem_univ _⟩ (PsiNoD (S2 s1 lam0 id)) := by
  apply fails_if_lt s1 s1_nonneg lam0 id _ 0 s1_max
  have h := PsiData_split (S2 s1 lam0 id) (S3 s1 lam0 id) 0
  rw [PsiData_model s1 s1_nonneg lam0 id 0, S2_eq, S3_eq,
    Dsum_eq _ (bx_nonneg s1 s1_nonneg id) _ 0, ← S2_eq, bx_s1, delta_s1] at h
  rw [bx_s1]
  linarith

/-- **Control C2.** Coefficient `(q − 2)` instead of `(q − 3)` makes the formula false (same model). -/
theorem C2_coeff_q2 :
    M s1 lam0 (id : Fin 4 → Fin 4) ≠ (1 / 2 : ℝ) * ∑ j, S2 s1 lam0 id {j}
      + univ.inf' ⟨0, mem_univ _⟩ (PsiQ2 (S2 s1 lam0 id) (S3 s1 lam0 id)) := by
  apply fails_if_lt s1 s1_nonneg lam0 id _ 0 s1_max
  have hsum : ∑ i ∈ U (0 : Fin 4), S2 s1 lam0 id {i} = 2 := by
    rw [S2_eq, sum_congr rfl fun i _ => s2b_single' _ _ i]
    simp only [Lam_lam0, zero_add, bx_s1]
    rw [sum_U]
    simp only [Fin.sum_univ_four, tot, s1]
    norm_num [min_def]
  rw [PsiQ2_split, PsiData_model s1 s1_nonneg lam0 id 0, hsum]
  linarith

end EI021Model

end Emergence.Reconstruction
