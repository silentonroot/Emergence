module

public import Emergence.Reconstruction.SubmodularCrossing
public import Emergence.FractionalContraction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bipolar Min–Max Cut Lattice, Signed-Ideal Birkhoff–PQ–Stiemke Non-Uniqueness, and Complementary-Slackness Freezing

Machine-checked Lean 4 formalization of Captain Wave `CW-20261209-P28` Ranks 3 & 4:

1. **Bipolar Min–Max Cut Lattice & Sound Propagation Laws (`RTGraph`):**
   - `rt_cut_submod_eq` / `rt_cut_submod`: Exact submodularity defect for `RTGraph` cuts equals
     twice the weight of edges crossing between `(A, U) \ (B, V)` and `(B, V) \ (A, U)`.
   - `minCutInf` (`U_A⁻`) & `minCutSup` (`U_A⁺`): Unique minimal and maximal minimum cuts of
     any boundary region `A`, bracketing every min-cut `U_A⁻ ⊆ U ⊆ U_A⁺` (`minCut_mem_interval`).
   - `bipolar_r1_monotone`: `A ⊆ B → U_A⁻ ⊆ U_B⁻ ∧ U_A⁺ ⊆ U_B⁺`.
   - `bipolar_compl_swap`: `U_{Aᶜ}⁻ = (U_A⁺)ᶜ ∧ U_{Aᶜ}⁺ = (U_A⁻)ᶜ`.
   - `bipolar_strong_disjoint`: `Disjoint A B → Disjoint U_A⁻ U_B⁺`.
   - `bipolar_r3_submod_sat`: Saturated submodularity `S(A) + S(B) = S(A ∪ B) + S(A ∩ B)` forces
     `U_A⁻ ∪ U_B⁻ = U_{A ∪ B}⁻`, `U_A⁺ ∩ U_B⁺ = U_{A ∩ B}⁺`, closure of min-cuts under `∪`/`∩`,
     and `e.weight = 0` on every crossing edge.

2. **Explicit Tie-Soundness Counterexamples (Preserving Adversarial Safeguards):**
   - `counterexample_w3111_refutes_naive_meet_and_compl`: Explicit 4-edge star `w = (3, 1, 1, 1)`
     where submodularity is saturated on `X = {0, 1}, Y = {0, 2}`, refuting BOTH naive
     `min-meet` (`U_X⁻ ∩ U_Y⁻ ≠ U_{X ∩ Y}⁻`) and naive `min-compl` (`U_{Aᶜ}⁻ ≠ (U_A⁻)ᶜ`).
   - `counterexample_purifier_tie_refutes_pure_sigma_minus`: Explicit 3-edge star
     `w(A)=1, w(B)=2, w(O)=1` refuting pure `σ⁻` on tied purifier-side cuts while confirming
     that the repaired signed-ideal purifier selector `(U_A⁻)ᶜ = U_{Aᶜ}⁺` remains a valid min-cut.

3. **Bipolar–PQ Complementary-Slackness Freezing Theorem (`RealCert` & `Counts.Cert`):**
   - Works for **arbitrary** real contraction maps `Fractional.RealCert` AND integer maps
     `Counts.Cert` on **arbitrary** (possibly tied!) tight RT graphs achieving equality in an HEI:
     - `bipolar_pq_real_level_cut_min`: Every threshold cut `{v | θ < C.value (φ v) j}`
       (`0 ≤ θ < β j`) is an EXACT minimum cut of `R j`.
     - `bipolar_pq_freeze_minCutInf`: `v ∈ U_{R_j}⁻ → C.value (φ v) j = β j`.
     - `bipolar_pq_freeze_outside_minCutSup`: `v ∉ U_{R_j}⁺ → C.value (φ v) j = 0`.
     - `bipolar_pq_freeze_pq_block`: PQ-equivalent bulk vertices attain identical contraction values.
     - `bipolar_pq_freeze_poset_mono`: Birkhoff implication poset forces monotone contraction values.
     - `bipolar_pq_freeze_counts_cert`: Direct specialization to `Counts.Cert` at any scale `k > 0`.

4. **Signed-Ideal Birkhoff–PQ–Stiemke Non-Uniqueness Theorem (`bipolar_pq_stiemke_nonunique`):**
   - Extends rank-deficit non-uniqueness (`SubmodularCrossing`) to **tied** realizations over `ℝ`
     on `EI065Cert.Realizes n r w₀`:
     - `r5_forced_cut_modularity_on_supp`: Any symmetric perturbation supported on `supp(w₀)` is
       automatically modular across every submodularly-saturated tight cut pair.
     - `bipolar_pq_stiemke_nonunique`: Under the explicit non-degeneracy hypothesis
       `B_cuts.length < P_pos.length` (`d_I^(P) ≥ 1`), where `B_cuts` spans the incidence rows of
       all min-cuts (e.g., Birkhoff PQ-poset basis cuts), linear-algebra rank-nullity yields a
       1-parameter continuous family of distinct realizations of `r` preserving ALL min-cut ties!
     - `bipolar_pq_stiemke_requires_rank_deficit`: Explicit rigid `d = 0` graph proving
       non-degeneracy `d_I^(P) ≥ 1` is strictly necessary.

**Scope Boundary:** `bipolar_pq_stiemke_nonunique` explicitly requires the non-degeneracy rank
deficit `B_cuts.length < P_pos.length` (`d_I^(P) ≥ 1`) and does NOT assert universal
non-uniqueness on rigid `d = 0` strata. -/

@[expose] public section
namespace Emergence.Reconstruction.BipolarPQStiemke

open Finset
open scoped BigOperators

/-! ## Section 1 · Bipolar Min–Max Cut Lattice & Sound Propagation Laws on `RTGraph` -/

section BipolarLattice

variable {p t b : Nat}

/-- `U` is a minimum bulk cut for boundary region `A` in `g`. -/
def IsMinCut (g : RTGraph p t b) (A : Finset (Fin p)) (U : Finset (Fin b)) : Prop :=
  g.cutWeight A U = g.entropy A

/-- Finite nonempty set of all minimum bulk cuts for boundary region `A`. -/
noncomputable def minCuts (g : RTGraph p t b) (A : Finset (Fin p)) : Finset (Finset (Fin b)) := by
  classical
  exact Finset.univ.filter fun U => g.cutWeight A U = g.entropy A

theorem minCuts_nonempty (g : RTGraph p t b) (A : Finset (Fin p)) :
    (minCuts g A).Nonempty := by
  classical
  obtain ⟨U, hU⟩ := g.exists_min_cut A
  exact ⟨U, by simp [minCuts, hU]⟩

private lemma side_union (g : RTGraph p t b) (A B : Finset (Fin p))
    (U V : Finset (Fin b)) (v : Vertex t b) :
    g.side (A ∪ B) (U ∪ V) v = (g.side A U v || g.side B V v) := by
  cases v <;> simp [Graph.side]

private lemma side_inter (g : RTGraph p t b) (A B : Finset (Fin p))
    (U V : Finset (Fin b)) (v : Vertex t b) :
    g.side (A ∩ B) (U ∩ V) v = (g.side A U v && g.side B V v) := by
  cases v <;> simp [Graph.side]

private lemma edge_submod_real (a1 a2 b1 b2 : Bool) (w : ℝ) :
    ((if a1 = a2 then (0 : ℝ) else w) + (if b1 = b2 then 0 else w)) -
    ((if (a1 || b1) = (a2 || b2) then 0 else w) + (if (a1 && b1) = (a2 && b2) then 0 else w)) =
    if (a1 && !b1 && !a2 && b2) || (!a1 && b1 && a2 && !b2) then 2 * w else 0 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp <;> ring

/-- Exact submodularity defect identity for `RTGraph.cutWeight` over `ℝ`. -/
theorem rt_cut_submod_eq (g : RTGraph p t b) (A B : Finset (Fin p))
    (U V : Finset (Fin b)) :
    ((g.cutWeight A U : ℝ) + (g.cutWeight B V : ℝ)) -
      ((g.cutWeight (A ∪ B) (U ∪ V) : ℝ) + (g.cutWeight (A ∩ B) (U ∩ V) : ℝ)) =
    (g.edges.map fun e =>
      if (g.side A U e.left && !g.side B V e.left && !g.side A U e.right && g.side B V e.right) ||
         (!g.side A U e.left && g.side B V e.left && g.side A U e.right && !g.side B V e.right)
      then (2 : ℝ) * (e.weight : ℝ) else 0).sum := by
  unfold Graph.cutWeight
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, NNReal.coe_add, side_union, side_inter]
    simp only [side_union, side_inter] at ih
    cases g.side A U e.left <;> cases g.side A U e.right <;>
      cases g.side B V e.left <;> cases g.side B V e.right <;>
      simp only [Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false,
        Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte, NNReal.coe_zero] <;> linarith

/-- Submodularity inequality for `RTGraph.cutWeight`. -/
theorem rt_cut_submod (g : RTGraph p t b) (A B : Finset (Fin p))
    (U V : Finset (Fin b)) :
    g.cutWeight (A ∪ B) (U ∪ V) + g.cutWeight (A ∩ B) (U ∩ V) ≤
      g.cutWeight A U + g.cutWeight B V := by
  have heq := rt_cut_submod_eq g A B U V
  have hnn : (0 : ℝ) ≤ (g.edges.map fun e =>
      if (g.side A U e.left && !g.side B V e.left && !g.side A U e.right && g.side B V e.right) ||
         (!g.side A U e.left && g.side B V e.left && g.side A U e.right && !g.side B V e.right)
      then (2 : ℝ) * (e.weight : ℝ) else 0).sum := by
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, _, rfl⟩ := hx
    split_ifs
    · positivity
    · exact le_rfl
  exact_mod_cast (show ((g.cutWeight (A ∪ B) (U ∪ V) : ℝ) + (g.cutWeight (A ∩ B) (U ∩ V) : ℝ)) ≤
    (g.cutWeight A U : ℝ) + (g.cutWeight B V : ℝ) by linarith)

/-- Minimum cuts of a fixed boundary region `A` are closed under `∪` and `∩`. -/
theorem minCut_union_inter {g : RTGraph p t b} {A : Finset (Fin p)} {U V : Finset (Fin b)}
    (hU : IsMinCut g A U) (hV : IsMinCut g A V) :
    IsMinCut g A (U ∪ V) ∧ IsMinCut g A (U ∩ V) := by
  have hsub := rt_cut_submod g A A U V
  simp only [Finset.union_idempotent, Finset.inter_self] at hsub
  have h1 := g.entropy_le_cut A (U ∪ V)
  have h2 := g.entropy_le_cut A (U ∩ V)
  unfold IsMinCut at hU hV ⊢
  rw [hU, hV] at hsub
  have hR1 : (g.entropy A : ℝ) ≤ g.cutWeight A (U ∪ V) := NNReal.coe_le_coe.mpr h1
  have hR2 : (g.entropy A : ℝ) ≤ g.cutWeight A (U ∩ V) := NNReal.coe_le_coe.mpr h2
  have hRs : (g.cutWeight A (U ∪ V) : ℝ) + g.cutWeight A (U ∩ V) ≤
      (g.entropy A : ℝ) + g.entropy A := by exact_mod_cast hsub
  exact ⟨NNReal.coe_injective (by linarith), NNReal.coe_injective (by linarith)⟩

/-- Unique minimal minimum cut `U_A⁻` for boundary region `A`. -/
noncomputable def minCutInf (g : RTGraph p t b) (A : Finset (Fin p)) : Finset (Fin b) :=
  (minCuts g A).inf' (minCuts_nonempty g A) id

/-- Unique maximal minimum cut `U_A⁺` for boundary region `A`. -/
noncomputable def minCutSup (g : RTGraph p t b) (A : Finset (Fin p)) : Finset (Fin b) :=
  (minCuts g A).sup' (minCuts_nonempty g A) id

theorem minCutInf_isMinCut (g : RTGraph p t b) (A : Finset (Fin p)) :
    IsMinCut g A (minCutInf g A) := by
  classical
  unfold minCutInf
  have hmem : ∀ s : Finset (Finset (Fin b)), (hs : s.Nonempty) →
      (∀ U ∈ s, IsMinCut g A U) → IsMinCut g A (s.inf' hs id) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert U s hU ih =>
      intro _ hall
      by_cases hs : s.Nonempty
      · rw [Finset.inf'_insert hs]
        exact (minCut_union_inter (hall U (Finset.mem_insert_self U s))
          (ih hs fun V hV => hall V (Finset.mem_insert_of_mem hV))).2
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_eq
        simpa using hall U (Finset.mem_insert_self U ∅)
  refine hmem (minCuts g A) (minCuts_nonempty g A) fun U hU => ?_
  simpa [minCuts, IsMinCut] using hU

theorem minCutSup_isMinCut (g : RTGraph p t b) (A : Finset (Fin p)) :
    IsMinCut g A (minCutSup g A) := by
  classical
  unfold minCutSup
  have hmem : ∀ s : Finset (Finset (Fin b)), (hs : s.Nonempty) →
      (∀ U ∈ s, IsMinCut g A U) → IsMinCut g A (s.sup' hs id) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert U s hU ih =>
      intro _ hall
      by_cases hs : s.Nonempty
      · rw [Finset.sup'_insert hs]
        exact (minCut_union_inter (hall U (Finset.mem_insert_self U s))
          (ih hs fun V hV => hall V (Finset.mem_insert_of_mem hV))).1
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_eq
        simpa using hall U (Finset.mem_insert_self U ∅)
  refine hmem (minCuts g A) (minCuts_nonempty g A) fun U hU => ?_
  simpa [minCuts, IsMinCut] using hU

/-- **Bipolar Bracketing Law:** Every minimum cut `U` of `A` lies in `[U_A⁻, U_A⁺]`. -/
theorem minCut_mem_interval {g : RTGraph p t b} {A : Finset (Fin p)} {U : Finset (Fin b)}
    (hU : IsMinCut g A U) :
    minCutInf g A ⊆ U ∧ U ⊆ minCutSup g A := by
  classical
  have hmem : U ∈ minCuts g A := by simp [minCuts, IsMinCut] at hU ⊢; exact hU
  exact ⟨Finset.inf'_le id hmem, Finset.le_sup' id hmem⟩

/-- **Bipolar Rule `R1` (Monotonicity):** `A ⊆ B → U_A⁻ ⊆ U_B⁻ ∧ U_A⁺ ⊆ U_B⁺`. -/
theorem bipolar_r1_monotone (g : RTGraph p t b) {A B : Finset (Fin p)} (hAB : A ⊆ B) :
    minCutInf g A ⊆ minCutInf g B ∧ minCutSup g A ⊆ minCutSup g B := by
  have hun : A ∪ B = B := Finset.union_eq_right.mpr hAB
  have hin : A ∩ B = A := Finset.inter_eq_left.mpr hAB
  constructor
  · have hsub := rt_cut_submod g A B (minCutInf g A) (minCutInf g B)
    rw [hun, hin, minCutInf_isMinCut g A, minCutInf_isMinCut g B] at hsub
    have h1 := g.entropy_le_cut B (minCutInf g A ∪ minCutInf g B)
    have h2 := g.entropy_le_cut A (minCutInf g A ∩ minCutInf g B)
    have hA_min : IsMinCut g A (minCutInf g A ∩ minCutInf g B) := by
      unfold IsMinCut
      have hR1 : (g.entropy B : ℝ) ≤ g.cutWeight B (minCutInf g A ∪ minCutInf g B) := NNReal.coe_le_coe.mpr h1
      have hR2 : (g.entropy A : ℝ) ≤ g.cutWeight A (minCutInf g A ∩ minCutInf g B) := NNReal.coe_le_coe.mpr h2
      have hRs : (g.cutWeight B (minCutInf g A ∪ minCutInf g B) : ℝ) +
          g.cutWeight A (minCutInf g A ∩ minCutInf g B) ≤ (g.entropy A : ℝ) + g.entropy B := by
        exact_mod_cast hsub
      exact NNReal.coe_injective (by linarith)
    exact (minCut_mem_interval hA_min).1.trans Finset.inter_subset_right
  · have hsub := rt_cut_submod g A B (minCutSup g A) (minCutSup g B)
    rw [hun, hin, minCutSup_isMinCut g A, minCutSup_isMinCut g B] at hsub
    have h1 := g.entropy_le_cut B (minCutSup g A ∪ minCutSup g B)
    have h2 := g.entropy_le_cut A (minCutSup g A ∩ minCutSup g B)
    have hB_min : IsMinCut g B (minCutSup g A ∪ minCutSup g B) := by
      unfold IsMinCut
      have hR1 : (g.entropy B : ℝ) ≤ g.cutWeight B (minCutSup g A ∪ minCutSup g B) := NNReal.coe_le_coe.mpr h1
      have hR2 : (g.entropy A : ℝ) ≤ g.cutWeight A (minCutSup g A ∩ minCutSup g B) := NNReal.coe_le_coe.mpr h2
      have hRs : (g.cutWeight B (minCutSup g A ∪ minCutSup g B) : ℝ) +
          g.cutWeight A (minCutSup g A ∩ minCutSup g B) ≤ (g.entropy A : ℝ) + g.entropy B := by
        exact_mod_cast hsub
      exact NNReal.coe_injective (by linarith)
    exact Finset.subset_union_left.trans (minCut_mem_interval hB_min).2

/-- **Bipolar Complement Swap:** `U_{Aᶜ}⁻ = (U_A⁺)ᶜ` and `U_{Aᶜ}⁺ = (U_A⁻)ᶜ`. -/
theorem bipolar_compl_swap (g : RTGraph p t b) (A : Finset (Fin p)) :
    minCutInf g Aᶜ = (minCutSup g A)ᶜ ∧ minCutSup g Aᶜ = (minCutInf g A)ᶜ := by
  have hcompl_min : ∀ S : Finset (Fin p), ∀ U : Finset (Fin b),
      IsMinCut g S U → IsMinCut g Sᶜ Uᶜ := by
    intro S U hU
    unfold IsMinCut at hU ⊢
    rw [g.cutWeight_compl, g.entropy_compl, hU]
  constructor
  · apply Finset.Subset.antisymm
    · exact (minCut_mem_interval (hcompl_min A (minCutSup g A) (minCutSup_isMinCut g A))).1
    · have h1 := (minCut_mem_interval (by simpa using hcompl_min Aᶜ (minCutInf g Aᶜ) (minCutInf_isMinCut g Aᶜ))).2
      simpa using Finset.compl_subset_compl.mpr h1
  · apply Finset.Subset.antisymm
    · have h1 := (minCut_mem_interval (by simpa using hcompl_min Aᶜ (minCutSup g Aᶜ) (minCutSup_isMinCut g Aᶜ))).1
      simpa using Finset.compl_subset_compl.mpr h1
    · exact (minCut_mem_interval (hcompl_min A (minCutInf g A) (minCutInf_isMinCut g A))).2

/-- **Bipolar Strong Disjointness (`U_A⁻ ∩ U_B⁺ = ∅`):** -/
theorem bipolar_strong_disjoint (g : RTGraph p t b) {A B : Finset (Fin p)}
    (hdisj : Disjoint A B) :
    Disjoint (minCutInf g A) (minCutSup g B) := by
  have hsub : A ⊆ Bᶜ := Finset.subset_compl_iff_disjoint_right.mpr hdisj
  have hmono := (bipolar_r1_monotone g hsub).1
  rw [(bipolar_compl_swap g B).1] at hmono
  exact Finset.subset_compl_iff_disjoint_right.mp hmono

/-- **Bipolar Rule `R3` & `R5` under Saturated Submodularity:**
Whenever `g.entropy A + g.entropy B = g.entropy (A ∪ B) + g.entropy (A ∩ B)`:
1. `minCutInf g A ∪ minCutInf g B = minCutInf g (A ∪ B)` (exact minimal join);
2. `minCutSup g A ∩ minCutSup g B = minCutSup g (A ∩ B)` (exact maximal meet);
3. For ANY min-cuts `U` of `A` and `V` of `B`: `U ∪ V` is a min-cut of `A ∪ B`, `U ∩ V` is a
   min-cut of `A ∩ B`, and every crossing edge `e ∈ g.edges` has `e.weight = 0`! -/
theorem bipolar_r3_submod_sat (g : RTGraph p t b) {A B : Finset (Fin p)}
    (hsat : g.entropy A + g.entropy B = g.entropy (A ∪ B) + g.entropy (A ∩ B)) :
    (minCutInf g A ∪ minCutInf g B = minCutInf g (A ∪ B)) ∧
    (minCutSup g A ∩ minCutSup g B = minCutSup g (A ∩ B)) ∧
    (∀ U V : Finset (Fin b), IsMinCut g A U → IsMinCut g B V →
      IsMinCut g (A ∪ B) (U ∪ V) ∧ IsMinCut g (A ∩ B) (U ∩ V) ∧
      ∀ e ∈ g.edges,
        ((g.side A U e.left && !g.side B V e.left && !g.side A U e.right && g.side B V e.right) ||
         (!g.side A U e.left && g.side B V e.left && g.side A U e.right && !g.side B V e.right)) = true →
        e.weight = 0) := by
  have hpair : ∀ U V : Finset (Fin b), IsMinCut g A U → IsMinCut g B V →
      IsMinCut g (A ∪ B) (U ∪ V) ∧ IsMinCut g (A ∩ B) (U ∩ V) ∧
      ∀ e ∈ g.edges,
        ((g.side A U e.left && !g.side B V e.left && !g.side A U e.right && g.side B V e.right) ||
         (!g.side A U e.left && g.side B V e.left && g.side A U e.right && !g.side B V e.right)) = true →
        e.weight = 0 := by
    intro U V hU hV
    have hsub := rt_cut_submod g A B U V
    have h1 := g.entropy_le_cut (A ∪ B) (U ∪ V)
    have h2 := g.entropy_le_cut (A ∩ B) (U ∩ V)
    unfold IsMinCut at hU hV ⊢
    rw [hU, hV, hsat] at hsub
    have hR1 : (g.entropy (A ∪ B) : ℝ) ≤ g.cutWeight (A ∪ B) (U ∪ V) := NNReal.coe_le_coe.mpr h1
    have hR2 : (g.entropy (A ∩ B) : ℝ) ≤ g.cutWeight (A ∩ B) (U ∩ V) := NNReal.coe_le_coe.mpr h2
    have hRs : (g.cutWeight (A ∪ B) (U ∪ V) : ℝ) + g.cutWeight (A ∩ B) (U ∩ V) ≤
        (g.entropy (A ∪ B) : ℝ) + g.entropy (A ∩ B) := by exact_mod_cast hsub
    have heq1 : g.cutWeight (A ∪ B) (U ∪ V) = g.entropy (A ∪ B) := NNReal.coe_injective (by linarith)
    have heq2 : g.cutWeight (A ∩ B) (U ∩ V) = g.entropy (A ∩ B) := NNReal.coe_injective (by linarith)
    refine ⟨heq1, heq2, ?_⟩
    intro e he hcross
    have hdef := rt_cut_submod_eq g A B U V
    rw [hU, hV, heq1, heq2] at hdef
    have hsatR : (g.entropy A : ℝ) + g.entropy B = (g.entropy (A ∪ B) : ℝ) + g.entropy (A ∩ B) := by
      exact_mod_cast hsat
    have hsum0 : (g.edges.map fun e' =>
        if (g.side A U e'.left && !g.side B V e'.left && !g.side A U e'.right && g.side B V e'.right) ||
           (!g.side A U e'.left && g.side B V e'.left && g.side A U e'.right && !g.side B V e'.right)
        then (2 : ℝ) * (e'.weight : ℝ) else 0).sum = 0 := by linarith
    have hmem : (2 : ℝ) * (e.weight : ℝ) ∈ g.edges.map (fun e' =>
        if (g.side A U e'.left && !g.side B V e'.left && !g.side A U e'.right && g.side B V e'.right) ||
           (!g.side A U e'.left && g.side B V e'.left && g.side A U e'.right && !g.side B V e'.right)
        then (2 : ℝ) * (e'.weight : ℝ) else 0) := by
      rw [List.mem_map]; exact ⟨e, he, by simp [hcross]⟩
    have hle_sum : (2 : ℝ) * (e.weight : ℝ) ≤ (g.edges.map fun e' =>
        if (g.side A U e'.left && !g.side B V e'.left && !g.side A U e'.right && g.side B V e'.right) ||
           (!g.side A U e'.left && g.side B V e'.left && g.side A U e'.right && !g.side B V e'.right)
        then (2 : ℝ) * (e'.weight : ℝ) else 0).sum := by
      apply List.single_le_sum
      · intro x hx; rw [List.mem_map] at hx; obtain ⟨e', _, rfl⟩ := hx
        split_ifs
        · positivity
        · exact le_rfl
      · exact hmem
    have hnn : (0 : ℝ) ≤ (e.weight : ℝ) := e.weight.coe_nonneg
    exact NNReal.coe_injective (show (e.weight : ℝ) = 0 by linarith)
  refine ⟨?_, ?_, hpair⟩
  · apply Finset.Subset.antisymm
    · exact Finset.union_subset (bipolar_r1_monotone g Finset.subset_union_left).1
        (bipolar_r1_monotone g Finset.subset_union_right).1
    · exact (minCut_mem_interval (hpair _ _ (minCutInf_isMinCut g A) (minCutInf_isMinCut g B)).1).1
  · apply Finset.Subset.antisymm
    · exact (minCut_mem_interval (hpair _ _ (minCutSup_isMinCut g A) (minCutSup_isMinCut g B)).2.1).2
    · exact Finset.subset_inter (bipolar_r1_monotone g Finset.inter_subset_left).2
        (bipolar_r1_monotone g Finset.inter_subset_right).2

end BipolarLattice

/-! ## Section 2 · Explicit Tie-Soundness Counterexamples -/

section TieCounterexamples

/-- The 4-edge star `w = (3, 1, 1, 1)` on 1 bulk vertex (`b0`) and 4 terminals (`0=A, 1=B, 2=C, 3=O`). -/
def star3111 : RTGraph 4 4 1 where
  colour := id
  edges := [
    ⟨.inl 0, .inr 0, 3⟩,
    ⟨.inl 1, .inr 0, 1⟩,
    ⟨.inl 2, .inr 0, 1⟩,
    ⟨.inl 3, .inr 0, 1⟩
  ]

/-- **Tie-Soundness Counterexample 1 (`w = (3, 1, 1, 1)`):**
Submodularity is SATURATED on `X = {0, 1}, Y = {0, 2}` (`S(X)+S(Y) = 2+2 = 1+3 = S(X∪Y)+S(X∩Y)`),
yet:
1. Naive `min-meet` FAILS: `minCutInf X ∩ minCutInf Y = {0} ≠ ∅ = minCutInf (X ∩ Y)`.
2. Naive `min-compl` FAILS: `minCutInf {0}ᶜ = ∅ ≠ {0} = (minCutInf {0})ᶜ`. -/
theorem counterexample_w3111_refutes_naive_meet_and_compl :
    let X : Finset (Fin 4) := {0, 1}
    let Y : Finset (Fin 4) := {0, 2}
    star3111.entropy X + star3111.entropy Y =
      star3111.entropy (X ∪ Y) + star3111.entropy (X ∩ Y) ∧
    minCutInf star3111 X ∩ minCutInf star3111 Y ≠ minCutInf star3111 (X ∩ Y) ∧
    minCutInf star3111 ({0} : Finset (Fin 4))ᶜ ≠ (minCutInf star3111 ({0} : Finset (Fin 4)))ᶜ := by
  intro X Y
  have hcut : ∀ (S : Finset (Fin 4)) (U : Finset (Fin 1)),
      U = ∅ ∨ U = {0} := by
    intro _ U
    by_cases h : (0 : Fin 1) ∈ U
    · right; ext x; fin_cases x; simp [h]
    · left; ext x; fin_cases x; simp [h]
  have h_ent : ∀ (S : Finset (Fin 4)),
      star3111.entropy S = min (star3111.cutWeight S ∅) (star3111.cutWeight S {0}) := by
    intro S
    apply le_antisymm
    · exact le_min (star3111.entropy_le_cut S ∅) (star3111.entropy_le_cut S {0})
    · obtain ⟨U, hU⟩ := star3111.exists_min_cut S
      rw [← hU]
      rcases hcut S U with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hX0 : star3111.cutWeight X ∅ = 4 := by simp [star3111, X, Graph.cutWeight, Graph.side]; norm_num
  have hX1 : star3111.cutWeight X {0} = 2 := by simp [star3111, X, Graph.cutWeight, Graph.side]; norm_num
  have hY0 : star3111.cutWeight Y ∅ = 4 := by simp [star3111, Y, Graph.cutWeight, Graph.side]; norm_num
  have hY1 : star3111.cutWeight Y {0} = 2 := by simp [star3111, Y, Graph.cutWeight, Graph.side]; norm_num
  have hXYu0 : star3111.cutWeight (X ∪ Y) ∅ = 5 := by simp [star3111, X, Y, Graph.cutWeight, Graph.side]; norm_num
  have hXYu1 : star3111.cutWeight (X ∪ Y) {0} = 1 := by simp [star3111, X, Y, Graph.cutWeight, Graph.side]
  have hXYi_eq : X ∩ Y = ({0} : Finset (Fin 4)) := by decide
  have hA0 : star3111.cutWeight ({0} : Finset (Fin 4)) ∅ = 3 := by simp [star3111, Graph.cutWeight, Graph.side]
  have hA1 : star3111.cutWeight ({0} : Finset (Fin 4)) {0} = 3 := by simp [star3111, Graph.cutWeight, Graph.side]; norm_num
  have heX : star3111.entropy X = 2 := by rw [h_ent, hX0, hX1]; norm_num
  have heY : star3111.entropy Y = 2 := by rw [h_ent, hY0, hY1]; norm_num
  have heU : star3111.entropy (X ∪ Y) = 1 := by rw [h_ent, hXYu0, hXYu1]; norm_num
  have heA : star3111.entropy ({0} : Finset (Fin 4)) = 3 := by rw [h_ent, hA0, hA1]; norm_num
  have hinfX : minCutInf star3111 X = {0} := by
    have hm := minCutInf_isMinCut star3111 X
    rcases hcut X (minCutInf star3111 X) with h | h
    · exfalso; rw [IsMinCut, h, hX0, heX] at hm; norm_num at hm
    · exact h
  have hinfY : minCutInf star3111 Y = {0} := by
    have hm := minCutInf_isMinCut star3111 Y
    rcases hcut Y (minCutInf star3111 Y) with h | h
    · exfalso; rw [IsMinCut, h, hY0, heY] at hm; norm_num at hm
    · exact h
  have hinfA : minCutInf star3111 ({0} : Finset (Fin 4)) = ∅ := by
    have h0 : IsMinCut star3111 ({0} : Finset (Fin 4)) ∅ := by rw [IsMinCut, hA0, heA]
    exact Finset.subset_empty.mp (minCut_mem_interval h0).1
  have hsupA : minCutSup star3111 ({0} : Finset (Fin 4)) = {0} := by
    have h1 : IsMinCut star3111 ({0} : Finset (Fin 4)) {0} := by rw [IsMinCut, hA1, heA]
    have hsub := (minCut_mem_interval h1).2
    rcases hcut ({0} : Finset (Fin 4)) (minCutSup star3111 ({0} : Finset (Fin 4))) with h | h
    · rw [h] at hsub; exact absurd (hsub (Finset.mem_singleton_self 0)) (Finset.notMem_empty _)
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [hXYi_eq, heX, heY, heU, heA]; norm_num
  · rw [hXYi_eq, hinfX, hinfY, hinfA]; decide
  · rw [(bipolar_compl_swap star3111 ({0} : Finset (Fin 4))).1, hsupA, hinfA]; decide

/-- The 3-edge purifier-tie star `w(A=0)=1, w(B=1)=2, w(O=2)=1` on 1 bulk vertex `b0`. -/
def star121 : RTGraph 3 3 1 where
  colour := id
  edges := [
    ⟨.inl 0, .inr 0, 1⟩,
    ⟨.inl 1, .inr 0, 2⟩,
    ⟨.inl 2, .inr 0, 1⟩
  ]

/-- **Tie-Soundness Counterexample 2 (Purifier Orientation):**
On `star121` (`w(A)=1, w(B)=2, w(O)=1`), pure `minCutInf` gives `U_B⁻ = ∅` AND `U_{Bᶜ}⁻ = ∅`
(losing the complement partition `U_{AB}⁻ = {0}`), whereas the repaired signed-ideal purifier
selector `(U_B⁻)ᶜ = U_{Bᶜ}⁺ = {0}` is an exact min-cut of `Bᶜ`! -/
theorem counterexample_purifier_tie_refutes_pure_sigma_minus :
    minCutInf star121 ({1} : Finset (Fin 3)) = ∅ ∧
    minCutInf star121 ({1} : Finset (Fin 3))ᶜ = ∅ ∧
    minCutInf star121 ({0, 1} : Finset (Fin 3)) = {0} ∧
    IsMinCut star121 ({1} : Finset (Fin 3))ᶜ (minCutInf star121 ({0, 1} : Finset (Fin 3)) \ minCutInf star121 ({1} : Finset (Fin 3))) := by
  have hcut : ∀ (U : Finset (Fin 1)), U = ∅ ∨ U = {0} := by
    intro U; by_cases h : (0 : Fin 1) ∈ U
    · right; ext x; fin_cases x; simp [h]
    · left; ext x; fin_cases x; simp [h]
  have h_ent : ∀ (S : Finset (Fin 3)),
      star121.entropy S = min (star121.cutWeight S ∅) (star121.cutWeight S {0}) := by
    intro S
    apply le_antisymm
    · exact le_min (star121.entropy_le_cut S ∅) (star121.entropy_le_cut S {0})
    · obtain ⟨U, hU⟩ := star121.exists_min_cut S
      rw [← hU]; rcases hcut U with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hB0 : star121.cutWeight ({1} : Finset (Fin 3)) ∅ = 2 := by simp [star121, Graph.cutWeight, Graph.side]
  have hB1 : star121.cutWeight ({1} : Finset (Fin 3)) {0} = 2 := by simp [star121, Graph.cutWeight, Graph.side]; norm_num
  have hAB0 : star121.cutWeight ({0, 1} : Finset (Fin 3)) ∅ = 3 := by simp [star121, Graph.cutWeight, Graph.side]; norm_num
  have hAB1 : star121.cutWeight ({0, 1} : Finset (Fin 3)) {0} = 1 := by simp [star121, Graph.cutWeight, Graph.side]
  have heB : star121.entropy ({1} : Finset (Fin 3)) = 2 := by rw [h_ent, hB0, hB1]; norm_num
  have heAB : star121.entropy ({0, 1} : Finset (Fin 3)) = 1 := by rw [h_ent, hAB0, hAB1]; norm_num
  have hinfB : minCutInf star121 ({1} : Finset (Fin 3)) = ∅ := by
    have h0 : IsMinCut star121 ({1} : Finset (Fin 3)) ∅ := by rw [IsMinCut, hB0, heB]
    exact Finset.subset_empty.mp (minCut_mem_interval h0).1
  have hsupB : minCutSup star121 ({1} : Finset (Fin 3)) = {0} := by
    have h1 : IsMinCut star121 ({1} : Finset (Fin 3)) {0} := by rw [IsMinCut, hB1, heB]
    have hsub := (minCut_mem_interval h1).2
    rcases hcut (minCutSup star121 ({1} : Finset (Fin 3))) with h | h
    · rw [h] at hsub; exact absurd (hsub (Finset.mem_singleton_self 0)) (Finset.notMem_empty _)
    · exact h
  have hinfAB : minCutInf star121 ({0, 1} : Finset (Fin 3)) = {0} := by
    have hm := minCutInf_isMinCut star121 ({0, 1} : Finset (Fin 3))
    rcases hcut (minCutInf star121 ({0, 1} : Finset (Fin 3))) with h | h
    · exfalso; rw [IsMinCut, h, hAB0, heAB] at hm; norm_num at hm
    · exact h
  refine ⟨hinfB, ?_, hinfAB, ?_⟩
  · rw [(bipolar_compl_swap star121 ({1} : Finset (Fin 3))).1, hsupB]; decide
  · rw [hinfAB, hinfB, Finset.sdiff_empty]
    have h1 : IsMinCut star121 ({1} : Finset (Fin 3)) ∅ := by rw [IsMinCut, hB0, heB]
    have hc := (bipolar_compl_swap star121 ({1} : Finset (Fin 3))).2
    have hEq : ({0} : Finset (Fin 1)) = (minCutInf star121 ({1} : Finset (Fin 3)))ᶜ := by
      rw [hinfB]; decide
    rw [hEq, ← hc]
    exact minCutSup_isMinCut star121 ({1} : Finset (Fin 3))ᶜ

end TieCounterexamples

/-! ## Section 3 · Bipolar–PQ Complementary-Slackness Freezing Theorem (`RealCert` & `Counts.Cert`) -/

section ComplementarySlacknessFreezing

open Emergence.Weighted Emergence.Counts Emergence.Fractional

/-- Discrete layer-cake identity on a sorted list `t₀ < t₁ < ... < t_m`:
for any two points `a, b` belonging to the list, `|a - b|` equals the sum of step widths
`t_{r+1} - t_r` where `t_r` separates `a` and `b` (`(t_r < a) ≠ (t_r < b)`). -/
private lemma discrete_layer_cake (ts : List ℝ) (hsort : ts.Pairwise (· < ·))
    {a b : ℝ} (ha : a ∈ ts) (hb : b ∈ ts) :
    |a - b| = (ts.zip ts.tail).foldr
      (fun p acc => (if decide (p.1 < a) = decide (p.1 < b) then 0 else p.2 - p.1) + acc) 0 := by
  induction ts generalizing a b with
  | nil => simp at ha
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      subst ha; subst hb; simp
    | cons y ys =>
      have hxy : x < y := (List.pairwise_cons.mp hsort).1 y List.mem_cons_self
      have hsort_tail : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
      have hle_tail : ∀ z ∈ y :: ys, y ≤ z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsort_tail).1 z hmem)
      simp only [List.tail_cons, List.zip_cons_cons, List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · -- a = x, b = x (both substituted to b)
        simp only [↓reduceIte, sub_self, abs_zero, zero_add]
        clear ih hsort hsort_tail hle_tail hxy
        induction (List.zip (y :: ys) ys) with
        | nil => rfl
        | cons p ps ihp => exact ihp
      · -- a = x, b ∈ y :: ys
        have hbx : a < b := lt_of_lt_of_le hxy (hle_tail b hb')
        have hih := ih hsort_tail List.mem_cons_self hb'
        simp only [List.tail_cons] at hih
        have hsame : (List.zip (y :: ys) ys).foldr
            (fun p acc => (if decide (p.1 < a) = decide (p.1 < b) then 0 else p.2 - p.1) + acc) 0 =
            (List.zip (y :: ys) ys).foldr
            (fun p acc => (if decide (p.1 < y) = decide (p.1 < b) then 0 else p.2 - p.1) + acc) 0 := by
          have hall : ∀ p ∈ List.zip (y :: ys) ys, y ≤ p.1 := by
            intro p hp; exact hle_tail p.1 (List.of_mem_zip hp).1
          generalize List.zip (y :: ys) ys = L at hall ⊢
          induction L with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldr_cons]
            have hp1 : y ≤ p.1 := hall p List.mem_cons_self
            have hx1 : ¬ (p.1 < a) := by linarith
            have hy1 : ¬ (p.1 < y) := by linarith
            rw [decide_eq_false hx1, decide_eq_false hy1, ihp (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
        rw [hsame, ← hih, abs_of_neg (by linarith), abs_of_nonpos (by linarith [hle_tail b hb'])]
        have h1 : ¬ (a < a) := lt_irrefl a
        simp only [decide_eq_false h1, decide_eq_true hbx, Bool.false_eq_true, ↓reduceIte]
        ring
      · -- a ∈ y :: ys, b = x
        have hax : b < a := lt_of_lt_of_le hxy (hle_tail a ha')
        have hih := ih hsort_tail ha' List.mem_cons_self
        simp only [List.tail_cons] at hih
        have hsame : (List.zip (y :: ys) ys).foldr
            (fun p acc => (if decide (p.1 < a) = decide (p.1 < b) then 0 else p.2 - p.1) + acc) 0 =
            (List.zip (y :: ys) ys).foldr
            (fun p acc => (if decide (p.1 < a) = decide (p.1 < y) then 0 else p.2 - p.1) + acc) 0 := by
          have hall : ∀ p ∈ List.zip (y :: ys) ys, y ≤ p.1 := by
            intro p hp; exact hle_tail p.1 (List.of_mem_zip hp).1
          generalize List.zip (y :: ys) ys = L at hall ⊢
          induction L with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.foldr_cons]
            have hp1 : y ≤ p.1 := hall p List.mem_cons_self
            have hx1 : ¬ (p.1 < b) := by linarith
            have hy1 : ¬ (p.1 < y) := by linarith
            rw [decide_eq_false hx1, decide_eq_false hy1, ihp (fun q hq => hall q (List.mem_cons_of_mem _ hq))]
        rw [hsame, ← hih, abs_of_pos (by linarith), abs_of_nonneg (by linarith [hle_tail a ha'])]
        have h1 : ¬ (b < b) := lt_irrefl b
        simp only [decide_eq_true hax, decide_eq_false h1, Bool.true_eq_false, ↓reduceIte]
        ring
      · -- Both a, b ∈ y :: ys
        have hax : x < a := lt_of_lt_of_le hxy (hle_tail a ha')
        have hbx : x < b := lt_of_lt_of_le hxy (hle_tail b hb')
        simp only [decide_eq_true hax, decide_eq_true hbx, ↓reduceIte, zero_add]
        exact ih hsort_tail ha' hb'

private lemma foldr_sum_telescoping (ts : List ℝ) (hnn : ts ≠ []) :
    (ts.zip ts.tail).foldr (fun p acc => (p.2 - p.1) + acc) 0 =
      ts.getLast hnn - ts.head hnn := by
  induction ts with
  | nil => exact absurd rfl hnn
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      simp only [List.tail_cons, List.zip_cons_cons, List.foldr_cons, List.head_cons,
        List.getLast_cons hne]
      have hih := ih hne
      simp only [List.tail_cons, List.head_cons] at hih
      rw [hih]
      ring

/-- **Bipolar–PQ Complementary-Slackness Level-Cut Theorem (Arbitrary Real Contraction Map `RealCert`):**
Given ANY real contraction map `C : RealCert L R a β`, ANY RT graph `g : RTGraph p t b` tight for
the HEI (`∑ j, β j * g.entropy (R j) = ∑ i, a i * g.entropy (L i)`), and ANY minimizing bulk cuts
`bulk` (NO tie-freeness assumption!), for EVERY `j : J` and EVERY threshold `θ : ℝ` with
`0 ≤ θ < β j`, the level-set cut `{v : Fin b | θ < C.value (word g L bulk (.inr v)) j}` is an
EXACT minimum cut of `R j`! -/
theorem bipolar_pq_real_level_cut_min {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθB : θ < (β j : ℝ)) :
    IsMinCut g (R j) (Finset.univ.filter fun v : Fin b => θ < C.value (word g L bulk (.inr v)) j) := by
  classical
  let φ : Vertex t b → I → Bool := word g L bulk
  -- For each j', build sorted grid of {0, β j', θ (if j'=j)} ∪ {C.value (φ v) j'}!
  have hgrid : ∀ j' : J, ∃ (ts : List ℝ) (hnn : ts ≠ []),
      ts.Pairwise (· < ·) ∧
      ts.head hnn = 0 ∧ ts.getLast hnn = (β j' : ℝ) ∧
      (∀ v : Vertex t b, C.value (φ v) j' ∈ ts) ∧
      (j' = j → θ ∈ ts) := by
    intro j'
    let base : Finset ℝ :=
      ({0, (β j' : ℝ)} ∪ Finset.univ.image (fun v : Vertex t b => C.value (φ v) j')) ∪
      (if j' = j then {θ} else ∅)
    let ts : List ℝ := base.sort (· ≤ ·)
    have hmem_iff : ∀ z : ℝ, z ∈ ts ↔ z ∈ base := fun z => Finset.mem_sort (· ≤ ·)
    have hsort_le : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort base (· ≤ ·)
    have hnodup : ts.Nodup := Finset.sort_nodup base (· ≤ ·)
    have hsort : ts.Pairwise (· < ·) := by
      have haux : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
        intro l; induction l with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons x xs ih =>
          intro hle hnd
          rw [List.pairwise_cons] at hle ⊢
          rw [List.nodup_cons] at hnd
          exact ⟨fun y hy => lt_of_le_of_ne (hle.1 y hy) (fun heq => hnd.1 (heq ▸ hy)),
            ih hle.2 hnd.2⟩
      exact haux ts hsort_le hnodup
    have h0mem : (0 : ℝ) ∈ ts := (hmem_iff 0).mpr (by simp [base])
    have hBmem : (β j' : ℝ) ∈ ts := (hmem_iff _).mpr (by simp [base])
    have hnn : ts ≠ [] := List.ne_nil_of_mem h0mem
    have hbounds : ∀ z ∈ ts, 0 ≤ z ∧ z ≤ (β j' : ℝ) := by
      intro z hz
      have hzb := (hmem_iff z).mp hz
      simp only [base, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hzb
      rcases hzb with ((rfl | rfl) | ⟨v, rfl⟩) | hif
      · exact ⟨le_rfl, (β j').coe_nonneg⟩
      · exact ⟨(β j').coe_nonneg, le_rfl⟩
      · exact C.bounds (φ v) j'
      · split_ifs at hif with heq
        · subst heq; simp only [Finset.mem_singleton] at hif; subst hif; exact ⟨hθ0, le_of_lt hθB⟩
        · simp at hif
    have hhead : ts.head hnn = 0 := by
      have h1 : 0 ≤ ts.head hnn := (hbounds _ (List.head_mem hnn)).1
      have h2 : ts.head hnn ≤ 0 := by
        have haux : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· ≤ ·) → (0 : ℝ) ∈ l → l.head hl ≤ 0 := by
          intro l; cases l with
          | nil => intro hl; exact absurd rfl hl
          | cons x xs =>
            intro _ hpw hm
            simp only [List.head_cons]
            rcases List.mem_cons.mp hm with rfl | htail
            · exact le_rfl
            · exact (List.pairwise_cons.mp hpw).1 0 htail
        exact haux ts hnn hsort_le h0mem
      linarith
    have hlast : ts.getLast hnn = (β j' : ℝ) := by
      have h1 : ts.getLast hnn ≤ (β j' : ℝ) := (hbounds _ (List.getLast_mem hnn)).2
      have h2 : (β j' : ℝ) ≤ ts.getLast hnn := by
        have hrev : ts.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hsort_le
        cases hrev_eq : ts.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev_eq) hnn
        | cons x xs =>
          have hxlast : x = ts.getLast hnn := by
            have := List.getLast_eq_head_reverse hnn
            rw [this]; simp [hrev_eq]
          rw [← hxlast]
          have hBrev : (β j' : ℝ) ∈ x :: xs := hrev_eq ▸ List.mem_reverse.mpr hBmem
          rcases List.mem_cons.mp hBrev with hEq | htail
          · exact le_of_eq hEq
          · rw [hrev_eq] at hrev
            exact (List.pairwise_cons.mp hrev).1 (β j' : ℝ) htail
      linarith
    refine ⟨ts, hnn, hsort, hhead, hlast, fun v => (hmem_iff _).mpr ?_, fun heq => (hmem_iff _).mpr ?_⟩
    · simp only [base, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨v, rfl⟩)
    · simp only [base, Finset.mem_union, heq, ↓reduceIte, Finset.mem_singleton]
      exact Or.inr trivial
  choose ts hts_nn hts_sort hts_head hts_last hts_val hts_θ using hgrid
  -- For any j' and any pair p = (t_r, t_{r+1}) in zip (ts j') (ts j').tail:
  -- 0 ≤ t_r < t_{r+1} ≤ β j', so the threshold cut at t_r has exact boundary R j'!
  have hlevel_side : ∀ (j' : J) (t0 : ℝ), 0 ≤ t0 → t0 < (β j' : ℝ) →
      ∀ v : Vertex t b,
        g.side (R j') (Finset.univ.filter fun u : Fin b => t0 < C.value (φ (.inr u)) j') v =
        decide (t0 < C.value (φ v) j') := by
    intro j' t0 ht0 htb v
    cases v with
    | inl w =>
      simp only [Graph.side, φ]
      have hpin : word g L bulk (.inl w) = pin L (g.colour w) := rfl
      simp only [hpin, C.boundary (g.colour w) j']
      by_cases hmem : g.colour w ∈ R j'
      · simp [pin, hmem, htb]
      · simp [pin, hmem, not_lt_of_ge ht0]
    | inr u => simp [Graph.side]
  -- Layer-cake sum for a single coordinate j' over all edges of g!
  have hlayer_j : ∀ j' : J,
      (g.edges.map fun e => (e.weight : ℝ) * |C.value (φ e.left) j' - C.value (φ e.right) j'|).sum =
      ((ts j').zip (ts j').tail).foldr
        (fun p acc => (p.2 - p.1) *
          (g.cutWeight (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') : ℝ) + acc) 0 := by
    intro j'
    have hp_bounds : ∀ p ∈ (ts j').zip (ts j').tail, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (β j' : ℝ) := by
      have hts_range : ∀ z ∈ ts j', 0 ≤ z ∧ z ≤ (β j' : ℝ) := by
        intro z hz
        have h1 : (ts j').head (hts_nn j') ≤ z := by
          have haux : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· < ·) → z ∈ l → l.head hl ≤ z := by
            intro l; cases l with
            | nil => intro hl; exact absurd rfl hl
            | cons x xs =>
              intro _ hpw hm
              simp only [List.head_cons]
              rcases List.mem_cons.mp hm with rfl | ht
              · exact le_rfl
              · exact le_of_lt ((List.pairwise_cons.mp hpw).1 z ht)
          exact haux (ts j') (hts_nn j') (hts_sort j') hz
        have h2 : z ≤ (ts j').getLast (hts_nn j') := by
          have hpw := hts_sort j'
          have hrev : (ts j').reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hpw
          cases hrev_eq : (ts j').reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev_eq) (hts_nn j')
          | cons x xs =>
            have hxlast : x = (ts j').getLast (hts_nn j') := by
              rw [List.getLast_eq_head_reverse (hts_nn j')]; simp [hrev_eq]
            rw [← hxlast]
            have hzrev : z ∈ x :: xs := hrev_eq ▸ List.mem_reverse.mpr hz
            rcases List.mem_cons.mp hzrev with rfl | ht
            · exact le_rfl
            · rw [hrev_eq] at hrev; exact le_of_lt ((List.pairwise_cons.mp hrev).1 z ht)
        rw [hts_head j'] at h1; rw [hts_last j'] at h2; exact ⟨h1, h2⟩
      have hzip_lt : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail, p.1 < p.2 := by
        intro l hp; induction l with
        | nil => simp
        | cons x xs ih =>
          cases xs with
          | nil => simp
          | cons y ys =>
            intro p hpm
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpm
            rcases hpm with rfl | ht
            · exact (List.pairwise_cons.mp hp).1 y List.mem_cons_self
            · exact ih (List.pairwise_cons.mp hp).2 p ht
      intro p hp
      have h1 := List.of_mem_zip hp
      exact ⟨(hts_range p.1 h1.1).1, hzip_lt (ts j') (hts_sort j') p hp,
        (hts_range p.2 (List.mem_of_mem_tail h1.2)).2⟩
    -- Expand |C.value ...| using discrete_layer_cake and swap edge sum with foldr!
    have hstep : ∀ e : Edge t b NNReal,
        (e.weight : ℝ) * |C.value (φ e.left) j' - C.value (φ e.right) j'| =
        ((ts j').zip (ts j').tail).foldr
          (fun p acc => (p.2 - p.1) *
            (if decide (p.1 < C.value (φ e.left) j') = decide (p.1 < C.value (φ e.right) j')
             then 0 else (e.weight : ℝ)) + acc) 0 := by
      intro e
      rw [discrete_layer_cake (ts j') (hts_sort j') (hts_val j' e.left) (hts_val j' e.right)]
      generalize (ts j').zip (ts j').tail = L
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons, mul_add, ih]
        split_ifs <;> ring
    have hswap : ∀ (es : List (Edge t b NNReal)) (L : List (ℝ × ℝ)),
        (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < (β j' : ℝ)) →
        (es.map fun e => L.foldr (fun p acc => (p.2 - p.1) *
          (if decide (p.1 < C.value (φ e.left) j') = decide (p.1 < C.value (φ e.right) j')
           then 0 else (e.weight : ℝ)) + acc) 0).sum =
        L.foldr (fun p acc => (p.2 - p.1) *
          ((es.map fun e => if g.side (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') e.left =
            g.side (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') e.right
            then (0 : ℝ) else (e.weight : ℝ)).sum) + acc) 0 := by
      intro es L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        have hp := hL p List.mem_cons_self
        simp only [List.foldr_cons]
        rw [← ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
        clear ih
        induction es with
        | nil => simp
        | cons e es' ihe =>
          simp only [List.map_cons, List.sum_cons,
            hlevel_side j' p.1 hp.1 hp.2 e.left, hlevel_side j' p.1 hp.1 hp.2 e.right]
          linarith
    have hcast_cut : ∀ (U : Finset (Fin b)),
        (g.cutWeight (R j') U : ℝ) =
        (g.edges.map fun e => if g.side (R j') U e.left = g.side (R j') U e.right
          then (0 : ℝ) else (e.weight : ℝ)).sum := by
      intro U; unfold Graph.cutWeight
      induction g.edges with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, NNReal.coe_add, ih]
        split_ifs <;> simp
    have hmap_eq : (g.edges.map fun e => (e.weight : ℝ) * |C.value (φ e.left) j' - C.value (φ e.right) j'|) =
        g.edges.map fun e => ((ts j').zip (ts j').tail).foldr
          (fun p acc => (p.2 - p.1) *
            (if decide (p.1 < C.value (φ e.left) j') = decide (p.1 < C.value (φ e.right) j')
             then 0 else (e.weight : ℝ)) + acc) 0 :=
      List.map_congr_left fun e _ => hstep e
    rw [hmap_eq, hswap g.edges ((ts j').zip (ts j').tail) (fun p hp => ⟨(hp_bounds p hp).1, lt_of_lt_of_le (hp_bounds p hp).2.1 (hp_bounds p hp).2.2⟩)]
    generalize (ts j').zip (ts j').tail = L
    induction L with
    | nil => rfl
    | cons p ps ih => simp only [List.foldr_cons, hcast_cut, ih]
  -- Now lower-bound each foldr by β j' * g.entropy (R j')!
  have hge_j : ∀ j' : J,
      (β j' : ℝ) * (g.entropy (R j') : ℝ) ≤
      ((ts j').zip (ts j').tail).foldr
        (fun p acc => (p.2 - p.1) *
          (g.cutWeight (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') : ℝ) + acc) 0 := by
    intro j'
    have hzip_lt : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail, p.1 < p.2 := by
      intro l hp; induction l with
      | nil => simp
      | cons x xs ih =>
        cases xs with
        | nil => simp
        | cons y ys =>
          intro p hpm; simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpm
          rcases hpm with rfl | ht
          · exact (List.pairwise_cons.mp hp).1 y List.mem_cons_self
          · exact ih (List.pairwise_cons.mp hp).2 p ht
    have hfold_ge : ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, 0 ≤ p.2 - p.1) →
        (L.foldr (fun p acc => (p.2 - p.1) + acc) 0) * (g.entropy (R j') : ℝ) ≤
        L.foldr (fun p acc => (p.2 - p.1) *
          (g.cutWeight (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') : ℝ) + acc) 0 := by
      intro L hL; induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons, add_mul]
        have hp := hL p List.mem_cons_self
        let U : Finset (Fin b) := Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j'
        have hcut : (g.entropy (R j') : ℝ) ≤ g.cutWeight (R j') U :=
          NNReal.coe_le_coe.mpr (g.entropy_le_cut (R j') U)
        have h1 : (p.2 - p.1) * (g.entropy (R j') : ℝ) ≤ (p.2 - p.1) * g.cutWeight (R j') U :=
          mul_le_mul_of_nonneg_left hcut hp
        have h2 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        linarith
    have htele := foldr_sum_telescoping (ts j') (hts_nn j')
    rw [hts_head j', hts_last j', sub_zero] at htele
    rw [← htele]
    exact hfold_ge _ fun p hp => sub_nonneg.mpr (le_of_lt (hzip_lt (ts j') (hts_sort j') p hp))
  -- Upper bound total edge sum by ∑ i, a i * g.entropy (L i) = ∑ j', β j' * g.entropy (R j')!
  have hsum_le : (∑ j' : J, ((ts j').zip (ts j').tail).foldr
        (fun p acc => (p.2 - p.1) *
          (g.cutWeight (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') : ℝ) + acc) 0) ≤
      ∑ j' : J, (β j' : ℝ) * (g.entropy (R j') : ℝ) := by
    simp_rw [← hlayer_j]
    have hswap_j : (∑ j' : J, (g.edges.map fun e => (e.weight : ℝ) * |C.value (φ e.left) j' - C.value (φ e.right) j'|).sum) =
        (g.edges.map fun e => (e.weight : ℝ) * ∑ j' : J, |C.value (φ e.left) j' - C.value (φ e.right) j'|).sum := by
      induction g.edges with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, Finset.mul_sum]
    rw [hswap_j]
    have hcon : (g.edges.map fun e => (e.weight : ℝ) * ∑ j' : J, |C.value (φ e.left) j' - C.value (φ e.right) j'|).sum ≤
        (g.edges.map fun e => (e.weight : ℝ) * realDistance a (φ e.left) (φ e.right)).sum := by
      induction g.edges with
      | nil => exact le_rfl
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left (C.contracts (φ e.left) (φ e.right)) e.weight.coe_nonneg) ih
    have hlhs_eq : (g.edges.map fun e => (e.weight : ℝ) * realDistance a (φ e.left) (φ e.right)).sum =
        ∑ i : I, (a i : ℝ) * (g.entropy (L i) : ℝ) := by
      have hid := cut_identity g L bulk a
      have hcid : ((∑ i : I, a i * g.cutWeight (L i) (bulk i) : NNReal) : ℝ) =
          (((g.edges.map fun e => distance a (word g L bulk e.left) (word g L bulk e.right) * e.weight).sum : NNReal) : ℝ) :=
        congrArg (fun z : NNReal => (z : ℝ)) hid
      simp_rw [hmin] at hcid
      have hcast_list : ∀ (l : List (Edge t b NNReal)),
          (((l.map fun e => distance a (φ e.left) (φ e.right) * e.weight).sum : NNReal) : ℝ) =
          (l.map fun e => (e.weight : ℝ) * realDistance a (φ e.left) (φ e.right)).sum := by
        intro l; induction l with
        | nil => simp
        | cons e es ih =>
          simp only [List.map_cons, List.sum_cons, NNReal.coe_add, NNReal.coe_mul, ih, realDistance]
          ring
      rw [← hcast_list g.edges, ← hcid]
      simp [NNReal.coe_sum]
    have htightR : (∑ j' : J, (β j' : ℝ) * (g.entropy (R j') : ℝ)) =
        ∑ i : I, (a i : ℝ) * (g.entropy (L i) : ℝ) := by
      have := congrArg (fun z : NNReal => (z : ℝ)) htight
      simpa [NNReal.coe_sum] using this
    linarith
  -- Therefore equality holds for coordinate j!
  have heq_j : ((ts j).zip (ts j).tail).foldr
        (fun p acc => (p.2 - p.1) *
          (g.cutWeight (R j) (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j) : ℝ) + acc) 0 =
      (β j : ℝ) * (g.entropy (R j) : ℝ) := by
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun j' : J =>
      ((ts j').zip (ts j').tail).foldr
        (fun p acc => (p.2 - p.1) *
          (g.cutWeight (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') : ℝ) + acc) 0)
      (Finset.mem_univ j)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun j' : J =>
      (β j' : ℝ) * (g.entropy (R j') : ℝ)) (Finset.mem_univ j)
    have hrest : ∑ j' ∈ Finset.univ.erase j, (β j' : ℝ) * (g.entropy (R j') : ℝ) ≤
        ∑ j' ∈ Finset.univ.erase j, ((ts j').zip (ts j').tail).foldr
          (fun p acc => (p.2 - p.1) *
            (g.cutWeight (R j') (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j') : ℝ) + acc) 0 :=
      Finset.sum_le_sum fun j' _ => hge_j j'
    have hthis := hge_j j
    linarith
  -- Since θ ∈ ts j and θ < β j = (ts j).getLast, θ appears as p.1 in (ts j).zip (ts j).tail with p.2 - p.1 > 0!
  have hθ_pair : ∃ p ∈ (ts j).zip (ts j).tail, p.1 = θ ∧ 0 < p.2 - p.1 := by
    have hθ_mem := hts_θ j rfl
    have hlast_ne : θ ≠ (ts j).getLast (hts_nn j) := by rw [hts_last j]; exact ne_of_lt hθB
    have haux : ∀ (l : List ℝ) (hnn : l ≠ []), l.Pairwise (· < ·) → θ ∈ l → θ ≠ l.getLast hnn →
        ∃ p ∈ l.zip l.tail, p.1 = θ ∧ 0 < p.2 - p.1 := by
      intro l; induction l with
      | nil => intro hnn; exact absurd rfl hnn
      | cons x xs ih =>
        intro _ hpw hmem hne
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at hmem
          simp only [List.getLast_singleton] at hne
          exact absurd hmem hne
        | cons y ys =>
          have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
          simp only [List.getLast_cons hne'] at hne
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · have hlt : θ < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
            exact ⟨(θ, y), Or.inl rfl, rfl, by linarith⟩
          · obtain ⟨p, hp, h1, h2⟩ := ih hne' (List.pairwise_cons.mp hpw).2 ht hne
            exact ⟨p, Or.inr hp, h1, h2⟩
    exact haux (ts j) (hts_nn j) (hts_sort j) hθ_mem hlast_ne
  obtain ⟨p0, hp0_mem, hp0_eq, hp0_pos⟩ := hθ_pair
  -- Every pair in (ts j).zip (ts j).tail has p.2 - p.1 > 0 and cutWeight ≥ entropy, while total excess = 0!
  have hzip_lt : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail, 0 < p.2 - p.1 := by
    intro l hp; induction l with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y ys =>
        intro p hpm; simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpm
        rcases hpm with rfl | ht
        · linarith [(List.pairwise_cons.mp hp).1 y List.mem_cons_self]
        · exact ih (List.pairwise_cons.mp hp).2 p ht
  have htele := foldr_sum_telescoping (ts j) (hts_nn j)
  rw [hts_head j, hts_last j, sub_zero] at htele
  have hdiff0 : ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, 0 < p.2 - p.1) →
      L.foldr (fun p acc => (p.2 - p.1) *
        (g.cutWeight (R j) (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j) : ℝ) + acc) 0 =
      (L.foldr (fun p acc => (p.2 - p.1) + acc) 0) * (g.entropy (R j) : ℝ) →
      ∀ p ∈ L, g.cutWeight (R j) (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j) = g.entropy (R j) := by
    intro L hLpos hEq
    induction L with
    | nil => intro p hp; simp at hp
    | cons p ps ih =>
      simp only [List.foldr_cons, add_mul] at hEq
      have hp_pos := hLpos p List.mem_cons_self
      let Up : Finset (Fin b) := Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j
      have hcut_ge : (g.entropy (R j) : ℝ) ≤ g.cutWeight (R j) Up :=
        NNReal.coe_le_coe.mpr (g.entropy_le_cut (R j) Up)
      have h1 : (p.2 - p.1) * (g.entropy (R j) : ℝ) ≤ (p.2 - p.1) * g.cutWeight (R j) Up :=
        mul_le_mul_of_nonneg_left hcut_ge (le_of_lt hp_pos)
      have hps_pos : ∀ q ∈ ps, 0 < q.2 - q.1 := fun q hq => hLpos q (List.mem_cons_of_mem _ hq)
      have h2 : (ps.foldr (fun p acc => (p.2 - p.1) + acc) 0) * (g.entropy (R j) : ℝ) ≤
          ps.foldr (fun p acc => (p.2 - p.1) *
            (g.cutWeight (R j) (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j) : ℝ) + acc) 0 := by
        clear ih hEq h1 hp_pos hcut_ge hLpos Up
        induction ps with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.foldr_cons, add_mul]
          have hq := hps_pos q List.mem_cons_self
          let Uq : Finset (Fin b) := Finset.univ.filter fun u : Fin b => q.1 < C.value (φ (.inr u)) j
          have hcg : (g.entropy (R j) : ℝ) ≤ g.cutWeight (R j) Uq :=
            NNReal.coe_le_coe.mpr (g.entropy_le_cut (R j) Uq)
          linarith [mul_le_mul_of_nonneg_left hcg (le_of_lt hq),
            ihq (fun r hr => hps_pos r (List.mem_cons_of_mem _ hr))]
      have hp_eq : (p.2 - p.1) * g.cutWeight (R j) Up = (p.2 - p.1) * (g.entropy (R j) : ℝ) := by linarith
      have hps_eq : ps.foldr (fun p acc => (p.2 - p.1) *
            (g.cutWeight (R j) (Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j) : ℝ) + acc) 0 =
          (ps.foldr (fun p acc => (p.2 - p.1) + acc) 0) * (g.entropy (R j) : ℝ) := by linarith
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqt
      · exact NNReal.coe_injective (mul_left_cancel₀ (ne_of_gt hp_pos) hp_eq)
      · exact ih hps_pos hps_eq q hqt
  rw [← htele] at heq_j
  have hres := hdiff0 _ (hzip_lt (ts j) (hts_sort j)) heq_j p0 hp0_mem
  rwa [hp0_eq] at hres

/-- **Bipolar–PQ Corner Freezing (Upper Corner `U_{R_j}⁻`):**
Every bulk vertex `v ∈ minCutInf g (R j)` is unconditionally frozen to `β j` in ANY real
contraction map `C : RealCert L R a β` on ANY tight RT graph `g`! -/
theorem bipolar_pq_freeze_minCutInf {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (v : Fin b) (hv : v ∈ minCutInf g (R j)) :
    C.value (word g L bulk (.inr v)) j = (β j : ℝ) := by
  have hb := C.bounds (word g L bulk (.inr v)) j
  by_contra hne
  have hlt : C.value (word g L bulk (.inr v)) j < (β j : ℝ) := lt_of_le_of_ne hb.2 hne
  have hmc := bipolar_pq_real_level_cut_min C g bulk hmin htight j
    (C.value (word g L bulk (.inr v)) j) hb.1 hlt
  have hmem := (minCut_mem_interval hmc).1 hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact lt_irrefl _ hmem

/-- **Bipolar–PQ Corner Freezing (Lower Corner `(U_{R_j}⁺)ᶜ`):**
Every bulk vertex `v ∉ minCutSup g (R j)` is unconditionally frozen to `0` in ANY real
contraction map `C : RealCert L R a β` on ANY tight RT graph `g`! -/
theorem bipolar_pq_freeze_outside_minCutSup {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (v : Fin b) (hv : v ∉ minCutSup g (R j)) :
    C.value (word g L bulk (.inr v)) j = 0 := by
  have hb := C.bounds (word g L bulk (.inr v)) j
  by_contra hne
  have hpos : 0 < C.value (word g L bulk (.inr v)) j := lt_of_le_of_ne hb.1 (Ne.symm hne)
  have hlt : (0 : ℝ) < (β j : ℝ) := lt_of_lt_of_le hpos hb.2
  have hmc := bipolar_pq_real_level_cut_min C g bulk hmin htight j 0 le_rfl hlt
  have hmem : v ∈ Finset.univ.filter fun u : Fin b => (0 : ℝ) < C.value (word g L bulk (.inr u)) j := by
    simp [hpos]
  exact hv ((minCut_mem_interval hmc).2 hmem)

/-- **Bipolar–PQ Birkhoff Poset Monotonicity Freezing:**
If `u` implies `v` in the Birkhoff PQ poset of `R j` (`∀ U, IsMinCut g (R j) U → u ∈ U → v ∈ U`),
then `C.value (φ u) j ≤ C.value (φ v) j` in EVERY real contraction map `C`! -/
theorem bipolar_pq_freeze_poset_mono {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (u v : Fin b)
    (himp : ∀ U : Finset (Fin b), IsMinCut g (R j) U → u ∈ U → v ∈ U) :
    C.value (word g L bulk (.inr u)) j ≤ C.value (word g L bulk (.inr v)) j := by
  by_contra hlt
  push Not at hlt
  have hbu := C.bounds (word g L bulk (.inr u)) j
  have hbv := C.bounds (word g L bulk (.inr v)) j
  have hθB : C.value (word g L bulk (.inr v)) j < (β j : ℝ) := lt_of_lt_of_le hlt hbu.2
  have hmc := bipolar_pq_real_level_cut_min C g bulk hmin htight j
    (C.value (word g L bulk (.inr v)) j) hbv.1 hθB
  have hu_in : u ∈ Finset.univ.filter fun w : Fin b =>
      C.value (word g L bulk (.inr v)) j < C.value (word g L bulk (.inr w)) j := by
    simp [hlt]
  have hv_in := himp _ hmc hu_in
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
  exact lt_irrefl _ hv_in

/-- **Bipolar–PQ Block Equality Freezing:**
If `u, v` lie in the same PQ equivalence block for `R j`, then `C.value (φ u) j = C.value (φ v) j`! -/
theorem bipolar_pq_freeze_pq_block {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (u v : Fin b)
    (hpq : ∀ U : Finset (Fin b), IsMinCut g (R j) U → (u ∈ U ↔ v ∈ U)) :
    C.value (word g L bulk (.inr u)) j = C.value (word g L bulk (.inr v)) j :=
  le_antisymm
    (bipolar_pq_freeze_poset_mono C g bulk hmin htight j u v fun U hU hu => (hpq U hU).mp hu)
    (bipolar_pq_freeze_poset_mono C g bulk hmin htight j v u fun U hU hv => (hpq U hU).mpr hv)

/-- **Direct Integer Specialization (`Counts.Cert` at Any Scale `k > 0`):**
All four Bipolar–PQ freezing laws hold directly for integer certificates `C : Counts.Cert L R a b' D k`
on any tight `D`-covered RT graph `g`! -/
theorem bipolar_pq_freeze_counts_cert {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (hk : 0 < k) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (hinD : ∀ v, D (word g L bulk v))
    (htight : ∑ j, (b' j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) :
    (∀ v ∈ minCutInf g (R j), C.value (word g L bulk (.inr v)) j = k * b' j) ∧
    (∀ v, v ∉ minCutSup g (R j) → C.value (word g L bulk (.inr v)) j = 0) ∧
    (∀ u v, (∀ U, IsMinCut g (R j) U → u ∈ U → v ∈ U) →
      C.value (word g L bulk (.inr u)) j ≤ C.value (word g L bulk (.inr v)) j) := by
  have hlev : ∀ s : Fin (k * b' j),
      IsMinCut g (R j) (Finset.univ.filter fun v : Fin b => s.val < C.value (word g L bulk (.inr v)) j) :=
    fun s => SubmodularCrossing.contraction_tight_forces_level_cut_tight C hk g bulk hmin hinD htight j s
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    have hle := C.bound _ (hinD (.inr v)) j
    by_contra hne
    have hlt : C.value (word g L bulk (.inr v)) j < k * b' j := lt_of_le_of_ne hle hne
    have hmem := (minCut_mem_interval (hlev ⟨C.value (word g L bulk (.inr v)) j, hlt⟩)).1 hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    omega
  · intro v hv
    by_contra hne
    have hpos : 0 < C.value (word g L bulk (.inr v)) j := Nat.pos_of_ne_zero hne
    have hle := C.bound _ (hinD (.inr v)) j
    have hkb : 0 < k * b' j := lt_of_lt_of_le hpos hle
    have hmem : v ∈ Finset.univ.filter fun u : Fin b => 0 < C.value (word g L bulk (.inr u)) j := by
      simp [hpos]
    exact hv ((minCut_mem_interval (hlev ⟨0, hkb⟩)).2 hmem)
  · intro u v himp
    by_contra hlt
    have hlt' : C.value (word g L bulk (.inr v)) j < C.value (word g L bulk (.inr u)) j := by omega
    have hle := C.bound _ (hinD (.inr u)) j
    have hvb : C.value (word g L bulk (.inr v)) j < k * b' j := lt_of_lt_of_le hlt' hle
    have hu_in : u ∈ Finset.univ.filter fun w : Fin b =>
        C.value (word g L bulk (.inr v)) j < C.value (word g L bulk (.inr w)) j := by
      simp [hlt']
    have hv_in := himp _ (hlev ⟨C.value (word g L bulk (.inr v)) j, hvb⟩) hu_in
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_in
    omega

end ComplementarySlacknessFreezing

/-! ## Section 4 · Signed-Ideal Birkhoff–PQ–Stiemke Non-Uniqueness Theorem (Tied Realizations!) -/

section BirkhoffPQStiemke

open Emergence.Reconstruction.EI065Cert Emergence.Reconstruction.SubmodularCrossing

/-- **Rule `R5`-Forced Exact Perturbation Modularity on `supp(w₀)`:**
On ANY realization `hR : EI065Cert.Realizes n r w₀`, for ANY perturbation `δ` supported on
`supp(w₀)` (`∀ x y, w₀ x y = 0 → δ x y = 0`) and ANY submodularly-saturated tight cut pair
`(U, V)`, `cut n δ` is automatically modular:
`cut n δ U + cut n δ V = cut n δ (U ||| V) + cut n δ (U &&& V)`. -/
theorem r5_forced_cut_modularity_on_supp {n : ℕ} {r : ℕ → ℝ} {w₀ δ : ℕ → ℕ → ℝ}
    (hR : Realizes n r w₀)
    (hsupp : ∀ x < n, ∀ y < n, w₀ x y = 0 → δ x y = 0)
    {U V : ℕ} (hU : cut n w₀ U = r (col U)) (hV : cut n w₀ V = r (col V))
    (hsat : r (col U) + r (col V) = r (col U ||| col V) + r (col U &&& col V)) :
    cut n δ U + cut n δ V = cut n δ (U ||| V) + cut n δ (U &&& V) := by
  have hr5 := (ei065_r5_crossing_zero hR hU hV hsat).2.2
  have hdef := cut_submod_eq n δ U V
  have hzero : (∑ x ∈ range n, ∑ y ∈ range n,
      if (U.testBit x && !V.testBit x && !U.testBit y && V.testBit y) ||
         (!U.testBit x && V.testBit x && U.testBit y && !V.testBit y)
      then δ x y else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    apply Finset.sum_eq_zero; intro y hy
    have hx' : x < n := Finset.mem_range.mp hx
    have hy' : y < n := Finset.mem_range.mp hy
    split_ifs with hc
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨hUx, hVx⟩, hUy⟩, hVy⟩ | ⟨⟨⟨hUx, hVx⟩, hUy⟩, hVy⟩
      · exact hsupp x hx' y hy' (hr5 x hx' y hy' hUx hVx hUy hVy).1
      · exact hsupp x hx' y hy' (hr5 y hy' x hx' hUy hVy hUx hVx).2
    · rfl
  linarith

/-- Symmetric perturbation built from a vector `v : Fin P_pos.length → ℝ` on unordered edge list `P_pos`. -/
def symmPerturb (P_pos : List (ℕ × ℕ)) (v : Fin P_pos.length → ℝ) (x y : ℕ) : ℝ :=
  ∑ idx : Fin P_pos.length,
    if (P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x)
    then v idx else 0

private lemma symmPerturb_symm (P_pos : List (ℕ × ℕ)) (v : Fin P_pos.length → ℝ) (x y : ℕ) :
    symmPerturb P_pos v x y = symmPerturb P_pos v y x := by
  unfold symmPerturb; apply Finset.sum_congr rfl; intro idx _; split_ifs <;> tauto

private lemma symmPerturb_at_edge {P_pos : List (ℕ × ℕ)} (hnodup : P_pos.Nodup)
    (hlt : ∀ e ∈ P_pos, e.1 < e.2) (v : Fin P_pos.length → ℝ) (idx0 : Fin P_pos.length) :
    symmPerturb P_pos v P_pos[idx0].1 P_pos[idx0].2 = v idx0 := by
  unfold symmPerturb
  rw [Finset.sum_eq_single idx0]
  · simp
  · intro idx _ hne
    have hlt0 := hlt P_pos[idx0] (List.getElem_mem idx0.isLt)
    have hlt1 := hlt P_pos[idx] (List.getElem_mem idx.isLt)
    have hpair_ne : P_pos[idx] ≠ P_pos[idx0] := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h))
    have hnot : ¬ ((P_pos[idx].1 = P_pos[idx0].1 ∧ P_pos[idx].2 = P_pos[idx0].2) ∨
        (P_pos[idx].1 = P_pos[idx0].2 ∧ P_pos[idx].2 = P_pos[idx0].1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hpair_ne (Prod.ext h1 h2)
      · omega
    split_ifs with hc
    · exact absurd hc hnot
    · rfl
  · intro h; exact absurd (Finset.mem_univ idx0) h

private lemma cut_linear (n : ℕ) (w₁ w₂ : ℕ → ℕ → ℝ) (t : ℝ) (U : ℕ) :
    cut n (fun x y => w₁ x y + t * w₂ x y) U = cut n w₁ U + t * cut n w₂ U := by
  unfold cut
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  split_ifs <;> ring

/-- Cut-edge incidence indicator on an unordered pair `e = (a, b)`: `1` iff `U` separates `a` and `b`. -/
def edgeCutInd (U : ℕ) (e : ℕ × ℕ) : ℝ :=
  if U.testBit e.1 ≠ U.testBit e.2 then 1 else 0

private lemma cut_symmPerturb_eq {n : ℕ} {P_pos : List (ℕ × ℕ)}
    (hbounds : ∀ e ∈ P_pos, e.1 < e.2 ∧ e.2 < n)
    (v : Fin P_pos.length → ℝ) (U : ℕ) :
    cut n (symmPerturb P_pos v) U = ∑ idx : Fin P_pos.length, edgeCutInd U P_pos[idx] * v idx := by
  unfold cut symmPerturb
  -- Swap sums over (x, y) and idx!
  have h1 : ∀ x y : ℕ,
      (if ind U x y = true then ∑ idx : Fin P_pos.length,
        if (P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x) then v idx else 0 else 0) =
      ∑ idx : Fin P_pos.length,
        if ind U x y = true ∧ ((P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x))
        then v idx else 0 := by
    intro x y; by_cases h : ind U x y = true <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : (∑ y ∈ range n, ∑ x ∈ range n, ∑ idx : Fin P_pos.length,
      if ind U x y = true ∧ ((P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x))
      then v idx else 0) =
      ∑ idx : Fin P_pos.length, ∑ x ∈ range n, ∑ y ∈ range n,
        if ind U x y = true ∧ ((P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x))
        then v idx else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ range n,
        (∑ y ∈ range n, ∑ idx : Fin P_pos.length,
          if ind U x y = true ∧ ((P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x))
          then v idx else 0) =
        ∑ idx : Fin P_pos.length, ∑ y ∈ range n,
          if ind U x y = true ∧ ((P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x))
          then v idx else 0 := fun x _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [h2]
  apply Finset.sum_congr rfl; intro idx _
  have hb := hbounds P_pos[idx] (List.getElem_mem idx.isLt)
  set a := P_pos[idx].1
  set b := P_pos[idx].2
  have ha_lt : a < n := lt_trans hb.1 hb.2
  have hb_lt : b < n := hb.2
  have hab : a ≠ b := ne_of_lt hb.1
  -- Evaluate double sum over x ∈ range n, y ∈ range n: only (a, b) and (b, a) match!
  have hsum_xy : (∑ x ∈ range n, ∑ y ∈ range n,
      if ind U x y = true ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) then v idx else 0) =
      (if ind U a b = true then v idx else 0) + (if ind U b a = true then v idx else 0) := by
    have hpair_sub : ({a, b} : Finset ℕ) ⊆ range n := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hpair_sub]
    · rw [Finset.sum_pair hab]
      congr 1
      · rw [Finset.sum_eq_single b]
        · simp [hab.symm]
        · intro y _ hyb
          have hnot : ¬ ((a = a ∧ b = y) ∨ (a = y ∧ b = a)) := by
            rintro (⟨_, h2⟩ | ⟨_, h2⟩); exact hyb h2.symm; exact hab h2.symm
          split_ifs with hc
          · exact absurd hc.2 hnot
          · rfl
        · intro h; exact absurd (Finset.mem_range.mpr hb_lt) h
      · rw [Finset.sum_eq_single a]
        · simp [hab]
        · intro y _ hya
          have hnot : ¬ ((a = b ∧ b = y) ∨ (a = y ∧ b = b)) := by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩); exact hab h1; exact hya h1.symm
          split_ifs with hc
          · exact absurd hc.2 hnot
          · rfl
        · intro h; exact absurd (Finset.mem_range.mpr ha_lt) h
    · intro x _ hxnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      apply Finset.sum_eq_zero; intro y _
      have hnot : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hxnot.1 h1.symm; exact hxnot.2 h2.symm
      simp [hnot]
  rw [hsum_xy]
  unfold edgeCutInd ind
  cases U.testBit a <;> cases U.testBit b <;> simp

/-- **Signed-Ideal Birkhoff–PQ–Stiemke Non-Uniqueness Theorem (Works WITH Arbitrary Min-Cut Ties!):**
Given `hR : EI065Cert.Realizes n r w₀`, a duplicate-free list `P_pos` of strictly positive
unordered edges (`e.1 < e.2 < n`, `0 < w₀ e.1 e.2`), and a spanning basis `B_cuts` of active
min-cuts such that EVERY min-cut `U < 2 ^ n` (`cut n w₀ U = r (col U)`) has its incidence row
`edgeCutInd U` in the `ℝ`-linear span of `{edgeCutInd V | V ∈ B_cuts}`, **AND** the explicit
non-degeneracy rank-deficit hypothesis `B_cuts.length < P_pos.length` (`d_I^(P) ≥ 1`) holds:
Then there exists a **nonzero** symmetric perturbation `δ` supported on `P_pos` and an explicit
radius `ε > 0` such that for ALL `t ∈ (-ε, ε)`, `w₀ + t • δ` realizes `r` identically
(preserving all `64` entropies and all min-cuts `U < 2 ^ n` of `w₀`), with distinct weight matrices
for distinct `t`! -/
theorem bipolar_pq_stiemke_nonunique {n : ℕ} (hn : 6 ≤ n) {r : ℕ → ℝ} {w₀ : ℕ → ℕ → ℝ}
    (hR : Realizes n r w₀)
    (P_pos : List (ℕ × ℕ)) (hnodup : P_pos.Nodup)
    (hbounds : ∀ e ∈ P_pos, e.1 < e.2 ∧ e.2 < n)
    (hpos : ∀ e ∈ P_pos, 0 < w₀ e.1 e.2)
    (B_cuts : List ℕ)
    (hspan : ∀ U < 2 ^ n, cut n w₀ U = r (col U) →
      ∃ c : Fin B_cuts.length → ℝ, ∀ idx : Fin P_pos.length,
        edgeCutInd U P_pos[idx] = ∑ k : Fin B_cuts.length, c k * edgeCutInd B_cuts[k] P_pos[idx])
    (hdeficit : B_cuts.length < P_pos.length) :
    ∃ (δ : ℕ → ℕ → ℝ) (ε : ℝ),
      0 < ε ∧
      (∀ x y, δ x y = δ y x) ∧
      (∃ x < n, ∃ y < n, δ x y ≠ 0) ∧
      (∀ t : ℝ, |t| < ε → Realizes n r (fun x y => w₀ x y + t * δ x y) ∧
        ∀ U < 2 ^ n, cut n w₀ U = r (col U) → cut n (fun x y => w₀ x y + t * δ x y) U = r (col U)) := by
  classical
  -- Step 1: Linear map L : (Fin P_pos.length → ℝ) →ₗ[ℝ] (Fin B_cuts.length → ℝ) has nontrivial kernel!
  let L : (Fin P_pos.length → ℝ) →ₗ[ℝ] (Fin B_cuts.length → ℝ) := {
    toFun := fun v k => ∑ idx : Fin P_pos.length, edgeCutInd B_cuts[k] P_pos[idx] * v idx
    map_add' := fun v1 v2 => by
      funext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c v => by
      funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro idx _; ring }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (Fin P_pos.length → ℝ) = P_pos.length := by
      simp
    have hcod : Module.finrank ℝ (LinearMap.range L) ≤ B_cuts.length := by
      have h1 := Submodule.finrank_le (LinearMap.range L)
      simpa [Module.finrank_pi] using h1
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  -- Step 2: Build symmetric perturbation δ = symmPerturb P_pos v!
  let δ := symmPerturb P_pos v
  have hδ_symm : ∀ x y, δ x y = δ y x := symmPerturb_symm P_pos v
  -- δ is nonzero on some edge of P_pos!
  have hv_coord : ∃ idx0 : Fin P_pos.length, v idx0 ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  obtain ⟨idx0, hidx0_ne⟩ := hv_coord
  have hδ_ne : ∃ x < n, ∃ y < n, δ x y ≠ 0 := by
    have hb0 := hbounds P_pos[idx0] (List.getElem_mem idx0.isLt)
    refine ⟨P_pos[idx0].1, lt_trans hb0.1 hb0.2, P_pos[idx0].2, hb0.2, ?_⟩
    change symmPerturb P_pos v P_pos[idx0].1 P_pos[idx0].2 ≠ 0
    rw [symmPerturb_at_edge hnodup (fun e he => (hbounds e he).1) v idx0]
    exact hidx0_ne
  -- Step 3: cut n δ U = 0 on EVERY min-cut U < 2^n!
  have hcut_zero_min : ∀ U < 2 ^ n, cut n w₀ U = r (col U) → cut n δ U = 0 := by
    intro U hU hmin
    rw [cut_symmPerturb_eq hbounds v U]
    obtain ⟨c, hc⟩ := hspan U hU hmin
    simp_rw [hc, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro k _
    have hk0 : (L v) k = 0 := congrFun (LinearMap.mem_ker.mp hv_mem) k
    have hfactor : (∑ idx : Fin P_pos.length, c k * edgeCutInd B_cuts[k] P_pos[idx] * v idx) =
        c k * (L v) k := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro idx _; ring
    rw [hfactor, hk0, mul_zero]
  -- Step 4: Choose explicit radius ε > 0 from min positive edge weight & min non-minimal cut gap!
  let M : ℝ := 1 + ∑ idx : Fin P_pos.length, |v idx|
  have hM_pos : 0 < M := by
    have : (0 : ℝ) ≤ ∑ idx : Fin P_pos.length, |v idx| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hcut_bound : ∀ U : ℕ, |cut n δ U| ≤ M := by
    intro U
    rw [cut_symmPerturb_eq hbounds v U]
    calc |∑ idx : Fin P_pos.length, edgeCutInd U P_pos[idx] * v idx|
        ≤ ∑ idx : Fin P_pos.length, |edgeCutInd U P_pos[idx] * v idx| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ idx : Fin P_pos.length, |v idx| := by
          apply Finset.sum_le_sum; intro idx _
          unfold edgeCutInd; split_ifs <;> simp
      _ ≤ M := by simp [M]
  -- Candidate positive radii: {1} ∪ {w₀ e / M | e ∈ P_pos} ∪ {(cut w₀ U - r(col U)) / M | U < 2^n, non-min}
  let radEdges : Finset ℝ := Finset.univ.image fun idx : Fin P_pos.length =>
    w₀ P_pos[idx].1 P_pos[idx].2 / M
  let nonMin : Finset ℕ := (Finset.range (2 ^ n)).filter fun U => r (col U) < cut n w₀ U
  let radCuts : Finset ℝ := nonMin.image fun U => (cut n w₀ U - r (col U)) / M
  let rads : Finset ℝ := insert 1 (radEdges ∪ radCuts)
  have hrads_ne : rads.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let ε : ℝ := rads.min' hrads_ne
  have hε_pos : 0 < ε := by
    have hmem := Finset.min'_mem rads hrads_ne
    simp only [rads, Finset.mem_insert, Finset.mem_union, radEdges, radCuts, Finset.mem_image,
      Finset.mem_univ, true_and, nonMin, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with h1 | ⟨idx, h2⟩ | ⟨U, ⟨_, hlt⟩, h3⟩
    · linarith
    · change 0 < rads.min' hrads_ne; rw [← h2]
      exact div_pos (hpos P_pos[idx] (List.getElem_mem idx.isLt)) hM_pos
    · change 0 < rads.min' hrads_ne; rw [← h3]
      exact div_pos (by linarith) hM_pos
  refine ⟨δ, ε, hε_pos, hδ_symm, hδ_ne, ?_⟩
  -- Step 5: Verify Realizes n r (w₀ + t * δ) for every |t| < ε!
  intro t ht
  have hε_edge : ∀ idx : Fin P_pos.length, ε ≤ w₀ P_pos[idx].1 P_pos[idx].2 / M := fun idx =>
    Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩)))
  have hε_cut : ∀ U ∈ nonMin, ε ≤ (cut n w₀ U - r (col U)) / M := fun U hU =>
    Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨U, hU, rfl⟩)))
  -- Helper: cut n w U only depends on U % 2^n!
  have hcut_mod : ∀ (w : ℕ → ℕ → ℝ) (U : ℕ), cut n w (U % 2 ^ n) = cut n w U := by
    intro w U; unfold cut
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    have hx' : x < n := Finset.mem_range.mp hx
    have hy' : y < n := Finset.mem_range.mp hy
    simp only [ind, Nat.testBit_mod_two_pow, hx', hy', decide_true, Bool.true_and]
    rfl
  have hcol_mod : ∀ U : ℕ, 6 ≤ n → col (U % 2 ^ n) = col U := by
    intro U hn; unfold col
    have hdvd : 64 ∣ 2 ^ n := by
      have : 2 ^ 6 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn
      simpa using this
    exact Nat.mod_mod_of_dvd U hdvd
  refine ⟨?_, fun U hU hmin => by rw [cut_linear, hcut_zero_min U hU hmin, mul_zero, add_zero, hmin]⟩
  constructor
  · -- nonneg: w₀ x y + t * δ x y ≥ 0
    intro x y
    by_cases hmem : ∃ idx : Fin P_pos.length,
        (P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x)
    · obtain ⟨idx, hpair⟩ := hmem
      have hδ_eq : δ x y = v idx := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
          exact symmPerturb_at_edge hnodup (fun e he => (hbounds e he).1) v idx
        · rw [hδ_symm, ← h1, ← h2]
          exact symmPerturb_at_edge hnodup (fun e he => (hbounds e he).1) v idx
      have hw_eq : w₀ x y = w₀ P_pos[idx].1 P_pos[idx].2 := by
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2]
        · rw [hR.symm, ← h1, ← h2]
      have hv_le : |v idx| ≤ M := by
        have h1 : |v idx| ≤ ∑ i : Fin P_pos.length, |v i| :=
          Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ idx)
        simp only [M]; linarith
      have hεe := hε_edge idx
      have habs : |t * v idx| ≤ w₀ P_pos[idx].1 P_pos[idx].2 := by
        rw [abs_mul]
        have h1 : |t| * |v idx| ≤ ε * M :=
          mul_le_mul (le_of_lt ht) hv_le (abs_nonneg _) (le_of_lt hε_pos)
        have h2 : ε * M ≤ w₀ P_pos[idx].1 P_pos[idx].2 := by
          have := mul_le_mul_of_nonneg_right hεe (le_of_lt hM_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at this
        linarith
      rw [hδ_eq, hw_eq]
      linarith [neg_abs_le (t * v idx)]
    · -- (x, y) not in P_pos -> δ x y = 0!
      have hδ0 : δ x y = 0 := by
        unfold δ symmPerturb
        apply Finset.sum_eq_zero; intro idx _
        have hnot : ¬ ((P_pos[idx].1 = x ∧ P_pos[idx].2 = y) ∨ (P_pos[idx].1 = y ∧ P_pos[idx].2 = x)) :=
          fun h => hmem ⟨idx, h⟩
        split_ifs with hc
        · exact absurd hc hnot
        · rfl
      rw [hδ0, mul_zero, add_zero]
      exact hR.nonneg x y
  · -- symm
    intro x y; rw [hR.symm x y, hδ_symm x y]
  · -- lower: for every U, reduce to U0 = U % 2^n < 2^n (same cut, same col since 6 ≤ n)!
    intro U
    let U0 := U % 2 ^ n
    have hU0_lt : U0 < 2 ^ n := Nat.mod_lt U (Nat.two_pow_pos n)
    have hcol : col U0 = col U := hcol_mod U hn
    rw [cut_linear, ← hcut_mod w₀ U, ← hcut_mod δ U, ← hcol]
    have hlo0 : r (col U0) ≤ cut n w₀ U0 := hR.lower U0
    by_cases heq : cut n w₀ U0 = r (col U0)
    · rw [hcut_zero_min U0 hU0_lt heq, mul_zero, add_zero, heq]
    · have hlt : r (col U0) < cut n w₀ U0 := lt_of_le_of_ne hlo0 (Ne.symm heq)
      have hmem : U0 ∈ nonMin := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hU0_lt, hlt⟩
      have hεc := hε_cut U0 hmem
      have habs : |t * cut n δ U0| ≤ cut n w₀ U0 - r (col U0) := by
        rw [abs_mul]
        have h1 : |t| * |cut n δ U0| ≤ ε * M :=
          mul_le_mul (le_of_lt ht) (hcut_bound U0) (abs_nonneg _) (le_of_lt hε_pos)
        have h2 : ε * M ≤ cut n w₀ U0 - r (col U0) := by
          have := mul_le_mul_of_nonneg_right hεc (le_of_lt hM_pos)
          rwa [div_mul_cancel₀ _ (ne_of_gt hM_pos)] at this
        linarith
      linarith [neg_abs_le (t * cut n δ U0)]
  · -- attained: every Z < 64 has min-cut U of w₀; U0 = U % 2^n stays exact min-cut!
    intro Z hZ
    obtain ⟨U, hcolU, hcutU⟩ := hR.attained Z hZ
    let U0 := U % 2 ^ n
    have hU0_lt : U0 < 2 ^ n := Nat.mod_lt U (Nat.two_pow_pos n)
    have hcol0 : col U0 = Z := (hcol_mod U hn).trans hcolU
    have hcut0 : cut n w₀ U0 = r (col U0) := by rw [hcut_mod w₀ U, hcol0, hcutU]
    refine ⟨U0, hcol0, ?_⟩
    rw [cut_linear, hcut_zero_min U0 hU0_lt hcut0, mul_zero, add_zero, hcut0, hcol0]

/-- **Necessity of the Non-Degeneracy Hypothesis `d_I^(P) ≥ 1`:**
On a rigid single-Bell-pair realization `w(0, 1) = 1` (all other edges `0`, `|P_pos| = 1`,
`rank = 1`, `d_I^(P) = 0`), ANY realization `w` of the same 6-party entropy vector on `n = 6`
vertices is uniquely forced to have `w 0 1 = 1` and all other off-diagonal weights `0`! -/
theorem bipolar_pq_stiemke_requires_rank_deficit :
    let r : ℕ → ℝ := fun Z => if Z.testBit 0 ≠ Z.testBit 1 then 1 else 0
    ∀ w : ℕ → ℕ → ℝ, Realizes 6 r w →
      w 0 1 = 1 ∧ ∀ x < 6, ∀ y < 6, x ≠ y → (x, y) ≠ (0, 1) → (x, y) ≠ (1, 0) → w x y = 0 := by
  intro r w hR
  -- Every singleton k ∈ {2, 3, 4, 5} has r (2^k) = 0, forcing all incident edges to 0!
  have hcut_eq_0 : ∀ U : ℕ, cut 6 w U = 0 →
      ∀ x < 6, ∀ y < 6, U.testBit x = true → U.testBit y = false → w x y = 0 := by
    intro U h0 x hx y hy hUx hUy
    have hle : w x y ≤ cut 6 w U := by
      unfold cut
      have h1 : (∑ y' ∈ range 6, if ind U x y' then w x y' else 0) ≤
          ∑ x' ∈ range 6, ∑ y' ∈ range 6, if ind U x' y' then w x' y' else 0 :=
        Finset.single_le_sum (f := fun x' => ∑ y' ∈ range 6, if ind U x' y' then w x' y' else 0)
          (fun x' _ => Finset.sum_nonneg fun y' _ => by
            split_ifs; exact hR.nonneg x' y'; exact le_rfl) (Finset.mem_range.mpr hx)
      have h2 : (if ind U x y then w x y else 0) ≤ ∑ y' ∈ range 6, if ind U x y' then w x y' else 0 :=
        Finset.single_le_sum (f := fun y' => if ind U x y' then w x y' else 0)
          (fun y' _ => by split_ifs; exact hR.nonneg x y'; exact le_rfl)
          (Finset.mem_range.mpr hy)
      have hind : ind U x y = true := by simp [ind, hUx, hUy]
      simp only [hind, ↓reduceIte] at h2
      linarith
    linarith [hR.nonneg x y]
  have hzero_other : ∀ x < 6, ∀ y < 6, x ≠ y → (x, y) ≠ (0, 1) → (x, y) ≠ (1, 0) → w x y = 0 := by
    intro x hx y hy hxy h01 h10
    -- Either x ≥ 2 or y ≥ 2!
    by_cases hx2 : 2 ≤ x
    · obtain ⟨U, hcol, hcutU⟩ := hR.attained (2 ^ x) (by
        have : 2 ^ x < 2 ^ 6 := Nat.pow_lt_pow_right (by omega) hx; omega)
      have hr0 : r (2 ^ x) = 0 := by
        have h0 : (2 ^ x).testBit 0 = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        have h1 : (2 ^ x).testBit 1 = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        simp only [r, h0, h1, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hr0] at hcutU
      have hUx : U.testBit x = true := by
        have hmod : (U % 64).testBit x = U.testBit x := by
          have : (64 : ℕ) = 2 ^ 6 := rfl
          rw [this, Nat.testBit_mod_two_pow]; simp [hx]
        rw [← hmod]; change (col U).testBit x = true; rw [hcol, Nat.testBit_two_pow]; simp
      have hUy : U.testBit y = false := by
        have hmod : (U % 64).testBit y = U.testBit y := by
          have : (64 : ℕ) = 2 ^ 6 := rfl
          rw [this, Nat.testBit_mod_two_pow]; simp [hy]
        rw [← hmod]; change (col U).testBit y = false; rw [hcol, Nat.testBit_two_pow]; exact decide_eq_false hxy
      exact hcut_eq_0 U hcutU x hx y hy hUx hUy
    · have hnot01 : ¬ (x = 0 ∧ y = 1) := fun ⟨h1, h2⟩ => h01 (Prod.ext h1 h2)
      have hnot10 : ¬ (x = 1 ∧ y = 0) := fun ⟨h1, h2⟩ => h10 (Prod.ext h1 h2)
      have hy2 : 2 ≤ y := by omega
      rw [hR.symm x y]
      obtain ⟨U, hcol, hcutU⟩ := hR.attained (2 ^ y) (by
        have : 2 ^ y < 2 ^ 6 := Nat.pow_lt_pow_right (by omega) hy; omega)
      have hr0 : r (2 ^ y) = 0 := by
        have h0 : (2 ^ y).testBit 0 = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        have h1 : (2 ^ y).testBit 1 = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        simp only [r, h0, h1, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [hr0] at hcutU
      have hUy : U.testBit y = true := by
        have hmod : (U % 64).testBit y = U.testBit y := by
          have : (64 : ℕ) = 2 ^ 6 := rfl
          rw [this, Nat.testBit_mod_two_pow]; simp [hy]
        rw [← hmod]; change (col U).testBit y = true; rw [hcol, Nat.testBit_two_pow]; simp
      have hUx : U.testBit x = false := by
        have hmod : (U % 64).testBit x = U.testBit x := by
          have : (64 : ℕ) = 2 ^ 6 := rfl
          rw [this, Nat.testBit_mod_two_pow]; simp [hx]
        rw [← hmod]; change (col U).testBit x = false; rw [hcol, Nat.testBit_two_pow]; exact decide_eq_false hxy.symm
      exact hcut_eq_0 U hcutU y hy x hx hUy hUx
  refine ⟨?_, hzero_other⟩
  -- For Z = 1 (terminal 0 only), cut 6 w U = w 0 1 = r 1 = 1!
  obtain ⟨U, hcol, hcutU⟩ := hR.attained 1 (by omega)
  have hr1 : r 1 = 1 := by
    have h10 : (1 : ℕ).testBit 0 = true := by decide
    have h11 : (1 : ℕ).testBit 1 = false := by decide
    simp only [r, h10, h11, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
  rw [hr1] at hcutU
  have hU0 : U.testBit 0 = true := by
    have hmod : (U % 64).testBit 0 = U.testBit 0 := by
      have : (64 : ℕ) = 2 ^ 6 := rfl
      rw [this, Nat.testBit_mod_two_pow]; simp
    rw [← hmod]; change (col U).testBit 0 = true; rw [hcol]; decide
  have hU1 : U.testBit 1 = false := by
    have hmod : (U % 64).testBit 1 = U.testBit 1 := by
      have : (64 : ℕ) = 2 ^ 6 := rfl
      rw [this, Nat.testBit_mod_two_pow]; simp
    rw [← hmod]; change (col U).testBit 1 = false; rw [hcol]; decide
  have hcut_val : cut 6 w U = w 0 1 := by
    unfold cut
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · simp [ind, hU0, hU1]
      · intro y hy hy1
        have hy' : y < 6 := Finset.mem_range.mp hy
        by_cases hy0 : y = 0
        · subst hy0; simp [ind]
        · split_ifs
          · exact hzero_other 0 (by omega) y hy' (Ne.symm hy0) (by intro h; exact hy1 (congrArg Prod.snd h))
              (by intro h; exact absurd (congrArg Prod.fst h) (by omega))
          · rfl
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro x hx hx0
      have hx' : x < 6 := Finset.mem_range.mp hx
      apply Finset.sum_eq_zero; intro y hy
      have hy' : y < 6 := Finset.mem_range.mp hy
      by_cases hxy : x = y
      · subst hxy; simp [ind]
      · by_cases h10 : x = 1 ∧ y = 0
        · rcases h10 with ⟨rfl, rfl⟩; simp [ind, hU1, hU0]
        · split_ifs
          · exact hzero_other x hx' y hy' hxy (by intro h; exact hx0 (congrArg Prod.fst h))
              (by intro h; exact h10 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
          · rfl
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  linarith

end BirkhoffPQStiemke

end Emergence.Reconstruction.BipolarPQStiemke
