module

public import Emergence.Reconstruction.EI065Cert
public import Emergence.Reconstruction.Q4b.K3RankDeficit
public import Emergence.Counts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Submodular-Crossing Zeroing (`R5`), Arbitrary-`n` Active-Row Identity, Arbitrary-`k` `Q4b` Rank-Deficit Theory, and Contraction Tie-Forcing

Machine-checked Lean 4 formalization of the Phase XXVII reconstruction & contraction-duality
theorems:

1. **Rule `R5` Exact Crossing-Edge Zeroing over `ℝ` (`ind_submod_eq`, `cut_submod_eq`,
   `ei065_r5_crossing_zero`):**
   Directly for `EI065Cert.Realizes n r w` over `ℝ` (arbitrary vertex count `n`), whenever two
   tight min-cuts `U, V` saturate submodularity `r(col U) + r(col V) = r(col U ||| col V) +
   r(col U &&& col V)`:
   - both `U ||| V` and `U &&& V` are automatically tight min-cuts (Rule `R3`), AND
   - EVERY crossing edge `(x, y)` with `x ∈ U \ V` and `y ∈ V \ U` satisfies `w x y = 0` and
     `w y x = 0` uniformly across T–T, T–B, and B–B edges!

2. **Arbitrary-`n` Active-Row Identity & Arbitrary-`k` `Q4b` Rank-Deficit Non-Uniqueness
   (`cut_crossing_row_identity`, `q4b_submod_sat_row_identity`, `q4b_zero_mi_row_identity`,
   `q4b_zero_mi_row_identity_compl`, `q4b_rank_deficit_nonunique_of_row_deps`,
   `q4b_zero_mi_rank_deficit_nonunique`, `q4b_support_unlock_nonunique`):**
   - On any tie-free `Q4b.Realizes k S w₀` realization over `ℝ` (arbitrary `k : ℕ`):
     - Every saturated submodular split quadruple `(i, j) → (u, v)` forces the active min-cut
       selector identities `B₀ u = B₀ i ||| B₀ j`, `B₀ v = B₀ i &&& B₀ j`, and the exact row
       identity `χ(i, p) + χ(j, p) = χ(u, p) + χ(v, p)` on every strictly positive edge `p`.
     - Every saturated disjoint zero-mutual-information pair `(i, j) → u` (`X_i ∩ X_j = ∅`,
       `S_i + S_j = S_u`) forces `B₀ u = B₀ i ||| B₀ j` and the exact row identity
       `χ(i, p) + χ(j, p) = χ(u, p)` on every strictly positive edge `p`.
   - Consequently, if `elim ⊆ Fin 31` is a set of redundant active-cut rows whose remaining
     complement satisfies `31 - elim.card < P_pos.length`, then linear-algebra rank-nullity
     (`Module.finrank`) produces a nonzero kernel perturbation and proves unconditional
     non-uniqueness over `ℝ` (discharging `reports/phase18/ZERO_MI_LEMMA_DOSSIER.md`!).
   - `q4b_support_unlock_nonunique`: Any one-sided positive kernel vector `v` unlocking a single
     zero edge `e₀` (`w₀ e₀ = 0`, `0 < v e₀`) on a tie-free realization yields inequivalent
     realizations over `ℝ`.

3. **Complementary-Slackness Tie-Forcing Law (`contraction_tight_forces_level_cut_tight`,
   `contraction_interior_value_forces_cut_tie`):**
   Given ANY scale-`k` (`0 < k`) integer contraction certificate `C : Counts.Cert L R a b' D k`
   and ANY RT graph `g` achieving equality `∑ j, b' j * g.entropy (R j) = ∑ i, a i * g.entropy (L i)`
   with minimizing `D`-covered bulk cuts `bulk`:
   - EVERY level-set bulk cut `U_{j, s} = {v : s < C.value (word v) j}` (`s < k * b' j`) is an
     EXACT minimum cut for `R j`;
   - Therefore, any bulk vertex `v₀` attaining a strictly interior contraction value
     `0 < C.value (word v₀) j < k * b' j` unconditionally forces at least TWO distinct minimum cuts
     for `R j` (forbidding tie-freeness!).

**Scope Boundary:** Like `K3RankDeficit`, the rank-deficit non-uniqueness theorems require strict
tie-freeness (`hstrict`) and do NOT claim universal non-uniqueness across exceptional tied or
sparse strata. -/

@[expose] public section
namespace Emergence.Reconstruction.SubmodularCrossing

open Finset
open scoped BigOperators

/-! ## Section 1 · Rule `R5` Crossing-Edge Zeroing for `EI065Cert` over `ℝ` -/

section RuleR5

open Emergence.Reconstruction.EI065Cert

/-- Pointwise exact submodular excess identity for the directed cut indicator `a && !c`. -/
lemma ind_submod_eq (a b c d : Bool) (v : ℝ) :
    ((if a && !c then v else 0) + (if b && !d then v else 0)) -
      ((if (a || b) && !(c || d) then v else 0) + (if (a && b) && !(c && d) then v else 0)) =
      if (a && !b && !c && d) || (!a && b && c && !d) then v else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp

/-- Exact submodular defect of `EI065Cert.cut n w` equals the total weight of directed crossing
edges between `U \ V` and `V \ U`. -/
theorem cut_submod_eq (n : ℕ) (w : ℕ → ℕ → ℝ) (U V : ℕ) :
    cut n w U + cut n w V - (cut n w (U ||| V) + cut n w (U &&& V)) =
      ∑ x ∈ range n, ∑ y ∈ range n,
        if (U.testBit x && !V.testBit x && !U.testBit y && V.testBit y) ||
           (!U.testBit x && V.testBit x && U.testBit y && !V.testBit y)
        then w x y else 0 := by
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [ind, Nat.testBit_or, Nat.testBit_and]
  exact ind_submod_eq (U.testBit x) (V.testBit x) (U.testBit y) (V.testBit y) (w x y)

/-- **Rule `R5` Crossing-Edge Zeroing Theorem (`EI065Cert.Realizes` over `ℝ`):**
Whenever `U` and `V` are tight min-cuts of `w` saturating submodularity
`r (col U) + r (col V) = r (col U ||| col V) + r (col U &&& col V)`:
1. `U ||| V` and `U &&& V` are both tight min-cuts (Rule `R3`), AND
2. EVERY crossing edge `(x, y)` (`x < n, y < n`, `x ∈ U \ V`, `y ∈ V \ U`) has `w x y = 0` and
   `w y x = 0` (uniformly covering T–T, T–B, and B–B edges!). -/
theorem ei065_r5_crossing_zero {n : ℕ} {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (hR : Realizes n r w) {U V : ℕ}
    (hU : cut n w U = r (col U))
    (hV : cut n w V = r (col V))
    (hsat : r (col U) + r (col V) = r (col U ||| col V) + r (col U &&& col V)) :
    cut n w (U ||| V) = r (col (U ||| V)) ∧
    cut n w (U &&& V) = r (col (U &&& V)) ∧
    ∀ x < n, ∀ y < n,
      U.testBit x = true → V.testBit x = false →
      U.testBit y = false → V.testBit y = true →
      w x y = 0 ∧ w y x = 0 := by
  have hlo1 : r (col (U ||| V)) ≤ cut n w (U ||| V) := hR.lower (U ||| V)
  have hlo2 : r (col (U &&& V)) ≤ cut n w (U &&& V) := hR.lower (U &&& V)
  have hsub := cut_submod n w hR.nonneg U V
  rw [col_or] at hlo1
  rw [col_and] at hlo2
  have heq1 : cut n w (U ||| V) = r (col (U ||| V)) := by rw [col_or]; linarith
  have heq2 : cut n w (U &&& V) = r (col (U &&& V)) := by rw [col_and]; linarith
  refine ⟨heq1, heq2, fun x hx y hy hUx hVx hUy hVy => ?_⟩
  have hzero_sum :
      (∑ a ∈ range n, ∑ b ∈ range n,
        if (U.testBit a && !V.testBit a && !U.testBit b && V.testBit b) ||
           (!U.testBit a && V.testBit a && U.testBit b && !V.testBit b)
        then w a b else 0) = 0 := by
    rw [← cut_submod_eq]
    rw [col_or] at heq1; rw [col_and] at heq2
    linarith
  have hterm_nn : ∀ a ∈ range n, 0 ≤ ∑ b ∈ range n,
      if (U.testBit a && !V.testBit a && !U.testBit b && V.testBit b) ||
         (!U.testBit a && V.testBit a && U.testBit b && !V.testBit b)
      then w a b else 0 := fun a _ =>
    sum_nonneg fun b _ => by split_ifs <;> [exact hR.nonneg a b; exact le_rfl]
  have hrow := (sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero_sum x (mem_range.mpr hx)
  have hcell_nn : ∀ b ∈ range n, 0 ≤
      (if (U.testBit x && !V.testBit x && !U.testBit b && V.testBit b) ||
          (!U.testBit x && V.testBit x && U.testBit b && !V.testBit b)
       then w x b else 0) := fun b _ => by split_ifs <;> [exact hR.nonneg x b; exact le_rfl]
  have hcell := (sum_eq_zero_iff_of_nonneg hcell_nn).mp hrow y (mem_range.mpr hy)
  simp only [hUx, hVx, hUy, hVy, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
    Bool.true_or, ↓reduceIte] at hcell
  exact ⟨hcell, by rw [hR.symm y x]; exact hcell⟩

/-- General arbitrary-`n` active-row linear identity on strictly positive edges whenever
`cut n w U + cut n w V = cut n w (U ||| V) + cut n w (U &&& V)`. -/
theorem cut_crossing_row_identity {n : ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ x y, 0 ≤ w x y)
    {U V : ℕ} (hsat : cut n w U + cut n w V = cut n w (U ||| V) + cut n w (U &&& V))
    {x y : ℕ} (hx : x < n) (hy : y < n) (hpos : 0 < w x y) :
    ((if ind U x y then (1 : ℝ) else 0) + (if ind V x y then 1 else 0)) =
      ((if ind (U ||| V) x y then 1 else 0) + (if ind (U &&& V) x y then 1 else 0)) := by
  have hzero_sum :
      (∑ a ∈ range n, ∑ b ∈ range n,
        if (U.testBit a && !V.testBit a && !U.testBit b && V.testBit b) ||
           (!U.testBit a && V.testBit a && U.testBit b && !V.testBit b)
        then w a b else 0) = 0 := by
    rw [← cut_submod_eq]; linarith
  have hterm_nn : ∀ a ∈ range n, 0 ≤ ∑ b ∈ range n,
      if (U.testBit a && !V.testBit a && !U.testBit b && V.testBit b) ||
         (!U.testBit a && V.testBit a && U.testBit b && !V.testBit b)
      then w a b else 0 := fun a _ =>
    sum_nonneg fun b _ => by split_ifs <;> [exact hw a b; exact le_rfl]
  have hrow := (sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero_sum x (mem_range.mpr hx)
  have hcell_nn : ∀ b ∈ range n, 0 ≤
      (if (U.testBit x && !V.testBit x && !U.testBit b && V.testBit b) ||
          (!U.testBit x && V.testBit x && U.testBit b && !V.testBit b)
       then w x b else 0) := fun b _ => by split_ifs <;> [exact hw x b; exact le_rfl]
  have hcell := (sum_eq_zero_iff_of_nonneg hcell_nn).mp hrow y (mem_range.mpr hy)
  have hnot_cross : ((U.testBit x && !V.testBit x && !U.testBit y && V.testBit y) ||
      (!U.testBit x && V.testBit x && U.testBit y && !V.testBit y)) = false := by
    by_contra hc
    have ht : ((U.testBit x && !V.testBit x && !U.testBit y && V.testBit y) ||
        (!U.testBit x && V.testBit x && U.testBit y && !V.testBit y)) = true := by
      cases h : ((U.testBit x && !V.testBit x && !U.testBit y && V.testBit y) ||
          (!U.testBit x && V.testBit x && U.testBit y && !V.testBit y)) <;> simp_all
    simp [ht] at hcell; linarith
  simp only [ind, Nat.testBit_or, Nat.testBit_and]
  have haux : ∀ b1 b2 b3 b4 : Bool,
      ((b1 && !b2 && !b3 && b4) || (!b1 && b2 && b3 && !b4)) = false →
      ((if (b1 && !b3) = true then (1 : ℝ) else 0) + (if (b2 && !b4) = true then 1 else 0)) =
      ((if ((b1 || b2) && !(b3 || b4)) = true then 1 else 0) +
       (if ((b1 && b2) && !(b3 && b4)) = true then 1 else 0)) := by
    intro b1 b2 b3 b4; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp
  exact haux _ _ _ _ hnot_cross

end RuleR5

/-! ## Section 2 · Arbitrary-`k` `Q4b` Active-Row Identities & Zero-MI Rank-Deficit Non-Uniqueness -/

section Q4bSubmodRankDeficit

open Emergence.Reconstruction.Q4b Emergence.Reconstruction.Q4b.K3RankDeficit

/-- Pointwise undirected cut submodular excess identity for `Q4b.crosses`. -/
lemma q4b_xor_submod_eq (a b c d : Bool) (v : ℝ) :
    ((if a != c then v else 0) + (if b != d then v else 0)) -
      ((if (a || b) != (c || d) then v else 0) + (if (a && b) != (c && d) then v else 0)) =
      if (a && !b && !c && d) || (!a && b && c && !d) then 2 * v else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp <;> ring

private lemma pairs_nodup (k : ℕ) : (pairs k).Nodup := by
  unfold pairs
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun a b h => (Prod.mk.inj h).2)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij p hp1 hp2
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp1 hp2
    rcases hp1 with ⟨v1, _, rfl⟩
    rcases hp2 with ⟨v2, _, hEq⟩
    have hu := (Prod.mk.inj hEq).1
    simp only [List.getElem_range] at hu
    omega

/-- Bitwise OR/AND of interior masks under `2^k` stays `< 2^k`. -/
private lemma or_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) : (a ||| b) < 2 ^ k :=
  Nat.or_lt_two_pow ha hb

private lemma and_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) : (a &&& b) < 2 ^ k :=
  lt_of_le_of_lt Nat.and_le_left ha

/-- List sum of submodular excess for `Q4b.cut` over arbitrary vertex subsets. -/
private lemma list_cut_submod_eq (l : List (ℕ × ℕ)) (s₁ s₂ : ℕ → Bool) (w : ℕ → ℕ → ℝ) :
    ((l.map fun p => if s₁ p.1 != s₁ p.2 then w p.1 p.2 else 0).sum +
     (l.map fun p => if s₂ p.1 != s₂ p.2 then w p.1 p.2 else 0).sum) -
    ((l.map fun p => if (s₁ p.1 || s₂ p.1) != (s₁ p.2 || s₂ p.2) then w p.1 p.2 else 0).sum +
     (l.map fun p => if (s₁ p.1 && s₂ p.1) != (s₁ p.2 && s₂ p.2) then w p.1 p.2 else 0).sum) =
    (l.map fun p =>
      if (s₁ p.1 && !s₂ p.1 && !s₁ p.2 && s₂ p.2) || (!s₁ p.1 && s₂ p.1 && s₁ p.2 && !s₂ p.2)
      then 2 * w p.1 p.2 else 0).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hpt := q4b_xor_submod_eq (s₁ p.1) (s₂ p.1) (s₁ p.2) (s₂ p.2) (w p.1 p.2)
    linarith

private lemma list_sum_nonneg_eq_zero {α : Type*} (l : List α) (f : α → ℝ)
    (hnn : ∀ a ∈ l, 0 ≤ f a) (hsum : (l.map f).sum = 0) :
    ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => intro _ h; exact False.elim (List.not_mem_nil h)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have ha0 : 0 ≤ f a := hnn a (List.mem_cons_self ..)
    have hl0 : 0 ≤ (l.map f).sum := by
      have : ∀ x ∈ l.map f, (0 : ℝ) ≤ x := by
        intro x hx; rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact hnn b (List.mem_cons_of_mem a hb)
      exact List.sum_nonneg this
    have hfa : f a = 0 := by linarith
    have hlsum : (l.map f).sum = 0 := by linarith
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hbl
    · exact hfa
    · exact ih (fun c hc => hnn c (List.mem_cons_of_mem a hc)) hlsum b hbl

/-- Indicator value of whether edge `p` crosses active min-cut `i`. -/
def activeInd (B₀ : Fin 31 → ℕ) (i : Fin 31) (p : ℕ × ℕ) : ℝ :=
  if crosses (splits.getD i.1 []) (B₀ i) p then 1 else 0

/-- **Arbitrary-`k` Submodular-Saturation Active-Row Identity (`Q4b`):**
Given a tie-free `Q4b` realization `w₀` and a saturated submodular quadruple `(i, j, u, v)`
(`X_u = X_i ∪ X_j`, `X_v = X_i ∩ X_j`, `S_i + S_j = S_u + S_v`), we unconditionally obtain:
1. `B₀ u = B₀ i ||| B₀ j` and `B₀ v = B₀ i &&& B₀ j`, AND
2. On EVERY strictly positive edge `p ∈ pairs k` (`0 < w₀ p.1 p.2`),
   `activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p + activeInd B₀ v p`! -/
theorem q4b_submod_sat_row_identity {k : ℕ} {S : List ℕ} {w₀ : ℕ → ℕ → ℝ}
    {B₀ : Fin 31 → ℕ}
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀)
    {i j u v : Fin 31}
    (hunion_term : ∀ t < 6, decide (t ∈ splits.getD u.1 []) =
      (decide (t ∈ splits.getD i.1 []) || decide (t ∈ splits.getD j.1 [])))
    (hinter_term : ∀ t < 6, decide (t ∈ splits.getD v.1 []) =
      (decide (t ∈ splits.getD i.1 []) && decide (t ∈ splits.getD j.1 [])))
    (hsat : S.getD i.1 0 + S.getD j.1 0 = S.getD u.1 0 + S.getD v.1 0) :
    B₀ u = (B₀ i ||| B₀ j) ∧
    B₀ v = (B₀ i &&& B₀ j) ∧
    ∀ p ∈ pairs k, 0 < w₀ p.1 p.2 →
      activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p + activeInd B₀ v p := by
  have hside_or : ∀ t : ℕ, side (splits.getD u.1 []) (B₀ i ||| B₀ j) t =
      (side (splits.getD i.1 []) (B₀ i) t || side (splits.getD j.1 []) (B₀ j) t) := by
    intro t; unfold side
    by_cases ht : t < 6
    · simp only [ht, ↓reduceIte]; exact hunion_term t ht
    · simp [ht, Nat.testBit_or]
  have hside_and : ∀ t : ℕ, side (splits.getD v.1 []) (B₀ i &&& B₀ j) t =
      (side (splits.getD i.1 []) (B₀ i) t && side (splits.getD j.1 []) (B₀ j) t) := by
    intro t; unfold side
    by_cases ht : t < 6
    · simp only [ht, ↓reduceIte]; exact hinter_term t ht
    · simp [ht, Nat.testBit_and]
  have hexcess := list_cut_submod_eq (pairs k)
    (side (splits.getD i.1 []) (B₀ i)) (side (splits.getD j.1 []) (B₀ j)) w₀
  have hcut_u : cut k (splits.getD u.1 []) (B₀ i ||| B₀ j) w₀ =
      ((pairs k).map fun p =>
        if (side (splits.getD i.1 []) (B₀ i) p.1 || side (splits.getD j.1 []) (B₀ j) p.1) !=
           (side (splits.getD i.1 []) (B₀ i) p.2 || side (splits.getD j.1 []) (B₀ j) p.2)
        then w₀ p.1 p.2 else 0).sum := by
    unfold cut crosses; simp_rw [hside_or]
  have hcut_v : cut k (splits.getD v.1 []) (B₀ i &&& B₀ j) w₀ =
      ((pairs k).map fun p =>
        if (side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
           (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)
        then w₀ p.1 p.2 else 0).sum := by
    unfold cut crosses; simp_rw [hside_and]
  have hnn_cross : ∀ p ∈ pairs k, 0 ≤
      (if (side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
           !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
          (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
           side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)
       then 2 * w₀ p.1 p.2 else 0) := by
    intro p hp; split_ifs
    · have := hreal.1 p hp; linarith
    · exact le_rfl
  have hexcess_nn : 0 ≤ ((pairs k).map fun p =>
      if (side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
          !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
         (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
          side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)
      then 2 * w₀ p.1 p.2 else 0).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hnn_cross p hp
  have hu_lt : (B₀ i ||| B₀ j) < 2 ^ k := or_lt_two_pow (hB₀_lt i) (hB₀_lt j)
  have hv_lt : (B₀ i &&& B₀ j) < 2 ^ k := and_lt_two_pow (hB₀_lt i)
  have hlo_u : ((S.getD u.1 0 : ℕ) : ℝ) ≤ cut k (splits.getD u.1 []) (B₀ i ||| B₀ j) w₀ :=
    (hreal.2 u.1 u.2).1 (B₀ i ||| B₀ j) hu_lt
  have hlo_v : ((S.getD v.1 0 : ℕ) : ℝ) ≤ cut k (splits.getD v.1 []) (B₀ i &&& B₀ j) w₀ :=
    (hreal.2 v.1 v.2).1 (B₀ i &&& B₀ j) hv_lt
  have hsatR : ((S.getD i.1 0 : ℕ) : ℝ) + ((S.getD j.1 0 : ℕ) : ℝ) =
      ((S.getD u.1 0 : ℕ) : ℝ) + ((S.getD v.1 0 : ℕ) : ℝ) := by exact_mod_cast hsat
  have hi_eq := hB₀_eq i
  have hj_eq := hB₀_eq j
  have hcut_eq_u : cut k (splits.getD u.1 []) (B₀ i ||| B₀ j) w₀ = ((S.getD u.1 0 : ℕ) : ℝ) := by
    unfold cut crosses at hi_eq hj_eq; linarith
  have hcut_eq_v : cut k (splits.getD v.1 []) (B₀ i &&& B₀ j) w₀ = ((S.getD v.1 0 : ℕ) : ℝ) := by
    unfold cut crosses at hi_eq hj_eq; linarith
  have hBu : B₀ u = (B₀ i ||| B₀ j) := by
    by_contra hne
    have hlt := hstrict u (B₀ i ||| B₀ j) hu_lt (Ne.symm hne)
    linarith
  have hBv : B₀ v = (B₀ i &&& B₀ j) := by
    by_contra hne
    have hlt := hstrict v (B₀ i &&& B₀ j) hv_lt (Ne.symm hne)
    linarith
  refine ⟨hBu, hBv, fun p hp hpos => ?_⟩
  have hzero_sum : ((pairs k).map fun q =>
      if (side (splits.getD i.1 []) (B₀ i) q.1 && !side (splits.getD j.1 []) (B₀ j) q.1 &&
          !side (splits.getD i.1 []) (B₀ i) q.2 && side (splits.getD j.1 []) (B₀ j) q.2) ||
         (!side (splits.getD i.1 []) (B₀ i) q.1 && side (splits.getD j.1 []) (B₀ j) q.1 &&
          side (splits.getD i.1 []) (B₀ i) q.2 && !side (splits.getD j.1 []) (B₀ j) q.2)
      then 2 * w₀ q.1 q.2 else 0).sum = 0 := by
    unfold cut crosses at hi_eq hj_eq; linarith
  have hp_zero := list_sum_nonneg_eq_zero (pairs k) _ hnn_cross hzero_sum p hp
  have hnot_cross : ((side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
      !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
      (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
      side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)) = false := by
    by_contra hc
    have ht : ((side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
        !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
        (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
        side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)) = true := by
      cases h : ((side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
          !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
          (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
          side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)) <;> simp_all
    simp only [ht, ↓reduceIte] at hp_zero; linarith
  have hpt := q4b_xor_submod_eq
    (side (splits.getD i.1 []) (B₀ i) p.1) (side (splits.getD j.1 []) (B₀ j) p.1)
    (side (splits.getD i.1 []) (B₀ i) p.2) (side (splits.getD j.1 []) (B₀ j) p.2) (1 : ℝ)
  simp only [hnot_cross, Bool.false_eq_true, ↓reduceIte] at hpt
  unfold activeInd crosses
  rw [hBu, hBv, hside_or p.1, hside_or p.2, hside_and p.1, hside_and p.2]
  linarith

/-- **Arbitrary-`k` Disjoint Zero-MI Active-Row Identity (`ZERO_MI_LEMMA_DOSSIER.md`):**
Whenever disjoint splits `X_i, X_j` (`X_i ∩ X_j = ∅`, `X_u = X_i ∪ X_j`) saturate
`S_i + S_j = S_u` (`I(X_i : X_j) = 0`) on a tie-free `Q4b` realization `w₀`:
1. `B₀ u = B₀ i ||| B₀ j`, AND
2. On EVERY strictly positive edge `p ∈ pairs k` (`0 < w₀ p.1 p.2`),
   `activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p`! -/
theorem q4b_zero_mi_row_identity {k : ℕ} {S : List ℕ} {w₀ : ℕ → ℕ → ℝ}
    {B₀ : Fin 31 → ℕ}
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀)
    {i j u : Fin 31}
    (hunion_term : ∀ t < 6, decide (t ∈ splits.getD u.1 []) =
      (decide (t ∈ splits.getD i.1 []) || decide (t ∈ splits.getD j.1 [])))
    (hdisj_term : ∀ t < 6, (decide (t ∈ splits.getD i.1 []) && decide (t ∈ splits.getD j.1 [])) = false)
    (hzero_mi : S.getD i.1 0 + S.getD j.1 0 = S.getD u.1 0) :
    B₀ u = (B₀ i ||| B₀ j) ∧
    ∀ p ∈ pairs k, 0 < w₀ p.1 p.2 →
      activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p := by
  have hside_or : ∀ t : ℕ, side (splits.getD u.1 []) (B₀ i ||| B₀ j) t =
      (side (splits.getD i.1 []) (B₀ i) t || side (splits.getD j.1 []) (B₀ j) t) := by
    intro t; unfold side
    by_cases ht : t < 6
    · simp only [ht, ↓reduceIte]; exact hunion_term t ht
    · simp [ht, Nat.testBit_or]
  have hexcess := list_cut_submod_eq (pairs k)
    (side (splits.getD i.1 []) (B₀ i)) (side (splits.getD j.1 []) (B₀ j)) w₀
  have hcut_u : cut k (splits.getD u.1 []) (B₀ i ||| B₀ j) w₀ =
      ((pairs k).map fun p =>
        if (side (splits.getD i.1 []) (B₀ i) p.1 || side (splits.getD j.1 []) (B₀ j) p.1) !=
           (side (splits.getD i.1 []) (B₀ i) p.2 || side (splits.getD j.1 []) (B₀ j) p.2)
        then w₀ p.1 p.2 else 0).sum := by
    unfold cut crosses; simp_rw [hside_or]
  have hnn_and : ∀ p ∈ pairs k, 0 ≤
      (if (side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
          (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)
       then w₀ p.1 p.2 else 0) := fun p hp => by split_ifs <;> [exact hreal.1 p hp; exact le_rfl]
  have hcut_and_nn : 0 ≤ ((pairs k).map fun p =>
      if (side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
         (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)
      then w₀ p.1 p.2 else 0).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hnn_and p hp
  have hnn_cross : ∀ p ∈ pairs k, 0 ≤
      (if (side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
           !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
          (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
           side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)
       then 2 * w₀ p.1 p.2 else 0) := by
    intro p hp; split_ifs
    · have := hreal.1 p hp; linarith
    · exact le_rfl
  have hexcess_nn : 0 ≤ ((pairs k).map fun p =>
      if (side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
          !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
         (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
          side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)
      then 2 * w₀ p.1 p.2 else 0).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hnn_cross p hp
  have hu_lt : (B₀ i ||| B₀ j) < 2 ^ k := or_lt_two_pow (hB₀_lt i) (hB₀_lt j)
  have hlo_u : ((S.getD u.1 0 : ℕ) : ℝ) ≤ cut k (splits.getD u.1 []) (B₀ i ||| B₀ j) w₀ :=
    (hreal.2 u.1 u.2).1 (B₀ i ||| B₀ j) hu_lt
  have hsatR : ((S.getD i.1 0 : ℕ) : ℝ) + ((S.getD j.1 0 : ℕ) : ℝ) = ((S.getD u.1 0 : ℕ) : ℝ) := by
    exact_mod_cast hzero_mi
  have hi_eq := hB₀_eq i
  have hj_eq := hB₀_eq j
  -- Note hdisj_term is unused in cut positivity (empty terminal set always has cut ≥ 0!),
  -- keeping it in the statement records the exact physical meaning I(X_i : X_j) = 0.
  have _ := hdisj_term
  have hcut_eq_u : cut k (splits.getD u.1 []) (B₀ i ||| B₀ j) w₀ = ((S.getD u.1 0 : ℕ) : ℝ) := by
    unfold cut crosses at hi_eq hj_eq; linarith
  have hBu : B₀ u = (B₀ i ||| B₀ j) := by
    by_contra hne
    have hlt := hstrict u (B₀ i ||| B₀ j) hu_lt (Ne.symm hne)
    linarith
  have hzero_and : ((pairs k).map fun p =>
      if (side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
         (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)
      then w₀ p.1 p.2 else 0).sum = 0 := by
    unfold cut crosses at hi_eq hj_eq; linarith
  have hzero_cross : ((pairs k).map fun p =>
      if (side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
          !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
         (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
          side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)
      then 2 * w₀ p.1 p.2 else 0).sum = 0 := by
    unfold cut crosses at hi_eq hj_eq; linarith
  refine ⟨hBu, fun p hp hpos => ?_⟩
  have hp_and := list_sum_nonneg_eq_zero (pairs k) _ hnn_and hzero_and p hp
  have hp_cross := list_sum_nonneg_eq_zero (pairs k) _ hnn_cross hzero_cross p hp
  have hnot_and : ((side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
      (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)) = false := by
    by_contra hc
    have ht : ((side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
        (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)) = true := by
      cases h : ((side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1) !=
          (side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2)) <;> simp_all
    simp only [ht, ↓reduceIte] at hp_and; linarith
  have hnot_cross : ((side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
      !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
      (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
      side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)) = false := by
    by_contra hc
    have ht : ((side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
        !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
        (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
        side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)) = true := by
      cases h : ((side (splits.getD i.1 []) (B₀ i) p.1 && !side (splits.getD j.1 []) (B₀ j) p.1 &&
          !side (splits.getD i.1 []) (B₀ i) p.2 && side (splits.getD j.1 []) (B₀ j) p.2) ||
          (!side (splits.getD i.1 []) (B₀ i) p.1 && side (splits.getD j.1 []) (B₀ j) p.1 &&
          side (splits.getD i.1 []) (B₀ i) p.2 && !side (splits.getD j.1 []) (B₀ j) p.2)) <;> simp_all
    simp only [ht, ↓reduceIte] at hp_cross; linarith
  have hpt := q4b_xor_submod_eq
    (side (splits.getD i.1 []) (B₀ i) p.1) (side (splits.getD j.1 []) (B₀ j) p.1)
    (side (splits.getD i.1 []) (B₀ i) p.2) (side (splits.getD j.1 []) (B₀ j) p.2) (1 : ℝ)
  simp only [hnot_and, hnot_cross, Bool.false_eq_true, ↓reduceIte] at hpt
  unfold activeInd crosses
  rw [hBu, hside_or p.1, hside_or p.2]
  linarith

/-- Helper: bitwise difference `B2 &&& ((2^k - 1) ^^^ B1)` clears bits of `B1` from `B2`
while staying `< 2^k` and matching `testBit m = B2.testBit m && !B1.testBit m` for `m < k`. -/
private lemma and_compl_lt_two_pow {k a b : ℕ} (hb : b < 2 ^ k) :
    (b &&& ((2 ^ k - 1) ^^^ a)) < 2 ^ k :=
  and_lt_two_pow hb

private lemma testBit_and_compl {k a b m : ℕ} (hm : m < k) :
    (b &&& ((2 ^ k - 1) ^^^ a)).testBit m = (b.testBit m && !a.testBit m) := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  simp [hm]

/-- **Complement-Oriented Zero-MI Active-Row Identity (Terminal-5 Case of `ZERO_MI_LEMMA_DOSSIER.md`):**
Covers zero-MI pairs `{c, 5}` where `X_j` is represented via its complement (`5 ∉ X_j`, e.g.,
`X_j = {0,1,2,3,4}` representing `{5}`), `X_i ⊆ X_j` (so `X_i` is disjoint from `V \ X_j`), and
`X_u = X_j \ X_i` (representing `X_i ∪ (V \ X_j)` via its complement). When `S_i + S_j = S_u` on a
tie-free `Q4b` realization `w₀`:
1. `B₀ u = B₀ j &&& ((2^k - 1) ^^^ B₀ i)`, AND
2. On EVERY strictly positive edge `p ∈ pairs k` (`0 < w₀ p.1 p.2`),
   `activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p`.
Together with `q4b_zero_mi_row_identity`, this covers ALL 15 terminal pairs `{c, d}` (`0 ≤ c < d ≤ 5`). -/
theorem q4b_zero_mi_row_identity_compl {k : ℕ} {S : List ℕ} {w₀ : ℕ → ℕ → ℝ}
    {B₀ : Fin 31 → ℕ}
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀)
    {i j u : Fin 31}
    (hdiff_term : ∀ t < 6, decide (t ∈ splits.getD u.1 []) =
      (decide (t ∈ splits.getD j.1 []) && !decide (t ∈ splits.getD i.1 [])))
    (hzero_mi : S.getD i.1 0 + S.getD j.1 0 = S.getD u.1 0) :
    B₀ u = (B₀ j &&& ((2 ^ k - 1) ^^^ B₀ i)) ∧
    ∀ p ∈ pairs k, 0 < w₀ p.1 p.2 →
      activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p := by
  let Bu : ℕ := B₀ j &&& ((2 ^ k - 1) ^^^ B₀ i)
  let sA : ℕ → Bool := side (splits.getD i.1 []) (B₀ i)
  let sB : ℕ → Bool := fun t => !side (splits.getD j.1 []) (B₀ j) t
  have hside_u : ∀ t < 6 + k, side (splits.getD u.1 []) Bu t = !(sA t || sB t) := by
    intro t ht
    dsimp only [sA, sB]
    unfold side
    by_cases h6 : t < 6
    · simp only [h6, ↓reduceIte, hdiff_term t h6]
      cases decide (t ∈ splits.getD i.1 []) <;> cases decide (t ∈ splits.getD j.1 []) <;> rfl
    · simp only [h6, ↓reduceIte, Bu, testBit_and_compl (by omega : t - 6 < k)]
      cases (B₀ i).testBit (t - 6) <;> cases (B₀ j).testBit (t - 6) <;> rfl
  have hexcess := list_cut_submod_eq (pairs k) sA sB w₀
  have hpairs_lt : ∀ p ∈ pairs k, p.1 < 6 + k ∧ p.2 < 6 + k := by
    intro p hp; unfold pairs at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
      decide_eq_true_eq] at hp
    rcases hp with ⟨a, ha, b, ⟨hb, _⟩, rfl⟩; exact ⟨ha, hb⟩
  have hnot_bne : ∀ a b : Bool, ((!a) != !b) = (a != b) := by decide
  have hcut_j : cut k (splits.getD j.1 []) (B₀ j) w₀ =
      ((pairs k).map fun p => if sB p.1 != sB p.2 then w₀ p.1 p.2 else 0).sum := by
    unfold cut crosses; congr 1; apply List.map_congr_left; intro p _
    dsimp [sB]; rw [hnot_bne]
  have hcut_u : cut k (splits.getD u.1 []) Bu w₀ =
      ((pairs k).map fun p => if (sA p.1 || sB p.1) != (sA p.2 || sB p.2) then w₀ p.1 p.2 else 0).sum := by
    unfold cut crosses; congr 1; apply List.map_congr_left; intro p hp
    have ⟨h1, h2⟩ := hpairs_lt p hp
    rw [hside_u p.1 h1, hside_u p.2 h2, hnot_bne]
  have hnn_and : ∀ p ∈ pairs k, 0 ≤
      (if (sA p.1 && sB p.1) != (sA p.2 && sB p.2) then w₀ p.1 p.2 else 0) :=
    fun p hp => by split_ifs <;> [exact hreal.1 p hp; exact le_rfl]
  have hcut_and_nn : 0 ≤ ((pairs k).map fun p =>
      if (sA p.1 && sB p.1) != (sA p.2 && sB p.2) then w₀ p.1 p.2 else 0).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hnn_and p hp
  have hnn_cross : ∀ p ∈ pairs k, 0 ≤
      (if (sA p.1 && !sB p.1 && !sA p.2 && sB p.2) || (!sA p.1 && sB p.1 && sA p.2 && !sB p.2)
       then 2 * w₀ p.1 p.2 else 0) := fun p hp => by
    split_ifs
    · have := hreal.1 p hp; linarith
    · exact le_rfl
  have hexcess_nn : 0 ≤ ((pairs k).map fun p =>
      if (sA p.1 && !sB p.1 && !sA p.2 && sB p.2) || (!sA p.1 && sB p.1 && sA p.2 && !sB p.2)
      then 2 * w₀ p.1 p.2 else 0).sum :=
    List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hnn_cross p hp
  have hu_lt : Bu < 2 ^ k := and_compl_lt_two_pow (hB₀_lt j)
  have hlo_u : ((S.getD u.1 0 : ℕ) : ℝ) ≤ cut k (splits.getD u.1 []) Bu w₀ :=
    (hreal.2 u.1 u.2).1 Bu hu_lt
  have hsatR : ((S.getD i.1 0 : ℕ) : ℝ) + ((S.getD j.1 0 : ℕ) : ℝ) = ((S.getD u.1 0 : ℕ) : ℝ) := by
    exact_mod_cast hzero_mi
  have hi_eq := hB₀_eq i
  have hj_eq := hB₀_eq j
  have hcut_i : cut k (splits.getD i.1 []) (B₀ i) w₀ =
      ((pairs k).map fun p => if sA p.1 != sA p.2 then w₀ p.1 p.2 else 0).sum := rfl
  have hcut_eq_u : cut k (splits.getD u.1 []) Bu w₀ = ((S.getD u.1 0 : ℕ) : ℝ) := by linarith
  have hBu : B₀ u = Bu := by
    by_contra hne
    have hlt := hstrict u Bu hu_lt (Ne.symm hne)
    linarith
  have hzero_and : ((pairs k).map fun p =>
      if (sA p.1 && sB p.1) != (sA p.2 && sB p.2) then w₀ p.1 p.2 else 0).sum = 0 := by linarith
  have hzero_cross : ((pairs k).map fun p =>
      if (sA p.1 && !sB p.1 && !sA p.2 && sB p.2) || (!sA p.1 && sB p.1 && sA p.2 && !sB p.2)
      then 2 * w₀ p.1 p.2 else 0).sum = 0 := by linarith
  refine ⟨hBu, fun p hp hpos => ?_⟩
  have hp_and := list_sum_nonneg_eq_zero (pairs k) _ hnn_and hzero_and p hp
  have hp_cross := list_sum_nonneg_eq_zero (pairs k) _ hnn_cross hzero_cross p hp
  have hnot_and : ((sA p.1 && sB p.1) != (sA p.2 && sB p.2)) = false := by
    by_contra hc
    have ht : ((sA p.1 && sB p.1) != (sA p.2 && sB p.2)) = true := by
      cases h : ((sA p.1 && sB p.1) != (sA p.2 && sB p.2)) <;> simp_all
    simp only [ht, ↓reduceIte] at hp_and; linarith
  have hnot_cross : ((sA p.1 && !sB p.1 && !sA p.2 && sB p.2) ||
      (!sA p.1 && sB p.1 && sA p.2 && !sB p.2)) = false := by
    by_contra hc
    have ht : ((sA p.1 && !sB p.1 && !sA p.2 && sB p.2) ||
        (!sA p.1 && sB p.1 && sA p.2 && !sB p.2)) = true := by
      cases h : ((sA p.1 && !sB p.1 && !sA p.2 && sB p.2) ||
          (!sA p.1 && sB p.1 && sA p.2 && !sB p.2)) <;> simp_all
    simp only [ht, ↓reduceIte] at hp_cross; linarith
  have hpt := q4b_xor_submod_eq (sA p.1) (sB p.1) (sA p.2) (sB p.2) (1 : ℝ)
  simp only [hnot_and, hnot_cross, Bool.false_eq_true, ↓reduceIte] at hpt
  have ⟨h1, h2⟩ := hpairs_lt p hp
  unfold activeInd crosses
  rw [hBu, hside_u p.1 h1, hside_u p.2 h2]
  have hbj : (side (splits.getD j.1 []) (B₀ j) p.1 != side (splits.getD j.1 []) (B₀ j) p.2) =
      (sB p.1 != sB p.2) := by
    dsimp [sB]
    cases side (splits.getD j.1 []) (B₀ j) p.1 <;> cases side (splits.getD j.1 []) (B₀ j) p.2 <;> rfl
  have hbu : ((!(sA p.1 || sB p.1)) != !(sA p.2 || sB p.2)) =
      ((sA p.1 || sB p.1) != (sA p.2 || sB p.2)) := by
    cases (sA p.1 || sB p.1) <;> cases (sA p.2 || sB p.2) <;> rfl
  rw [hbj, hbu]
  change (if (sA p.1 != sA p.2) = true then (1 : ℝ) else 0) +
      (if (sB p.1 != sB p.2) = true then 1 else 0) =
      if ((sA p.1 || sB p.1) != (sA p.2 || sB p.2)) = true then 1 else 0
  linarith

/-- **General-`k` Rank-Deficit Non-Uniqueness from Redundant Active-Cut Rows (`ZERO_MI_LEMMA_DOSSIER.md`):**
If `w₀` is a tie-free realization of `S` with `k` interior vertices, `P_pos ⊆ pairs k` is a nodup
list of strictly positive edges, and `elim ⊆ Fin 31` is a set of active-cut rows that each vanish
on the kernel of the remaining rows `Finset.univ \ elim` on `P_pos`, then
`31 - elim.card < P_pos.length` unconditionally implies continuous non-uniqueness over `ℝ`! -/
theorem q4b_rank_deficit_nonunique_of_row_deps (k : ℕ) (S : List ℕ) (w₀ : ℕ → ℕ → ℝ)
    (B₀ : Fin 31 → ℕ)
    (P_pos : List (ℕ × ℕ))
    (hP_nodup : P_pos.Nodup)
    (hP_sub : ∀ p ∈ P_pos, p ∈ pairs k)
    (hP_pos : ∀ p ∈ P_pos, 0 < w₀ p.1 p.2)
    (elim : Finset (Fin 31))
    (helim_dep : ∀ x : Fin P_pos.length → ℝ,
      (∀ i : Fin 31, i ∉ elim →
        (∑ j : Fin P_pos.length, activeInd B₀ i (P_pos.get j) * x j) = 0) →
      ∀ u ∈ elim,
        (∑ j : Fin P_pos.length, activeInd B₀ u (P_pos.get j) * x j) = 0)
    (hcard : 31 - elim.card < P_pos.length)
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀) :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ, Realizes k S w₁ ∧ Realizes k S w₂ ∧ ¬ EqUpToPerm k w₁ w₂ := by
  classical
  let keep := Finset.univ \ elim
  have hkeep_card : keep.card = 31 - elim.card := by
    dsimp [keep]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  -- Linear map M : (Fin P_pos.length → ℝ) →ₗ[ℝ] (keep → ℝ)
  let M : (Fin P_pos.length → ℝ) →ₗ[ℝ] ({i : Fin 31 // i ∈ keep} → ℝ) :=
    { toFun := fun x i => ∑ j : Fin P_pos.length, activeInd B₀ i.1 (P_pos.get j) * x j
      map_add' := fun x y => by
        ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun c x => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hfin : Module.finrank ℝ ({i : Fin 31 // i ∈ keep} → ℝ) <
      Module.finrank ℝ (Fin P_pos.length → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, Fintype.card_fin, hkeep_card]
    exact hcard
  obtain ⟨x, hx_ker, hx_ne⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hfin)
  have hMx : M x = 0 := LinearMap.mem_ker.mp hx_ker
  -- Every row i : Fin 31 vanishes on x!
  have hall_rows : ∀ i : Fin 31, (∑ j : Fin P_pos.length, activeInd B₀ i (P_pos.get j) * x j) = 0 := by
    have hnot_elim : ∀ i : Fin 31, i ∉ elim →
        (∑ j : Fin P_pos.length, activeInd B₀ i (P_pos.get j) * x j) = 0 := by
      intro i hi
      have hmem : i ∈ keep := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      exact congrFun hMx ⟨i, hmem⟩
    intro i
    by_cases hi : i ∈ elim
    · exact helim_dep x hnot_elim i hi
    · exact hnot_elim i hi
  let liftVec : (ℕ → ℕ → ℝ) := fun a b =>
    if h : (a, b) ∈ P_pos then x ⟨P_pos.idxOf (a, b), List.idxOf_lt_length_of_mem h⟩ else 0
  have hsupp : ∀ p ∈ pairs k, w₀ p.1 p.2 = 0 → liftVec p.1 p.2 = 0 := by
    intro p _ hw0; dsimp [liftVec]
    by_cases hm : (p.1, p.2) ∈ P_pos
    · have := hP_pos p hm; linarith
    · simp [hm]
  have hne_v : ∃ p ∈ pairs k, liftVec p.1 p.2 ≠ 0 := by
    have : ∃ j : Fin P_pos.length, x j ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (funext hall)
    rcases this with ⟨j, hj⟩
    let p := P_pos.get j
    have hp_mem : p ∈ P_pos := List.get_mem P_pos j
    refine ⟨p, hP_sub p hp_mem, ?_⟩
    dsimp [liftVec]
    have hpair : (p.1, p.2) = p := Prod.eta p
    have hmem' : (p.1, p.2) ∈ P_pos := by rwa [hpair]
    simp only [hmem', ↓reduceDIte]
    have hidx : P_pos.idxOf (p.1, p.2) = j.1 := by
      rw [hpair]; exact List.Nodup.idxOf_getElem hP_nodup j.1 j.2
    have hfin_eq : (⟨P_pos.idxOf (p.1, p.2), List.idxOf_lt_length_of_mem hmem'⟩ : Fin P_pos.length) = j :=
      Fin.ext hidx
    rw [hfin_eq]; exact hj
  have hker_cut : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) liftVec = 0 := by
    intro i
    unfold cut
    have hpairs_eq : ((pairs k).map fun p =>
        if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0).sum =
        (P_pos.map fun p =>
          if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0).sum := by
      have h1 : ((pairs k).map fun p =>
          if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0).sum =
          ∑ p ∈ (pairs k).toFinset,
            if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0 := by
        rw [List.sum_toFinset _ (pairs_nodup k)]
      have h2 : (P_pos.map fun p =>
          if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0).sum =
          ∑ p ∈ P_pos.toFinset,
            if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0 := by
        rw [List.sum_toFinset _ hP_nodup]
      rw [h1, h2]
      refine (Finset.sum_subset (fun p hp => List.mem_toFinset.mpr (hP_sub p (List.mem_toFinset.mp hp))) ?_).symm
      intro p _ hpnot
      have hnotP : (p.1, p.2) ∉ P_pos := by
        rw [Prod.eta]; exact fun h => hpnot (List.mem_toFinset.mpr h)
      simp [liftVec, hnotP]
    rw [hpairs_eq]
    have hmap : P_pos.map (fun p => if crosses (splits.getD i.1 []) (B₀ i) p then liftVec p.1 p.2 else 0) =
        List.ofFn (fun j : Fin P_pos.length => activeInd B₀ i (P_pos.get j) * x j) := by
      apply List.ext_getElem
      · simp
      · intro m hm1 hm2
        have hm : m < P_pos.length := by simpa using hm1
        simp only [List.getElem_map, List.getElem_ofFn, activeInd]
        have hmem : P_pos[m] ∈ P_pos := List.getElem_mem hm
        have hpair : (P_pos[m].1, P_pos[m].2) = P_pos[m] := Prod.eta _
        have hmem' : (P_pos[m].1, P_pos[m].2) ∈ P_pos := by rwa [hpair]
        dsimp [liftVec]
        simp only [hmem', ↓reduceDIte]
        have hidx : P_pos.idxOf (P_pos[m].1, P_pos[m].2) = m := by
          rw [hpair]; exact List.Nodup.idxOf_getElem hP_nodup m hm
        have hfeq : (⟨P_pos.idxOf (P_pos[m].1, P_pos[m].2), List.idxOf_lt_length_of_mem hmem'⟩ : Fin P_pos.length) = ⟨m, hm⟩ :=
          Fin.ext hidx
        rw [hfeq]
        cases crosses (splits.getD i.1 []) (B₀ i) (P_pos.get ⟨m, hm⟩) <;> simp
    rw [hmap, List.ofFn_eq_map, ← Fin.sum_univ_def]
    exact hall_rows i
  exact nonunique_of_strict_cut_ker k S w₀ liftVec B₀ hreal hB₀_lt hB₀_eq hstrict hsupp hker_cut hne_v

/-- **Direct `Q4b` Zero-MI Rank-Deficit Corollary (`ZERO_MI_LEMMA_DOSSIER.md` Discharged):**
If `Z ⊆ Fin 31` is a set of zero-MI union splits where each `u ∈ Z` arises from two splits
`i, j ∉ Z` with `S_i + S_j = S_u` either via direct disjoint union (`X_u = X_i ∪ X_j`,
`X_i ∩ X_j = ∅`, covering all `{c, d}` with `c < d < 5`) OR via complement orientation
(`X_u = X_j \ X_i`, covering all `{c, 5}` involving terminal `5`), then `31 - Z.card < P_pos.length`
implies unconditional non-uniqueness over `ℝ` for ANY tie-free `k`-interior realization! -/
theorem q4b_zero_mi_rank_deficit_nonunique (k : ℕ) (S : List ℕ) (w₀ : ℕ → ℕ → ℝ)
    (B₀ : Fin 31 → ℕ)
    (P_pos : List (ℕ × ℕ))
    (hP_nodup : P_pos.Nodup)
    (hP_sub : ∀ p ∈ P_pos, p ∈ pairs k)
    (hP_pos : ∀ p ∈ P_pos, 0 < w₀ p.1 p.2)
    (Z : Finset (Fin 31))
    (hZ : ∀ u ∈ Z, ∃ i j : Fin 31, i ∉ Z ∧ j ∉ Z ∧
      (((∀ t < 6, decide (t ∈ splits.getD u.1 []) =
          (decide (t ∈ splits.getD i.1 []) || decide (t ∈ splits.getD j.1 []))) ∧
        (∀ t < 6, (decide (t ∈ splits.getD i.1 []) && decide (t ∈ splits.getD j.1 [])) = false)) ∨
       (∀ t < 6, decide (t ∈ splits.getD u.1 []) =
          (decide (t ∈ splits.getD j.1 []) && !decide (t ∈ splits.getD i.1 [])))) ∧
      S.getD i.1 0 + S.getD j.1 0 = S.getD u.1 0)
    (hcard : 31 - Z.card < P_pos.length)
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀) :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ, Realizes k S w₁ ∧ Realizes k S w₂ ∧ ¬ EqUpToPerm k w₁ w₂ := by
  refine q4b_rank_deficit_nonunique_of_row_deps k S w₀ B₀ P_pos hP_nodup hP_sub hP_pos Z ?_ hcard
    hreal hB₀_lt hB₀_eq hstrict
  intro x hx u hu
  obtain ⟨i, j, hi, hj, hterm, hzero⟩ := hZ u hu
  have hrow : ∀ p ∈ pairs k, 0 < w₀ p.1 p.2 →
      activeInd B₀ i p + activeInd B₀ j p = activeInd B₀ u p := by
    rcases hterm with ⟨hunion, hdisj⟩ | hdiff
    · exact (q4b_zero_mi_row_identity hreal hB₀_lt hB₀_eq hstrict hunion hdisj hzero).2
    · exact (q4b_zero_mi_row_identity_compl hreal hB₀_lt hB₀_eq hstrict hdiff hzero).2
  have hsum_eq : (∑ m : Fin P_pos.length, activeInd B₀ u (P_pos.get m) * x m) =
      (∑ m : Fin P_pos.length, activeInd B₀ i (P_pos.get m) * x m) +
      (∑ m : Fin P_pos.length, activeInd B₀ j (P_pos.get m) * x m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : P_pos.get m ∈ P_pos := List.get_mem P_pos m
    have hpt := hrow (P_pos.get m) (hP_sub _ hm) (hP_pos _ hm)
    rw [← hpt]; ring
  rw [hsum_eq, hx i hi, hx j hj, add_zero]

private lemma exists_pos_bound_list {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ l, δ ≤ f a := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    rcases ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) with ⟨δ, hδ, hle⟩
    refine ⟨min (f a) δ, lt_min (hf a (List.mem_cons_self ..)) hδ, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hle b hbl)

/-- **One-Sided Support-Unlock Non-Uniqueness Theorem (`Q4b` over `ℝ`):**
Even when `|P_pos| ≤ 31` has zero internal kernel, if a tie-free realization `w₀` admits a kernel
vector `v` strictly positive on some zero edge `e₀ ∈ pairs k` (`w₀ e₀ = 0`, `0 < v e₀`) and
nonnegative on all zero edges (`w₀ p = 0 → 0 ≤ v p`), then `w_t = w₀ + t · v` (`t > 0` small)
yields inequivalent realizations over `ℝ`! -/
theorem q4b_support_unlock_nonunique (k : ℕ) (S : List ℕ) (w₀ v : ℕ → ℕ → ℝ)
    (B₀ : Fin 31 → ℕ)
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀)
    (hzero_nn : ∀ p ∈ pairs k, w₀ p.1 p.2 = 0 → 0 ≤ v p.1 p.2)
    (hker : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) v = 0)
    (hne : ∃ p ∈ pairs k, v p.1 p.2 ≠ 0) :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ, Realizes k S w₁ ∧ Realizes k S w₂ ∧ ¬ EqUpToPerm k w₁ w₂ := by
  have hedge_pos : ∀ p ∈ pairs k,
      0 < (if 0 ≤ v p.1 p.2 then (1 : ℝ) else w₀ p.1 p.2 / (|v p.1 p.2| + 1)) := by
    intro p hp
    by_cases hv : 0 ≤ v p.1 p.2
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hnn := hreal.1 p hp
      have hne0 : w₀ p.1 p.2 ≠ 0 := fun h0 => hv (hzero_nn p hp h0)
      have hpos : 0 < w₀ p.1 p.2 := lt_of_le_of_ne hnn (Ne.symm hne0)
      have hden : 0 < |v p.1 p.2| + 1 := by positivity
      exact div_pos hpos hden
  rcases exists_pos_bound_list (pairs k) _ hedge_pos with ⟨ε₁, hε₁, hle₁⟩
  let cutList : List (Fin 31 × Fin (2 ^ k)) :=
    (List.finRange 31).flatMap fun i => (List.finRange (2 ^ k)).map fun B => (i, B)
  have hcut_pos : ∀ ib ∈ cutList,
      0 < (if ib.2.1 = B₀ ib.1 then (1 : ℝ) else
        (cut k (splits.getD ib.1.1 []) ib.2.1 w₀ - ((S.getD ib.1.1 0 : ℕ) : ℝ)) /
          (|cut k (splits.getD ib.1.1 []) ib.2.1 v| + 1)) := by
    intro ⟨i, B⟩ _
    by_cases hB : B.1 = B₀ i
    · simp [hB]
    · simp only [hB, ↓reduceIte]
      have hsl := hstrict i B.1 B.2 hB
      have hnum : 0 < cut k (splits.getD i.1 []) B.1 w₀ - ((S.getD i.1 0 : ℕ) : ℝ) := by linarith
      have hden : 0 < |cut k (splits.getD i.1 []) B.1 v| + 1 := by positivity
      exact div_pos hnum hden
  rcases exists_pos_bound_list cutList _ hcut_pos with ⟨ε₂, hε₂, hle₂⟩
  set ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hreal_t : ∀ t : ℝ, 0 < t → t < ε → Realizes k S (fun a b => w₀ a b + t * v a b) := by
    intro t ht0 htε
    have ht1 : t < ε₁ := lt_of_lt_of_le htε (min_le_left _ _)
    have ht2 : t < ε₂ := lt_of_lt_of_le htε (min_le_right _ _)
    refine ⟨fun p hp => ?_, fun i hi => ⟨fun B hB => ?_, ?_⟩⟩
    · by_cases hv : 0 ≤ v p.1 p.2
      · have := hreal.1 p hp; nlinarith
      · have hbound := hle₁ p hp
        simp only [hv, ↓reduceIte] at hbound
        have hden : 0 < |v p.1 p.2| + 1 := by positivity
        have hmul : t * (|v p.1 p.2| + 1) ≤ w₀ p.1 p.2 := by
          have hle_t : t ≤ w₀ p.1 p.2 / (|v p.1 p.2| + 1) := le_trans ht1.le hbound
          exact (le_div_iff₀ hden).mp hle_t
        have hneg : -|v p.1 p.2| ≤ v p.1 p.2 := neg_abs_le _
        nlinarith
    · rw [cut_add_smul]
      by_cases hBeq : B = B₀ ⟨i, hi⟩
      · rw [hBeq, hB₀_eq ⟨i, hi⟩, hker ⟨i, hi⟩]; linarith
      · have hmem : (⟨i, hi⟩, ⟨B, hB⟩) ∈ cutList := by
          simp only [cutList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨i, hi⟩, ⟨B, hB⟩, rfl⟩
        have hbound := hle₂ _ hmem
        simp only [hBeq, ↓reduceIte] at hbound
        have hden : 0 < |cut k (splits.getD i []) B v| + 1 := by positivity
        have hmul : t * (|cut k (splits.getD i []) B v| + 1) ≤
            cut k (splits.getD i []) B w₀ - ((S.getD i 0 : ℕ) : ℝ) :=
          (le_div_iff₀ hden).mp (le_trans ht2.le hbound)
        have hneg : -|cut k (splits.getD i []) B v| ≤ cut k (splits.getD i []) B v := neg_abs_le _
        nlinarith
    · refine ⟨B₀ ⟨i, hi⟩, hB₀_lt ⟨i, hi⟩, ?_⟩
      rw [cut_add_smul, hB₀_eq ⟨i, hi⟩, hker ⟨i, hi⟩]; ring
  -- Pigeonhole over the finite group Equiv.Perm (Fin k)
  let N : ℕ := Fintype.card (Equiv.Perm (Fin k)) + 1
  let tVal : Fin N → ℝ := fun n => ε / ((n.1 : ℝ) + 2)
  have ht_pos : ∀ n : Fin N, 0 < tVal n := fun n =>
    div_pos hε (by positivity)
  have ht_lt : ∀ n : Fin N, tVal n < ε := fun n => by
    have hden : (1 : ℝ) < (n.1 : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n.1 : ℝ) := Nat.cast_nonneg _; linarith
    exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  by_contra hall
  push Not at hall
  have hpi_ex : ∀ n : Fin N, ∃ π : Equiv.Perm (Fin k),
      ∀ p ∈ pairs k, w₀ p.1 p.2 =
        w₀ (min (liftV π p.1) (liftV π p.2)) (max (liftV π p.1) (liftV π p.2)) +
        tVal n * v (min (liftV π p.1) (liftV π p.2)) (max (liftV π p.1) (liftV π p.2)) := by
    intro n
    exact hall w₀ (fun a b => w₀ a b + tVal n * v a b) hreal (hreal_t (tVal n) (ht_pos n) (ht_lt n))
  choose π hπ using hpi_ex
  have hcard : Fintype.card (Equiv.Perm (Fin k)) < Fintype.card (Fin N) := by
    simp [N]
  obtain ⟨n₁, n₂, hne_n, hπ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt π hcard
  have hsame : ∀ q ∈ pairs k, tVal n₁ * v q.1 q.2 = tVal n₂ * v q.1 q.2 := by
    intro q hq
    -- Pull q back through π n₁⁻¹ (it is a bijection on pairs k, or directly use hπ on preimage!)
    -- Actually, apply π n₁⁻¹ directly to q!
    let a := liftV (π n₁)⁻¹ q.1
    let b := liftV (π n₁)⁻¹ q.2
    let p : ℕ × ℕ := (min a b, max a b)
    have hq_bounds : q.1 < q.2 ∧ q.2 < 6 + k := by
      unfold pairs at hq
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hq
      rcases hq with ⟨u, hu, v', ⟨hv', huv⟩, hEq⟩
      cases hEq; exact ⟨huv, hv'⟩
    have hlift_lt : ∀ (σ : Equiv.Perm (Fin k)) (x : ℕ), x < 6 + k → liftV σ x < 6 + k := by
      intro σ x hx; unfold liftV; split_ifs with h
      · have := (σ ⟨x - 6, by omega⟩).isLt; omega
      · exact hx
    have hlift_inv : ∀ (σ : Equiv.Perm (Fin k)) (x : ℕ), x < 6 + k → liftV σ (liftV σ⁻¹ x) = x := by
      intro σ x hx
      by_cases h6 : 6 ≤ x
      · have h1 : 6 ≤ x ∧ x < 6 + k := ⟨h6, hx⟩
        have hval : liftV σ⁻¹ x = 6 + (σ⁻¹ ⟨x - 6, by omega⟩ : ℕ) := by simp [liftV, h1]
        rw [hval]
        have h2 : 6 ≤ 6 + (σ⁻¹ ⟨x - 6, by omega⟩ : ℕ) ∧ 6 + (σ⁻¹ ⟨x - 6, by omega⟩ : ℕ) < 6 + k := by
          have := (σ⁻¹ ⟨x - 6, by omega⟩).isLt; omega
        dsimp only [liftV]; rw [dite_eq_left h2]
        have hsub : (⟨6 + (σ⁻¹ ⟨x - 6, by omega⟩ : ℕ) - 6, by omega⟩ : Fin k) = σ⁻¹ ⟨x - 6, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hsub]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; omega
      · have h1 : ¬(6 ≤ x ∧ x < 6 + k) := by omega
        simp [liftV, h1]
    have hlift_inj : ∀ (σ : Equiv.Perm (Fin k)) (x y : ℕ),
        x < 6 + k → y < 6 + k → liftV σ x = liftV σ y → x = y := by
      intro σ x y hx hy hEq
      have := congrArg (liftV σ⁻¹) hEq
      have h1 : liftV σ⁻¹ (liftV σ x) = x := by simpa using hlift_inv σ⁻¹ x hx
      have h2 : liftV σ⁻¹ (liftV σ y) = y := by simpa using hlift_inv σ⁻¹ y hy
      rw [h1, h2] at this; exact this
    have ha_lt : a < 6 + k := hlift_lt _ _ (by omega)
    have hb_lt : b < 6 + k := hlift_lt _ _ hq_bounds.2
    have hab_ne : a ≠ b := fun h => by
      have := hlift_inj _ _ _ (by omega) hq_bounds.2 h; omega
    have hp_mem : p ∈ pairs k := by
      unfold pairs
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      refine ⟨min a b, by omega, max a b, ⟨by omega, by omega⟩, rfl⟩
    have himage : (min (liftV (π n₁) p.1) (liftV (π n₁) p.2),
        max (liftV (π n₁) p.1) (liftV (π n₁) p.2)) = q := by
      have ha' : liftV (π n₁) a = q.1 := hlift_inv (π n₁) q.1 (by omega)
      have hb' : liftV (π n₁) b = q.2 := hlift_inv (π n₁) q.2 hq_bounds.2
      by_cases hle : a ≤ b
      · have h1 : p.1 = a := min_eq_left hle
        have h2 : p.2 = b := max_eq_right hle
        rw [h1, h2, ha', hb', min_eq_left hq_bounds.1.le, max_eq_right hq_bounds.1.le]
      · have h1 : p.1 = b := min_eq_right (le_of_not_ge hle)
        have h2 : p.2 = a := max_eq_left (le_of_not_ge hle)
        rw [h1, h2, ha', hb', min_eq_right hq_bounds.1.le, max_eq_left hq_bounds.1.le]
    have h1 := hπ n₁ p hp_mem
    have h2 := hπ n₂ p hp_mem
    rw [← hπ_eq] at h2
    have hmin_eq : min (liftV (π n₁) p.1) (liftV (π n₁) p.2) = q.1 := congrArg Prod.fst himage
    have hmax_eq : max (liftV (π n₁) p.1) (liftV (π n₁) p.2) = q.2 := congrArg Prod.snd himage
    rw [hmin_eq, hmax_eq] at h1 h2
    linarith
  obtain ⟨q, hq, hqv⟩ := hne
  have ht_eq : tVal n₁ = tVal n₂ := mul_right_cancel₀ hqv (hsame q hq)
  dsimp [tVal] at ht_eq
  have hden1 : (0 : ℝ) < (n₁.1 : ℝ) + 2 := by positivity
  have hden2 : (0 : ℝ) < (n₂.1 : ℝ) + 2 := by positivity
  have hcross : ε * ((n₂.1 : ℝ) + 2) = ε * ((n₁.1 : ℝ) + 2) := by
    have h := (div_eq_div_iff hden1.ne' hden2.ne').mp ht_eq; linarith
  have hn_real : (n₁.1 : ℝ) = (n₂.1 : ℝ) := by
    have := mul_left_cancel₀ hε.ne' hcross; linarith
  exact hne_n (Fin.ext (by exact_mod_cast hn_real))

end Q4bSubmodRankDeficit

/-! ## Section 3 · Complementary-Slackness Tie-Forcing Law (`G2-A`) -/

section ComplementarySlackness

open Emergence.Weighted Emergence.Counts

/-- **Complementary-Slackness Tie-Forcing Law for Integer Contraction Certificates (`G2-A`):**
Given ANY scale-`k` (`0 < k`) integer contraction certificate `C : Counts.Cert L R a b' D k`
and ANY RT graph `g` achieving **equality** in the holographic entropy inequality
`∑ j, b' j * g.entropy (R j) = ∑ i, a i * g.entropy (L i)` with minimizing `D`-covered bulk cuts
`bulk`, EVERY level-set bulk cut `levelCut j s = {v : s < C.value (word g L bulk (.inr v)) j}`
(`s < k * b' j`) is an **EXACT minimum cut** for `R j`! -/
theorem contraction_tight_forces_level_cut_tight {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (hk : 0 < k) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (hinD : ∀ v, D (word g L bulk v))
    (htight : ∑ j, (b' j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (s : Fin (k * b' j)) :
    g.cutWeight (R j)
      (Finset.univ.filter fun v : Fin b => s.val < C.value (word g L bulk (.inr v)) j) =
      g.entropy (R j) := by
  let caps := fun j => k * b' j
  let f := fun x => unary caps (C.value x)
  let x := word g L bulk
  let mapped : Slots caps → Finset (Fin b) := fun slot =>
    Finset.univ.filter fun v : Fin b => f (x (.inr v)) slot = true
  have hpins (c : Fin p) : f (pin L c) = pin (fun slot : Slots caps => R slot.1) c := by
    funext slot
    change decide (slot.2.val < C.value (pin L c) slot.1) = pin R c slot.1
    rw [C.boundary]
    cases h : pin R c slot.1 <;> simp [slot.2.isLt, caps] at *
  have hlip (u) (hu : D u) (v) (hv : D v) :
      distance (fun _ : Slots caps => (1 : NNReal)) (f u) (f v) ≤
        distance (fun i => ((k * a i : Nat) : NNReal)) u v := by
    have hn := C.contracts u hu v hv
    rw [← unary_distance caps _ _ (C.bound u hu) (C.bound v hv)] at hn
    have heq : distance (fun i => k * a i) u v = k * distance a u v := by
      simp only [distance, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; split <;> simp
    rw [← heq] at hn
    have hcast := (Nat.cast_le (α := NNReal)).mpr hn
    have hcd : ∀ {H : Type} [Fintype H] (w : H → Nat) (u' v' : H → Bool),
        ((distance w u' v' : Nat) : NNReal) = distance (fun i => (w i : NNReal)) u' v' := by
      intro H _ w u' v'; simp [distance, apply_ite Nat.cast]
    simpa only [hcd, Nat.cast_one] using hcast
  have hm (v : Vertex t b) : word g (fun slot : Slots caps => R slot.1) mapped v = f (x v) := by
    funext slot
    cases v with
    | inl v => exact (congrFun (hpins (g.colour v)) slot).symm
    | inr v => simp [word, Graph.side, mapped]
  -- Chain of inequalities in Weighted.sound_on collapses to EQUALITY!
  have hle_cuts : ∑ slot : Slots caps, g.cutWeight (R slot.1) (mapped slot) ≤
      ∑ i, ((k * a i : Nat) : NNReal) * g.cutWeight (L i) (bulk i) := by
    have h1 : (∑ slot : Slots caps, (1 : NNReal) * g.cutWeight (R slot.1) (mapped slot)) ≤
        ∑ i, ((k * a i : Nat) : NNReal) * g.cutWeight (L i) (bulk i) := by
      rw [cut_identity, cut_identity]
      simp_rw [hm]
      induction g.edges with
      | nil => exact le_rfl
      | cons e es ih =>
        exact add_le_add (mul_le_mul_of_nonneg_right
          (hlip _ (hinD e.left) _ (hinD e.right)) zero_le) ih
    simpa using h1
  have hsum_ent_eq : ∑ slot : Slots caps, g.entropy (R slot.1) =
      ∑ i, ((k * a i : Nat) : NNReal) * g.cutWeight (L i) (bulk i) := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, caps,
      Nat.cast_mul, mul_assoc, ← Finset.mul_sum]
    simp_rw [hmin]
    rw [htight]
  have hsum_eq : ∑ slot : Slots caps, g.cutWeight (R slot.1) (mapped slot) =
      ∑ slot : Slots caps, g.entropy (R slot.1) :=
    le_antisymm (hsum_ent_eq ▸ hle_cuts)
      (Finset.sum_le_sum fun slot _ => g.entropy_le_cut (R slot.1) (mapped slot))
  -- Since every term satisfies entropy ≤ cutWeight and sums agree, every term is equal!
  have hterm_eq : ∀ slot : Slots caps, g.cutWeight (R slot.1) (mapped slot) = g.entropy (R slot.1) := by
    classical
    intro slot
    have hle_slot : g.entropy (R slot.1) ≤ g.cutWeight (R slot.1) (mapped slot) :=
      g.entropy_le_cut (R slot.1) (mapped slot)
    have hrest_le : ∑ s' ∈ Finset.univ.erase slot, g.entropy (R s'.1) ≤
        ∑ s' ∈ Finset.univ.erase slot, g.cutWeight (R s'.1) (mapped s') :=
      Finset.sum_le_sum fun s' _ => g.entropy_le_cut (R s'.1) (mapped s')
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun s' : Slots caps => g.cutWeight (R s'.1) (mapped s'))
      (Finset.mem_univ slot)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun s' : Slots caps => g.entropy (R s'.1))
      (Finset.mem_univ slot)
    have hR1 : (g.cutWeight (R slot.1) (mapped slot) : ℝ) +
        (∑ s' ∈ Finset.univ.erase slot, (g.cutWeight (R s'.1) (mapped s') : ℝ)) =
        (g.entropy (R slot.1) : ℝ) +
        (∑ s' ∈ Finset.univ.erase slot, (g.entropy (R s'.1) : ℝ)) := by
      have := congrArg (fun z : NNReal => (z : ℝ)) hsum_eq
      rw [← hsplit1, ← hsplit2] at this
      simpa [NNReal.coe_add, NNReal.coe_sum] using this
    have hle_slotR : (g.entropy (R slot.1) : ℝ) ≤ (g.cutWeight (R slot.1) (mapped slot) : ℝ) :=
      NNReal.coe_le_coe.mpr hle_slot
    have hrest_leR : (∑ s' ∈ Finset.univ.erase slot, (g.entropy (R s'.1) : ℝ)) ≤
        (∑ s' ∈ Finset.univ.erase slot, (g.cutWeight (R s'.1) (mapped s') : ℝ)) := by
      simpa [NNReal.coe_sum] using NNReal.coe_le_coe.mpr hrest_le
    exact NNReal.coe_injective (by linarith)
  have _ := hk
  simpa [mapped, f, unary, x] using hterm_eq ⟨j, s⟩

/-- **Interior-Value Tie-Forcing Corollary:**
Under the hypotheses of `contraction_tight_forces_level_cut_tight`, if ANY bulk vertex `v₀ : Fin b`
attains a strictly interior contraction value `0 < C.value (word g L bulk (.inr v₀)) j < k * b' j`,
then `R j` has **at least two distinct minimum cuts** (`U₁ ≠ U₂`, both achieving `g.entropy (R j)`)! -/
theorem contraction_interior_value_forces_cut_tie {I J : Type} [Fintype I] [Fintype J]
    {p t b : Nat} {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (hk : 0 < k) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (hinD : ∀ v, D (word g L bulk v))
    (htight : ∑ j, (b' j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) (v₀ : Fin b)
    (hpos : 0 < C.value (word g L bulk (.inr v₀)) j)
    (hlt : C.value (word g L bulk (.inr v₀)) j < k * b' j) :
    ∃ U₁ U₂ : Finset (Fin b),
      U₁ ≠ U₂ ∧ g.cutWeight (R j) U₁ = g.entropy (R j) ∧ g.cutWeight (R j) U₂ = g.entropy (R j) := by
  let s₁ : Fin (k * b' j) := ⟨0, by omega⟩
  let s₂ : Fin (k * b' j) := ⟨k * b' j - 1, by omega⟩
  let U₁ := Finset.univ.filter fun v : Fin b => s₁.val < C.value (word g L bulk (.inr v)) j
  let U₂ := Finset.univ.filter fun v : Fin b => s₂.val < C.value (word g L bulk (.inr v)) j
  refine ⟨U₁, U₂, ?_,
    contraction_tight_forces_level_cut_tight C hk g bulk hmin hinD htight j s₁,
    contraction_tight_forces_level_cut_tight C hk g bulk hmin hinD htight j s₂⟩
  intro hEq
  have hin1 : v₀ ∈ U₁ := by simp [U₁, s₁, hpos]
  have hnot2 : v₀ ∉ U₂ := by simp [U₂, s₂]; omega
  rw [hEq] at hin1
  exact hnot2 hin1

end ComplementarySlackness

end Emergence.Reconstruction.SubmodularCrossing
