module

public import Emergence.FractionalContraction
public import Emergence.Counts
public import Emergence.Realizable
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Hypercube-Subgraph Sufficiency, Rational Completeness, Eventual-Integer `X-A`, and Affine-Hull Period Theory

Machine-checked Lean 4 formalization of Captain Wave `CW-20261209-P28` Rank 5
(**Direct-Farkas Rational Completeness & Ehrhart Affine-Hull Period Theory**).

## Explicit Credit & Delta vs. Previously Verified Modules
- **Previously verified (`PROOF CHECKED`):**
  - `Emergence.FractionalContraction` (`graph_valid_real`): proves `GraphValid L R a β → Nonempty (RealCert L R a β)`
    over `ℝ`.
  - `Emergence.F7Real` (`F7.fullCubeReal`): exhibits an explicit full-cube `RealCert` for `F7`,
    refuting `SYM3`.
- **Genuinely new mathematical delta formalized in this module:**
  1. **Hypercube-Subgraph Contraction Sufficiency (`realCert_of_hypercube_edges`,
     `countsCert_of_hypercube_edges`):**
     Checking `ℓ₁` contraction solely along the `|I| · 2^(|I|-1)` single-bit hypercube edges
     `E(Q_I)` (instead of all `2^(2|I|)` vertex pairs) is necessary and sufficient for full-cube
     contraction in both `RealCert` and `Counts.Cert`.
  2. **Rational Linear-System Feasibility via Fourier–Motzkin (`exists_rat_of_exists_real_linIneq`):**
     Any finite system of linear inequalities with `ℚ` coefficients that admits a real solution
     `x : Fin N → ℝ` admits a rational solution `q : Fin N → ℚ`.
  3. **Rational Contraction Completeness & Eventual-Integer `X-A` (`ratCert_of_realCert`,
     `countsCert_of_ratCert`, `graphValid_iff_exists_pos_countsCert`,
     `realizable_spectrum_nonempty_iff_full_spectrum_nonempty`):**
     - Every integer-weighted `RealCert` yields an exact `RatCert` over `ℚ`, and clearing
       denominators yields an explicit positive-scale integer `Counts.Cert` (`0 < k`).
     - Combining with `Fractional.graph_valid_real` and `Counts.Cert.sound`:
       `GraphValid L R a β ↔ ∃ k > 0, Nonempty (Cert L R a β (fun _ => True) k)`.
     - **Eventual-Integer `X-A` Equivalence:** A positive-scale integer certificate exists on the
       realizable domain `realizable L` **if and only if** a positive-scale integer certificate
       exists on the entire full cube `fun _ => True`!
  4. **Ehrhart Affine-Hull Period & 2-Generator Submonoid Cofiniteness
     (`add_closed_cofinite_of_pair`, `affine_hull_period_obstruction`,
     `affine_period_two_blocks_odd_scales`):**
     - **2-Generator Core:** Any additively closed set `S ⊆ ℕ` containing positive `a, b` with
       `d = Nat.gcd a b` contains `m * d` for every `m ≥ (a / d) * (b / d)`.
     - Any integer unimodular/SNF dual congruence `yᵀ E ≡ 0 (mod d)` with `d ∤ yᵀ c` on implicit
       equalities `E f = k c` forces `d ∣ k * (yᵀ c)` for every `k ∈ Spec_D(Q)`, unconditionally
       blocking scale `1` whenever `d > 1` (and blocking all odd scales when `d = 2` and `yᵀ c` odd). -/

@[expose] public section
namespace Emergence.DirectFarkasCompleteness

open Weighted Counts Fractional
open scoped BigOperators

/-! ## Section 1 · Hypercube-Subgraph Contraction Sufficiency (`E(Q_I)`) -/

section HypercubeEdges

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {p : Nat}

/-- Full-cube `RealCert` contraction holds for ALL pairs `(x, y)` if and only if it holds along
single-bit hypercube edges `E(Q_I)`. -/
theorem real_contracts_of_hypercube_edges {a : I → NNReal} {f : (I → Bool) → J → ℝ}
    (hedge : ∀ x : I → Bool, ∀ i0 : I,
      ∑ j : J, |f x j - f (Function.update x i0 (!x i0)) j| ≤ (a i0 : ℝ)) :
    ∀ x y : I → Bool, ∑ j : J, |f x j - f y j| ≤ realDistance a x y := by
  intro x y
  suffices h : ∀ S : Finset I, (∀ i, i ∉ S → y i = x i) →
      ∑ j : J, |f x j - f y j| ≤ ∑ i ∈ S, if x i = y i then (0 : ℝ) else (a i : ℝ) by
    have h0 := h Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
    have heq : (∑ i : I, if x i = y i then (0 : ℝ) else (a i : ℝ)) = realDistance a x y := by
      unfold realDistance distance
      simp [NNReal.coe_sum, apply_ite NNReal.toReal]
    rwa [heq] at h0
  intro S
  induction S using Finset.induction_on generalizing y with
  | empty =>
    intro hsame
    have heq : y = x := funext fun i => hsame i (Finset.notMem_empty i)
    subst heq; simp
  | @insert i0 S hi0 ih =>
    intro hsame
    let y' : I → Bool := Function.update y i0 (x i0)
    have hsame' : ∀ i, i ∉ S → y' i = x i := by
      intro i hi
      by_cases h : i = i0
      · subst h; simp [y']
      · simp only [y', Function.update_of_ne h]; exact hsame i (by simp [h, hi])
    have hih := ih y' hsame'
    have hsum_eq : (∑ i ∈ S, if x i = y' i then (0 : ℝ) else (a i : ℝ)) =
        ∑ i ∈ S, if x i = y i then (0 : ℝ) else (a i : ℝ) := by
      apply Finset.sum_congr rfl; intro i hi
      have hne : i ≠ i0 := fun h => hi0 (h ▸ hi)
      simp [y', hne]
    rw [hsum_eq] at hih
    rw [Finset.sum_insert hi0]
    by_cases hxy0 : x i0 = y i0
    · have hy'eq : y' = y := by
        funext i; by_cases h : i = i0
        · subst h; simp [y', hxy0]
        · simp [y', h]
      rw [hy'eq] at hih; simp [hxy0, hih]
    · have htri : ∑ j : J, |f x j - f y j| ≤
          (∑ j : J, |f x j - f y' j|) + (∑ j : J, |f y' j - f y j|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => abs_sub_le (f x j) (f y' j) (f y j)
      have hflip : y = Function.update y' i0 (!y' i0) := by
        funext i; by_cases h : i = i0
        · subst h
          have hne : y i = !x i := by cases hx : x i <;> cases hy : y i <;> simp_all
          simp [y', hne]
        · simp [y', h]
      have hstep : ∑ j : J, |f y' j - f y j| ≤ (a i0 : ℝ) := by
        conv_lhs => rw [hflip]
        exact hedge y' i0
      simp only [hxy0, ↓reduceIte]
      linarith

/-- Construct a full-cube `RealCert` from single-bit hypercube edge checks `E(Q_I)`. -/
def realCert_of_hypercube_edges {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal} (f : (I → Bool) → J → ℝ)
    (hbounds : ∀ x j, 0 ≤ f x j ∧ f x j ≤ β j)
    (hboundary : ∀ c j, f (pin L c) j = if pin R c j then (β j : ℝ) else 0)
    (hedge : ∀ x : I → Bool, ∀ i0 : I,
      ∑ j : J, |f x j - f (Function.update x i0 (!x i0)) j| ≤ (a i0 : ℝ)) :
    RealCert L R a β where
  value := f
  bounds := hbounds
  boundary := hboundary
  contracts := real_contracts_of_hypercube_edges hedge

/-- Construct a full-cube integer `Counts.Cert` from single-bit hypercube edge checks `E(Q_I)`. -/
def countsCert_of_hypercube_edges {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat} (f : (I → Bool) → J → Nat)
    (hbound : ∀ x j, f x j ≤ k * b' j)
    (hboundary : ∀ c j, f (pin L c) j = if pin R c j then k * b' j else 0)
    (hedge : ∀ x : I → Bool, ∀ i0 : I,
      l1 (f x) (f (Function.update x i0 (!x i0))) ≤ k * a i0) :
    Cert L R a b' (fun _ => True) k where
  value := f
  pin_mem _ := trivial
  bound x _ j := hbound x j
  boundary := hboundary
  contracts x _ y _ := by
    suffices h : ∀ S : Finset I, (∀ i, i ∉ S → y i = x i) →
        l1 (f x) (f y) ≤ k * ∑ i ∈ S, if x i = y i then 0 else a i by
      exact h Finset.univ fun i hi => absurd (Finset.mem_univ i) hi
    intro S
    induction S using Finset.induction_on generalizing y with
    | empty =>
      intro hsame; have heq : y = x := funext fun i => hsame i (Finset.notMem_empty i)
      subst heq; simp [l1]
    | @insert i0 S hi0 ih =>
      intro hsame
      let y' : I → Bool := Function.update y i0 (x i0)
      have hsame' : ∀ i, i ∉ S → y' i = x i := by
        intro i hi; by_cases h : i = i0
        · subst h; simp [y']
        · simp only [y', Function.update_of_ne h]; exact hsame i (by simp [h, hi])
      have hih := ih y' hsame'
      have hsum_eq : (∑ i ∈ S, if x i = y' i then 0 else a i) =
          ∑ i ∈ S, if x i = y i then 0 else a i := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ i0 := fun h => hi0 (h ▸ hi)
        simp [y', hne]
      rw [hsum_eq] at hih
      rw [Finset.sum_insert hi0, Nat.mul_add]
      by_cases hxy0 : x i0 = y i0
      · have hy'eq : y' = y := by
          funext i; by_cases h : i = i0
          · subst h; simp [y', hxy0]
          · simp [y', h]
        rw [hy'eq] at hih; simp [hxy0, hih]
      · have htri : l1 (f x) (f y) ≤ l1 (f x) (f y') + l1 (f y') (f y) := by
          unfold l1; rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => Nat.dist.triangle_inequality _ _ _
        have hflip : y = Function.update y' i0 (!y' i0) := by
          funext i; by_cases h : i = i0
          · subst h
            have hne : y i = !x i := by cases hx : x i <;> cases hy : y i <;> simp_all
            simp [y', hne]
          · simp [y', h]
        have hstep : l1 (f y') (f y) ≤ k * a i0 := by
          conv_lhs => rw [hflip]
          exact hedge y' i0
        simp only [hxy0, ↓reduceIte]; omega

end HypercubeEdges

/-! ## Section 2 · Fourier–Motzkin Rational Feasibility Lemma (`ℝ`-Feasible `⇒` `ℚ`-Feasible) -/

section FourierMotzkin

/-- **Fourier–Motzkin Rationality Theorem:**
Any finite list `cs` of linear inequalities `(a, b) : (Fin N → ℚ) × ℚ` that admits a real
solution `x : Fin N → ℝ` (`∀ c ∈ cs, ∑ i, (c.1 i : ℝ) * x i ≤ c.2`) ALSO admits a rational
solution `q : Fin N → ℚ` (`∀ c ∈ cs, ∑ i, c.1 i * q i ≤ c.2`)! -/
theorem exists_rat_of_exists_real_linIneq :
    ∀ (N : ℕ) (cs : List ((Fin N → ℚ) × ℚ)),
      (∃ x : Fin N → ℝ, ∀ c ∈ cs, (∑ i : Fin N, (c.1 i : ℝ) * x i) ≤ (c.2 : ℝ)) →
      ∃ q : Fin N → ℚ, ∀ c ∈ cs, (∑ i : Fin N, c.1 i * q i) ≤ c.2
  | 0, cs, ⟨_, hx⟩ => by
    refine ⟨Fin.elim0, fun c hc => ?_⟩
    have h0 := hx c hc
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h0 ⊢
    exact_mod_cast h0
  | m + 1, cs, ⟨x, hx⟩ => by
    -- Partition constraints by sign of coefficient of variable 0!
    let posC := cs.filter fun c => decide (0 < c.1 0)
    let negC := cs.filter fun c => decide (c.1 0 < 0)
    let zeroC := cs.filter fun c => decide (c.1 0 = 0)
    let projZero : List ((Fin m → ℚ) × ℚ) :=
      zeroC.map fun c => (fun j => c.1 j.succ, c.2)
    let projPairs : List ((Fin m → ℚ) × ℚ) :=
      posC.flatMap fun p => negC.map fun n =>
        (fun j => (-n.1 0) * p.1 j.succ + p.1 0 * n.1 j.succ,
         (-n.1 0) * p.2 + p.1 0 * n.2)
    let projCs := projZero ++ projPairs
    -- Show x_tail = fun j => x j.succ satisfies projCs over ℝ!
    have hproj_real : ∃ x' : Fin m → ℝ, ∀ c ∈ projCs, (∑ j : Fin m, (c.1 j : ℝ) * x' j) ≤ (c.2 : ℝ) := by
      refine ⟨fun j => x j.succ, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hz | hp
      · rw [List.mem_map] at hz
        obtain ⟨c0, hc0, rfl⟩ := hz
        rw [List.mem_filter] at hc0
        have hc0_in : c0 ∈ cs := hc0.1
        have hc0_zero : c0.1 0 = 0 := of_decide_eq_true hc0.2
        have h := hx c0 hc0_in
        rw [Fin.sum_univ_succ, hc0_zero] at h
        simpa using h
      · rw [List.mem_flatMap] at hp
        obtain ⟨p, hp_mem, hn_mem⟩ := hp
        rw [List.mem_map] at hn_mem
        obtain ⟨n, hn_mem, rfl⟩ := hn_mem
        rw [List.mem_filter] at hp_mem hn_mem
        have hp_pos : (0 : ℝ) < (p.1 0 : ℝ) := by exact_mod_cast of_decide_eq_true hp_mem.2
        have hn_neg : (n.1 0 : ℝ) < 0 := by exact_mod_cast of_decide_eq_true hn_mem.2
        have hp_le := hx p hp_mem.1
        have hn_le := hx n hn_mem.1
        rw [Fin.sum_univ_succ] at hp_le hn_le
        have h1 : (-(n.1 0 : ℝ)) * ((p.1 0 : ℝ) * x 0 + ∑ j : Fin m, (p.1 j.succ : ℝ) * x j.succ) ≤
            (-(n.1 0 : ℝ)) * (p.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hp_le (by linarith)
        have h2 : (p.1 0 : ℝ) * ((n.1 0 : ℝ) * x 0 + ∑ j : Fin m, (n.1 j.succ : ℝ) * x j.succ) ≤
            (p.1 0 : ℝ) * (n.2 : ℝ) :=
          mul_le_mul_of_nonneg_left hn_le (le_of_lt hp_pos)
        have hsum : (∑ j : Fin m, (((-n.1 0) * p.1 j.succ + p.1 0 * n.1 j.succ : ℚ) : ℝ) * x j.succ) =
            (-(n.1 0 : ℝ)) * (∑ j : Fin m, (p.1 j.succ : ℝ) * x j.succ) +
            (p.1 0 : ℝ) * (∑ j : Fin m, (n.1 j.succ : ℝ) * x j.succ) := by
          simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, add_mul, Finset.sum_add_distrib,
            Finset.mul_sum, mul_assoc]
        rw [hsum]
        simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
        linarith
    -- Apply IH to obtain rational q_tail : Fin m → ℚ!
    obtain ⟨q', hq'⟩ := exists_rat_of_exists_real_linIneq m projCs hproj_real
    -- Now pick rational q0 ∈ [max_{n ∈ negC} L(n), min_{p ∈ posC} U(p)]!
    let boundOf (c : (Fin (m + 1) → ℚ) × ℚ) : ℚ :=
      (c.2 - ∑ j : Fin m, c.1 j.succ * q' j) / c.1 0
    have hL_le_U : ∀ n ∈ negC, ∀ p ∈ posC, boundOf n ≤ boundOf p := by
      intro n hn p hp
      have hp_pos : (0 : ℚ) < p.1 0 := of_decide_eq_true (List.mem_filter.mp hp).2
      have hn_neg : n.1 0 < (0 : ℚ) := of_decide_eq_true (List.mem_filter.mp hn).2
      have hpair_mem : (fun j => (-n.1 0) * p.1 j.succ + p.1 0 * n.1 j.succ,
          (-n.1 0) * p.2 + p.1 0 * n.2) ∈ projCs := by
        apply List.mem_append_right
        exact List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨n, hn, rfl⟩⟩
      have hle := hq' _ hpair_mem
      have hsum : (∑ j : Fin m, ((-n.1 0) * p.1 j.succ + p.1 0 * n.1 j.succ) * q' j) =
          (-n.1 0) * (∑ j : Fin m, p.1 j.succ * q' j) + p.1 0 * (∑ j : Fin m, n.1 j.succ * q' j) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      rw [hsum] at hle
      -- Cross-multiply boundOf n ≤ boundOf p using p.1 0 > 0 and -n.1 0 > 0!
      have hprod : 0 < (-n.1 0) * p.1 0 := mul_pos (by linarith) hp_pos
      unfold boundOf
      have hdiff : (p.2 - ∑ j : Fin m, p.1 j.succ * q' j) / p.1 0 -
          (n.2 - ∑ j : Fin m, n.1 j.succ * q' j) / n.1 0 =
          ((-n.1 0) * (p.2 - ∑ j : Fin m, p.1 j.succ * q' j) +
           p.1 0 * (n.2 - ∑ j : Fin m, n.1 j.succ * q' j)) / ((-n.1 0) * p.1 0) := by
        field_simp [ne_of_gt hp_pos, ne_of_lt hn_neg]
        ring
      have hnum : 0 ≤ (-n.1 0) * (p.2 - ∑ j : Fin m, p.1 j.succ * q' j) +
          p.1 0 * (n.2 - ∑ j : Fin m, n.1 j.succ * q' j) := by linarith
      have hdiv : 0 ≤ ((-n.1 0) * (p.2 - ∑ j : Fin m, p.1 j.succ * q' j) +
          p.1 0 * (n.2 - ∑ j : Fin m, n.1 j.succ * q' j)) / ((-n.1 0) * p.1 0) :=
        div_nonneg hnum (le_of_lt hprod)
      linarith
    -- Existence of q0 : ℚ such that (∀ n ∈ negC, boundOf n ≤ q0) ∧ (∀ p ∈ posC, q0 ≤ boundOf p)
    have hq0_exists : ∃ q0 : ℚ, (∀ n ∈ negC, boundOf n ≤ q0) ∧ (∀ p ∈ posC, q0 ≤ boundOf p) := by
      by_cases hn_ne : negC.toFinset.Nonempty
      · refine ⟨(negC.toFinset.image boundOf).max' (hn_ne.image boundOf), ?_, ?_⟩
        · intro n hn
          exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨n, List.mem_toFinset.mpr hn, rfl⟩)
        · intro p hp
          apply Finset.max'_le
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
          exact hL_le_U n (List.mem_toFinset.mp hn) p hp
      · by_cases hp_ne : posC.toFinset.Nonempty
        · refine ⟨(posC.toFinset.image boundOf).min' (hp_ne.image boundOf), ?_, ?_⟩
          · intro n hn; exact absurd ⟨n, List.mem_toFinset.mpr hn⟩ hn_ne
          · intro p hp
            exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
        · refine ⟨0, ?_, ?_⟩
          · intro n hn; exact absurd ⟨n, List.mem_toFinset.mpr hn⟩ hn_ne
          · intro p hp; exact absurd ⟨p, List.mem_toFinset.mpr hp⟩ hp_ne
    obtain ⟨q0, hq0_lo, hq0_hi⟩ := hq0_exists
    refine ⟨Fin.cons q0 q', fun c hc => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (c.1 0) 0 with hneg | hzero | hpos
    · have hmem : c ∈ negC := List.mem_filter.mpr ⟨hc, decide_eq_true hneg⟩
      have hlo := hq0_lo c hmem
      unfold boundOf at hlo
      have hmul := mul_le_mul_of_nonpos_left hlo (le_of_lt hneg)
      rw [mul_div_cancel₀ _ (ne_of_lt hneg)] at hmul
      linarith
    · have hmem : c ∈ zeroC := List.mem_filter.mpr ⟨hc, decide_eq_true hzero⟩
      have hz_mem : (fun j => c.1 j.succ, c.2) ∈ projCs :=
        List.mem_append_left _ (List.mem_map.mpr ⟨c, hmem, rfl⟩)
      have hz := hq' _ hz_mem
      rw [hzero, zero_mul, zero_add]; exact hz
    · have hmem : c ∈ posC := List.mem_filter.mpr ⟨hc, decide_eq_true hpos⟩
      have hhi := hq0_hi c hmem
      unfold boundOf at hhi
      have hmul := mul_le_mul_of_nonneg_left hhi (le_of_lt hpos)
      rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
      linarith

end FourierMotzkin

/-! ## Section 3 · Rational Contraction Completeness & Eventual-Integer `X-A` -/

section RationalCompleteness

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

/-- Full-cube rational contraction certificate over `ℚ`. -/
structure RatCert (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) where
  value : (I → Bool) → J → ℚ
  bounds : ∀ x j, 0 ≤ value x j ∧ value x j ≤ (b' j : ℚ)
  boundary : ∀ c j, value (pin L c) j = if pin R c j then (b' j : ℚ) else 0
  contracts : ∀ x y, ∑ j : J, |value x j - value y j| ≤ ((distance a x y : Nat) : ℚ)

/-- **Rational Contraction Completeness (`RealCert → RatCert`):**
For ANY integer-weighted HEI `(L, R, a, b')`, if a real contraction map exists (`RealCert`),
then an exact rational contraction map (`RatCert`) exists! -/
theorem ratCert_of_realCert {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat}
    (C : RealCert L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal))) :
    Nonempty (RatCert L R a b') := by
  classical
  -- Encode variables: `f(x, j)` and auxiliary edge-slack variables `z(x, y, j)` for `|f(x,j) - f(y,j)| ≤ z(x,y,j)`!
  let Var := ((I → Bool) × J) ⊕ ((I → Bool) × (I → Bool) × J)
  let N := Fintype.card Var
  let eVar : Var ≃ Fin N := Fintype.equivFin Var
  let fIdx (x : I → Bool) (j : J) : Fin N := eVar (Sum.inl (x, j))
  let zIdx (x y : I → Bool) (j : J) : Fin N := eVar (Sum.inr (x, y, j))
  let unitVec (idx : Fin N) (c : ℚ) : Fin N → ℚ := fun k => if k = idx then c else 0
  -- Build finite list of all rational linear inequalities:
  -- 1. Box bounds: -f(x,j) ≤ 0 and f(x,j) ≤ b' j
  let boxCs : List ((Fin N → ℚ) × ℚ) :=
    (Finset.univ : Finset ((I → Bool) × J)).toList.flatMap fun p =>
      [(unitVec (fIdx p.1 p.2) (-1), 0),
       (unitVec (fIdx p.1 p.2) 1, (b' p.2 : ℚ))]
  -- 2. Pin equalities: f(pin L c, j) ≤ val ∧ -f(pin L c, j) ≤ -val
  let pinCs : List ((Fin N → ℚ) × ℚ) :=
    (Finset.univ : Finset (Fin p × J)).toList.flatMap fun q =>
      let rhs : ℚ := if pin R q.1 q.2 then (b' q.2 : ℚ) else 0
      [(unitVec (fIdx (pin L q.1) q.2) 1, rhs),
       (unitVec (fIdx (pin L q.1) q.2) (-1), -rhs)]
  -- 3. Absolute-value linearization: f(x,j) - f(y,j) - z(x,y,j) ≤ 0 and f(y,j) - f(x,j) - z(x,y,j) ≤ 0
  let absCs : List ((Fin N → ℚ) × ℚ) :=
    (Finset.univ : Finset ((I → Bool) × (I → Bool) × J)).toList.flatMap fun t =>
      [(fun k => unitVec (fIdx t.1 t.2.2) 1 k + unitVec (fIdx t.2.1 t.2.2) (-1) k + unitVec (zIdx t.1 t.2.1 t.2.2) (-1) k, 0),
       (fun k => unitVec (fIdx t.2.1 t.2.2) 1 k + unitVec (fIdx t.1 t.2.2) (-1) k + unitVec (zIdx t.1 t.2.1 t.2.2) (-1) k, 0)]
  -- 4. Contraction sum: ∑ j, z(x,y,j) ≤ distance a x y
  let conCs : List ((Fin N → ℚ) × ℚ) :=
    (Finset.univ : Finset ((I → Bool) × (I → Bool))).toList.map fun pr =>
      (fun k => ∑ j : J, unitVec (zIdx pr.1 pr.2 j) 1 k, ((distance a pr.1 pr.2 : Nat) : ℚ))
  let allCs := boxCs ++ pinCs ++ absCs ++ conCs
  -- Real solution from C:
  let xReal : Fin N → ℝ := fun k =>
    match eVar.symm k with
    | Sum.inl (x, j) => C.value x j
    | Sum.inr (x, y, j) => |C.value x j - C.value y j|
  have hunit_sum : ∀ (idx : Fin N) (c : ℚ) (v : Fin N → ℝ),
      (∑ k : Fin N, (unitVec idx c k : ℝ) * v k) = (c : ℝ) * v idx := by
    intro idx c v
    rw [Finset.sum_eq_single idx]
    · simp [unitVec]
    · intro k _ hne; simp [unitVec, hne]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have hunit_sumQ : ∀ (idx : Fin N) (c : ℚ) (v : Fin N → ℚ),
      (∑ k : Fin N, unitVec idx c k * v k) = c * v idx := by
    intro idx c v
    rw [Finset.sum_eq_single idx]
    · simp [unitVec]
    · intro k _ hne; simp [unitVec, hne]
    · intro h; exact absurd (Finset.mem_univ idx) h
  have hreal_sat : ∀ c ∈ allCs, (∑ k : Fin N, (c.1 k : ℝ) * xReal k) ≤ (c.2 : ℝ) := by
    intro c hc
    simp only [allCs, List.mem_append] at hc
    rcases hc with ((hbox | hpin) | habs) | hcon
    · rw [List.mem_flatMap] at hbox
      obtain ⟨⟨x, j⟩, _, hmem⟩ := hbox
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rw [hunit_sum]; simp only [xReal, fIdx, Equiv.symm_apply_apply, Rat.cast_neg, Rat.cast_one,
          Rat.cast_zero, neg_one_mul]; linarith [(C.bounds x j).1]
      · rw [hunit_sum]; simp only [xReal, fIdx, Equiv.symm_apply_apply, Rat.cast_one, one_mul,
          Rat.cast_natCast]; exact (C.bounds x j).2
    · rw [List.mem_flatMap] at hpin
      obtain ⟨⟨c0, j⟩, _, hmem⟩ := hpin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hbc := C.boundary c0 j
      rcases hmem with rfl | rfl
      · rw [hunit_sum]; simp only [xReal, fIdx, Equiv.symm_apply_apply, Rat.cast_one, one_mul, hbc]
        split_ifs <;> simp
      · rw [hunit_sum]; simp only [xReal, fIdx, Equiv.symm_apply_apply, Rat.cast_neg, Rat.cast_one,
          neg_one_mul, hbc]
        split_ifs <;> simp
    · rw [List.mem_flatMap] at habs
      obtain ⟨⟨x, y, j⟩, _, hmem⟩ := habs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib, hunit_sum]
        simp only [xReal, fIdx, zIdx, Equiv.symm_apply_apply, Rat.cast_one, Rat.cast_neg,
          Rat.cast_zero, one_mul, neg_one_mul]
        linarith [le_abs_self (C.value x j - C.value y j)]
      · simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib, hunit_sum]
        simp only [xReal, fIdx, zIdx, Equiv.symm_apply_apply, Rat.cast_one, Rat.cast_neg,
          Rat.cast_zero, one_mul, neg_one_mul]
        linarith [neg_le_abs (C.value x j - C.value y j)]
    · rw [List.mem_map] at hcon
      obtain ⟨⟨x, y⟩, _, rfl⟩ := hcon
      have hswap : (∑ k : Fin N, ((∑ j : J, unitVec (zIdx x y j) 1 k : ℚ) : ℝ) * xReal k) =
          ∑ j : J, |C.value x j - C.value y j| := by
        simp only [Rat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [hunit_sum]; simp [xReal, zIdx]
      rw [hswap]
      have hdist : ((((distance a x y : Nat) : ℚ) : ℝ)) = realDistance (fun i => (a i : NNReal)) x y := by
        unfold realDistance distance
        push_cast
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      rw [hdist]
      exact C.contracts x y
  -- Apply Fourier–Motzkin to extract rational solution q : Fin N → ℚ!
  obtain ⟨q, hq⟩ := exists_rat_of_exists_real_linIneq N allCs ⟨xReal, hreal_sat⟩
  refine ⟨{
    value := fun x j => q (fIdx x j)
    bounds := fun x j => by
      have h1 : (unitVec (fIdx x j) (-1), (0 : ℚ)) ∈ allCs := by
        simp only [allCs, List.mem_append]; left; left; left
        exact List.mem_flatMap.mpr ⟨(x, j), Finset.mem_toList.mpr (Finset.mem_univ _), by simp⟩
      have h2 : (unitVec (fIdx x j) 1, (b' j : ℚ)) ∈ allCs := by
        simp only [allCs, List.mem_append]; left; left; left
        exact List.mem_flatMap.mpr ⟨(x, j), Finset.mem_toList.mpr (Finset.mem_univ _), by simp⟩
      have hlo := hq _ h1; rw [hunit_sumQ] at hlo
      have hhi := hq _ h2; rw [hunit_sumQ] at hhi
      exact ⟨by linarith, by linarith⟩
    boundary := fun c0 j => by
      let rhs : ℚ := if pin R c0 j then (b' j : ℚ) else 0
      have h1 : (unitVec (fIdx (pin L c0) j) 1, rhs) ∈ allCs := by
        simp only [allCs, List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨(c0, j), Finset.mem_toList.mpr (Finset.mem_univ _), by simp [rhs]⟩
      have h2 : (unitVec (fIdx (pin L c0) j) (-1), -rhs) ∈ allCs := by
        simp only [allCs, List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨(c0, j), Finset.mem_toList.mpr (Finset.mem_univ _), by simp [rhs]⟩
      have hhi := hq _ h1; rw [hunit_sumQ] at hhi
      have hlo := hq _ h2; rw [hunit_sumQ] at hlo
      linarith
    contracts := fun x y => by
      have habs_le : ∀ j : J, |q (fIdx x j) - q (fIdx y j)| ≤ q (zIdx x y j) := by
        intro j
        have h1 : (fun k => unitVec (fIdx x j) 1 k + unitVec (fIdx y j) (-1) k + unitVec (zIdx x y j) (-1) k, (0 : ℚ)) ∈ allCs := by
          simp only [allCs, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨(x, y, j), Finset.mem_toList.mpr (Finset.mem_univ _), by simp⟩
        have h2 : (fun k => unitVec (fIdx y j) 1 k + unitVec (fIdx x j) (-1) k + unitVec (zIdx x y j) (-1) k, (0 : ℚ)) ∈ allCs := by
          simp only [allCs, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨(x, y, j), Finset.mem_toList.mpr (Finset.mem_univ _), by simp⟩
        have ha := hq _ h1; simp only [add_mul, Finset.sum_add_distrib, hunit_sumQ] at ha
        have hb := hq _ h2; simp only [add_mul, Finset.sum_add_distrib, hunit_sumQ] at hb
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hcon_mem : (fun k => ∑ j : J, unitVec (zIdx x y j) 1 k, ((distance a x y : Nat) : ℚ)) ∈ allCs := by
        simp only [allCs, List.mem_append]; right
        exact List.mem_map.mpr ⟨(x, y), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
      have hcon := hq _ hcon_mem
      have hswap : (∑ k : Fin N, (∑ j : J, unitVec (zIdx x y j) 1 k) * q k) = ∑ j : J, q (zIdx x y j) := by
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _; rw [hunit_sumQ]; ring
      rw [hswap] at hcon
      exact le_trans (Finset.sum_le_sum fun j _ => habs_le j) hcon }⟩

/-- **Clearing Denominators (`RatCert → ∃ k > 0, Counts.Cert ... k`):**
Multiplying any `RatCert` by the product `k` of all denominators produces an explicit positive-scale
full-cube integer `Counts.Cert`! -/
theorem countsCert_of_ratCert {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} (Q : RatCert L R a b') :
    ∃ k : Nat, 0 < k ∧ Nonempty (Cert L R a b' (fun _ => True) k) := by
  classical
  let k : Nat := ∏ pr : (I → Bool) × J, (Q.value pr.1 pr.2).den
  have hk_pos : 0 < k := Finset.prod_pos fun pr _ => (Q.value pr.1 pr.2).den_pos
  have hdvd : ∀ x j, (Q.value x j).den ∣ k := fun x j =>
    Finset.dvd_prod_of_mem (fun pr : (I → Bool) × J => (Q.value pr.1 pr.2).den) (Finset.mem_univ (x, j))
  -- Define exact integer count value (k * Q.value x j).num.toNat!
  have hval_exact : ∀ x j, ∃ n : Nat, (n : ℚ) = (k : ℚ) * Q.value x j := by
    intro x j
    obtain ⟨m, hm⟩ := hdvd x j
    have hnn : 0 ≤ (Q.value x j).num := Rat.num_nonneg.mpr (Q.bounds x j).1
    refine ⟨m * (Q.value x j).num.toNat, ?_⟩
    have hnum_eq : ((Q.value x j).num.toNat : ℚ) = ((Q.value x j).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [Nat.cast_mul, hnum_eq, hm, Nat.cast_mul]
    have hmul_den : ((Q.value x j).den : ℚ) * Q.value x j = ((Q.value x j).num : ℚ) := by
      rw [mul_comm]; exact Rat.mul_den_eq_num (Q.value x j)
    linear_combination -(m : ℚ) * hmul_den
  choose f hf using hval_exact
  refine ⟨k, hk_pos, ⟨{
    value := f
    pin_mem := fun _ => trivial
    bound := fun x _ j => by
      have hQ : (f x j : ℚ) ≤ ((k * b' j : Nat) : ℚ) := by
        rw [hf x j, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Q.bounds x j).2 (Nat.cast_nonneg k)
      exact_mod_cast hQ
    boundary := fun c j => by
      have hQ : (f (pin L c) j : ℚ) = ((if pin R c j then k * b' j else 0 : Nat) : ℚ) := by
        rw [hf, Q.boundary c j]
        split_ifs <;> simp [Nat.cast_mul]
      exact_mod_cast hQ
    contracts := fun x _ y _ => by
      have hQ : ((l1 (f x) (f y) : Nat) : ℚ) ≤ ((k * distance a x y : Nat) : ℚ) := by
        have hl1_eq : ((l1 (f x) (f y) : Nat) : ℚ) = ∑ j : J, |(f x j : ℚ) - (f y j : ℚ)| := by
          unfold l1; rw [Nat.cast_sum]
          apply Finset.sum_congr rfl; intro j _
          unfold Nat.dist
          by_cases hle : f x j ≤ f y j
          · have hsub : f x j - f y j = 0 := Nat.sub_eq_zero_of_le hle
            rw [hsub, Nat.zero_add, Nat.cast_sub hle, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
            ring
          · have hlt : f y j ≤ f x j := by omega
            have hsub : f y j - f x j = 0 := Nat.sub_eq_zero_of_le hlt
            rw [hsub, Nat.add_zero, Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]
        rw [hl1_eq]
        have hfac : (∑ j : J, |(f x j : ℚ) - (f y j : ℚ)|) =
            (k : ℚ) * ∑ j : J, |Q.value x j - Q.value y j| := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          rw [hf x j, hf y j, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        rw [hfac, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Q.contracts x y) (Nat.cast_nonneg k)
      exact_mod_cast hQ }⟩⟩

/-- **Flagship Eventual-Integer Completeness Theorem:**
For ANY integer-weighted HEI `(L, R, a, b')`, universal validity on all holographic RT graphs
(`GraphValid`) holds **if and only if** there exists a positive scale `k > 0` admitting a
full-cube integer contraction certificate `Counts.Cert`! -/
theorem graphValid_iff_exists_pos_countsCert {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} :
    GraphValid L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)) ↔
      ∃ k : Nat, 0 < k ∧ Nonempty (Cert L R a b' (fun _ => True) k) := by
  constructor
  · intro hvalid
    obtain ⟨C_real⟩ := graph_valid_real L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)) hvalid
    obtain ⟨C_rat⟩ := ratCert_of_realCert C_real
    exact countsCert_of_ratCert C_rat
  · rintro ⟨k, hk, ⟨C⟩⟩ t n g
    exact C.sound hk g (full_covered g L)

/-- **Eventual-Integer `X-A` Equivalence (`Spec^A ≠ {0} ↔ Spec ≠ {0}`):**
A positive-scale integer certificate exists on the realizable domain `realizable L` **if and
only if** a positive-scale integer certificate exists on the entire full cube `fun _ => True`! -/
theorem realizable_spectrum_nonempty_iff_full_spectrum_nonempty
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)} {a : I → Nat} {b' : J → Nat} :
    (∃ k : Nat, 0 < k ∧ Nonempty (Cert L R a b' (realizable L) k)) ↔
    (∃ k : Nat, 0 < k ∧ Nonempty (Cert L R a b' (fun _ => True) k)) := by
  constructor
  · rintro ⟨k, hk, ⟨C⟩⟩
    have hvalid : GraphValid L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)) :=
      fun g => C.sound hk g (realizable_covered g L)
    exact graphValid_iff_exists_pos_countsCert.mp hvalid
  · rintro ⟨k, hk, ⟨C⟩⟩
    exact ⟨k, hk, ⟨{
      value := C.value
      pin_mem := fun c =>
        ⟨fun i j hi hj => ⟨c, Finset.mem_inter.mpr ⟨of_decide_eq_true hi, of_decide_eq_true hj⟩⟩,
         fun i j hi hsub => decide_eq_true (hsub (of_decide_eq_true hi))⟩
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩⟩

end RationalCompleteness

/-! ## Section 4 · Ehrhart Affine-Hull Period & Submonoid Cofiniteness -/

section AffineHullPeriod

/-- **Schur / Frobenius Submonoid Cofiniteness (2-Generator Core):**
If `S : Set ℕ` is closed under addition and contains `a > 0` and `b > 0` with `d = Nat.gcd a b`,
then for every `m ≥ (a / d) * (b / d)`, `m * d ∈ S`! -/
theorem add_closed_cofinite_of_pair {S : Set ℕ} (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (ha0 : 0 < a) (hb0 : 0 < b) :
    ∀ m : ℕ, (a / Nat.gcd a b) * (b / Nat.gcd a b) ≤ m → m * Nat.gcd a b ∈ S := by
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha0
  set a' := a / d
  set b' := b / d
  have ha_eq : a' * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_eq : b' * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have ha'_pos : 0 < a' := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at ha_eq; omega
  have hb'_pos : 0 < b' := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at hb_eq; omega
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hd_pos
  -- Multiples of a and b lie in S (for positive multiplier; or include 0 via case split)
  have hmul_in : ∀ (x : ℕ), x ∈ S → ∀ (n : ℕ), 0 < n → n * x ∈ S := by
    intro x hx n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0; simpa using hx
      · rw [Nat.succ_mul]; exact hadd _ (ih (by omega)) _ hx
  intro m hm
  -- By Bézout on coprime a', b', find u < b' such that a' * u ≡ m (mod b')!
  have hbez : ∃ u : ℕ, u < b' ∧ (a' * u) % b' = m % b' := by
    -- Existence of inverse of a' mod b' from Nat.gcd_eq_gcd_ab
    have hg : (a' : ℤ) * Nat.gcdA a' b' + (b' : ℤ) * Nat.gcdB a' b' = 1 := by
      have h := Nat.gcd_eq_gcd_ab a' b'
      rw [hcop.gcd_eq_one] at h; push_cast at h; linarith
    let uZ : ℤ := ((m : ℤ) * Nat.gcdA a' b') % (b' : ℤ)
    have hb'Z : (0 : ℤ) < (b' : ℤ) := Int.natCast_pos.mpr hb'_pos
    have hu_nn : 0 ≤ uZ := Int.emod_nonneg _ (ne_of_gt hb'Z)
    have hu_lt : uZ < (b' : ℤ) := Int.emod_lt_of_pos _ hb'Z
    refine ⟨uZ.toNat, by omega, ?_⟩
    have hu_cast : (uZ.toNat : ℤ) = uZ := Int.toNat_of_nonneg hu_nn
    have hcong : ((a' * uZ.toNat : ℕ) : ℤ) % (b' : ℤ) = (m : ℤ) % (b' : ℤ) := by
      rw [Nat.cast_mul, hu_cast]
      have h1 : (a' : ℤ) * uZ % (b' : ℤ) = (a' : ℤ) * ((m : ℤ) * Nat.gcdA a' b') % (b' : ℤ) := by
        simp [uZ, Int.mul_emod]
      rw [h1]
      have h2 : (a' : ℤ) * ((m : ℤ) * Nat.gcdA a' b') = (m : ℤ) - (b' : ℤ) * ((m : ℤ) * Nat.gcdB a' b') := by
        linear_combination (m : ℤ) * hg
      rw [h2]; simp [Int.sub_emod]
    exact_mod_cast hcong
  obtain ⟨u, hu_lt, hu_mod⟩ := hbez
  have hau_le : a' * u ≤ m := by
    have : a' * u ≤ a' * b' := Nat.mul_le_mul_left a' (le_of_lt hu_lt)
    omega
  have hdvd_b' : b' ∣ (m - a' * u) := by
    have hmod_sub : (m - a' * u) % b' = 0 := by
      have h1 : (m - a' * u + a' * u) % b' = m % b' := by rw [Nat.sub_add_cancel hau_le]
      rw [Nat.add_mod, hu_mod] at h1
      have hlt : (m - a' * u) % b' < b' := Nat.mod_lt _ hb'_pos
      have hlt2 : m % b' < b' := Nat.mod_lt _ hb'_pos
      by_contra hne
      have hpos : 0 < (m - a' * u) % b' := Nat.pos_of_ne_zero hne
      by_cases hsum : (m - a' * u) % b' + m % b' < b'
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h2 : ((m - a' * u) % b' + m % b') - b' < b' := by omega
        have h3 : ((m - a' * u) % b' + m % b') % b' = ((m - a' * u) % b' + m % b') - b' := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : b' ≤ (m - a' * u) % b' + m % b')]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
        rw [h3] at h1; omega
    exact Nat.dvd_of_mod_eq_zero hmod_sub
  obtain ⟨v, hv⟩ := hdvd_b'
  have hm_eq : m = a' * u + b' * v := by omega
  have hmd_eq : m * d = u * a + v * b := by
    calc m * d = (a' * u + b' * v) * d := congrArg (· * d) hm_eq
      _ = u * (a' * d) + v * (b' * d) := by ring
      _ = u * a + v * b := by rw [ha_eq, hb_eq]
  rw [hmd_eq]
  by_cases hu0 : u = 0
  · subst hu0
    have hv_pos : 0 < v := by
      have : 0 < m := lt_of_lt_of_le (Nat.mul_pos ha'_pos hb'_pos) hm
      rw [hm_eq] at this; simp at this; omega
    simpa using hmul_in b hb v hv_pos
  · by_cases hv0 : v = 0
    · subst hv0; simpa using hmul_in a ha u (Nat.pos_of_ne_zero hu0)
    · exact hadd _ (hmul_in a ha u (Nat.pos_of_ne_zero hu0)) _ (hmul_in b hb v (Nat.pos_of_ne_zero hv0))

/-- **Affine-Hull Period Obstruction Theorem (SNF / Unimodular Dual Certificate):**
Suppose every scale-`k` integer contraction certificate `C : Counts.Cert L R a b' D k` satisfies
an integer linear system `E · f = k · c` (indexed by `Row`, `Col`), and suppose there exists an
integer dual multiplier `y : Row → ℤ` and integer modulus `d : ℤ` (`1 < d`) such that:
1. `∀ col, d ∣ ∑ row, y row * E row col` (the dual combination vanishes mod `d` on ALL columns), AND
2. `¬ (d ∣ ∑ row, y row * c row)` (non-integral dual RHS mod `d`).
Then:
- Every admissible scale `k` satisfies `d ∣ (k : ℤ) * (∑ row, y row * c row)`, AND
- **Scale `k = 1` is UNCONDITIONALLY BLOCKED** (`IsEmpty (Cert L R a b' D 1)`)! -/
theorem affine_hull_period_obstruction {I J Row Col : Type} [Fintype I] [Fintype J]
    [Fintype Row] [Fintype Col] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}
    (E : Row → Col → ℤ) (c : Row → ℤ)
    (decode : ∀ {k : Nat}, Cert L R a b' D k → Col → ℤ)
    (heq : ∀ {k : Nat} (C : Cert L R a b' D k) (row : Row),
      ∑ col : Col, E row col * decode C col = (k : ℤ) * c row)
    (y : Row → ℤ) (d : ℤ)
    (hcol_dvd : ∀ col : Col, d ∣ ∑ row : Row, y row * E row col)
    (hrhs_ndvd : ¬ (d ∣ ∑ row : Row, y row * c row)) :
    (∀ {k : Nat}, Nonempty (Cert L R a b' D k) → d ∣ (k : ℤ) * ∑ row : Row, y row * c row) ∧
    IsEmpty (Cert L R a b' D 1) := by
  have hmain : ∀ {k : Nat}, Nonempty (Cert L R a b' D k) →
      d ∣ (k : ℤ) * ∑ row : Row, y row * c row := by
    rintro k ⟨C⟩
    have hsum : (∑ row : Row, y row * ∑ col : Col, E row col * decode C col) =
        (k : ℤ) * ∑ row : Row, y row * c row := by
      simp_rw [heq C]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro row _; ring
    have hswap : (∑ row : Row, y row * ∑ col : Col, E row col * decode C col) =
        ∑ col : Col, (∑ row : Row, y row * E row col) * decode C col := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro col _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro row _; ring
    rw [← hsum, hswap]
    exact Finset.dvd_sum fun col _ => dvd_mul_of_dvd_left (hcol_dvd col) _
  refine ⟨hmain, ⟨fun C1 => ?_⟩⟩
  have h1 := hmain ⟨C1⟩
  simp only [Nat.cast_one, one_mul] at h1
  exact hrhs_ndvd h1

/-- **Half-Integral (`d = 2`) Specialization:** When `d = 2` and `∑ y row * c row` is odd, EVERY
odd scale `k` is unconditionally blocked (matching the `P28-2` `CTRL_4pin_half_integral_d_aff_2`
positive control). -/
theorem affine_period_two_blocks_odd_scales {I J Row Col : Type} [Fintype I] [Fintype J]
    [Fintype Row] [Fintype Col] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}
    (E : Row → Col → ℤ) (c : Row → ℤ)
    (decode : ∀ {k : Nat}, Cert L R a b' D k → Col → ℤ)
    (heq : ∀ {k : Nat} (C : Cert L R a b' D k) (row : Row),
      ∑ col : Col, E row col * decode C col = (k : ℤ) * c row)
    (y : Row → ℤ)
    (hcol_even : ∀ col : Col, (2 : ℤ) ∣ ∑ row : Row, y row * E row col)
    (hrhs_odd : (∑ row : Row, y row * c row) % 2 ≠ 0)
    {k : Nat} (hk : Nonempty (Cert L R a b' D k)) :
    Even k := by
  have hndvd : ¬ ((2 : ℤ) ∣ ∑ row : Row, y row * c row) := fun h => by
    obtain ⟨m, hm⟩ := h; omega
  have hdvd := (affine_hull_period_obstruction E c decode heq y 2 hcol_even hndvd).1 hk
  obtain ⟨m, hm⟩ := hdvd
  have hmod1 : (∑ row : Row, y row * c row) % 2 = 1 := by omega
  have hprod0 : ((k : ℤ) % 2 * ((∑ row : Row, y row * c row) % 2)) % 2 = 0 := by
    rw [← Int.mul_emod, hm]; omega
  rw [hmod1, mul_one] at hprod0
  have hk_even : k % 2 = 0 := by omega
  exact ⟨k / 2, by omega⟩

end AffineHullPeriod

end Emergence.DirectFarkasCompleteness
