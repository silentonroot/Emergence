module

public import Emergence.Reconstruction.Q4b.Checker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Generic Active-Cut Rank-Deficit Non-Uniqueness Theorem for Q4b (`k = 3`)

Formalizes the Phase XVII Objective 5 (Safeguard 4) structural non-uniqueness mechanism directly for
`Emergence.Reconstruction.Q4b.Realizes k S w` over `ℝ`:

1. **`nonunique_of_strict_cut_ker` (General `k`):**
   Given ANY realization `w₀` of `S` with `k` interior vertices, an active min-cut selector
   `B₀ : Fin 31 → ℕ` that is **strictly tie-free** (`∀ i, ∀ B < 2^k, B ≠ B₀ i → S_i < cut k X_i B w₀`),
   and ANY nonzero perturbation `v : ℕ → ℕ → ℝ` (`∃ p ∈ pairs k, v p.1 p.2 ≠ 0`) supported on the
   strictly positive edges of `w₀` (`w₀ p = 0 → v p = 0`) that lies in the kernel of all 31 active
   min-cut functionals (`∀ i, cut k X_i (B₀ i) v = 0`):
   - There exists `ε > 0` such that `w_t := w₀ + t · v` satisfies `Realizes k S w_t` for all `t ∈ (-ε, ε)`.
   - Because `Equiv.Perm (Fin k)` is finite (`k!` elements), pigeonhole yields an explicit `t ∈ (0, ε)`
     such that `w_t` is NOT equivalent to `w₀` under ANY interior relabelling `π : Equiv.Perm (Fin k)`.
2. **`k3_tie_free_open_support_nonunique` (`k = 3` Dimension-Counting Corollary):**
   Since `pairs 3` has `36` distinct edges and there are only `31` splits (`31 < 36`), ANY tie-free
   `k = 3` realization `w₀` whose strictly-positive edge support `P_pos ⊆ pairs 3` has cardinality
   `31 < P_pos.length` (in particular, any full-support tie-free `k = 3` realization!) automatically
   admits a nonzero kernel perturbation `v` by rank-nullity (`Module.finrank`), and is therefore
   unconditionally non-unique over `ℝ`.

**Explicit Safeguard 4 Scope Boundary:** Exceptional codimension-`≥ 5` multi-cut tie strata (where
the strict tie-free hypothesis fails) and sparse realizations with `|P_pos| ≤ 31` remain **explicitly
open** — this theorem does NOT claim universal non-uniqueness across all `κ_bip ≥ 3` vectors.
-/

@[expose] public section

namespace Emergence.Reconstruction.Q4b.K3RankDeficit

open Emergence.Reconstruction.Q4b

/-- Linearity of `cut k X B` under affine combinations `w₀ + t • v`. -/
lemma cut_add_smul (k : ℕ) (X : List ℕ) (B : ℕ) (w₀ v : ℕ → ℕ → ℝ) (t : ℝ) :
    cut k X B (fun a b => w₀ a b + t * v a b) = cut k X B w₀ + t * cut k X B v := by
  unfold cut
  suffices ∀ l : List (ℕ × ℕ),
      (l.map fun p => if crosses X B p then w₀ p.1 p.2 + t * v p.1 p.2 else 0).sum =
      (l.map fun p => if crosses X B p then w₀ p.1 p.2 else 0).sum +
      t * (l.map fun p => if crosses X B p then v p.1 p.2 else 0).sum from this (pairs k)
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases crosses X B p
    · simp
    · simp; ring

/-- Two realizations are equivalent up to interior-vertex relabelling `π : Equiv.Perm (Fin k)`
(with symmetric edge lookup `min`/`max` matching `Q4b.NonUnique`). -/
def EqUpToPerm (k : ℕ) (w₁ w₂ : ℕ → ℕ → ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin k),
    ∀ p ∈ pairs k, w₁ p.1 p.2 = w₂ (min (liftV π p.1) (liftV π p.2)) (max (liftV π p.1) (liftV π p.2))

private lemma exists_pos_bound_on_list {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ a ∈ l, 0 < f a) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ l, δ ≤ f a := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    rcases ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) with ⟨δ, hδ, hle⟩
    refine ⟨min (f a) δ, lt_min (hf a (List.mem_cons_self ..)) hδ, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hle b hbl)

/-- **Universal Tie-Free Kernel Non-Uniqueness Theorem (Phase XVII Obj 5):**
If `w₀` realizes `S` with `k` interior vertices, every split `i < 31` has a unique strictly minimal
cut `B₀ i < 2 ^ k`, and `v` is a nonzero perturbation supported on strictly positive edges of `w₀`
lying in the kernel of all 31 active min-cuts, then there exist `w₁, w₂` both realizing `S` that are
not equivalent under any interior permutation `π : Equiv.Perm (Fin k)`. -/
theorem nonunique_of_strict_cut_ker (k : ℕ) (S : List ℕ) (w₀ v : ℕ → ℕ → ℝ)
    (B₀ : Fin 31 → ℕ)
    (hreal : Realizes k S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ k)
    (hB₀_eq : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ k, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut k (splits.getD i.1 []) B w₀)
    (hsupp : ∀ p ∈ pairs k, w₀ p.1 p.2 = 0 → v p.1 p.2 = 0)
    (hker : ∀ i : Fin 31, cut k (splits.getD i.1 []) (B₀ i) v = 0)
    (hne : ∃ p ∈ pairs k, v p.1 p.2 ≠ 0) :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ, Realizes k S w₁ ∧ Realizes k S w₂ ∧ ¬ EqUpToPerm k w₁ w₂ := by
  -- 1. Build a uniform ε > 0 preserving edge nonnegativity and all non-active cut inequalities!
  -- Edge nonnegativity slack: for every p ∈ pairs k with v p ≠ 0, w₀ p > 0 so w₀ p / (|v p| + 1) > 0.
  have hedge_pos : ∀ p ∈ pairs k,
      0 < (if v p.1 p.2 = 0 then (1 : ℝ) else w₀ p.1 p.2 / (|v p.1 p.2| + 1)) := by
    intro p hp
    by_cases hv : v p.1 p.2 = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      have hnn := hreal.1 p hp
      have hne0 : w₀ p.1 p.2 ≠ 0 := fun h0 => hv (hsupp p hp h0)
      have hpos : 0 < w₀ p.1 p.2 := lt_of_le_of_ne hnn (Ne.symm hne0)
      have hden : 0 < |v p.1 p.2| + 1 := by positivity
      exact div_pos hpos hden
  rcases exists_pos_bound_on_list (pairs k) _ hedge_pos with ⟨ε₁, hε₁, hle₁⟩
  -- Cut slack over all pairs (i, B) ∈ Fin 31 × Fin (2^k) with B ≠ B₀ i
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
  rcases exists_pos_bound_on_list cutList _ hcut_pos with ⟨ε₂, hε₂, hle₂⟩
  set ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂

  -- 2. Show w_t := w₀ + t * v realizes S for every t ∈ (0, ε)
  have hreal_t : ∀ t : ℝ, 0 < t → t < ε → Realizes k S (fun a b => w₀ a b + t * v a b) := by
    intro t ht0 htε
    have ht1 : t < ε₁ := lt_of_lt_of_le htε (min_le_left _ _)
    have ht2 : t < ε₂ := lt_of_lt_of_le htε (min_le_right _ _)
    refine ⟨fun p hp => ?_, fun i hi => ⟨fun B hB => ?_, ?_⟩⟩
    · by_cases hv : v p.1 p.2 = 0
      · simp [hv, hreal.1 p hp]
      · have hbound := hle₁ p hp
        simp only [hv, ↓reduceIte] at hbound
        have hden : 0 < |v p.1 p.2| + 1 := by positivity
        have hmul : t * (|v p.1 p.2| + 1) ≤ w₀ p.1 p.2 := by
          have hle_t : t ≤ w₀ p.1 p.2 / (|v p.1 p.2| + 1) := le_trans ht1.le hbound
          exact (le_div_iff₀ hden).mp hle_t
        have hneg : -|v p.1 p.2| ≤ v p.1 p.2 := neg_abs_le _
        have htv : -(t * |v p.1 p.2|) ≤ t * v p.1 p.2 := by nlinarith
        nlinarith
    · rw [cut_add_smul]
      let ii : Fin 31 := ⟨i, hi⟩
      by_cases hBeq : B = B₀ ii
      · rw [hBeq, hB₀_eq ii, hker ii]; linarith
      · have hmem : (ii, ⟨B, hB⟩) ∈ cutList := by
          simp only [cutList, List.mem_flatMap, List.mem_map]
          exact ⟨ii, List.mem_finRange ii, ⟨B, hB⟩, List.mem_finRange _, rfl⟩
        have hbound := hle₂ (ii, ⟨B, hB⟩) hmem
        simp only [hBeq, ↓reduceIte] at hbound
        have hden : 0 < |cut k (splits.getD i []) B v| + 1 := by positivity
        have hle_t : t ≤ (cut k (splits.getD i []) B w₀ - ((S.getD i 0 : ℕ) : ℝ)) /
            (|cut k (splits.getD i []) B v| + 1) := le_trans ht2.le hbound
        have hmul : t * (|cut k (splits.getD i []) B v| + 1) ≤
            cut k (splits.getD i []) B w₀ - ((S.getD i 0 : ℕ) : ℝ) := (le_div_iff₀ hden).mp hle_t
        have hneg : -|cut k (splits.getD i []) B v| ≤ cut k (splits.getD i []) B v := neg_abs_le _
        nlinarith
    · let ii : Fin 31 := ⟨i, hi⟩
      refine ⟨B₀ ii, hB₀_lt ii, ?_⟩
      rw [cut_add_smul, hB₀_eq ii, hker ii]; ring

  -- 3. Pigeonhole over finite Equiv.Perm (Fin k): there exists n < k! + 1 with w_{t_n} not EqUpToPerm to w₀!
  rcases hne with ⟨p₀, hp₀, hvp₀⟩
  let N : ℕ := Fintype.card (Equiv.Perm (Fin k)) + 1
  let tVal : Fin N → ℝ := fun n => ε / ((n.1 : ℝ) + 2)
  have htVal_pos : ∀ n : Fin N, 0 < tVal n := fun n => div_pos hε (by positivity)
  have htVal_lt : ∀ n : Fin N, tVal n < ε := fun n => by
    unfold tVal
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n.1 : ℝ) + 2)]
    nlinarith
  by_contra hall
  push Not at hall
  -- Every n : Fin N has a permutation π_n such that w_{t_n} = π_n · w₀ on pairs k
  have hex : ∀ n : Fin N, ∃ π : Equiv.Perm (Fin k),
      w₀ p₀.1 p₀.2 + tVal n * v p₀.1 p₀.2 =
      w₀ (min (liftV π p₀.1) (liftV π p₀.2)) (max (liftV π p₀.1) (liftV π p₀.2)) := by
    intro n
    have heq := hall (fun a b => w₀ a b + tVal n * v a b) w₀
      (hreal_t (tVal n) (htVal_pos n) (htVal_lt n)) hreal
    rcases heq with ⟨π, hπ⟩
    exact ⟨π, hπ p₀ hp₀⟩
  choose fπ hfπ using hex
  have hlt : Fintype.card (Equiv.Perm (Fin k)) < Fintype.card (Fin N) := by
    simp [N]
  rcases Fintype.exists_ne_map_eq_of_card_lt fπ hlt with ⟨n₁, n₂, hne_n, hsame⟩
  have h1 := hfπ n₁
  have h2 := hfπ n₂
  rw [hsame] at h1
  have ht_eq : tVal n₁ = tVal n₂ := by
    have hmul_eq : (tVal n₁ - tVal n₂) * v p₀.1 p₀.2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul_eq with h0 | hv0
    · linarith
    · exact False.elim (hvp₀ hv0)
  -- But tVal is strictly injective on Fin N!
  have hden1 : (0 : ℝ) < (n₁.1 : ℝ) + 2 := by positivity
  have hden2 : (0 : ℝ) < (n₂.1 : ℝ) + 2 := by positivity
  have hcross : ε * ((n₂.1 : ℝ) + 2) = ε * ((n₁.1 : ℝ) + 2) := by
    have h := (div_eq_div_iff hden1.ne' hden2.ne').mp ht_eq
    linarith
  have hn_real : (n₁.1 : ℝ) = (n₂.1 : ℝ) := by
    have := mul_left_cancel₀ hε.ne' hcross
    linarith
  have hn_eq : n₁.1 = n₂.1 := by exact_mod_cast hn_real
  exact hne_n (Fin.ext hn_eq)

/-- Edge count of `K_{6+3}`: `(pairs 3).length = 36`. -/
lemma pairs3_length : (pairs 3).length = 36 := by decide

/-- No duplicate edges in `pairs 3`. -/
lemma pairs3_nodup : (pairs 3).Nodup := by decide

/-- **Generic `k = 3` Active-Cut Rank-Deficit Non-Uniqueness Corollary (Phase XVII Obj 5):**
Let `w₀` be ANY tie-free `k = 3` realization of `S` whose strictly positive edge support
`P_pos := (pairs 3).filter (fun p => decide (0 < w₀ p.1 p.2))` (or any nodup sublist `P_pos ⊆ pairs 3`
of strictly positive edges) satisfies `31 < P_pos.length` (in particular, ANY full-support tie-free
`k = 3` realization, since `(pairs 3).length = 36 > 31`).
Then linear-algebra rank-nullity (`Module.finrank`) produces a nonzero active-cut kernel direction,
proving `S` has inequivalent `k = 3` realizations over `ℝ`.

*Explicit Safeguard 4 scope boundary:* Exceptional codimension-`≥ 5` multi-cut tie strata (where
`hstrict` fails) and sparse supports with `|P_pos| ≤ 31` remain explicitly open. -/
theorem k3_tie_free_open_support_nonunique (S : List ℕ) (w₀ : ℕ → ℕ → ℝ)
    (B₀ : Fin 31 → ℕ)
    (P_pos : List (ℕ × ℕ))
    (hP_nodup : P_pos.Nodup)
    (hP_sub : ∀ p ∈ P_pos, p ∈ pairs 3)
    (hP_pos : ∀ p ∈ P_pos, 0 < w₀ p.1 p.2)
    (hP_card : 31 < P_pos.length)
    (hreal : Realizes 3 S w₀)
    (hB₀_lt : ∀ i : Fin 31, B₀ i < 2 ^ 3)
    (hB₀_eq : ∀ i : Fin 31, cut 3 (splits.getD i.1 []) (B₀ i) w₀ = ((S.getD i.1 0 : ℕ) : ℝ))
    (hstrict : ∀ i : Fin 31, ∀ B < 2 ^ 3, B ≠ B₀ i →
      ((S.getD i.1 0 : ℕ) : ℝ) < cut 3 (splits.getD i.1 []) B w₀) :
    ∃ w₁ w₂ : ℕ → ℕ → ℝ, Realizes 3 S w₁ ∧ Realizes 3 S w₂ ∧ ¬ EqUpToPerm 3 w₁ w₂ := by
  classical
  -- Linear map M : (Fin P_pos.length → ℝ) →ₗ[ℝ] (Fin 31 → ℝ) evaluating the 31 active cuts
  let liftVec : (Fin P_pos.length → ℝ) → (ℕ → ℕ → ℝ) := fun x a b =>
    if h : (a, b) ∈ P_pos then x ⟨P_pos.idxOf (a, b), List.idxOf_lt_length_of_mem h⟩ else 0
  let M : (Fin P_pos.length → ℝ) →ₗ[ℝ] (Fin 31 → ℝ) :=
    { toFun := fun x i =>
        ∑ j : Fin P_pos.length,
          if crosses (splits.getD i.1 []) (B₀ i) (P_pos.get j) then x j else 0
      map_add' := fun x y => by
        ext i; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases crosses (splits.getD i.1 []) (B₀ i) (P_pos.get j) <;> simp
      map_smul' := fun c x => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases crosses (splits.getD i.1 []) (B₀ i) (P_pos.get j) <;> simp }
  -- Rank-nullity: finrank(codomain) = 31 < P_pos.length = finrank(domain) => ker M is nontrivial!
  have hfin : Module.finrank ℝ (Fin 31 → ℝ) < Module.finrank ℝ (Fin P_pos.length → ℝ) := by
    simpa [Module.finrank_fintype_fun_eq_card] using hP_card
  obtain ⟨x, hx_ker, hx_ne⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hfin)
  have hMx : M x = 0 := LinearMap.mem_ker.mp hx_ker
  -- Show liftVec x satisfies all hypotheses of nonunique_of_strict_cut_ker!
  have hsupp : ∀ p ∈ pairs 3, w₀ p.1 p.2 = 0 → liftVec x p.1 p.2 = 0 := by
    intro p _ hw0
    dsimp [liftVec]
    by_cases hm : (p.1, p.2) ∈ P_pos
    · have := hP_pos p hm; linarith
    · simp [hm]
  have hne_v : ∃ p ∈ pairs 3, liftVec x p.1 p.2 ≠ 0 := by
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
    rw [hfin_eq]
    exact hj
  have hker_cut : ∀ i : Fin 31, cut 3 (splits.getD i.1 []) (B₀ i) (liftVec x) = 0 := by
    intro i
    have hMi : M x i = 0 := congrFun hMx i
    -- Equate cut sum over pairs 3 (zero outside P_pos) with Finset sum over P_pos
    unfold cut
    have hpairs_eq : ((pairs 3).map fun p =>
        if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0).sum =
        (P_pos.map fun p =>
          if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0).sum := by
      have h1 : ((pairs 3).map fun p =>
          if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0).sum =
          ∑ p ∈ (pairs 3).toFinset,
            if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0 := by
        rw [List.sum_toFinset _ pairs3_nodup]
      have h2 : (P_pos.map fun p =>
          if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0).sum =
          ∑ p ∈ P_pos.toFinset,
            if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0 := by
        rw [List.sum_toFinset _ hP_nodup]
      rw [h1, h2]
      refine (Finset.sum_subset (fun p hp => List.mem_toFinset.mpr (hP_sub p (List.mem_toFinset.mp hp))) ?_).symm
      intro p _ hpnot
      have hnotP : (p.1, p.2) ∉ P_pos := by
        rw [Prod.eta]; exact fun h => hpnot (List.mem_toFinset.mpr h)
      simp [liftVec, hnotP]
    rw [hpairs_eq]
    have hfin_sum : (P_pos.map fun p =>
        if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0).sum = M x i := by
      have hmap : P_pos.map (fun p => if crosses (splits.getD i.1 []) (B₀ i) p then liftVec x p.1 p.2 else 0) =
          List.ofFn (fun j : Fin P_pos.length =>
            if crosses (splits.getD i.1 []) (B₀ i) (P_pos.get j) then x j else 0) := by
        apply List.ext_getElem
        · simp
        · intro m hm1 hm2
          have hm : m < P_pos.length := by simpa using hm1
          simp only [List.getElem_map, List.getElem_ofFn]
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
      rw [hmap]
      simp [M, Fin.sum_univ_def, List.sum_ofFn]
    rw [hfin_sum, hMi]
  exact nonunique_of_strict_cut_ker 3 S w₀ (liftVec x) B₀ hreal hB₀_lt hB₀_eq hstrict hsupp hker_cut hne_v

end Emergence.Reconstruction.Q4b.K3RankDeficit
