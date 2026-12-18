module

public import Emergence.CoinWeighingStar
public import Emergence.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Full-Cube Connected Non-Padded Superexponential Superbalanced Scaling (`E_s` & `C(2 Q(T, ω))`)

Machine-checked Lean 4 formalization of the Phase XXVII flagship superbalanced scaling theorems,
building directly on `Emergence.StarSpectrum` and `Emergence.CoinWeighingStar`:

1. **Elementary Scale-1 Full-Cube Contraction Map for `E_s = C(SA_s)` (`eSVert`, `eSAll`,
   `eS_step_le_one`, `eS_full_cube_cert`, `eS_valid`):**
   For any finite linearly ordered set `V` of cardinality `s ≥ 3`, the closed-form map
   `f_i(G) = 2 deg_G(i) - |E(G)| - 1` (truncated `Nat` subtraction = `max(0, ·)`) and
   `f_V(G) = 1_{|E(G)| > 0}` is a scale-1 full-cube integer contraction map for the superbalanced
   subadditivity lift `E_s = ∑_{u < v} S(uv) - (s - 2) ∑_i S(i) - S(V)`.
2. **Direct Superbalancing of Paired Coin-Weighing Stars (`sb_superbalanced`, `sb_lower_bound`,
   `sb_upper_bound_full_cube`, `sb_full_spectrum`, `sb_realizable_spectrum`, `sb_valid`):**
   For any paired coin-weighing star `Q(T, ω)` with `p ≥ 2` (`N = 2p + 1` parties, `m ≥ 2` coins)
   and primitive positive balance vector `ω` summing to `q` (automatically even), the primitive
   (`gcd = 1`), zero-spectator, connected, non-padded (not a disjoint-party sum) superbalanced
   inequality `Q̂(T, ω) = C(2 Q(T, ω))` satisfies:
   - ALL `C(N + 1, 2)` Bell values vanish identically (`sb_superbalanced`);
   - Every LHS weight is strictly positive and every co-singleton has coefficient `1`
     (`sb_lhs_weights_pos`, `sb_primitive_coeff_one`);
   - All RHS regions are pairwise distinct (`sb_rhs_injective`);
   - Both the full-cube and realizable-domain spectra equal `(q / 2) ℕ` identically
     (`sb_full_spectrum`, `sb_realizable_spectrum`);
   - `Q̂(T, ω)` is universally valid on all RT graphs (`sb_valid`).
3. **Concrete Arbitrary-`N` Superbalanced Families (`djHat_*` & `weighing_matrix_superbalanced_*`):**
   - `djHat`: explicit connected, non-padded superbalanced family `D̂_j = C(2 D_j)` on
     `N_j = 4j + 7` parties with exact full-cube and realizable-domain spectrum `2^(j + 1) ℕ`
     (`kmin(D̂_j) = 2^((N_j - 3) / 4)`, exponential in `N`).
   - `weighing_matrix_superbalanced_spectrum`: converts any `n × m` (`n ≥ 2`, `m ≥ 2`) `±1`
     weighing matrix `B` with a primitive all-nonzero kernel vector `w` spanning the `ℕ`-balance
     space into a connected, non-padded superbalanced `(2n + 1)`-party HEI with exact full-cube
     and realizable-domain spectrum `(q / 2) ℕ` and `∀ K, |w K| ≤ q` (bridging external
     Alon–Vũ [1997] matrices to asymptotic superexponential `N^((1/4 - o(1))N)` full-cube
     superbalanced scaling as `n → ∞`).

**Scope Boundary:** Every `Q̂(T, ω)` is a nonnegative combination of `E_{p+1}` (hence MMI-implied)
and is therefore NOT a facet of `HEC_N`. -/

@[expose] public section
namespace Emergence.SuperbalancedScaling

open Weighted Counts ExtensionTheory StarSpectrum CoinWeighingStar
open scoped BigOperators

/-! ## Section 1 · Elementary Full-Cube Contraction Map for `E_s = C(SA_s)` on Arbitrary `V` -/

section SuperbalancedSA

/-- Unordered pairs `{u, v} ⊆ V` with `u < v`. -/
abbrev EdgeOn {α : Type*} [LinearOrder α] (V : Finset α) :=
  {e : α × α // e.1 ∈ V ∧ e.2 ∈ V ∧ e.1 < e.2}

/-- Degree of vertex `i` in the graph `x : EdgeOn V → Bool`. -/
def degOn {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (i : α) : Nat :=
  (Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = i ∨ e.1.2 = i)).card

/-- Total number of active edges in `x : EdgeOn V → Bool`. -/
def edgeCountOn {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) : Nat :=
  (Finset.univ.filter fun e : EdgeOn V => x e = true).card

/-- Vertex coordinate of the closed-form scale-1 map `f^(s)` on `V`:
`max(0, 2 * deg(i) - |E| - 1)` (written natively as truncated `Nat` subtraction). -/
def eSVert {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (i : α) : Nat :=
  2 * degOn V x i - edgeCountOn V x - 1

/-- Indicator coordinate of `f^(s)` on `V`: `1` iff `|E| > 0`. -/
def eSAll {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) : Nat :=
  if 0 < edgeCountOn V x then 1 else 0

private theorem edgeOn_eq_of_mem_pair {α : Type*} [LinearOrder α] {V : Finset α}
    {i j : α} (hij : i ≠ j) {e1 e2 : EdgeOn V}
    (h1i : e1.1.1 = i ∨ e1.1.2 = i) (h1j : e1.1.1 = j ∨ e1.1.2 = j)
    (h2i : e2.1.1 = i ∨ e2.1.2 = i) (h2j : e2.1.1 = j ∨ e2.1.2 = j) : e1 = e2 := by
  have h1lt := e1.2.2.2
  have h2lt := e2.2.2.2
  apply Subtype.ext
  rcases h1i with h1i | h1i <;> rcases h1j with h1j | h1j
  · exact absurd (h1i.symm.trans h1j) hij
  · rcases h2i with h2i | h2i <;> rcases h2j with h2j | h2j
    · exact absurd (h2i.symm.trans h2j) hij
    · exact Prod.ext (h1i.trans h2i.symm) (h1j.trans h2j.symm)
    · exact absurd (lt_trans (h1i ▸ h1j ▸ h1lt) (h2j ▸ h2i ▸ h2lt)) (lt_irrefl _)
    · exact absurd (h2i.symm.trans h2j) hij
  · rcases h2i with h2i | h2i <;> rcases h2j with h2j | h2j
    · exact absurd (h2i.symm.trans h2j) hij
    · exact absurd (lt_trans (h1j ▸ h1i ▸ h1lt) (h2i ▸ h2j ▸ h2lt)) (lt_irrefl _)
    · exact Prod.ext (h1j.trans h2j.symm) (h1i.trans h2i.symm)
    · exact absurd (h2i.symm.trans h2j) hij
  · exact absurd (h1i.symm.trans h1j) hij

/-- Fundamental graph-degree inequality: for distinct `i ≠ j`, `deg(i) + deg(j) ≤ |E| + 1`. -/
theorem degOn_add_le {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) {i j : α} (hij : i ≠ j) :
    degOn V x i + degOn V x j ≤ edgeCountOn V x + 1 := by
  unfold degOn edgeCountOn
  set A := Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = i ∨ e.1.2 = i)
  set B := Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = j ∨ e.1.2 = j)
  set E := Finset.univ.filter fun e : EdgeOn V => x e = true
  have hunion : A ∪ B ⊆ E := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B, E] at he ⊢
    rcases he with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
  have hinter : (A ∩ B).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro e1 he1 e2 he2
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at he1 he2
    exact edgeOn_eq_of_mem_pair hij he1.1.2 he1.2.2 he2.1.2 he2.2.2
  have hcard := Finset.card_union_add_card_inter A B
  have hle := Finset.card_le_card hunion
  omega

theorem degOn_le_edgeCount {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (i : α) :
    degOn V x i ≤ edgeCountOn V x := by
  unfold degOn edgeCountOn
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.1

theorem degOn_le_card_sub_one {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (i : α) :
    degOn V x i ≤ V.card - 1 := by
  by_cases hi : i ∈ V
  · unfold degOn
    let other : EdgeOn V → α := fun e => if e.1.1 = i then e.1.2 else e.1.1
    have hinj : Set.InjOn other
        ↑(Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = i ∨ e.1.2 = i)) := by
      intro e1 he1 e2 he2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      have h1lt := e1.2.2.2; have h2lt := e2.2.2.2
      dsimp only [other] at hEq
      apply Subtype.ext
      rcases he1.2 with h1 | h1 <;> rcases he2.2 with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at hEq
        exact Prod.ext (h1.trans h2.symm) hEq
      · have hne2 : e2.1.1 ≠ i := ne_of_lt (h2 ▸ h2lt)
        simp only [h1, hne2, ↓reduceIte] at hEq
        exact absurd (lt_trans (h1 ▸ h1lt) (hEq ▸ h2 ▸ h2lt)) (lt_irrefl _)
      · have hne1 : e1.1.1 ≠ i := ne_of_lt (h1 ▸ h1lt)
        simp only [hne1, h2, ↓reduceIte] at hEq
        exact absurd (lt_trans (h2 ▸ h2lt) (hEq ▸ h1 ▸ h1lt)) (lt_irrefl _)
      · have hne1 : e1.1.1 ≠ i := ne_of_lt (h1 ▸ h1lt)
        have hne2 : e2.1.1 ≠ i := ne_of_lt (h2 ▸ h2lt)
        simp only [hne1, hne2, ↓reduceIte] at hEq
        exact Prod.ext hEq (h1.trans h2.symm)
    have hmaps : Set.MapsTo other
        ↑(Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = i ∨ e.1.2 = i))
        ↑(V.erase i) := by
      intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at he ⊢
      dsimp only [other]
      have hlt := e.2.2.2
      rcases he.2 with h | h
      · simp only [h, ↓reduceIte]; exact ⟨ne_of_gt (h ▸ hlt), e.2.2.1⟩
      · have hne : e.1.1 ≠ i := ne_of_lt (h ▸ hlt)
        simp only [hne, ↓reduceIte]; exact ⟨hne, e.2.1⟩
    have hle := Finset.card_le_card_of_injOn other hmaps hinj
    rwa [Finset.card_erase_of_mem hi] at hle
  · have hzero : degOn V x i = 0 := by
      unfold degOn
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ h
      rcases h.2 with rfl | rfl
      · exact hi e.2.1
      · exact hi e.2.2.1
    omega

theorem eSVert_le {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (i : α) :
    eSVert V x i ≤ V.card - 2 := by
  unfold eSVert
  have h1 := degOn_le_edgeCount V x i
  have h2 := degOn_le_card_sub_one V x i
  omega

theorem eSAll_le {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) :
    eSAll V x ≤ 1 := by
  unfold eSAll; split_ifs <;> omega

private theorem edgeCountOn_add_edge {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (e0 : EdgeOn V) (h0 : x e0 = false) :
    edgeCountOn V (Function.update x e0 true) = edgeCountOn V x + 1 := by
  unfold edgeCountOn
  set S := Finset.univ.filter fun e : EdgeOn V => x e = true
  set S' := Finset.univ.filter fun e : EdgeOn V => Function.update x e0 true e = true
  have heq : S' = insert e0 S := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, S']
    by_cases h : e = e0
    · subst h; simp
    · simp [h]
  have hnot : e0 ∉ S := by simp [S, h0]
  rw [heq, Finset.card_insert_of_notMem hnot]

private theorem degOn_add_edge_mem {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (e0 : EdgeOn V) (h0 : x e0 = false) (i : α)
    (hi : e0.1.1 = i ∨ e0.1.2 = i) :
    degOn V (Function.update x e0 true) i = degOn V x i + 1 := by
  unfold degOn
  set S := Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = i ∨ e.1.2 = i)
  set S' := Finset.univ.filter fun e : EdgeOn V =>
    Function.update x e0 true e = true ∧ (e.1.1 = i ∨ e.1.2 = i)
  have heq : S' = insert e0 S := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, S']
    by_cases h : e = e0
    · subst h; simp [hi]
    · simp [h]
  have hnot : e0 ∉ S := by simp [S, h0]
  rw [heq, Finset.card_insert_of_notMem hnot]

private theorem degOn_add_edge_notMem {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (e0 : EdgeOn V) (i : α) (hi : ¬(e0.1.1 = i ∨ e0.1.2 = i)) :
    degOn V (Function.update x e0 true) i = degOn V x i := by
  unfold degOn
  apply congrArg Finset.card; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : e = e0
  · subst h; simp [hi]
  · simp [h]

/-- Adding a single edge to `x : EdgeOn V → Bool` changes the closed-form `E_s` map by at most `1`
in total `ℓ₁` distance across all `|V| + 1` output coordinates! -/
theorem eS_add_edge_le_one {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (e0 : EdgeOn V) (h0 : x e0 = false) :
    (∑ i ∈ V, Nat.dist (eSVert V x i) (eSVert V (Function.update x e0 true) i)) +
      Nat.dist (eSAll V x) (eSAll V (Function.update x e0 true)) ≤ 1 := by
  set y := Function.update x e0 true
  have hE : edgeCountOn V y = edgeCountOn V x + 1 := edgeCountOn_add_edge V x e0 h0
  have hstep_le : ∀ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i) ≤ 1 := by
    intro i _
    unfold eSVert
    by_cases hi : e0.1.1 = i ∨ e0.1.2 = i
    · rw [degOn_add_edge_mem V x e0 h0 i hi, hE]; unfold Nat.dist; omega
    · rw [degOn_add_edge_notMem V x e0 i hi, hE]; unfold Nat.dist; omega
  -- Case 1: x is the empty graph (edgeCount = 0)
  by_cases hE0 : edgeCountOn V x = 0
  · have hverts : ∀ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i) = 0 := by
      intro i _
      have hd0 : degOn V x i = 0 := by have := degOn_le_edgeCount V x i; omega
      unfold eSVert
      by_cases hi : e0.1.1 = i ∨ e0.1.2 = i
      · rw [degOn_add_edge_mem V x e0 h0 i hi, hE, hd0, hE0]; decide
      · rw [degOn_add_edge_notMem V x e0 i hi, hE, hd0, hE0]; decide
    have hsum0 : ∑ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i) = 0 :=
      Finset.sum_eq_zero hverts
    have hall : Nat.dist (eSAll V x) (eSAll V y) ≤ 1 := by
      unfold eSAll; rw [hE, hE0]; decide
    omega
  -- Case 2: x has at least one edge (edgeCount ≥ 1)
  · have hall0 : Nat.dist (eSAll V x) (eSAll V y) = 0 := by
      unfold eSAll
      have hxpos : 0 < edgeCountOn V x := by omega
      have hypos : 0 < edgeCountOn V y := by omega
      simp [hxpos, hypos, Nat.dist]
    -- Show at most ONE vertex i ∈ V has eSVert V x i ≠ eSVert V y i
    have huniq : ∀ i ∈ V, ∀ j ∈ V,
        Nat.dist (eSVert V x i) (eSVert V y i) ≠ 0 →
        Nat.dist (eSVert V x j) (eSVert V y j) ≠ 0 → i = j := by
      intro i _ j _ hni hnj
      by_contra hij
      have haddX := degOn_add_le V x hij
      have haddY := degOn_add_le V y hij
      have hchange : ∀ a : α, Nat.dist (eSVert V x a) (eSVert V y a) ≠ 0 →
          (e0.1.1 = a ∨ e0.1.2 = a) ∧ edgeCountOn V x + 1 ≤ 2 * degOn V x a ∨
          ¬(e0.1.1 = a ∨ e0.1.2 = a) ∧ edgeCountOn V x + 2 ≤ 2 * degOn V x a := by
        intro a hna
        unfold eSVert at hna
        by_cases ha : e0.1.1 = a ∨ e0.1.2 = a
        · left
          refine ⟨ha, ?_⟩
          have hd := degOn_add_edge_mem V x e0 h0 a ha
          rw [hd, hE] at hna
          unfold Nat.dist at hna
          omega
        · right
          refine ⟨ha, ?_⟩
          have hd := degOn_add_edge_notMem V x e0 a ha
          rw [hd, hE] at hna
          unfold Nat.dist at hna
          omega
      rcases hchange i hni with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;>
        rcases hchange j hnj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · have hdi := degOn_add_edge_mem V x e0 h0 i hi1
        have hdj := degOn_add_edge_mem V x e0 h0 j hj1
        change degOn V y i = degOn V x i + 1 at hdi
        change degOn V y j = degOn V x j + 1 at hdj
        omega
      · -- 2 degX i ≥ E + 1 and 2 degX j ≥ E + 2 -> 2(degX i + degX j) ≥ 2E + 3, contradicting haddX!
        omega
      · -- symmetric
        omega
      · -- Both drop: 2 degX i ≥ E + 2 and 2 degX j ≥ E + 2 -> degX i + degX j ≥ E + 2, contradicting haddX!
        omega
    -- Therefore sum over V is at most 1
    by_cases hex : ∃ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i) ≠ 0
    · obtain ⟨i0, hi0, hni0⟩ := hex
      have hsum : ∑ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i) =
          Nat.dist (eSVert V x i0) (eSVert V y i0) := by
        rw [Finset.sum_eq_single i0]
        · intro j hj hne
          by_contra hnj
          exact hne (huniq j hj i0 hi0 hnj hni0)
        · intro h; exact absurd hi0 h
      have hle1 := hstep_le i0 hi0
      omega
    · push Not at hex
      have hsum0 : ∑ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i) = 0 := Finset.sum_eq_zero hex
      omega

/-- Flipping ANY single edge `e0` of `x : EdgeOn V → Bool` changes `f^(s)` by at most `1`. -/
theorem eS_step_le_one {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x y : EdgeOn V → Bool) (e0 : EdgeOn V)
    (hdiff : ∀ e, e ≠ e0 → y e = x e) :
    (∑ i ∈ V, Nat.dist (eSVert V x i) (eSVert V y i)) +
      Nat.dist (eSAll V x) (eSAll V y) ≤ 1 := by
  by_cases hsame : y e0 = x e0
  · have hxy : y = x := funext fun e => if h : e = e0 then h ▸ hsame else hdiff e h
    subst hxy
    simp [Nat.dist]
  · cases hx0 : x e0 with
    | false =>
      have hy0 : y e0 = true := by cases hy : y e0 <;> simp_all
      have hy : y = Function.update x e0 true := by
        funext e; by_cases h : e = e0
        · subst h; simp [hy0]
        · rw [Function.update_of_ne h]; exact hdiff e h
      rw [hy]
      exact eS_add_edge_le_one V x e0 hx0
    | true =>
      have hy0 : y e0 = false := by cases hy : y e0 <;> simp_all
      have hx : x = Function.update y e0 true := by
        funext e; by_cases h : e = e0
        · subst h; simp [hx0]
        · rw [Function.update_of_ne h]; exact (hdiff e h).symm
      rw [hx]
      have h := eS_add_edge_le_one V y e0 hy0
      have hsymm1 : (∑ i ∈ V, Nat.dist (eSVert V (Function.update y e0 true) i) (eSVert V y i)) =
          ∑ i ∈ V, Nat.dist (eSVert V y i) (eSVert V (Function.update y e0 true) i) :=
        Finset.sum_congr rfl fun i _ => Nat.dist_comm _ _
      rw [hsymm1, Nat.dist_comm]
      exact h

/-- Boundary value of `f^(s)` on the empty graph (`all false`). -/
theorem eS_empty {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (x : EdgeOn V → Bool) (hx : ∀ e, x e = false) :
    (∀ i, eSVert V x i = 0) ∧ eSAll V x = 0 := by
  have hE : edgeCountOn V x = 0 := by
    unfold edgeCountOn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _; simp [hx e]
  constructor
  · intro i
    have hd := degOn_le_edgeCount V x i
    unfold eSVert; omega
  · unfold eSAll; simp [hE]

/-- Boundary value of `f^(s)` on the star graph centered at `c ∈ V` (`3 ≤ V.card`). -/
theorem eS_star {α : Type*} [LinearOrder α] [DecidableEq α] [Fintype α] (V : Finset α)
    (hV : 3 ≤ V.card) (c : α) (hc : c ∈ V) (x : EdgeOn V → Bool)
    (hx : ∀ e : EdgeOn V, x e = decide (e.1.1 = c ∨ e.1.2 = c)) :
    eSVert V x c = V.card - 2 ∧
    (∀ j ∈ V, j ≠ c → eSVert V x j = 0) ∧
    eSAll V x = 1 := by
  -- Bijection between active edges (incident to c) and V.erase c
  set E := Finset.univ.filter fun e : EdgeOn V => x e = true
  have hE_card : edgeCountOn V x = V.card - 1 := by
    unfold edgeCountOn
    have hbij : E.card = (V.erase c).card := by
      refine Finset.card_bij (fun e _ => if e.1.1 = c then e.1.2 else e.1.1) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, decide_eq_true_eq, E] at he
        simp only [Finset.mem_erase]
        have hlt := e.2.2.2
        rcases he with h | h
        · simp only [h, ↓reduceIte]; exact ⟨ne_of_gt (h ▸ hlt), e.2.2.1⟩
        · have hne : e.1.1 ≠ c := ne_of_lt (h ▸ hlt)
          simp only [hne, ↓reduceIte]; exact ⟨hne, e.2.1⟩
      · intro e1 he1 e2 he2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, decide_eq_true_eq, E] at he1 he2
        have h1lt := e1.2.2.2; have h2lt := e2.2.2.2
        apply Subtype.ext
        rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
        · simp only [h1, h2, ↓reduceIte] at hEq; exact Prod.ext (h1.trans h2.symm) hEq
        · have hne2 : e2.1.1 ≠ c := ne_of_lt (h2 ▸ h2lt)
          simp only [h1, hne2, ↓reduceIte] at hEq
          exact absurd (lt_trans (h1 ▸ h1lt) (hEq ▸ h2 ▸ h2lt)) (lt_irrefl _)
        · have hne1 : e1.1.1 ≠ c := ne_of_lt (h1 ▸ h1lt)
          simp only [hne1, h2, ↓reduceIte] at hEq
          exact absurd (lt_trans (h2 ▸ h2lt) (hEq ▸ h1 ▸ h1lt)) (lt_irrefl _)
        · have hne1 : e1.1.1 ≠ c := ne_of_lt (h1 ▸ h1lt)
          have hne2 : e2.1.1 ≠ c := ne_of_lt (h2 ▸ h2lt)
          simp only [hne1, hne2, ↓reduceIte] at hEq
          exact Prod.ext hEq (h1.trans h2.symm)
      · intro j hj
        simp only [Finset.mem_erase] at hj
        rcases lt_or_gt_of_ne hj.1 with hlt | hgt
        · refine ⟨⟨(j, c), hj.2, hc, hlt⟩, ?_, ?_⟩
          · simp [E, hx]
          · simp [hj.1]
        · refine ⟨⟨(c, j), hc, hj.2, hgt⟩, ?_, ?_⟩
          · simp [E, hx]
          · simp
    rwa [Finset.card_erase_of_mem hc] at hbij
  have hdeg_c : degOn V x c = V.card - 1 := by
    unfold degOn
    have : (Finset.univ.filter fun e : EdgeOn V => x e = true ∧ (e.1.1 = c ∨ e.1.2 = c)) = E := by
      ext e; simp [E, hx]
    rw [this]; exact hE_card
  refine ⟨?_, ?_, ?_⟩
  · unfold eSVert; rw [hdeg_c, hE_card]; omega
  · intro j _ hjne
    have hadd := degOn_add_le V x hjne
    unfold eSVert; omega
  · unfold eSAll; rw [hE_card]; split_ifs <;> omega

/-- Explicit `E_s = C(SA_s)` on `Fin (s + 1)` (`s` parties `0..s-1`, purifier `Fin.last s`). -/
def eSL (s : Nat) (e : EdgeOn (Finset.univ.erase (Fin.last s))) : Finset (Fin (s + 1)) :=
  {e.1.1, e.1.2}

def eSR (s : Nat) (r : Fin (s + 1)) : Finset (Fin (s + 1)) :=
  if h : r.val < s then {⟨r.val, by omega⟩} else Finset.univ.erase (Fin.last s)

def eSBeta (s : Nat) (r : Fin (s + 1)) : Nat :=
  if r.val < s then s - 2 else 1

/-- **Scale-1 Full-Cube Contraction Certificate for `E_s = C(SA_s)` (`s ≥ 3`).** -/
def eS_full_cube_cert {s : Nat} (hs : 3 ≤ s) :
    Cert (eSL s) (eSR s) (fun _ => 1) (eSBeta s) (fun _ => True) 1 := by
  let V : Finset (Fin (s + 1)) := Finset.univ.erase (Fin.last s)
  have hVcard : V.card = s := by simp [V]
  refine
    { value := fun x r =>
        if h : r.val < s then eSVert V x ⟨r.val, by omega⟩ else eSAll V x
      pin_mem := fun _ => trivial
      bound := fun x _ r => ?_
      boundary := fun c r => ?_
      contracts := fun x _ y _ => ?_ }
  · simp only [Nat.one_mul, eSBeta]
    split_ifs with h
    · have := eSVert_le V x ⟨r.val, by omega⟩; omega
    · exact eSAll_le V x
  · by_cases hc : c = Fin.last s
    · subst hc
      have hemp : ∀ e : EdgeOn V, pin (eSL s) (Fin.last s) e = false := by
        intro e
        unfold pin eSL
        have h1 : Fin.last s ≠ e.1.1 := by
          intro h; have := e.2.1; simp [V, ← h] at this
        have h2 : Fin.last s ≠ e.1.2 := by
          intro h; have := e.2.2.1; simp [V, ← h] at this
        simp [h1, h2]
      have h0 := eS_empty V (pin (eSL s) (Fin.last s)) hemp
      have hpinR : pin (eSR s) (Fin.last s) r = false := by
        unfold pin eSR
        split_ifs with hr
        · simp [Fin.ext_iff]; omega
        · simp
      rw [hpinR]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [h0.1, h0.2]
    · have hcV : c ∈ V := by simp [V, hc]
      have hstar_x : ∀ e : EdgeOn V, pin (eSL s) c e = decide (e.1.1 = c ∨ e.1.2 = c) := by
        intro e; unfold pin eSL; simp [eq_comm]
      have hst := eS_star V (by omega) c hcV (pin (eSL s) c) hstar_x
      by_cases hr : r.val < s
      · simp only [hr, ↓reduceDIte, ↓reduceIte, eSBeta, Nat.one_mul]
        have hpinR : pin (eSR s) c r = decide (c = ⟨r.val, by omega⟩) := by
          unfold pin eSR; simp [hr]
        rw [hpinR]
        by_cases heq : c = ⟨r.val, by omega⟩
        · rw [heq] at hst ⊢
          simp [hst.1, hVcard]
        · have hne : (⟨r.val, by omega⟩ : Fin (s + 1)) ≠ c := Ne.symm heq
          have hrV : (⟨r.val, by omega⟩ : Fin (s + 1)) ∈ V := by
            simp [V, Fin.ext_iff]; omega
          simp [heq, hst.2.1 _ hrV hne]
      · simp only [hr, ↓reduceDIte, ↓reduceIte, eSBeta, Nat.one_mul]
        have hpinR : pin (eSR s) c r = true := by
          unfold pin eSR; simp [hr, hc]
        rw [hpinR]; simp [hst.2.2]
  · let f : (EdgeOn V → Bool) → Fin (s + 1) → Nat := fun z r =>
      if h : r.val < s then eSVert V z ⟨r.val, by omega⟩ else eSAll V z
    change l1 (f x) (f y) ≤ 1 * distance (fun _ => 1) x y
    refine edges_suffice f (fun _ => 1) 1 ?_ x y
    intro z e0
    set w := Function.update z e0 (!z e0)
    have hstep := eS_step_le_one V z w e0 (fun e hne => by simp [w, hne])
    have hl1 : l1 (f z) (f w) =
        (∑ i ∈ V, Nat.dist (eSVert V z i) (eSVert V w i)) +
          Nat.dist (eSAll V z) (eSAll V w) := by
      unfold l1 f
      rw [Fin.sum_univ_castSucc]
      congr 1
      · have hVeq : V = Finset.univ.image Fin.castSucc := by
          ext a; simp only [V, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          constructor
          · intro ha
            have hlt : a.val < s := by have := a.isLt; simp [Fin.ext_iff] at ha; omega
            exact ⟨⟨a.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨b, rfl⟩; simp [Fin.ext_iff]; omega
        have hsumV : (∑ i ∈ V, Nat.dist (eSVert V z i) (eSVert V w i)) =
            ∑ i ∈ Finset.univ.image Fin.castSucc, Nat.dist (eSVert V z i) (eSVert V w i) :=
          Finset.sum_congr hVeq (fun _ _ => rfl)
        rw [hsumV, Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective s h)]
        apply Finset.sum_congr rfl; intro i _
        have hlt : (i.castSucc : Fin (s + 1)).val < s := i.isLt
        simp only [hlt, ↓reduceDIte]
      · simp
    rw [hl1]; simpa using hstep

/-- Universal RT-graph validity of `E_s = C(SA_s)` for all `s ≥ 3`. -/
theorem eS_valid {s t b : Nat} (hs : 3 ≤ s) (g : RTGraph (s + 1) t b) :
    ∑ r : Fin (s + 1), (eSBeta s r : NNReal) * g.entropy (eSR s r) ≤
      ∑ e : EdgeOn (Finset.univ.erase (Fin.last s)), g.entropy (eSL s e) := by
  simpa using (eS_full_cube_cert hs).sound Nat.one_pos g (full_covered g (eSL s))

end SuperbalancedSA

/-! ## Section 2 · Direct Superbalancing of Paired Coin-Weighing Stars `Q̂(T, ω) = C(2 Q(T, ω))` -/

section SuperbalancedCoinWeighing

/-- Paired weighing sets on `2 * p` parties from `p` half-weighings `Th`:
`T r = Th r` for `r < p`, and `T (r + p) = univ \ Th r` for `r < p`. -/
def pairedT {p m : Nat} (Th : Fin p → Finset (Fin m)) (r : Fin (2 * p)) : Finset (Fin m) :=
  if h : r.val < p then Th ⟨r.val, h⟩ else Finset.univ \ Th ⟨r.val - p, by omega⟩

/-- Complementary partner of `r : Fin (2 * p)` in a paired weighing system. -/
def complParty {p : Nat} (r : Fin (2 * p)) : Fin (2 * p) :=
  if h : r.val < p then ⟨r.val + p, by omega⟩ else ⟨r.val - p, by omega⟩

theorem mem_pairedT_compl {p m : Nat} (Th : Fin p → Finset (Fin m))
    (r : Fin (2 * p)) (K : Fin m) :
    K ∈ pairedT Th (complParty r) ↔ K ∉ pairedT Th r := by
  unfold pairedT complParty
  by_cases h : r.val < p
  · have h2 : ¬(r.val + p < p) := by omega
    simp [h, h2]
  · have h2 : r.val - p < p := by omega
    simp [h, h2]

theorem card_pairedT_add_compl {p m : Nat} (Th : Fin p → Finset (Fin m)) (r : Fin (2 * p)) :
    (pairedT Th r).card + (pairedT Th (complParty r)).card = m := by
  have h1 : pairedT Th (complParty r) = Finset.univ \ pairedT Th r := by
    ext K; simp [mem_pairedT_compl]
  rw [h1, Finset.card_sdiff, Finset.inter_univ]
  have hle : (pairedT Th r).card ≤ m := by
    simpa using Finset.card_le_univ (pairedT Th r)
  simp; omega

/-- Index type for nonzero-overlap pairs `{r, s} ⊂ Fin (2 * p)` (`r < s`, `|T r ∩ T s| > 0`). -/
abbrev SbPair {p m : Nat} (Th : Fin p → Finset (Fin m)) :=
  {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2 ∧ 0 < (pairedT Th e.1 ∩ pairedT Th e.2).card}

/-- LHS term index type for `Q̂(T, ω) = C(2 Q(T, ω))` on `N = 2 * p + 1` parties (`2 * p + 2` colours):
- `Sum.inl r`: co-singleton `S([N] \ {r})` (weight `1`)
- `Sum.inr (Sum.inl r)`: hub pair `S(r, n)` (weight `2 |T r| - 1`)
- `Sum.inr (Sum.inr e)`: non-disjoint pair `S(r, s)` (weight `2 |T r ∩ T s|`) -/
abbrev SbLHS {p m : Nat} (Th : Fin p → Finset (Fin m)) :=
  Fin (2 * p) ⊕ Fin (2 * p) ⊕ SbPair Th

/-- RHS term index type for `Q̂(T, ω)`:
- `Sum.inl K`: `J_K` (weight `2`)
- `Sum.inr (Sum.inl ())`: `[N]` (weight `2 * p - 2`)
- `Sum.inr (Sum.inr (Sum.inl r))`: singleton `{r}` (weight `2 * (p - 1) * |T r|`)
- `Sum.inr (Sum.inr (Sum.inr ()))`: hub singleton `{2 * p}` (weight `2 * (p - 1) * (m - 1)`) -/
abbrev SbRHS (p m : Nat) := Fin m ⊕ Unit ⊕ Fin (2 * p) ⊕ Unit

/-- Embed party `r < 2 * p` into colour space `Fin ((2 * p + 1) + 1)`. -/
def partyCol {p : Nat} (r : Fin (2 * p)) : Fin ((2 * p + 1) + 1) :=
  ⟨r.val, by omega⟩

/-- The hub party `n = 2 * p` in colour space `Fin ((2 * p + 1) + 1)`. -/
def hubCol (p : Nat) : Fin ((2 * p + 1) + 1) :=
  ⟨2 * p, by omega⟩

/-- The full party set `[N] = Finset.univ.erase O`. -/
def fullPartySet (p : Nat) : Finset (Fin ((2 * p + 1) + 1)) :=
  Finset.univ.erase (Fin.last (2 * p + 1))

/-- RHS region `J_K = {r < 2*p : K ∈ T r} ∪ {2*p}` for coin `K : Fin m`. -/
def sbJ {p m : Nat} (Th : Fin p → Finset (Fin m)) (K : Fin m) : Finset (Fin ((2 * p + 1) + 1)) :=
  Finset.univ.filter fun c =>
    if h : c.val < 2 * p then K ∈ pairedT Th ⟨c.val, h⟩
    else c.val = 2 * p

/-- LHS regions of `Q̂(T, ω) = C(2 Q(T, ω))`. -/
def sbL {p m : Nat} (Th : Fin p → Finset (Fin m)) :
    SbLHS Th → Finset (Fin ((2 * p + 1) + 1))
  | Sum.inl r => (fullPartySet p).erase (partyCol r)
  | Sum.inr (Sum.inl r) => {partyCol r, hubCol p}
  | Sum.inr (Sum.inr e) => {partyCol e.1.1, partyCol e.1.2}

/-- LHS weights `α` of `Q̂(T, ω)`. -/
def sbAlpha {p m : Nat} (Th : Fin p → Finset (Fin m)) : SbLHS Th → Nat
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl r) => 2 * (pairedT Th r).card - 1
  | Sum.inr (Sum.inr e) => 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card

/-- RHS regions of `Q̂(T, ω)`. -/
def sbR {p m : Nat} (Th : Fin p → Finset (Fin m)) :
    SbRHS p m → Finset (Fin ((2 * p + 1) + 1))
  | Sum.inl K => sbJ Th K
  | Sum.inr (Sum.inl ()) => fullPartySet p
  | Sum.inr (Sum.inr (Sum.inl r)) => {partyCol r}
  | Sum.inr (Sum.inr (Sum.inr ())) => {hubCol p}

/-- RHS weights `β` of `Q̂(T, ω)`. -/
def sbBeta {p m : Nat} (Th : Fin p → Finset (Fin m)) : SbRHS p m → Nat
  | Sum.inl _ => 2
  | Sum.inr (Sum.inl ()) => 2 * p - 2
  | Sum.inr (Sum.inr (Sum.inl r)) => 2 * (p - 1) * (pairedT Th r).card
  | Sum.inr (Sum.inr (Sum.inr ())) => 2 * (p - 1) * (m - 1)

/-- Bell ray value of a subset `S ⊆ Fin (N + 1)` on unordered pair `{u, v}`:
`1` iff `S` separates `u` and `v`. -/
def bellInd {N : Nat} (u v : Fin (N + 1)) (S : Finset (Fin (N + 1))) : Nat :=
  if decide (u ∈ S) = decide (v ∈ S) then 0 else 1

/-! ### Helper Combinatorial Identities for Paired Weighings -/

theorem sum_inter_card_eq {p m : Nat} (Th : Fin p → Finset (Fin m)) (r : Fin (2 * p)) :
    (∑ s : Fin (2 * p), if s ≠ r then (pairedT Th r ∩ pairedT Th s).card else 0) =
      (p - 1) * (pairedT Th r).card := by
  have h1 : ∀ s : Fin (2 * p),
      (if s ≠ r then (pairedT Th r ∩ pairedT Th s).card else 0) =
      ∑ K ∈ pairedT Th r, if s ≠ r ∧ K ∈ pairedT Th s then 1 else 0 := by
    intro s
    by_cases hs : s = r
    · simp [hs]
    · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hK : ∀ K ∈ pairedT Th r,
      (∑ s : Fin (2 * p), if s ≠ r ∧ K ∈ pairedT Th s then 1 else 0) = p - 1 := by
    intro K hKr
    have htot : (∑ s : Fin (2 * p), if K ∈ pairedT Th s then 1 else 0) = p := by
      -- Pair each i < p with i + p
      have hsplit : (∑ s : Fin (2 * p), if K ∈ pairedT Th s then 1 else 0) =
          (∑ i : Fin p, if K ∈ pairedT Th ⟨i.val, by omega⟩ then 1 else 0) +
          (∑ i : Fin p, if K ∈ pairedT Th ⟨i.val + p, by omega⟩ then 1 else 0) := by
        let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
          { toFun := fun x => match x with
              | Sum.inl i => ⟨i.val, by omega⟩
              | Sum.inr i => ⟨i.val + p, by omega⟩
            invFun := fun s => if h : s.val < p then Sum.inl ⟨s.val, h⟩
              else Sum.inr ⟨s.val - p, by omega⟩
            left_inv := by
              intro x; cases x with
              | inl i => simp [i.isLt]
              | inr i =>
                dsimp only
                have hlt : ¬(i.val + p < p) := by omega
                simp only [hlt, ↓reduceDIte]
                congr 1; apply Fin.ext; dsimp; omega
            right_inv := by
              intro s; dsimp only; by_cases h : s.val < p
              · simp [h]
              · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
        rw [← Fintype.sum_equiv e (fun x => if K ∈ pairedT Th (e x) then 1 else 0)
          (fun s => if K ∈ pairedT Th s then 1 else 0) (fun _ => rfl)]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hsplit, ← Finset.sum_add_distrib]
      have hpair : ∀ i : Fin p,
          (if K ∈ pairedT Th ⟨i.val, by omega⟩ then 1 else 0) +
          (if K ∈ pairedT Th ⟨i.val + p, by omega⟩ then 1 else 0) = 1 := by
        intro i
        have hc : (⟨i.val + p, by omega⟩ : Fin (2 * p)) = complParty ⟨i.val, by omega⟩ := by
          unfold complParty; simp [i.isLt]
        simp only [hc, mem_pairedT_compl]
        by_cases hmem : K ∈ pairedT Th ⟨i.val, by omega⟩ <;> simp [hmem]
      simp [hpair]
    have hsplit_r : (∑ s : Fin (2 * p), if K ∈ pairedT Th s then 1 else 0) =
        (if K ∈ pairedT Th r then 1 else 0) +
        (∑ s : Fin (2 * p), if s ≠ r ∧ K ∈ pairedT Th s then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.zero_add]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hne : s ≠ r := (Finset.mem_erase.mp hs).1
      simp [hne]
    simp only [hKr, ↓reduceIte] at hsplit_r
    omega
  rw [Finset.sum_congr rfl hK]
  simp [Nat.mul_comm]

theorem sbJ_card {p m : Nat} (Th : Fin p → Finset (Fin m)) (K : Fin m) :
    (sbJ Th K).card = p + 1 := by
  have h1 : (sbJ Th K).card = ∑ c : Fin ((2 * p + 1) + 1), if c ∈ sbJ Th K then 1 else 0 := by
    simp
  rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hO : Fin.last (2 * p + 1) ∉ sbJ Th K := by
    unfold sbJ; simp
  have hn : (Fin.last (2 * p)).castSucc ∈ sbJ Th K := by
    unfold sbJ; simp
  simp only [hO, hn, ↓reduceIte, Nat.add_zero]
  congr 1
  -- Sum over r < 2*p is p
  have hcast : ∀ r : Fin (2 * p),
      (r.castSucc.castSucc ∈ sbJ Th K) ↔ K ∈ pairedT Th r := by
    intro r; unfold sbJ; simp [r.isLt]
  simp_rw [hcast]
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr i => ⟨i.val + p, by omega⟩
      invFun := fun s => if h : s.val < p then Sum.inl ⟨s.val, h⟩
        else Sum.inr ⟨s.val - p, by omega⟩
      left_inv := by
        intro x; cases x with
        | inl i => simp [i.isLt]
        | inr i =>
          dsimp only
          have hlt : ¬(i.val + p < p) := by omega
          simp only [hlt, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := by
        intro s; dsimp only; by_cases h : s.val < p
        · simp [h]
        · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun x => if K ∈ pairedT Th (e x) then 1 else 0)
    (fun s => if K ∈ pairedT Th s then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hpair : ∀ i : Fin p,
      (if K ∈ pairedT Th (e (Sum.inl i)) then 1 else 0) +
      (if K ∈ pairedT Th (e (Sum.inr i)) then 1 else 0) = 1 := by
    intro i
    have hc : e (Sum.inr i) = complParty (e (Sum.inl i)) := by
      unfold complParty; simp [e, i.isLt]
    simp only [hc, mem_pairedT_compl]
    by_cases hmem : K ∈ pairedT Th (e (Sum.inl i)) <;> simp [hmem]
  simp [hpair]

theorem sbJ_compl_card {p m : Nat} (Th : Fin p → Finset (Fin m)) (K : Fin m) :
    (Finset.univ \ sbJ Th K).card = p + 1 := by
  rw [Finset.card_sdiff, Finset.inter_univ, sbJ_card]
  simp; omega

/-- Every LHS weight of `Q̂(T, ω)` is strictly positive whenever every `T r` is nonempty
(which follows automatically from `∀ K, 0 < ω K` and `hbal`). -/
theorem sb_lhs_weights_pos {p m : Nat} (Th : Fin p → Finset (Fin m))
    (hne : ∀ r : Fin (2 * p), 0 < (pairedT Th r).card) (i : SbLHS Th) :
    0 < sbAlpha Th i := by
  rcases i with r | r | e
  · simp [sbAlpha]
  · have := hne r; dsimp [sbAlpha]; omega
  · have := e.2.2; dsimp [sbAlpha]; omega

/-- Every co-singleton LHS term has exact coefficient `1` (primitive normalization, `gcd = 1`). -/
theorem sb_primitive_coeff_one {p m : Nat} (Th : Fin p → Finset (Fin m)) (r : Fin (2 * p)) :
    sbAlpha Th (Sum.inl r) = 1 := rfl

theorem pairedT_nonempty_of_bal {p m : Nat} (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q) :
    ∀ r : Fin (2 * p), 0 < (pairedT Th r).card := by
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have hω0 : ∀ K, ω K = 0 := fun K => by
      have hle : ω K ≤ ∑ J : Fin m, ω J :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)
      omega
    obtain ⟨u, hu⟩ := hcoprime
    have : (∑ K : Fin m, u K * (ω K : Int)) = 0 := by
      apply Finset.sum_eq_zero; intro K _; simp [hω0 K]
    omega
  intro r
  have hbr : 2 * (∑ K ∈ pairedT Th r, ω K) = q := by
    unfold pairedT
    by_cases h : r.val < p
    · simp only [h, ↓reduceDIte]; exact hbal ⟨r.val, h⟩
    · simp only [h, ↓reduceDIte]
      have hb := hbal ⟨r.val - p, by omega⟩
      have hadd := Finset.sum_sdiff (Finset.subset_univ (Th ⟨r.val - p, by omega⟩)) (f := ω)
      omega
  by_contra hemp
  have hcard0 : (pairedT Th r).card = 0 := by omega
  have hset0 : pairedT Th r = ∅ := Finset.card_eq_zero.mp hcard0
  rw [hset0, Finset.sum_empty] at hbr
  omega

/-- Balance on `Th` extends to all `2 * p` paired weighings `pairedT Th`, and forces `q` to be even. -/
theorem pairedT_bal {p m : Nat} (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat) (hsum : ∑ K : Fin m, ω K = q)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q) (r : Fin (2 * p)) :
    2 * (∑ K ∈ pairedT Th r, ω K) = q := by
  unfold pairedT
  by_cases h : r.val < p
  · simp only [h, ↓reduceDIte]; exact hbal ⟨r.val, h⟩
  · simp only [h, ↓reduceDIte]
    have hb := hbal ⟨r.val - p, by omega⟩
    have hadd := Finset.sum_sdiff (Finset.subset_univ (Th ⟨r.val - p, by omega⟩)) (f := ω)
    omega

theorem q_even_of_bal {p m : Nat} (hp : 1 ≤ p) (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat) (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q) :
    2 ∣ q :=
  ⟨∑ K ∈ Th ⟨0, by omega⟩, ω K, (hbal ⟨0, by omega⟩).symm⟩

/-- Pairwise distinctness of the `m` RHS regions `J_K` follows directly from `ω > 0` and `(W1)` uniqueness! -/
theorem sbJ_injective {p m : Nat} (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (hsum : ∑ K : Fin m, ω K = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin p, 2 * (∑ K ∈ Th r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K) :
    Function.Injective (sbJ Th) := by
  intro K1 K2 hEq
  by_contra hne
  have hmem_iff : ∀ r : Fin p, K1 ∈ Th r ↔ K2 ∈ Th r := by
    intro r
    have h := Finset.ext_iff.mp hEq ⟨r.val, by omega⟩
    unfold sbJ at h
    have hlt : r.val < 2 * p := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt, ↓reduceDIte] at h
    unfold pairedT at h
    simp only [r.isLt, ↓reduceDIte] at h
    exact h
  -- Shift all weight of K1 onto K2: preserves all balances while breaking proportionality!
  let y : Fin m → Nat := fun K =>
    if K = K1 then 0 else if K = K2 then ω K1 + ω K2 else ω K
  have hysum : ∑ K : Fin m, y K = q := by
    rw [← hsum]
    have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ K1)
    have h2 := Finset.add_sum_erase (Finset.univ.erase K1) y (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ K2⟩)
    have g1 := Finset.add_sum_erase Finset.univ ω (Finset.mem_univ K1)
    have g2 := Finset.add_sum_erase (Finset.univ.erase K1) ω (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ K2⟩)
    have hrest : ∑ K ∈ (Finset.univ.erase K1).erase K2, y K =
        ∑ K ∈ (Finset.univ.erase K1).erase K2, ω K := by
      apply Finset.sum_congr rfl; intro K hK
      have hK2 : K ≠ K2 := (Finset.mem_erase.mp hK).1
      have hK1 : K ≠ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).1
      simp [y, hK1, hK2]
    have hy1 : y K1 = 0 := by simp [y]
    have hy2 : y K2 = ω K1 + ω K2 := by simp [y, Ne.symm hne]
    omega
  have hybal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, y K) = ∑ K : Fin m, y K := by
    intro r
    rw [hysum, ← hbal r]
    congr 1
    by_cases h1 : K1 ∈ Th r
    · have h2 : K2 ∈ Th r := (hmem_iff r).mp h1
      have ha1 := Finset.add_sum_erase (Th r) y h1
      have ha2 := Finset.add_sum_erase ((Th r).erase K1) y (Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩)
      have hb1 := Finset.add_sum_erase (Th r) ω h1
      have hb2 := Finset.add_sum_erase ((Th r).erase K1) ω (Finset.mem_erase.mpr ⟨Ne.symm hne, h2⟩)
      have hrest : ∑ K ∈ ((Th r).erase K1).erase K2, y K =
          ∑ K ∈ ((Th r).erase K1).erase K2, ω K := by
        apply Finset.sum_congr rfl; intro K hK
        have hK2 : K ≠ K2 := (Finset.mem_erase.mp hK).1
        have hK1 : K ≠ K1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hK).2).1
        simp [y, hK1, hK2]
      have hy1 : y K1 = 0 := by simp [y]
      have hy2 : y K2 = ω K1 + ω K2 := by simp [y, Ne.symm hne]
      omega
    · have h2 : K2 ∉ Th r := fun h => h1 ((hmem_iff r).mpr h)
      apply Finset.sum_congr rfl; intro K hK
      have hK1 : K ≠ K1 := fun h => h1 (h ▸ hK)
      have hK2 : K ≠ K2 := fun h => h2 (h ▸ hK)
      simp [y, hK1, hK2]
  have hprop := huniq y hybal K1
  rw [hysum] at hprop
  have hy1 : y K1 = 0 := by simp [y]
  rw [hy1, Nat.mul_zero] at hprop
  have hω1 : 0 < ω K1 := hpos K1
  have hqpos : 0 < q := by
    have := Finset.single_le_sum (f := ω) (fun _ _ => Nat.zero_le _) (Finset.mem_univ K1); omega
  have hmul : 0 < q * ω K1 := Nat.mul_pos hqpos hω1
  omega

/-- All RHS regions of `Q̂(T, ω)` are pairwise distinct when `2 ≤ p` and `J_K` are distinct. -/
theorem sb_rhs_injective {p m : Nat} (hp : 2 ≤ p) (Th : Fin p → Finset (Fin m))
    (hJinj : Function.Injective (sbJ Th)) :
    Function.Injective (sbR Th) := by
  have hcardJ : ∀ K, (sbJ Th K).card = p + 1 := sbJ_card Th
  have hcardFull : (fullPartySet p).card = 2 * p + 1 := by simp [fullPartySet]
  intro a b hab
  rcases a with K1 | ⟨⟩ | r1 | ⟨⟩ <;> rcases b with K2 | ⟨⟩ | r2 | ⟨⟩
  · exact congrArg Sum.inl (hJinj hab)
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardJ, hcardFull] at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardJ] at h; simp at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardJ] at h; simp at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardJ, hcardFull] at h; omega
  · rfl
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardFull] at h; simp at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardFull] at h; simp at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardJ] at h; simp at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardFull] at h; simp at h; omega
  · dsimp [sbR] at hab
    have heq : partyCol r1 = partyCol r2 := Finset.singleton_injective hab
    exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl)
      (Fin.ext (by simpa [partyCol] using congrArg Fin.val heq))
  · exfalso; dsimp [sbR] at hab
    have heq := congrArg Fin.val (Finset.singleton_injective hab)
    simp [partyCol, hubCol] at heq; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardJ] at h; simp at h; omega
  · exfalso; have h := congrArg Finset.card hab; dsimp [sbR] at h; rw [hcardFull] at h; simp at h; omega
  · exfalso; dsimp [sbR] at hab
    have heq := congrArg Fin.val (Finset.singleton_injective hab)
    simp [partyCol, hubCol] at heq; omega
  · rfl

/-- **Exact Superbalancedness of `Q̂(T, ω)`:**
ALL `C(2p + 2, 2)` Bell values vanish identically (`∑_i α_i bell(u, v, L_i) = ∑_j β_j bell(u, v, R_j)`). -/
theorem sb_superbalanced {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (hne : ∀ r : Fin (2 * p), 0 < (pairedT Th r).card)
    (u v : Fin ((2 * p + 1) + 1)) (huv : u ≠ v) :
    (∑ i : SbLHS Th, sbAlpha Th i * bellInd u v (sbL Th i)) =
      ∑ j : SbRHS p m, sbBeta Th j * bellInd u v (sbR Th j) := by
  -- Helper: expand sum over SbLHS and SbRHS cleanly
  have hLHS : (∑ i : SbLHS Th, sbAlpha Th i * bellInd u v (sbL Th i)) =
      (∑ r : Fin (2 * p), bellInd u v ((fullPartySet p).erase (partyCol r))) +
      (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) * bellInd u v {partyCol r, hubCol p}) +
      (∑ e : SbPair Th, 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card *
        bellInd u v {partyCol e.1.1, partyCol e.1.2}) := by
    simp only [Fintype.sum_sum_type, sbAlpha, sbL, Nat.one_mul, add_assoc]
  have hRHS : (∑ j : SbRHS p m, sbBeta Th j * bellInd u v (sbR Th j)) =
      (∑ K : Fin m, 2 * bellInd u v (sbJ Th K)) +
      (2 * p - 2) * bellInd u v (fullPartySet p) +
      (∑ r : Fin (2 * p), 2 * (p - 1) * (pairedT Th r).card * bellInd u v {partyCol r}) +
      2 * (p - 1) * (m - 1) * bellInd u v {hubCol p} := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, sbBeta, sbR, add_assoc]
  rw [hLHS, hRHS]
  -- WLOG swap or handle the 4 pair types: (r, s), (r, n), (r, O), (n, O)
  have hsymm : ∀ a b : Fin ((2 * p + 1) + 1), ∀ S, bellInd a b S = bellInd b a S := by
    intro a b S; unfold bellInd; by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> simp [h1, h2]
  -- Auxiliary: sum of `2 * |T r ∩ T s|` over SbPair equals sum over all unordered pairs r < s
  have hpair_all : ∀ f : Fin (2 * p) → Fin (2 * p) → Nat,
      (∑ e : SbPair Th, 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * f e.1.1 e.1.2) =
      ∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
        2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * f e.1.1 e.1.2 := by
    intro f
    have hL : (∑ e : SbPair Th, 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * f e.1.1 e.1.2) =
        ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * p) × Fin (2 * p) =>
          e.1 < e.2 ∧ 0 < (pairedT Th e.1 ∩ pairedT Th e.2).card),
          2 * (pairedT Th e.1 ∩ pairedT Th e.2).card * f e.1 e.2 := by
      exact (Finset.sum_subtype (Finset.univ.filter fun e : Fin (2 * p) × Fin (2 * p) =>
        e.1 < e.2 ∧ 0 < (pairedT Th e.1 ∩ pairedT Th e.2).card)
        (fun _ => by simp) (fun e => 2 * (pairedT Th e.1 ∩ pairedT Th e.2).card * f e.1 e.2)).symm
    have hR : (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
          2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * f e.1.1 e.1.2) =
        ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * p) × Fin (2 * p) => e.1 < e.2),
          2 * (pairedT Th e.1 ∩ pairedT Th e.2).card * f e.1 e.2 := by
      exact (Finset.sum_subtype (Finset.univ.filter fun e : Fin (2 * p) × Fin (2 * p) => e.1 < e.2)
        (fun _ => by simp) (fun e => 2 * (pairedT Th e.1 ∩ pairedT Th e.2).card * f e.1 e.2)).symm
    rw [hL, hR, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro e _
    by_cases hlt : e.1 < e.2
    · by_cases hpos : 0 < (pairedT Th e.1 ∩ pairedT Th e.2).card
      · simp [hlt, hpos]
      · have h0 : (pairedT Th e.1 ∩ pairedT Th e.2).card = 0 := by omega
        simp [hlt, h0]
    · simp [hlt]
  -- Prove the 4 pair cases cleanly via a symmetric helper!
  suffices hmain : ∀ a b : Fin ((2 * p + 1) + 1), a.val < b.val →
      (∑ r : Fin (2 * p), bellInd a b ((fullPartySet p).erase (partyCol r))) +
      (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) * bellInd a b {partyCol r, hubCol p}) +
      (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
        2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * bellInd a b {partyCol e.1.1, partyCol e.1.2}) =
      (∑ K : Fin m, 2 * bellInd a b (sbJ Th K)) +
      (2 * p - 2) * bellInd a b (fullPartySet p) +
      (∑ r : Fin (2 * p), 2 * (p - 1) * (pairedT Th r).card * bellInd a b {partyCol r}) +
      2 * (p - 1) * (m - 1) * bellInd a b {hubCol p} by
    rw [hpair_all (fun r s => bellInd u v {partyCol r, partyCol s})]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact hmain u v hlt
    · simp_rw [hsymm u v]
      exact hmain v u hgt
  intro a b hab
  have ha_lt := a.isLt; have hb_lt := b.isLt
  -- Case split on b = O, b = hub, or b < 2*p
  by_cases hbO : b.val = 2 * p + 1
  · -- b is O = Fin.last (2*p+1)
    have hb_eq : b = Fin.last (2 * p + 1) := Fin.ext hbO
    subst hb_eq
    by_cases ha_hub : a.val = 2 * p
    · -- Case (hub, O)
      have ha_eq : a = hubCol p := Fin.ext ha_hub
      subst ha_eq
      have h1 : ∀ r : Fin (2 * p), bellInd (hubCol p) (Fin.last (2 * p + 1)) ((fullPartySet p).erase (partyCol r)) = 1 := by
        intro r; unfold bellInd fullPartySet partyCol hubCol; simp [Fin.ext_iff]; omega
      have h2 : ∀ r : Fin (2 * p), bellInd (hubCol p) (Fin.last (2 * p + 1)) {partyCol r, hubCol p} = 1 := by
        intro r; unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
      have h3 : ∀ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
          bellInd (hubCol p) (Fin.last (2 * p + 1)) {partyCol e.1.1, partyCol e.1.2} = 0 := by
        intro e; unfold bellInd partyCol hubCol
        have hne1 : (2 * p : Nat) ≠ e.1.1.val := by omega
        have hne2 : (2 * p : Nat) ≠ e.1.2.val := by omega
        have hne3 : (2 * p + 1 : Nat) ≠ e.1.1.val := by omega
        have hne4 : (2 * p + 1 : Nat) ≠ e.1.2.val := by omega
        simp [Fin.ext_iff, hne1, hne2, hne3, hne4]
      have h4 : ∀ K : Fin m, bellInd (hubCol p) (Fin.last (2 * p + 1)) (sbJ Th K) = 1 := by
        intro K; unfold bellInd sbJ hubCol; simp
      have h5 : bellInd (hubCol p) (Fin.last (2 * p + 1)) (fullPartySet p) = 1 := by
        unfold bellInd fullPartySet hubCol; simp [Fin.ext_iff]
      have h6 : ∀ r : Fin (2 * p), bellInd (hubCol p) (Fin.last (2 * p + 1)) {partyCol r} = 0 := by
        intro r; unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
      have h7 : bellInd (hubCol p) (Fin.last (2 * p + 1)) {hubCol p} = 1 := by
        unfold bellInd hubCol; simp [Fin.ext_iff]
      simp_rw [h1, h2, h3, h4, h5, h6, h7, Nat.mul_one, Nat.mul_zero, Finset.sum_const_zero, Nat.add_zero]
      -- LHS = 2p + ∑_r (2 |T r| - 1) = ∑_r 2 |T r| = 2 p m
      have hsumT : (∑ r : Fin (2 * p), (pairedT Th r).card) = p * m := by
        let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
          { toFun := fun x => match x with | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr i => ⟨i.val + p, by omega⟩
            invFun := fun s => if h : s.val < p then Sum.inl ⟨s.val, h⟩ else Sum.inr ⟨s.val - p, by omega⟩
            left_inv := by
              intro x; cases x with
              | inl i => simp [i.isLt]
              | inr i =>
                dsimp only; have h : ¬(i.val + p < p) := by omega
                simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
            right_inv := by
              intro s; dsimp only; by_cases h : s.val < p
              · simp [h]
              · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
        rw [← Fintype.sum_equiv e (fun x => (pairedT Th (e x)).card)
          (fun s => (pairedT Th s).card) (fun _ => rfl)]
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        have hpair : ∀ i : Fin p, (pairedT Th (e (Sum.inl i))).card + (pairedT Th (e (Sum.inr i))).card = m := by
          intro i
          have hc : e (Sum.inr i) = complParty (e (Sum.inl i)) := by unfold complParty; simp [e, i.isLt]
          rw [hc]; exact card_pairedT_add_compl Th _
        simp [hpair]
      have hsub : (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1)) + 2 * p =
          2 * ∑ r : Fin (2 * p), (pairedT Th r).card := by
        have h2p : 2 * p = ∑ _r : Fin (2 * p), 1 := by simp
        conv_lhs => arg 2; rw [h2p]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have := hne r; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one]
      have hpm : 2 * (p - 1) * (m - 1) + 2 * p + 2 * m = 2 * (p * m) + 2 := by
        zify [show 1 ≤ p by omega, show 1 ≤ m by omega]
        ring
      rw [hsumT] at hsub
      omega
    · -- Case (r0, O) where a = partyCol r0
      have ha_lt2 : a.val < 2 * p := by omega
      obtain ⟨r0, ha_eq⟩ : ∃ r0 : Fin (2 * p), a = partyCol r0 := ⟨⟨a.val, ha_lt2⟩, Fin.ext rfl⟩
      subst ha_eq
      have h1 : (∑ r : Fin (2 * p), bellInd (partyCol r0) (Fin.last (2 * p + 1)) ((fullPartySet p).erase (partyCol r))) =
          2 * p - 1 := by
        have hterm : ∀ r : Fin (2 * p),
            bellInd (partyCol r0) (Fin.last (2 * p + 1)) ((fullPartySet p).erase (partyCol r)) =
              if r = r0 then 0 else 1 := by
          intro r; unfold bellInd fullPartySet partyCol
          by_cases hr : r = r0
          · subst hr; simp
          · have hne_val : r0.val ≠ r.val := fun h => hr (Fin.ext h.symm)
            have hne_O : r0.val ≠ 2 * p + 1 := by omega
            simp [Fin.ext_iff, hne_val, hne_O]; omega
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, Nat.zero_add, Finset.sum_const, smul_eq_mul, Nat.mul_one]
        have : (Finset.univ.filter fun r : Fin (2 * p) => r ≠ r0) = Finset.univ.erase r0 := by
          ext r; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ r0)]; simp
      have h2 : (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) *
          bellInd (partyCol r0) (Fin.last (2 * p + 1)) {partyCol r, hubCol p}) =
          2 * (pairedT Th r0).card - 1 := by
        rw [Finset.sum_eq_single r0]
        · unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
        · intro r _ hne_r
          have : bellInd (partyCol r0) (Fin.last (2 * p + 1)) {partyCol r, hubCol p} = 0 := by
            unfold bellInd partyCol hubCol
            have hv : r0.val ≠ r.val := fun h => hne_r (Fin.ext h.symm)
            simp [Fin.ext_iff, hv]; omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r0) h
      have h3 : (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
          2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card *
          bellInd (partyCol r0) (Fin.last (2 * p + 1)) {partyCol e.1.1, partyCol e.1.2}) =
          2 * (p - 1) * (pairedT Th r0).card := by
        have hterm : ∀ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
            bellInd (partyCol r0) (Fin.last (2 * p + 1)) {partyCol e.1.1, partyCol e.1.2} =
              if e.1.1 = r0 ∨ e.1.2 = r0 then 1 else 0 := by
          intro e; unfold bellInd partyCol
          have h1 : (2 * p + 1 : Nat) ≠ e.1.1.val := by omega
          have h2 : (2 * p + 1 : Nat) ≠ e.1.2.val := by omega
          by_cases hm : e.1.1 = r0 ∨ e.1.2 = r0
          · rcases hm with h | h <;> simp [Fin.ext_iff, h, h1, h2] <;> omega
          · push Not at hm
            have h3 : r0.val ≠ e.1.1.val := fun h => hm.1 (Fin.ext h.symm)
            have h4 : r0.val ≠ e.1.2.val := fun h => hm.2 (Fin.ext h.symm)
            simp [Fin.ext_iff, h1, h2, h3, h4, hm.1, hm.2]
        simp_rw [hterm]
        have hbij : (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
            2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * (if e.1.1 = r0 ∨ e.1.2 = r0 then 1 else 0)) =
            ∑ s : Fin (2 * p), if s ≠ r0 then 2 * (pairedT Th r0 ∩ pairedT Th s).card else 0 := by
          -- Map each s ≠ r0 to the unique ordered pair {r0, s}
          simp only [mul_ite, Nat.mul_one, Nat.mul_zero]
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun s : Fin (2 * p) => s ≠ r0) = Finset.univ.erase r0 := by
            ext s; simp
          rw [hfilt]
          refine Finset.sum_bij (fun e _ => if e.1.1 = r0 then e.1.2 else e.1.1) ?_ ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            rcases he with h | h
            · simp [h, ne_of_gt (h ▸ e.2)]
            · simp [ne_of_lt (h ▸ e.2)]
          · intro e1 he1 e2 he2 hEq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
            apply Subtype.ext
            rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
            · simp only [h1, h2, ↓reduceIte] at hEq; exact Prod.ext (h1.trans h2.symm) hEq
            · have hne2 : e2.1.1 ≠ r0 := ne_of_lt (h2 ▸ e2.2)
              simp only [h1, hne2, ↓reduceIte] at hEq
              exact absurd (lt_trans (h1 ▸ e1.2) (hEq ▸ h2 ▸ e2.2)) (lt_irrefl _)
            · have hne1 : e1.1.1 ≠ r0 := ne_of_lt (h1 ▸ e1.2)
              simp only [hne1, h2, ↓reduceIte] at hEq
              exact absurd (lt_trans (h2 ▸ e2.2) (hEq ▸ h1 ▸ e1.2)) (lt_irrefl _)
            · have hne1 : e1.1.1 ≠ r0 := ne_of_lt (h1 ▸ e1.2)
              have hne2 : e2.1.1 ≠ r0 := ne_of_lt (h2 ▸ e2.2)
              simp only [hne1, hne2, ↓reduceIte] at hEq
              exact Prod.ext hEq (h1.trans h2.symm)
          · intro s hs
            have hne : s ≠ r0 := (Finset.mem_erase.mp hs).1
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine ⟨⟨(s, r0), hlt⟩, by simp, by simp [hne]⟩
            · refine ⟨⟨(r0, s), hgt⟩, by simp, by simp⟩
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases he with h | h
            · simp [h]
            · simp [h, ne_of_lt (h ▸ e.2), Finset.inter_comm]
        rw [hbij]
        have hpull : (∑ s : Fin (2 * p), if s ≠ r0 then 2 * (pairedT Th r0 ∩ pairedT Th s).card else 0) =
            2 * ∑ s : Fin (2 * p), if s ≠ r0 then (pairedT Th r0 ∩ pairedT Th s).card else 0 := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp
        rw [hpull, sum_inter_card_eq, Nat.mul_assoc]
      have h4 : (∑ K : Fin m, 2 * bellInd (partyCol r0) (Fin.last (2 * p + 1)) (sbJ Th K)) =
          2 * (pairedT Th r0).card := by
        have hterm : ∀ K : Fin m, bellInd (partyCol r0) (Fin.last (2 * p + 1)) (sbJ Th K) =
            if K ∈ pairedT Th r0 then 1 else 0 := by
          intro K; unfold bellInd sbJ partyCol
          have hO : ¬(2 * p + 1 < 2 * p) := by omega
          simp [r0.isLt, hO]
        simp_rw [hterm]
        rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        simp
      have h5 : bellInd (partyCol r0) (Fin.last (2 * p + 1)) (fullPartySet p) = 1 := by
        unfold bellInd fullPartySet partyCol; simp [Fin.ext_iff]; omega
      have h6 : (∑ r : Fin (2 * p), 2 * (p - 1) * (pairedT Th r).card *
          bellInd (partyCol r0) (Fin.last (2 * p + 1)) {partyCol r}) =
          2 * (p - 1) * (pairedT Th r0).card := by
        rw [Finset.sum_eq_single r0]
        · unfold bellInd partyCol; simp [Fin.ext_iff]; omega
        · intro r _ hne_r
          have : bellInd (partyCol r0) (Fin.last (2 * p + 1)) {partyCol r} = 0 := by
            unfold bellInd partyCol
            have hv : r0.val ≠ r.val := fun h => hne_r (Fin.ext h.symm)
            simp [Fin.ext_iff, hv]; omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r0) h
      have h7 : bellInd (partyCol r0) (Fin.last (2 * p + 1)) {hubCol p} = 0 := by
        unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
      rw [h1, h2, h3, h4, h5, h6, h7]
      have hne0 := hne r0
      omega
  · -- b < 2*p+1 (so neither a nor b is O!)
    by_cases hb_hub : b.val = 2 * p
    · -- Case (r0, hub)
      have hb_eq : b = hubCol p := Fin.ext hb_hub
      subst hb_eq
      have ha_lt2 : a.val < 2 * p := by omega
      obtain ⟨r0, ha_eq⟩ : ∃ r0 : Fin (2 * p), a = partyCol r0 := ⟨⟨a.val, ha_lt2⟩, Fin.ext rfl⟩
      subst ha_eq
      have h1 : (∑ r : Fin (2 * p), bellInd (partyCol r0) (hubCol p) ((fullPartySet p).erase (partyCol r))) = 1 := by
        rw [Finset.sum_eq_single r0]
        · unfold bellInd fullPartySet partyCol hubCol; simp [Fin.ext_iff]; omega
        · intro r _ hne_r
          unfold bellInd fullPartySet partyCol hubCol
          have hv : r0.val ≠ r.val := fun h => hne_r (Fin.ext h.symm)
          simp [Fin.ext_iff, hv]; omega
        · intro h; exact absurd (Finset.mem_univ r0) h
      have h2 : (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) *
          bellInd (partyCol r0) (hubCol p) {partyCol r, hubCol p}) =
          (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1)) - (2 * (pairedT Th r0).card - 1) := by
        have hterm : ∀ r : Fin (2 * p),
            bellInd (partyCol r0) (hubCol p) {partyCol r, hubCol p} = if r = r0 then 0 else 1 := by
          intro r; unfold bellInd partyCol hubCol
          by_cases hr : r = r0
          · subst hr; simp
          · have hv : r0.val ≠ r.val := fun h => hr (Fin.ext h.symm)
            have hne_h : r0.val ≠ 2 * p := by omega
            simp [Fin.ext_iff, hv, hne_h]; omega
        simp_rw [hterm]
        have hadd := Finset.add_sum_erase Finset.univ (fun r : Fin (2 * p) => 2 * (pairedT Th r).card - 1) (Finset.mem_univ r0)
        have heq : (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) * (if r = r0 then 0 else 1)) =
            ∑ r ∈ Finset.univ.erase r0, (2 * (pairedT Th r).card - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
          simp only [↓reduceIte, Nat.mul_zero, Nat.zero_add]
          apply Finset.sum_congr rfl; intro r hr
          simp [(Finset.mem_erase.mp hr).1]
        rw [heq]; omega
      have h3 : (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
          2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card *
          bellInd (partyCol r0) (hubCol p) {partyCol e.1.1, partyCol e.1.2}) =
          2 * (p - 1) * (pairedT Th r0).card := by
        have hterm : ∀ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
            bellInd (partyCol r0) (hubCol p) {partyCol e.1.1, partyCol e.1.2} =
              if e.1.1 = r0 ∨ e.1.2 = r0 then 1 else 0 := by
          intro e; unfold bellInd partyCol hubCol
          have h1 : (2 * p : Nat) ≠ e.1.1.val := by omega
          have h2 : (2 * p : Nat) ≠ e.1.2.val := by omega
          by_cases hm : e.1.1 = r0 ∨ e.1.2 = r0
          · rcases hm with h | h <;> simp [Fin.ext_iff, h, h1, h2] <;> omega
          · push Not at hm
            have h3 : r0.val ≠ e.1.1.val := fun h => hm.1 (Fin.ext h.symm)
            have h4 : r0.val ≠ e.1.2.val := fun h => hm.2 (Fin.ext h.symm)
            simp [Fin.ext_iff, h1, h2, h3, h4, hm.1, hm.2]
        simp_rw [hterm]
        simp only [mul_ite, Nat.mul_one, Nat.mul_zero]
        rw [← Finset.sum_filter]
        have hbij : (∑ e ∈ Finset.univ.filter (fun e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2} => e.1.1 = r0 ∨ e.1.2 = r0),
            2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card) =
            ∑ s ∈ Finset.univ.erase r0, 2 * (pairedT Th r0 ∩ pairedT Th s).card := by
          refine Finset.sum_bij (fun e _ => if e.1.1 = r0 then e.1.2 else e.1.1) ?_ ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            rcases he with h | h
            · simp [h, ne_of_gt (h ▸ e.2)]
            · simp [ne_of_lt (h ▸ e.2)]
          · intro e1 he1 e2 he2 hEq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
            apply Subtype.ext
            rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
            · simp only [h1, h2, ↓reduceIte] at hEq; exact Prod.ext (h1.trans h2.symm) hEq
            · have hne2 : e2.1.1 ≠ r0 := ne_of_lt (h2 ▸ e2.2)
              simp only [h1, hne2, ↓reduceIte] at hEq
              exact absurd (lt_trans (h1 ▸ e1.2) (hEq ▸ h2 ▸ e2.2)) (lt_irrefl _)
            · have hne1 : e1.1.1 ≠ r0 := ne_of_lt (h1 ▸ e1.2)
              simp only [hne1, h2, ↓reduceIte] at hEq
              exact absurd (lt_trans (h2 ▸ e2.2) (hEq ▸ h1 ▸ e1.2)) (lt_irrefl _)
            · have hne1 : e1.1.1 ≠ r0 := ne_of_lt (h1 ▸ e1.2)
              have hne2 : e2.1.1 ≠ r0 := ne_of_lt (h2 ▸ e2.2)
              simp only [hne1, hne2, ↓reduceIte] at hEq
              exact Prod.ext hEq (h1.trans h2.symm)
          · intro s hs
            have hne : s ≠ r0 := (Finset.mem_erase.mp hs).1
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine ⟨⟨(s, r0), hlt⟩, by simp, by simp [hne]⟩
            · refine ⟨⟨(r0, s), hgt⟩, by simp, by simp⟩
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            rcases he with h | h
            · simp [h]
            · simp [h, ne_of_lt (h ▸ e.2), Finset.inter_comm]
        rw [hbij]
        have hpull : (∑ s ∈ Finset.univ.erase r0, 2 * (pairedT Th r0 ∩ pairedT Th s).card) =
            2 * ∑ s : Fin (2 * p), if s ≠ r0 then (pairedT Th r0 ∩ pairedT Th s).card else 0 := by
          rw [Finset.mul_sum]; simp only [mul_ite, Nat.mul_zero]; rw [← Finset.sum_filter]
          have : (Finset.univ.filter fun s : Fin (2 * p) => s ≠ r0) = Finset.univ.erase r0 := by ext s; simp
          rw [this]
        rw [hpull, sum_inter_card_eq, Nat.mul_assoc]
      have h4 : (∑ K : Fin m, 2 * bellInd (partyCol r0) (hubCol p) (sbJ Th K)) =
          2 * (m - (pairedT Th r0).card) := by
        have hterm : ∀ K : Fin m, bellInd (partyCol r0) (hubCol p) (sbJ Th K) =
            if K ∉ pairedT Th r0 then 1 else 0 := by
          intro K; unfold bellInd sbJ partyCol hubCol
          by_cases hm : K ∈ pairedT Th r0 <;> simp [r0.isLt, hm]
        simp_rw [hterm]
        rw [← Finset.mul_sum, ← Finset.card_filter]
        have hcomp : (Finset.univ.filter fun K : Fin m => K ∉ pairedT Th r0) = Finset.univ \ pairedT Th r0 := by
          ext K; simp
        rw [hcomp, Finset.card_sdiff, Finset.inter_univ]; simp
      have h5 : bellInd (partyCol r0) (hubCol p) (fullPartySet p) = 0 := by
        unfold bellInd fullPartySet partyCol hubCol; simp [Fin.ext_iff]; omega
      have h6 : (∑ r : Fin (2 * p), 2 * (p - 1) * (pairedT Th r).card *
          bellInd (partyCol r0) (hubCol p) {partyCol r}) =
          2 * (p - 1) * (pairedT Th r0).card := by
        rw [Finset.sum_eq_single r0]
        · unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
        · intro r _ hne_r
          have : bellInd (partyCol r0) (hubCol p) {partyCol r} = 0 := by
            unfold bellInd partyCol hubCol
            have hv : r0.val ≠ r.val := fun h => hne_r (Fin.ext h.symm)
            simp [Fin.ext_iff, hv]; omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ r0) h
      have h7 : bellInd (partyCol r0) (hubCol p) {hubCol p} = 1 := by
        unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
      rw [h1, h2, h3, h4, h5, h6, h7]
      -- Simplify ∑_r (2|T r| - 1) = 2pm - 2p
      have hsumT : (∑ r : Fin (2 * p), (pairedT Th r).card) = p * m := by
        let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
          { toFun := fun x => match x with | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr i => ⟨i.val + p, by omega⟩
            invFun := fun s => if h : s.val < p then Sum.inl ⟨s.val, h⟩ else Sum.inr ⟨s.val - p, by omega⟩
            left_inv := by
              intro x; cases x with
              | inl i => simp [i.isLt]
              | inr i =>
                dsimp only; have h : ¬(i.val + p < p) := by omega
                simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
            right_inv := by
              intro s; dsimp only; by_cases h : s.val < p
              · simp [h]
              · simp only [h, ↓reduceDIte]; apply Fin.ext; dsimp; omega }
        rw [← Fintype.sum_equiv e (fun x => (pairedT Th (e x)).card)
          (fun s => (pairedT Th s).card) (fun _ => rfl)]
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        have hpair : ∀ i : Fin p, (pairedT Th (e (Sum.inl i))).card + (pairedT Th (e (Sum.inr i))).card = m := by
          intro i
          have hc : e (Sum.inr i) = complParty (e (Sum.inl i)) := by unfold complParty; simp [e, i.isLt]
          rw [hc]; exact card_pairedT_add_compl Th _
        simp [hpair]
      have hsub : (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1)) + 2 * p = 2 * (p * m) := by
        rw [← hsumT]
        have h2p : 2 * p = ∑ _r : Fin (2 * p), 1 := by simp
        conv_lhs => arg 2; rw [h2p]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have := hne r; omega
      have hle_m : (pairedT Th r0).card ≤ m := by simpa using Finset.card_le_univ (pairedT Th r0)
      have hne0 := hne r0
      have hle_sum : 2 * (pairedT Th r0).card - 1 ≤ ∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) :=
        Finset.single_le_sum (f := fun r => 2 * (pairedT Th r).card - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r0)
      have hpm : 2 * (p - 1) * (m - 1) + 2 * p + 2 * m = 2 * (p * m) + 2 := by
        zify [show 1 ≤ p by omega, show 1 ≤ m by omega]
        ring
      omega
    · -- Case (r1, r2) with r1 < r2 < 2*p
      have ha_lt2 : a.val < 2 * p := by omega
      have hb_lt2 : b.val < 2 * p := by omega
      obtain ⟨r1, ha_eq⟩ : ∃ r1 : Fin (2 * p), a = partyCol r1 := ⟨⟨a.val, ha_lt2⟩, Fin.ext rfl⟩
      obtain ⟨r2, hb_eq⟩ : ∃ r2 : Fin (2 * p), b = partyCol r2 := ⟨⟨b.val, hb_lt2⟩, Fin.ext rfl⟩
      subst ha_eq; subst hb_eq
      have hr12 : r1 < r2 := hab
      have hne12 : r1 ≠ r2 := ne_of_lt hr12
      have h1 : (∑ r : Fin (2 * p), bellInd (partyCol r1) (partyCol r2) ((fullPartySet p).erase (partyCol r))) = 2 := by
        have hterm : ∀ r : Fin (2 * p),
            bellInd (partyCol r1) (partyCol r2) ((fullPartySet p).erase (partyCol r)) =
              if r = r1 ∨ r = r2 then 1 else 0 := by
          intro r; unfold bellInd fullPartySet partyCol
          by_cases h : r = r1
          · have hne_val : r2.val ≠ r1.val := fun hh => hne12 (Fin.ext hh.symm)
            rw [h]; simp [Fin.ext_iff, hne_val]; omega
          · by_cases h' : r = r2
            · have hne_val : r1.val ≠ r2.val := fun hh => hne12 (Fin.ext hh)
              rw [h']; simp [Fin.ext_iff, hne_val]; omega
            · have hv1 : r1.val ≠ r.val := fun hh => h (Fin.ext hh.symm)
              have hv2 : r2.val ≠ r.val := fun hh => h' (Fin.ext hh.symm)
              simp [Fin.ext_iff, hv1, hv2, h, h']; omega
        simp_rw [hterm]
        have hpair : (Finset.univ.filter fun r : Fin (2 * p) => r = r1 ∨ r = r2) = {r1, r2} := by
          ext r; simp
        rw [Finset.sum_boole, Nat.cast_id, hpair, Finset.card_pair hne12]
      have h2 : (∑ r : Fin (2 * p), (2 * (pairedT Th r).card - 1) *
          bellInd (partyCol r1) (partyCol r2) {partyCol r, hubCol p}) =
          (2 * (pairedT Th r1).card - 1) + (2 * (pairedT Th r2).card - 1) := by
        have hterm : ∀ r : Fin (2 * p),
            bellInd (partyCol r1) (partyCol r2) {partyCol r, hubCol p} =
              if r = r1 ∨ r = r2 then 1 else 0 := by
          intro r; unfold bellInd partyCol hubCol
          by_cases h : r = r1
          · have hv : r2.val ≠ r1.val := fun hh => hne12 (Fin.ext hh.symm)
            rw [h]; simp [Fin.ext_iff, hv]; omega
          · by_cases h' : r = r2
            · have hv : r1.val ≠ r2.val := fun hh => hne12 (Fin.ext hh)
              rw [h']; simp [Fin.ext_iff, hv]; omega
            · have hv1 : r1.val ≠ r.val := fun hh => h (Fin.ext hh.symm)
              have hv2 : r2.val ≠ r.val := fun hh => h' (Fin.ext hh.symm)
              simp [Fin.ext_iff, hv1, hv2, h, h']; omega
        simp_rw [hterm]
        simp only [mul_ite, Nat.mul_one, Nat.mul_zero]
        have hpair : (Finset.univ.filter fun r : Fin (2 * p) => r = r1 ∨ r = r2) = {r1, r2} := by
          ext r; simp
        rw [← Finset.sum_filter, hpair, Finset.sum_pair hne12]
      have h3 : (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
          2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card *
          bellInd (partyCol r1) (partyCol r2) {partyCol e.1.1, partyCol e.1.2}) +
          4 * (pairedT Th r1 ∩ pairedT Th r2).card =
          2 * (p - 1) * (pairedT Th r1).card + 2 * (p - 1) * (pairedT Th r2).card := by
        -- An ordered pair e = (u, v) separates r1 and r2 iff e touches r1 XOR e touches r2!
        -- So sum_{e sep} = sum_{e touches r1} + sum_{e touches r2} - 2 * term({r1, r2})!
        have hinc : ∀ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
            bellInd (partyCol r1) (partyCol r2) {partyCol e.1.1, partyCol e.1.2} +
              2 * (if e = ⟨(r1, r2), hr12⟩ then 1 else 0) =
            (if e.1.1 = r1 ∨ e.1.2 = r1 then 1 else 0) +
              (if e.1.1 = r2 ∨ e.1.2 = r2 then 1 else 0) := by
          intro e
          unfold bellInd partyCol
          by_cases he : e = ⟨(r1, r2), hr12⟩
          · subst he; simp
          · have hnotboth : ¬((e.1.1 = r1 ∨ e.1.2 = r1) ∧ (e.1.1 = r2 ∨ e.1.2 = r2)) := by
              rintro ⟨h1, h2⟩
              apply he; apply Subtype.ext
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact absurd (h1.symm.trans h2) hne12
              · exact Prod.ext h1 h2
              · exact absurd (lt_trans hr12 (h2 ▸ h1 ▸ e.2)) (lt_irrefl _)
              · exact absurd (h1.symm.trans h2) hne12
            have h1_iff : (partyCol r1 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _)) ↔
                (e.1.1 = r1 ∨ e.1.2 = r1) := by
              simp [partyCol, Fin.ext_iff, eq_comm]
            have h2_iff : (partyCol r2 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _)) ↔
                (e.1.1 = r2 ∨ e.1.2 = r2) := by
              simp [partyCol, Fin.ext_iff, eq_comm]
            dsimp [partyCol] at h1_iff h2_iff
            simp only [he, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
            by_cases ha1 : e.1.1 = r1 ∨ e.1.2 = r1
            · have ha2 : ¬(e.1.1 = r2 ∨ e.1.2 = r2) := fun h => hnotboth ⟨ha1, h⟩
              have hb1 : (⟨r1.val, by omega⟩ : Fin ((2 * p + 1) + 1)) ∈ ({⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩} : Finset _) := h1_iff.mpr ha1
              have hb2 : (⟨r2.val, by omega⟩ : Fin ((2 * p + 1) + 1)) ∉ ({⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩} : Finset _) := fun h => ha2 (h2_iff.mp h)
              simp [ha1, ha2, hb1, hb2]
            · by_cases ha2 : e.1.1 = r2 ∨ e.1.2 = r2
              · have hb1 : (⟨r1.val, by omega⟩ : Fin ((2 * p + 1) + 1)) ∉ ({⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩} : Finset _) := fun h => ha1 (h1_iff.mp h)
                have hb2 : (⟨r2.val, by omega⟩ : Fin ((2 * p + 1) + 1)) ∈ ({⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩} : Finset _) := h2_iff.mpr ha2
                simp [ha1, ha2, hb1, hb2]
              · have hb1 : (⟨r1.val, by omega⟩ : Fin ((2 * p + 1) + 1)) ∉ ({⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩} : Finset _) := fun h => ha1 (h1_iff.mp h)
                have hb2 : (⟨r2.val, by omega⟩ : Fin ((2 * p + 1) + 1)) ∉ ({⟨e.1.1.val, by omega⟩, ⟨e.1.2.val, by omega⟩} : Finset _) := fun h => ha2 (h2_iff.mp h)
                simp [ha1, ha2, hb1, hb2]
        have hsum_touch : ∀ r0 : Fin (2 * p),
            (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
              2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * (if e.1.1 = r0 ∨ e.1.2 = r0 then 1 else 0)) =
            2 * (p - 1) * (pairedT Th r0).card := by
          intro r0
          simp only [mul_ite, Nat.mul_one, Nat.mul_zero]
          rw [← Finset.sum_filter]
          have hbij : (∑ e ∈ Finset.univ.filter (fun e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2} => e.1.1 = r0 ∨ e.1.2 = r0),
              2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card) =
              ∑ s ∈ Finset.univ.erase r0, 2 * (pairedT Th r0 ∩ pairedT Th s).card := by
            refine Finset.sum_bij (fun e _ => if e.1.1 = r0 then e.1.2 else e.1.1) ?_ ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              rcases he with h | h
              · simp [h, ne_of_gt (h ▸ e.2)]
              · simp [ne_of_lt (h ▸ e.2)]
            · intro e1 he1 e2 he2 hEq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
              apply Subtype.ext
              rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
              · simp only [h1, h2, ↓reduceIte] at hEq; exact Prod.ext (h1.trans h2.symm) hEq
              · have hne2 : e2.1.1 ≠ r0 := ne_of_lt (h2 ▸ e2.2)
                simp only [h1, hne2, ↓reduceIte] at hEq
                exact absurd (lt_trans (h1 ▸ e1.2) (hEq ▸ h2 ▸ e2.2)) (lt_irrefl _)
              · have hne1 : e1.1.1 ≠ r0 := ne_of_lt (h1 ▸ e1.2)
                simp only [hne1, h2, ↓reduceIte] at hEq
                exact absurd (lt_trans (h2 ▸ e2.2) (hEq ▸ h1 ▸ e1.2)) (lt_irrefl _)
              · have hne1 : e1.1.1 ≠ r0 := ne_of_lt (h1 ▸ e1.2)
                have hne2 : e2.1.1 ≠ r0 := ne_of_lt (h2 ▸ e2.2)
                simp only [hne1, hne2, ↓reduceIte] at hEq
                exact Prod.ext hEq (h1.trans h2.symm)
            · intro s hs
              have hne : s ≠ r0 := (Finset.mem_erase.mp hs).1
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · refine ⟨⟨(s, r0), hlt⟩, by simp, by simp [hne]⟩
              · refine ⟨⟨(r0, s), hgt⟩, by simp, by simp⟩
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              rcases he with h | h
              · simp [h]
              · simp [h, ne_of_lt (h ▸ e.2), Finset.inter_comm]
          rw [hbij]
          have hpull : (∑ s ∈ Finset.univ.erase r0, 2 * (pairedT Th r0 ∩ pairedT Th s).card) =
              2 * ∑ s : Fin (2 * p), if s ≠ r0 then (pairedT Th r0 ∩ pairedT Th s).card else 0 := by
            rw [Finset.mul_sum]; simp only [mul_ite, Nat.mul_zero]; rw [← Finset.sum_filter]
            have : (Finset.univ.filter fun s : Fin (2 * p) => s ≠ r0) = Finset.univ.erase r0 := by ext s; simp
            rw [this]
          rw [hpull, sum_inter_card_eq, Nat.mul_assoc]
        have hsum_all := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun e _ =>
          congrArg (2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * ·) (hinc e)
        simp only [Nat.mul_add, Finset.sum_add_distrib] at hsum_all
        rw [hsum_touch r1, hsum_touch r2] at hsum_all
        have hdiag : (∑ e : {e : Fin (2 * p) × Fin (2 * p) // e.1 < e.2},
            2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card * (2 * (if e = ⟨(r1, r2), hr12⟩ then 1 else 0))) =
            4 * (pairedT Th r1 ∩ pairedT Th r2).card := by
          rw [Finset.sum_eq_single ⟨(r1, r2), hr12⟩]
          · simp; ring
          · intro e _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdiag] at hsum_all
        exact hsum_all
      have h4 : (∑ K : Fin m, 2 * bellInd (partyCol r1) (partyCol r2) (sbJ Th K)) +
          4 * (pairedT Th r1 ∩ pairedT Th r2).card =
          2 * (pairedT Th r1).card + 2 * (pairedT Th r2).card := by
        have hterm : ∀ K : Fin m,
            2 * bellInd (partyCol r1) (partyCol r2) (sbJ Th K) +
              4 * (if K ∈ pairedT Th r1 ∩ pairedT Th r2 then 1 else 0) =
            2 * (if K ∈ pairedT Th r1 then 1 else 0) +
              2 * (if K ∈ pairedT Th r2 then 1 else 0) := by
          intro K; unfold bellInd sbJ partyCol
          by_cases h1 : K ∈ pairedT Th r1 <;> by_cases h2 : K ∈ pairedT Th r2 <;>
            simp [r1.isLt, r2.isLt, h1, h2]
        have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun K _ => hterm K
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum
        rw [Finset.mul_sum] at hsum
        exact hsum
      have h5 : bellInd (partyCol r1) (partyCol r2) (fullPartySet p) = 0 := by
        unfold bellInd fullPartySet partyCol; simp [Fin.ext_iff]; omega
      have h6 : (∑ r : Fin (2 * p), 2 * (p - 1) * (pairedT Th r).card *
          bellInd (partyCol r1) (partyCol r2) {partyCol r}) =
          2 * (p - 1) * (pairedT Th r1).card + 2 * (p - 1) * (pairedT Th r2).card := by
        have hterm : ∀ r : Fin (2 * p),
            bellInd (partyCol r1) (partyCol r2) {partyCol r} = if r = r1 ∨ r = r2 then 1 else 0 := by
          intro r; unfold bellInd partyCol
          by_cases h : r = r1
          · have hv : r2.val ≠ r1.val := fun hh => hne12 (Fin.ext hh.symm)
            rw [h]; simp [Fin.ext_iff, hv]
          · by_cases h' : r = r2
            · have hv : r1.val ≠ r2.val := fun hh => hne12 (Fin.ext hh)
              rw [h']; simp [Fin.ext_iff, hv]
            · have hv1 : r1.val ≠ r.val := fun hh => h (Fin.ext hh.symm)
              have hv2 : r2.val ≠ r.val := fun hh => h' (Fin.ext hh.symm)
              simp [Fin.ext_iff, hv1, hv2, h, h']
        simp_rw [hterm]
        simp only [mul_ite, Nat.mul_one, Nat.mul_zero]
        have hpair : (Finset.univ.filter fun r : Fin (2 * p) => r = r1 ∨ r = r2) = {r1, r2} := by
          ext r; simp
        rw [← Finset.sum_filter, hpair, Finset.sum_pair hne12]
      have h7 : bellInd (partyCol r1) (partyCol r2) {hubCol p} = 0 := by
        unfold bellInd partyCol hubCol; simp [Fin.ext_iff]; omega
      rw [h1, h2, h5, h6, h7]
      have hne1 := hne r1; have hne2 := hne r2
      omega

/-! ### Single-Word Realizable Lower Bound `(q / 2) ∣ k` at `z'` -/

/-- The single realizable word `z'`: activates all `2p` co-singletons and zero pairs. -/
def sbZPrime {p m : Nat} (Th : Fin p → Finset (Fin m)) : SbLHS Th → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

/-- `z'` lies in the realizable domain `A(Q̂)` (all active terms are co-singletons containing `hubCol p`,
and every LHS term has size `2` or `N - 1`). -/
theorem sb_zPrime_realizable {p m : Nat} (hp : 2 ≤ p) (Th : Fin p → Finset (Fin m)) :
    realizable (sbL Th) (sbZPrime Th) := by
  constructor
  · intro i j hi hj
    cases i with
    | inl r1 =>
      cases j with
      | inl r2 =>
        refine ⟨hubCol p, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;>
          simp [sbL, fullPartySet, partyCol, hubCol, Fin.ext_iff] <;> omega
      | inr _ => simp [sbZPrime] at hj
    | inr _ => simp [sbZPrime] at hi
  · intro i j hi hsub
    cases i with
    | inl r1 =>
      cases j with
      | inl _ => rfl
      | inr j' =>
        exfalso
        have hle := Finset.card_le_card hsub
        have h1 : (sbL Th (Sum.inl r1)).card = 2 * p := by
          unfold sbL fullPartySet
          have hmem : partyCol r1 ∈ Finset.univ.erase (Fin.last (2 * p + 1)) := by
            simp [partyCol, Fin.ext_iff]; omega
          rw [Finset.card_erase_of_mem hmem]; simp
        have h2 : (sbL Th (Sum.inr j')).card ≤ 2 := by
          cases j' with
          | inl r => simp [sbL]; exact Finset.card_le_two
          | inr e => simp [sbL]; exact Finset.card_le_two
        omega
    | inr _ => simp [sbZPrime] at hi

/-- Total LHS weight of terms containing colour `c`. -/
private def sbPinWeightL {p m : Nat} (Th : Fin p → Finset (Fin m))
    (c : Fin ((2 * p + 1) + 1)) : Nat :=
  ∑ i : SbLHS Th, if pin (sbL Th) c i = true then sbAlpha Th i else 0

/-- Total RHS weight of terms containing colour `c`. -/
private def sbPinWeightR {p m : Nat} (Th : Fin p → Finset (Fin m))
    (c : Fin ((2 * p + 1) + 1)) : Nat :=
  ∑ j : SbRHS p m, if pin (sbR Th) c j = true then sbBeta Th j else 0

private theorem sb_balanced_pinWeight {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m)) (hne : ∀ r, 0 < (pairedT Th r).card)
    (c : Fin ((2 * p + 1) + 1)) (hc : c ≠ Fin.last (2 * p + 1)) :
    sbPinWeightL Th c = sbPinWeightR Th c := by
  have h := sb_superbalanced hp hm Th hne c (Fin.last (2 * p + 1)) hc
  have hL : (∑ i : SbLHS Th, sbAlpha Th i * bellInd c (Fin.last (2 * p + 1)) (sbL Th i)) =
      sbPinWeightL Th c := by
    unfold sbPinWeightL; apply Finset.sum_congr rfl; intro i _
    have hO : Fin.last (2 * p + 1) ∉ sbL Th i := by
      rcases i with r | r | e
      · simp [sbL, fullPartySet]
      · simp [sbL, partyCol, hubCol, Fin.ext_iff]; omega
      · simp [sbL, partyCol, Fin.ext_iff]; omega
    unfold bellInd pin
    by_cases hmem : c ∈ sbL Th i <;> simp [hO, hmem]
  have hR : (∑ j : SbRHS p m, sbBeta Th j * bellInd c (Fin.last (2 * p + 1)) (sbR Th j)) =
      sbPinWeightR Th c := by
    unfold sbPinWeightR; apply Finset.sum_congr rfl; intro j _
    have hO : Fin.last (2 * p + 1) ∉ sbR Th j := by
      rcases j with K | ⟨⟩ | r | ⟨⟩
      · unfold sbR sbJ; simp
      · simp [sbR, fullPartySet]
      · simp [sbR, partyCol, Fin.ext_iff]; omega
      · simp [sbR, hubCol, Fin.ext_iff]
    unfold bellInd pin
    by_cases hmem : c ∈ sbR Th j <;> simp [hO, hmem]
  rw [← hL, ← hR]; exact h

/-- Exact `d_α(z', pin c)` distances from `z'` to `O`, `hub`, and party `r < 2*p`. -/
private theorem sb_dist_zPrime_O {p m : Nat} (Th : Fin p → Finset (Fin m)) :
    distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (Fin.last (2 * p + 1))) = 2 * p := by
  unfold distance
  simp only [Fintype.sum_sum_type, sbZPrime, sbAlpha, pin, sbL]
  have h1 : ∀ r : Fin (2 * p), Fin.last (2 * p + 1) ∉ (fullPartySet p).erase (partyCol r) := by
    intro r; simp [fullPartySet]
  have h2 : ∀ r : Fin (2 * p), Fin.last (2 * p + 1) ∉ ({partyCol r, hubCol p} : Finset _) := by
    intro r; simp [partyCol, hubCol, Fin.ext_iff]; omega
  have h3 : ∀ e : SbPair Th, Fin.last (2 * p + 1) ∉ ({partyCol e.1.1, partyCol e.1.2} : Finset _) := by
    intro e; simp [partyCol, Fin.ext_iff]; omega
  simp [h1, h2, h3]

private theorem sb_dist_zPrime_hub {p m : Nat} (Th : Fin p → Finset (Fin m)) :
    distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (hubCol p)) + 2 * p =
      sbPinWeightL Th (hubCol p) := by
  unfold distance sbPinWeightL
  simp only [Fintype.sum_sum_type, sbZPrime, sbAlpha, pin, sbL]
  have h1 : ∀ r : Fin (2 * p), hubCol p ∈ (fullPartySet p).erase (partyCol r) := by
    intro r; simp [fullPartySet, partyCol, hubCol, Fin.ext_iff]; omega
  have h2 : ∀ r : Fin (2 * p), hubCol p ∈ ({partyCol r, hubCol p} : Finset _) := by
    intro r; simp
  have h3 : ∀ e : SbPair Th, hubCol p ∉ ({partyCol e.1.1, partyCol e.1.2} : Finset _) := by
    intro e; simp [partyCol, hubCol, Fin.ext_iff]; omega
  simp [h1, h2, h3]; omega

private theorem sb_dist_zPrime_party {p m : Nat} (Th : Fin p → Finset (Fin m)) (r0 : Fin (2 * p)) :
    distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (partyCol r0)) + (2 * p - 1) =
      sbPinWeightL Th (partyCol r0) + 1 := by
  unfold distance sbPinWeightL
  simp only [Fintype.sum_sum_type, sbZPrime, sbAlpha, pin, sbL]
  have h1_d : (∑ r : Fin (2 * p), if true = decide (partyCol r0 ∈ (fullPartySet p).erase (partyCol r)) then 0 else 1) = 1 := by
    rw [Finset.sum_eq_single r0]
    · simp
    · intro r _ hne
      have hv : r0.val ≠ r.val := fun h => hne (Fin.ext h.symm)
      simp [fullPartySet, partyCol, Fin.ext_iff, hv]; omega
    · intro h; exact absurd (Finset.mem_univ r0) h
  have h1_w : (∑ r : Fin (2 * p), if decide (partyCol r0 ∈ (fullPartySet p).erase (partyCol r)) = true then 1 else 0) = 2 * p - 1 := by
    have hterm : ∀ r : Fin (2 * p),
        (if decide (partyCol r0 ∈ (fullPartySet p).erase (partyCol r)) = true then 1 else 0) =
          if r = r0 then 0 else 1 := by
      intro r; by_cases hr : r = r0
      · subst hr; simp
      · have hv : r0.val ≠ r.val := fun h => hr (Fin.ext h.symm)
        simp [fullPartySet, partyCol, Fin.ext_iff, hv, hr]; omega
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.zero_add, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    have : (Finset.univ.filter fun r : Fin (2 * p) => r ≠ r0) = Finset.univ.erase r0 := by ext r; simp
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ r0)]; simp
  have h2 : (∑ r : Fin (2 * p), if false = decide (partyCol r0 ∈ ({partyCol r, hubCol p} : Finset _)) then 0 else 2 * (pairedT Th r).card - 1) =
      ∑ r : Fin (2 * p), if decide (partyCol r0 ∈ ({partyCol r, hubCol p} : Finset _)) = true then 2 * (pairedT Th r).card - 1 else 0 := by
    apply Finset.sum_congr rfl; intro r _
    by_cases h : partyCol r0 ∈ ({partyCol r, hubCol p} : Finset _) <;> simp [h]
  have h3 : (∑ e : SbPair Th, if false = decide (partyCol r0 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _)) then 0 else 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card) =
      ∑ e : SbPair Th, if decide (partyCol r0 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _)) = true then 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card else 0 := by
    apply Finset.sum_congr rfl; intro e _
    by_cases h : partyCol r0 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _) <;> simp [h]
  change (∑ r : Fin (2 * p), if true = decide (partyCol r0 ∈ (fullPartySet p).erase (partyCol r)) then 0 else 1) +
      ((∑ r : Fin (2 * p), if false = decide (partyCol r0 ∈ ({partyCol r, hubCol p} : Finset _)) then 0 else 2 * (pairedT Th r).card - 1) +
       (∑ e : SbPair Th, if false = decide (partyCol r0 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _)) then 0 else 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card)) +
      (2 * p - 1) =
      (∑ r : Fin (2 * p), if decide (partyCol r0 ∈ (fullPartySet p).erase (partyCol r)) = true then 1 else 0) +
      ((∑ r : Fin (2 * p), if decide (partyCol r0 ∈ ({partyCol r, hubCol p} : Finset _)) = true then 2 * (pairedT Th r).card - 1 else 0) +
       (∑ e : SbPair Th, if decide (partyCol r0 ∈ ({partyCol e.1.1, partyCol e.1.2} : Finset _)) = true then 2 * (pairedT Th e.1.1 ∩ pairedT Th e.1.2).card else 0)) + 1
  rw [h1_d, h1_w, h2, h3]; omega

/-- **Single-Word Realizable Lower Bound (`(q / 2) ∣ k`):**
On ANY domain `D` containing `z'` and all pins (in particular `A(Q̂)` or the full cube),
every scale-`k` integer count certificate for `Q̂(T, ω)` satisfies `(q / 2) ∣ k`. -/
theorem sb_lower_bound {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin p, 2 * (∑ K ∈ Th r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K)
    {D : (SbLHS Th → Bool) → Prop} (hz : D (sbZPrime Th)) {k : Nat}
    (C : Cert (sbL Th) (sbR Th) (sbAlpha Th) (sbBeta Th) D k) :
    (q / 2) ∣ k := by
  have hne := pairedT_nonempty_of_bal Th ω q hsum hcoprime hbal
  have hqeven := q_even_of_bal (by omega) Th ω q hbal
  set y := C.value (sbZPrime Th)
  have hbox : ∀ j, y j ≤ k * sbBeta Th j := C.bound (sbZPrime Th) hz
  -- Helper: l1(y, pin c) + 2 * s_c = |y| + k * R_c
  have hl1_pin : ∀ c : Fin ((2 * p + 1) + 1),
      l1 y (C.value (pin (sbL Th) c)) +
        2 * (∑ j : SbRHS p m, if pin (sbR Th) c j = true then y j else 0) =
      (∑ j : SbRHS p m, y j) + k * sbPinWeightR Th c := by
    intro c
    unfold l1 sbPinWeightR
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [C.boundary c j]
    have hbj := hbox j
    by_cases hpj : pin (sbR Th) c j = true
    · simp only [hpj, ↓reduceIte]; unfold Nat.dist; omega
    · simp [hpj, Nat.dist]
  -- 1. Purifier O gives ∑ y ≤ 2 p k
  have hO_le : (∑ j : SbRHS p m, y j) ≤ k * (2 * p) := by
    have hc : l1 y (C.value (pin (sbL Th) (Fin.last (2 * p + 1)))) ≤
        k * distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (Fin.last (2 * p + 1))) :=
      C.contracts (sbZPrime Th) hz (pin (sbL Th) (Fin.last (2 * p + 1))) (C.pin_mem _)
    rw [sb_dist_zPrime_O] at hc
    have hO_pin : ∀ j, pin (sbR Th) (Fin.last (2 * p + 1)) j = false := by
      intro j; unfold pin sbR
      rcases j with K | ⟨⟩ | r | ⟨⟩
      · unfold sbJ; simp
      · simp [fullPartySet]
      · simp [partyCol, Fin.ext_iff]; omega
      · simp [hubCol, Fin.ext_iff]
    have h1 := hl1_pin (Fin.last (2 * p + 1))
    have hR0 : sbPinWeightR Th (Fin.last (2 * p + 1)) = 0 := by
      unfold sbPinWeightR; apply Finset.sum_eq_zero; intro j _; simp [hO_pin j]
    have hs0 : (∑ j : SbRHS p m, if pin (sbR Th) (Fin.last (2 * p + 1)) j = true then y j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _; simp [hO_pin j]
    simp only [hR0, hs0, Nat.mul_zero, Nat.add_zero] at h1
    omega
  -- 2. Hub party n gives ∑ y = 2 p k and y_r = 0 for all singletons r < 2p
  have hhub_ne : hubCol p ≠ Fin.last (2 * p + 1) := by simp [hubCol, Fin.ext_iff]
  have hbal_hub := sb_balanced_pinWeight hp hm Th hne (hubCol p) hhub_ne
  have hc_hub : l1 y (C.value (pin (sbL Th) (hubCol p))) ≤
      k * distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (hubCol p)) :=
    C.contracts (sbZPrime Th) hz (pin (sbL Th) (hubCol p)) (C.pin_mem _)
  have hd_hub := sb_dist_zPrime_hub Th
  have hl_hub := hl1_pin (hubCol p)
  have hhub_in : ∀ j : SbRHS p m,
      (pin (sbR Th) (hubCol p) j = true) ↔
        match j with
        | Sum.inl _ => True
        | Sum.inr (Sum.inl ()) => True
        | Sum.inr (Sum.inr (Sum.inl _)) => False
        | Sum.inr (Sum.inr (Sum.inr ())) => True := by
    intro j; unfold pin sbR
    rcases j with K | ⟨⟩ | r | ⟨⟩
    · unfold sbJ; simp [hubCol]
    · simp [fullPartySet, hubCol, Fin.ext_iff]
    · simp [partyCol, hubCol, Fin.ext_iff]; omega
    · simp
  have hsum_y_split : (∑ j : SbRHS p m, y j) =
      (∑ K : Fin m, y (Sum.inl K)) + y (Sum.inr (Sum.inl ())) +
      (∑ r : Fin (2 * p), y (Sum.inr (Sum.inr (Sum.inl r)))) +
      y (Sum.inr (Sum.inr (Sum.inr ()))) := by
    simp [Fintype.sum_sum_type, add_assoc]
  have hs_hub : (∑ j : SbRHS p m, if pin (sbR Th) (hubCol p) j = true then y j else 0) =
      (∑ K : Fin m, y (Sum.inl K)) + y (Sum.inr (Sum.inl ())) +
      y (Sum.inr (Sum.inr (Sum.inr ()))) := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, hhub_in, ↓reduceIte,
      Finset.sum_const_zero, add_assoc]
    simp
  -- From hc_hub, hd_hub, hbal_hub, hl_hub: |y| + k * (2p) ≤ 2 * s_hub ≤ 2 * |y| ≤ 2 * k * (2p)
  have hmul_hub : k * distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (hubCol p)) + k * (2 * p) =
      k * sbPinWeightR Th (hubCol p) := by
    rw [← Nat.mul_add, hd_hub, hbal_hub]
  have hy_sing_zero : ∀ r : Fin (2 * p), y (Sum.inr (Sum.inr (Sum.inl r))) = 0 := by
    have hsum0 : (∑ r : Fin (2 * p), y (Sum.inr (Sum.inr (Sum.inl r)))) = 0 := by omega
    intro r
    have hle := Finset.single_le_sum (f := fun r => y (Sum.inr (Sum.inr (Sum.inl r))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have htot_eq : (∑ K : Fin m, y (Sum.inl K)) + y (Sum.inr (Sum.inl ())) +
      y (Sum.inr (Sum.inr (Sum.inr ()))) = k * (2 * p) := by omega
  -- 3. Every party r < 2*p gives y_{[N]} + ∑_{K ∈ T r} y_K ≥ k * (2p - 1)
  have hparty_ge : ∀ r : Fin (2 * p),
      k * (2 * p - 1) ≤ y (Sum.inr (Sum.inl ())) + ∑ K ∈ pairedT Th r, y (Sum.inl K) := by
    intro r
    have hr_ne : partyCol r ≠ Fin.last (2 * p + 1) := by simp [partyCol, Fin.ext_iff]; omega
    have hbal_r := sb_balanced_pinWeight hp hm Th hne (partyCol r) hr_ne
    have hc_r : l1 y (C.value (pin (sbL Th) (partyCol r))) ≤
        k * distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (partyCol r)) :=
      C.contracts (sbZPrime Th) hz (pin (sbL Th) (partyCol r)) (C.pin_mem _)
    have hd_r := sb_dist_zPrime_party Th r
    have hl_r := hl1_pin (partyCol r)
    have hmul_r : k * distance (sbAlpha Th) (sbZPrime Th) (pin (sbL Th) (partyCol r)) + k * (2 * p - 1) =
        k * sbPinWeightR Th (partyCol r) + k := by
      have := congrArg (k * ·) hd_r
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hbal_r] at this
      exact this
    have hs_r : (∑ j : SbRHS p m, if pin (sbR Th) (partyCol r) j = true then y j else 0) =
        (∑ K ∈ pairedT Th r, y (Sum.inl K)) + y (Sum.inr (Sum.inl ())) := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, pin, sbR]
      have hJ : (∑ K : Fin m, if decide (partyCol r ∈ sbJ Th K) = true then y (Sum.inl K) else 0) =
          ∑ K ∈ pairedT Th r, y (Sum.inl K) := by
        rw [← Finset.sum_filter]
        congr 1; ext K; unfold sbJ partyCol; simp [r.isLt]
      have hfull : partyCol r ∈ fullPartySet p := by
        simp [fullPartySet, partyCol, Fin.ext_iff]; omega
      have hhub : partyCol r ∉ ({hubCol p} : Finset _) := by
        simp [partyCol, hubCol, Fin.ext_iff]; omega
      simp only [hfull, hhub, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
        Nat.add_zero, hy_sing_zero, ite_self, Finset.sum_const_zero]
      exact congrArg (· + y (Sum.inr (Sum.inl ()))) hJ
    have hysum_val : (∑ j : SbRHS p m, y j) = k * (2 * p) := by omega
    have h2p : k * (2 * p) = k * (2 * p - 1) + k := by
      zify [show 1 ≤ 2 * p by omega]; ring
    omega
  -- 4. Sum a complementary pair (r, complParty r) -> locks y_{[N]} = k*(2p-2), y_hub = 0, ∑_K y_K = 2k, ∑_{T r} y_K = k!
  have hy_full_le : y (Sum.inr (Sum.inl ())) ≤ k * (2 * p - 2) := hbox (Sum.inr (Sum.inl ()))
  have hy_coin_bal : ∀ r : Fin (2 * p),
      2 * (∑ K ∈ pairedT Th r, y (Sum.inl K)) = ∑ K : Fin m, y (Sum.inl K) := by
    have hpair_sum : ∀ r : Fin (2 * p),
        (∑ K ∈ pairedT Th r, y (Sum.inl K)) + (∑ K ∈ pairedT Th (complParty r), y (Sum.inl K)) =
        ∑ K : Fin m, y (Sum.inl K) := by
      intro r
      have hc : pairedT Th (complParty r) = Finset.univ \ pairedT Th r := by
        ext K; simp [mem_pairedT_compl]
      rw [hc, Nat.add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ _)
    intro r
    have h1 := hparty_ge r
    have h2 := hparty_ge (complParty r)
    have hp_sum := hpair_sum r
    have h2p1 : k * (2 * p) = k * (2 * p - 2) + 2 * k := by
      zify [show 2 ≤ 2 * p by omega]; ring
    have h2p2 : k * (2 * p - 1) = k * (2 * p - 2) + k := by
      zify [show 1 ≤ 2 * p by omega, show 2 ≤ 2 * p by omega]; ring
    omega
  have hy_coin_sum : ∑ K : Fin m, y (Sum.inl K) = 2 * k := by
    let r0 : Fin (2 * p) := ⟨0, by omega⟩
    have h1 := hparty_ge r0
    have h2 := hparty_ge (complParty r0)
    have hp_sum : (∑ K ∈ pairedT Th r0, y (Sum.inl K)) + (∑ K ∈ pairedT Th (complParty r0), y (Sum.inl K)) =
        ∑ K : Fin m, y (Sum.inl K) := by
      have hc : pairedT Th (complParty r0) = Finset.univ \ pairedT Th r0 := by
        ext K; simp [mem_pairedT_compl]
      rw [hc, Nat.add_comm]
      exact Finset.sum_sdiff (Finset.subset_univ _)
    have h2p1 : k * (2 * p) = k * (2 * p - 2) + 2 * k := by
      zify [show 2 ≤ 2 * p by omega]; ring
    have h2p2 : k * (2 * p - 1) = k * (2 * p - 2) + k := by
      zify [show 1 ≤ 2 * p by omega, show 2 ≤ 2 * p by omega]; ring
    omega
  -- 5. Apply (W1) uniqueness + Bézout coprimality -> (q / 2) ∣ k!
  have hy_half_bal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, y (Sum.inl K)) = ∑ K : Fin m, y (Sum.inl K) := by
    intro r
    have h := hy_coin_bal ⟨r.val, by omega⟩
    unfold pairedT at h
    simpa [r.isLt] using h
  have hprop := huniq (fun K => y (Sum.inl K)) hy_half_bal
  obtain ⟨u, hu⟩ := hcoprime
  have hq2 : 2 * (q / 2) = q := by obtain ⟨t, rfl⟩ := hqeven; omega
  have hdiv_int : ((q / 2 : Nat) : Int) ∣ (k : Int) := by
    refine ⟨∑ K : Fin m, u K * (y (Sum.inl K) : Int), ?_⟩
    calc (k : Int) = (k : Int) * 1 := (mul_one _).symm
      _ = (k : Int) * ∑ K : Fin m, u K * (ω K : Int) := by rw [hu]
      _ = ∑ K : Fin m, u K * ((k : Int) * (ω K : Int)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro K _; ring
      _ = ∑ K : Fin m, u K * (((q / 2 : Nat) : Int) * (y (Sum.inl K) : Int)) := by
          apply Finset.sum_congr rfl; intro K _
          have hK := hprop K
          rw [hy_coin_sum] at hK
          have hK2 : (q / 2) * y (Sum.inl K) = k * ω K := by
            have hmul : 2 * ((q / 2) * y (Sum.inl K)) = 2 * (k * ω K) := by
              rw [← Nat.mul_assoc, hq2, hK]; ring
            omega
          have hKi : ((q / 2 : Nat) : Int) * (y (Sum.inl K) : Int) = (k : Int) * (ω K : Int) := by
            exact_mod_cast hK2
          rw [hKi]
      _ = ((q / 2 : Nat) : Int) * ∑ K : Fin m, u K * (y (Sum.inl K) : Int) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro K _; ring
  exact Int.ofNat_dvd.mp hdiv_int

/-! ### Explicit Closed-Form Scale-`(q / 2)` Full-Cube Contraction Map via `E_{p+1}` -/

/-- Pull back a full-cube word `x : SbLHS Th → Bool` onto `EdgeOn (sbJ Th K)` (`SA^1_K`). -/
def sbEdge1 {p m : Nat} (Th : Fin p → Finset (Fin m)) (K : Fin m)
    (x : SbLHS Th → Bool) (e : EdgeOn (sbJ Th K)) : Bool :=
  if hu : e.1.1.val < 2 * p then
    if hv : e.1.2.val < 2 * p then
      have hKu : K ∈ pairedT Th ⟨e.1.1.val, hu⟩ := by
        have h := e.2.1; simp only [sbJ, Finset.mem_filter, Finset.mem_univ, true_and, hu, ↓reduceDIte] at h; exact h
      have hKv : K ∈ pairedT Th ⟨e.1.2.val, hv⟩ := by
        have h := e.2.2.1; simp only [sbJ, Finset.mem_filter, Finset.mem_univ, true_and, hv, ↓reduceDIte] at h; exact h
      have hlam : 0 < (pairedT Th ⟨e.1.1.val, hu⟩ ∩ pairedT Th ⟨e.1.2.val, hv⟩).card :=
        Finset.card_pos.mpr ⟨K, Finset.mem_inter.mpr ⟨hKu, hKv⟩⟩
      x (Sum.inr (Sum.inr ⟨(⟨e.1.1.val, hu⟩, ⟨e.1.2.val, hv⟩), e.2.2.2, hlam⟩))
    else
      x (Sum.inr (Sum.inl ⟨e.1.1.val, hu⟩))
  else false

/-- Pull back a full-cube word `x : SbLHS Th → Bool` onto `EdgeOn (univ \ sbJ Th K)` (`SA^2_K`),
flipping co-singleton bits `{u, O}`. Uses `∀ K, 0 < ω K` so every pair `{u, v}` missing `J_K`
automatically has `|T u ∩ T v| > 0` (zero ghost pairs!). -/
def sbEdge2 {p m : Nat} (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (K : Fin m) (x : SbLHS Th → Bool) (e : EdgeOn (Finset.univ \ sbJ Th K)) : Bool :=
  if hu : e.1.1.val < 2 * p then
    if hv : e.1.2.val < 2 * p then
      have hKu : K ∉ pairedT Th ⟨e.1.1.val, hu⟩ := by
        have h := e.2.1; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, sbJ,
          Finset.mem_filter, hu, ↓reduceDIte] at h; exact h
      have hKv : K ∉ pairedT Th ⟨e.1.2.val, hv⟩ := by
        have h := e.2.2.1; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, sbJ,
          Finset.mem_filter, hv, ↓reduceDIte] at h; exact h
      have hlam : 0 < (pairedT Th ⟨e.1.1.val, hu⟩ ∩ pairedT Th ⟨e.1.2.val, hv⟩).card := by
        by_contra h0
        have hemp : pairedT Th ⟨e.1.1.val, hu⟩ ∩ pairedT Th ⟨e.1.2.val, hv⟩ = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        have hdisj : Disjoint (pairedT Th ⟨e.1.1.val, hu⟩) (pairedT Th ⟨e.1.2.val, hv⟩) :=
          Finset.disjoint_iff_inter_eq_empty.mpr hemp
        have hbu := pairedT_bal Th ω q hsum hbal ⟨e.1.1.val, hu⟩
        have hbv := pairedT_bal Th ω q hsum hbal ⟨e.1.2.val, hv⟩
        have hunion_sum : ∑ J ∈ pairedT Th ⟨e.1.1.val, hu⟩ ∪ pairedT Th ⟨e.1.2.val, hv⟩, ω J = q := by
          rw [Finset.sum_union hdisj]; omega
        have hK_not : K ∉ pairedT Th ⟨e.1.1.val, hu⟩ ∪ pairedT Th ⟨e.1.2.val, hv⟩ := by
          simp [hKu, hKv]
        have hadd := Finset.add_sum_erase (s := insert K (pairedT Th ⟨e.1.1.val, hu⟩ ∪ pairedT Th ⟨e.1.2.val, hv⟩))
          ω (Finset.mem_insert_self K _)
        rw [Finset.erase_insert hK_not, hunion_sum] at hadd
        have hle : ∑ J ∈ insert K (pairedT Th ⟨e.1.1.val, hu⟩ ∪ pairedT Th ⟨e.1.2.val, hv⟩), ω J ≤ q := by
          rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have hKpos := hpos K
        omega
      x (Sum.inr (Sum.inr ⟨(⟨e.1.1.val, hu⟩, ⟨e.1.2.val, hv⟩), e.2.2.2, hlam⟩))
    else
      !x (Sum.inl ⟨e.1.1.val, hu⟩)
  else false

/-- The closed-form scale-`(q / 2)` full-cube integer contraction map for `Q̂(T, ω) = C(2 Q(T, ω))`. -/
def sbMap {p m : Nat} (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (x : SbLHS Th → Bool) : SbRHS p m → Nat
  | Sum.inl K =>
      (q - ω K) * eSAll (sbJ Th K) (sbEdge1 Th K x) +
        ω K * (1 - eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x))
  | Sum.inr (Sum.inl ()) =>
      ∑ K : Fin m, ω K * ((p - 1) - eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (Fin.last (2 * p + 1)))
  | Sum.inr (Sum.inr (Sum.inl r)) =>
      ∑ K : Fin m,
        (if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (partyCol r)
         else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r))
  | Sum.inr (Sum.inr (Sum.inr ())) =>
      ∑ K : Fin m, (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (hubCol p)

private theorem dist_sum_le {ι : Type*} (s : Finset ι) (f g : ι → Nat) :
    Nat.dist (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Nat.dist (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.dist]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ∀ a1 a2 b1 b2 : Nat, Nat.dist (a1 + b1) (a2 + b2) ≤ Nat.dist a1 a2 + Nat.dist b1 b2 := by
      intro a1 a2 b1 b2; unfold Nat.dist; omega
    exact le_trans (hadd _ _ _ _) (Nat.add_le_add_left ih _)

private theorem dist_sub_const_le (C a b : Nat) (ha : a ≤ C) (hb : b ≤ C) :
    Nat.dist (C - a) (C - b) = Nat.dist a b := by
  unfold Nat.dist; omega

theorem sbMap_bound {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (x : SbLHS Th → Bool) (j : SbRHS p m) :
    sbMap Th ω q hsum hpos hbal x j ≤ q / 2 * sbBeta Th j := by
  have hqeven := q_even_of_bal (by omega) Th ω q hbal
  have hq2 : 2 * (q / 2) = q := by obtain ⟨t, rfl⟩ := hqeven; omega
  have hωle : ∀ K, ω K ≤ q := fun K =>
    hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)
  rcases j with K | ⟨⟩ | r | ⟨⟩
  · dsimp [sbMap, sbBeta]
    have h1 := eSAll_le (sbJ Th K) (sbEdge1 Th K x)
    have h2 := eSAll_le (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x)
    have hK := hωle K
    calc (q - ω K) * eSAll (sbJ Th K) (sbEdge1 Th K x) +
          ω K * (1 - eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x))
        ≤ (q - ω K) * 1 + ω K * 1 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ (by omega))
      _ = q := by omega
      _ = q / 2 * 2 := by omega
  · dsimp [sbMap, sbBeta]
    calc (∑ K : Fin m, ω K * ((p - 1) - eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (Fin.last (2 * p + 1))))
        ≤ ∑ K : Fin m, ω K * (p - 1) :=
          Finset.sum_le_sum fun K _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = q * (p - 1) := by rw [← Finset.sum_mul, hsum]
      _ = (2 * (q / 2)) * (p - 1) := by rw [hq2]
      _ = q / 2 * (2 * (p - 1)) := by ring
      _ = q / 2 * (2 * p - 2) := by congr 1; omega
  · dsimp [sbMap, sbBeta]
    have hle_term : ∀ K : Fin m,
        (if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (partyCol r)
         else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r)) ≤
        (if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) := by
      intro K
      by_cases hK : K ∈ pairedT Th r
      · simp only [hK, ↓reduceIte]
        have hv := eSVert_le (sbJ Th K) (sbEdge1 Th K x) (partyCol r)
        rw [sbJ_card] at hv
        exact Nat.mul_le_mul_left _ (by omega)
      · simp only [hK, ↓reduceIte]
        have hv := eSVert_le (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r)
        rw [sbJ_compl_card] at hv
        exact Nat.mul_le_mul_left _ (by omega)
    have hbr := pairedT_bal Th ω q hsum hbal r
    have hsum_eq : (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) =
        q * (p - 1) * (pairedT Th r).card := by
      have h1 : (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) =
          ((∑ K ∈ pairedT Th r, (q - ω K)) + (∑ K ∈ Finset.univ \ pairedT Th r, ω K)) * (p - 1) := by
        rw [Nat.add_mul, Finset.sum_mul, Finset.sum_mul]
        have hsplit : (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) =
            (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else 0) +
            (∑ K : Fin m, if K ∉ pairedT Th r then ω K * (p - 1) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro K _
          by_cases hK : K ∈ pairedT Th r <;> simp [hK]
        rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]
        congr 1
        rw [← Finset.sum_filter]; congr 1; ext K; simp
      rw [h1]
      have hs1 : (∑ K ∈ pairedT Th r, (q - ω K)) + (∑ K ∈ pairedT Th r, ω K) = q * (pairedT Th r).card := by
        rw [← Finset.sum_add_distrib]
        have : ∑ K ∈ pairedT Th r, ((q - ω K) + ω K) = ∑ _K ∈ pairedT Th r, q :=
          Finset.sum_congr rfl fun K _ => by have := hωle K; omega
        rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hs2 := Finset.sum_sdiff (Finset.subset_univ (pairedT Th r)) (f := ω)
      rw [hsum] at hs2
      have hmid : (∑ K ∈ pairedT Th r, (q - ω K)) + (∑ K ∈ Finset.univ \ pairedT Th r, ω K) =
          q * (pairedT Th r).card := by omega
      rw [hmid]; ring
    refine le_trans (Finset.sum_le_sum fun K _ => hle_term K) ?_
    rw [hsum_eq]
    have hmul : q * (p - 1) * (pairedT Th r).card = q / 2 * (2 * (p - 1) * (pairedT Th r).card) := by
      calc q * (p - 1) * (pairedT Th r).card = (2 * (q / 2)) * (p - 1) * (pairedT Th r).card := by rw [hq2]
        _ = q / 2 * (2 * (p - 1) * (pairedT Th r).card) := by ring
    exact le_of_eq hmul
  · dsimp [sbMap, sbBeta]
    have hle_term : ∀ K : Fin m,
        (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (hubCol p) ≤ (q - ω K) * (p - 1) := by
      intro K
      have hv := eSVert_le (sbJ Th K) (sbEdge1 Th K x) (hubCol p)
      rw [sbJ_card] at hv
      exact Nat.mul_le_mul_left _ (by omega)
    refine le_trans (Finset.sum_le_sum fun K _ => hle_term K) ?_
    rw [← Finset.sum_mul]
    have hs1 : (∑ K : Fin m, (q - ω K)) + q = q * m := by
      conv_lhs => arg 2; rw [← hsum]
      rw [← Finset.sum_add_distrib]
      have : ∑ K : Fin m, ((q - ω K) + ω K) = ∑ _K : Fin m, q :=
        Finset.sum_congr rfl fun K _ => by have := hωle K; omega
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    have hs2 : ∑ K : Fin m, (q - ω K) = q * (m - 1) := by
      have hm1 : q * (m - 1) + q = q * m := by
        have hm' : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hm']
        rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hs2]
    exact le_of_eq (by
      calc q * (m - 1) * (p - 1) = (2 * (q / 2)) * (m - 1) * (p - 1) := by rw [hq2]
        _ = q / 2 * (2 * (p - 1) * (m - 1)) := by ring)

theorem sbMap_boundary {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (c : Fin ((2 * p + 1) + 1)) (j : SbRHS p m) :
    sbMap Th ω q hsum hpos hbal (pin (sbL Th) c) j =
      if pin (sbR Th) c j = true then q / 2 * sbBeta Th j else 0 := by
  have hqeven := q_even_of_bal (by omega) Th ω q hbal
  have hq2 : 2 * (q / 2) = q := by obtain ⟨t, rfl⟩ := hqeven; omega
  have hωle : ∀ K, ω K ≤ q := fun K =>
    hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)
  have he1_pin : ∀ K : Fin m,
      (c ∈ sbJ Th K →
        eSVert (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) c)) c = p - 1 ∧
        (∀ w ∈ sbJ Th K, w ≠ c → eSVert (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) c)) w = 0) ∧
        eSAll (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) c)) = 1) ∧
      (c ∉ sbJ Th K →
        (∀ w, eSVert (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) c)) w = 0) ∧
        eSAll (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) c)) = 0) := by
    intro K
    have hcard := sbJ_card Th K
    constructor
    · intro hcK
      have hst : ∀ e : EdgeOn (sbJ Th K), sbEdge1 Th K (pin (sbL Th) c) e = decide (e.1.1 = c ∨ e.1.2 = c) := by
        intro e
        have hu_lt : e.1.1.val < 2 * p := by
          have h1 := e.2.1; have h2 := e.2.2.1; have hlt := e.2.2.2
          unfold sbJ at h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          split_ifs at h1 h2 <;> omega
        unfold sbEdge1
        simp only [hu_lt, ↓reduceDIte]
        split_ifs with hv_lt
        · unfold pin sbL partyCol; simp [Fin.ext_iff, eq_comm]
        · have hv_eq : e.1.2 = hubCol p := by
            have h2 := e.2.2.1; unfold sbJ at h2; simp [hv_lt] at h2
            exact Fin.ext h2
          unfold pin sbL partyCol hubCol
          have hv_val : e.1.2.val = 2 * p := congrArg Fin.val hv_eq
          simp [Fin.ext_iff, hv_val, eq_comm]
      have h := eS_star (sbJ Th K) (by omega) c hcK _ hst
      rw [hcard] at h; exact ⟨by omega, h.2.1, h.2.2⟩
    · intro hcK
      have hemp : ∀ e : EdgeOn (sbJ Th K), sbEdge1 Th K (pin (sbL Th) c) e = false := by
        intro e
        have hne1 : e.1.1 ≠ c := fun h => hcK (h ▸ e.2.1)
        have hne2 : e.1.2 ≠ c := fun h => hcK (h ▸ e.2.2.1)
        unfold sbEdge1
        split_ifs with hu_lt hv_lt
        · unfold pin sbL partyCol
          have h1 : c.val ≠ e.1.1.val := fun h => hne1 (Fin.ext h.symm)
          have h2 : c.val ≠ e.1.2.val := fun h => hne2 (Fin.ext h.symm)
          simp [Fin.ext_iff, h1, h2]
        · have hv_eq : e.1.2 = hubCol p := by
            have h2 := e.2.2.1; unfold sbJ at h2; simp [hv_lt] at h2
            exact Fin.ext h2
          unfold pin sbL partyCol hubCol
          have h1 : c.val ≠ e.1.1.val := fun h => hne1 (Fin.ext h.symm)
          have h2 : c.val ≠ 2 * p := fun h => hne2 (hv_eq.trans (Fin.ext h.symm))
          simp [Fin.ext_iff, h1, h2]
        · rfl
      exact eS_empty (sbJ Th K) _ hemp
  have he2_pin : ∀ K : Fin m,
      (c ∈ Finset.univ \ sbJ Th K →
        eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c)) c = p - 1 ∧
        (∀ w ∈ Finset.univ \ sbJ Th K, w ≠ c →
          eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c)) w = 0) ∧
        eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c)) = 1) ∧
      (c ∉ Finset.univ \ sbJ Th K →
        (∀ w, eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c)) w = 0) ∧
        eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c)) = 0) := by
    intro K
    have hcard := sbJ_compl_card Th K
    have hnot_hub : hubCol p ∉ Finset.univ \ sbJ Th K := by
      simp [sbJ, hubCol]
    have hlt_or_last : ∀ w ∈ Finset.univ \ sbJ Th K, w.val < 2 * p ∨ w = Fin.last (2 * p + 1) := by
      intro w hw
      have hne : w ≠ hubCol p := fun h => hnot_hub (h ▸ hw)
      have hlt := w.isLt
      by_cases h1 : w.val < 2 * p
      · left; exact h1
      · right; apply Fin.ext; simp [hubCol, Fin.ext_iff] at hne ⊢; omega
    constructor
    · intro hcKc
      have hst : ∀ e : EdgeOn (Finset.univ \ sbJ Th K),
          sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c) e = decide (e.1.1 = c ∨ e.1.2 = c) := by
        intro e
        have hu_lt : e.1.1.val < 2 * p := by
          rcases hlt_or_last e.1.1 e.2.1 with h | h
          · exact h
          · exfalso; have hlt := e.2.2.2; have h2 := e.1.2.isLt
            rw [h] at hlt; simp [Fin.lt_def] at hlt; omega
        unfold sbEdge2
        simp only [hu_lt, ↓reduceDIte]
        split_ifs with hv_lt
        · unfold pin sbL partyCol; simp [Fin.ext_iff, eq_comm]
        · have hv_eq : e.1.2 = Fin.last (2 * p + 1) := by
            rcases hlt_or_last e.1.2 e.2.2.1 with h | h
            · exact absurd h hv_lt
            · exact h
          unfold pin sbL fullPartySet partyCol
          by_cases hcO : c = Fin.last (2 * p + 1)
          · subst hcO; simp [hv_eq]
          · by_cases hcu : c.val = e.1.1.val
            · have heq1 : e.1.1 = c := Fin.ext hcu.symm
              simp [Fin.ext_iff, hcu, heq1]
            · have hne1 : e.1.1 ≠ c := fun h => hcu (congrArg Fin.val h).symm
              have hne2 : e.1.2 ≠ c := fun h => hcO (h.symm.trans hv_eq)
              simp [Fin.ext_iff, hcu, hcO, hne1, hne2]
      have h := eS_star (Finset.univ \ sbJ Th K) (by omega) c hcKc _ hst
      rw [hcard] at h; exact ⟨by omega, h.2.1, h.2.2⟩
    · intro hcKc
      have hemp : ∀ e : EdgeOn (Finset.univ \ sbJ Th K),
          sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c) e = false := by
        intro e
        have hne1 : e.1.1 ≠ c := fun h => hcKc (h ▸ e.2.1)
        have hne2 : e.1.2 ≠ c := fun h => hcKc (h ▸ e.2.2.1)
        have hc_ne_O : c ≠ Fin.last (2 * p + 1) := by
          intro h; subst h; apply hcKc; simp [sbJ]
        unfold sbEdge2
        split_ifs with hu_lt hv_lt
        · unfold pin sbL partyCol
          have h1 : c.val ≠ e.1.1.val := fun h => hne1 (Fin.ext h.symm)
          have h2 : c.val ≠ e.1.2.val := fun h => hne2 (Fin.ext h.symm)
          simp [Fin.ext_iff, h1, h2]
        · unfold pin sbL fullPartySet partyCol
          have h1 : c.val ≠ e.1.1.val := fun h => hne1 (Fin.ext h.symm)
          simp [Fin.ext_iff, h1, hc_ne_O]
        · rfl
      exact eS_empty (Finset.univ \ sbJ Th K) _ hemp
  rcases j with K | ⟨⟩ | r | ⟨⟩
  · dsimp [sbMap, sbBeta, pin, sbR]
    by_cases hcK : c ∈ sbJ Th K
    · have h1 := (he1_pin K).1 hcK
      have h2 := (he2_pin K).2 (by simp [hcK])
      rw [h1.2.2, h2.2]; simp only [hcK, decide_true, ↓reduceIte, Nat.sub_zero, Nat.mul_one]
      have := hωle K; omega
    · have h1 := (he1_pin K).2 hcK
      have h2 := (he2_pin K).1 (by simp [hcK])
      rw [h1.2, h2.2.2]; simp [hcK]
  · dsimp [sbMap, sbBeta, pin, sbR]
    by_cases hcO : c = Fin.last (2 * p + 1)
    · subst hcO
      simp only [fullPartySet, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero; intro K _
      have hOin : Fin.last (2 * p + 1) ∈ Finset.univ \ sbJ Th K := by simp [sbJ]
      rw [((he2_pin K).1 hOin).1]; simp
    · simp only [fullPartySet, Finset.mem_erase, ne_eq, hcO, not_false_eq_true, Finset.mem_univ,
        and_self, decide_true, ↓reduceIte]
      have hterm : ∀ K : Fin m,
          ω K * ((p - 1) - eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) c)) (Fin.last (2 * p + 1))) =
          ω K * (p - 1) := by
        intro K
        by_cases hcK : c ∈ sbJ Th K
        · rw [((he2_pin K).2 (by simp [hcK])).1]; simp
        · have hOin : Fin.last (2 * p + 1) ∈ Finset.univ \ sbJ Th K := by simp [sbJ]
          rw [((he2_pin K).1 (by simp [hcK])).2.1 _ hOin (Ne.symm hcO)]; simp
      rw [Finset.sum_congr rfl fun K _ => hterm K, ← Finset.sum_mul, hsum]
      calc q * (p - 1) = (2 * (q / 2)) * (p - 1) := by rw [hq2]
        _ = q / 2 * (2 * (p - 1)) := by ring
        _ = q / 2 * (2 * p - 2) := by congr 1; omega
  · dsimp [sbMap, sbBeta, pin, sbR]
    by_cases hcr : c = partyCol r
    · subst hcr
      simp only [Finset.mem_singleton, decide_true, ↓reduceIte]
      have hterm : ∀ K : Fin m,
          (if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) (partyCol r))) (partyCol r)
           else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K (pin (sbL Th) (partyCol r))) (partyCol r)) =
          (if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) := by
        intro K
        by_cases hK : K ∈ pairedT Th r
        · have hin : partyCol r ∈ sbJ Th K := by unfold sbJ partyCol; simp [r.isLt, hK]
          simp only [hK, ↓reduceIte, ((he1_pin K).1 hin).1]
        · have hout : partyCol r ∈ Finset.univ \ sbJ Th K := by unfold sbJ partyCol; simp [r.isLt, hK]
          simp only [hK, ↓reduceIte, ((he2_pin K).1 hout).1]
      rw [Finset.sum_congr rfl fun K _ => hterm K]
      have hbr := pairedT_bal Th ω q hsum hbal r
      have h1 : (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) =
          ((∑ K ∈ pairedT Th r, (q - ω K)) + (∑ K ∈ Finset.univ \ pairedT Th r, ω K)) * (p - 1) := by
        rw [Nat.add_mul, Finset.sum_mul, Finset.sum_mul]
        have hsplit : (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else ω K * (p - 1)) =
            (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * (p - 1) else 0) +
            (∑ K : Fin m, if K ∉ pairedT Th r then ω K * (p - 1) else 0) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro K _
          by_cases hK : K ∈ pairedT Th r <;> simp [hK]
        rw [hsplit, Finset.sum_ite_mem, Finset.univ_inter]
        congr 1; rw [← Finset.sum_filter]; congr 1; ext K; simp
      rw [h1]
      have hs1 : (∑ K ∈ pairedT Th r, (q - ω K)) + (∑ K ∈ pairedT Th r, ω K) = q * (pairedT Th r).card := by
        rw [← Finset.sum_add_distrib]
        have : ∑ K ∈ pairedT Th r, ((q - ω K) + ω K) = ∑ _K ∈ pairedT Th r, q :=
          Finset.sum_congr rfl fun K _ => by have := hωle K; omega
        rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hs2 := Finset.sum_sdiff (Finset.subset_univ (pairedT Th r)) (f := ω)
      rw [hsum] at hs2
      have hmid : (∑ K ∈ pairedT Th r, (q - ω K)) + (∑ K ∈ Finset.univ \ pairedT Th r, ω K) =
          q * (pairedT Th r).card := by omega
      rw [hmid]
      calc q * (pairedT Th r).card * (p - 1) = (2 * (q / 2)) * (pairedT Th r).card * (p - 1) := by rw [hq2]
        _ = q / 2 * (2 * (p - 1) * (pairedT Th r).card) := by ring
    · simp only [Finset.mem_singleton, hcr, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero; intro K _
      by_cases hK : K ∈ pairedT Th r
      · have hrin : partyCol r ∈ sbJ Th K := by unfold sbJ partyCol; simp [r.isLt, hK]
        simp only [hK, ↓reduceIte]
        by_cases hcK : c ∈ sbJ Th K
        · rw [((he1_pin K).1 hcK).2.1 _ hrin (Ne.symm hcr)]; simp
        · rw [((he1_pin K).2 hcK).1]; simp
      · have hrout : partyCol r ∈ Finset.univ \ sbJ Th K := by unfold sbJ partyCol; simp [r.isLt, hK]
        simp only [hK, ↓reduceIte]
        by_cases hcK : c ∈ sbJ Th K
        · rw [((he2_pin K).2 (by simp [hcK])).1]; simp
        · rw [((he2_pin K).1 (by simp [hcK])).2.1 _ hrout (Ne.symm hcr)]; simp
  · dsimp [sbMap, sbBeta, pin, sbR]
    by_cases hch : c = hubCol p
    · subst hch
      simp only [Finset.mem_singleton, decide_true, ↓reduceIte]
      have hterm : ∀ K : Fin m,
          (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K (pin (sbL Th) (hubCol p))) (hubCol p) =
          (q - ω K) * (p - 1) := by
        intro K
        have hin : hubCol p ∈ sbJ Th K := by unfold sbJ hubCol; simp
        rw [((he1_pin K).1 hin).1]
      rw [Finset.sum_congr rfl fun K _ => hterm K, ← Finset.sum_mul]
      have hs1 : (∑ K : Fin m, (q - ω K)) + q = q * m := by
        conv_lhs => arg 2; rw [← hsum]
        rw [← Finset.sum_add_distrib]
        have : ∑ K : Fin m, ((q - ω K) + ω K) = ∑ _K : Fin m, q :=
          Finset.sum_congr rfl fun K _ => by have := hωle K; omega
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      have hs2 : ∑ K : Fin m, (q - ω K) = q * (m - 1) := by
        have hm1 : q * (m - 1) + q = q * m := by
          have hm' : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm']
          rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hs2]
      calc q * (m - 1) * (p - 1) = (2 * (q / 2)) * (m - 1) * (p - 1) := by rw [hq2]
        _ = q / 2 * (2 * (p - 1) * (m - 1)) := by ring
    · simp only [Finset.mem_singleton, hch, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_eq_zero; intro K _
      have hhin : hubCol p ∈ sbJ Th K := by unfold sbJ hubCol; simp
      by_cases hcK : c ∈ sbJ Th K
      · rw [((he1_pin K).1 hcK).2.1 _ hhin (Ne.symm hch)]; simp
      · rw [((he1_pin K).2 hcK).1]; simp

private def sbStep1Bound {p m : Nat} (Th : Fin p → Finset (Fin m)) (i0 : SbLHS Th) (K : Fin m) : Nat :=
  match i0 with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl r) => if K ∈ pairedT Th r then 1 else 0
  | Sum.inr (Sum.inr e) => if K ∈ pairedT Th e.1.1 ∩ pairedT Th e.1.2 then 1 else 0

private def sbStep2Bound {p m : Nat} (Th : Fin p → Finset (Fin m)) (i0 : SbLHS Th) (K : Fin m) : Nat :=
  match i0 with
  | Sum.inl r => if K ∉ pairedT Th r then 1 else 0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr e) => if K ∉ pairedT Th e.1.1 ∧ K ∉ pairedT Th e.1.2 then 1 else 0

theorem sbMap_contracts {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (x y : SbLHS Th → Bool) :
    l1 (sbMap Th ω q hsum hpos hbal x) (sbMap Th ω q hsum hpos hbal y) ≤
      q / 2 * distance (sbAlpha Th) x y := by
  have hqeven := q_even_of_bal (by omega) Th ω q hbal
  have hq2 : 2 * (q / 2) = q := by obtain ⟨t, rfl⟩ := hqeven; omega
  have hωle : ∀ K, ω K ≤ q := fun K =>
    hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)
  refine edges_suffice (sbMap Th ω q hsum hpos hbal) (sbAlpha Th) (q / 2) ?_ x y
  intro x i0
  set y : SbLHS Th → Bool := Function.update x i0 (!x i0)
  have hstep1_K : ∀ K : Fin m,
      (∑ w ∈ sbJ Th K, Nat.dist (eSVert (sbJ Th K) (sbEdge1 Th K x) w) (eSVert (sbJ Th K) (sbEdge1 Th K y) w)) +
        Nat.dist (eSAll (sbJ Th K) (sbEdge1 Th K x)) (eSAll (sbJ Th K) (sbEdge1 Th K y)) ≤
      sbStep1Bound Th i0 K := by
    intro K
    unfold sbStep1Bound
    rcases i0 with r0 | r0 | e0
    · have hsame : sbEdge1 Th K y = sbEdge1 Th K x := by
        funext e; unfold sbEdge1; split_ifs <;> simp [y]
      rw [hsame]; simp [Nat.dist]
    · by_cases hK : K ∈ pairedT Th r0
      · simp only [hK, ↓reduceIte]
        have he_mem : partyCol r0 ∈ sbJ Th K := by unfold sbJ partyCol; simp [r0.isLt, hK]
        have hh_mem : hubCol p ∈ sbJ Th K := by unfold sbJ hubCol; simp
        have hlt : partyCol r0 < hubCol p := r0.isLt
        let e_target : EdgeOn (sbJ Th K) := ⟨(partyCol r0, hubCol p), he_mem, hh_mem, hlt⟩
        apply eS_step_le_one (sbJ Th K) _ _ e_target
        intro e hne
        unfold sbEdge1
        split_ifs with hu hv
        · simp [y]
        · have hv_eq : e.1.2 = hubCol p := by
            have h2 := e.2.2.1; unfold sbJ at h2; simp [hv] at h2; exact Fin.ext h2
          have hu_ne : (⟨e.1.1.val, hu⟩ : Fin (2 * p)) ≠ r0 := by
            intro heq; apply hne; apply Subtype.ext; apply Prod.ext
            · exact Fin.ext (congrArg (Fin.val : Fin (2 * p) → Nat) heq)
            · exact hv_eq
          simp [y, hu_ne]
        · rfl
      · simp only [hK, ↓reduceIte]
        have hsame : sbEdge1 Th K y = sbEdge1 Th K x := by
          funext e; unfold sbEdge1
          split_ifs with hu hv
          · simp [y]
          · have hu_ne : (⟨e.1.1.val, hu⟩ : Fin (2 * p)) ≠ r0 := by
              intro heq
              have h1 := e.2.1; unfold sbJ at h1; simp [hu] at h1
              rw [heq] at h1; exact hK h1
            simp [y, hu_ne]
          · rfl
        rw [hsame]; simp [Nat.dist]
    · by_cases hK : K ∈ pairedT Th e0.1.1 ∩ pairedT Th e0.1.2
      · simp only [hK, ↓reduceIte]
        have h1 : partyCol e0.1.1 ∈ sbJ Th K := by
          unfold sbJ partyCol; simp [e0.1.1.isLt, (Finset.mem_inter.mp hK).1]
        have h2 : partyCol e0.1.2 ∈ sbJ Th K := by
          unfold sbJ partyCol; simp [e0.1.2.isLt, (Finset.mem_inter.mp hK).2]
        let e_target : EdgeOn (sbJ Th K) := ⟨(partyCol e0.1.1, partyCol e0.1.2), h1, h2, e0.2.1⟩
        apply eS_step_le_one (sbJ Th K) _ _ e_target
        intro e hne
        unfold sbEdge1
        split_ifs with hu hv
        · exact Function.update_of_ne (by
            intro hsum
            have heq := Sum.inr.inj (Sum.inr.inj hsum)
            apply hne; apply Subtype.ext
            exact Prod.ext (Fin.ext (congrArg (fun z : SbPair Th => z.1.1.val) heq))
                           (Fin.ext (congrArg (fun z : SbPair Th => z.1.2.val) heq))) _ _
        · simp [y]
        · rfl
      · simp only [hK, ↓reduceIte]
        have hsame : sbEdge1 Th K y = sbEdge1 Th K x := by
          funext e; unfold sbEdge1
          split_ifs with hu hv
          · exact Function.update_of_ne (by
              intro hsum
              have heq := Sum.inr.inj (Sum.inr.inj hsum)
              have hu1 := e.2.1; unfold sbJ at hu1; simp [hu] at hu1
              have hv1 := e.2.2.1; unfold sbJ at hv1; simp [hv] at hv1
              have hp1 : (⟨e.1.1.val, hu⟩ : Fin (2 * p)) = e0.1.1 := congrArg (fun z : SbPair Th => z.1.1) heq
              have hp2 : (⟨e.1.2.val, hv⟩ : Fin (2 * p)) = e0.1.2 := congrArg (fun z : SbPair Th => z.1.2) heq
              rw [hp1] at hu1; rw [hp2] at hv1
              exact hK (Finset.mem_inter.mpr ⟨hu1, hv1⟩)) _ _
          · simp [y]
          · rfl
        rw [hsame]; simp [Nat.dist]
  have hstep2_K : ∀ K : Fin m,
      (∑ w ∈ Finset.univ \ sbJ Th K,
          Nat.dist (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) w)
            (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) w)) +
        Nat.dist (eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x))
          (eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y)) ≤
      sbStep2Bound Th i0 K := by
    intro K
    unfold sbStep2Bound
    rcases i0 with r0 | r0 | e0
    · by_cases hK : K ∉ pairedT Th r0
      · simp only [hK]
        have h1 : partyCol r0 ∈ Finset.univ \ sbJ Th K := by unfold sbJ partyCol; simp [r0.isLt, hK]
        have h2 : Fin.last (2 * p + 1) ∈ Finset.univ \ sbJ Th K := by unfold sbJ; simp
        have hlt : partyCol r0 < Fin.last (2 * p + 1) := by simp [partyCol, Fin.lt_def]
        let e_target : EdgeOn (Finset.univ \ sbJ Th K) := ⟨(partyCol r0, Fin.last (2 * p + 1)), h1, h2, hlt⟩
        apply eS_step_le_one (Finset.univ \ sbJ Th K) _ _ e_target
        intro e hne
        unfold sbEdge2
        split_ifs with hu hv
        · simp [y]
        · have hnot_hub : hubCol p ∉ Finset.univ \ sbJ Th K := by simp [sbJ, hubCol]
          have hv_eq : e.1.2 = Fin.last (2 * p + 1) := by
            have hne_h : e.1.2 ≠ hubCol p := fun h => hnot_hub (h ▸ e.2.2.1)
            have := e.1.2.isLt; apply Fin.ext; simp [hubCol, Fin.ext_iff] at hne_h ⊢; omega
          have hu_ne : (⟨e.1.1.val, hu⟩ : Fin (2 * p)) ≠ r0 := by
            intro heq; apply hne; apply Subtype.ext; apply Prod.ext
            · exact Fin.ext (congrArg (Fin.val : Fin (2 * p) → Nat) heq)
            · exact hv_eq
          simp [y, hu_ne]
        · rfl
      · simp only [hK, ↓reduceIte]
        have hsame : sbEdge2 Th ω q hsum hpos hbal K y = sbEdge2 Th ω q hsum hpos hbal K x := by
          funext e; unfold sbEdge2
          split_ifs with hu hv
          · simp [y]
          · have hu_ne : (⟨e.1.1.val, hu⟩ : Fin (2 * p)) ≠ r0 := by
              intro heq
              have h1 := e.2.1; unfold sbJ at h1; simp [hu] at h1
              rw [heq] at h1; exact hK h1
            simp [y, hu_ne]
          · rfl
        rw [hsame]; simp [Nat.dist]
    · have hsame : sbEdge2 Th ω q hsum hpos hbal K y = sbEdge2 Th ω q hsum hpos hbal K x := by
        funext e; unfold sbEdge2; split_ifs <;> simp [y]
      rw [hsame]; simp [Nat.dist]
    · by_cases hK : K ∉ pairedT Th e0.1.1 ∧ K ∉ pairedT Th e0.1.2
      · simp only [hK]
        have h1 : partyCol e0.1.1 ∈ Finset.univ \ sbJ Th K := by
          unfold sbJ partyCol; simp [e0.1.1.isLt, hK.1]
        have h2 : partyCol e0.1.2 ∈ Finset.univ \ sbJ Th K := by
          unfold sbJ partyCol; simp [e0.1.2.isLt, hK.2]
        let e_target : EdgeOn (Finset.univ \ sbJ Th K) := ⟨(partyCol e0.1.1, partyCol e0.1.2), h1, h2, e0.2.1⟩
        apply eS_step_le_one (Finset.univ \ sbJ Th K) _ _ e_target
        intro e hne
        unfold sbEdge2
        split_ifs with hu hv
        · exact Function.update_of_ne (by
            intro hsum
            have heq := Sum.inr.inj (Sum.inr.inj hsum)
            apply hne; apply Subtype.ext
            exact Prod.ext (Fin.ext (congrArg (fun z : SbPair Th => z.1.1.val) heq))
                           (Fin.ext (congrArg (fun z : SbPair Th => z.1.2.val) heq))) _ _
        · simp [y]
        · rfl
      · simp only [hK, ↓reduceIte]
        have hsame : sbEdge2 Th ω q hsum hpos hbal K y = sbEdge2 Th ω q hsum hpos hbal K x := by
          funext e; unfold sbEdge2
          split_ifs with hu hv
          · exact Function.update_of_ne (by
              intro hsum
              have heq := Sum.inr.inj (Sum.inr.inj hsum)
              have hu1 := e.2.1; unfold sbJ at hu1; simp [hu] at hu1
              have hv1 := e.2.2.1; unfold sbJ at hv1; simp [hv] at hv1
              have hp1 : (⟨e.1.1.val, hu⟩ : Fin (2 * p)) = e0.1.1 := congrArg (fun z : SbPair Th => z.1.1) heq
              have hp2 : (⟨e.1.2.val, hv⟩ : Fin (2 * p)) = e0.1.2 := congrArg (fun z : SbPair Th => z.1.2) heq
              rw [hp1] at hu1; rw [hp2] at hv1
              exact hK ⟨hu1, hv1⟩) _ _
          · simp [y]
          · rfl
        rw [hsame]; simp [Nat.dist]
  have hl1_le : l1 (sbMap Th ω q hsum hpos hbal x) (sbMap Th ω q hsum hpos hbal y) ≤
      ∑ K : Fin m,
        ((q - ω K) * ((∑ w ∈ sbJ Th K, Nat.dist (eSVert (sbJ Th K) (sbEdge1 Th K x) w) (eSVert (sbJ Th K) (sbEdge1 Th K y) w)) +
          Nat.dist (eSAll (sbJ Th K) (sbEdge1 Th K x)) (eSAll (sbJ Th K) (sbEdge1 Th K y))) +
         ω K * ((∑ w ∈ Finset.univ \ sbJ Th K,
          Nat.dist (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) w)
            (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) w)) +
          Nat.dist (eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x))
            (eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y)))) := by
    unfold l1
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, sbMap]
    have b1 : (∑ K : Fin m, Nat.dist
        ((q - ω K) * eSAll (sbJ Th K) (sbEdge1 Th K x) +
          ω K * (1 - eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x)))
        ((q - ω K) * eSAll (sbJ Th K) (sbEdge1 Th K y) +
          ω K * (1 - eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y)))) ≤
        ∑ K : Fin m, ((q - ω K) * Nat.dist (eSAll (sbJ Th K) (sbEdge1 Th K x)) (eSAll (sbJ Th K) (sbEdge1 Th K y)) +
          ω K * Nat.dist (eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x))
            (eSAll (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y))) := by
      apply Finset.sum_le_sum; intro K _
      have hadd : ∀ a1 a2 b1 b2 : Nat, Nat.dist (a1 + b1) (a2 + b2) ≤ Nat.dist a1 a2 + Nat.dist b1 b2 := by
        intro a1 a2 b1 b2; unfold Nat.dist; omega
      refine le_trans (hadd _ _ _ _) ?_
      rw [Nat.dist_mul_left, Nat.dist_mul_left]
      rw [dist_sub_const_le 1 _ _ (eSAll_le _ _) (eSAll_le _ _)]
    have b2 : Nat.dist
        (∑ K : Fin m, ω K * ((p - 1) - eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (Fin.last (2 * p + 1))))
        (∑ K : Fin m, ω K * ((p - 1) - eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (Fin.last (2 * p + 1)))) ≤
        ∑ K : Fin m, ω K * Nat.dist
          (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (Fin.last (2 * p + 1)))
          (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (Fin.last (2 * p + 1))) := by
      refine le_trans (dist_sum_le Finset.univ _ _) (Finset.sum_le_sum fun K _ => ?_)
      rw [Nat.dist_mul_left]
      have hxle := eSVert_le (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (Fin.last (2 * p + 1))
      have hyle := eSVert_le (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (Fin.last (2 * p + 1))
      rw [sbJ_compl_card] at hxle hyle
      rw [dist_sub_const_le (p - 1) _ _ (by omega) (by omega)]
    have b3 : (∑ r : Fin (2 * p), Nat.dist
        (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (partyCol r)
         else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r))
        (∑ K : Fin m, if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K y) (partyCol r)
         else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (partyCol r))) ≤
        ∑ K : Fin m,
          ((q - ω K) * (∑ r : Fin (2 * p), if K ∈ pairedT Th r then
              Nat.dist (eSVert (sbJ Th K) (sbEdge1 Th K x) (partyCol r)) (eSVert (sbJ Th K) (sbEdge1 Th K y) (partyCol r)) else 0) +
           ω K * (∑ r : Fin (2 * p), if K ∉ pairedT Th r then
              Nat.dist (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r))
                (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (partyCol r)) else 0)) := by
      calc (∑ r : Fin (2 * p), Nat.dist _ _)
          ≤ ∑ r : Fin (2 * p), ∑ K : Fin m, Nat.dist
              (if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (partyCol r)
               else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r))
              (if K ∈ pairedT Th r then (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K y) (partyCol r)
               else ω K * eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (partyCol r)) :=
            Finset.sum_le_sum fun r _ => dist_sum_le Finset.univ _ _
        _ = ∑ K : Fin m, ∑ r : Fin (2 * p),
              ((if K ∈ pairedT Th r then (q - ω K) * Nat.dist (eSVert (sbJ Th K) (sbEdge1 Th K x) (partyCol r)) (eSVert (sbJ Th K) (sbEdge1 Th K y) (partyCol r)) else 0) +
               (if K ∉ pairedT Th r then ω K * Nat.dist (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K x) (partyCol r)) (eSVert (Finset.univ \ sbJ Th K) (sbEdge2 Th ω q hsum hpos hbal K y) (partyCol r)) else 0)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro K _
            apply Finset.sum_congr rfl; intro r _
            by_cases hK : K ∈ pairedT Th r <;> simp [hK, Nat.dist_mul_left]
        _ = _ := by
            apply Finset.sum_congr rfl; intro K _
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> (apply Finset.sum_congr rfl; intro r _; split_ifs <;> simp)
    have b4 : Nat.dist
        (∑ K : Fin m, (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K x) (hubCol p))
        (∑ K : Fin m, (q - ω K) * eSVert (sbJ Th K) (sbEdge1 Th K y) (hubCol p)) ≤
        ∑ K : Fin m, (q - ω K) * Nat.dist (eSVert (sbJ Th K) (sbEdge1 Th K x) (hubCol p))
          (eSVert (sbJ Th K) (sbEdge1 Th K y) (hubCol p)) := by
      refine le_trans (dist_sum_le Finset.univ _ _) (Finset.sum_le_sum fun K _ => ?_)
      rw [Nat.dist_mul_left]
    have hsplit_J : ∀ K : Fin m, ∀ f : Fin ((2 * p + 1) + 1) → Nat,
        (∑ w ∈ sbJ Th K, f w) =
          (∑ r : Fin (2 * p), if K ∈ pairedT Th r then f (partyCol r) else 0) + f (hubCol p) := by
      intro K f
      have heq : (∑ w : Fin ((2 * p + 1) + 1), if w ∈ sbJ Th K then f w else 0) =
          (∑ r : Fin (2 * p), if K ∈ pairedT Th r then f (partyCol r) else 0) + f (hubCol p) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hO : Fin.last (2 * p + 1) ∉ sbJ Th K := by unfold sbJ; simp
        have hh_eq : (Fin.last (2 * p)).castSucc = hubCol p := Fin.ext (by simp [hubCol])
        have hh : hubCol p ∈ sbJ Th K := by unfold sbJ hubCol; simp
        simp only [hO, hh_eq, hh, ↓reduceIte, Nat.add_zero]
        congr 1; apply Finset.sum_congr rfl; intro r _
        have hr : r.castSucc.castSucc = partyCol r := Fin.ext rfl
        have hmem : partyCol r ∈ sbJ Th K ↔ K ∈ pairedT Th r := by unfold sbJ partyCol; simp [r.isLt]
        simp only [hr, hmem]
      have hfl : (∑ w ∈ sbJ Th K, f w) = ∑ w : Fin ((2 * p + 1) + 1), if w ∈ sbJ Th K then f w else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext w; simp
      rw [hfl]; exact heq
    have hsplit_Jc : ∀ K : Fin m, ∀ f : Fin ((2 * p + 1) + 1) → Nat,
        (∑ w ∈ Finset.univ \ sbJ Th K, f w) =
          (∑ r : Fin (2 * p), if K ∉ pairedT Th r then f (partyCol r) else 0) + f (Fin.last (2 * p + 1)) := by
      intro K f
      have heq : (∑ w : Fin ((2 * p + 1) + 1), if w ∈ Finset.univ \ sbJ Th K then f w else 0) =
          (∑ r : Fin (2 * p), if K ∉ pairedT Th r then f (partyCol r) else 0) + f (Fin.last (2 * p + 1)) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hO : Fin.last (2 * p + 1) ∈ Finset.univ \ sbJ Th K := by unfold sbJ; simp
        have hh : (Fin.last (2 * p)).castSucc ∉ Finset.univ \ sbJ Th K := by unfold sbJ; simp
        simp only [hO, hh, ↓reduceIte, Nat.add_zero]
        congr 1; apply Finset.sum_congr rfl; intro r _
        have hr : r.castSucc.castSucc = partyCol r := Fin.ext rfl
        have hmem : partyCol r ∈ Finset.univ \ sbJ Th K ↔ K ∉ pairedT Th r := by unfold sbJ partyCol; simp [r.isLt]
        simp only [hr, hmem]
      have hfl : (∑ w ∈ Finset.univ \ sbJ Th K, f w) =
          ∑ w : Fin ((2 * p + 1) + 1), if w ∈ Finset.univ \ sbJ Th K then f w else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext w; simp
      rw [hfl]; exact heq
    have hcomb := Nat.add_le_add b1 (Nat.add_le_add b2 (Nat.add_le_add b3 b4))
    refine le_trans hcomb ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro K _
    rw [hsplit_J K, hsplit_Jc K]
    ring_nf; exact le_refl _
  have hstep_sum : l1 (sbMap Th ω q hsum hpos hbal x) (sbMap Th ω q hsum hpos hbal y) ≤
      ∑ K : Fin m, ((q - ω K) * sbStep1Bound Th i0 K + ω K * sbStep2Bound Th i0 K) :=
    le_trans hl1_le (Finset.sum_le_sum fun K _ =>
      Nat.add_le_add (Nat.mul_le_mul_left _ (hstep1_K K)) (Nat.mul_le_mul_left _ (hstep2_K K)))
  refine le_trans hstep_sum ?_
  rcases i0 with r0 | r0 | e0
  · dsimp only [sbAlpha, sbStep1Bound, sbStep2Bound]
    have hbr := pairedT_bal Th ω q hsum hbal r0
    have hs := Finset.sum_sdiff (Finset.subset_univ (pairedT Th r0)) (f := ω)
    rw [hsum] at hs
    have hsum_out : (∑ K : Fin m, (0 + ω K * (if K ∉ pairedT Th r0 then 1 else 0))) =
        ∑ K ∈ Finset.univ \ pairedT Th r0, ω K := by
      simp only [Nat.zero_add, mul_ite, Nat.mul_one, Nat.mul_zero]
      rw [← Finset.sum_filter]
      congr 1; ext K; simp
    simp only [Nat.mul_zero]
    rw [hsum_out]; omega
  · dsimp only [sbAlpha, sbStep1Bound, sbStep2Bound]
    have hbr := pairedT_bal Th ω q hsum hbal r0
    have hsum_in : (∑ K : Fin m, ((q - ω K) * (if K ∈ pairedT Th r0 then 1 else 0) + 0)) =
        ∑ K ∈ pairedT Th r0, (q - ω K) := by
      simp only [Nat.add_zero, mul_ite, Nat.mul_one, Nat.mul_zero]
      rw [← Finset.sum_filter]
      congr 1; ext K; simp
    simp only [Nat.mul_zero]
    rw [hsum_in]
    have hs1 : (∑ K ∈ pairedT Th r0, (q - ω K)) + (∑ K ∈ pairedT Th r0, ω K) = q * (pairedT Th r0).card := by
      rw [← Finset.sum_add_distrib]
      have : ∑ K ∈ pairedT Th r0, ((q - ω K) + ω K) = ∑ _K ∈ pairedT Th r0, q :=
        Finset.sum_congr rfl fun K _ => by have := hωle K; omega
      rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hne0 : 0 < (pairedT Th r0).card := by
      by_contra h0; have hc0 : pairedT Th r0 = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hc0, Finset.sum_empty] at hbr
      have hK0 := hpos ⟨0, by omega⟩
      have hle := Finset.single_le_sum (f := ω) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
      omega
    have hmul : q / 2 * (2 * (pairedT Th r0).card - 1) + q / 2 = q * (pairedT Th r0).card := by
      have hsub : 2 * (pairedT Th r0).card = (2 * (pairedT Th r0).card - 1) + 1 := by omega
      calc q / 2 * (2 * (pairedT Th r0).card - 1) + q / 2
          = q / 2 * ((2 * (pairedT Th r0).card - 1) + 1) := by ring
        _ = q / 2 * (2 * (pairedT Th r0).card) := by rw [← hsub]
        _ = (2 * (q / 2)) * (pairedT Th r0).card := by ring
        _ = q * (pairedT Th r0).card := by rw [hq2]
    omega
  · dsimp only [sbAlpha, sbStep1Bound, sbStep2Bound]
    have hb1 := pairedT_bal Th ω q hsum hbal e0.1.1
    have hb2 := pairedT_bal Th ω q hsum hbal e0.1.2
    have hpt : ∀ K : Fin m,
        ((q - ω K) * (if K ∈ pairedT Th e0.1.1 ∩ pairedT Th e0.1.2 then 1 else 0) +
          ω K * (if K ∉ pairedT Th e0.1.1 ∧ K ∉ pairedT Th e0.1.2 then 1 else 0)) +
        ((if K ∈ pairedT Th e0.1.1 then ω K else 0) +
         (if K ∈ pairedT Th e0.1.2 then ω K else 0)) =
        (if K ∈ pairedT Th e0.1.1 ∩ pairedT Th e0.1.2 then q else 0) + ω K := by
      intro K
      have hK := hωle K
      by_cases h1 : K ∈ pairedT Th e0.1.1 <;> by_cases h2 : K ∈ pairedT Th e0.1.2 <;>
        simp [h1, h2]
      omega
    have hsum_all : (∑ K : Fin m,
          ((q - ω K) * (if K ∈ pairedT Th e0.1.1 ∩ pairedT Th e0.1.2 then 1 else 0) +
            ω K * (if K ∉ pairedT Th e0.1.1 ∧ K ∉ pairedT Th e0.1.2 then 1 else 0))) +
        ((∑ K ∈ pairedT Th e0.1.1, ω K) + (∑ K ∈ pairedT Th e0.1.2, ω K)) =
        q * (pairedT Th e0.1.1 ∩ pairedT Th e0.1.2).card + q := by
      have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun K _ => hpt K
      conv_lhs at hs => rw [Finset.sum_add_distrib]; arg 2; rw [Finset.sum_add_distrib]
      conv_rhs at hs => rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hsum] at hs
      linarith
    have hmul : q / 2 * (2 * (pairedT Th e0.1.1 ∩ pairedT Th e0.1.2).card) =
        q * (pairedT Th e0.1.1 ∩ pairedT Th e0.1.2).card := by
      calc q / 2 * (2 * (pairedT Th e0.1.1 ∩ pairedT Th e0.1.2).card)
          = (2 * (q / 2)) * (pairedT Th e0.1.1 ∩ pairedT Th e0.1.2).card := by ring
        _ = q * (pairedT Th e0.1.1 ∩ pairedT Th e0.1.2).card := by rw [hq2]
    omega

/-- **Scale-`(q / 2)` Full-Cube Integer Contraction Certificate for `Q̂(T, ω) = C(2 Q(T, ω))`.** -/
def sb_upper_bound_full_cube {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q) :
    Cert (sbL Th) (sbR Th) (sbAlpha Th) (sbBeta Th) (fun _ => True) (q / 2) where
  value := sbMap Th ω q hsum hpos hbal
  pin_mem _ := trivial
  bound x _ j := sbMap_bound hp hm Th ω q hsum hpos hbal x j
  boundary c j := sbMap_boundary hp hm Th ω q hsum hpos hbal c j
  contracts x _ y _ := sbMap_contracts hp hm Th ω q hsum hpos hbal x y

/-- **Flagship Full-Cube Spectrum Theorem for `Q̂(T, ω) = C(2 Q(T, ω))`:**
For ANY paired coin-weighing star with `p ≥ 2`, `m ≥ 2`, and primitive positive balance vector `ω`
summing to `q`, the exact full-cube contraction spectrum of the connected, non-padded superbalanced
inequality `Q̂(T, ω)` is identically `(q / 2) ℕ`. -/
theorem sb_full_spectrum {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin p, 2 * (∑ K ∈ Th r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K)
    (k : Nat) :
    Nonempty (Cert (sbL Th) (sbR Th) (sbAlpha Th) (sbBeta Th) (fun _ => True) k) ↔
      (q / 2) ∣ k := by
  constructor
  · rintro ⟨C⟩
    exact sb_lower_bound hp hm Th ω q hsum hcoprime hbal huniq trivial C
  · rintro ⟨t, rfl⟩
    have C := (sb_upper_bound_full_cube hp hm Th ω q hsum hpos hbal).scale t
    exact ⟨Nat.mul_comm t (q / 2) ▸ C⟩

/-- **Realizable-Domain Spectrum Theorem for `Q̂(T, ω)`:**
Both full-cube and realizable-domain spectra coincide identically at `(q / 2) ℕ`! -/
theorem sb_realizable_spectrum {p m : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin p, 2 * (∑ K ∈ Th r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K)
    (k : Nat) :
    Nonempty (Cert (sbL Th) (sbR Th) (sbAlpha Th) (sbBeta Th) (realizable (sbL Th)) k) ↔
      (q / 2) ∣ k := by
  constructor
  · rintro ⟨C⟩
    exact sb_lower_bound hp hm Th ω q hsum hcoprime hbal huniq (sb_zPrime_realizable hp Th) C
  · intro hdvd
    obtain ⟨C⟩ := (sb_full_spectrum hp hm Th ω q hsum hpos hcoprime hbal huniq k).mpr hdvd
    exact ⟨{
      value := C.value
      pin_mem := fun c => pin_mem_realizable (sbL Th) c
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩

/-- **Universal RT-Graph Validity of `Q̂(T, ω)` on all holographic RT graphs.** -/
theorem sb_valid {p m t b : Nat} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (Th : Fin p → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q) (hpos : ∀ K, 0 < ω K)
    (hbal : ∀ r : Fin p, 2 * (∑ K ∈ Th r, ω K) = q)
    (g : RTGraph ((2 * p + 1) + 1) t b) :
    ∑ j : SbRHS p m, (sbBeta Th j : NNReal) * g.entropy (sbR Th j) ≤
      ∑ i : SbLHS Th, (sbAlpha Th i : NNReal) * g.entropy (sbL Th i) := by
  have hqeven := q_even_of_bal (by omega) Th ω q hbal
  have hq2 : 2 * (q / 2) = q := by obtain ⟨s, rfl⟩ := hqeven; omega
  have hq_pos : 0 < q / 2 := by
    have h0 := hpos ⟨0, by omega⟩
    have h1 := hpos ⟨1, by omega⟩
    have hle : ω ⟨0, by omega⟩ + ω ⟨1, by omega⟩ ≤ q := by
      rw [← hsum]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hpair : ∑ K ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)), ω K ≤ ∑ K : Fin m, ω K :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne] at hpair
    omega
  exact (sb_upper_bound_full_cube hp hm Th ω q hsum hpos hbal).sound hq_pos g (full_covered g (sbL Th))

end SuperbalancedCoinWeighing

/-! ## Section 3 · Concrete Arbitrary-`N` Exponential & Superexponential Superbalanced Families -/

section ConcreteSuperbalancedFamilies

/-- **Connected Non-Padded Exponential Superbalanced Family `D̂_j = C(2 D_j)` on `N_j = 4j + 7` parties:**
Exact full-cube spectrum equals `2^(j + 1) ℕ` (`kmin(D̂_j) = 2^((N_j - 3) / 4)`), for ALL `j, k : Nat`! -/
private theorem djOmega_coprime_local (j : Nat) :
    ∃ u : Fin (2 * j + 4) → Int, ∑ K : Fin (2 * j + 4), u K * (djOmega j K : Int) = 1 :=
  ⟨fun K => if K = (0 : Fin (2 * j + 4)) then 1 else 0, by
    rw [Finset.sum_eq_single (0 : Fin (2 * j + 4))]
    · have h0 : djOmega j (0 : Fin (2 * j + 4)) = 1 := djOmega_zero j
      simp [h0]
    · intro K _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private theorem djT_uniq_prop (j : Nat) (y : Fin (2 * j + 4) → Nat)
    (hy : ∀ r : Fin (2 * j + 3), 2 * (∑ K ∈ djT j r, y K) = ∑ K : Fin (2 * j + 4), y K)
    (K : Fin (2 * j + 4)) :
    2 ^ (j + 2) * y K = (∑ J : Fin (2 * j + 4), y J) * djOmega j K := by
  have h := djT_unique_balance j y hy
  have hsum : (∑ J : Fin (2 * j + 4), y J) = y ⟨0, by omega⟩ * 2 ^ (j + 2) := by
    calc (∑ J : Fin (2 * j + 4), y J)
        = ∑ J : Fin (2 * j + 4), y ⟨0, by omega⟩ * djOmega j J := Finset.sum_congr rfl fun J _ => h J
      _ = y ⟨0, by omega⟩ * ∑ J : Fin (2 * j + 4), djOmega j J := (Finset.mul_sum ..).symm
      _ = y ⟨0, by omega⟩ * 2 ^ (j + 2) := by rw [djOmega_sum]
  rw [h K, hsum]; ring

theorem djHat_full_spectrum (j k : Nat) :
    Nonempty (Cert (sbL (djT j)) (sbR (djT j)) (sbAlpha (djT j)) (sbBeta (djT j))
      (fun _ => True) k) ↔ 2 ^ (j + 1) ∣ k := by
  have hq : 2 ^ (j + 2) / 2 = 2 ^ (j + 1) := by
    rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)
  rw [← hq]
  exact sb_full_spectrum (by omega) (by omega) (djT j) (djOmega j) (2 ^ (j + 2))
    (djOmega_sum j) (djOmega_pos j) (djOmega_coprime_local j) (djT_balanced j) (djT_uniq_prop j) k

theorem djHat_realizable_spectrum (j k : Nat) :
    Nonempty (Cert (sbL (djT j)) (sbR (djT j)) (sbAlpha (djT j)) (sbBeta (djT j))
      (realizable (sbL (djT j))) k) ↔ 2 ^ (j + 1) ∣ k := by
  have hq : 2 ^ (j + 2) / 2 = 2 ^ (j + 1) := by
    rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)
  rw [← hq]
  exact sb_realizable_spectrum (by omega) (by omega) (djT j) (djOmega j) (2 ^ (j + 2))
    (djOmega_sum j) (djOmega_pos j) (djOmega_coprime_local j) (djT_balanced j) (djT_uniq_prop j) k

theorem djHat_superbalanced (j : Nat) (u v : Fin ((2 * (2 * j + 3) + 1) + 1)) (huv : u ≠ v) :
    (∑ i : SbLHS (djT j), sbAlpha (djT j) i * bellInd u v (sbL (djT j) i)) =
      ∑ r : SbRHS (2 * j + 3) (2 * j + 4), sbBeta (djT j) r * bellInd u v (sbR (djT j) r) :=
  sb_superbalanced (by omega) (by omega) (djT j)
    (pairedT_nonempty_of_bal (djT j) (djOmega j) (2 ^ (j + 2))
      (djOmega_sum j) (djOmega_coprime_local j) (djT_balanced j)) u v huv

theorem djHat_valid (j t b : Nat) (g : RTGraph ((2 * (2 * j + 3) + 1) + 1) t b) :
    ∑ r : SbRHS (2 * j + 3) (2 * j + 4), (sbBeta (djT j) r : NNReal) * g.entropy (sbR (djT j) r) ≤
      ∑ i : SbLHS (djT j), (sbAlpha (djT j) i : NNReal) * g.entropy (sbL (djT j) i) :=
  sb_valid (by omega) (by omega) (djT j) (djOmega j) (2 ^ (j + 2))
    (djOmega_sum j) (djOmega_pos j) (djT_balanced j) g

/-- **Superbalanced Weighing-Matrix Bridge (Alon–Vũ Superexponential Full-Cube Scaling):**
Given ANY `n × m` (`n ≥ 2`, `m ≥ 2`) `±1` matrix `B` whose signed integer kernel contains a
primitive all-nonzero vector `w` spanning the `ℕ`-balance space of `matrixToWeighings B w`,
the superbalanced `(2n + 1)`-party inequality `Q̂(B, w) = C(2 Q(B, w))`:
1. is strictly superbalanced (all `C(2n + 2, 2)` Bell values vanish identically),
2. has strictly positive LHS weights with co-singleton coefficient `1` (primitive, connected, non-padded),
3. has exact full-cube spectrum `(q / 2) ℕ` where `q = ∑ K, |w K|` is even,
4. has exact realizable-domain spectrum `(q / 2) ℕ`, and
5. satisfies `∀ K, |w K| ≤ 2 * (q / 2)` for every odd `N = 2n + 1 ≥ 5` (which, combined with the
   external Alon–Vũ [1997] matrix family as `n → ∞`, yields asymptotic superexponential
   `kmin ≥ N^((1/4 - o(1))N)` full-cube superbalanced scaling). -/
theorem weighing_matrix_superbalanced_spectrum {n m : Nat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (B : Fin n → Fin m → Bool) (w : Fin m → Int)
    (hw_nz : ∀ K, w K ≠ 0)
    (hw_ker : ∀ i : Fin n,
      (∑ K : Fin m, (if B i K then (-1 : Int) else 1) * w K) = 0)
    (hw_coprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * ((w K).natAbs : Int) = 1)
    (hw_uniq : ∀ y : Fin m → Nat,
      (∀ i : Fin n, 2 * (∑ K ∈ matrixToWeighings B w i, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, (∑ J : Fin m, (w J).natAbs) * y K = (∑ J : Fin m, y J) * (w K).natAbs) :
    let T := matrixToWeighings B w
    let q := ∑ K : Fin m, (w K).natAbs
    (∀ u v : Fin ((2 * n + 1) + 1), u ≠ v →
      (∑ i : SbLHS T, sbAlpha T i * bellInd u v (sbL T i)) =
        ∑ r : SbRHS n m, sbBeta T r * bellInd u v (sbR T r)) ∧
    (∀ k : Nat,
      Nonempty (Cert (sbL T) (sbR T) (sbAlpha T) (sbBeta T) (fun _ => True) k) ↔
        (q / 2) ∣ k) ∧
    (∀ k : Nat,
      Nonempty (Cert (sbL T) (sbR T) (sbAlpha T) (sbBeta T) (realizable (sbL T)) k) ↔
        (q / 2) ∣ k) ∧
    (2 * (q / 2) = q ∧ ∀ K : Fin m, (w K).natAbs ≤ q) := by
  intro T q
  let ω : Fin m → Nat := fun K => (w K).natAbs
  have hpos : ∀ K, 0 < ω K := fun K => Int.natAbs_pos.mpr (hw_nz K)
  have hbal : ∀ i : Fin n, 2 * (∑ K ∈ T i, ω K) = q := by
    intro i
    have hker := hw_ker i
    have hterm : ∀ K : Fin m,
        (if B i K then (-1 : Int) else 1) * w K =
          if K ∈ T i then -((ω K : Int)) else (ω K : Int) := by
      intro K
      have hmem : (K ∈ T i) ↔ (xor (B i K) (decide (w K < 0)) = true) := by
        simp [T, matrixToWeighings]
      by_cases hneg : w K < 0
      · have habs : (ω K : Int) = -w K := by dsimp [ω]; omega
        cases hB : B i K
        · have ht : K ∈ T i := hmem.mpr (by simp [hB, hneg]); simp [ht, habs]
        · have hf : K ∉ T i := fun h => by have := hmem.mp h; simp [hB, hneg] at this
          simp [hf, habs]
      · have habs : (ω K : Int) = w K := by dsimp [ω]; omega
        cases hB : B i K
        · have hf : K ∉ T i := fun h => by have := hmem.mp h; simp [hB, hneg] at this
          simp [hf, habs]
        · have ht : K ∈ T i := hmem.mpr (by simp [hB, hneg]); simp [ht, habs]
    have hsum_int : (∑ K : Fin m, if K ∈ T i then (ω K : Int) else 0) =
        (∑ K : Fin m, if K ∉ T i then (ω K : Int) else 0) := by
      have hsub : (∑ K : Fin m, if K ∉ T i then (ω K : Int) else 0) -
          (∑ K : Fin m, if K ∈ T i then (ω K : Int) else 0) = 0 := by
        rw [← Finset.sum_sub_distrib]
        calc (∑ K : Fin m, ((if K ∉ T i then (ω K : Int) else 0) - (if K ∈ T i then (ω K : Int) else 0)))
            = ∑ K : Fin m, (if K ∈ T i then -(ω K : Int) else (ω K : Int)) := by
                apply Finset.sum_congr rfl; intro K _; by_cases hK : K ∈ T i <;> simp [hK]
          _ = ∑ K : Fin m, (if B i K then (-1 : Int) else 1) * w K :=
                Finset.sum_congr rfl fun K _ => (hterm K).symm
          _ = 0 := hker
      omega
    have hsum_nat : (∑ K : Fin m, if K ∈ T i then ω K else 0) =
        (∑ K : Fin m, if K ∉ T i then ω K else 0) :=
      Int.ofNat.inj (by simpa [Nat.cast_sum, apply_ite Nat.cast] using hsum_int)
    have hsplit : (∑ K : Fin m, if K ∈ T i then ω K else 0) +
        (∑ K : Fin m, if K ∉ T i then ω K else 0) = q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro K _; by_cases hK : K ∈ T i <;> simp [hK, ω]
    have hS : (∑ K ∈ T i, ω K) = ∑ K : Fin m, if K ∈ T i then ω K else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    omega
  have hne := pairedT_nonempty_of_bal T ω q rfl hw_coprime hbal
  have hqeven := q_even_of_bal (by omega) T ω q hbal
  have hq2 : 2 * (q / 2) = q := by obtain ⟨s, hs⟩ := hqeven; omega
  refine ⟨sb_superbalanced hn hm T hne,
    sb_full_spectrum hn hm T ω q rfl hpos hw_coprime hbal hw_uniq,
    sb_realizable_spectrum hn hm T ω q rfl hpos hw_coprime hbal hw_uniq,
    hq2, fun K => Finset.single_le_sum (f := fun J => (w J).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)⟩

/-- Universal RT-graph validity of the superbalanced weighing-matrix inequality `Q̂(B, w)`. -/
theorem weighing_matrix_superbalanced_valid {n m t b : Nat} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (B : Fin n → Fin m → Bool) (w : Fin m → Int)
    (hw_nz : ∀ K, w K ≠ 0)
    (hw_ker : ∀ i : Fin n,
      (∑ K : Fin m, (if B i K then (-1 : Int) else 1) * w K) = 0)
    (hw_coprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * ((w K).natAbs : Int) = 1)
    (hw_uniq : ∀ y : Fin m → Nat,
      (∀ i : Fin n, 2 * (∑ K ∈ matrixToWeighings B w i, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, (∑ J : Fin m, (w J).natAbs) * y K = (∑ J : Fin m, y J) * (w K).natAbs)
    (g : RTGraph ((2 * n + 1) + 1) t b) :
    ∑ r : SbRHS n m, (sbBeta (matrixToWeighings B w) r : NNReal) *
        g.entropy (sbR (matrixToWeighings B w) r) ≤
      ∑ i : SbLHS (matrixToWeighings B w), (sbAlpha (matrixToWeighings B w) i : NNReal) *
        g.entropy (sbL (matrixToWeighings B w) i) := by
  have hspec := weighing_matrix_superbalanced_spectrum hn hm B w hw_nz hw_ker hw_coprime hw_uniq
  let q := ∑ K : Fin m, (w K).natAbs
  have hq_pos : 0 < q / 2 := by
    have h0 : 0 < (w ⟨0, by omega⟩).natAbs := Int.natAbs_pos.mpr (hw_nz ⟨0, by omega⟩)
    have h1 : 0 < (w ⟨1, by omega⟩).natAbs := Int.natAbs_pos.mpr (hw_nz ⟨1, by omega⟩)
    have hle : (w ⟨0, by omega⟩).natAbs + (w ⟨1, by omega⟩).natAbs ≤ q := by
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hpair : ∑ K ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)), (w K).natAbs ≤
          ∑ K : Fin m, (w K).natAbs :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      rwa [Finset.sum_pair hne] at hpair
    have hq2 := hspec.2.2.2.1
    omega
  obtain ⟨C⟩ := (hspec.2.1 (q / 2)).mpr (dvd_refl _)
  exact C.sound hq_pos g (full_covered g _)

end ConcreteSuperbalancedFamilies

end Emergence.SuperbalancedScaling
