module

public import Emergence.Consolidation01Closures

/-!
# Phase LIII — Global Compatibility, Local-to-Global Obstructions & Realized Non-Principal Spectra

This module formalizes the core mathematical theorems of Project Emergence Phase LIII:
1. `universal_eq_transfers_to_active_dir` & `universal_le_active_transfers_to_active_dir`:
   Soundness of substituting any universally rationally fixed linear equality (such as all
   3,013,309 C3 L2+ fixed coordinates) and any active-on-R universal linear inequality into
   the integral active-direction system D_R(h) via translation `n • R + z ∈ C`.
2. `tree_gluing_three_regions` & `cyclic_three_region_pairwise_compatible_globally_empty`:
   Exact running-intersection tree gluing theorem contrasted with an explicit cyclic 3-region
   binary parity system where every pair is compatible yet the 3-way intersection is empty.
3. `depth_L_chain_no_uniform_local_bound`:
   Infinite family (quantified over all `L ≥ 2`) of discrete contraction chains where every
   proper (L-1)-edge deletion is feasible at scale `k = 1`, yet the full chain is infeasible
   at scale `k = 1` and feasible at scale `k = 2` (refuting any uniform local checking bound).
4. `realized_4_5_contraction_spectrum` & `realized_4_5_gaps_and_tail`:
   Exact characterization of an explicit unrestricted (zero-symmetry) finite contraction
   instance in `m = 10` coordinates whose exact feasible integer scale spectrum is the
   non-principal additive semigroup `⟨4, 5⟩` (`q = 1`, `k_min = 4`, gaps `{1,2,3,6,7,11}`,
   complete tail `k ≥ 12`).
5. `matched_pair_claw4_vs_tet4_separation`:
   Exact separation of the minimal matched pair (`n = 6, m = 4`, identical pin weights and
   identical equilateral pairwise L1 metric `= 2`) into `k_min = 1` vs `k_min = 2`.
-/

@[expose] public section

namespace Emergence.Phase53GlobalCompatibility

/-! ## 1. Universal Linear Equality & Active-Inequality Transfer to Active Directions -/

/-- If a linear functional `L` and linear scale functional `h` satisfy `D * L(x) = c * h(x)`
for every point `x` in a cone `C`, and `R ∈ C` with `n • R + z ∈ C` (direction repair),
then `z` inherits the exact universal equality `D * L(z) = c * h(z)`. -/
theorem universal_eq_transfers_to_active_dir
    {E : Type*} [AddCommGroup E]
    (C : Set E) (L h : E →+ ℤ) (D c : ℤ)
    (hUniv : ∀ x ∈ C, D * L x = c * h x)
    (R z : E) (hR : R ∈ C) (n : ℕ) (hRep : n • R + z ∈ C) :
    D * L z = c * h z := by
  have h1 := hUniv R hR
  have h2 := hUniv (n • R + z) hRep
  simp only [map_add, map_nsmul, nsmul_eq_mul] at h2
  have hmul : D * (↑n * L R) = c * (↑n * h R) := by
    calc D * (↑n * L R) = ↑n * (D * L R) := by ring
      _ = ↑n * (c * h R) := by rw [h1]
      _ = c * (↑n * h R) := by ring
  linarith

/-- If `D * L(x) ≤ c * h(x)` holds universally on `C`, and is active (tight) on `R ∈ C`
(`D * L(R) = c * h(R)`), then every repaired direction `z` (`n • R + z ∈ C`) satisfies
`D * L(z) ≤ c * h(z)`. -/
theorem universal_le_active_transfers_to_active_dir
    {E : Type*} [AddCommGroup E]
    (C : Set E) (L h : E →+ ℤ) (D c : ℤ)
    (hUniv : ∀ x ∈ C, D * L x ≤ c * h x)
    (R z : E) (hTight : D * L R = c * h R) (n : ℕ) (hRep : n • R + z ∈ C) :
    D * L z ≤ c * h z := by
  have h2 := hUniv (n • R + z) hRep
  simp only [map_add, map_nsmul, nsmul_eq_mul] at h2
  have hmul : D * (↑n * L R) = c * (↑n * h R) := by
    calc D * (↑n * L R) = ↑n * (D * L R) := by ring
      _ = ↑n * (c * h R) := by rw [hTight]
      _ = c * (↑n * h R) := by ring
  linarith

/-! ## 2. Running-Intersection Tree Gluing vs Cyclic 3-Region Counterexample -/

/-- Exact 3-region running-intersection tree gluing theorem:
If `R1, R2, R3 : Set V` satisfy the running-intersection property `R1 ∩ R3 ⊆ R2`, and we have
local solutions `f1, f2, f3 : V → A` that agree on the two tree separators `R1 ∩ R2` and
`R2 ∩ R3`, then there exists a single global assignment `g : V → A` agreeing simultaneously
with `f1` on `R1`, `f2` on `R2`, and `f3` on `R3`. -/
theorem tree_gluing_three_regions
    {V A : Type*} [DecidableEq V]
    (R1 R2 R3 : Set V)
    [DecidablePred (· ∈ R1)] [DecidablePred (· ∈ R2)]
    (hRIP : ∀ v, v ∈ R1 → v ∈ R3 → v ∈ R2)
    (f1 f2 f3 : V → A)
    (h12 : ∀ v, v ∈ R1 → v ∈ R2 → f1 v = f2 v)
    (h23 : ∀ v, v ∈ R2 → v ∈ R3 → f2 v = f3 v) :
    ∃ g : V → A,
      (∀ v ∈ R1, g v = f1 v) ∧
      (∀ v ∈ R2, g v = f2 v) ∧
      (∀ v ∈ R3, g v = f3 v) := by
  refine ⟨fun v => if v ∈ R2 then f2 v else if v ∈ R1 then f1 v else f3 v, ?_, ?_, ?_⟩
  · intro v hv1
    by_cases hv2 : v ∈ R2
    · simp only [hv2, ↓reduceIte]; exact (h12 v hv1 hv2).symm
    · simp only [hv2, hv1, ↓reduceIte]
  · intro v hv2
    simp only [hv2, ↓reduceIte]
  · intro v hv3
    by_cases hv2 : v ∈ R2
    · simp only [hv2, ↓reduceIte]; exact h23 v hv2 hv3
    · have hv1 : v ∉ R1 := fun h1 => hv2 (hRIP v h1 hv3)
      simp only [hv2, hv1, ↓reduceIte]

/-- Cyclic 3-region counterexample: every pair of regional constraints on `(Fin 3 → Bool)`
is simultaneously satisfiable, yet the 3-way global intersection is empty. -/
theorem cyclic_three_region_pairwise_compatible_globally_empty :
    let C01 : (Fin 3 → Bool) → Prop := fun x => x 0 = x 1
    let C12 : (Fin 3 → Bool) → Prop := fun x => x 1 = x 2
    let C20 : (Fin 3 → Bool) → Prop := fun x => x 2 ≠ x 0
    (∃ x, C01 x ∧ C12 x) ∧
    (∃ x, C12 x ∧ C20 x) ∧
    (∃ x, C20 x ∧ C01 x) ∧
    (¬ ∃ x, C01 x ∧ C12 x ∧ C20 x) := by
  refine ⟨⟨fun _ => false, rfl, rfl⟩,
          ⟨fun i => if i = 0 then true else false, rfl, by decide⟩,
          ⟨fun i => if i = 2 then true else false, by decide, rfl⟩, ?_⟩
  rintro ⟨x, h01, h12, h20⟩
  exact h20 (h12.symm.trans h01.symm)

/-! ## 3. Infinite Depth-L Local-to-Global Obstruction Family (Arbitrary L ≥ 2) -/

/-- Exact L1 distance between two integer coordinate vectors on `Fin m`. -/
def l1Dist {m : ℕ} (x y : Fin m → ℤ) : ℤ :=
  ∑ j : Fin m, |x j - y j|

/-- Tail vector for vertex `i` in the depth-`L` chain (length `L`, `i` ones followed by `L - i` zeros). -/
def chainTail (L i : ℕ) (t : Fin L) : ℤ :=
  if t.1 < i then 1 else 0

/-- Full coordinate vector `Fin (2 + L) → ℤ` splitting into 2 parity coordinates + `L` tail coordinates. -/
def makeVec {L : ℕ} (a b : ℤ) (tail : Fin L → ℤ) : Fin (2 + L) → ℤ :=
  fun j =>
    if h0 : j.1 = 0 then a
    else if h1 : j.1 = 1 then b
    else tail ⟨j.1 - 2, by omega⟩

/-- Sum over `Fin (2 + L)` splits cleanly via `Fin.sum_univ_add` into coords `0, 1` plus the `L` tail coords. -/
lemma sum_fin_two_add {L : ℕ} (g : Fin (2 + L) → ℤ) :
    (∑ j : Fin (2 + L), g j) = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ +
      ∑ t : Fin L, g ⟨2 + t.1, by omega⟩ := by
  rw [Fin.sum_univ_add (a := 2) (b := L), Fin.sum_univ_two]
  rfl

lemma makeVec_zero {L : ℕ} (a b : ℤ) (tail : Fin L → ℤ) :
    makeVec a b tail ⟨0, by omega⟩ = a := by
  simp [makeVec]

lemma makeVec_one {L : ℕ} (a b : ℤ) (tail : Fin L → ℤ) :
    makeVec a b tail ⟨1, by omega⟩ = b := by
  simp [makeVec]

lemma makeVec_tail {L : ℕ} (a b : ℤ) (tail : Fin L → ℤ) (t : Fin L) :
    makeVec a b tail ⟨2 + t.1, by omega⟩ = tail t := by
  have h1 : 2 + t.1 ≠ 1 := by omega
  simp [makeVec, h1]

lemma l1Dist_makeVec {L : ℕ} (a1 b1 a2 b2 : ℤ) (t1 t2 : Fin L → ℤ) :
    l1Dist (makeVec a1 b1 t1) (makeVec a2 b2 t2) =
      |a1 - a2| + |b1 - b2| + ∑ t : Fin L, |t1 t - t2 t| := by
  unfold l1Dist
  rw [sum_fin_two_add]
  simp only [makeVec_zero, makeVec_one, makeVec_tail]

lemma l1Dist_vec_makeVec {L : ℕ} (v : Fin (2 + L) → ℤ) (a b : ℤ) (tail : Fin L → ℤ) :
    l1Dist v (makeVec a b tail) =
      |v ⟨0, by omega⟩ - a| + |v ⟨1, by omega⟩ - b| +
        ∑ t : Fin L, |v ⟨2 + t.1, by omega⟩ - tail t| := by
  unfold l1Dist
  rw [sum_fin_two_add]
  simp only [makeVec_zero, makeVec_one, makeVec_tail]

/-- Scale-`k` local pin constraints at vertex `i ∈ {0, ..., L}` of the depth-`L` chain. -/
def chainLocalPins (L : ℕ) (k : ℤ) (i : Fin (L + 1)) (v : Fin (2 + L) → ℤ) : Prop :=
  (∀ j, 0 ≤ v j ∧ v j ≤ k) ∧
  if i.1 = 0 then
    l1Dist v (makeVec 0 0 (fun t => k * chainTail L 0 t)) ≤ k ∧
    l1Dist v (makeVec k k (fun t => k * chainTail L 0 t)) ≤ k
  else if i.1 = L then
    l1Dist v (makeVec k 0 (fun t => k * chainTail L L t)) ≤ k ∧
    l1Dist v (makeVec 0 k (fun t => k * chainTail L L t)) ≤ k
  else
    ∀ a b : Fin 2,
      l1Dist v (makeVec (a.1 * k) (b.1 * k) (fun t => k * chainTail L i.1 t)) ≤ 2 * k

/-- Scale-`k` edge constraint on step `e ∈ Fin L`: `l1Dist (u e) (u (e+1)) ≤ k`. -/
def chainEdge (L : ℕ) (k : ℤ) (e : Fin L) (u : Fin (L + 1) → Fin (2 + L) → ℤ) : Prop :=
  l1Dist (u ⟨e.1, by omega⟩) (u ⟨e.1 + 1, by omega⟩) ≤ k

lemma chainTail_step_dist (L : ℕ) (e : Fin L) :
    (∑ t : Fin L, |chainTail L e.1 t - chainTail L (e.1 + 1) t|) = 1 := by
  have hterm : ∀ t : Fin L,
      |chainTail L e.1 t - chainTail L (e.1 + 1) t| = if t = e then 1 else 0 := by
    intro t
    unfold chainTail
    by_cases hte : t = e
    · subst hte
      have h2 : t.1 < t.1 + 1 := Nat.lt_succ_self _
      simp [h2]
    · have hne : t.1 ≠ e.1 := fun h => hte (Fin.ext h)
      by_cases hlt : t.1 < e.1
      · have hlt2 : t.1 < e.1 + 1 := by omega
        simp [hlt, hlt2, hte]
      · have hge2 : ¬ (t.1 < e.1 + 1) := by omega
        simp [hlt, hge2, hte]
  simp_rw [hterm]
  simp

lemma chainLocalPins_k1_tail_fixed {L : ℕ} (i : Fin (L + 1))
    (v : Fin (2 + L) → ℤ) (hv : chainLocalPins L 1 i v) :
    ∀ t : Fin L, v ⟨2 + t.1, by omega⟩ = chainTail L i.1 t := by
  obtain ⟨hbox, hpin⟩ := hv
  have hv0_01 : v ⟨0, by omega⟩ = 0 ∨ v ⟨0, by omega⟩ = 1 := by have := hbox ⟨0, by omega⟩; omega
  have hv1_01 : v ⟨1, by omega⟩ = 0 ∨ v ⟨1, by omega⟩ = 1 := by have := hbox ⟨1, by omega⟩; omega
  have tail_zero_of_sum_le : ∀ (f : Fin L → ℤ), (∀ t, 0 ≤ f t) → (∑ t : Fin L, f t) ≤ 0 →
      ∀ t, f t = 0 := by
    intro f hnn hle t
    have hge : f t ≤ ∑ s : Fin L, f s :=
      Finset.single_le_sum (fun s _ => hnn s) (Finset.mem_univ t)
    linarith [hnn t]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte] at hpin
    obtain ⟨hA, hB⟩ := hpin
    rw [l1Dist_vec_makeVec] at hA hB
    have h0 : |v ⟨0, by omega⟩ - 0| + |v ⟨0, by omega⟩ - 1| = 1 := by rcases hv0_01 with h | h <;> (rw [h]; norm_num)
    have h1 : |v ⟨1, by omega⟩ - 0| + |v ⟨1, by omega⟩ - 1| = 1 := by rcases hv1_01 with h | h <;> (rw [h]; norm_num)
    simp only [one_mul] at hA hB
    have hsum_le : (∑ t : Fin L, |v ⟨2 + t.1, by omega⟩ - chainTail L 0 t|) ≤ 0 := by linarith
    intro t
    have hz := tail_zero_of_sum_le (fun s => |v ⟨2 + s.1, by omega⟩ - chainTail L 0 s|)
      (fun _ => abs_nonneg _) hsum_le t
    rw [hi0]; exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · simp only [hi0, ↓reduceIte] at hpin
    by_cases hiL : i.1 = L
    · simp only [hiL, ↓reduceIte] at hpin
      obtain ⟨hA, hB⟩ := hpin
      rw [l1Dist_vec_makeVec] at hA hB
      have h0 : |v ⟨0, by omega⟩ - 1| + |v ⟨0, by omega⟩ - 0| = 1 := by rcases hv0_01 with h | h <;> (rw [h]; norm_num)
      have h1 : |v ⟨1, by omega⟩ - 0| + |v ⟨1, by omega⟩ - 1| = 1 := by rcases hv1_01 with h | h <;> (rw [h]; norm_num)
      simp only [one_mul] at hA hB
      have hsum_le : (∑ t : Fin L, |v ⟨2 + t.1, by omega⟩ - chainTail L L t|) ≤ 0 := by linarith
      intro t
      have hz := tail_zero_of_sum_le (fun s => |v ⟨2 + s.1, by omega⟩ - chainTail L L s|)
        (fun _ => abs_nonneg _) hsum_le t
      rw [hiL]; exact sub_eq_zero.mp (abs_eq_zero.mp hz)
    · simp only [hiL, ↓reduceIte] at hpin
      let a : Fin 2 := if v ⟨0, by omega⟩ = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let b : Fin 2 := if v ⟨1, by omega⟩ = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hC := hpin a b
      rw [l1Dist_vec_makeVec] at hC
      simp only [one_mul] at hC
      have ha : |v ⟨0, by omega⟩ - ↑a.1 * 1| = 1 := by
        rcases hv0_01 with h | h <;> (dsimp only [a]; rw [h]; norm_num)
      have hb : |v ⟨1, by omega⟩ - ↑b.1 * 1| = 1 := by
        rcases hv1_01 with h | h <;> (dsimp only [b]; rw [h]; norm_num)
      have hsum_le : (∑ t : Fin L, |v ⟨2 + t.1, by omega⟩ - chainTail L i.1 t|) ≤ 0 := by linarith
      intro t
      have hz := tail_zero_of_sum_le (fun s => |v ⟨2 + s.1, by omega⟩ - chainTail L i.1 s|)
        (fun _ => abs_nonneg _) hsum_le t
      exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- Infinite Depth-L Local-to-Global Obstruction Theorem (quantified over all `L ≥ 2`):
  1. Dropping ANY single chain edge `e₀` makes the system FEASIBLE at scale `k = 1`.
  2. The full `L`-edge chain is INFEASIBLE at scale `k = 1`.
  3. The full `L`-edge chain IS FEASIBLE at scale `k = 2`. -/
theorem depth_L_chain_no_uniform_local_bound (L : ℕ) (hL : 2 ≤ L) :
    (∀ e0 : Fin L, ∃ u : Fin (L + 1) → Fin (2 + L) → ℤ,
      (∀ i, chainLocalPins L 1 i (u i)) ∧
      (∀ e : Fin L, e ≠ e0 → chainEdge L 1 e u)) ∧
    (¬ ∃ u : Fin (L + 1) → Fin (2 + L) → ℤ,
      (∀ i, chainLocalPins L 1 i (u i)) ∧
      (∀ e : Fin L, chainEdge L 1 e u)) ∧
    (∃ u : Fin (L + 1) → Fin (2 + L) → ℤ,
      (∀ i, chainLocalPins L 2 i (u i)) ∧
      (∀ e : Fin L, chainEdge L 2 e u)) := by
  have hLne0 : L ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Dropping edge e0 -> feasible at k = 1 via piecewise constant (1,0) / (0,0)
    intro e0
    refine ⟨fun i => makeVec (if i.1 ≤ e0.1 then 1 else 0) 0 (chainTail L i.1), ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · intro j
        simp only [makeVec]
        split_ifs <;> try omega
        unfold chainTail; split_ifs <;> omega
      · by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte, Nat.zero_le]
          constructor <;> (rw [l1Dist_makeVec]; simp)
        · simp only [hi0, ↓reduceIte]
          by_cases hiL : i.1 = L
          · simp only [hiL, ↓reduceIte]
            have hnot : ¬ (L ≤ e0.1) := by omega
            simp only [hnot, ↓reduceIte]
            constructor <;> (rw [l1Dist_makeVec]; simp)
          · simp only [hiL, ↓reduceIte]
            intro a b
            rw [l1Dist_makeVec]
            have htail : (∑ t : Fin L, |chainTail L i.1 t - 1 * chainTail L i.1 t|) = 0 := by simp
            rw [htail]
            fin_cases a <;> fin_cases b <;> split_ifs <;> norm_num
    · intro e hne
      unfold chainEdge
      rw [l1Dist_makeVec, chainTail_step_dist]
      have hsame : (if e.1 ≤ e0.1 then (1 : ℤ) else 0) = (if e.1 + 1 ≤ e0.1 then (1 : ℤ) else 0) := by
        have hne' : e.1 ≠ e0.1 := fun h => hne (Fin.ext h)
        by_cases h : e.1 ≤ e0.1
        · have h2 : e.1 + 1 ≤ e0.1 := by omega
          simp [h, h2]
        · have h2 : ¬ (e.1 + 1 ≤ e0.1) := by omega
          simp [h, h2]
      rw [hsame]; simp
  · -- Part 2: Full chain infeasible at k = 1
    rintro ⟨u, hpins, hedges⟩
    have htail : ∀ i : Fin (L + 1), ∀ t : Fin L, u i ⟨2 + t.1, by omega⟩ = chainTail L i.1 t :=
      fun i => chainLocalPins_k1_tail_fixed i (u i) (hpins i)
    have hstep : ∀ e : Fin L,
        u ⟨e.1, by omega⟩ ⟨0, by omega⟩ = u ⟨e.1 + 1, by omega⟩ ⟨0, by omega⟩ ∧
        u ⟨e.1, by omega⟩ ⟨1, by omega⟩ = u ⟨e.1 + 1, by omega⟩ ⟨1, by omega⟩ := by
      intro e
      have he := hedges e
      unfold chainEdge l1Dist at he
      rw [sum_fin_two_add] at he
      have hts : (∑ t : Fin L, |u ⟨e.1, by omega⟩ ⟨2 + t.1, by omega⟩ -
          u ⟨e.1 + 1, by omega⟩ ⟨2 + t.1, by omega⟩|) = 1 := by
        calc (∑ t : Fin L, |u ⟨e.1, by omega⟩ ⟨2 + t.1, by omega⟩ -
                u ⟨e.1 + 1, by omega⟩ ⟨2 + t.1, by omega⟩|)
            = ∑ t : Fin L, |chainTail L e.1 t - chainTail L (e.1 + 1) t| := by
                apply Finset.sum_congr rfl; intro t _
                rw [htail ⟨e.1, by omega⟩ t, htail ⟨e.1 + 1, by omega⟩ t]
          _ = 1 := chainTail_step_dist L e
      rw [hts] at he
      have h0 : |u ⟨e.1, by omega⟩ ⟨0, by omega⟩ - u ⟨e.1 + 1, by omega⟩ ⟨0, by omega⟩| = 0 := by
        linarith [abs_nonneg (u ⟨e.1, by omega⟩ ⟨0, by omega⟩ - u ⟨e.1 + 1, by omega⟩ ⟨0, by omega⟩),
                  abs_nonneg (u ⟨e.1, by omega⟩ ⟨1, by omega⟩ - u ⟨e.1 + 1, by omega⟩ ⟨1, by omega⟩)]
      have h1 : |u ⟨e.1, by omega⟩ ⟨1, by omega⟩ - u ⟨e.1 + 1, by omega⟩ ⟨1, by omega⟩| = 0 := by
        linarith [abs_nonneg (u ⟨e.1, by omega⟩ ⟨0, by omega⟩ - u ⟨e.1 + 1, by omega⟩ ⟨0, by omega⟩),
                  abs_nonneg (u ⟨e.1, by omega⟩ ⟨1, by omega⟩ - u ⟨e.1 + 1, by omega⟩ ⟨1, by omega⟩)]
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h0), sub_eq_zero.mp (abs_eq_zero.mp h1)⟩
    have hind : ∀ k (hk : k ≤ L),
        u ⟨0, by omega⟩ ⟨0, by omega⟩ = u ⟨k, by omega⟩ ⟨0, by omega⟩ ∧
        u ⟨0, by omega⟩ ⟨1, by omega⟩ = u ⟨k, by omega⟩ ⟨1, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; exact ⟨rfl, rfl⟩
      | succ m ih =>
        intro hm
        have ⟨h0m, h1m⟩ := ih (by omega)
        have ⟨hs0, hs1⟩ := hstep ⟨m, by omega⟩
        exact ⟨h0m.trans hs0, h1m.trans hs1⟩
    have ⟨heq0, heq1⟩ := hind L (le_refl L)
    have ⟨hbox0, hpin0⟩ := hpins ⟨0, by omega⟩
    have ⟨_, hpinL⟩ := hpins ⟨L, by omega⟩
    simp only [↓reduceIte] at hpin0
    simp only [hLne0, ↓reduceIte] at hpinL
    have hb00 : u ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 ∨ u ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      have := hbox0 ⟨0, by omega⟩; omega
    have hb01 : u ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 ∨ u ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      have := hbox0 ⟨1, by omega⟩; omega
    have hA0 := hpin0.1; have hB0 := hpin0.2
    have hAL := hpinL.1; have hBL := hpinL.2
    rw [l1Dist_vec_makeVec] at hA0 hB0 hAL hBL
    rw [← heq0, ← heq1] at hAL hBL
    rcases hb00 with h0 | h0 <;> rcases hb01 with h1 | h1 <;>
      (rw [h0, h1] at hA0 hB0 hAL hBL; norm_num at hA0 hB0 hAL hBL
       have hnn0 : 0 ≤ ∑ x : Fin L, |u 0 ⟨2 + x.1, by omega⟩ - chainTail L 0 x| :=
         Finset.sum_nonneg (fun _ _ => abs_nonneg _)
       have hnnL : 0 ≤ ∑ x : Fin L, |u ⟨L, by omega⟩ ⟨2 + x.1, by omega⟩ - chainTail L L x| :=
         Finset.sum_nonneg (fun _ _ => abs_nonneg _)
       linarith)
  · -- Part 3: Full chain IS feasible at k = 2 via (1, 1, 2 * chainTail L i)
    refine ⟨fun i => makeVec 1 1 (fun t => 2 * chainTail L i.1 t), ?_, ?_⟩
    · intro i
      refine ⟨?_, ?_⟩
      · intro j
        simp only [makeVec]
        split_ifs <;> try omega
        unfold chainTail; split_ifs <;> omega
      · by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte]
          constructor <;> (rw [l1Dist_makeVec]; simp)
        · simp only [hi0, ↓reduceIte]
          by_cases hiL : i.1 = L
          · simp only [hiL, ↓reduceIte]
            constructor <;> (rw [l1Dist_makeVec]; simp)
          · simp only [hiL, ↓reduceIte]
            intro a b
            rw [l1Dist_makeVec]
            have htail : (∑ t : Fin L, |2 * chainTail L i.1 t - 2 * chainTail L i.1 t|) = 0 := by simp
            rw [htail]
            fin_cases a <;> fin_cases b <;> norm_num
    · intro e
      unfold chainEdge
      rw [l1Dist_makeVec]
      have hsc : (∑ t : Fin L, |2 * chainTail L e.1 t - 2 * chainTail L (e.1 + 1) t|) = 2 := by
        calc (∑ t : Fin L, |2 * chainTail L e.1 t - 2 * chainTail L (e.1 + 1) t|)
            = ∑ t : Fin L, 2 * |chainTail L e.1 t - chainTail L (e.1 + 1) t| := by
                apply Finset.sum_congr rfl; intro t _
                rw [← mul_sub, abs_mul]; norm_num
          _ = 2 * ∑ t : Fin L, |chainTail L e.1 t - chainTail L (e.1 + 1) t| := by
                rw [← Finset.mul_sum]
          _ = 2 * 1 := by rw [chainTail_step_dist]
          _ = 2 := by ring
      rw [hsc]; norm_num

/-! ## 4. Realized Unrestricted Non-Principal Contraction Spectrum `⟨4, 5⟩` -/

/-- Complementary weight-5 pin family for the `m = 10` unrestricted `⟨4, 5⟩` contraction star:
row `r ∈ Fin 9` has five 1s at `{r, r+1, r+2, r+3, r+4} mod 9` and 0 in coordinate `9`. -/
def pin45Pos (r : Fin 9) (j : Fin 10) : ℤ :=
  if j.1 < 9 then
    if (j.1 + 9 - r.1) % 9 < 5 then 1 else 0
  else 0

def pin45Neg (r : Fin 9) (j : Fin 10) : ℤ := 1 - pin45Pos r j
def pin45Hi (j : Fin 10) : ℤ := if j.1 = 9 then 1 else 0
def pin45Lo (_ : Fin 10) : ℤ := 1

/-- Explicit expansion of a `Fin 10` sum into literal indices `0..9`. -/
lemma sum_fin_ten (f : Fin 10 → ℤ) :
    (∑ j : Fin 10, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have hU : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hU]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
             Fin.reduceEq, or_self, not_false_eq_true]
  ring

/-- Scale-`k` unrestricted feasibility predicate for the 21-vertex (`1` unpinned + `20` pins),
`m = 10`, `β = 1^{10}` discrete contraction instance realizing `⟨4, 5⟩`. -/
def Feasible45 (k : ℕ) : Prop :=
  ∃ x : Fin 10 → ℤ,
    (∀ j, 0 ≤ x j ∧ x j ≤ k) ∧
    (∀ r : Fin 9,
      l1Dist x (fun j => (k : ℤ) * pin45Pos r j) ≤ 5 * k ∧
      l1Dist x (fun j => (k : ℤ) * pin45Neg r j) ≤ 5 * k) ∧
    l1Dist x (fun j => (k : ℤ) * pin45Hi j) ≤ 3 * k ∧
    l1Dist x (fun j => (k : ℤ) * pin45Lo j) ≤ 8 * k

lemma l1Dist_box_pin01 {m : ℕ} (k : ℕ) (x p : Fin m → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ k) (hp : ∀ j, p j = 0 ∨ p j = 1) :
    l1Dist x (fun j => (k : ℤ) * p j) =
      ∑ j : Fin m, (if p j = 0 then x j else (k : ℤ) - x j) := by
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro j _
  have ⟨hlo, hhi⟩ := hx j
  rcases hp j with h0 | h1
  · simp only [h0, mul_zero, sub_zero, ↓reduceIte, abs_of_nonneg hlo]
  · simp only [h1, mul_one, one_ne_zero, ↓reduceIte]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]

/-- On the 20-pin `⟨4, 5⟩` star, the 9 complementary weight-5 pin pairs force all 10 coordinates
of `x` to be equal (`x j = x 9` for all `j : Fin 10`). -/
lemma feasible45_all_coords_equal (k : ℕ) (x : Fin 10 → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ k)
    (hcomp : ∀ r : Fin 9,
      l1Dist x (fun j => (k : ℤ) * pin45Pos r j) ≤ 5 * k ∧
      l1Dist x (fun j => (k : ℤ) * pin45Neg r j) ≤ 5 * k) :
    ∀ j : Fin 10, x j = x 9 := by
  have hbal : ∀ r : Fin 9,
      (∑ j : Fin 10, if pin45Pos r j = 0 then x j else -x j) = 0 := by
    intro r
    have ⟨hP, hN⟩ := hcomp r
    have hp01 : ∀ j : Fin 10, pin45Pos r j = 0 ∨ pin45Pos r j = 1 := by
      intro j; unfold pin45Pos; split_ifs <;> simp
    have hn01 : ∀ j : Fin 10, pin45Neg r j = 0 ∨ pin45Neg r j = 1 := by
      intro j; unfold pin45Neg; rcases hp01 j with h | h <;> simp [h]
    rw [l1Dist_box_pin01 k x (pin45Pos r) hx hp01] at hP
    rw [l1Dist_box_pin01 k x (pin45Neg r) hx hn01] at hN
    have hcnt : (∑ j : Fin 10, if pin45Pos r j = 0 then (0 : ℤ) else (k : ℤ)) = 5 * k := by
      have h5 : (∑ j : Fin 10, if pin45Pos r j = 0 then (0 : ℤ) else 1) = 5 := by
        fin_cases r <;> decide
      calc (∑ j : Fin 10, if pin45Pos r j = 0 then (0 : ℤ) else (k : ℤ))
          = (∑ j : Fin 10, (k : ℤ) * (if pin45Pos r j = 0 then (0 : ℤ) else 1)) := by
              apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
        _ = (k : ℤ) * (∑ j : Fin 10, if pin45Pos r j = 0 then (0 : ℤ) else 1) := by
              rw [← Finset.mul_sum]
        _ = 5 * k := by rw [h5]; ring
    have hcntN : (∑ j : Fin 10, if pin45Neg r j = 0 then (0 : ℤ) else (k : ℤ)) = 5 * k := by
      have h5 : (∑ j : Fin 10, if pin45Neg r j = 0 then (0 : ℤ) else 1) = 5 := by
        fin_cases r <;> decide
      calc (∑ j : Fin 10, if pin45Neg r j = 0 then (0 : ℤ) else (k : ℤ))
          = (∑ j : Fin 10, (k : ℤ) * (if pin45Neg r j = 0 then (0 : ℤ) else 1)) := by
              apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
        _ = (k : ℤ) * (∑ j : Fin 10, if pin45Neg r j = 0 then (0 : ℤ) else 1) := by
              rw [← Finset.mul_sum]
        _ = 5 * k := by rw [h5]; ring
    have hP' : (∑ j : Fin 10, if pin45Pos r j = 0 then x j else -x j) ≤ 0 := by
      have hsplit : (∑ j : Fin 10, if pin45Pos r j = 0 then x j else (k : ℤ) - x j) =
          (∑ j : Fin 10, if pin45Pos r j = 0 then (0 : ℤ) else (k : ℤ)) +
          (∑ j : Fin 10, if pin45Pos r j = 0 then x j else -x j) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      linarith
    have hN' : -(∑ j : Fin 10, if pin45Pos r j = 0 then x j else -x j) ≤ 0 := by
      have hsplit : (∑ j : Fin 10, if pin45Neg r j = 0 then x j else (k : ℤ) - x j) =
          (∑ j : Fin 10, if pin45Neg r j = 0 then (0 : ℤ) else (k : ℤ)) -
          (∑ j : Fin 10, if pin45Pos r j = 0 then x j else -x j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _
        unfold pin45Neg
        rcases hp01 j with h | h <;> simp [h]
      linarith
    linarith
  have e0 := hbal 0; have e1 := hbal 1; have e2 := hbal 2
  have e3 := hbal 3; have e4 := hbal 4; have e5 := hbal 5
  have e6 := hbal 6; have e7 := hbal 7; have e8 := hbal 8
  rw [sum_fin_ten] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  norm_num [pin45Pos] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  have h0 : x 0 = x 9 := by linarith
  have h1 : x 1 = x 9 := by linarith
  have h2 : x 2 = x 9 := by linarith
  have h3 : x 3 = x 9 := by linarith
  have h4 : x 4 = x 9 := by linarith
  have h5 : x 5 = x 9 := by linarith
  have h6 : x 6 = x 9 := by linarith
  have h7 : x 7 = x 9 := by linarith
  have h8 : x 8 = x 9 := by linarith
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · rfl

/-- Helper: `∃ x : ℤ, 4 * x ≤ k ∧ k ≤ 5 * x` iff `k` is in the additive semigroup `⟨4, 5⟩`. -/
lemma interval_4_5_iff_semigroup (k : ℕ) :
    (∃ x : ℤ, 4 * x ≤ (k : ℤ) ∧ (k : ℤ) ≤ 5 * x) ↔ (∃ a b : ℕ, k = 4 * a + 5 * b) := by
  constructor
  · rintro ⟨x, hlo, hhi⟩
    have hxnn : 0 ≤ x := by omega
    lift x to ℕ using hxnn
    refine ⟨5 * x - k, k - 4 * x, by omega⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨(a + b : ℕ), by push_cast; omega, by push_cast; omega⟩

/-- **Main Wave 4 Inverse-Spectrum Theorem (Realized Unrestricted `⟨4, 5⟩`):**
The explicit 21-vertex, 10-coordinate unrestricted contraction instance `Feasible45` has
exact integer scale spectrum equal to the non-principal additive semigroup `⟨4, 5⟩`
(`q = 1`, `k_min = 4`, gaps `{1,2,3,6,7,11}`, complete tail `k ≥ 12`). -/
theorem realized_4_5_contraction_spectrum (k : ℕ) :
    Feasible45 k ↔ ∃ a b : ℕ, k = 4 * a + 5 * b := by
  rw [← interval_4_5_iff_semigroup]
  constructor
  · rintro ⟨x, hx, hcomp, hhi, hlo⟩
    have heq := feasible45_all_coords_equal k x hx hcomp
    have hhi01 : ∀ j : Fin 10, pin45Hi j = 0 ∨ pin45Hi j = 1 := by
      intro j; unfold pin45Hi; split_ifs <;> simp
    have hlo01 : ∀ j : Fin 10, pin45Lo j = 0 ∨ pin45Lo j = 1 := fun _ => Or.inr rfl
    rw [l1Dist_box_pin01 k x pin45Hi hx hhi01, sum_fin_ten] at hhi
    rw [l1Dist_box_pin01 k x pin45Lo hx hlo01, sum_fin_ten] at hlo
    norm_num [pin45Hi, pin45Lo] at hhi hlo
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h4 := heq 4
    have h5 := heq 5; have h6 := heq 6; have h7 := heq 7; have h8 := heq 8
    exact ⟨x 9, by linarith, by linarith⟩
  · rintro ⟨c, h4c, h5c⟩
    have hc_lo : 0 ≤ c := by omega
    have hc_hi : c ≤ k := by omega
    refine ⟨fun _ => c, fun _ => ⟨hc_lo, hc_hi⟩, ?_, ?_, ?_⟩
    · intro r
      have hp01 : ∀ j : Fin 10, pin45Pos r j = 0 ∨ pin45Pos r j = 1 := by
        intro j; unfold pin45Pos; split_ifs <;> simp
      have hn01 : ∀ j : Fin 10, pin45Neg r j = 0 ∨ pin45Neg r j = 1 := by
        intro j; unfold pin45Neg; rcases hp01 j with h | h <;> simp [h]
      constructor
      · rw [l1Dist_box_pin01 k (fun _ => c) (pin45Pos r) (fun _ => ⟨hc_lo, hc_hi⟩) hp01, sum_fin_ten]
        fin_cases r <;> (simp [pin45Pos]; omega)
      · rw [l1Dist_box_pin01 k (fun _ => c) (pin45Neg r) (fun _ => ⟨hc_lo, hc_hi⟩) hn01, sum_fin_ten]
        fin_cases r <;> (simp [pin45Neg, pin45Pos]; omega)
    · have hhi01 : ∀ j : Fin 10, pin45Hi j = 0 ∨ pin45Hi j = 1 := by
        intro j; unfold pin45Hi; split_ifs <;> simp
      rw [l1Dist_box_pin01 k (fun _ => c) pin45Hi (fun _ => ⟨hc_lo, hc_hi⟩) hhi01, sum_fin_ten]
      simp [pin45Hi]; omega
    · have hlo01 : ∀ j : Fin 10, pin45Lo j = 0 ∨ pin45Lo j = 1 := fun _ => Or.inr rfl
      rw [l1Dist_box_pin01 k (fun _ => c) pin45Lo (fun _ => ⟨hc_lo, hc_hi⟩) hlo01, sum_fin_ten]
      simp [pin45Lo]; omega

/-- Corollary: `Feasible45` realizes `k_min = 4`, exact gaps `{1,2,3,6,7,11}`, and complete tail `k ≥ 12` (`q = 1`). -/
theorem realized_4_5_gaps_and_tail :
    ¬ Feasible45 1 ∧ ¬ Feasible45 2 ∧ ¬ Feasible45 3 ∧
    Feasible45 4 ∧ Feasible45 5 ∧
    ¬ Feasible45 6 ∧ ¬ Feasible45 7 ∧ ¬ Feasible45 11 ∧
    ∀ k ≥ 12, Feasible45 k := by
  simp only [realized_4_5_contraction_spectrum]
  refine ⟨by omega, by omega, by omega, ⟨1, 0, rfl⟩, ⟨0, 1, rfl⟩,
          by omega, by omega, by omega, ?_⟩
  intro k hk
  exact ⟨k / 4 - k % 4, k % 4, by omega⟩

/-! ## 5. Minimal Matched Pair Separation (`MP_K1_2u` vs `MP_K2_2u`, `n = 6, m = 4`) -/

def mpPin0 : Fin 4 → ℤ := ![0, 0, 0, 0]
def mpPin1 : Fin 4 → ℤ := ![1, 1, 0, 0]
def mpPin2 : Fin 4 → ℤ := ![1, 0, 1, 0]
def mpPin3Claw : Fin 4 → ℤ := ![1, 0, 0, 1]
def mpPin3Tet  : Fin 4 → ℤ := ![0, 1, 1, 0]

def MPFeasible (p3 : Fin 4 → ℤ) (k : ℤ) : Prop :=
  ∃ u v : Fin 4 → ℤ,
    (∀ j, 0 ≤ u j ∧ u j ≤ k) ∧
    (∀ j, 0 ≤ v j ∧ v j ≤ k) ∧
    l1Dist u (fun j => k * mpPin0 j) ≤ k ∧
    l1Dist u (fun j => k * mpPin1 j) ≤ k ∧
    l1Dist v (fun j => k * mpPin2 j) ≤ k ∧
    l1Dist v (fun j => k * p3 j) ≤ k ∧
    l1Dist u v ≤ k

/-- The claw-4 and tet-4 pin sets share the exact same equilateral pairwise L1 metric (`= 2`)
and Hamming weights (`0, 2, 2, 2`), yet `claw4` is feasible at `k = 1` whereas `tet4` is
infeasible at `k = 1` and feasible at `k = 2`. -/
theorem matched_pair_claw4_vs_tet4_separation :
    (l1Dist mpPin0 mpPin1 = 2 ∧ l1Dist mpPin0 mpPin2 = 2 ∧ l1Dist mpPin0 mpPin3Claw = 2 ∧
     l1Dist mpPin1 mpPin2 = 2 ∧ l1Dist mpPin1 mpPin3Claw = 2 ∧ l1Dist mpPin2 mpPin3Claw = 2) ∧
    (l1Dist mpPin0 mpPin1 = 2 ∧ l1Dist mpPin0 mpPin2 = 2 ∧ l1Dist mpPin0 mpPin3Tet = 2 ∧
     l1Dist mpPin1 mpPin2 = 2 ∧ l1Dist mpPin1 mpPin3Tet = 2 ∧ l1Dist mpPin2 mpPin3Tet = 2) ∧
    MPFeasible mpPin3Claw 1 ∧
    ¬ MPFeasible mpPin3Tet 1 ∧
    MPFeasible mpPin3Tet 2 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · -- Claw4 at k = 1: u = v = (1, 0, 0, 0)
    refine ⟨![1, 0, 0, 0], ![1, 0, 0, 0], ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide
  · -- Tet4 impossible at k = 1: exact parity/sum contradiction
    rintro ⟨u, v, hu, hv, h0, h1, h2, h3, huv⟩
    simp only [l1Dist, Fin.sum_univ_four, mpPin0, mpPin1, mpPin2, mpPin3Tet,
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
               mul_zero, mul_one, sub_zero] at h0 h1 h2 h3 huv
    have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2; have hu3 := hu 3
    have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2; have hv3 := hv 3
    have hnn_u3 : 0 ≤ |u 3| := abs_nonneg _
    have hnn_v3 : 0 ≤ |v 3| := abs_nonneg _
    have hnn_uv3 : 0 ≤ |u 3 - v 3| := abs_nonneg _
    have : (u 0 = 0 ∨ u 0 = 1) ∧ (u 1 = 0 ∨ u 1 = 1) ∧ (u 2 = 0 ∨ u 2 = 1) ∧
           (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1) ∧ (v 2 = 0 ∨ v 2 = 1) := by
      omega
    rcases this with ⟨au0, au1, au2, av0, av1, av2⟩
    have hu2_0 : u 2 = 0 := by
      rcases au0 with a0 | a0 <;> rcases au1 with a1 | a1 <;> rcases au2 with a2 | a2 <;>
        simp [a0, a1, a2] at h0 h1 <;> linarith
    have hv2_1 : v 2 = 1 := by
      rcases av0 with b0 | b0 <;> rcases av1 with b1 | b1 <;> rcases av2 with b2 | b2 <;>
        simp [b0, b1, b2] at h2 h3 <;> linarith
    rw [hu2_0, hv2_1] at huv
    rcases au0 with a0 | a0 <;> rcases au1 with a1 | a1 <;>
      rcases av0 with b0 | b0 <;> rcases av1 with b1 | b1 <;>
      simp [a0, a1, b0, b1, hu2_0, hv2_1] at h0 h1 h2 h3 huv <;> linarith
  · -- Tet4 feasible at k = 2: u = (1, 1, 0, 0), v = (1, 1, 2, 0)
    refine ⟨![1, 1, 0, 0], ![1, 1, 2, 0], ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
    · intro j; fin_cases j <;> decide
    · intro j; fin_cases j <;> decide

end Emergence.Phase53GlobalCompatibility
