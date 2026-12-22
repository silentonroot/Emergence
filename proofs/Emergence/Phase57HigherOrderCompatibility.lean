module

public import Mathlib.Tactic
public import Emergence.Phase55ArithmeticResidues
public import Emergence.Phase56LocalAffineSpectra
public import Emergence.Phase57Line14Cert

/-!
# Higher-order arithmetic compatibility of collapse spectra,
# Universal Odd-Cyclic Edge-Isometry, Cube Edge-Displacement Integrability,
# and Primal-Dual Rigidity Theorems

Contents:

1. **Section 1 (Sharp Marked Period of Labeled Collapse Complexes & Facet Reduction):**
   - `markedCollapseComplex`: Marked labeled complex `Option (Finset (Finset (V × V)))` with
     explicit void mark `none` at infeasible scales and `some C_k(P)` (always containing `∅`)
     at feasible scales.
   - `marked_complex_downward_closed` & `marked_complex_cross_scale_inter`.
   - `collapseSpec_gcd_dvd_of_subset`: `S ⊆ T → (CollapseSpec P T).Nonempty → g_S ∣ g_T`.
   - `marked_complex_sharp_period_iff_lcm_dvd`: Exact least positive eventual period of the
     entire marked labeled complex equals `L = lcm_{T ∈ N} g_T` (handling `N = ∅ → L = 1`
     and `g_∅ > 1` cleanly).
   - `marked_complex_lcm_eq_lcm_maximal`: Exact facet reduction `L = lcm_{M ∈ Max(N)} g_M`.

2. **Section 2 (Arbitrary-Order Non-Shortcut Star Family `P_r` & Matched Control `(P_r, P'_r)`):**
   - `starSystem r flipped`: For every `r ≥ 2`, star `K_{1, r}` in `R = 2r, β = 1^{2r}` on the exact
     same `1 + 5r` graph with zero shortcut edges, `deg(sat i) = 5`, and `deg(hub) = r` (hence
     `min_free_deg = min(r, 5) ≥ 3` and zero degree-2 free vertices for every `r ≥ 3`; at `r = 2`,
     `deg(hub) = 2` in Lean).
   - `star_family_proper_subset_all_scales`: Every maximal proper subset `D \ {e_m}` collapses at
     ALL positive scales `k ≥ 1` (`C_S = ℕ₊`) for both `P_r` and `P'_r`.
   - `star_family_P_full_collapse_iff_even`: `k ∈ CollapseSpec P_r D ↔ 2 ∣ k` (`C_D(P_r) = 2ℕ₊`).
   - `star_family_P_prime_full_collapse_all_scales`: `C_D(P'_r) = ℕ₊` (matched control pair `(P_r, P'_r)`
     proving bounded-order observation separation at every order `r ≥ 2`!).

3. **Section 3 (Uniform Universal Odd-Cyclic `I_{2k+1}` Edge-Isometry for ALL `k ≥ 1` & `I_5` Non-Uniqueness):**
   - `odd_cyclic_I2k1_universal_edge_isometry`: For **every** `k ≥ 1` and **every real** scale-1
     contraction `f : (Fin (2k+1) → Bool) → (Fin (2k+2) → ℝ)` of `I_{2k+1}`, EVERY unit edge of
     `Q_{2k+1}` is strictly isometric: `∑ j, |f (flip b z) j - f z j| = 1`!
   - `i5_edge_isometric_nonunique_witness`: Explicit pair `f₀ ≠ f₁` of integer scale-1 contractions
     of `I_5`, both strictly edge-isometric on all 80 edges of `Q_5` (proving edge-isometry ⇏ uniqueness!).

4. **Section 4 (Full Cube `Q_L` Edge-Displacement Integrability Equivalence & Punctured Counterexample):**
   - `cube_edge_displacement_zero_curl_iff_potential`: Antisymmetric `d` on `Q_L` satisfies 4-cycle
     zero-curl iff `d` is the discrete gradient of a vertex potential `f : (Fin L → Bool) → G`.
   - `punctured_q3_zero_curl_nonintegrable`: Explicit 6-cycle `Q_3 \ {000, 111}` with `0` surviving
     4-cycles where `d = +1` around the 6-cycle satisfies zero-curl vacuously yet is non-integrable.

5. **Section 5 (Primal-Dual Universal Isometry Soundness & Sharp `d ≥ 4` Hypercube Rigidity):**
   - `universal_edge_isometry_dual_sound`: Exact soundness of the primal-dual certificate `(φ, y, l, u)`.
   - `hypercube_even_pins_minus_one_d_ge_4_unique_id`: Weight-2 pins force weight `≤ 1` uniqueness (`{0^d} ∪ {e_i}`).
   - `hypercube_even_pins_minus_one_d_ge_4_full_cube_unique_and_isometric`: For every `d ≥ 4`, every real
     scale-1 contraction on `(Q_d, E_d \ {0^d})` equals the coordinate identity map on EVERY vertex of `Q_d`
     and preserves EVERY unit edge (the hypothesis `d ≥ 4` is used in the proof).

6. **Section 6 (Unified `HEC_6` Line 14 Complete Facet Certificate):**
   - `n6_line14_complete_facet_certificate`: Composes `Phase55ArithmeticResidues.n6_line14_rt_graph_valid`
     with `Phase57Line14Cert.n6_line14_facet_63_linearIndependent_and_saturated` into one Lean theorem. -/

@[expose] public section

namespace Emergence.Phase57HigherOrderCompatibility

open Finset BigOperators
open Emergence.Compound01Recombination
open Emergence.Phase56LocalAffineSpectra
open Emergence.Phase57Line14Cert

/-! ## Section 1: Sharp Marked Period of Labeled Collapse Complexes & Facet Reduction -/

section MarkedCollapseComplex

variable {V : Type} {R : ℕ}

/-- Marked labeled collapse complex `C_k(P)` on a finite designated edge set `D`:
returns `none` when scale `k` is globally infeasible (`k ∉ CollapseSpec P ∅`), and
`some {T ⊆ D | k ∈ CollapseSpec P T}` when scale `k` is feasible (always containing `∅`). -/
noncomputable def markedCollapseComplex [DecidableEq V] (P : PinnedSystem V R) (D : Finset (V × V)) (k : ℕ) :
    Option (Finset (Finset (V × V))) :=
  open Classical in
  if k ∈ CollapseSpec P (∅ : Set (V × V)) then
    some (D.powerset.filter fun T => k ∈ CollapseSpec P (T : Set (V × V)))
  else
    none

/-- Every feasible marked collapse complex is downward-closed (an abstract simplicial complex)
and contains `∅`. -/
theorem marked_complex_downward_closed [DecidableEq V] (P : PinnedSystem V R) (D : Finset (V × V)) (k : ℕ)
    {F : Finset (Finset (V × V))} (hF : markedCollapseComplex P D k = some F) :
    ∅ ∈ F ∧ ∀ {T₁ T₂}, T₁ ⊆ T₂ → T₂ ∈ F → T₁ ∈ F := by
  classical
  unfold markedCollapseComplex at hF
  split_ifs at hF with hk
  cases hF
  refine ⟨?_, ?_⟩
  · simp [hk]
  · intro T₁ T₂ hsub hT2
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT2 ⊢
    exact ⟨hsub.trans hT2.1, collapseSpec_antitone P (Finset.coe_subset.mpr hsub) hT2.2⟩

/-- Cross-scale intersection rule: `C_{k₁}(P) ∩ C_{k₂}(P) ⊆ C_{k₁ + k₂}(P)`. -/
theorem marked_complex_cross_scale_inter [DecidableEq V] (P : PinnedSystem V R) (D : Finset (V × V))
    {k₁ k₂ : ℕ} {F₁ F₂ : Finset (Finset (V × V))}
    (h1 : markedCollapseComplex P D k₁ = some F₁)
    (h2 : markedCollapseComplex P D k₂ = some F₂) :
    ∃ F₁₂, markedCollapseComplex P D (k₁ + k₂) = some F₁₂ ∧ F₁ ∩ F₂ ⊆ F₁₂ := by
  classical
  unfold markedCollapseComplex at h1 h2 ⊢
  split_ifs at h1 with hk1
  split_ifs at h2 with hk2
  cases h1; cases h2
  have hk12 : k₁ + k₂ ∈ CollapseSpec P (∅ : Set (V × V)) := collapseSpec_add_mem P ∅ hk1 hk2
  refine ⟨D.powerset.filter fun T => k₁ + k₂ ∈ CollapseSpec P (T : Set (V × V)), by simp [hk12], ?_⟩
  intro T hT
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
  exact ⟨hT.1.1, collapseSpec_add_mem P (T : Set (V × V)) hT.1.2 hT.2.2⟩

/-- Monotonicity of spectrum gcds: if `S ⊆ T` and `CollapseSpec P T` is nonempty, then `g_S ∣ g_T`. -/
theorem collapseSpec_gcd_dvd_of_subset (P : PinnedSystem V R) {S T : Finset (V × V)}
    (hsub : S ⊆ T) {gS gT : ℕ}
    (hgS : IsSetGcd (CollapseSpec P (S : Set (V × V))) gS)
    (hgT : IsSetGcd (CollapseSpec P (T : Set (V × V))) gT) :
    gS ∣ gT := by
  apply hgT.2.2 gS
  intro x hx
  exact hgS.2.1 x (collapseSpec_antitone P (Finset.coe_subset.mpr hsub) hx)

/-- **THEOREM (Sharp Marked Period of Labeled Collapse Complexes):** -/
theorem marked_complex_sharp_period_iff_lcm_dvd [DecidableEq V] (P : PinnedSystem V R) (D : Finset (V × V))
    (g : Finset (V × V) → ℕ)
    (hg : ∀ T ∈ D.powerset, (CollapseSpec P (T : Set (V × V))).Nonempty →
      IsSetGcd (CollapseSpec P (T : Set (V × V))) (g T)) :
    letI := Classical.decPred (fun T : Finset (V × V) => (CollapseSpec P (T : Set (V × V))).Nonempty)
    let N : Finset (Finset (V × V)) := D.powerset.filter fun T => (CollapseSpec P (T : Set (V × V))).Nonempty
    let L : ℕ := N.lcm g
    0 < L ∧
    (∃ K : ℕ, ∀ k, K ≤ k → markedCollapseComplex P D (k + L) = markedCollapseComplex P D k) ∧
    (∀ Q : ℕ, 0 < Q →
      (∃ K : ℕ, ∀ k, K ≤ k → markedCollapseComplex P D (k + Q) = markedCollapseComplex P D k) →
      L ∣ Q) := by
  classical
  let N : Finset (Finset (V × V)) :=
    D.powerset.filter fun T => (CollapseSpec P (T : Set (V × V))).Nonempty
  let L : ℕ := N.lcm g
  have hg_pos : ∀ T ∈ N, 0 < g T := by
    intro T hT
    simp only [N, Finset.mem_filter] at hT
    exact (hg T hT.1 hT.2).1
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro hL0
    have hex := Finset.lcm_eq_zero_iff.mp hL0
    obtain ⟨T, hTN, hg0⟩ := hex
    exact (hg_pos T hTN).ne' hg0
  have hschur : ∀ T ∈ N, ∃ K_T : ℕ, ∀ k, K_T ≤ k →
      (k ∈ CollapseSpec P (T : Set (V × V)) ↔ g T ∣ k) := by
    intro T hT
    simp only [N, Finset.mem_filter] at hT
    have hspec_ne := hT.2
    obtain ⟨x0, hx0⟩ := hspec_ne
    have hpos_ex : ∃ x ∈ CollapseSpec P (T : Set (V × V)), 0 < x := ⟨x0, hx0, Nat.lt_of_lt_of_le Nat.zero_lt_one hx0.1⟩
    have hadd : ∀ x ∈ CollapseSpec P (T : Set (V × V)),
        ∀ y ∈ CollapseSpec P (T : Set (V × V)), x + y ∈ CollapseSpec P (T : Set (V × V)) :=
      fun x hx y hy => collapseSpec_add_mem P (T : Set (V × V)) hx hy
    have hgT := hg T hT.1 ⟨x0, hx0⟩
    obtain ⟨N0, _, hN0⟩ := subsemigroup_eventually_all_multiples_of_gcd
      (CollapseSpec P (T : Set (V × V))) hadd hpos_ex hgT
    refine ⟨N0 * g T, fun k hk => ⟨fun hmem => hgT.2.1 k hmem, fun hdvd => ?_⟩⟩
    obtain ⟨m, rfl⟩ := hdvd
    have hm : N0 ≤ m := by
      have hg0 : 0 < g T := hgT.1
      nlinarith
    have hcomm : g T * m = m * g T := Nat.mul_comm _ _
    rw [hcomm]
    exact hN0 m hm
  choose K_fn hK_fn using hschur
  let Kmax : ℕ := N.sup (fun T => if h : T ∈ N then K_fn T h else 0)
  have hchar : ∀ T ∈ D.powerset, ∀ k, Kmax ≤ k →
      (k ∈ CollapseSpec P (T : Set (V × V)) ↔ T ∈ N ∧ g T ∣ k) := by
    intro T hTD k hk
    by_cases hTN : T ∈ N
    · have hle : K_fn T hTN ≤ Kmax := by
        have hsup := Finset.le_sup (f := fun U => if h : U ∈ N then K_fn U h else 0) hTN
        simpa [hTN] using hsup
      have hiff := hK_fn T hTN k (le_trans hle hk)
      simp [hTN, hiff]
    · simp only [hTN, false_and, iff_false]
      intro hmem
      exact hTN (Finset.mem_filter.mpr ⟨hTD, ⟨k, hmem⟩⟩)
  have hmk_eq : ∀ k₁ k₂,
      (∀ T ∈ D.powerset, (k₁ ∈ CollapseSpec P (T : Set (V × V)) ↔ k₂ ∈ CollapseSpec P (T : Set (V × V)))) →
      markedCollapseComplex P D k₁ = markedCollapseComplex P D k₂ := by
    intro k₁ k₂ hall
    unfold markedCollapseComplex
    have h0 := hall ∅ (Finset.empty_mem_powerset D)
    simp only [Finset.coe_empty] at h0
    by_cases hk1 : k₁ ∈ CollapseSpec P (∅ : Set (V × V))
    · have hk2 : k₂ ∈ CollapseSpec P (∅ : Set (V × V)) := h0.mp hk1
      simp only [hk1, hk2, ↓reduceIte, Option.some.injEq]
      ext T
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hTD, h1⟩ => ⟨hTD, (hall T hTD).mp h1⟩,
             fun ⟨hTD, h2⟩ => ⟨hTD, (hall T hTD).mpr h2⟩⟩
    · have hk2 : k₂ ∉ CollapseSpec P (∅ : Set (V × V)) := fun h => hk1 (h0.mpr h)
      simp [hk1, hk2]
  refine ⟨hL_pos, ?_, ?_⟩
  · refine ⟨Kmax, fun k hk => hmk_eq (k + L) k fun T hTD => ?_⟩
    rw [hchar T hTD (k + L) (by omega), hchar T hTD k hk]
    by_cases hTN : T ∈ N
    · have hdvdL : g T ∣ L := Finset.dvd_lcm hTN
      simp only [hTN, true_and]
      exact Nat.dvd_add_left hdvdL
    · simp [hTN]
  · intro Q hQ ⟨KQ, hKQ⟩
    apply Finset.lcm_dvd
    intro T hTN
    have hTD : T ∈ D.powerset := (Finset.mem_filter.mp hTN).1
    have hspec_ne : (CollapseSpec P (T : Set (V × V))).Nonempty := (Finset.mem_filter.mp hTN).2
    have hgT := hg T hTD hspec_ne
    let m : ℕ := max KQ Kmax + 1
    let k : ℕ := m * g T
    have hk_ge_Kmax : Kmax ≤ k := le_trans (by omega : Kmax ≤ m) (Nat.le_mul_of_pos_right m hgT.1)
    have hk_ge_KQ : KQ ≤ k := le_trans (by omega : KQ ≤ m) (Nat.le_mul_of_pos_right m hgT.1)
    have hk_in_T : k ∈ CollapseSpec P (T : Set (V × V)) :=
      (hchar T hTD k hk_ge_Kmax).mpr ⟨hTN, dvd_mul_left (g T) m⟩
    have hk_in_0 : k ∈ CollapseSpec P (∅ : Set (V × V)) :=
      collapseSpec_antitone P (Set.empty_subset _) hk_in_T
    have heq := hKQ k hk_ge_KQ
    unfold markedCollapseComplex at heq
    simp only [hk_in_0, ↓reduceIte] at heq
    split_ifs at heq with hkQ_in_0
    simp only [Option.some.injEq] at heq
    have hmem_iff := Finset.ext_iff.mp heq T
    simp only [Finset.mem_filter] at hmem_iff
    have hkQ_in_T : k + Q ∈ CollapseSpec P (T : Set (V × V)) := (hmem_iff.mpr ⟨hTD, hk_in_T⟩).2
    have hdvd_kQ : g T ∣ k + Q := hgT.2.1 (k + Q) hkQ_in_T
    have hdvd_k : g T ∣ k := dvd_mul_left (g T) m
    exact (Nat.dvd_add_right hdvd_k).mp hdvd_kQ

/-- **THEOREM (Exact Facet Reduction):** -/
theorem marked_complex_lcm_eq_lcm_maximal [DecidableEq V] (P : PinnedSystem V R) (D : Finset (V × V))
    (g : Finset (V × V) → ℕ)
    (hg : ∀ T ∈ D.powerset, (CollapseSpec P (T : Set (V × V))).Nonempty →
      IsSetGcd (CollapseSpec P (T : Set (V × V))) (g T)) :
    letI := Classical.decPred (fun T : Finset (V × V) => (CollapseSpec P (T : Set (V × V))).Nonempty)
    let N : Finset (Finset (V × V)) := D.powerset.filter fun T => (CollapseSpec P (T : Set (V × V))).Nonempty
    let MaxN : Finset (Finset (V × V)) := N.filter fun M => ∀ T ∈ N, M ⊆ T → M = T
    N.lcm g = MaxN.lcm g := by
  classical
  let N : Finset (Finset (V × V)) := D.powerset.filter fun T => (CollapseSpec P (T : Set (V × V))).Nonempty
  let MaxN : Finset (Finset (V × V)) := N.filter fun M => ∀ T ∈ N, M ⊆ T → M = T
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro S hSN
    have hex_max : ∃ M ∈ MaxN, S ⊆ M := by
      let above := N.filter (fun T => S ⊆ T)
      have habove_ne : above.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hSN, Finset.Subset.rfl⟩⟩
      obtain ⟨M, hMab, hMmax⟩ := above.exists_max_image Finset.card habove_ne
      have hMN : M ∈ N := (Finset.mem_filter.mp hMab).1
      have hSM : S ⊆ M := (Finset.mem_filter.mp hMab).2
      refine ⟨M, Finset.mem_filter.mpr ⟨hMN, fun T hTN hMT => ?_⟩, hSM⟩
      have hTab : T ∈ above := Finset.mem_filter.mpr ⟨hTN, hSM.trans hMT⟩
      have hcard_le : T.card ≤ M.card := hMmax T hTab
      exact Finset.eq_of_subset_of_card_le hMT hcard_le
    obtain ⟨M, hMmax, hSM⟩ := hex_max
    have hMN : M ∈ N := (Finset.mem_filter.mp hMmax).1
    have hSD := (Finset.mem_filter.mp hSN).1
    have hMD := (Finset.mem_filter.mp hMN).1
    have hdvd_g : g S ∣ g M :=
      collapseSpec_gcd_dvd_of_subset P hSM (hg S hSD (Finset.mem_filter.mp hSN).2)
        (hg M hMD (Finset.mem_filter.mp hMN).2)
    exact dvd_trans hdvd_g (Finset.dvd_lcm hMmax)
  · apply Finset.lcm_dvd
    intro M hMmax
    exact Finset.dvd_lcm (Finset.mem_filter.mp hMmax).1

end MarkedCollapseComplex

/-! ## Section 2: Arbitrary-Order Non-Shortcut Star Family `P_r` (`r ≥ 2`) & Matched Control `(P_r, P'_r)` -/

section StarObstructionFamily

/-- Vertex type for the non-shortcut star family `P_r` (`r ≥ 2`):
one hub `hub`, `r` free satellites `sat i`, and `4` antipodal pins `pin i q` per satellite. -/
inductive StarVert (r : ℕ) where
  | hub : StarVert r
  | sat (i : Fin r) : StarVert r
  | pin (i : Fin r) (q : Fin 4) : StarVert r
  deriving DecidableEq

/-- Antipodal sign vectors `u^(i), -u^(i), v^(i), -v^(i) ∈ {-1, +1}^{2r}` on coordinate pair `j : Fin r`,
slot `s : Fin 2` (`0` = primary, `1` = auxiliary). Setting `flipped = false` gives `P_r` (`C_D = 2ℕ₊`);
setting `flipped = true` flips pair `0` on satellite `r-1`, giving matched control `P'_r` (`C_D = ℕ₊`). -/
def starSign (r : ℕ) (flipped : Bool) (i : Fin r) (q : Fin 4) (j : Fin r) (s : Fin 2) : ℤ :=
  let baseU : ℤ :=
    if j.1 = i.1 then 1
    else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -1
    else if i.1 + 1 = r ∧ j.1 = 0 then (if flipped then -1 else 1)
    else if s.1 = 0 then 1 else -1
  let baseV : ℤ :=
    if j.1 = i.1 then (if s.1 = 0 then 1 else -1)
    else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then (if s.1 = 0 then -1 else 1)
    else if i.1 + 1 = r ∧ j.1 = 0 then
      if flipped then (if s.1 = 0 then -1 else 1) else (if s.1 = 0 then 1 else -1)
    else if s.1 = 0 then -1 else 1
  match q.1 with
  | 0 => baseU
  | 1 => -baseU
  | 2 => baseV
  | _ => -baseV

theorem starSign_abs_one (r : ℕ) (flipped : Bool) (i : Fin r) (q : Fin 4) (j : Fin r) (s : Fin 2) :
    starSign r flipped i q j s = 1 ∨ starSign r flipped i q j s = -1 := by
  unfold starSign
  rcases q with ⟨qv, hq⟩
  interval_cases qv <;> dsimp only <;>
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Corner pin coordinate `(1 - sign) / 2 ∈ {0, 1}` corresponding to `starSign`. -/
def starPinCoord (r : ℕ) (flipped : Bool) (i : Fin r) (q : Fin 4) (c : Fin (2 * r)) : ℕ :=
  let j : Fin r := ⟨c.1 / 2, by omega⟩
  let s : Fin 2 := ⟨c.1 % 2, by omega⟩
  if starSign r flipped i q j s = 1 then 0 else 1

theorem starPinCoord_cast (r : ℕ) (flipped : Bool) (i : Fin r) (q : Fin 4) (c : Fin (2 * r)) :
    (starPinCoord r flipped i q c : ℤ) =
      if starSign r flipped i q ⟨c.1 / 2, by omega⟩ ⟨c.1 % 2, by omega⟩ = 1 then 0 else 1 := by
  unfold starPinCoord; dsimp only; split_ifs <;> rfl

theorem starSign_one_eq_neg_zero (r : ℕ) (flipped : Bool) (i j : Fin r) (s : Fin 2) :
    starSign r flipped i ⟨1, by omega⟩ j s = - starSign r flipped i ⟨0, by omega⟩ j s := rfl

theorem starSign_three_eq_neg_two (r : ℕ) (flipped : Bool) (i j : Fin r) (s : Fin 2) :
    starSign r flipped i ⟨3, by omega⟩ j s = - starSign r flipped i ⟨2, by omega⟩ j s := rfl

theorem starSign_two_pair_sum_zero (r : ℕ) (flipped : Bool) (i j : Fin r) :
    starSign r flipped i ⟨2, by omega⟩ j ⟨0, by omega⟩ +
    starSign r flipped i ⟨2, by omega⟩ j ⟨1, by omega⟩ = 0 := by
  by_cases h1 : j.1 = i.1
  · simp [starSign, h1]
  · by_cases h2 : i.1 + 1 < r ∧ j.1 = i.1 + 1
    · simp [starSign, h2]
    · by_cases h3 : i.1 + 1 = r ∧ j.1 = 0
      · have h0i : (0 : ℕ) ≠ i.1 := by omega
        cases flipped <;> simp [starSign, h3, h0i]
      · simp [starSign, h1, h2, h3]

theorem starSign_zero_pair_sum (r : ℕ) (flipped : Bool) (i j : Fin r) :
    starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ +
    starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩ =
      if j.1 = i.1 then 2
      else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -2
      else if i.1 + 1 = r ∧ j.1 = 0 then (if flipped then -2 else 2)
      else 0 := by
  by_cases h1 : j.1 = i.1
  · simp [starSign, h1]
  · by_cases h2 : i.1 + 1 < r ∧ j.1 = i.1 + 1
    · simp [starSign, h2]
    · by_cases h3 : i.1 + 1 = r ∧ j.1 = 0
      · have h0i : (0 : ℕ) ≠ i.1 := by omega
        cases flipped <;> simp [starSign, h3, h0i]
      · simp [starSign, h1, h2, h3]

theorem starSign_antipodal_comb (r : ℕ) (flipped : Bool) (i j : Fin r) (a b : ℤ) :
    (starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ * a +
     starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩ * b) +
    (starSign r flipped i ⟨2, by omega⟩ j ⟨0, by omega⟩ * a +
     starSign r flipped i ⟨2, by omega⟩ j ⟨1, by omega⟩ * b) =
      if j.1 = i.1 then 2 * a
      else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * a)
      else if i.1 + 1 = r ∧ j.1 = 0 then (if flipped then -(2 * a) else 2 * a)
      else 0 := by
  by_cases h1 : j.1 = i.1
  · simp [starSign, h1]; ring
  · by_cases h2 : i.1 + 1 < r ∧ j.1 = i.1 + 1
    · simp [starSign, h2]; ring
    · by_cases h3 : i.1 + 1 = r ∧ j.1 = 0
      · have h0i : (0 : ℕ) ≠ i.1 := by omega
        cases flipped <;> simp [starSign, h3, h0i] <;> ring
      · simp [starSign, h1, h2, h3]; ring

/-- Finite `PinnedSystem` for the non-shortcut star family `P_r` (`flipped = false`)
and its matched control `P'_r` (`flipped = true`). -/
def starSystem (r : ℕ) (flipped : Bool) : PinnedSystem (StarVert r) (2 * r) where
  beta := fun _ => 1
  isPin := fun
    | .pin _ _ => True
    | _ => False
  pinVal := fun v c =>
    match v with
    | .pin i q => starPinCoord r flipped i q c
    | _ => 0
  pinVal_le := fun v c _ => by
    cases v with
    | pin i q => dsimp [starPinCoord]; split_ifs <;> omega
    | _ => simp
  edgeCap := fun u v =>
    match u, v with
    | .hub, .sat _ => some 2
    | .sat _, .hub => some 2
    | .sat i, .pin i' _ => if i = i' then some r else none
    | .pin i' _, .sat i => if i = i' then some r else none
    | _, _ => none

/-- Designated star edge set `D_r = {(hub, sat i) | i : Fin r}` (size `r`, no shortcuts; `min_free_deg ≥ 3` for `r ≥ 3`). -/
def starDesignated (r : ℕ) : Set (StarVert r × StarVert r) :=
  {e | ∃ i : Fin r, e = (.hub, .sat i)}

/-- Key antipodal hyperplane identity on `[0, k]^{2r}`:
`|x_c - k * pin_c| = (k + sign_c * (2*x_c - k)) / 2`. -/
theorem two_mul_abs_pin_coord (k x : ℤ) (hx0 : 0 ≤ x) (hxk : x ≤ k) (sg : ℤ)
    (hsg : sg = 1 ∨ sg = -1) :
    2 * |x - k * (if sg = 1 then (0 : ℤ) else 1)| = k + sg * (2 * x - k) := by
  rcases hsg with rfl | rfl
  · simp only [↓reduceIte, mul_zero, sub_zero, one_mul, abs_of_nonneg hx0]; ring
  · simp only [show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte, mul_one]
    have hle : x - k ≤ 0 := by omega
    rw [abs_of_nonpos hle]; ring

/-- Pairing helper: sum over `c : Fin (2 * r)` splits cleanly into `∑ j : Fin r, (term(2j) + term(2j+1))`. -/
theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (r : ℕ) (F : Fin (2 * r) → α) :
    ∑ c : Fin (2 * r), F c =
      ∑ j : Fin r, (F ⟨2 * j.1, by omega⟩ + F ⟨2 * j.1 + 1, by omega⟩) := by
  let e : Fin r × Fin 2 ≃ Fin (2 * r) :=
    { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun c => (⟨c.1 / 2, by omega⟩, ⟨c.1 % 2, by omega⟩)
      left_inv := fun ⟨j, s⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
      right_inv := fun c => by
        apply Fin.ext; dsimp only; omega }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Exact inner product identity for `u^(i)` and `v^(i)`:
`starSign i 0 j 0 + starSign i 0 j 1 + starSign i 2 j 0 + starSign i 2 j 1` isolates the exact
chain relation `y_i - y_{i+1}` (for `i < r-1`) or `y_{r-1} ± y_0` (for `i = r-1`)! -/
theorem star_antipodal_sum_identity (r : ℕ) (hr : 2 ≤ r) (flipped : Bool) (i : Fin r)
    (x : Fin (2 * r) → ℤ) (k : ℤ) :
    let y : Fin r → ℤ := fun j => 2 * x ⟨2 * j.1, by omega⟩ - k
    let y' : Fin r → ℤ := fun j => 2 * x ⟨2 * j.1 + 1, by omega⟩ - k
    (∑ j : Fin r, (starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ * y j +
                   starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩ * y' j)) +
    (∑ j : Fin r, (starSign r flipped i ⟨2, by omega⟩ j ⟨0, by omega⟩ * y j +
                   starSign r flipped i ⟨2, by omega⟩ j ⟨1, by omega⟩ * y' j)) =
      if h : i.1 + 1 < r then 2 * (y i - y ⟨i.1 + 1, h⟩)
      else if flipped then 2 * (y i - y ⟨0, by omega⟩)
      else 2 * (y i + y ⟨0, by omega⟩) := by
  intro y y'
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin r,
      (starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ * y j +
       starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩ * y' j) +
      (starSign r flipped i ⟨2, by omega⟩ j ⟨0, by omega⟩ * y j +
       starSign r flipped i ⟨2, by omega⟩ j ⟨1, by omega⟩ * y' j) =
      if j.1 = i.1 then 2 * y j
      else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * y j)
      else if i.1 + 1 = r ∧ j.1 = 0 then (if flipped then -(2 * y j) else 2 * y j)
      else 0 := fun j => starSign_antipodal_comb r flipped i j (y j) (y' j)
  simp_rw [hterm]
  by_cases hi : i.1 + 1 < r
  · have hne : (⟨i.1 + 1, hi⟩ : Fin r) ≠ i := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hsplit : ∑ j : Fin r,
        (if j.1 = i.1 then 2 * y j
         else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * y j)
         else if i.1 + 1 = r ∧ j.1 = 0 then (if flipped then -(2 * y j) else 2 * y j)
         else 0) =
        ∑ j : Fin r, ((if j = i then 2 * y j else 0) +
                      (if j = ⟨i.1 + 1, hi⟩ then -(2 * y j) else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · rw [hji]; simp [hne.symm]
      · have hji_v : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
        by_cases hj2 : j = ⟨i.1 + 1, hi⟩
        · rw [hj2]; simp [hi, hne]
        · have hj2_v : j.1 ≠ i.1 + 1 := fun h => hj2 (Fin.ext h)
          have h3 : ¬ (i.1 + 1 = r ∧ j.1 = 0) := by omega
          simp [hji, hji_v, hj2, hj2_v, h3]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi, ↓reduceDIte]
    ring
  · have hir : i.1 + 1 = r := by have := i.isLt; omega
    have hne0 : (⟨0, by omega⟩ : Fin r) ≠ i := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hsplit : ∑ j : Fin r,
        (if j.1 = i.1 then 2 * y j
         else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * y j)
         else if i.1 + 1 = r ∧ j.1 = 0 then (if flipped then -(2 * y j) else 2 * y j)
         else 0) =
        ∑ j : Fin r, ((if j = i then 2 * y j else 0) +
                      (if j = ⟨0, by omega⟩ then (if flipped then -(2 * y j) else 2 * y j) else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · rw [hji]; simp [hne0.symm]
      · have hji_v : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
        by_cases hj0 : j = ⟨0, by omega⟩
        · rw [hj0]; simp [hne0, hir, show (0 : ℕ) ≠ i.1 by omega]
        · have hj0_v : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
          simp [hji, hji_v, hj0, hj0_v, hi]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hi, ↓reduceDIte]
    cases flipped <;> simp <;> ring

/-- Helper: verify that a uniform pair-assignment `x (2j) = x (2j+1) = val j * k` with `val j ∈ {0, 1}`
satisfies all 4 pin edges at satellite `i` whenever the pair relation holds! -/
theorem star_pin_ok_of_pair_rel (r : ℕ) (hr : 2 ≤ r) (flipped : Bool) (i : Fin r) (k : ℕ)
    (val : Fin r → ℤ) (hval01 : ∀ j, val j = 0 ∨ val j = 1)
    (hrel : if h : i.1 + 1 < r then val i = val ⟨i.1 + 1, h⟩
            else if flipped then val i = val ⟨0, by omega⟩
            else val i + val ⟨0, by omega⟩ = 1) :
    let x : Fin (2 * r) → ℤ := fun c => val ⟨c.1 / 2, by omega⟩ * (k : ℤ)
    ∀ q : Fin 4,
      (∑ c : Fin (2 * r), |x c - (k : ℤ) * (starPinCoord r flipped i q c : ℤ)|) ≤ (k : ℤ) * (r : ℤ) := by
  intro x q
  suffices h2 : 2 * (∑ c : Fin (2 * r), |x c - (k : ℤ) * (starPinCoord r flipped i q c : ℤ)|) =
      2 * ((k : ℤ) * (r : ℤ)) by linarith
  rw [Finset.mul_sum]
  have hterm : ∀ c : Fin (2 * r),
      2 * |x c - (k : ℤ) * (starPinCoord r flipped i q c : ℤ)| =
        (k : ℤ) + starSign r flipped i q ⟨c.1 / 2, by omega⟩ ⟨c.1 % 2, by omega⟩ * (2 * x c - (k : ℤ)) := by
    intro c
    have hv := hval01 ⟨c.1 / 2, by omega⟩
    have hx0 : 0 ≤ x c := by dsimp [x]; rcases hv with h | h <;> rw [h] <;> omega
    have hxk : x c ≤ (k : ℤ) := by dsimp [x]; rcases hv with h | h <;> rw [h] <;> omega
    rw [starPinCoord_cast]
    exact two_mul_abs_pin_coord (k : ℤ) (x c) hx0 hxk _ (starSign_abs_one _ _ _ _ _ _)
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  suffices hzero : ∑ c : Fin (2 * r),
      starSign r flipped i q ⟨c.1 / 2, by omega⟩ ⟨c.1 % 2, by omega⟩ * (2 * x c - (k : ℤ)) = 0 by
    rw [hzero, add_zero]; push_cast; ring
  rw [sum_fin_two_mul]
  have hsimp : ∀ j : Fin r,
      (starSign r flipped i q ⟨(2 * j.1) / 2, by omega⟩ ⟨(2 * j.1) % 2, by omega⟩ *
          (2 * x ⟨2 * j.1, by omega⟩ - (k : ℤ)) +
       starSign r flipped i q ⟨(2 * j.1 + 1) / 2, by omega⟩ ⟨(2 * j.1 + 1) % 2, by omega⟩ *
          (2 * x ⟨2 * j.1 + 1, by omega⟩ - (k : ℤ))) =
      (starSign r flipped i q j ⟨0, by omega⟩ + starSign r flipped i q j ⟨1, by omega⟩) *
        ((2 * val j - 1) * (k : ℤ)) := by
    intro j
    have hd0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
    have hm0 : (⟨(2 * j.1) % 2, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
    have hm1 : (⟨(2 * j.1 + 1) % 2, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
    dsimp only [x]
    rw [hd0, hm0, hd1, hm1]
    ring
  simp_rw [hsimp]
  -- Core helper for `q = 0` (`u^(i)`):
  have hq0 : ∑ j : Fin r,
      (starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ +
       starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩) * ((2 * val j - 1) * (k : ℤ)) = 0 := by
    have hu : ∀ j : Fin r,
        (starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ +
         starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩) * ((2 * val j - 1) * (k : ℤ)) =
        if j.1 = i.1 then 2 * ((2 * val j - 1) * (k : ℤ))
        else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * ((2 * val j - 1) * (k : ℤ)))
        else if i.1 + 1 = r ∧ j.1 = 0 then
          (if flipped then -(2 * ((2 * val j - 1) * (k : ℤ))) else 2 * ((2 * val j - 1) * (k : ℤ)))
        else 0 := by
      intro j
      rw [starSign_zero_pair_sum]
      by_cases h1 : j.1 = i.1
      · simp [h1]
      · by_cases h2 : i.1 + 1 < r ∧ j.1 = i.1 + 1
        · simp [h2]
        · by_cases h3 : i.1 + 1 = r ∧ j.1 = 0
          · have h0i : (0 : ℕ) ≠ i.1 := by omega
            cases flipped <;> simp [h3, h0i]
          · simp [h1, h2, h3]
    simp_rw [hu]
    by_cases hi : i.1 + 1 < r
    · simp only [hi, ↓reduceDIte] at hrel
      have hne : (⟨i.1 + 1, hi⟩ : Fin r) ≠ i := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hsplit : ∑ j : Fin r,
          (if j.1 = i.1 then 2 * ((2 * val j - 1) * (k : ℤ))
           else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * ((2 * val j - 1) * (k : ℤ)))
           else if i.1 + 1 = r ∧ j.1 = 0 then
             (if flipped then -(2 * ((2 * val j - 1) * (k : ℤ))) else 2 * ((2 * val j - 1) * (k : ℤ)))
           else 0) =
          ∑ j : Fin r, ((if j = i then 2 * ((2 * val j - 1) * (k : ℤ)) else 0) +
                        (if j = ⟨i.1 + 1, hi⟩ then -(2 * ((2 * val j - 1) * (k : ℤ))) else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · rw [hji]; simp [hne.symm]
        · have hji_v : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          by_cases hj2 : j = ⟨i.1 + 1, hi⟩
          · rw [hj2]; simp [hi, hne]
          · have hj2_v : j.1 ≠ i.1 + 1 := fun h => hj2 (Fin.ext h)
            have h3 : ¬ (i.1 + 1 = r ∧ j.1 = 0) := by omega
            simp [hji, hji_v, hj2, hj2_v, h3]
      rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hrel]
      ring
    · have hir : i.1 + 1 = r := by have := i.isLt; omega
      simp only [hi, ↓reduceDIte] at hrel
      have h0i : (⟨0, by omega⟩ : Fin r) ≠ i := by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hsplit : ∑ j : Fin r,
          (if j.1 = i.1 then 2 * ((2 * val j - 1) * (k : ℤ))
           else if i.1 + 1 < r ∧ j.1 = i.1 + 1 then -(2 * ((2 * val j - 1) * (k : ℤ)))
           else if i.1 + 1 = r ∧ j.1 = 0 then
             (if flipped then -(2 * ((2 * val j - 1) * (k : ℤ))) else 2 * ((2 * val j - 1) * (k : ℤ)))
           else 0) =
          ∑ j : Fin r, ((if j = i then 2 * ((2 * val j - 1) * (k : ℤ)) else 0) +
                        (if j = ⟨0, by omega⟩ then
                          (if flipped then -(2 * ((2 * val j - 1) * (k : ℤ))) else 2 * ((2 * val j - 1) * (k : ℤ)))
                         else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · rw [hji]; simp [h0i.symm]
        · have hji_v : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
          by_cases hj0 : j = ⟨0, by omega⟩
          · rw [hj0]; simp [h0i, hir, show (0 : ℕ) ≠ i.1 by omega]
          · have hj0_v : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
            simp [hji, hji_v, hj0, hj0_v, hi]
      rw [hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases flipped
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢; nlinarith
      · simp only [↓reduceIte] at hrel ⊢; rw [hrel]; ring
  rcases q with ⟨qv, hq⟩
  interval_cases qv
  · exact hq0
  · have hneg : ∀ j : Fin r,
        (starSign r flipped i ⟨1, by omega⟩ j ⟨0, by omega⟩ +
         starSign r flipped i ⟨1, by omega⟩ j ⟨1, by omega⟩) * ((2 * val j - 1) * (k : ℤ)) =
        -((starSign r flipped i ⟨0, by omega⟩ j ⟨0, by omega⟩ +
           starSign r flipped i ⟨0, by omega⟩ j ⟨1, by omega⟩) * ((2 * val j - 1) * (k : ℤ))) := by
      intro j; rw [starSign_one_eq_neg_zero, starSign_one_eq_neg_zero]; ring
    simp_rw [hneg, Finset.sum_neg_distrib, hq0, neg_zero]
  · apply Finset.sum_eq_zero; intro j _
    rw [starSign_two_pair_sum_zero, zero_mul]
  · apply Finset.sum_eq_zero; intro j _
    have h3 : starSign r flipped i ⟨3, by omega⟩ j ⟨0, by omega⟩ +
              starSign r flipped i ⟨3, by omega⟩ j ⟨1, by omega⟩ = 0 := by
      rw [starSign_three_eq_neg_two, starSign_three_eq_neg_two, ← neg_add, starSign_two_pair_sum_zero, neg_zero]
    rw [h3, zero_mul]

/-- **THEOREM (Arbitrary-Order Non-Shortcut Star Family `P_r` — Full Set Collapse iff `2 ∣ k`):**
For EVERY `r ≥ 2` and EVERY `k ≥ 1`, all `r` designated star edges of `P_r` collapse simultaneously
at scale `k` **if and only if** `2 ∣ k`! -/
theorem star_family_P_full_collapse_iff_even (r : ℕ) (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    k ∈ CollapseSpec (starSystem r false) (starDesignated r) ↔ 2 ∣ k := by
  constructor
  · rintro ⟨_, f, hf, hcoll⟩
    let x : Fin (2 * r) → ℤ := f .hub
    let y : Fin r → ℤ := fun j => 2 * x ⟨2 * j.1, by omega⟩ - (k : ℤ)
    let y' : Fin r → ℤ := fun j => 2 * x ⟨2 * j.1 + 1, by omega⟩ - (k : ℤ)
    have hsat_eq : ∀ i : Fin r, f (.sat i) = x := fun i => (hcoll (.hub, .sat i) ⟨i, rfl⟩).symm
    have hdot_zero : ∀ (i : Fin r) (q : Fin 4),
        (∑ j : Fin r, (starSign r false i q j ⟨0, by omega⟩ * y j +
                       starSign r false i q j ⟨1, by omega⟩ * y' j)) ≤ 0 := by
      intro i q
      have hedge : (starSystem r false).edgeCap (.sat i) (.pin i q) = some r := by
        dsimp [starSystem]; simp
      have hdist : outDist f (.sat i) (.pin i q) ≤ (k : ℤ) * (r : ℤ) := hf.2.2 _ _ _ hedge
      have h2le : 2 * outDist f (.sat i) (.pin i q) ≤ 2 * ((k : ℤ) * (r : ℤ)) := by linarith
      unfold outDist at h2le
      rw [Finset.mul_sum] at h2le
      have hterm : ∀ c : Fin (2 * r),
          2 * |f (.sat i) c - f (.pin i q) c| =
            (k : ℤ) + starSign r false i q ⟨c.1 / 2, by omega⟩ ⟨c.1 % 2, by omega⟩ * (2 * x c - (k : ℤ)) := by
        intro c
        have hbox := hf.1 (.sat i) c
        have hpin := hf.2.1 (.pin i q) trivial c
        have hsx : f (.sat i) c = x c := congrFun (hsat_eq i) c
        rw [hsx, hpin]
        dsimp [starSystem] at hbox ⊢
        have hx0 : 0 ≤ x c := by rw [← hsx]; exact hbox.1
        have hxk : x c ≤ (k : ℤ) := by rw [← hsx]; linarith [hbox.2]
        rw [starPinCoord_cast]
        exact two_mul_abs_pin_coord (k : ℤ) (x c) hx0 hxk _ (starSign_abs_one _ _ _ _ _ _)
      simp_rw [hterm] at h2le
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h2le
      have hsum_le : ∑ c : Fin (2 * r),
          starSign r false i q ⟨c.1 / 2, by omega⟩ ⟨c.1 % 2, by omega⟩ * (2 * x c - (k : ℤ)) ≤ 0 := by
        push_cast at h2le; linarith
      rw [sum_fin_two_mul] at hsum_le
      have hcongr : (∑ j : Fin r, (starSign r false i q j ⟨0, by omega⟩ * y j +
                     starSign r false i q j ⟨1, by omega⟩ * y' j)) =
          ∑ j : Fin r,
            (starSign r false i q ⟨(2 * j.1) / 2, by omega⟩ ⟨(2 * j.1) % 2, by omega⟩ *
               (2 * x ⟨2 * j.1, by omega⟩ - (k : ℤ)) +
             starSign r false i q ⟨(2 * j.1 + 1) / 2, by omega⟩ ⟨(2 * j.1 + 1) % 2, by omega⟩ *
               (2 * x ⟨2 * j.1 + 1, by omega⟩ - (k : ℤ))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hd0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
        have hm0 : (⟨(2 * j.1) % 2, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
        have hm1 : (⟨(2 * j.1 + 1) % 2, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hd0, hm0, hd1, hm1]
      rw [hcongr]; exact hsum_le
    have hdot_eq0 : ∀ (i : Fin r),
        (∑ j : Fin r, (starSign r false i ⟨0, by omega⟩ j ⟨0, by omega⟩ * y j +
                       starSign r false i ⟨0, by omega⟩ j ⟨1, by omega⟩ * y' j)) = 0 ∧
        (∑ j : Fin r, (starSign r false i ⟨2, by omega⟩ j ⟨0, by omega⟩ * y j +
                       starSign r false i ⟨2, by omega⟩ j ⟨1, by omega⟩ * y' j)) = 0 := by
      intro i
      have h0 := hdot_zero i ⟨0, by omega⟩
      have h1 := hdot_zero i ⟨1, by omega⟩
      have h2 := hdot_zero i ⟨2, by omega⟩
      have h3 := hdot_zero i ⟨3, by omega⟩
      have h1neg : (∑ j : Fin r, (starSign r false i ⟨1, by omega⟩ j ⟨0, by omega⟩ * y j +
                    starSign r false i ⟨1, by omega⟩ j ⟨1, by omega⟩ * y' j)) =
          -(∑ j : Fin r, (starSign r false i ⟨0, by omega⟩ j ⟨0, by omega⟩ * y j +
            starSign r false i ⟨0, by omega⟩ j ⟨1, by omega⟩ * y' j)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [starSign_one_eq_neg_zero, starSign_one_eq_neg_zero]; ring
      have h3neg : (∑ j : Fin r, (starSign r false i ⟨3, by omega⟩ j ⟨0, by omega⟩ * y j +
                    starSign r false i ⟨3, by omega⟩ j ⟨1, by omega⟩ * y' j)) =
          -(∑ j : Fin r, (starSign r false i ⟨2, by omega⟩ j ⟨0, by omega⟩ * y j +
            starSign r false i ⟨2, by omega⟩ j ⟨1, by omega⟩ * y' j)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [starSign_three_eq_neg_two, starSign_three_eq_neg_two]; ring
      constructor <;> linarith
    have hstep : ∀ (i : Fin r) (hi : i.1 + 1 < r), y i = y ⟨i.1 + 1, hi⟩ := by
      intro i hi
      have hid := star_antipodal_sum_identity r hr false i x (k : ℤ)
      dsimp only at hid
      rw [(hdot_eq0 i).1, (hdot_eq0 i).2, zero_add] at hid
      simp only [hi, ↓reduceDIte] at hid
      linarith
    have hlast : y ⟨r - 1, by omega⟩ + y ⟨0, by omega⟩ = 0 := by
      have hid := star_antipodal_sum_identity r hr false ⟨r - 1, by omega⟩ x (k : ℤ)
      dsimp only at hid
      rw [(hdot_eq0 ⟨r - 1, by omega⟩).1, (hdot_eq0 ⟨r - 1, by omega⟩).2, zero_add] at hid
      have hnot : ¬ (r - 1 + 1 < r) := by omega
      simp only [hnot, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] at hid
      linarith
    have hall_eq : ∀ (m : ℕ) (hm : m < r), y ⟨m, hm⟩ = y ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hst := hstep ⟨m, by omega⟩ hm
        linarith
    have hy0_zero : y ⟨0, by omega⟩ = 0 := by
      have heq := hall_eq (r - 1) (by omega)
      linarith
    dsimp [y] at hy0_zero
    have h2k : (2 : ℤ) * x ⟨0, by omega⟩ = (k : ℤ) := by linarith
    have hx0_nn : 0 ≤ x ⟨0, by omega⟩ := (hf.1 .hub ⟨0, by omega⟩).1
    refine ⟨(x ⟨0, by omega⟩).toNat, ?_⟩
    omega
  · rintro ⟨q, rfl⟩
    refine ⟨hk, fun v c => match v with
      | .pin i pq => (2 * q : ℤ) * (starPinCoord r false i pq c : ℤ)
      | _ => (q : ℤ), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro v c
        cases v with
        | hub => dsimp [starSystem]; omega
        | sat _ => dsimp [starSystem]; omega
        | pin i pq =>
          dsimp [starSystem, starPinCoord]
          split_ifs <;> omega
      · intro v hv c
        cases v with
        | hub => exact hv.elim
        | sat _ => exact hv.elim
        | pin i pq => dsimp [starSystem]
      · intro u v cap hcap
        cases u <;> cases v <;> dsimp [starSystem] at hcap
        · cases hcap
        · cases hcap; simp
        · cases hcap
        · cases hcap; simp
        · cases hcap
        · rename_i i i' pq
          split_ifs at hcap with hieq
          subst hieq; cases hcap
          have hterm : ∀ c : Fin (2 * r),
              |(q : ℤ) - (2 * q : ℤ) * (starPinCoord r false i pq c : ℤ)| = (q : ℤ) := by
            intro c; rw [starPinCoord_cast]; split_ifs
            · simp only [mul_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg q)]
            · simp only [mul_one]
              rw [show (q : ℤ) - (2 * q : ℤ) = -(q : ℤ) by ring, abs_neg,
                  abs_of_nonneg (Int.natCast_nonneg q)]
          simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; linarith
        · cases hcap
        · rename_i i' pq i
          split_ifs at hcap with hieq
          subst hieq; cases hcap
          have hterm : ∀ c : Fin (2 * r),
              |(2 * q : ℤ) * (starPinCoord r false i pq c : ℤ) - (q : ℤ)| = (q : ℤ) := by
            intro c; rw [starPinCoord_cast]; split_ifs
            · simp only [mul_zero, zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg q)]
            · simp only [mul_one]
              rw [show (2 * q : ℤ) - (q : ℤ) = (q : ℤ) by ring, abs_of_nonneg (Int.natCast_nonneg q)]
          simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          push_cast; linarith
        · cases hcap
    · intro e ⟨i, he⟩; subst he; rfl

/-- **THEOREM (Arbitrary-Order Star Family — ALL Proper Subsets Collapse at ALL Scales `k ≥ 1`):**
For EVERY `r ≥ 2`, BOTH `P_r` (`flipped = false`) and `P'_r` (`flipped = true`), every omitted
edge `m : Fin r`, and every `k ≥ 1`, `D \ {(hub, sat m)}` collapses at scale `k`! -/
theorem star_family_proper_subset_all_scales (r : ℕ) (hr : 2 ≤ r) (flipped : Bool)
    (m : Fin r) {k : ℕ} (hk : 1 ≤ k) :
    k ∈ CollapseSpec (starSystem r flipped) (starDesignated r \ {(.hub, .sat m)}) := by
  by_cases hfl : flipped = true
  · subst hfl
    refine ⟨hk, fun v c => match v with
      | .pin i pq => (k : ℤ) * (starPinCoord r true i pq c : ℤ)
      | _ => (k : ℤ), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro v c; cases v <;> dsimp [starSystem, starPinCoord] <;> try (split_ifs <;> omega)
        all_goals omega
      · intro v hv c; cases v <;> first | exact hv.elim | rfl
      · intro u v cap hcap
        cases u <;> cases v <;> dsimp [starSystem] at hcap
        · cases hcap
        · cases hcap; simp
        · cases hcap
        · cases hcap; simp
        · cases hcap
        · rename_i i i' pq
          split_ifs at hcap with hieq
          subst hieq; cases hcap
          have := star_pin_ok_of_pair_rel r hr true i k (fun _ => 1) (fun _ => Or.inr rfl)
            (by by_cases h1 : i.1 + 1 < r <;> simp [h1]) pq
          simpa using this
        · cases hcap
        · rename_i i' pq i
          split_ifs at hcap with hieq
          subst hieq; cases hcap
          have hsym : ∀ c : Fin (2 * r),
              |(k : ℤ) * (starPinCoord r true i pq c : ℤ) - (k : ℤ)| =
              |(k : ℤ) - (k : ℤ) * (starPinCoord r true i pq c : ℤ)| := fun c => abs_sub_comm _ _
          simp_rw [hsym]
          have := star_pin_ok_of_pair_rel r hr true i k (fun _ => 1) (fun _ => Or.inr rfl)
            (by by_cases h1 : i.1 + 1 < r <;> simp [h1]) pq
          simpa using this
        · cases hcap
    · intro e ⟨⟨i, he⟩, _⟩; subst he; rfl
  · have hflf : flipped = false := Bool.eq_false_iff.mpr hfl
    subst hflf
    let valZ : Fin r → ℤ := fun j => if j.1 ≤ m.1 then 1 else 0
    let valQ : Fin r → ℤ := fun j => if j.1 < m.1 then 1 else 0
    let f : StarVert r → Fin (2 * r) → ℤ := fun v c =>
      match v with
      | .hub => valZ ⟨c.1 / 2, by omega⟩ * (k : ℤ)
      | .sat i => (if i = m then valQ ⟨c.1 / 2, by omega⟩ else valZ ⟨c.1 / 2, by omega⟩) * (k : ℤ)
      | .pin i pq => (k : ℤ) * (starPinCoord r false i pq c : ℤ)
    have hZ01 : ∀ j, valZ j = 0 ∨ valZ j = 1 := fun j => by dsimp [valZ]; split_ifs <;> simp
    have hQ01 : ∀ j, valQ j = 0 ∨ valQ j = 1 := fun j => by dsimp [valQ]; split_ifs <;> simp
    have hQ_rel : if h : m.1 + 1 < r then valQ m = valQ ⟨m.1 + 1, h⟩
                  else if false then valQ m = valQ ⟨0, by omega⟩
                  else valQ m + valQ ⟨0, by omega⟩ = 1 := by
      by_cases h1 : m.1 + 1 < r
      · simp only [h1, ↓reduceDIte, valQ]
        have hb : ¬ (m.1 + 1 < m.1) := by omega
        simp [hb]
      · simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, valQ]
        have hb : (0 : ℕ) < m.1 := by have := m.isLt; omega
        simp [hb]
    have hZ_rel : ∀ i : Fin r, i ≠ m →
                  if h : i.1 + 1 < r then valZ i = valZ ⟨i.1 + 1, h⟩
                  else if false then valZ i = valZ ⟨0, by omega⟩
                  else valZ i + valZ ⟨0, by omega⟩ = 1 := by
      intro i him
      have hneq : i.1 ≠ m.1 := fun h => him (Fin.ext h)
      by_cases h1 : i.1 + 1 < r
      · simp only [h1, ↓reduceDIte, valZ]
        by_cases hle : i.1 ≤ m.1
        · have hle2 : i.1 + 1 ≤ m.1 := by omega
          simp [hle, hle2]
        · have hnle2 : ¬ (i.1 + 1 ≤ m.1) := by omega
          simp [hle, hnle2]
      · simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, valZ]
        have hi_lt := i.isLt; have hm_lt := m.isLt
        have hnle : ¬ (i.1 ≤ m.1) := by omega
        simp [hnle]
    refine ⟨hk, f, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v c
      cases v with
      | hub => dsimp [f, valZ, starSystem]; split_ifs <;> omega
      | sat i => dsimp [f, valZ, valQ, starSystem]; split_ifs <;> omega
      | pin i pq => dsimp [f, starSystem, starPinCoord]; split_ifs <;> omega
    · intro v hv c
      cases v with
      | hub => exact hv.elim
      | sat _ => exact hv.elim
      | pin i pq => rfl
    · intro u v cap hcap
      have hZQ : (∑ c : Fin (2 * r), |valZ ⟨c.1 / 2, by omega⟩ * (k : ℤ) - valQ ⟨c.1 / 2, by omega⟩ * (k : ℤ)|) ≤ (k : ℤ) * 2 := by
        rw [sum_fin_two_mul]
        have hterm : ∀ j : Fin r,
            (|valZ ⟨(2 * j.1) / 2, by omega⟩ * (k : ℤ) - valQ ⟨(2 * j.1) / 2, by omega⟩ * (k : ℤ)| +
             |valZ ⟨(2 * j.1 + 1) / 2, by omega⟩ * (k : ℤ) - valQ ⟨(2 * j.1 + 1) / 2, by omega⟩ * (k : ℤ)|) =
            if j = m then 2 * (k : ℤ) else 0 := by
          intro j
          have hd0 : (⟨(2 * j.1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
          have hd1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
          rw [hd0, hd1]; dsimp [valZ, valQ]
          by_cases hjm : j = m
          · subst hjm
            simp only [le_refl, ↓reduceIte, lt_irrefl, one_mul, zero_mul, sub_zero,
              abs_of_nonneg (Int.natCast_nonneg k)]
            ring
          · have hneq : j.1 ≠ m.1 := fun h => hjm (Fin.ext h)
            by_cases hlt : j.1 < m.1
            · have hle : j.1 ≤ m.1 := by omega
              simp [hjm, hlt, hle]
            · have hnle : ¬ (j.1 ≤ m.1) := by omega
              simp [hjm, hlt, hnle]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      cases u <;> cases v <;> dsimp [starSystem] at hcap
      · cases hcap
      · rename_i i; cases hcap; dsimp [f]
        by_cases him : i = m
        · simp only [him, ↓reduceIte]; exact hZQ
        · simp [him]
      · cases hcap
      · rename_i i; cases hcap; dsimp [f]
        by_cases him : i = m
        · simp only [him, ↓reduceIte]
          have hsym : ∀ c : Fin (2 * r),
              |valQ ⟨c.1 / 2, by omega⟩ * (k : ℤ) - valZ ⟨c.1 / 2, by omega⟩ * (k : ℤ)| =
              |valZ ⟨c.1 / 2, by omega⟩ * (k : ℤ) - valQ ⟨c.1 / 2, by omega⟩ * (k : ℤ)| := fun c => abs_sub_comm _ _
          simp_rw [hsym]; exact hZQ
        · simp [him]
      · cases hcap
      · rename_i i i' pq
        split_ifs at hcap with hieq
        subst hieq; cases hcap; dsimp [f]
        by_cases him : i = m
        · subst him; simp only [↓reduceIte]
          exact star_pin_ok_of_pair_rel r hr false i k valQ hQ01 hQ_rel pq
        · simp only [him, ↓reduceIte]
          exact star_pin_ok_of_pair_rel r hr false i k valZ hZ01 (hZ_rel i him) pq
      · cases hcap
      · rename_i i' pq i
        split_ifs at hcap with hieq
        subst hieq; cases hcap; dsimp [f]
        by_cases him : i = m
        · subst him; simp only [↓reduceIte]
          have hsym : ∀ c : Fin (2 * r),
              |(k : ℤ) * (starPinCoord r false i pq c : ℤ) - valQ ⟨c.1 / 2, by omega⟩ * (k : ℤ)| =
              |valQ ⟨c.1 / 2, by omega⟩ * (k : ℤ) - (k : ℤ) * (starPinCoord r false i pq c : ℤ)| := fun c => abs_sub_comm _ _
          simp_rw [hsym]
          exact star_pin_ok_of_pair_rel r hr false i k valQ hQ01 hQ_rel pq
        · simp only [him, ↓reduceIte]
          have hsym : ∀ c : Fin (2 * r),
              |(k : ℤ) * (starPinCoord r false i pq c : ℤ) - valZ ⟨c.1 / 2, by omega⟩ * (k : ℤ)| =
              |valZ ⟨c.1 / 2, by omega⟩ * (k : ℤ) - (k : ℤ) * (starPinCoord r false i pq c : ℤ)| := fun c => abs_sub_comm _ _
          simp_rw [hsym]
          exact star_pin_ok_of_pair_rel r hr false i k valZ hZ01 (hZ_rel i him) pq
      · cases hcap
    · intro e ⟨⟨i, he⟩, hne⟩
      subst he
      have him : i ≠ m := fun h => hne (by subst h; rfl)
      funext c; dsimp [f]; simp [him]

/-- **THEOREM (Matched Control `P'_r` — Full Set Collapses at ALL Scales `k ≥ 1`):** -/
theorem star_family_P_prime_full_collapse_all_scales (r : ℕ) (hr : 2 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    k ∈ CollapseSpec (starSystem r true) (starDesignated r) := by
  refine ⟨hk, fun v c => match v with
    | .pin i pq => (k : ℤ) * (starPinCoord r true i pq c : ℤ)
    | _ => (k : ℤ), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro v c; cases v <;> dsimp [starSystem, starPinCoord] <;> try (split_ifs <;> omega)
      all_goals omega
    · intro v hv c; cases v <;> first | exact hv.elim | rfl
    · intro u v cap hcap
      cases u <;> cases v <;> dsimp [starSystem] at hcap
      · cases hcap
      · cases hcap; simp
      · cases hcap
      · cases hcap; simp
      · cases hcap
      · rename_i i i' pq
        split_ifs at hcap with hieq
        subst hieq; cases hcap
        have := star_pin_ok_of_pair_rel r hr true i k (fun _ => 1) (fun _ => Or.inr rfl)
          (by by_cases h1 : i.1 + 1 < r <;> simp [h1]) pq
        simpa using this
      · cases hcap
      · rename_i i' pq i
        split_ifs at hcap with hieq
        subst hieq; cases hcap
        have hsym : ∀ c : Fin (2 * r),
            |(k : ℤ) * (starPinCoord r true i pq c : ℤ) - (k : ℤ)| =
            |(k : ℤ) - (k : ℤ) * (starPinCoord r true i pq c : ℤ)| := fun c => abs_sub_comm _ _
        simp_rw [hsym]
        have := star_pin_ok_of_pair_rel r hr true i k (fun _ => 1) (fun _ => Or.inr rfl)
          (by by_cases h1 : i.1 + 1 < r <;> simp [h1]) pq
        simpa using this
      · cases hcap
  · intro e ⟨i, he⟩; subst he; rfl

end StarObstructionFamily

/-! ## Section 3: Universal Odd-Cyclic `I_{2k+1}` Edge-Isometry (Uniform for ALL `k ≥ 1`) & `I_5` Non-Uniqueness -/

section OddCyclicUniversalEdgeIsometry

/-- Flip bit `b` of a Boolean hypercube vertex `z : Fin n → Bool`. -/
def flipBit {n : ℕ} (b : Fin n) (z : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = b then !z i else z i

theorem flipBit_involutive {n : ℕ} (b : Fin n) (z : Fin n → Bool) :
    flipBit b (flipBit b z) = z := by
  funext i; unfold flipBit; split_ifs <;> simp

/-- Hamming distance between two vertices of `Q_n`. -/
def hamDist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i ≠ v i).card

/-- Standard `ℓ₁` distance in `ℝ^R`. -/
def l1Real {R : ℕ} (x y : Fin R → ℝ) : ℝ :=
  ∑ j : Fin R, |x j - y j|

theorem l1Real_triangle {R : ℕ} (x y z : Fin R → ℝ) :
    l1Real x z ≤ l1Real x y + l1Real y z := by
  unfold l1Real
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  calc |x j - z j| = |(x j - y j) + (y j - z j)| := by ring_nf
    _ ≤ |x j - y j| + |y j - z j| := abs_add_le _ _

/-- Key cube-contraction lemma: if `f` contracts every unit edge of `Q_n` (`l1Real (f (flip b w)) (f w) ≤ 1`),
then `l1Real (f u) (f v) ≤ hamDist u v` for ALL `u, v : Fin n → Bool`! -/
theorem contraction_le_hamDist {n R : ℕ} (f : (Fin n → Bool) → (Fin R → ℝ))
    (hf : ∀ z (b : Fin n), l1Real (f (flipBit b z)) (f z) ≤ 1)
    (u v : Fin n → Bool) :
    l1Real (f u) (f v) ≤ (hamDist u v : ℝ) := by
  -- Induction on `d = hamDist u v`
  generalize hd : hamDist u v = d
  induction d generalizing u with
  | zero =>
    have huv : u = v := by
      funext i
      by_contra hne
      have hi : i ∈ Finset.univ.filter (fun j => u j ≠ v j) := by simp [hne]
      have hpos : 0 < hamDist u v := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    subst huv
    unfold l1Real; simp
  | succ d ih =>
    unfold hamDist at hd
    have hpos : 0 < (Finset.univ.filter fun i : Fin n => u i ≠ v i).card := by omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    have hbv : u b ≠ v b := (Finset.mem_filter.mp hb).2
    let u' := flipBit b u
    have hdu' : hamDist u' v = d := by
      have hset : (Finset.univ.filter fun i : Fin n => u' i ≠ v i) =
          (Finset.univ.filter fun i : Fin n => u i ≠ v i).erase b := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u', flipBit]
        by_cases hib : i = b
        · subst hib; cases hu : u i <;> cases hv : v i <;> simp_all
        · simp [hib]
      unfold hamDist
      rw [hset, Finset.card_erase_of_mem hb, hd]
      omega
    have h1 : l1Real (f u) (f u') ≤ 1 := by
      have hsym : l1Real (f u) (f u') = l1Real (f (flipBit b u)) (f u) := by
        unfold l1Real; refine Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
      rw [hsym]; exact hf u b
    have h2 : l1Real (f u') (f v) ≤ (d : ℝ) := ih u' hdu'
    calc l1Real (f u) (f v) ≤ l1Real (f u) (f u') + l1Real (f u') (f v) := l1Real_triangle _ _ _
      _ ≤ 1 + (d : ℝ) := by linarith
      _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- **Generic Tight-Interval Isometry Lemma:**
If `(u, v)` is a tight pair (`l1Real (f u) (f v) = hamDist u v`) and unit edge `(z, flipBit b z)` lies
on a Hamming geodesic between `u` and `v` (`hamDist u z + 1 + hamDist (flipBit b z) v = hamDist u v`),
then `l1Real (f (flipBit b z)) (f z) = 1`! -/
theorem edge_isometric_of_tight_geodesic {n R : ℕ} (f : (Fin n → Bool) → (Fin R → ℝ))
    (hf : ∀ w (b : Fin n), l1Real (f (flipBit b w)) (f w) ≤ 1)
    {u v z : Fin n → Bool} {b : Fin n}
    (htight : l1Real (f u) (f v) = (hamDist u v : ℝ))
    (hgeo : hamDist u z + 1 + hamDist (flipBit b z) v = hamDist u v) :
    l1Real (f (flipBit b z)) (f z) = 1 := by
  have h1 := contraction_le_hamDist f hf u z
  have h2 := hf z b
  have h3 := contraction_le_hamDist f hf (flipBit b z) v
  have hsym : l1Real (f z) (f (flipBit b z)) = l1Real (f (flipBit b z)) (f z) := by
    unfold l1Real; refine Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
  have htri : l1Real (f u) (f v) ≤ l1Real (f u) (f z) + l1Real (f z) (f (flipBit b z)) +
      l1Real (f (flipBit b z)) (f v) := by
    calc l1Real (f u) (f v) ≤ l1Real (f u) (f z) + l1Real (f z) (f v) := l1Real_triangle _ _ _
      _ ≤ l1Real (f u) (f z) + (l1Real (f z) (f (flipBit b z)) + l1Real (f (flipBit b z)) (f v)) := by
            linarith [l1Real_triangle (f z) (f (flipBit b z)) (f v)]
      _ = _ := by ring
  have hgeo_r : (hamDist u z : ℝ) + 1 + (hamDist (flipBit b z) v : ℝ) = (hamDist u v : ℝ) := by
    exact_mod_cast hgeo
  linarith

/-- Cyclic modular distance `(m - i) mod n` for `I_{2k+1}` (`n = 2k + 1`). -/
def cycSub (n : ℕ) (m i : Fin n) : ℕ :=
  (m.1 + n - i.1) % n

/-- Input pin word `x(A_m) ∈ {0, 1}^{2k+1}` of odd-cyclic `I_{2k+1}`:
bit `i = true` iff `(m - i) mod (2k+1) ≤ k` (contiguous cyclic block of size `k + 1`). -/
def oddCyclicX (k : ℕ) (m : Fin (2 * k + 1)) : Fin (2 * k + 1) → Bool :=
  fun i => decide (cycSub (2 * k + 1) m i ≤ k)

/-- Output pin vector `y(A_m) ∈ ℝ^{2k+2}` of odd-cyclic `I_{2k+1}`:
coord `j < 2k+1` is `1` iff `(m - j) mod (2k+1) < k`, and coord `2k+1` is `1` (weight `k + 1`). -/
def oddCyclicY (k : ℕ) (m : Fin (2 * k + 1)) : Fin (2 * k + 2) → ℝ :=
  fun j =>
    if hj : j.1 < 2 * k + 1 then
      if cycSub (2 * k + 1) m ⟨j.1, hj⟩ < k then 1 else 0
    else 1

/-- Purifier pin input `x(O) = 0^{2k+1}` and output `y(O) = 0^{2k+2}`. -/
def oddCyclicZeroX (k : ℕ) : Fin (2 * k + 1) → Bool := fun _ => false
def oddCyclicZeroY (k : ℕ) : Fin (2 * k + 2) → ℝ := fun _ => 0

/-- Helper: count of `i : Fin n` with `(m - i) mod n < t` equals `t` (for `t ≤ n`). -/
theorem card_cycSub_lt (n : ℕ) (hn : 0 < n) (m : Fin n) (t : ℕ) (ht : t ≤ n) :
    (Finset.univ.filter fun i : Fin n => cycSub n m i < t).card = t := by
  let e : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨(m.1 + n - i.1) % n, Nat.mod_lt _ hn⟩
      invFun := fun d => ⟨(m.1 + n - d.1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        have hi := i.2; have hm := m.2
        by_cases h1 : i.1 ≤ m.1
        · have hmod : (m.1 + n - i.1) % n = m.1 - i.1 := by
            rw [show m.1 + n - i.1 = (m.1 - i.1) + n by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod, show m.1 + n - (m.1 - i.1) = i.1 + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hi
        · have hmod : (m.1 + n - i.1) % n = m.1 + n - i.1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show m.1 + n - (m.1 + n - i.1) = i.1 by omega]
          exact Nat.mod_eq_of_lt hi
      right_inv := fun d => by
        apply Fin.ext; dsimp only
        have hd := d.2; have hm := m.2
        by_cases h1 : d.1 ≤ m.1
        · have hmod : (m.1 + n - d.1) % n = m.1 - d.1 := by
            rw [show m.1 + n - d.1 = (m.1 - d.1) + n by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod, show m.1 + n - (m.1 - d.1) = d.1 + n by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt hd
        · have hmod : (m.1 + n - d.1) % n = m.1 + n - d.1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, show m.1 + n - (m.1 + n - d.1) = d.1 by omega]
          exact Nat.mod_eq_of_lt hd }
  have hcard : (Finset.univ.filter fun i : Fin n => cycSub n m i < t).card =
      (Finset.univ.filter fun d : Fin n => d.1 < t).card := by
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
    · intro a _ b _ hab; exact e.injective hab
    · intro d hd
      refine ⟨e.symm d, ?_, e.apply_symm_apply d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      have heq : cycSub n m (e.symm d) = (e (e.symm d)).1 := rfl
      rw [heq, e.apply_symm_apply]; exact hd
  rw [hcard]
  have hfin : (Finset.univ.filter fun d : Fin n => d.1 < t).card = (Finset.range t).card := by
    refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd; exact Finset.mem_range.mpr hd
    · intro a _ b _ hab; exact Fin.ext hab
    · intro x hx
      have hxt := Finset.mem_range.mp hx
      exact ⟨⟨x, by omega⟩, by simp [hxt], rfl⟩
  rw [hfin, Finset.card_range]

/-- Exact cyclic shift lemma for `A_r` and `A_{r+k}` (`n = 2k + 1`). -/
theorem cycSub_shift_k (k : ℕ) (r i : Fin (2 * k + 1)) :
    let rk : Fin (2 * k + 1) := ⟨(r.1 + k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    cycSub (2 * k + 1) rk i = (cycSub (2 * k + 1) r i + k) % (2 * k + 1) := by
  intro rk
  unfold cycSub
  dsimp [rk]
  have h1 : (r.1 + k) % (2 * k + 1) + (2 * k + 1) - i.1 ≡
      (r.1 + (2 * k + 1) - i.1) + k [MOD (2 * k + 1)] := by
    have hr := r.2; have hi := i.2
    change ((r.1 + k) % (2 * k + 1) + (2 * k + 1) - i.1) % (2 * k + 1) =
           ((r.1 + (2 * k + 1) - i.1) + k) % (2 * k + 1)
    by_cases hlt : r.1 + k < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt]; congr 1; omega
    · have hmod : (r.1 + k) % (2 * k + 1) = r.1 + k - (2 * k + 1) := by
        conv_lhs => rw [show r.1 + k = (r.1 + k - (2 * k + 1)) + (2 * k + 1) by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      rw [show r.1 + (2 * k + 1) - i.1 + k = (r.1 + k - (2 * k + 1) + (2 * k + 1) - i.1) + (2 * k + 1) by omega,
          Nat.add_mod_right]
  have h2 : ((r.1 + (2 * k + 1) - i.1) % (2 * k + 1) + k) % (2 * k + 1) =
      ((r.1 + (2 * k + 1) - i.1) + k) % (2 * k + 1) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  exact Eq.trans h1 h2.symm

/-- **THEOREM 4.1 (Uniform in ALL `k ≥ 1` — Universal Odd-Cyclic `I_{2k+1}` Edge-Isometry):**
For EVERY `k ≥ 1` and EVERY real scale-1 contraction `f : (Fin (2k+1) → Bool) → (Fin (2k+2) → ℝ)`
satisfying the pins of `I_{2k+1}` (`O` and `A_0, ..., A_{2k}`), **EVERY SINGLE UNIT EDGE** of
`Q_{2k+1}` is strictly isometric: `l1Real (f (flipBit b z)) (f z) = 1`! -/
theorem odd_cyclic_I2k1_universal_edge_isometry (k : ℕ) (hk : 1 ≤ k)
    (f : (Fin (2 * k + 1) → Bool) → (Fin (2 * k + 2) → ℝ))
    (hf : ∀ z (b : Fin (2 * k + 1)), l1Real (f (flipBit b z)) (f z) ≤ 1)
    (hO : f (oddCyclicZeroX k) = oddCyclicZeroY k)
    (hA : ∀ m : Fin (2 * k + 1), f (oddCyclicX k m) = oddCyclicY k m) :
    ∀ (z : Fin (2 * k + 1) → Bool) (b : Fin (2 * k + 1)),
      l1Real (f (flipBit b z)) (f z) = 1 := by
  -- WLOG `z b = false` (by symmetry of `flipBit b`)
  suffices hfalse : ∀ (z : Fin (2 * k + 1) → Bool) (b : Fin (2 * k + 1)),
      z b = false → l1Real (f (flipBit b z)) (f z) = 1 by
    intro z b
    cases hzb : z b
    · exact hfalse z b hzb
    · have hfb : flipBit b z b = false := by simp [flipBit, hzb]
      have hsym : l1Real (f (flipBit b z)) (f z) = l1Real (f (flipBit b (flipBit b z))) (f (flipBit b z)) := by
        rw [flipBit_involutive]; unfold l1Real; refine Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
      rw [hsym]; exact hfalse (flipBit b z) b hfb
  intro z b hzb
  by_cases hz0 : z = oddCyclicZeroX k
  · -- Case 1: `z = 0^n` -> edge `(0^n, e_b)` lies on tight geodesic `(O, A_b)` of length `k + 1`.
    subst hz0
    have hdx : hamDist (oddCyclicZeroX k) (oddCyclicX k b) = k + 1 := by
      unfold hamDist oddCyclicZeroX oddCyclicX
      have hset : (Finset.univ.filter fun i : Fin (2 * k + 1) => false ≠ decide (cycSub (2 * k + 1) b i ≤ k)) =
          Finset.univ.filter fun i : Fin (2 * k + 1) => cycSub (2 * k + 1) b i < k + 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have ht : decide (cycSub (2 * k + 1) b i ≤ k) = true := by
            cases hd : decide (cycSub (2 * k + 1) b i ≤ k) <;> simp_all
          have hle := of_decide_eq_true ht; omega
        · intro h
          have ht : decide (cycSub (2 * k + 1) b i ≤ k) = true := decide_eq_true (by omega)
          rw [ht]; decide
      rw [hset]; exact card_cycSub_lt (2 * k + 1) (by omega) b (k + 1) (by omega)
    have hdy : l1Real (f (oddCyclicZeroX k)) (f (oddCyclicX k b)) = (k + 1 : ℝ) := by
      rw [hO, hA b]
      unfold l1Real oddCyclicZeroY oddCyclicY
      rw [Fin.sum_univ_castSucc]
      have hlast : |(0 : ℝ) - (if h : (Fin.last (2 * k + 1)).1 < 2 * k + 1 then
          if cycSub (2 * k + 1) b ⟨(Fin.last (2 * k + 1)).1, h⟩ < k then 1 else 0 else 1)| = 1 := by
        simp [Fin.val_last]
      rw [hlast]
      have hfirst : (∑ j : Fin (2 * k + 1), |(0 : ℝ) - (if h : (j.castSucc).1 < 2 * k + 1 then
          if cycSub (2 * k + 1) b ⟨(j.castSucc).1, h⟩ < k then 1 else 0 else 1)|) = (k : ℝ) := by
        have hterm : ∀ j : Fin (2 * k + 1),
            |(0 : ℝ) - (if h : (j.castSucc).1 < 2 * k + 1 then
              if cycSub (2 * k + 1) b ⟨(j.castSucc).1, h⟩ < k then 1 else 0 else 1)| =
            if cycSub (2 * k + 1) b j < k then 1 else 0 := by
          intro j; simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
          split_ifs <;> norm_num
        simp_rw [hterm, Finset.sum_boole]
        exact_mod_cast card_cycSub_lt (2 * k + 1) (by omega) b k (by omega)
      rw [hfirst]
    have htight : l1Real (f (oddCyclicZeroX k)) (f (oddCyclicX k b)) =
        (hamDist (oddCyclicZeroX k) (oddCyclicX k b) : ℝ) := by
      rw [hdy, hdx]; push_cast; ring
    have hgeo : hamDist (oddCyclicZeroX k) (oddCyclicZeroX k) + 1 +
        hamDist (flipBit b (oddCyclicZeroX k)) (oddCyclicX k b) =
        hamDist (oddCyclicZeroX k) (oddCyclicX k b) := by
      have h00 : hamDist (oddCyclicZeroX k) (oddCyclicZeroX k) = 0 := by unfold hamDist; simp
      have hbb : cycSub (2 * k + 1) b b = 0 := by
        unfold cycSub; rw [show b.1 + (2 * k + 1) - b.1 = 2 * k + 1 by omega]; simp
      have hset : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            flipBit b (oddCyclicZeroX k) i ≠ oddCyclicX k b i) =
          (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            oddCyclicZeroX k i ≠ oddCyclicX k b i).erase b := by
        ext i; simp only [Finset.mem_erase, flipBit, oddCyclicZeroX, oddCyclicX]
        by_cases hib : i = b
        · subst hib; simp [hbb]
        · simp [hib]
      have hb_in : b ∈ Finset.univ.filter fun i : Fin (2 * k + 1) =>
          oddCyclicZeroX k i ≠ oddCyclicX k b i := by
        simp [oddCyclicZeroX, oddCyclicX, hbb]
      rw [h00, zero_add]
      unfold hamDist at hdx ⊢
      rw [hset, Finset.card_erase_of_mem hb_in, hdx]
      omega
    exact edge_isometric_of_tight_geodesic f hf htight hgeo
  · -- Case 2: `z ≠ 0^n` -> pick `r` with `z r = true` (`r ≠ b`); edge lies in `I(x(A_r), x(A_{r+k}))` (dist `2k`).
    have hex : ∃ r : Fin (2 * k + 1), z r = true := by
      by_contra hall; push Not at hall
      apply hz0; funext i; exact Bool.eq_false_iff.mpr (hall i)
    obtain ⟨r, hzr⟩ := hex
    have hrb : r ≠ b := by intro h; subst h; rw [hzr] at hzb; cases hzb
    let rk : Fin (2 * k + 1) := ⟨(r.1 + k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    -- Key property: `oddCyclicX k r i = oddCyclicX k rk i ↔ i = r` (and at `i = r` both are `true`!)
    have hx_diff : ∀ i : Fin (2 * k + 1),
        (oddCyclicX k r i ≠ oddCyclicX k rk i) ↔ i ≠ r := by
      intro i
      unfold oddCyclicX
      have hsh := cycSub_shift_k k r i
      dsimp only at hsh
      set d := cycSub (2 * k + 1) r i
      have hd_lt : d < 2 * k + 1 := Nat.mod_lt _ (by omega)
      have hd0 : d = 0 ↔ i = r := by
        constructor
        · intro h0
          unfold d cycSub at h0
          have hr := r.2; have hi := i.2
          apply Fin.ext
          by_cases hle : i.1 ≤ r.1
          · rw [show r.1 + (2 * k + 1) - i.1 = (r.1 - i.1) + (2 * k + 1) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rintro rfl; unfold d cycSub
          rw [show i.1 + (2 * k + 1) - i.1 = 2 * k + 1 by omega]; simp
      rw [show (⟨(r.1 + k) % (2 * k + 1), _⟩ : Fin (2 * k + 1)) = rk from rfl] at hsh
      rw [hsh]
      by_cases hir : i = r
      · have hd_eq : d = 0 := hd0.mpr hir
        rw [hd_eq, zero_add, Nat.mod_eq_of_lt (by omega)]
        simp [hir]
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h => hir (hd0.mp h))
        by_cases hdk : d ≤ k
        · have hmod : (d + k) % (2 * k + 1) = d + k := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have hgt : ¬ (d + k ≤ k) := by omega
          simp [hdk, hgt, hir]
        · have hmod : (d + k) % (2 * k + 1) = d + k - (2 * k + 1) := by
            conv_lhs => rw [show d + k = (d + k - (2 * k + 1)) + (2 * k + 1) by omega]
            rw [Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have hle : d + k - (2 * k + 1) ≤ k := by omega
          simp [hdk, hle, hir]
    have hxr_true : oddCyclicX k r r = true := by
      unfold oddCyclicX cycSub
      rw [show r.1 + (2 * k + 1) - r.1 = 2 * k + 1 by omega]; simp
    have hxrk_true : oddCyclicX k rk r = true := by
      have hne := (hx_diff r).not.mpr (not_not.mpr rfl)
      push Not at hne; rw [← hne]; exact hxr_true
    -- `hamDist (x A_r) (x A_{r+k}) = 2k`
    have hdx : hamDist (oddCyclicX k r) (oddCyclicX k rk) = 2 * k := by
      unfold hamDist
      have hset : (Finset.univ.filter fun i : Fin (2 * k + 1) => oddCyclicX k r i ≠ oddCyclicX k rk i) =
          Finset.univ.erase r := by
        ext i; simp [hx_diff i]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
      omega
    -- `l1Real (y A_r) (y A_{r+k}) = 2k` (disjoint supports of size `k` each, both `1` on coord `2k+1`)
    have hdy : l1Real (f (oddCyclicX k r)) (f (oddCyclicX k rk)) = (2 * k : ℝ) := by
      rw [hA r, hA rk]
      unfold l1Real oddCyclicY
      rw [Fin.sum_univ_castSucc]
      have hlast : |(if h : (Fin.last (2 * k + 1)).1 < 2 * k + 1 then
            if cycSub (2 * k + 1) r ⟨(Fin.last (2 * k + 1)).1, h⟩ < k then (1 : ℝ) else 0 else 1) -
          (if h : (Fin.last (2 * k + 1)).1 < 2 * k + 1 then
            if cycSub (2 * k + 1) rk ⟨(Fin.last (2 * k + 1)).1, h⟩ < k then 1 else 0 else 1)| = 0 := by
        simp [Fin.val_last]
      rw [hlast, add_zero]
      -- On `j : Fin (2k+1)`, `cycSub r j < k` and `cycSub rk j < k` are DISJOINT.
      have hdisj : ∀ j : Fin (2 * k + 1), ¬ (cycSub (2 * k + 1) r j < k ∧ cycSub (2 * k + 1) rk j < k) := by
        intro j ⟨h1, h2⟩
        have hsh := cycSub_shift_k k r j
        dsimp only at hsh
        rw [show (⟨(r.1 + k) % (2 * k + 1), _⟩ : Fin (2 * k + 1)) = rk from rfl] at hsh
        rw [hsh, Nat.mod_eq_of_lt (by omega)] at h2
        omega
      have hterm : ∀ j : Fin (2 * k + 1),
          |(if h : (j.castSucc).1 < 2 * k + 1 then
              if cycSub (2 * k + 1) r ⟨(j.castSucc).1, h⟩ < k then (1 : ℝ) else 0 else 1) -
           (if h : (j.castSucc).1 < 2 * k + 1 then
              if cycSub (2 * k + 1) rk ⟨(j.castSucc).1, h⟩ < k then 1 else 0 else 1)| =
          (if cycSub (2 * k + 1) r j < k then (1 : ℝ) else 0) +
          (if cycSub (2 * k + 1) rk j < k then (1 : ℝ) else 0) := by
        intro j
        simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
        by_cases h1 : cycSub (2 * k + 1) r j < k
        · have h2 : ¬ (cycSub (2 * k + 1) rk j < k) := fun h => hdisj j ⟨h1, h⟩
          simp [h1, h2]
        · by_cases h2 : cycSub (2 * k + 1) rk j < k <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole]
      have hc1 := card_cycSub_lt (2 * k + 1) (by omega) r k (by omega)
      have hc2 := card_cycSub_lt (2 * k + 1) (by omega) rk k (by omega)
      rw [hc1, hc2]; ring
    have htight : l1Real (f (oddCyclicX k r)) (f (oddCyclicX k rk)) =
        (hamDist (oddCyclicX k r) (oddCyclicX k rk) : ℝ) := by
      rw [hdy, hdx]; push_cast; ring
    -- Orient the geodesic depending on whether `oddCyclicX k r b = false` or `true`.
    by_cases hxb : oddCyclicX k r b = false
    · -- Geodesic `x(A_r) -> z -> flipBit b z -> x(A_{r+k})`
      have hxb_rk : oddCyclicX k rk b = true := by
        have hne := (hx_diff b).mpr hrb.symm
        rw [hxb] at hne; cases h : oddCyclicX k rk b <;> simp_all
      have hgeo : hamDist (oddCyclicX k r) z + 1 + hamDist (flipBit b z) (oddCyclicX k rk) =
          hamDist (oddCyclicX k r) (oddCyclicX k rk) := by
        -- For every `i ≠ r` and `i ≠ b`, `x(A_r) i ≠ x(A_{r+k}) i`, so `z i` disagrees with EXACTLY ONE.
        -- At `i = r`, all 4 agree (`true`); at `i = b`, `x(A_r) b = z b = false`, `flip b z b = x(A_{r+k}) b = true`.
        let S1 := Finset.univ.filter fun i : Fin (2 * k + 1) => oddCyclicX k r i ≠ z i
        let S2 := Finset.univ.filter fun i : Fin (2 * k + 1) => flipBit b z i ≠ oddCyclicX k rk i
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          by_cases hib : i = b
          · subst hib; rw [hxb, hzb] at hi1; exact hi1 rfl
          · simp only [flipBit, hib, ↓reduceIte] at hi2
            by_cases hir : i = r
            · subst hir; rw [hxr_true, hzr] at hi1; exact hi1 rfl
            · have hne := (hx_diff i).mpr hir
              cases ha : oddCyclicX k r i <;> cases hb' : oddCyclicX k rk i <;> cases hc : z i <;> simp_all
        have hb_notin : b ∉ S1 ∪ S2 := by
          intro h
          rw [Finset.mem_union] at h
          rcases h with h1 | h2
          · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            exact h1 (by rw [hxb, hzb])
          · have h2' := (Finset.mem_filter.mp h2).2
            simp only [flipBit, ↓reduceIte] at h2'
            exact h2' (by rw [hzb, hxb_rk]; rfl)
        have hunion : insert b (S1 ∪ S2) = Finset.univ.erase r := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase]
          by_cases hib : i = b
          · subst hib; simp [hrb.symm]
          · simp only [hib, false_or, flipBit, ↓reduceIte]
            by_cases hir : i = r
            · subst hir; simp [hxr_true, hzr, hxrk_true]
            · constructor
              · intro _; exact ⟨hir, trivial⟩
              · intro _
                have hne := (hx_diff i).mpr hir
                cases ha : oddCyclicX k r i <;> cases hb' : oddCyclicX k rk i <;> cases hc : z i <;> simp_all
        have hcard : 1 + S1.card + S2.card = 2 * k := by
          have hc1 : (insert b (S1 ∪ S2)).card = 1 + (S1 ∪ S2).card := by
            rw [Finset.card_insert_of_notMem hb_notin]; omega
          rw [Finset.card_union_of_disjoint hdisj] at hc1
          rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin] at hc1
          omega
        change S1.card + 1 + S2.card = hamDist (oddCyclicX k r) (oddCyclicX k rk)
        rw [hdx]; omega
      exact edge_isometric_of_tight_geodesic f hf htight hgeo
    · -- Geodesic `x(A_{r+k}) -> z -> flipBit b z -> x(A_r)`
      have hxb_r : oddCyclicX k r b = true := Bool.eq_true_of_not_eq_false hxb
      have hxb_rk : oddCyclicX k rk b = false := by
        have hne := (hx_diff b).mpr hrb.symm
        rw [hxb_r] at hne; cases h : oddCyclicX k rk b <;> simp_all
      have htight_sym : l1Real (f (oddCyclicX k rk)) (f (oddCyclicX k r)) =
          (hamDist (oddCyclicX k rk) (oddCyclicX k r) : ℝ) := by
        have hlsym : l1Real (f (oddCyclicX k rk)) (f (oddCyclicX k r)) =
            l1Real (f (oddCyclicX k r)) (f (oddCyclicX k rk)) := by
          unfold l1Real; refine Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
        have hhsym : hamDist (oddCyclicX k rk) (oddCyclicX k r) =
            hamDist (oddCyclicX k r) (oddCyclicX k rk) := by
          unfold hamDist; congr 1; ext i; simp [ne_comm]
        rw [hlsym, hhsym]; exact htight
      have hgeo : hamDist (oddCyclicX k rk) z + 1 + hamDist (flipBit b z) (oddCyclicX k r) =
          hamDist (oddCyclicX k rk) (oddCyclicX k r) := by
        let S1 := Finset.univ.filter fun i : Fin (2 * k + 1) => oddCyclicX k rk i ≠ z i
        let S2 := Finset.univ.filter fun i : Fin (2 * k + 1) => flipBit b z i ≠ oddCyclicX k r i
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          by_cases hib : i = b
          · subst hib; rw [hxb_rk, hzb] at hi1; exact hi1 rfl
          · simp only [flipBit, hib, ↓reduceIte] at hi2
            by_cases hir : i = r
            · subst hir; rw [hxrk_true, hzr] at hi1; exact hi1 rfl
            · have hne := (hx_diff i).mpr hir
              cases ha : oddCyclicX k r i <;> cases hb' : oddCyclicX k rk i <;> cases hc : z i <;> simp_all
        have hb_notin : b ∉ S1 ∪ S2 := by
          intro h
          rw [Finset.mem_union] at h
          rcases h with h1 | h2
          · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at h1
            exact h1 (by rw [hxb_rk, hzb])
          · have h2' := (Finset.mem_filter.mp h2).2
            simp only [flipBit, ↓reduceIte] at h2'
            exact h2' (by rw [hzb, hxb_r]; rfl)
        have hunion : insert b (S1 ∪ S2) = Finset.univ.erase r := by
          ext i
          simp only [Finset.mem_insert, Finset.mem_union, S1, S2, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase]
          by_cases hib : i = b
          · subst hib; simp [hrb.symm]
          · simp only [hib, false_or, flipBit, ↓reduceIte]
            by_cases hir : i = r
            · subst hir; simp [hxr_true, hzr, hxrk_true]
            · constructor
              · intro _; exact ⟨hir, trivial⟩
              · intro _
                have hne := (hx_diff i).mpr hir
                cases ha : oddCyclicX k r i <;> cases hb' : oddCyclicX k rk i <;> cases hc : z i <;> simp_all
        have hcard : 1 + S1.card + S2.card = 2 * k := by
          have hc1 : (insert b (S1 ∪ S2)).card = 1 + (S1 ∪ S2).card := by
            rw [Finset.card_insert_of_notMem hb_notin]; omega
          rw [Finset.card_union_of_disjoint hdisj] at hc1
          rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin] at hc1
          omega
        have hhsym : hamDist (oddCyclicX k rk) (oddCyclicX k r) = 2 * k := by
          rw [show hamDist (oddCyclicX k rk) (oddCyclicX k r) = hamDist (oddCyclicX k r) (oddCyclicX k rk) by
            unfold hamDist; congr 1; ext i; simp [ne_comm], hdx]
        change S1.card + 1 + S2.card = hamDist (oddCyclicX k rk) (oddCyclicX k r)
        rw [hhsym]; omega
      exact edge_isometric_of_tight_geodesic f hf htight_sym hgeo

/-- Explicit `I_5` contraction family parameterized by `t ∈ {0, 1}` on word `{0, 2}` (`10100`),
proving universal edge-isometry does NOT imply uniqueness! -/
def i5MapInt (t : Bool) (z : Fin 5 → Bool) : Fin 6 → ℤ :=
  if z = oddCyclicZeroX 2 then fun _ => 0
  else if z = oddCyclicX 2 ⟨0, by omega⟩ then fun j => if j.1 = 4 ∨ j.1 = 0 ∨ j.1 = 5 then 1 else 0
  else if z = oddCyclicX 2 ⟨1, by omega⟩ then fun j => if j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 5 then 1 else 0
  else if z = oddCyclicX 2 ⟨2, by omega⟩ then fun j => if j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 5 then 1 else 0
  else if z = oddCyclicX 2 ⟨3, by omega⟩ then fun j => if j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 5 then 1 else 0
  else if z = oddCyclicX 2 ⟨4, by omega⟩ then fun j => if j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 then 1 else 0
  -- Contiguous weight-2 `{c, c+1}` -> `e_{c+1} + e_5`
  else if (z 0 && z 1 && !z 2 && !z 3 && !z 4) then fun j => if j.1 = 1 ∨ j.1 = 5 then 1 else 0
  else if (!z 0 && z 1 && z 2 && !z 3 && !z 4) then fun j => if j.1 = 2 ∨ j.1 = 5 then 1 else 0
  else if (!z 0 && !z 1 && z 2 && z 3 && !z 4) then fun j => if j.1 = 3 ∨ j.1 = 5 then 1 else 0
  else if (!z 0 && !z 1 && !z 2 && z 3 && z 4) then fun j => if j.1 = 4 ∨ j.1 = 5 then 1 else 0
  else if (z 0 && !z 1 && !z 2 && !z 3 && z 4) then fun j => if j.1 = 0 ∨ j.1 = 5 then 1 else 0
  -- Weight-4 missing bit `m` -> `e_{(m+3)%5} + e_5`
  else if (!z 0 && z 1 && z 2 && z 3 && z 4) then fun j => if j.1 = 3 ∨ j.1 = 5 then 1 else 0
  else if (z 0 && !z 1 && z 2 && z 3 && z 4) then fun j => if j.1 = 4 ∨ j.1 = 5 then 1 else 0
  else if (z 0 && z 1 && !z 2 && z 3 && z 4) then fun j => if j.1 = 0 ∨ j.1 = 5 then 1 else 0
  else if (z 0 && z 1 && z 2 && !z 3 && z 4) then fun j => if j.1 = 1 ∨ j.1 = 5 then 1 else 0
  else if (z 0 && z 1 && z 2 && z 3 && !z 4) then fun j => if j.1 = 2 ∨ j.1 = 5 then 1 else 0
  -- Non-contiguous weight-2 `{0, 2}`: free choice `t` selects `e_1 + e_5` vs `e_2 + e_5`.
  else if (z 0 && !z 1 && z 2 && !z 3 && !z 4) then
    fun j => if (if t then j.1 = 1 else j.1 = 2) ∨ j.1 = 5 then 1 else 0
  else if (!z 0 && z 1 && !z 2 && z 3 && !z 4) then fun j => if j.1 = 2 ∨ j.1 = 5 then 1 else 0
  else if (!z 0 && !z 1 && z 2 && !z 3 && z 4) then fun j => if j.1 = 3 ∨ j.1 = 5 then 1 else 0
  else if (z 0 && !z 1 && !z 2 && z 3 && !z 4) then fun j => if j.1 = 4 ∨ j.1 = 5 then 1 else 0
  else if (!z 0 && z 1 && !z 2 && !z 3 && z 4) then fun j => if j.1 = 0 ∨ j.1 = 5 then 1 else 0
  else fun j => if j.1 = 5 then 1 else 0

/-- **THEOREM (Universal Edge-Isometry Does NOT Imply Uniqueness — Explicit `I_5` Witness):**
There exist TWO DISTINCT integer scale-1 contractions `i5MapInt false ≠ i5MapInt true` of `I_5`
matching all pins `O, A_0..A_4`, BOTH strictly edge-isometric (`ℓ₁` distance `= 1`) on all 80 edges of `Q_5`! -/
theorem i5_edge_isometric_nonunique_witness :
    i5MapInt false ≠ i5MapInt true ∧
    (∀ t : Bool,
      (∀ z : Fin 5 → Bool, ∀ j : Fin 6, 0 ≤ i5MapInt t z j ∧ i5MapInt t z j ≤ 1) ∧
      (i5MapInt t (oddCyclicZeroX 2) = fun _ => 0) ∧
      (∀ m : Fin 5, ∀ j : Fin 6, (i5MapInt t (oddCyclicX 2 m) j : ℝ) = oddCyclicY 2 m j) ∧
      (∀ z : Fin 5 → Bool, ∀ b : Fin 5,
        ∑ j : Fin 6, |i5MapInt t (flipBit b z) j - i5MapInt t z j| = 1)) := by
  refine ⟨?_, ?_⟩
  · intro heq
    let w : Fin 5 → Bool := fun i => decide (i.1 = 0 ∨ i.1 = 2)
    have hval := congrFun (congrFun heq w) ⟨1, by omega⟩
    revert hval; decide
  · intro t
    refine ⟨by cases t <;> decide, by cases t <;> decide, ?_, by cases t <;> decide⟩
    intro m j
    have hint : ∀ (m : Fin 5) (j : Fin 6),
        i5MapInt t (oddCyclicX 2 m) j =
          if hj : j.1 < 5 then (if cycSub 5 m ⟨j.1, hj⟩ < 2 then 1 else 0) else 1 := by
      cases t <;> decide
    rw [hint m j]
    unfold oddCyclicY
    split_ifs <;> norm_num

end OddCyclicUniversalEdgeIsometry

/-! ## Section 4: Full Cube `Q_L` Edge-Displacement Integrability Equivalence & Punctured 6-Cycle Counterexample -/

section EdgeDisplacementIntegrability

/-- **THEOREM (Full Cube `Q_L` Edge-Displacement Integrability Equivalence):**
On the complete Boolean cube `Q_L`, an antisymmetric edge-displacement field
`d : (Fin L → Bool) → Fin L → G` (`d (flipBit b u) b = - d u b`) into an additive abelian group `G`
is integrable (`∃ f, ∀ u b, f (flipBit b u) - f u = d u b`) **if and only if** it satisfies local
4-cycle zero-curl (`d u b + d (flipBit b u) b' = d u b' + d (flipBit b' u) b` for all `u, b, b'`). -/
theorem cube_edge_displacement_zero_curl_iff_potential {L : ℕ} {G : Type*} [AddCommGroup G]
    (d : (Fin L → Bool) → Fin L → G)
    (hanti : ∀ u b, d (flipBit b u) b = - d u b) :
    (∀ u b b', d u b + d (flipBit b u) b' = d u b' + d (flipBit b' u) b) ↔
    (∃ f : (Fin L → Bool) → G, ∀ u b, f (flipBit b u) - f u = d u b) := by
  constructor
  · intro hcurl
    -- Define `f u` by summing `d` along the canonical path from `0^L` to `u` (flipping set bits in ascending order `0..L-1`).
    let pref (u : Fin L → Bool) (k : ℕ) : Fin L → Bool :=
      fun i => if i.1 < k then u i else false
    let f (u : Fin L → Bool) : G :=
      ∑ k : Fin L, if u k then d (pref u k.1) k else 0
    have hpref_step : ∀ (u : Fin L → Bool) (k : Fin L),
        pref u (k.1 + 1) = if u k then flipBit k (pref u k.1) else pref u k.1 := by
      intro u k; funext i; unfold pref flipBit
      by_cases hik : i = k
      · subst hik; cases huk : u i <;> simp
      · have hne : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        cases huk : u k <;> simp only [↓reduceIte, Bool.false_eq_true, hik]
        · have : (i.1 < k.1 + 1) ↔ (i.1 < k.1) := by omega
          simp [this]
        · have : (i.1 < k.1 + 1) ↔ (i.1 < k.1) := by omega
          simp [this]
    refine ⟨f, ?_⟩
    suffices hfalse : ∀ u b, u b = false → f (flipBit b u) - f u = d u b by
      intro u b
      cases hub : u b
      · exact hfalse u b hub
      · have hfb : flipBit b u b = false := by simp [flipBit, hub]
        have h1 := hfalse (flipBit b u) b hfb
        rw [flipBit_involutive] at h1
        have ha := hanti u b
        have h2 : f (flipBit b u) - f u = -(f u - f (flipBit b u)) := by abel
        rw [h2, h1, ha, neg_neg]
    intro u b hub
    let term (w : Fin L → Bool) (k : Fin L) : G := if w k then d (pref w k.1) k else 0
    have hstep_ind : ∀ m : ℕ, m ≤ L →
        (∑ k : Fin L, if k.1 < m then term (flipBit b u) k - term u k else 0) =
        if b.1 < m then d (pref u m) b else 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmL
        let km : Fin L := ⟨m, by omega⟩
        have hsplit : (∑ k : Fin L, if k.1 < m + 1 then term (flipBit b u) k - term u k else 0) =
            (∑ k : Fin L, if k.1 < m then term (flipBit b u) k - term u k else 0) +
            (term (flipBit b u) km - term u km) := by
          have hadd : (∑ k : Fin L, ((if k.1 < m then term (flipBit b u) k - term u k else 0) +
              if k = km then term (flipBit b u) km - term u km else 0)) =
              (∑ k : Fin L, if k.1 < m then term (flipBit b u) k - term u k else 0) +
              (term (flipBit b u) km - term u km) := by
            rw [Finset.sum_add_distrib]; simp
          rw [← hadd]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hkm : k = km
          · subst hkm; simp [km]
          · have hne : k.1 ≠ m := fun h => hkm (Fin.ext h)
            have hlt : (k.1 < m + 1) ↔ (k.1 < m) := by omega
            simp [hkm, hlt]
        rw [hsplit, ih (by omega)]
        by_cases hbm : b.1 < m
        · have hpref_flip : pref (flipBit b u) m = flipBit b (pref u m) := by
            funext i; unfold pref flipBit
            by_cases hib : i = b
            · subst hib; simp [hbm]
            · simp [hib]
          have hbm1 : b.1 < m + 1 := by omega
          have hne_kb : km ≠ b := by intro h; have hval := congrArg Fin.val h; dsimp [km] at hval; omega
          have hkm_eq : flipBit b u km = u km := by simp [flipBit, hne_kb]
          simp only [hbm, hbm1, ↓reduceIte]
          cases hukm : u km
          · have hps : pref u (m + 1) = pref u m := by
              have h := hpref_step u km; simpa [km, hukm] using h
            simp [term, hkm_eq, hukm, hps]
          · have hps : pref u (m + 1) = flipBit km (pref u m) := by
              have h := hpref_step u km; simpa [km, hukm] using h
            simp only [term, hkm_eq, hukm, ↓reduceIte, hps]
            have hc := hcurl (pref u m) b km
            have hkm_val : km.1 = m := rfl
            rw [hkm_val, hpref_flip, ← add_sub_assoc, hc, add_sub_cancel_left]
        · by_cases hbe : b.1 = m
          · have hkm_b : km = b := Fin.ext hbe.symm
            have hpref_eq : pref (flipBit b u) m = pref u m := by
              funext i; unfold pref flipBit
              by_cases him : i.1 < m
              · have hib : i ≠ b := by intro h; subst h; omega
                simp [him, hib]
              · simp [him]
            have hps : pref u (m + 1) = pref u m := by
              have h := hpref_step u km
              have hval : km.1 = m := rfl
              rw [hval] at h; rw [hkm_b, hub] at h; simpa using h
            have hbm1 : b.1 < m + 1 := by omega
            simp only [hbm, hbm1, ↓reduceIte, zero_add]
            simp only [term, hkm_b, flipBit, ↓reduceIte, hub, Bool.not_false, Bool.false_eq_true,
              sub_zero, hbe, hpref_eq, hps]
          · have hbm1 : ¬ (b.1 < m + 1) := by omega
            have hne_kb : km ≠ b := by intro h; have hval := congrArg Fin.val h; dsimp [km] at hval; omega
            have hpref_eq : pref (flipBit b u) m = pref u m := by
              funext i; unfold pref flipBit
              by_cases him : i.1 < m
              · have hib : i ≠ b := by intro h; subst h; omega
                simp [him, hib]
              · simp [him]
            have hkm_val : km.1 = m := rfl
            simp [hbm, hbm1, term, hkm_val, flipBit, hne_kb, hpref_eq]
    have hL := hstep_ind L le_rfl
    have hprefL : pref u L = u := by funext i; simp [pref, i.2]
    have hsum_eq : (∑ k : Fin L, if k.1 < L then term (flipBit b u) k - term u k else 0) =
        f (flipBit b u) - f u := by
      have h1 : ∀ k : Fin L, (if k.1 < L then term (flipBit b u) k - term u k else 0) =
          term (flipBit b u) k - term u k := fun k => by simp [k.2]
      simp_rw [h1, Finset.sum_sub_distrib]; rfl
    rw [hsum_eq, hprefL] at hL
    simpa [b.2] using hL
  · -- Backward: any potential `f` automatically satisfies 4-cycle zero-curl.
    rintro ⟨f, hf⟩ u b b'
    have hcomm : flipBit b' (flipBit b u) = flipBit b (flipBit b' u) := by
      funext i; unfold flipBit
      by_cases h1 : i = b <;> by_cases h2 : i = b' <;> simp_all
    rw [← hf u b, ← hf (flipBit b u) b', ← hf u b', ← hf (flipBit b' u) b, hcomm]
    abel

/-- **THEOREM (Punctured `Q_3 \ {000, 111}` 6-Cycle Counterexample):**
On the 6-cycle `C_6 = Q_3 \ {000, 111}` (0 surviving 4-cycles!), setting `d = +1` around the 6-cycle
satisfies every surviving 4-cycle zero-curl condition vacuously, yet admits NO potential `f : Fin 6 → ℤ`! -/
theorem punctured_q3_zero_curl_nonintegrable :
    ¬ ∃ f : Fin 6 → ℤ,
      f 1 - f 0 = 1 ∧ f 2 - f 1 = 1 ∧ f 3 - f 2 = 1 ∧
      f 4 - f 3 = 1 ∧ f 5 - f 4 = 1 ∧ f 0 - f 5 = 1 := by
  rintro ⟨f, h0, h1, h2, h3, h4, h5⟩
  omega

end EdgeDisplacementIntegrability

/-! ## Section 5: Primal-Dual Universal Isometry Soundness & Sharp `d ≥ 4` Hypercube Rigidity -/

section Cycle49PrimalDualRigidity

/-- **THEOREM (Soundness of Exact Primal-Dual Universal Edge Isometry Certificate):**
For any finite pinned contraction system with vertices `V`, coordinates `Fin R`, box bounds `β`,
pins `P₀ ⊆ V` with values `p`, and weighted edges `E` (`(u_e, v_e, w_e)`), if there exist dual
multipliers `y_e ≥ 0`, `φ_{e,j}` with `|φ_{e,j}| ≤ 1 + y_e`, and `l_{v,j}, u_{v,j} ≥ 0` satisfying
free-vertex balance (`γ_{v,j} = l_{v,j} - u_{v,j}` for `v ∉ P₀`) and exact pin-boundary tightness
`∑_{p ∈ P₀, j} γ_{p,j} * pin(p, j) - ∑_{v ∉ P₀, j} u_{v,j} * β_j = ∑_e (1 + y_e) * w_e`,
then **EVERY** feasible real contraction `f` preserves **EVERY** edge (`l1Real (f u_e) (f v_e) = w_e`)! -/
theorem universal_edge_isometry_dual_sound {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {R : ℕ}
    (beta : Fin R → ℝ)
    (isPin : V → Prop) [DecidablePred isPin]
    (pinVal : V → Fin R → ℝ)
    (eu ev : E → V) (ew : E → ℝ)
    (y : E → ℝ) (hy : ∀ e, 0 ≤ y e)
    (phi : E → Fin R → ℝ) (hphi : ∀ e j, |phi e j| ≤ 1 + y e)
    (l u : V → Fin R → ℝ) (hl : ∀ v j, 0 ≤ l v j) (hu : ∀ v j, 0 ≤ u v j)
    (hbal : ∀ v, ¬ isPin v → ∀ j,
      (∑ e : E, ((if eu e = v then phi e j else 0) - (if ev e = v then phi e j else 0))) = l v j - u v j)
    (htight :
      (∑ v ∈ Finset.univ.filter isPin, ∑ j : Fin R,
        (∑ e : E, ((if eu e = v then phi e j else 0) - (if ev e = v then phi e j else 0))) * pinVal v j) -
      (∑ v ∈ Finset.univ.filter (fun v => ¬ isPin v), ∑ j : Fin R, u v j * beta j) =
      ∑ e : E, (1 + y e) * ew e) :
    ∀ f : V → Fin R → ℝ,
      (∀ v j, 0 ≤ f v j ∧ f v j ≤ beta j) →
      (∀ v, isPin v → ∀ j, f v j = pinVal v j) →
      (∀ e, l1Real (f (eu e)) (f (ev e)) ≤ ew e) →
      ∀ e, l1Real (f (eu e)) (f (ev e)) = ew e := by
  intro f hbox hpin hcon
  let gamma : V → Fin R → ℝ := fun v j =>
    ∑ e : E, ((if eu e = v then phi e j else 0) - (if ev e = v then phi e j else 0))
  -- Exact algebraic incidence identity: `∑_{e, j} phi e j * (f (eu e) j - f (ev e) j) = ∑_{v, j} gamma v j * f v j`
  have hinc : (∑ e : E, ∑ j : Fin R, phi e j * (f (eu e) j - f (ev e) j)) =
      ∑ v : V, ∑ j : Fin R, gamma v j * f v j := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ e : E, phi e j * (f (eu e) j - f (ev e) j)
        = ∑ e : E, ∑ v : V, ((if eu e = v then phi e j else 0) - (if ev e = v then phi e j else 0)) * f v j := by
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            ring
      _ = ∑ v : V, gamma v j * f v j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul]
  -- Split `∑ v` into pins vs free vertices, and bound free-vertex contribution from below.
  have hsplit_v : (∑ v : V, ∑ j : Fin R, gamma v j * f v j) =
      (∑ v ∈ Finset.univ.filter isPin, ∑ j : Fin R, gamma v j * pinVal v j) +
      (∑ v ∈ Finset.univ.filter (fun v => ¬ isPin v), ∑ j : Fin R, (l v j - u v j) * f v j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isPin]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun j _ => ?_
      rw [hpin v (Finset.mem_filter.mp hv).2 j]
    · refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [gamma]
      rw [hbal v (Finset.mem_filter.mp hv).2 j]
  have hfree_ge : -(∑ v ∈ Finset.univ.filter (fun v => ¬ isPin v), ∑ j : Fin R, u v j * beta j) ≤
      ∑ v ∈ Finset.univ.filter (fun v => ¬ isPin v), ∑ j : Fin R, (l v j - u v j) * f v j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have ⟨hf0, hfb⟩ := hbox v j
    have h1 : 0 ≤ l v j * f v j := mul_nonneg (hl v j) hf0
    have h2 : u v j * f v j ≤ u v j * beta j := mul_le_mul_of_nonneg_left hfb (hu v j)
    linarith
  have hphi_le : (∑ e : E, ∑ j : Fin R, phi e j * (f (eu e) j - f (ev e) j)) ≤
      ∑ e : E, (1 + y e) * l1Real (f (eu e)) (f (ev e)) := by
    refine Finset.sum_le_sum fun e _ => ?_
    unfold l1Real
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc phi e j * (f (eu e) j - f (ev e) j)
        ≤ |phi e j * (f (eu e) j - f (ev e) j)| := le_abs_self _
      _ = |phi e j| * |f (eu e) j - f (ev e) j| := abs_mul _ _
      _ ≤ (1 + y e) * |f (eu e) j - f (ev e) j| :=
            mul_le_mul_of_nonneg_right (hphi e j) (abs_nonneg _)
  -- Combine: `∑ e (1 + y e) * (ew e - l1Real ...) ≤ 0` with every term `≥ 0`.
  have hsum_nonpos : ∑ e : E, (1 + y e) * (ew e - l1Real (f (eu e)) (f (ev e))) ≤ 0 := by
    have heq : ∑ e : E, (1 + y e) * (ew e - l1Real (f (eu e)) (f (ev e))) =
        (∑ e : E, (1 + y e) * ew e) - (∑ e : E, (1 + y e) * l1Real (f (eu e)) (f (ev e))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring
    rw [heq]
    linarith
  have hterm_nn : ∀ e ∈ Finset.univ, 0 ≤ (1 + y e) * (ew e - l1Real (f (eu e)) (f (ev e))) := by
    intro e _
    exact mul_nonneg (by linarith [hy e]) (by linarith [hcon e])
  have hsum_zero : ∑ e : E, (1 + y e) * (ew e - l1Real (f (eu e)) (f (ev e))) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nn)
  intro e
  have he0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero e (Finset.mem_univ e)
  have hpos : (1 + y e) ≠ 0 := by linarith [hy e]
  have hdiff0 := (mul_eq_zero.mp he0).resolve_left hpos
  linarith

/-- **THEOREM (Sharp `d ≥ 4` Hypercube Single-Pin Rigidity):**
For every `d ≥ 4`, if a real scale-1 contraction `f : (Fin d → Bool) → (Fin d → ℝ)` on `Q_d`
with `[0, 1]^d` box bounds matches all even-parity pins EXCEPT `0^d` (in particular, matches all
weight-2 vertices `e_i ⊕ e_j`), then `f(e_i) = e_i` for every weight-1 vertex AND `f(0^d) = 0^d`
uniquely! (Contrast `PD-2` at `d = 3`, where removing pin `6` yields strict slack `3`!) -/
theorem hypercube_even_pins_minus_one_d_ge_4_unique_id {d : ℕ} (hd : 4 ≤ d)
    (f : (Fin d → Bool) → (Fin d → ℝ))
    (hbox : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1)
    (hcon : ∀ z b, l1Real (f (flipBit b z)) (f z) ≤ 1)
    (hw2 : ∀ (i j : Fin d), i ≠ j →
      f (flipBit j (flipBit i (fun _ => false))) = fun k => if k = i ∨ k = j then 1 else 0) :
    (∀ i : Fin d, f (flipBit i (fun _ => false)) = fun k => if k = i then 1 else 0) ∧
    (f (fun _ => false) = fun _ => 0) := by
  have he_i : ∀ i : Fin d, f (flipBit i (fun _ => false)) = fun k => if k = i then 1 else 0 := by
    intro i
    let x : Fin d → ℝ := f (flipBit i (fun _ => false))
    have hx0 : ∀ k, 0 ≤ x k := fun k => (hbox _ k).1
    have hx1 : ∀ k, x k ≤ 1 := fun k => (hbox _ k).2
    -- For each `j ≠ i`, `l1Real x (e_i + e_j) ≤ 1` expands to `(1 - x i) + (1 - x j) + ∑_{k ∉ {i,j}} x k ≤ 1`
    have hstep : ∀ j ∈ Finset.univ.erase i, (1 - x i) + (∑ k ∈ Finset.univ.erase i, x k) - 2 * x j ≤ 0 := by
      intro j hj
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hc := hcon (flipBit i (fun _ => false)) j
      rw [hw2 i j hij] at hc
      have hsym : l1Real (fun k => if k = i ∨ k = j then (1 : ℝ) else 0) x =
          ∑ k : Fin d, |x k - if k = i ∨ k = j then 1 else 0| := by
        unfold l1Real; refine Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
      rw [hsym] at hc
      have hexp : ∀ k : Fin d, |x k - if k = i ∨ k = j then (1 : ℝ) else 0| =
          if k = i ∨ k = j then 1 - x k else x k := by
        intro k; split_ifs
        · rw [show x k - 1 = -(1 - x k) by ring, abs_neg, abs_of_nonneg (by linarith [hx1 k])]
        · rw [sub_zero, abs_of_nonneg (hx0 k)]
      simp_rw [hexp] at hc
      -- Split `∑ k : Fin d` at `i`, then at `j`.
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
      simp only [true_or, ↓reduceIte] at hc
      have hrest : (∑ k ∈ Finset.univ.erase i, if k = i ∨ k = j then 1 - x k else x k) =
          (1 - x j) + ((∑ k ∈ Finset.univ.erase i, x k) - x j) := by
        rw [← Finset.add_sum_erase _ _ hj]
        have hsum_er : (∑ k ∈ (Finset.univ.erase i).erase j, if k = i ∨ k = j then 1 - x k else x k) =
            ∑ k ∈ (Finset.univ.erase i).erase j, x k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [hsum_er]
        have h2 : ∑ k ∈ Finset.univ.erase i, x k = x j + ∑ k ∈ (Finset.univ.erase i).erase j, x k :=
          (Finset.add_sum_erase _ _ hj).symm
        simp only [or_true, ↓reduceIte]
        linarith
      rw [hrest] at hc
      linarith
    -- Sum `hstep` over all `d - 1` choices of `j ∈ univ.erase i`.
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_const_zero] at hsum
    have hcard : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    have hsum_eq : (∑ j ∈ Finset.univ.erase i, ((1 - x i) + (∑ k ∈ Finset.univ.erase i, x k) - 2 * x j)) =
        ((d - 1 : ℕ) : ℝ) * (1 - x i) + (((d - 3 : ℕ) : ℝ)) * (∑ k ∈ Finset.univ.erase i, x k) := by
      simp_rw [sub_eq_add_neg]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          hcard, nsmul_eq_mul, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hd3 : ((d - 3 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) - 2 := by
        have : d - 3 + 2 = d - 1 := by omega
        have hcast : ((d - 3 + 2 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      rw [hd3]; ring
    rw [hsum_eq] at hsum
    have h1x_nn : 0 ≤ 1 - x i := by linarith [hx1 i]
    have hsumx_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i, x k := Finset.sum_nonneg fun k _ => hx0 k
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hd3_pos : (0 : ℝ) < ((d - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 3 by omega)
    have hxi1 : x i = 1 := by nlinarith
    have hsum0 : ∑ k ∈ Finset.univ.erase i, x k = 0 := by nlinarith
    funext k
    by_cases hki : k = i
    · subst hki; simpa using hxi1
    · simp only [hki, ↓reduceIte]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hx0 m)).mp hsum0 k
        (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  refine ⟨he_i, ?_⟩
  -- Now `z = f (0^d)` satisfies `∑_{i} l1Real z e_i ≤ d`, i.e. `(d - 2) * ∑_k z k ≤ 0` -> `z = 0`.
  let z : Fin d → ℝ := f (fun _ => false)
  have hz0 : ∀ k, 0 ≤ z k := fun k => (hbox _ k).1
  have hz1 : ∀ k, z k ≤ 1 := fun k => (hbox _ k).2
  have hstep : ∀ i ∈ (Finset.univ : Finset (Fin d)), (∑ k : Fin d, z k) - 2 * z i ≤ 0 := by
    intro i _
    have hc := hcon (fun _ => false) i
    rw [he_i i] at hc
    have hsym : l1Real (fun k => if k = i then (1 : ℝ) else 0) z =
        ∑ k : Fin d, |z k - if k = i then 1 else 0| := by
      unfold l1Real; refine Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
    rw [hsym] at hc
    have hexp : ∀ k : Fin d, |z k - if k = i then (1 : ℝ) else 0| = if k = i then 1 - z k else z k := by
      intro k; split_ifs
      · rw [show z k - 1 = -(1 - z k) by ring, abs_neg, abs_of_nonneg (by linarith [hz1 k])]
      · rw [sub_zero, abs_of_nonneg (hz0 k)]
    simp_rw [hexp] at hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hc
    have hrest : (∑ k ∈ Finset.univ.erase i, if k = i then 1 - z k else z k) =
        (∑ k : Fin d, z k) - z i := by
      have h1 : (∑ k ∈ Finset.univ.erase i, if k = i then 1 - z k else z k) =
          ∑ k ∈ Finset.univ.erase i, z k :=
        Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [h1]
      have h2 := Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)
      linarith
    simp only [↓reduceIte] at hc
    rw [hrest] at hc; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const_zero] at hsum
  have hsum_eq : (∑ i : Fin d, ((∑ k : Fin d, z k) - 2 * z i)) =
      ((d - 2 : ℕ) : ℝ) * (∑ k : Fin d, z k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      have : d - 2 + 2 = d := by omega
      have hcast : ((d - 2 + 2 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    rw [hd2]; ring
  rw [hsum_eq] at hsum
  have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 2 by omega)
  have hsum_nn : 0 ≤ ∑ k : Fin d, z k := Finset.sum_nonneg fun k _ => hz0 k
  have hsum0 : ∑ k : Fin d, z k = 0 := by nlinarith
  funext k
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => hz0 m)).mp hsum0 k (Finset.mem_univ k)

/-- **THEOREM (Full-Cube Uniqueness & Universal Edge-Isometry on `(Q_d, E_d \ {0^d})` for ALL `d ≥ 4`):**
For every `d ≥ 4` and every real scale-1 contraction `f : (Fin d → Bool) → (Fin d → ℝ)` on `Q_d`
with `[0, 1]^d` box bounds matching ALL nonzero even-weight pins `E_d \ {0^d}`, `f` equals the
coordinate identity map on EVERY SINGLE VERTEX `z ∈ Q_d` AND preserves EVERY SINGLE UNIT EDGE of `Q_d`! -/
theorem hypercube_even_pins_minus_one_d_ge_4_full_cube_unique_and_isometric {d : ℕ} (hd : 4 ≤ d)
    (f : (Fin d → Bool) → (Fin d → ℝ))
    (hbox : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1)
    (hcon : ∀ z b, l1Real (f (flipBit b z)) (f z) ≤ 1)
    (hEven : ∀ z : Fin d → Bool,
      Even (Finset.univ.filter fun i : Fin d => z i = true).card →
      z ≠ (fun _ => false) →
      f z = fun k => if z k then 1 else 0) :
    (∀ z : Fin d → Bool, f z = fun k => if z k then 1 else 0) ∧
    (∀ (z : Fin d → Bool) (b : Fin d), l1Real (f (flipBit b z)) (f z) = 1) := by
  let coord : (Fin d → Bool) → (Fin d → ℝ) := fun z k => if z k then 1 else 0
  -- First recover weight `≤ 1` vertices via `hypercube_even_pins_minus_one_d_ge_4_unique_id`:
  have hw2 : ∀ (i j : Fin d), i ≠ j →
      f (flipBit j (flipBit i (fun _ => false))) = fun k => if k = i ∨ k = j then 1 else 0 := by
    intro i j hij
    let w := flipBit j (flipBit i (fun _ => false))
    have hset : (Finset.univ.filter fun k : Fin d => w k = true) = {i, j} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, w, flipBit]
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hki, hkj]
    have hcard : (Finset.univ.filter fun k : Fin d => w k = true).card = 2 := by
      rw [hset, Finset.card_pair hij]
    have hne0 : w ≠ (fun _ => false) := by
      intro h0
      have hi : w i = true := by simp [w, flipBit, hij]
      rw [h0] at hi; cases hi
    have hf := hEven w (by rw [hcard]; exact ⟨1, rfl⟩) hne0
    rw [hf]; funext k
    have hmem : (w k = true) ↔ (k = i ∨ k = j) := by
      have := Finset.ext_iff.mp hset k
      simpa using this
    by_cases h : k = i ∨ k = j
    · simp [h, hmem.mpr h]
    · have hfalse : w k = false := Bool.eq_false_iff.mpr (mt hmem.mp h)
      simp [h, hfalse]
  have ⟨he1, he0⟩ := hypercube_even_pins_minus_one_d_ge_4_unique_id hd f hbox hcon hw2
  -- Prove `f z = coord z` for EVERY vertex `z : Fin d → Bool`:
  have hfull : ∀ z : Fin d → Bool, f z = coord z := by
    intro z
    let S := Finset.univ.filter fun i : Fin d => z i = true
    by_cases hev : Even S.card
    · by_cases hz0 : z = (fun _ => false)
      · subst hz0; rw [he0]; funext k; simp [coord]
      · exact hEven z hev hz0
    · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hev
      by_cases hw1 : S.card = 1
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw1
        have hz_eq : z = flipBit i (fun _ => false) := by
          funext k
          have hmem : (z k = true) ↔ k = i := by
            have := Finset.ext_iff.mp hi k
            simpa [S] using this
          unfold flipBit
          by_cases hki : k = i
          · rw [hmem.mpr hki]; simp [hki]
          · have hfalse : z k = false := Bool.eq_false_iff.mpr (mt hmem.mp hki)
            simp [hki, hfalse]
        rw [hz_eq, he1 i]
        funext k; unfold coord flipBit; by_cases hki : k = i <;> simp [hki]
      · -- `S.card` is odd and `≠ 1`, so `S.card ≥ 3`.
        obtain ⟨m, hm⟩ := hodd
        have hS3 : 3 ≤ S.card := by omega
        -- For ANY coordinate `k`, `(S.erase k).card ≥ 2`, giving two distinct set bits `a, b ∈ S \ {k}`.
        funext k
        have her2 : 1 < (S.erase k).card := by
          have := Finset.card_erase_le (s := S) (a := k)
          by_cases hkS : k ∈ S
          · rw [Finset.card_erase_of_mem hkS]; omega
          · rw [Finset.erase_eq_of_notMem hkS]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp her2
        have hak : a ≠ k := (Finset.mem_erase.mp ha).1
        have hbk : b ≠ k := (Finset.mem_erase.mp hb).1
        have hza : z a = true := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).2
        have hzb : z b = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
        have hflip_even : ∀ t : Fin d, z t = true →
            f (flipBit t z) = coord (flipBit t z) := by
          intro t hzt
          have hset_t : (Finset.univ.filter fun i : Fin d => flipBit t z i = true) = S.erase t := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S, flipBit]
            by_cases hit : i = t
            · subst hit; simp [hzt]
            · simp [hit]
          have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hzt⟩
          have hcard_t : (Finset.univ.filter fun i : Fin d => flipBit t z i = true).card = S.card - 1 := by
            rw [hset_t, Finset.card_erase_of_mem htS]
          have hev_t : Even (Finset.univ.filter fun i : Fin d => flipBit t z i = true).card := by
            rw [hcard_t]; exact ⟨m, by omega⟩
          have hne0_t : flipBit t z ≠ (fun _ => false) := by
            intro h0
            have hcard0 : (Finset.univ.filter fun i : Fin d => flipBit t z i = true).card = 0 := by
              rw [h0]; simp
            omega
          exact hEven (flipBit t z) hev_t hne0_t
        have hfa := hcon z a
        have hfb := hcon z b
        rw [hflip_even a hza] at hfa
        rw [hflip_even b hzb] at hfb
        have hsum_le : ∑ j : Fin d, (|coord (flipBit a z) j - f z j| + |coord (flipBit b z) j - f z j|) ≤ 2 := by
          rw [Finset.sum_add_distrib]
          unfold l1Real at hfa hfb
          linarith
        -- Split off `j = a` (contributes `1`) and `j = b` (contributes `1`).
        have hta : |coord (flipBit a z) a - f z a| + |coord (flipBit b z) a - f z a| = 1 := by
          have ⟨h0, h1⟩ := hbox z a
          simp only [coord, flipBit, ↓reduceIte, hab, hza, Bool.not_true, Bool.false_eq_true]
          rw [zero_sub, abs_neg, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
          ring
        have htb : |coord (flipBit a z) b - f z b| + |coord (flipBit b z) b - f z b| = 1 := by
          have ⟨h0, h1⟩ := hbox z b
          simp only [coord, flipBit, ↓reduceIte, hab.symm, hzb, Bool.not_true, Bool.false_eq_true]
          rw [zero_sub, abs_neg, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
          ring
        have hsplit1 := Finset.add_sum_erase Finset.univ
          (fun j : Fin d => |coord (flipBit a z) j - f z j| + |coord (flipBit b z) j - f z j|)
          (Finset.mem_univ a)
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        have hsplit2 := Finset.add_sum_erase (Finset.univ.erase a)
          (fun j : Fin d => |coord (flipBit a z) j - f z j| + |coord (flipBit b z) j - f z j|)
          hb_mem
        have hrem_le0 : ∑ j ∈ (Finset.univ.erase a).erase b,
            (|coord (flipBit a z) j - f z j| + |coord (flipBit b z) j - f z j|) ≤ 0 := by
          linarith
        have hk_mem : k ∈ (Finset.univ.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hbk.symm, Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩⟩
        have hk_le0 : |coord (flipBit a z) k - f z k| + |coord (flipBit b z) k - f z k| ≤ 0 := by
          have hnonneg : ∀ j ∈ (Finset.univ.erase a).erase b,
              0 ≤ |coord (flipBit a z) j - f z j| + |coord (flipBit b z) j - f z j| :=
            fun j _ => by positivity
          have hterm_le := Finset.single_le_sum hnonneg hk_mem
          linarith
        have hca : coord (flipBit a z) k = coord z k := by simp [coord, flipBit, hak.symm]
        have habs0 : |coord z k - f z k| = 0 := by
          have h1 : 0 ≤ |coord (flipBit a z) k - f z k| := abs_nonneg _
          have h2 : 0 ≤ |coord (flipBit b z) k - f z k| := abs_nonneg _
          rw [hca] at h1 hk_le0
          linarith
        linarith [abs_eq_zero.mp habs0]
  refine ⟨hfull, fun z b => ?_⟩
  rw [hfull (flipBit b z), hfull z]
  unfold l1Real
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have hrest0 : ∑ j ∈ Finset.univ.erase b, |coord (flipBit b z) j - coord z j| = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    simp [coord, flipBit, hjb]
  rw [hrest0, add_zero]
  simp only [coord, flipBit, ↓reduceIte]
  cases z b <;> norm_num

end Cycle49PrimalDualRigidity

/-! ## Section 6: Unified `HEC_6` Line 14 Complete Facet Certificate -/

section UnifiedLine14FacetCertificate

/-- **THEOREM (Complete `HEC_6` Line 14 Facet Certificate — Cone Validity + 62-Vector Saturation + Full Ambient Rank 63):**
Unites `Phase55ArithmeticResidues.n6_line14_rt_graph_valid` (holographic RT cone validity for every
7-terminal `RTGraph 7 t b`) with `Phase57Line14Cert.n6_line14_facet_63_linearIndependent_and_saturated`
(62 `ℚ`-linearly independent saturating native `Emergence.Graph 7 7 2 ℕ` entropy vectors plus 1
independent off-face witness with value `2`, spanning full ambient dimension `63`). -/
theorem n6_line14_complete_facet_certificate :
    (∀ {t b : ℕ} (g : Emergence.RTGraph 7 t b),
      ∑ j : Fin 9, g.entropy (Emergence.Phase55ArithmeticResidues.n6R j) ≤
      ∑ i : Fin 7, g.entropy (Emergence.Phase55ArithmeticResidues.n6L i)) ∧
    LinearIndependent ℚ entVecRat ∧
    LinearIndependent ℚ (fun i : Fin 62 => entVecRat ⟨i.1, by omega⟩) ∧
    (∀ i : Fin 62, ∑ j : Fin 63, line14CoeffRat j * entVecRat ⟨i.1, by omega⟩ j = 0) ∧
    (∑ j : Fin 63, line14CoeffRat j * entVecRat ⟨62, by omega⟩ j = 2) :=
  ⟨fun g => Emergence.Phase55ArithmeticResidues.n6_line14_rt_graph_valid g,
   n6_line14_facet_63_linearIndependent_and_saturated⟩

end UnifiedLine14FacetCertificate

end Emergence.Phase57HigherOrderCompatibility
