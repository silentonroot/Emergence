module

public import Emergence.Reconstruction.BipolarPQStiemke
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Universal Birkhoff–Linearization Theorem on Tight RT-Graph Edges

Machine-checked Lean 4 formalization of Captain Wave `CW-20261209-P33` Rank 1
(Unified Pillar I — Captain 1 Proposal 2 + Captain 2 Proposal 1 + Red-Team Audit):

1. **Flow-Free Positive-Edge Birkhoff Comparability (`rt_pos_edge_birkhoff_comparable`):**
   For ANY `RTGraph g`, ANY boundary region `A`, and ANY edge `e ∈ g.edges` with `0 < e.weight`
   (covering bulk–bulk, terminal–bulk, terminal–terminal, and parallel edges), the endpoints
   `e.left` and `e.right` are canonically comparable in the Picard–Queyranne preorder
   `VertexPQLe g A`: either `VertexPQLe g A e.left e.right` or `VertexPQLe g A e.right e.left`.
   (Proved directly in ~15 lines from `BipolarPQStiemke.rt_cut_submod_eq` without max-flow!)
2. **All-Vertex PQ Monotonicity (`vertex_pq_monotone_real`):**
   For ANY tight RT graph `g`, ANY minimizing LHS bulk cuts `bulk`, and ANY real contraction
   map `C : Fractional.RealCert L R a β`, `VertexPQLe g (R j) u v` implies
   `C.value (word g L bulk u) j ≤ C.value (word g L bulk v) j` for ALL vertices `u, v : Vertex t b`
   (terminals AND bulk vertices alike).
3. **Exact Positive-Edge Contraction Tightness (`tight_graph_pos_edge_contraction_eq`):**
   On ANY tight RT graph `g` and ANY edge `e ∈ g.edges` with `0 < e.weight`, every real
   contraction map `C : RealCert L R a β` achieves EXACT contraction equality along `e`:
   `∑ j, |C.value (φ e.left) j - C.value (φ e.right) j| = distance a (φ e.left) (φ e.right)`.
4. **Universal Birkhoff–Linearization Theorem (`birkhoff_edge_linearization_real`,
   `birkhoff_edge_linearization_counts`):**
   Defining the canonical **map-independent** edge sign `birkhoffEdgeSign g (R j) e ∈ {-1, 0, +1}`
   purely from `VertexPQLe g (R j)`, EVERY real contraction map `C : RealCert L R a β` (and
   every scale-`k` integer `Counts.Cert` on the full cube) satisfies the exact, absolute-value-free
   affine hyperplane equation:
   `∑ j, (birkhoffEdgeSign g (R j) e : ℝ) * (C.value (φ e.left) j - C.value (φ e.right) j) = distance a (φ e.left) (φ e.right)`. -/

@[expose] public section
namespace Emergence.Reconstruction.BirkhoffLinearization

open Finset Emergence.Weighted Emergence.Counts Emergence.Fractional
open Emergence.Reconstruction.BipolarPQStiemke
open scoped BigOperators

/-! ## Section 1 · All-Vertex Picard–Queyranne Preorder & Flow-Free Edge Comparability -/

section VertexPQ

variable {p t b : Nat}

/-- All-vertex Picard–Queyranne preorder on `Vertex t b`: `u ⪯_{g, A} v` iff every min-cut `U`
of `(g, A)` placing `u` on side `A` (`g.side A U u = true`) also places `v` on side `A`. -/
def VertexPQLe (g : RTGraph p t b) (A : Finset (Fin p)) (u v : Vertex t b) : Prop :=
  ∀ U : Finset (Fin b), IsMinCut g A U → g.side A U u = true → g.side A U v = true

/-- **Theorem (Flow-Free Positive-Edge Birkhoff Comparability):**
For ANY `RTGraph g`, ANY region `A`, and ANY edge `e ∈ g.edges` with `0 < e.weight`,
the endpoints `e.left` and `e.right` are comparable in `VertexPQLe g A`. -/
theorem rt_pos_edge_birkhoff_comparable (g : RTGraph p t b) (A : Finset (Fin p))
    {e : Edge t b NNReal} (he : e ∈ g.edges) (hw : (0 : ℝ) < (e.weight : ℝ)) :
    VertexPQLe g A e.left e.right ∨ VertexPQLe g A e.right e.left := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  unfold VertexPQLe at h1 h2
  push Not at h1 h2
  obtain ⟨U, hU, hUl, hUr⟩ := h1
  obtain ⟨V, hV, hVr, hVl⟩ := h2
  have hUr' : g.side A U e.right = false := Bool.eq_false_iff.mpr hUr
  have hVl' : g.side A V e.left = false := Bool.eq_false_iff.mpr hVl
  have hsub := rt_cut_submod_eq g A A U V
  simp only [Finset.union_idempotent, Finset.inter_self] at hsub
  have hUm : g.cutWeight A U = g.entropy A := hU
  have hVm : g.cutWeight A V = g.entropy A := hV
  have h1_le : (g.entropy A : ℝ) ≤ (g.cutWeight A (U ∪ V) : ℝ) :=
    NNReal.coe_le_coe.mpr (g.entropy_le_cut A (U ∪ V))
  have h2_le : (g.entropy A : ℝ) ≤ (g.cutWeight A (U ∩ V) : ℝ) :=
    NNReal.coe_le_coe.mpr (g.entropy_le_cut A (U ∩ V))
  have hlhs_le : ((g.cutWeight A U : ℝ) + (g.cutWeight A V : ℝ)) -
      ((g.cutWeight A (U ∪ V) : ℝ) + (g.cutWeight A (U ∩ V) : ℝ)) ≤ 0 := by
    rw [hUm, hVm]; linarith
  -- The sum of nonnegative terms on the RHS contains `2 * e.weight > 0` at `e ∈ g.edges`!
  let term : Edge t b NNReal → ℝ := fun e' =>
    if (g.side A U e'.left && !g.side A V e'.left && !g.side A U e'.right && g.side A V e'.right) ||
       (!g.side A U e'.left && g.side A V e'.left && g.side A U e'.right && !g.side A V e'.right)
    then (2 : ℝ) * (e'.weight : ℝ) else 0
  have hterm_e : term e = (2 : ℝ) * (e.weight : ℝ) := by
    dsimp [term]
    rw [hUl, hVl', hUr', hVr]
    simp
  have hterm_nn : ∀ e' ∈ g.edges, (0 : ℝ) ≤ term e' := by
    intro e' _
    dsimp [term]
    split_ifs
    · have : (0 : ℝ) ≤ (e'.weight : ℝ) := NNReal.coe_nonneg e'.weight
      linarith
    · exact le_rfl
  have hle_sum : term e ≤ (g.edges.map term).sum :=
    List.single_le_sum (fun x hx => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      exact hterm_nn e' he') (term e) (List.mem_map.mpr ⟨e, he, rfl⟩)
  change ((g.cutWeight A U : ℝ) + (g.cutWeight A V : ℝ)) -
      ((g.cutWeight A (U ∪ V) : ℝ) + (g.cutWeight A (U ∩ V) : ℝ)) = (g.edges.map term).sum at hsub
  linarith

/-- Canonical map-independent Birkhoff edge sign `σ_{g, e, A} ∈ {-1, 0, +1}`:
- `0` if `e.left` and `e.right` are PQ-equivalent (`u ⪯ v ∧ v ⪯ u`);
- `+1` if `e.right ⪯ e.left` strictly (forcing `f(e.right) ≤ f(e.left)`);
- `-1` otherwise (when `e.left ⪯ e.right`, forcing `f(e.left) ≤ f(e.right)`). -/
noncomputable def birkhoffEdgeSign (g : RTGraph p t b) (A : Finset (Fin p))
    (e : Edge t b NNReal) : Int := by
  classical
  exact if VertexPQLe g A e.left e.right ∧ VertexPQLe g A e.right e.left then 0
        else if VertexPQLe g A e.right e.left then 1
        else -1

end VertexPQ

/-! ## Section 2 · All-Vertex Monotonicity & Universal Birkhoff–Linearization -/

section Linearization

variable {I J : Type} [Fintype I] [Fintype J] {p t b : Nat}

/-- All-vertex PQ monotonicity for ANY real contraction map `C : RealCert L R a β` on a tight RT graph `g`
(uniformly handling terminal and bulk vertices). -/
theorem vertex_pq_monotone_real
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    (j : J) {u v : Vertex t b} (hpq : VertexPQLe g (R j) u v) :
    C.value (word g L bulk u) j ≤ C.value (word g L bulk v) j := by
  by_contra hlt
  push Not at hlt
  set θ := C.value (word g L bulk v) j
  have hbv := C.bounds (word g L bulk v) j
  have hbu := C.bounds (word g L bulk u) j
  have hθB : θ < (β j : ℝ) := lt_of_lt_of_le hlt hbu.2
  let U : Finset (Fin b) := Finset.univ.filter fun w : Fin b => θ < C.value (word g L bulk (.inr w)) j
  have hmc : IsMinCut g (R j) U :=
    bipolar_pq_real_level_cut_min C g bulk hmin htight j θ hbv.1 hθB
  have hside_iff : ∀ w : Vertex t b, g.side (R j) U w = true ↔ θ < C.value (word g L bulk w) j := by
    intro w
    cases w with
    | inl c =>
      have hpin : word g L bulk (.inl c) = pin L (g.colour c) := by
        funext i; simp [word, Graph.side, pin]
      rw [hpin, C.boundary]
      simp only [Graph.side, pin, decide_eq_true_eq]
      by_cases hmem : g.colour c ∈ R j
      · simp [hmem, hθB]
      · simp [hmem]; linarith [hbv.1]
    | inr w' =>
      simp [Graph.side, U]
  have hu_side : g.side (R j) U u = true := (hside_iff u).mpr hlt
  have hv_side : g.side (R j) U v = true := hpq U hmc hu_side
  exact lt_irrefl θ ((hside_iff v).mp hv_side)

/-- Helper: On any tight RT graph `g`, EVERY positive-weight edge `e ∈ g.edges` achieves exact
contraction equality `∑ j, |C(φ e.left) j - C(φ e.right) j| = distance a (φ e.left) (φ e.right)`. -/
theorem tight_graph_pos_edge_contraction_eq
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    {e : Edge t b NNReal} (he : e ∈ g.edges) (hw : (0 : ℝ) < (e.weight : ℝ)) :
    (∑ j : J, |C.value (word g L bulk e.left) j - C.value (word g L bulk e.right) j|) =
      ((distance a (word g L bulk e.left) (word g L bulk e.right) : NNReal) : ℝ) := by
  let φ : Vertex t b → I → Bool := word g L bulk
  have hcon_e : ∀ e' : Edge t b NNReal,
      (∑ j : J, |C.value (φ e'.left) j - C.value (φ e'.right) j|) ≤
        ((distance a (φ e'.left) (φ e'.right) : NNReal) : ℝ) :=
    fun e' => C.contracts (φ e'.left) (φ e'.right)
  -- LHS sum over edges equals ∑ i, a i * g.entropy (L i)
  have hlhs_edges : (g.edges.map fun e' => (e'.weight : ℝ) * ((distance a (φ e'.left) (φ e'.right) : NNReal) : ℝ)).sum =
      ∑ i : I, (a i : ℝ) * (g.entropy (L i) : ℝ) := by
    have h1 : ∀ i : I, (g.entropy (L i) : ℝ) =
        (g.edges.map fun e' => if φ e'.left i = φ e'.right i then (0 : ℝ) else (e'.weight : ℝ)).sum := by
      intro i
      rw [← hmin i]
      unfold Graph.cutWeight
      induction g.edges with
      | nil => simp
      | cons e' es ih =>
        simp only [List.map_cons, List.sum_cons, NNReal.coe_add, ih, φ, word]
        by_cases hc : g.side (L i) (bulk i) e'.left = g.side (L i) (bulk i) e'.right
        · simp [hc]
        · simp only [hc, ↓reduceIte]
    simp_rw [h1]
    -- Swap finite sum over I with list sum over g.edges
    induction g.edges with
    | nil => simp
    | cons e' es ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      rw [ih]
      congr 1
      unfold distance
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> simp [mul_comm]
  have hrhs_le : ∑ j : J, (β j : ℝ) * (g.entropy (R j) : ℝ) ≤
      (g.edges.map fun e' => (e'.weight : ℝ) * ∑ j : J, |C.value (φ e'.left) j - C.value (φ e'.right) j|).sum := by
    have hswap_j : (g.edges.map fun e' => (e'.weight : ℝ) * ∑ j : J, |C.value (φ e'.left) j - C.value (φ e'.right) j|).sum =
        ∑ j : J, (g.edges.map fun e' => (e'.weight : ℝ) * |C.value (φ e'.left) j - C.value (φ e'.right) j|).sum := by
      induction g.edges with
      | nil => simp
      | cons e' es ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih, Finset.mul_sum]
    rw [hswap_j]
    apply Finset.sum_le_sum
    intro j _
    -- Prove β_j * S(R_j) ≤ ∑_e w_e * |C(φ e.left) j - C(φ e.right) j| by evaluating on the finite sorted grid!
    -- Wait: let's prove it cleanly via the finite grid of vertex values in `Finset.univ.image (fun v => C.value (φ v) j) ∪ {0, β j}`!
    let base : Finset ℝ := {0, (β j : ℝ)} ∪ Finset.univ.image (fun v : Vertex t b => C.value (φ v) j)
    let ts : List ℝ := base.sort (· ≤ ·)
    have hmem : ∀ z : ℝ, z ∈ ts ↔ z ∈ base := fun z => Finset.mem_sort (· ≤ ·)
    have hsort : ts.Pairwise (· < ·) := by
      have haux : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
        intro l; induction l with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons x xs ih =>
          intro hle hnd
          rw [List.pairwise_cons] at hle ⊢; rw [List.nodup_cons] at hnd
          exact ⟨fun y hy => lt_of_le_of_ne (hle.1 y hy) (fun h => hnd.1 (h ▸ hy)), ih hle.2 hnd.2⟩
      exact haux ts (Finset.pairwise_sort base (· ≤ ·)) (Finset.sort_nodup base (· ≤ ·))
    have hnn : ts ≠ [] := by
      intro h; have : (0 : ℝ) ∈ ts := (hmem 0).mpr (by simp [base]); rw [h] at this; simp at this
    have hbound_all : ∀ z ∈ ts, 0 ≤ z ∧ z ≤ (β j : ℝ) := by
      intro z hz
      rw [hmem] at hz
      simp only [base, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      rcases hz with (rfl | rfl) | ⟨v, rfl⟩
      · exact ⟨le_rfl, NNReal.coe_nonneg _⟩
      · exact ⟨NNReal.coe_nonneg _, le_rfl⟩
      · exact C.bounds (φ v) j
    -- Every gap (p.1, p.2) in ts.zip ts.tail has 0 ≤ p.1 < p.2 ≤ β j, so level cut at p.1 has weight ≥ S(R_j)!
    have hsum_ge : ∀ (L : List (ℝ × ℝ)),
        (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (β j : ℝ)) →
        (L.foldr (fun p acc => (p.2 - p.1) + acc) 0) * (g.entropy (R j) : ℝ) ≤
        L.foldr (fun p acc => (p.2 - p.1) *
          ((g.edges.map fun e' => if decide (p.1 < C.value (φ e'.left) j) = decide (p.1 < C.value (φ e'.right) j)
            then (0 : ℝ) else (e'.weight : ℝ)).sum) + acc) 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons p ps ih =>
        have hp := hL p List.mem_cons_self
        have hps := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        simp only [List.foldr_cons, add_mul]
        let Up : Finset (Fin b) := Finset.univ.filter fun u : Fin b => p.1 < C.value (φ (.inr u)) j
        have hside_p : ∀ w : Vertex t b, g.side (R j) Up w = decide (p.1 < C.value (φ w) j) := by
          intro w; cases w with
          | inl c =>
            have hpin : φ (.inl c) = pin L (g.colour c) := by funext i; simp [φ, word, Graph.side, pin]
            rw [hpin, C.boundary]; simp only [Graph.side, pin]
            by_cases hc : g.colour c ∈ R j
            · simp [hc, lt_of_lt_of_le hp.2.1 hp.2.2]
            · simp [hc, not_lt.mpr hp.1]
          | inr u => simp [Graph.side, Up]
        have hcut_eq : (g.cutWeight (R j) Up : ℝ) =
            (g.edges.map fun e' => if decide (p.1 < C.value (φ e'.left) j) = decide (p.1 < C.value (φ e'.right) j)
              then (0 : ℝ) else (e'.weight : ℝ)).sum := by
          unfold Graph.cutWeight
          induction g.edges with
          | nil => simp
          | cons e' es ihe =>
            simp only [List.map_cons, List.sum_cons, NNReal.coe_add, ihe, hside_p e'.left, hside_p e'.right]
            split_ifs <;> simp
        have hcg : (g.entropy (R j) : ℝ) ≤ (g.cutWeight (R j) Up : ℝ) :=
          NNReal.coe_le_coe.mpr (g.entropy_le_cut (R j) Up)
        rw [hcut_eq] at hcg
        linarith [mul_le_mul_of_nonneg_left hcg (show 0 ≤ p.2 - p.1 by linarith)]
    -- Standard telescoping & head/last helpers cleanly quantified over arbitrary `l : List ℝ`
    have htele_aux : ∀ (l : List ℝ) (hl : l ≠ []),
        ((l.zip l.tail).foldr (fun p acc => (p.2 - p.1) + acc) 0) = l.getLast hl - l.head hl := by
      intro l; induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons x xs ih =>
        intro _
        cases xs with
        | nil => simp
        | cons y ys =>
          have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
          simp only [List.tail_cons, List.zip_cons_cons, List.foldr_cons, List.head_cons, List.getLast_cons hne']
          have h := ih hne'; simp only [List.tail_cons, List.head_cons] at h; linarith
    have htele := htele_aux ts hnn
    have hhead : ts.head hnn = 0 := by
      have h0m : (0 : ℝ) ∈ ts := (hmem 0).mpr (by simp [base])
      have hle_aux : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· < ·) → (0 : ℝ) ∈ l → l.head hl ≤ 0 := by
        intro l hl hpw hm
        cases l with
        | nil => exact absurd rfl hl
        | cons x xs =>
          simp only [List.head_cons]
          rcases List.mem_cons.mp hm with rfl | ht
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp hpw).1 0 ht)
      exact le_antisymm (hle_aux ts hnn hsort h0m) (hbound_all _ (List.head_mem hnn)).1
    have hlast : ts.getLast hnn = (β j : ℝ) := by
      have hBm : (β j : ℝ) ∈ ts := (hmem (β j : ℝ)).mpr (by simp [base])
      have hge_aux : ∀ (l : List ℝ) (hl : l ≠ []), l.Pairwise (· < ·) → ∀ z ∈ l, z ≤ l.getLast hl := by
        intro l; induction l with
        | nil => intro hl; exact absurd rfl hl
        | cons x xs ih =>
          intro _ hpw z hm
          cases xs with
          | nil =>
            simp only [List.mem_singleton] at hm
            simp [hm]
          | cons y ys =>
            have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
            rw [List.getLast_cons hne']
            rcases List.mem_cons.mp hm with rfl | ht
            · have hy_le := ih hne' (List.pairwise_cons.mp hpw).2 y List.mem_cons_self
              have hxy : z < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
              linarith
            · exact ih hne' (List.pairwise_cons.mp hpw).2 z ht
      exact le_antisymm (hbound_all _ (List.getLast_mem hnn)).2 (hge_aux ts hnn hsort (β j : ℝ) hBm)
    -- Combine layer-cake on every edge with `hsum_ge`
    have hlc : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ {u v : ℝ}, u ∈ l → v ∈ l →
        |u - v| = (l.zip l.tail).foldr
          (fun p acc => (if decide (p.1 < u) = decide (p.1 < v) then 0 else p.2 - p.1) + acc) 0 := by
      intro l; induction l with
      | nil => intro _ _ _ hu; simp at hu
      | cons x xs ih =>
        intro hpw u v hu hv
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at hu hv; subst hu; subst hv; simp
        | cons y ys =>
          have hxy : x < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
          have hpwt : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
          have hlet : ∀ z ∈ y :: ys, y ≤ z := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | ht
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hpwt).1 z ht)
          simp only [List.tail_cons, List.zip_cons_cons, List.foldr_cons]
          have hcongr_le : ∀ (L : List (ℝ × ℝ)) {a1 a2 b : ℝ},
              (∀ p ∈ L, a1 ≤ p.1 ∧ a2 ≤ p.1) →
              L.foldr (fun p acc => (if decide (p.1 < a1) = decide (p.1 < b) then 0 else p.2 - p.1) + acc) 0 =
              L.foldr (fun p acc => (if decide (p.1 < a2) = decide (p.1 < b) then 0 else p.2 - p.1) + acc) 0 := by
            intro L a1 a2 b hL; induction L with
            | nil => rfl
            | cons p ps ihp =>
              have hp := hL p List.mem_cons_self
              simp only [List.foldr_cons, decide_eq_false (not_lt.mpr hp.1), decide_eq_false (not_lt.mpr hp.2)]
              rw [ihp (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
          rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
          · simp only [↓reduceIte, sub_self, abs_zero, zero_add]
            clear ih hpw hpwt hlet hxy hcongr_le
            induction (List.zip (y :: ys) ys) with
            | nil => rfl
            | cons p ps ihp => exact ihp
          · have hlt : u < v := lt_of_lt_of_le hxy (hlet v hv')
            have hih := ih hpwt List.mem_cons_self hv'; simp only [List.tail_cons] at hih
            have hs := hcongr_le ((y :: ys).zip ys) (a1 := u) (a2 := y) (b := v)
              (fun p hp => ⟨le_trans (le_of_lt hxy) (hlet p.1 (List.of_mem_zip hp).1), hlet p.1 (List.of_mem_zip hp).1⟩)
            rw [hs, ← hih, abs_of_neg (by linarith), abs_of_nonpos (by linarith [hlet v hv'])]
            simp only [decide_eq_false (lt_irrefl u), decide_eq_true hlt, Bool.false_eq_true, ↓reduceIte]; ring
          · have hlt : v < u := lt_of_lt_of_le hxy (hlet u hu')
            have hih := ih hpwt hu' List.mem_cons_self; simp only [List.tail_cons] at hih
            have hs : ((y :: ys).zip ys).foldr (fun p acc => (if decide (p.1 < u) = decide (p.1 < v) then 0 else p.2 - p.1) + acc) 0 =
                ((y :: ys).zip ys).foldr (fun p acc => (if decide (p.1 < u) = decide (p.1 < y) then 0 else p.2 - p.1) + acc) 0 := by
              have hL : ∀ p ∈ (y :: ys).zip ys, v ≤ p.1 ∧ y ≤ p.1 := fun p hp =>
                ⟨le_trans (le_of_lt hxy) (hlet p.1 (List.of_mem_zip hp).1), hlet p.1 (List.of_mem_zip hp).1⟩
              generalize (y :: ys).zip ys = L at hL ⊢
              induction L with
              | nil => rfl
              | cons p ps ihp =>
                have hp := hL p List.mem_cons_self
                simp only [List.foldr_cons, decide_eq_false (not_lt.mpr hp.1), decide_eq_false (not_lt.mpr hp.2)]
                rw [ihp (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
            rw [hs, ← hih, abs_of_pos (by linarith), abs_of_nonneg (by linarith [hlet u hu'])]
            simp only [decide_eq_true hlt, decide_eq_false (lt_irrefl v), Bool.true_eq_false, ↓reduceIte]; ring
          · have h1 : x < u := lt_of_lt_of_le hxy (hlet u hu')
            have h2 : x < v := lt_of_lt_of_le hxy (hlet v hv')
            simp only [decide_eq_true h1, decide_eq_true h2, ↓reduceIte, zero_add]
            exact ih hpwt hu' hv'
    have hswap_e : (g.edges.map fun e' => (e'.weight : ℝ) * |C.value (φ e'.left) j - C.value (φ e'.right) j|).sum =
        (ts.zip ts.tail).foldr (fun p acc => (p.2 - p.1) *
          ((g.edges.map fun e' => if decide (p.1 < C.value (φ e'.left) j) = decide (p.1 < C.value (φ e'.right) j)
            then (0 : ℝ) else (e'.weight : ℝ)).sum) + acc) 0 := by
      have hval : ∀ v : Vertex t b, C.value (φ v) j ∈ ts := fun v =>
        (hmem _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
      have heq1 : (g.edges.map fun e' => (e'.weight : ℝ) * |C.value (φ e'.left) j - C.value (φ e'.right) j|) =
          g.edges.map fun e' => (ts.zip ts.tail).foldr
            (fun p acc => (p.2 - p.1) *
              (if decide (p.1 < C.value (φ e'.left) j) = decide (p.1 < C.value (φ e'.right) j)
               then (0 : ℝ) else (e'.weight : ℝ)) + acc) 0 := by
        apply List.map_congr_left; intro e' _
        rw [hlc ts hsort (hval e'.left) (hval e'.right)]
        generalize ts.zip ts.tail = L
        induction L with
        | nil => simp
        | cons p ps ih => simp only [List.foldr_cons, mul_add, ih]; split_ifs <;> ring
      rw [heq1]
      generalize ts.zip ts.tail = L
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.foldr_cons]
        rw [← ih]
        clear ih
        induction g.edges with
        | nil => simp
        | cons e' es ihe => simp only [List.map_cons, List.sum_cons]; linarith
    have hzip_ok : ∀ p ∈ ts.zip ts.tail, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (β j : ℝ) := by
      have hlt : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ p ∈ l.zip l.tail, p.1 < p.2 := by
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
      intro p hp
      have hm := List.of_mem_zip hp
      exact ⟨(hbound_all p.1 hm.1).1, hlt ts hsort p hp, (hbound_all p.2 (List.mem_of_mem_tail hm.2)).2⟩
    rw [hswap_e]
    have hge := hsum_ge (ts.zip ts.tail) hzip_ok
    rw [htele, hhead, hlast, sub_zero] at hge
    exact hge
  -- Now squeeze: ∑_e w_e * (d_a - ∑_j |Δ_j|) ≤ 0 while every term ≥ 0!
  have htightR : (∑ j : J, (β j : ℝ) * (g.entropy (R j) : ℝ)) =
      ∑ i : I, (a i : ℝ) * (g.entropy (L i) : ℝ) := by
    exact_mod_cast htight
  let gap : Edge t b NNReal → ℝ := fun e' =>
    (e'.weight : ℝ) * (((distance a (φ e'.left) (φ e'.right) : NNReal) : ℝ) -
      ∑ j : J, |C.value (φ e'.left) j - C.value (φ e'.right) j|)
  have hgap_nn : ∀ e' ∈ g.edges, (0 : ℝ) ≤ gap e' := by
    intro e' _
    dsimp [gap]
    exact mul_nonneg (NNReal.coe_nonneg e'.weight) (sub_nonneg.mpr (hcon_e e'))
  have hgap_sum : (g.edges.map gap).sum =
      (g.edges.map fun e' => (e'.weight : ℝ) * ((distance a (φ e'.left) (φ e'.right) : NNReal) : ℝ)).sum -
      (g.edges.map fun e' => (e'.weight : ℝ) * ∑ j : J, |C.value (φ e'.left) j - C.value (φ e'.right) j|).sum := by
    induction g.edges with
    | nil => simp
    | cons e' es ih => simp only [List.map_cons, List.sum_cons, ih, gap]; ring
  have hgap_le0 : (g.edges.map gap).sum ≤ 0 := by linarith [hlhs_edges, hrhs_le, htightR, hgap_sum]
  have hgap_e_le : gap e ≤ (g.edges.map gap).sum :=
    List.single_le_sum (fun x hx => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      exact hgap_nn e' he') (gap e) (List.mem_map.mpr ⟨e, he, rfl⟩)
  have hgap_e_zero : gap e = 0 := le_antisymm (le_trans hgap_e_le hgap_le0) (hgap_nn e he)
  dsimp [gap] at hgap_e_zero
  have hdiff0 : ((distance a (φ e.left) (φ e.right) : NNReal) : ℝ) -
      ∑ j : J, |C.value (φ e.left) j - C.value (φ e.right) j| = 0 :=
    (mul_eq_zero.mp hgap_e_zero).resolve_left (ne_of_gt hw)
  linarith

/-- **Main Theorem (`birkhoff_edge_linearization_real`, CW33 Rank 1):**
For ANY tight RT graph `g`, ANY positive-weight edge `e ∈ g.edges` (`0 < e.weight`), and ANY
real contraction map `C : RealCert L R a β`, the canonical map-independent signs
`σ_j = birkhoffEdgeSign g (R j) e ∈ {-1, 0, +1}` eliminate ALL absolute values on `e`:
`∑ j, (σ_j : ℝ) * (C.value (φ e.left) j - C.value (φ e.right) j) = distance a (φ e.left) (φ e.right)`. -/
theorem birkhoff_edge_linearization_real
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → NNReal} {β : J → NNReal}
    (C : RealCert L R a β) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, (β j : NNReal) * g.entropy (R j) = ∑ i, (a i : NNReal) * g.entropy (L i))
    {e : Edge t b NNReal} (he : e ∈ g.edges) (hw : (0 : ℝ) < (e.weight : ℝ)) :
    (∑ j : J, (birkhoffEdgeSign g (R j) e : ℝ) *
        (C.value (word g L bulk e.left) j - C.value (word g L bulk e.right) j)) =
      ((distance a (word g L bulk e.left) (word g L bulk e.right) : NNReal) : ℝ) := by
  rw [← tight_graph_pos_edge_contraction_eq C g bulk hmin htight he hw]
  apply Finset.sum_congr rfl
  intro j _
  have hcomp := rt_pos_edge_birkhoff_comparable g (R j) he hw
  unfold birkhoffEdgeSign
  split_ifs with hboth hrl
  · have h1 := vertex_pq_monotone_real C g bulk hmin htight j hboth.1
    have h2 := vertex_pq_monotone_real C g bulk hmin htight j hboth.2
    have heq : C.value (word g L bulk e.left) j = C.value (word g L bulk e.right) j := le_antisymm h1 h2
    simp [heq]
  · have h2 := vertex_pq_monotone_real C g bulk hmin htight j hrl
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    simp
  · have hlr : VertexPQLe g (R j) e.left e.right := hcomp.resolve_right hrl
    have h1 := vertex_pq_monotone_real C g bulk hmin htight j hlr
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    push_cast; ring

/-- **Integer `Counts.Cert` Specialization (`birkhoff_edge_linearization_counts`):**
For ANY scale-`k` (`0 < k`) full-cube integer contraction map `C : Counts.Cert L R a b' (fun _ => True) k`,
every positive-weight edge `e ∈ g.edges` of every tight RT graph `g` satisfies the EXACT integer
hyperplane equation (Convention 1, with `f_j ∈ [0, k * b' j]`):
`∑ j, birkhoffEdgeSign g (R j) e * ((C.value (φ e.left) j : Int) - (C.value (φ e.right) j : Int)) = k * distance a (φ e.left) (φ e.right)`. -/
theorem birkhoff_edge_linearization_counts
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat} (hk : 0 < k)
    (C : Cert L R a b' (fun _ => True) k) (g : RTGraph p t b)
    (bulk : I → Finset (Fin b))
    (hmin : ∀ i, g.cutWeight (L i) (bulk i) = g.entropy (L i))
    (htight : ∑ j, ((b' j : Nat) : NNReal) * g.entropy (R j) =
              ∑ i, ((a i : Nat) : NNReal) * g.entropy (L i))
    {e : Edge t b NNReal} (he : e ∈ g.edges) (hw : (0 : ℝ) < (e.weight : ℝ)) :
    (∑ j : J, birkhoffEdgeSign g (R j) e *
        ((C.value (word g L bulk e.left) j : Int) - (C.value (word g L bulk e.right) j : Int))) =
      ((k * distance a (word g L bulk e.left) (word g L bulk e.right) : Nat) : Int) := by
  let Rcert : RealCert L R (fun i => (a i : NNReal)) (fun j => (b' j : NNReal)) := {
    value := fun x j => (C.value x j : ℝ) / (k : ℝ)
    bounds := fun x j => by
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hb : (C.value x j : ℝ) ≤ (k : ℝ) * (b' j : ℝ) := by exact_mod_cast C.bound x trivial j
      exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hkR), (div_le_iff₀ hkR).mpr (by rw [mul_comm]; exact hb)⟩
    boundary := fun c j => by
      have hkR : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
      rw [C.boundary c j]
      split_ifs <;> simp [hkR]
    contracts := fun x y => by
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hc : (l1 (C.value x) (C.value y) : ℝ) ≤ (k : ℝ) * ((distance a x y : Nat) : ℝ) := by
        exact_mod_cast C.contracts x trivial y trivial
      have hsum : (∑ j : J, |(C.value x j : ℝ) / (k : ℝ) - (C.value y j : ℝ) / (k : ℝ)|) =
          (l1 (C.value x) (C.value y) : ℝ) / (k : ℝ) := by
        unfold l1; push_cast; rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        rw [← sub_div, abs_div, abs_of_pos hkR]
        congr 1; unfold Nat.dist
        by_cases hle : C.value y j ≤ C.value x j
        · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
          have : C.value x j - C.value y j + (C.value y j - C.value x j) = C.value x j - C.value y j := by omega
          rw [this, Nat.cast_sub hle]
        · have hlt : C.value x j ≤ C.value y j := by omega
          rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlt)), neg_sub]
          have : C.value x j - C.value y j + (C.value y j - C.value x j) = C.value y j - C.value x j := by omega
          rw [this, Nat.cast_sub hlt]
      have hd : realDistance (fun i => (a i : NNReal)) x y = ((distance a x y : Nat) : ℝ) := by
        unfold realDistance distance; push_cast
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
      rw [hsum, hd, div_le_iff₀ hkR]; linarith
  }
  have hreal := birkhoff_edge_linearization_real Rcert g bulk hmin htight he hw
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : ((distance (fun i => (a i : NNReal)) (word g L bulk e.left) (word g L bulk e.right) : NNReal) : ℝ) =
      ((distance a (word g L bulk e.left) (word g L bulk e.right) : Nat) : ℝ) := by
    unfold distance; push_cast
    apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  rw [hd] at hreal
  have hmul : (k : ℝ) * (∑ j : J, (birkhoffEdgeSign g (R j) e : ℝ) *
      ((C.value (word g L bulk e.left) j : ℝ) / (k : ℝ) -
       (C.value (word g L bulk e.right) j : ℝ) / (k : ℝ))) =
      (k : ℝ) * ((distance a (word g L bulk e.left) (word g L bulk e.right) : Nat) : ℝ) := by
    rw [hreal]
  rw [Finset.mul_sum] at hmul
  have hsimp : (∑ j : J, (k : ℝ) * ((birkhoffEdgeSign g (R j) e : ℝ) *
      ((C.value (word g L bulk e.left) j : ℝ) / (k : ℝ) -
       (C.value (word g L bulk e.right) j : ℝ) / (k : ℝ)))) =
      (∑ j : J, (birkhoffEdgeSign g (R j) e : ℝ) *
        ((C.value (word g L bulk e.left) j : ℝ) - (C.value (word g L bulk e.right) j : ℝ))) := by
    apply Finset.sum_congr rfl; intro j _
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
    field_simp [hk0]
  rw [hsimp] at hmul
  have hint : (((∑ j : J, birkhoffEdgeSign g (R j) e *
      ((C.value (word g L bulk e.left) j : Int) - (C.value (word g L bulk e.right) j : Int))) : Int) : ℝ) =
      (((k * distance a (word g L bulk e.left) (word g L bulk e.right) : Nat) : Int) : ℝ) := by
    push_cast; exact hmul
  exact Int.cast_injective hint

end Linearization

end Emergence.Reconstruction.BirkhoffLinearization
