module

public import Emergence.Reconstruction.OneVertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Multi-vertex competitors on five terminals (Phase 2, Q2)

* `Q2.equiv`: a graph with two interior vertices has the same entropy as a one-vertex graph
  whose legs lie strictly inside the pair-light chamber (`Q2.star_in_chamber`). The
  two-vertex graph is tight, contraction-closed and of interior degree ≥ 4; that is checked
  outside Lean (`experiments/reconstruction/q2_multivertex.py`). So `unique_in_chamber`
  is uniqueness among one-vertex graphs only, not among reduced graphs.
* `mmi_bulkfree`: a graph with no bulk vertex saturates every MMI instance on three distinct
  colours.
* `no_bulkfree`: in the pair-light chamber the one-vertex graph is not equivalent to any
  graph without bulk vertices.

What the Lean facts give. If S equals the entropy of `oneVertex s l` with s strictly inside
the pair-light chamber, then:

* at least one interior vertex is needed (`no_bulkfree`);
* among graphs of the exact `oneVertex` shape, the legs and terminal edges are determined
  (`unique_in_chamber`; for G itself, `Q2.canonical`).

The corollary "the realization with the fewest interior vertices is unique" also needs a lemma,
not proved here, that rewrites an arbitrary one-bulk-vertex graph into `oneVertex` shape by
summing weights per colour. For an arbitrary strict-MMI vector it further needs the existence
theorem of Chaudhuri et al. (≤ 1 interior vertex for five terminals), which is cited, not
formalized. The project registry records the corollary as a proof candidate. -/
@[expose] public section

namespace Emergence.Reconstruction

open Emergence

namespace Q2

/-- Two interior vertices (bulk 0 and 1). Terminals 0..4 are A, B, C, D, O. Weights are twice
those found by the search, so they are integers. -/
def G : Graph 5 5 2 Nat :=
  ⟨id, [⟨.inl 0, .inr 0, 6⟩, ⟨.inl 0, .inr 1, 10⟩, ⟨.inl 1, .inr 0, 2⟩, ⟨.inl 1, .inr 1, 4⟩,
    ⟨.inl 2, .inr 0, 4⟩, ⟨.inl 2, .inr 1, 6⟩, ⟨.inl 3, .inr 0, 12⟩, ⟨.inl 4, .inr 0, 2⟩,
    ⟨.inl 4, .inr 1, 8⟩, ⟨.inr 0, .inr 1, 2⟩]⟩

/-- The CSWZ canonical star for the same entropy, also doubled: legs (8, 6, 7, 6, 7) and
terminal edges AC 1, AD 4, AO 3, CD 2. -/
def H : Graph 5 5 1 Nat :=
  ⟨id, [⟨.inl 0, .inr 0, 8⟩, ⟨.inl 1, .inr 0, 6⟩, ⟨.inl 2, .inr 0, 7⟩, ⟨.inl 3, .inr 0, 6⟩,
    ⟨.inl 4, .inr 0, 7⟩, ⟨.inl 0, .inl 2, 1⟩, ⟨.inl 0, .inl 3, 4⟩, ⟨.inl 0, .inl 4, 3⟩,
    ⟨.inl 2, .inl 3, 2⟩]⟩

theorem nat_equal : ∀ X : Finset (Fin 5), G.entropy X = H.entropy X := by decide

theorem equiv : EntropyEquiv (castW G) (castW H) := equiv_of_nat G H nat_equal

/-- The star legs of `H` satisfy the strict chamber condition: every pair is below 34 / 2. -/
theorem star_in_chamber : ∀ i j : Fin 5, i ≠ j →
    2 * (![8, 6, 7, 6, 7] i + ![8, 6, 7, 6, 7] j : Nat) < 34 := by decide

/-- Negative control: deleting the bulk–bulk edge changes the entropy of {A, C}. -/
theorem control : (⟨id, [⟨.inl 0, .inr 0, 6⟩, ⟨.inl 0, .inr 1, 10⟩, ⟨.inl 1, .inr 0, 2⟩,
    ⟨.inl 1, .inr 1, 4⟩, ⟨.inl 2, .inr 0, 4⟩, ⟨.inl 2, .inr 1, 6⟩, ⟨.inl 3, .inr 0, 12⟩,
    ⟨.inl 4, .inr 0, 2⟩, ⟨.inl 4, .inr 1, 8⟩]⟩ : Graph 5 5 2 Nat).entropy {0, 2} ≠
    G.entropy {0, 2} := by decide

/-- `H` written in the exact `oneVertex` shape: legs, then all ten terminal pairs. -/
def sH : Fin 5 → NNReal := ![8, 6, 7, 6, 7]

def lH : Fin 5 → Fin 5 → NNReal := fun i j =>
  if i = 0 ∧ j = 2 then 1 else if i = 0 ∧ j = 3 then 4 else if i = 0 ∧ j = 4 then 3
  else if i = 2 ∧ j = 3 then 2 else 0

def H' : Graph 5 5 1 Nat :=
  ⟨id, [⟨.inl 0, .inr 0, 8⟩, ⟨.inl 1, .inr 0, 6⟩, ⟨.inl 2, .inr 0, 7⟩, ⟨.inl 3, .inr 0, 6⟩,
    ⟨.inl 4, .inr 0, 7⟩, ⟨.inl 0, .inl 1, 0⟩, ⟨.inl 0, .inl 2, 1⟩, ⟨.inl 0, .inl 3, 4⟩,
    ⟨.inl 0, .inl 4, 3⟩, ⟨.inl 1, .inl 2, 0⟩, ⟨.inl 1, .inl 3, 0⟩, ⟨.inl 1, .inl 4, 0⟩,
    ⟨.inl 2, .inl 3, 2⟩, ⟨.inl 2, .inl 4, 0⟩, ⟨.inl 3, .inl 4, 0⟩]⟩

theorem shape : OneVertex.oneVertex sH lH = castW H' := by
  simp [OneVertex.oneVertex, castW, H', sH, lH]

theorem H_eq : ∀ X : Finset (Fin 5), G.entropy X = H'.entropy X := by decide

theorem chamber : ∀ i j, i ≠ j → 2 * (sH i + sH j) < ∑ k, sH k := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sH, Fin.sum_univ_five] at hij ⊢ <;> norm_num

/-- **Q2 answer.** A graph with two interior vertices is entropy equivalent to a `oneVertex`
graph strictly inside the pair-light chamber. That one-vertex graph is the unique graph of its
shape with this entropy (`unique_in_chamber`). -/
theorem not_unique_reduced :
    EntropyEquiv (castW G) (OneVertex.oneVertex sH lH) ∧
      ∀ i j, i ≠ j → 2 * (sH i + sH j) < ∑ k, sH k :=
  ⟨by rw [shape]; exact equiv_of_nat G H' H_eq, chamber⟩

/-- Every `oneVertex` realization of G's entropy has G's canonical legs and terminal edges. -/
theorem canonical (s' : Fin 5 → NNReal) (l' : Fin 5 → Fin 5 → NNReal)
    (h : EntropyEquiv (castW G) (OneVertex.oneVertex s' l')) :
    sH = s' ∧ ∀ i j, i < j → lH i j = l' i j :=
  OneVertex.unique_in_chamber sH s' lH l' chamber (not_unique_reduced.1.symm.trans h)

end Q2

/-! ## Graphs without bulk vertices saturate MMI -/

variable {p t : Nat}

theorem entropy_bulkfree (g : RTGraph p t 0) (X : Finset (Fin p)) :
    g.entropy X = g.cutWeight X ∅ := by
  obtain ⟨B, hB⟩ := g.exists_min_cut X
  rw [← hB, Subsingleton.elim B ∅]

theorem term_mmi (c : Fin t → Fin p) (x y z : Fin p) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : Edge t 0 NNReal) :
    term c {x, y} ∅ e + term c {x, z} ∅ e + term c {y, z} ∅ e =
      term c {x} ∅ e + term c {y} ∅ e + term c {z} ∅ e + term c {x, y, z} ∅ e := by
  obtain ⟨u, v, w⟩ := e
  rcases u with a | a
  · rcases v with d | d
    · simp only [term, sd, Finset.mem_insert, Finset.mem_singleton]
      by_cases ha : c a = x <;> by_cases hb : c d = x <;>
        by_cases ha2 : c a = y <;> by_cases hb2 : c d = y <;>
        by_cases ha3 : c a = z <;> by_cases hb3 : c d = z <;>
        simp_all
    · exact d.elim0
  · exact a.elim0

theorem sum_mmi (c : Fin t → Fin p) (x y z : Fin p) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (es : List (Edge t 0 NNReal)) :
    (es.map (term c {x, y} ∅)).sum + (es.map (term c {x, z} ∅)).sum +
        (es.map (term c {y, z} ∅)).sum =
      (es.map (term c {x} ∅)).sum + (es.map (term c {y} ∅)).sum +
        (es.map (term c {z} ∅)).sum + (es.map (term c {x, y, z} ∅)).sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have := term_mmi c x y z hxy hxz hyz e
    calc _ = (term c {x, y} ∅ e + term c {x, z} ∅ e + term c {y, z} ∅ e) +
            ((es.map (term c {x, y} ∅)).sum + (es.map (term c {x, z} ∅)).sum +
              (es.map (term c {y, z} ∅)).sum) := by ring
      _ = _ := by rw [this, ih]; ring

/-- A graph without bulk vertices saturates MMI on any three distinct colours. -/
theorem mmi_bulkfree (g : RTGraph p t 0) (x y z : Fin p) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    g.entropy {x, y} + g.entropy {x, z} + g.entropy {y, z} =
      g.entropy {x} + g.entropy {y} + g.entropy {z} + g.entropy {x, y, z} := by
  obtain ⟨c, es⟩ := g
  simp only [entropy_bulkfree, cutWeight_eq]
  exact sum_mmi c x y z hxy hxz hyz es

/-- In the pair-light chamber, the one-vertex graph has strict MMI on A, B, C, so it is not
entropy equivalent to any graph without bulk vertices. -/
theorem no_bulkfree (s : Fin 5 → NNReal) (l : Fin 5 → Fin 5 → NNReal)
    (hC : ∀ i j, i ≠ j → 2 * (s i + s j) < ∑ k, s k) {t : Nat} (g : RTGraph 5 t 0) :
    ¬ EntropyEquiv (OneVertex.oneVertex s l) g := by
  intro h
  have hm := mmi_bulkfree g 0 1 2 (by decide) (by decide) (by decide)
  rw [← h, ← h, ← h, ← h, ← h, ← h, ← h] at hm
  have h012 : (OneVertex.oneVertex s l).entropy {0, 1, 2} =
      (OneVertex.oneVertex s l).entropy {3, 4} := by
    rw [← Graph.entropy_compl]; congr 1
  rw [h012] at hm
  have hr := congrArg (fun x : NNReal => (x : ℝ)) hm
  simp only [NNReal.coe_add] at hr
  rw [OneVertex.region_01, OneVertex.region_02, OneVertex.region_12, OneVertex.region_0,
    OneVertex.region_1, OneVertex.region_2, OneVertex.region_34] at hr
  have c34 := hC 3 4 (by decide)
  have c01 := hC 0 1 (by decide)
  have c02 := hC 0 2 (by decide)
  have c12 := hC 1 2 (by decide)
  rw [Fin.sum_univ_five] at c34 c01 c02 c12
  have q34 : 2 * ((s 3 : ℝ) + s 4) < s 0 + s 1 + s 2 + s 3 + s 4 := by exact_mod_cast c34
  have q01 : 2 * ((s 0 : ℝ) + s 1) < s 0 + s 1 + s 2 + s 3 + s 4 := by exact_mod_cast c01
  have q02 : 2 * ((s 0 : ℝ) + s 2) < s 0 + s 1 + s 2 + s 3 + s 4 := by exact_mod_cast c02
  have q12 : 2 * ((s 1 : ℝ) + s 2) < s 0 + s 1 + s 2 + s 3 + s 4 := by exact_mod_cast c12
  have n := fun i => (s i).2
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4
  rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
    min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
    min_eq_left (by linarith)] at hr
  linarith

end Emergence.Reconstruction
