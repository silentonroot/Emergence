module

public import Emergence.Reconstruction.ChamberKernel
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The one-vertex graph on any number of terminals (Phase 2, Q1′)

`oneVertexN s l` has terminals `0 .. n-1` (colour = id), one interior vertex joined to terminal
`i` with weight `s i`, and a terminal edge `i – j` of weight `l i j` for each `i < j`.

* `entropy_eq`. For every region `X`, its min-cut entropy is `PairLight.ent` of the legs and the
  symmetrized table `lsym l`. This extends `PairLight.bridge` (five terminals, singletons and
  pairs) to all `n` and all regions.
* `fibre_iff`. Two such graphs whose legs have the same light sides on every region have equal
  entropy functions iff the difference of their parameters lies in the kernel of
  `ChamberKernel.phi`, so `kernel_iff` and `kernel_iff_dominant` classify it exactly.
  This is a statement within one chamber only. -/

@[expose] public section

namespace Emergence.Reconstruction.OneVertexN
open Emergence Emergence.Graph Finset Emergence.Reconstruction.PairLight
  Emergence.Reconstruction.ChamberKernel

variable {n : ℕ}

/-- Symmetrization of an upper-triangular terminal-edge table. -/
noncomputable def lsym (l : Fin n → Fin n → NNReal) : Fin n → Fin n → ℝ :=
  fun i j => if i < j then (l i j : ℝ) else if j < i then (l j i : ℝ) else 0

lemma lsym_symm (l : Fin n → Fin n → NNReal) (i j : Fin n) : lsym l i j = lsym l j i := by
  unfold lsym
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

def legs (s : Fin n → NNReal) : List (Edge n 1 NNReal) :=
  List.ofFn fun i => ⟨.inl i, .inr 0, s i⟩

def terms (l : Fin n → Fin n → NNReal) : List (Edge n 1 NNReal) :=
  (List.ofFn fun i => List.ofFn fun j => ⟨.inl i, .inl j, if i < j then l i j else 0⟩).flatten

/-- One interior vertex on `n` terminals. -/
def oneVertexN (s : Fin n → NNReal) (l : Fin n → Fin n → NNReal) : RTGraph n n 1 :=
  ⟨id, legs s ++ terms l⟩

lemma cutWeight_eq (s : Fin n → NNReal) (l : Fin n → Fin n → NNReal) (X : Finset (Fin n))
    (B : Finset (Fin 1)) :
    ((oneVertexN s l).cutWeight X B : ℝ) =
      (∑ i, if (i ∈ X ↔ (0 : Fin 1) ∈ B) then 0 else (s i : ℝ)) +
        ∑ i, ∑ j, if (i ∈ X ↔ j ∈ X) then 0 else if i < j then (l i j : ℝ) else 0 := by
  simp only [cutWeight, oneVertexN, legs, terms, List.map_append, List.sum_append,
    List.map_ofFn, List.map_flatten, List.sum_flatten, List.sum_ofFn, Function.comp_def,
    side, id, NNReal.coe_add, NNReal.coe_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    by_cases hi : i ∈ X <;> by_cases hB : (0 : Fin 1) ∈ B <;> simp [hi, hB]
  · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> by_cases hij : i < j <;> simp [hi, hj, hij]

lemma sum_univ_ite (f : Fin n → ℝ) (Y : Finset (Fin n)) :
    ∑ i ∈ Y, f i = ∑ i, if i ∈ Y then f i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma terms_eq (l : Fin n → Fin n → NNReal) (X : Finset (Fin n)) :
    (∑ i, ∑ j, if (i ∈ X ↔ j ∈ X) then 0 else if i < j then (l i j : ℝ) else 0) =
      ∑ i ∈ X, ∑ j ∈ Xᶜ, lsym l i j := by
  have h1 : ∑ i ∈ X, ∑ j ∈ Xᶜ, lsym l i j =
      ∑ i, ∑ j, ((if i ∈ X ∧ j ∉ X ∧ i < j then (l i j : ℝ) else 0) +
        (if i ∈ X ∧ j ∉ X ∧ j < i then (l j i : ℝ) else 0)) := by
    rw [sum_univ_ite (fun i => ∑ j ∈ Xᶜ, lsym l i j) X]
    apply Finset.sum_congr rfl; intro i _
    rw [sum_univ_ite (fun j => lsym l i j) Xᶜ]
    split_ifs with hi
    · apply Finset.sum_congr rfl; intro j _
      unfold lsym
      by_cases hj : j ∈ X <;> rcases lt_trichotomy i j with h | h | h <;>
        simp [hi, hj, h, not_lt.mpr h.le]
    · symm; apply Finset.sum_eq_zero; intro j _; simp [hi]
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i ∈ X ∧ j ∉ X ∧ j < i then (l j i : ℝ) else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> by_cases hij : i < j <;> simp [hi, hj, hij]

/-- Graph-to-formula correspondence for any `n` and every region. -/
theorem entropy_eq (s : Fin n → NNReal) (l : Fin n → Fin n → NNReal) (X : Finset (Fin n)) :
    ((oneVertexN s l).entropy X : ℝ) = ent (fun i => (s i : ℝ)) (lsym l) X := by
  rw [OneVertex.entropy_one, NNReal.coe_min, cutWeight_eq, cutWeight_eq, terms_eq]
  unfold ent
  have hE : (∑ i, if (i ∈ X ↔ (0 : Fin 1) ∈ (∅ : Finset (Fin 1))) then 0 else (s i : ℝ)) =
      ∑ i ∈ X, (s i : ℝ) := by
    rw [sum_univ_ite (fun i => (s i : ℝ)) X]
    apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ X <;> simp [hi]
  have hF : (∑ i, if (i ∈ X ↔ (0 : Fin 1) ∈ ({0} : Finset (Fin 1))) then 0 else (s i : ℝ)) =
      ∑ i ∈ Xᶜ, (s i : ℝ) := by
    rw [sum_univ_ite (fun i => (s i : ℝ)) Xᶜ]
    apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ X <;> simp [hi]
  rw [hE, hF, min_add_add_right, add_comm]

/-- Within one chamber, equal entropy functions are exactly kernel differences. -/
theorem fibre_iff (s s' : Fin n → NNReal) (l l' : Fin n → Fin n → NNReal)
    (hsame : ∀ X, light (fun i => (s' i : ℝ)) X = light (fun i => (s i : ℝ)) X) :
    (∀ X, (oneVertexN s' l').entropy X = (oneVertexN s l).entropy X) ↔
      ∀ X, phi (fun i => (s i : ℝ)) (fun i => (s' i : ℝ) - s i)
        (fun i j => lsym l' i j - lsym l i j) X = 0 := by
  have key : ∀ X, ((oneVertexN s' l').entropy X : ℝ) - (oneVertexN s l).entropy X =
      phi (fun i => (s i : ℝ)) (fun i => (s' i : ℝ) - s i)
        (fun i j => lsym l' i j - lsym l i j) X := fun X => by
    rw [entropy_eq, entropy_eq]
    exact ent_sub _ _ _ _ X (hsame X)
  constructor
  · intro h X; rw [← key X, h X, sub_self]
  · intro h X
    have := key X
    rw [h X, sub_eq_zero] at this
    exact_mod_cast this

end Emergence.Reconstruction.OneVertexN
