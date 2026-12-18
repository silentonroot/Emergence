module

public import Emergence.Weighted
public import Mathlib.Basic.NNReal.Basic

/-! Price every pair of vertices separately. The input cuts witness an upper bound
on input entropy. Minimum output cuts then give one Boolean output labeling
for each choice of prices. Terminal copies may share an input word. -/
@[expose] public section

namespace Emergence.Fractional
open Weighted

variable {I J : Type} [Fintype I] [Fintype J] {p b : Nat}

def realDistance (a : I → NNReal) (x y : I → Bool) : ℝ := (distance a x y : NNReal)

def GraphValid (L : I → Finset (Fin p)) (R : J → Finset (Fin p)) (a : I → NNReal)
    (β : J → NNReal) : Prop := ∀ {t n : Nat} (g : RTGraph p t n),
    ∑ j, β j * g.entropy (R j) ≤ ∑ i, a i * g.entropy (L i)

def labels (L : I → Finset (Fin p)) (s : I → Finset (Fin b))
    (v : Vertex p b) (i : I) : Bool :=
  match v with
  | .inl c => decide (c ∈ L i)
  | .inr n => decide (n ∈ s i)

private noncomputable def priceGraph (w : Vertex p b × Vertex p b → NNReal) :
    RTGraph p p b :=
  ⟨id, Finset.univ.toList.map fun e => ⟨e.1, e.2, w e⟩⟩

private theorem priced_sum (w : Vertex p b × Vertex p b → NNReal)
    (L : I → Finset (Fin p)) (s : I → Finset (Fin b)) (a : I → NNReal) :
    ∑ i, a i * (priceGraph w).cutWeight (L i) (s i) =
    ∑ e : Vertex p b × Vertex p b, w e * distance a (labels L s e.1) (labels L s e.2) := by
  classical
  rw [cut_identity]
  have hword (v : Vertex p b) : word (priceGraph w) L s v = labels L s v := by
    cases v <;> rfl
  change ((Finset.univ.toList.map (fun e : Vertex p b × Vertex p b =>
    (⟨e.1, e.2, w e⟩ : Edge p b NNReal))).map _).sum = _
  simp only [List.map_map, Function.comp_def, hword, Finset.sum_map_toList, mul_comm]

theorem priced_cuts (L : I → Finset (Fin p)) (R : J → Finset (Fin p)) (a : I → NNReal)
    (β : J → NNReal) (valid : GraphValid L R a β) (s : I → Finset (Fin b))
    (price : Vertex p b × Vertex p b → ℝ) (hn : ∀ e, 0 ≤ price e) :
    ∃ t : J → Finset (Fin b),
      ∑ e : Vertex p b × Vertex p b, price e * (realDistance β (labels R t e.1) (labels R t e.2)) ≤
      ∑ e : Vertex p b × Vertex p b, price e * (realDistance a (labels L s e.1) (labels L s e.2)) := by
  let w (e : Vertex p b × Vertex p b) : NNReal := ⟨price e, hn e⟩
  let g := priceGraph w
  choose t ht using fun j => g.exists_min_cut (R j)
  refine ⟨t, ?_⟩
  have h : ∑ j, β j * g.cutWeight (R j) (t j) ≤ ∑ i, a i * g.cutWeight (L i) (s i) := by
    simp_rw [ht]
    exact (valid g).trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (g.entropy_le_cut _ _) zero_le)
  change _ ≤ ∑ i, a i * (priceGraph w).cutWeight (L i) (s i) at h
  rw [priced_sum w R t β, priced_sum w L s a] at h
  have line (d : Vertex p b × Vertex p b → NNReal) :
      ((∑ e, w e * d e : NNReal) : ℝ) = ∑ e, price e * (d e : ℝ) := by
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun e _ => NNReal.coe_mul (w e) (d e)
  unfold realDistance
  rw [← line (fun e => distance β (labels R t e.1) (labels R t e.2)),
      ← line (fun e => distance a (labels L s e.1) (labels L s e.2))]
  exact h

end Emergence.Fractional
