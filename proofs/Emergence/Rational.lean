module

public import Emergence.Realizable
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Emergence.Weighted

/-- The positive part of a signed rational coefficient as a nonnegative real. -/
def positivePart (c : ℚ) : NNReal := ⟨max (c : ℝ) 0, le_max_right _ _⟩

private theorem parts (c : ℚ) : (positivePart c : ℝ) - (positivePart (-c) : ℝ) = (c : ℝ) := by
  change max (c : ℝ) 0 - max ((-c : ℚ) : ℝ) 0 = _
  rw [Rat.cast_neg]
  by_cases h : 0 ≤ (c : ℝ)
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · have hn := le_of_not_ge h
    simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]

/-- Soundness for one signed coefficient per region, with zeros allowed.
Positive entries give the input weights, negative entries the output weights.
Zero-weight coordinates may occur on either side. -/
theorem signed_rational_sound {I : Type} [Fintype I] {p t b : Nat} (g : RTGraph p t b)
    (regions : I → Finset (Fin p)) (c : I → ℚ) (D : (I → Bool) → Prop)
    (cover : Covered g regions D) (f : (I → Bool) → I → Bool)
    (boundary : ∀ colour, f (pin regions colour) = pin regions colour)
    (lip : ∀ x, D x → ∀ y, D y →
      distance (fun i => positivePart (-c i)) (f x) (f y) ≤ distance (fun i => positivePart (c i)) x y) :
    0 ≤ ∑ i, (c i : ℝ) * (g.entropy (regions i) : ℝ) := by
  have h := sound_on g regions regions _ _ D cover f boundary lip
  have hc : ∑ i, (positivePart (-c i) : ℝ) * (g.entropy (regions i) : ℝ) ≤
      ∑ i, (positivePart (c i) : ℝ) * (g.entropy (regions i) : ℝ) := by exact_mod_cast h
  have eqn (i : I) : (c i : ℝ) * (g.entropy (regions i) : ℝ) =
      (positivePart (c i) : ℝ) * g.entropy (regions i) -
      (positivePart (-c i) : ℝ) * g.entropy (regions i) := by rw [← sub_mul, parts]
  simp_rw [eqn, Finset.sum_sub_distrib]
  exact sub_nonneg.mpr hc

theorem integer_scale_iff {I : Type} [Fintype I] (coeff : I → ℤ) (s : I → ℝ)
    {k : ℤ} (hk : 0 < k) :
    (0 ≤ ∑ i, ((k * coeff i : ℤ) : ℝ) * s i) ↔ 0 ≤ ∑ i, (coeff i : ℝ) * s i := by
  simp only [Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg_iff_of_pos_left (by exact_mod_cast hk : (0 : ℝ) < k)

end Emergence.Weighted
