module

public import Emergence.Reconstruction.Moves
import Mathlib.Tactic.Linarith

/-! # Eliminating bulk vertices of degree three (Phase 2, W3.2)

A bulk vertex with three incident edges can always be removed without changing any entropy.

* If one leg is at least the sum of the other two, the vertex always sits with that leg's
  endpoint in a minimum cut. Merging it into that endpoint preserves S (`heavy_equiv`).
* Otherwise the three legs satisfy the strict triangle inequalities and Y→Δ applies.

`y_elim` packages both cases: the star is replaced by at most three edges among its former
neighbours. With `pendant_equiv` (degree one) and `series_equiv` (degree two), this disconnects
every bulk vertex of degree at most three. The vertex stays in `Fin b` as an isolated vertex.
`lift_equiv` shows isolated vertices do not affect S. These reductions are standard for terminal cuts.
No originality is claimed. -/
@[expose] public section

namespace Emergence.Reconstruction

open Emergence

variable {p t b : Nat}

theorem heavy_le (su sv sw sx : Bool) (a b c : NNReal) (h : b + c ≤ a) :
    (if su = sv then 0 else b) + (if su = sw then 0 else c) ≤
      (if su = sx then 0 else a) + (if sv = sx then 0 else b) + (if sw = sx then 0 else c) := by
  have h' : (b : ℝ) + c ≤ a := by exact_mod_cast h
  rw [← NNReal.coe_le_coe]
  have := a.coe_nonneg; have := b.coe_nonneg; have := c.coe_nonneg
  cases su <;> cases sv <;> cases sw <;> cases sx <;> simp <;> linarith

/-- Heavy-leg contraction. A bulk vertex `i` whose leg to u has weight a ≥ b + c is merged
into u. Its legs to v and w become edges u–v and u–w. -/
theorem heavy_equiv (c : Fin t → Fin p) (u v w : Vertex t b) (i : Fin b) (a b' c' : NNReal)
    (es : List (Edge t b NNReal)) (hu : u ≠ .inr i) (hv : v ≠ .inr i) (hw : w ≠ .inr i)
    (h : Avoids i es) (hheavy : b' + c' ≤ a) :
    EntropyEquiv (⟨c, ⟨u, .inr i, a⟩ :: ⟨v, .inr i, b'⟩ :: ⟨w, .inr i, c'⟩ :: es⟩ : RTGraph p t b)
      ⟨c, ⟨u, v, b'⟩ :: ⟨u, w, c'⟩ :: es⟩ := by
  intro X
  refine entropy_eq_of_sim _ _ X (fun B => ⟨B, ?_⟩) (fun B => ⟨setTo B i (sd c X B u), ?_⟩)
  · simp only [cutWeight_eq, List.map_cons, List.sum_cons, term, ← add_assoc]
    exact add_le_add_left (heavy_le _ _ _ _ a b' c' hheavy) _
  · simp only [cutWeight_eq, List.map_cons, List.sum_cons, term, sd_setTo_self,
      sd_setTo_ne c X B i _ hu, sd_setTo_ne c X B i _ hv, sd_setTo_ne c X B i _ hw,
      sum_setTo c X B i _ h, ← add_assoc]
    by_cases h1 : sd c X B u = sd c X B v <;> by_cases h2 : sd c X B u = sd c X B w <;>
      simp [h1, h2, eq_comm]

/-- Every edge of the list joins two of the three given vertices. -/
def Among (u v w : Vertex t b) (es : List (Edge t b NNReal)) : Prop :=
  ∀ e ∈ es, (e.left = u ∨ e.left = v ∨ e.left = w) ∧ (e.right = u ∨ e.right = v ∨ e.right = w)

theorem Among.avoids {u v w : Vertex t b} {i : Fin b} {es : List (Edge t b NNReal)}
    (h : Among u v w es) (hu : u ≠ .inr i) (hv : v ≠ .inr i) (hw : w ≠ .inr i) : Avoids i es := by
  intro e he
  obtain ⟨hl, hr⟩ := h e he
  constructor
  · rcases hl with h | h | h <;> rw [h] <;> assumption
  · rcases hr with h | h | h <;> rw [h] <;> assumption

/-- Degree-three elimination. For all leg weights a, b, c ≥ 0, a star at a bulk vertex `i`
meeting no other edge is entropy equivalent to at most three edges among u, v, w. -/
theorem y_elim (c : Fin t → Fin p) (u v w : Vertex t b) (i : Fin b) (a b' c' : NNReal)
    (es : List (Edge t b NNReal)) (hu : u ≠ .inr i) (hv : v ≠ .inr i) (hw : w ≠ .inr i)
    (h : Avoids i es) :
    ∃ es' : List (Edge t b NNReal), es'.length ≤ 3 ∧ Among u v w es' ∧
      EntropyEquiv
        (⟨c, ⟨u, .inr i, a⟩ :: ⟨v, .inr i, b'⟩ :: ⟨w, .inr i, c'⟩ :: es⟩ : RTGraph p t b)
        ⟨c, es' ++ es⟩ := by
  rcases le_or_gt (b' + c') a with h1 | h1
  · exact ⟨[⟨u, v, b'⟩, ⟨u, w, c'⟩], by simp, by simp [Among],
      heavy_equiv c u v w i a b' c' es hu hv hw h h1⟩
  rcases le_or_gt (a + c') b' with h2 | h2
  · refine ⟨[⟨v, u, a⟩, ⟨v, w, c'⟩], by simp, by simp [Among], ?_⟩
    exact (perm_equiv c (List.Perm.swap _ _ _)).trans
      (heavy_equiv c v u w i b' a c' es hv hu hw h h2)
  rcases le_or_gt (a + b') c' with h3 | h3
  · refine ⟨[⟨w, u, a⟩, ⟨w, v, b'⟩], by simp, by simp [Among], ?_⟩
    have hp : (⟨u, .inr i, a⟩ :: ⟨v, .inr i, b'⟩ :: ⟨w, .inr i, c'⟩ :: es :
        List (Edge t b NNReal)).Perm (⟨w, .inr i, c'⟩ :: ⟨u, .inr i, a⟩ :: ⟨v, .inr i, b'⟩ :: es) :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    exact (perm_equiv c hp).trans (heavy_equiv c w u v i c' a b' es hw hu hv h h3)
  -- Strict triangle inequalities: Y→Δ with P = (a+b-c)/2, Q = (b+c-a)/2, R = (a+c-b)/2.
  have r1 : (c' : ℝ) < a + b' := by exact_mod_cast h3
  have r2 : (b' : ℝ) < a + c' := by exact_mod_cast h2
  have r3 : (a : ℝ) < b' + c' := by exact_mod_cast h1
  let P : NNReal := ⟨((a : ℝ) + b' - c') / 2, by linarith⟩
  let Q : NNReal := ⟨((b' : ℝ) + c' - a) / 2, by linarith⟩
  let R : NNReal := ⟨((a : ℝ) + c' - b') / 2, by linarith⟩
  have hPR : P + R = a := NNReal.eq (by
    rw [NNReal.coe_add]; change ((a : ℝ) + b' - c') / 2 + ((a : ℝ) + c' - b') / 2 = a; ring)
  have hPQ : P + Q = b' := NNReal.eq (by
    rw [NNReal.coe_add]; change ((a : ℝ) + b' - c') / 2 + ((b' : ℝ) + c' - a) / 2 = b'; ring)
  have hQR : Q + R = c' := NNReal.eq (by
    rw [NNReal.coe_add]; change ((b' : ℝ) + c' - a) / 2 + ((a : ℝ) + c' - b') / 2 = c'; ring)
  refine ⟨[⟨u, v, P⟩, ⟨v, w, Q⟩, ⟨u, w, R⟩], by simp, by simp [Among], ?_⟩
  have hΔ := delta_equiv c u v w i P Q R es hu hv hw h
  rw [hPR, hPQ, hQR] at hΔ
  exact hΔ.symm

end Emergence.Reconstruction
