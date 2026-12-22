module
public import Emergence.RelationalMaps
public import Emergence.F7
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Int.Parity

@[expose] public section
namespace Emergence.F7Projection
open F7

/-- Index by the integer carrying the 20 input bits, ABC in the low bit. -/
def decode {k : ℕ} (C : Counts.Cert L R alpha beta Full k) (w : ℕ) (j : Fin 24) : ℤ :=
  C.value (fun i => w.testBit i.val) j

/-- Three native blocks of five rows, in the order E, B, B, T, T.
No symmetry of u is assumed. -/
def aggregate (u : ℕ → Fin 24 → ℤ) (h : ℤ) : ℤ :=
  ((u 9 15 - u 1 15 + (u 9 16 - u 1 16) - h) + u 1 15 + u 1 16 +
    (u 11 15 - u 10 15) + (u 11 15 - u 9 15)) +
  ((u 10 17 - u 2 17 + (u 10 15 - u 2 15) - h) + u 2 17 + u 2 15 +
    (u 14 17 - u 12 17) + (u 14 17 - u 10 17)) +
  ((u 12 16 - u 4 16 + (u 12 17 - u 4 17) - h) + u 4 16 + u 4 17 +
    (u 13 16 - u 9 16) + (u 13 16 - u 12 16))

theorem cancellation (u : ℕ → Fin 24 → ℤ) (h : ℤ) :
    aggregate u h = 2 * (u 11 15 + u 13 16 + u 14 17) - 3 * h := by
  unfold aggregate
  ring

/-- This implication leaves universal vanishing as a separate open problem. -/
theorem even_of_vanishing {k : ℕ} (C : Counts.Cert L R alpha beta Full k)
    (hz : aggregate (decode C) k = 0) : Even k := by
  let m := decode C 11 15 + decode C 13 16 + decode C 14 17
  have e : 2 * m - 3 * (k : ℤ) = 0 := (cancellation _ _).symm.trans hz
  have d : (2 : ℤ) ∣ (k : ℤ) := by
    refine ⟨m - k, ?_⟩
    calc
      (k : ℤ) = 2 * (m - k) - (2 * m - 3 * k) := by ring
      _ = _ := by rw [e, sub_zero]
  exact even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp d)

open Slack in
theorem odd_of_span {G I V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
    (s : I → G →+ ℤ) (h : G →+ ℤ) (e : G →+ V) (inj : Function.Injective e)
    (W : Set G) (hw : ∀ x ∈ W, feasible s x) (z : G) (ho : Odd (h z))
    (hz : e z ∈ Submodule.span ℚ (e '' W)) :
    ∃ y, feasible s y ∧ Odd (h y) := by
  have sub : W ⊆ {x | feasible s x} := fun x hx => hw x hx
  obtain ⟨x,hx,hxz⟩ := (RationalRepair.hull s e inj z).mp
    (Submodule.span_mono (Set.image_mono sub) hz)
  obtain ⟨n,hn⟩ := ho
  refine ⟨x + (x + z), Slack.add hx hxz, h x + n, ?_⟩
  rw [map_add, map_add, hn]
  ring

/-- Only the coordinates in the support of a candidate equality need to be
integral for the arithmetic test. No extension or feasibility follows. -/
theorem projected_veto {G : Type} [AddCommGroup G] (a : G →+ ℤ)
    (b h : ℤ) (z : G) (ho : Odd h) : 2 * a z + (2 * b + 1) * h ≠ 0 := by
  obtain ⟨m, rfl⟩ := ho
  have odd : Odd (2 * a z + (2 * b + 1) * (2 * m + 1)) :=
    ⟨a z + 2 * b * m + b + m, by ring⟩
  intro he
  rw [he] at odd
  exact Int.not_odd_zero odd

end Emergence.F7Projection
