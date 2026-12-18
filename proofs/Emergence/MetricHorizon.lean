module

public import Emergence.ParityLocking
import Mathlib.Tactic.Linarith

/-! # Metric Violation Graph Necessity & Cubical 2-Face Slack-Exclusion Curvature

Machine-checked Lean 4 formalization of Captain Wave `CW-20261209-P33` Rank 3
(Captain 1 Proposal 1 Theorems 1.1 & 1.2):

1. **Cubical 2-Face Slack-Exclusion Law (`cubical_2face_slack_exclusion`):**
   On any weighted hypercube `{0,1}^I` with map `f : (I → Bool) → J → Nat`, for any vertex `u`
   and directions `a, b : I`, let the 2-face edges be
   `e₁ = (u, flip u a)` (weight `α a`), `e₂ = (flip u a, flip (flip u a) b)` (weight `α b`),
   `e₃ = (flip u b, flip (flip u a) b)` (weight `α a`), `e₄ = (u, flip u b)` (weight `α b`),
   with integer edge slack `s(x, y, w) := (w : Int) - (l1 (f x) (f y) : Int)`. Then:
   `s(e₂) + s(e₃) + s(e₄) ≤ 2 * (α b : Int) + s(e₁)`.
2. **Unit-Weight `α_b = 1` Exact Tightness & Interval-Monotonicity Corollary
   (`unit_2face_forces_all3_tight`, `unit_2face_coordinate_monotone`):**
   When `f` has excess `≥ 2` on `e₁` (`s(e₁) ≤ -2`), `α b = 1`, and the other three 2-face edges
   are non-violated (`s(e₂), s(e₃), s(e₄) ≥ 0`), ALL THREE other edges — including the opposite
   edge `e₃` of arbitrary weight `α a ∈ {2, 4, ...}` — are forced to be exact-tight (`s = 0`),
   and every coordinate `j : J` satisfies interval monotonicity along `u → u⊕b → u⊕a⊕b → u⊕a`.
3. **Metric Violation Graph Vertex-Cover Necessity (`walk_excess_lower_bound`,
   `metric_violation_vertex_cover_necessity`):**
   For any walk `x₀, x₁, ..., xₘ` in `{0,1}^I`, `l1 (g x₀) (g xₘ) ≤ walkDist + walkEx`.
   Consequently, if `g` agrees with `f` off a free region `U` and satisfies global contraction,
   then `U` MUST be a vertex cover of the Metric Violation Graph `V(f)`. -/

@[expose] public section
namespace Emergence.MetricHorizon

open Weighted Counts ParityLocking
open scoped BigOperators

section CubicalSlackExclusion

variable {I J : Type} [Fintype J] [DecidableEq I]

/-- Flip bit `i` of a hypercube word `u : I → Bool`. -/
def flipBit (u : I → Bool) (i : I) : I → Bool :=
  fun k => if k = i then !(u i) else u k

/-- Signed integer edge slack `w - l1 (f x) (f y)`. Negative iff edge is violated. -/
def edgeSlack (f : (I → Bool) → J → Nat) (x y : I → Bool) (w : Nat) : Int :=
  (w : Int) - (l1 (f x) (f y) : Int)

private theorem l1_triangle_int (u v w : J → Nat) :
    (l1 u w : Int) ≤ (l1 u v : Int) + (l1 v w : Int) := by
  have hnat : l1 u w ≤ l1 u v + l1 v w := by
    unfold l1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact Nat.dist.triangle_inequality (u j) (v j) (w j)
  exact_mod_cast hnat

private theorem l1_symm_int (u v : J → Nat) : (l1 u v : Int) = (l1 v u : Int) := by
  congr 1
  unfold l1
  apply Finset.sum_congr rfl
  intro j _
  exact Nat.dist_comm (u j) (v j)

/-- **Theorem 1.2 (Cubical 2-Face Slack-Exclusion Law):**
For any map `f : (I → Bool) → J → Nat`, any vertex `u`, and any directions `a, b : I`,
`s(e₂) + s(e₃) + s(e₄) ≤ 2 * α b + s(e₁)` (`α a` cancels identically). -/
theorem cubical_2face_slack_exclusion
    (α : I → Nat) (f : (I → Bool) → J → Nat) (u : I → Bool) (a b : I) :
    let ua := flipBit u a
    let ub := flipBit u b
    let uab := flipBit ua b
    edgeSlack f ua uab (α b) + edgeSlack f ub uab (α a) + edgeSlack f u ub (α b) ≤
      2 * (α b : Int) + edgeSlack f u ua (α a) := by
  dsimp only [edgeSlack]
  have h1 := l1_triangle_int (f u) (f (flipBit u b)) (f (flipBit (flipBit u a) b))
  have h2 := l1_triangle_int (f u) (f (flipBit (flipBit u a) b)) (f (flipBit u a))
  have hs := l1_symm_int (f (flipBit u a)) (f (flipBit (flipBit u a) b))
  linarith

/-- **Unit-Weight Tightness Corollary:** If `e₁` has excess `≥ 2` (`edgeSlack ≤ -2`),
`α b = 1`, and the other three edges of the 2-face are non-violated (`edgeSlack ≥ 0`),
then ALL THREE of `e₂, e₃, e₄` are forced to be exact-tight (`edgeSlack = 0`),
including the opposite edge `e₃` of arbitrary weight `α a`. -/
theorem unit_2face_forces_all3_tight
    (α : I → Nat) (f : (I → Bool) → J → Nat) (u : I → Bool) (a b : I)
    (hb1 : α b = 1)
    (hviol : edgeSlack f u (flipBit u a) (α a) ≤ -2)
    (h2 : 0 ≤ edgeSlack f (flipBit u a) (flipBit (flipBit u a) b) (α b))
    (h3 : 0 ≤ edgeSlack f (flipBit u b) (flipBit (flipBit u a) b) (α a))
    (h4 : 0 ≤ edgeSlack f u (flipBit u b) (α b)) :
    edgeSlack f (flipBit u a) (flipBit (flipBit u a) b) (α b) = 0 ∧
    edgeSlack f (flipBit u b) (flipBit (flipBit u a) b) (α a) = 0 ∧
    edgeSlack f u (flipBit u b) (α b) = 0 := by
  have hlaw := cubical_2face_slack_exclusion α f u a b
  dsimp only at hlaw
  rw [hb1] at hlaw h2 h4 ⊢
  omega

/-- **Coordinate-Wise Interval Monotonicity Corollary:** Under exact 2-face equality
`l1(u, ub) + l1(ub, uab) + l1(uab, ua) = l1(u, ua)`, EVERY coordinate `j : J` lies
monotonically in `[min(f u j, f ua j), max(f u j, f ua j)]` at both `ub` and `uab`. -/
theorem unit_2face_coordinate_monotone
    (f : (I → Bool) → J → Nat) (u : I → Bool) (a b : I)
    (heq : l1 (f u) (f (flipBit u b)) +
           l1 (f (flipBit u b)) (f (flipBit (flipBit u a) b)) +
           l1 (f (flipBit (flipBit u a) b)) (f (flipBit u a)) =
           l1 (f u) (f (flipBit u a))) (j : J) :
    min (f u j) (f (flipBit u a) j) ≤ f (flipBit u b) j ∧
    f (flipBit u b) j ≤ max (f u j) (f (flipBit u a) j) ∧
    min (f u j) (f (flipBit u a) j) ≤ f (flipBit (flipBit u a) b) j ∧
    f (flipBit (flipBit u a) b) j ≤ max (f u j) (f (flipBit u a) j) := by
  classical
  let ua := flipBit u a
  let ub := flipBit u b
  let uab := flipBit ua b
  let lhs : J → Nat := fun k =>
    Nat.dist (f u k) (f ub k) + Nat.dist (f ub k) (f uab k) + Nat.dist (f uab k) (f ua k)
  let rhs : J → Nat := fun k => Nat.dist (f u k) (f ua k)
  have hle : ∀ k : J, rhs k ≤ lhs k := by
    intro k
    have t1 := Nat.dist.triangle_inequality (f u k) (f ub k) (f uab k)
    have t2 := Nat.dist.triangle_inequality (f u k) (f uab k) (f ua k)
    dsimp [lhs, rhs]; omega
  have hsum : ∑ k : J, lhs k = ∑ k : J, rhs k := by
    dsimp [lhs, rhs]
    simp only [Finset.sum_add_distrib]
    exact heq
  have hj_eq : lhs j = rhs j := by
    have hsplit_l := (Finset.add_sum_erase Finset.univ lhs (Finset.mem_univ j)).symm
    have hsplit_r := (Finset.add_sum_erase Finset.univ rhs (Finset.mem_univ j)).symm
    have hrest : ∑ k ∈ Finset.univ.erase j, rhs k ≤ ∑ k ∈ Finset.univ.erase j, lhs k :=
      Finset.sum_le_sum fun k _ => hle k
    have hj_le := hle j
    omega
  dsimp [lhs, rhs, ua, ub, uab, Nat.dist] at hj_eq ⊢
  omega

end CubicalSlackExclusion

/-! ## Section 2 · Metric Violation Graph Vertex-Cover Necessity (Theorem 1.1) -/

section MetricViolationGraph

variable {I J : Type} [Fintype I] [Fintype J]

/-- Excess of an edge `(x, y)` under `f` with capacity `w`. -/
def edgeExcess (f : (I → Bool) → J → Nat) (x y : I → Bool) (w : Nat) : Nat :=
  l1 (f x) (f y) - w

/-- Pairwise excess of `(x, y)` in the Metric Violation Graph `V(f)`. -/
def pairExcess (α : I → Nat) (f : (I → Bool) → J → Nat) (x y : I → Bool) : Nat :=
  l1 (f x) (f y) - distance α x y

/-- Metric Violation Graph predicate: `{x, y} ∈ V(f)` iff `l1 (f x) (f y) > distance α x y`. -/
def InViolationGraph (α : I → Nat) (f : (I → Bool) → J → Nat) (x y : I → Bool) : Prop :=
  distance α x y < l1 (f x) (f y)

/-- Total weighted distance along a walk `x₀, xs`. -/
def walkDist (α : I → Nat) : (I → Bool) → List (I → Bool) → Nat
  | _, [] => 0
  | cur, y :: ys => distance α cur y + walkDist α y ys

/-- Total step excess along a walk `x₀, xs`. -/
def walkEx (α : I → Nat) (g : (I → Bool) → J → Nat) : (I → Bool) → List (I → Bool) → Nat
  | _, [] => 0
  | cur, y :: ys => edgeExcess g cur y (distance α cur y) + walkEx α g y ys

/-- Final endpoint of a walk `x₀, xs`. -/
def walkLast : (I → Bool) → List (I → Bool) → (I → Bool)
  | cur, [] => cur
  | _, y :: ys => walkLast y ys

/-- **Walk Excess Lower Bound (`walk_excess_lower_bound`):**
For any walk `x₀, x₁, ..., xₘ` in `{0,1}^I` and ANY map `g : (I → Bool) → J → Nat`,
`l1 (g x₀) (g (walkLast x₀ xs)) ≤ walkDist α x₀ xs + walkEx α g x₀ xs`. -/
theorem walk_excess_lower_bound (α : I → Nat) (g : (I → Bool) → J → Nat)
    (x0 : I → Bool) (xs : List (I → Bool)) :
    l1 (g x0) (g (walkLast x0 xs)) ≤ walkDist α x0 xs + walkEx α g x0 xs := by
  induction xs generalizing x0 with
  | nil => simp [walkLast, walkDist, walkEx, l1, Nat.dist]
  | cons y ys ih =>
    simp only [walkLast, walkDist, walkEx]
    have htri : l1 (g x0) (g (walkLast y ys)) ≤
        l1 (g x0) (g y) + l1 (g y) (g (walkLast y ys)) := by
      unfold l1; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => Nat.dist.triangle_inequality _ _ _
    have hih := ih y
    have hex : l1 (g x0) (g y) ≤ distance α x0 y + edgeExcess g x0 y (distance α x0 y) := by
      unfold edgeExcess; omega
    omega

/-- **Theorem 1.1 (Metric-Horizon Vertex-Cover Necessity):**
If `g` extends `f` off a free region `U` (`∀ b ∉ U, g b = f b`) and satisfies global
contraction on `{0,1}^I` (`∀ x y, l1 (g x) (g y) ≤ distance α x y`), then `U` MUST be a
vertex cover of the Metric Violation Graph `V(f)` (equivalently, the frozen boundary `B = Uᶜ`
is an independent set in `V(f)`). -/
theorem metric_violation_vertex_cover_necessity
    (α : I → Nat) (f g : (I → Bool) → J → Nat) (U : (I → Bool) → Prop)
    (hagree : ∀ b, ¬ U b → g b = f b)
    (hcon : ∀ x y, l1 (g x) (g y) ≤ distance α x y)
    {x y : I → Bool} (hviol : InViolationGraph α f x y) :
    U x ∨ U y := by
  by_contra h
  push Not at h
  rcases h with ⟨hx, hy⟩
  have h1 := hcon x y
  rw [hagree x hx, hagree y hy] at h1
  unfold InViolationGraph at hviol
  omega

end MetricViolationGraph

end Emergence.MetricHorizon
