module
public import Emergence.F7Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounding and edge-excess lemmas for contraction maps, valid for any number of parties:
1. `NearestRounding`, `nearestRounding_shift_iff`, `cert_rounding_shift`:
   For any finite weighted cube `(I, J, L, R, a, b', D)` and any divisor `d > 0`,
   shifting an integral table by `d • U` commutes with coordinatewise floor/ceiling
   nearest rounding and transfers valid rounded certificates forward (`W_t + d • U`).
2. `edgeExcess`, `edgeExcess_nonincreasing`, `edgeExcess_permanent`:
   For any output dimension `m`, if a reference displacement `dr` satisfies the edge
   budget `∑ |dr j| ≤ hR * α`, then the exact edge excess `g(k) = ∑ |dy j + k·dr j| - (h + k·hR)·α`
   is nonincreasing in `k : ℕ`. Moreover, when the reference edge is tight (`∑ |dr j| = hR * α`)
   and the signed asymptotic intercept `asympIntercept dy dr h α > 0`, then `g(k) > 0` for
   EVERY `k : ℕ` (soundness of permanent-clause exclusions in monotone `Y + k·R` families).
3. Sharp counterexamples (`counterexample_positive_slack`, `counterexample_nonpositive_intercept`)
   demonstrating necessity of both hypotheses in `edgeExcess_permanent`.
4. `f7_submillion_conductor`: conditional conductor upper bound `967,008` from
   `FullAt 4`, `FullAt 894`, and `FullAt 966117`. -/

@[expose] public section

namespace Emergence.MonotoneRounding

open Emergence.Counts Emergence.Weighted Emergence.F7 Emergence.F7Packed Emergence.F7Spectrum

section RoundingShift

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}
  {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
  {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}

/-- Coordinatewise nearest rounding of `W / d` (each entry lies in `[⌊W/d⌋, ⌈W/d⌉]`). -/
def NearestRounding (W : (I → Bool) → J → Nat) (d : Nat) (g : (I → Bool) → J → Nat) : Prop :=
  ∀ x j, W x j / d ≤ g x j ∧ g x j ≤ (W x j + (d - 1)) / d

omit [Fintype I] [Fintype J] in
theorem nearestRounding_shift_iff (W u g : (I → Bool) → J → Nat) {d : Nat} (hd : 0 < d) :
    NearestRounding (fun x j => W x j + d * u x j) d (fun x j => g x j + u x j) ↔
      NearestRounding W d g := by
  constructor <;> intro h x j <;> have hxj := h x j
  · rw [Nat.add_mul_div_left _ _ hd] at hxj
    have hcomm : W x j + d * u x j + (d - 1) = W x j + (d - 1) + d * u x j := by omega
    rw [hcomm, Nat.add_mul_div_left _ _ hd] at hxj
    exact ⟨Nat.le_of_add_le_add_right hxj.1, Nat.le_of_add_le_add_right hxj.2⟩
  · rw [Nat.add_mul_div_left _ _ hd]
    have hcomm : W x j + d * u x j + (d - 1) = W x j + (d - 1) + d * u x j := by omega
    rw [hcomm, Nat.add_mul_div_left _ _ hd]
    exact ⟨Nat.add_le_add_right hxj.1 _, Nat.add_le_add_right hxj.2 _⟩

/-- Forward transfer of valid nearest roundings under shifting by `d • U`. -/
theorem cert_rounding_shift {h hU d : Nat} (hd : 0 < d)
    (W : (I → Bool) → J → Nat)
    (C : Cert L R a b' D h) (U : Cert L R a b' D hU)
    (hround : NearestRounding W d C.value) :
    NearestRounding (fun x j => W x j + d * U.value x j) d (C.add U).value :=
  (nearestRounding_shift_iff W U.value C.value hd).mpr hround

end RoundingShift

section EdgeExcess

/-- Exact edge excess `g(k) = ‖dy + k·dr‖₁ - (h + k·hR)·α` for arbitrary dimension `m`. -/
def edgeExcess {m : Nat} (dy dr : Fin m → Int) (h hR α k : Nat) : Int :=
  (∑ j : Fin m, |dy j + (k : Int) * dr j|) - ((h + k * hR) * α : Nat)

/-- Per-coordinate asymptotic signed contribution along `dr`. -/
def signedCoord (y r : Int) : Int :=
  if 0 < r then y else if r < 0 then -y else |y|

/-- Exact asymptotic intercept `c_e = ∑_{dr_j ≠ 0} sgn(dr_j)·dy_j + ∑_{dr_j = 0} |dy_j| - h·α`. -/
def asympIntercept {m : Nat} (dy dr : Fin m → Int) (h α : Nat) : Int :=
  (∑ j : Fin m, signedCoord (dy j) (dr j)) - (h * α : Nat)

private theorem abs_add_mul_ge_signedCoord (y r : Int) (k : Nat) :
    (k : Int) * |r| + signedCoord y r ≤ |y + (k : Int) * r| := by
  unfold signedCoord
  by_cases hpos : 0 < r
  · simp only [hpos, ↓reduceIte, abs_of_pos hpos]
    have h1 : (k : Int) * r + y = y + (k : Int) * r := by ring
    rw [h1]
    exact le_abs_self _
  · simp only [hpos, ↓reduceIte]
    by_cases hneg : r < 0
    · simp only [hneg, ↓reduceIte, abs_of_neg hneg]
      have h1 : (k : Int) * -r + -y = -(y + (k : Int) * r) := by ring
      rw [h1]
      exact neg_le_abs _
    · simp only [hneg, ↓reduceIte]
      have hr0 : r = 0 := by omega
      simp [hr0]

theorem edgeExcess_nonincreasing {m : Nat} (dy dr : Fin m → Int) (h hR α : Nat)
    (hR_ok : (∑ j : Fin m, |dr j|) ≤ (hR * α : Nat)) (k : Nat) :
    edgeExcess dy dr h hR α (k + 1) ≤ edgeExcess dy dr h hR α k := by
  unfold edgeExcess
  have hsum :
      (∑ j : Fin m, |dy j + ((k + 1 : Nat) : Int) * dr j|) ≤
        (∑ j : Fin m, |dy j + (k : Int) * dr j|) + (∑ j : Fin m, |dr j|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hrew : dy j + ((k + 1 : Nat) : Int) * dr j = (dy j + (k : Int) * dr j) + dr j := by
      push_cast
      ring
    rw [hrew]
    exact abs_add_le _ _
  have hcap : (((h + (k + 1) * hR) * α : Nat) : Int) =
      (((h + k * hR) * α : Nat) : Int) + ((hR * α : Nat) : Int) := by
    push_cast
    ring
  linarith

theorem edgeExcess_ge_asympIntercept {m : Nat} (dy dr : Fin m → Int) (h hR α : Nat)
    (hR_tight : (∑ j : Fin m, |dr j|) = (hR * α : Nat)) (k : Nat) :
    asympIntercept dy dr h α ≤ edgeExcess dy dr h hR α k := by
  unfold asympIntercept edgeExcess
  have hsum :
      (k : Int) * (∑ j : Fin m, |dr j|) + (∑ j : Fin m, signedCoord (dy j) (dr j)) ≤
        ∑ j : Fin m, |dy j + (k : Int) * dr j| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_add_mul_ge_signedCoord (dy j) (dr j) k
  rw [hR_tight] at hsum
  have hcap : (((h + k * hR) * α : Nat) : Int) =
      ((h * α : Nat) : Int) + (k : Int) * ((hR * α : Nat) : Int) := by
    push_cast
    ring
  linarith

/-- Soundness of permanent edge obstruction: if reference slack is zero and `asympIntercept > 0`,
no nonnegative integer multiple `k` can heal the edge (`edgeExcess > 0` for all `k`). -/
theorem edgeExcess_permanent {m : Nat} (dy dr : Fin m → Int) (h hR α : Nat)
    (hR_tight : (∑ j : Fin m, |dr j|) = (hR * α : Nat))
    (hpos : 0 < asympIntercept dy dr h α) (k : Nat) :
    0 < edgeExcess dy dr h hR α k :=
  lt_of_lt_of_le hpos (edgeExcess_ge_asympIntercept dy dr h hR α hR_tight k)

/-- Sharp failure when `hR_tight` is dropped (positive reference slack heals at `k = 1`). -/
theorem counterexample_positive_slack :
    let dy : Fin 3 → Int := ![0, 1, 1]
    let dr : Fin 3 → Int := ![0, 0, 0]
    0 < asympIntercept dy dr 1 1 ∧ edgeExcess dy dr 1 1 1 1 = 0 := by
  decide

/-- Sharp failure when `asympIntercept > 0` is dropped (tight reference with opposite sign heals at `k = 1`). -/
theorem counterexample_nonpositive_intercept :
    let dy : Fin 3 → Int := ![-1, 0, 0]
    let dr : Fin 3 → Int := ![1, 0, 0]
    (∑ j : Fin 3, |dr j|) = ((1 * 1 : Nat) : Int) ∧
      0 < edgeExcess dy dr 0 1 1 0 ∧ edgeExcess dy dr 0 1 1 1 = -1 := by
  decide

end EdgeExcess

section F7Submillion

/-- Conditional conductor bound: given `FullAt 4`, `FullAt 894`, and `FullAt 966117`,
every integer height `n ≥ 967008` is feasible on the full F7 cube. -/
theorem f7_submillion_conductor (u : FullAt 4) (e : FullAt 894) (o : FullAt 966117) :
    ∀ n : Nat, 967008 ≤ n → Nonempty (FullAt n) := by
  intro n hn
  have hstep : ∀ (a : Nat), FullAt a → ∀ t : Nat, Nonempty (FullAt (a + 4 * t)) := by
    intro a ca t
    induction t with
    | zero => exact ⟨ca⟩
    | succ t ih =>
      rcases ih with ⟨ct⟩
      have hsum : a + 4 * (t + 1) = (a + 4 * t) + 4 := by omega
      rw [hsum]
      exact ⟨ct.add u⟩
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hzero : FullAt 0 := by
      refine {
        pin_mem := fun _ => trivial
        value := fun _ _ => 0
        bound := fun _ _ => by simp
        boundary := fun _ _ => by simp
        contracts := fun _ _ _ _ => by simp [l1]
      }
    have hq : n = 0 + 4 * (n / 4) := by omega
    rw [hq]
    exact hstep 0 hzero (n / 4)
  · have hq : n = 966117 + 4 * ((n - 966117) / 4) := by omega
    rw [hq]
    exact hstep 966117 o ((n - 966117) / 4)
  · have hq : n = 894 + 4 * ((n - 894) / 4) := by omega
    rw [hq]
    exact hstep 894 e ((n - 894) / 4)
  · have c3 : FullAt 967011 := by
      have h967 : 966117 + 894 = 967011 := by decide
      rw [← h967]
      exact o.add e
    have hq : n = 967011 + 4 * ((n - 967011) / 4) := by omega
    rw [hq]
    exact hstep 967011 c3 ((n - 967011) / 4)

end F7Submillion

end Emergence.MonotoneRounding
