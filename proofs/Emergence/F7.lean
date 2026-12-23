module

public import Emergence.Geodesic
import Mathlib.Tactic.FinCases

/-! Hippeläinen, hexagon:2611.00252v1, equation (5.1): the seven-party facet F7.
Colours 0 through 6 are A through G and colour 7 is the purifier O.
Terms are listed in the printed order. `experiments/f7.py` recomputes the
printed sizes, Bell values, realizable-domain size and stabilizer from the same data. -/
@[expose] public section
namespace Emergence.F7
open Weighted Counts

abbrev X := Fin 20 → Bool

def L : Fin 20 → Finset (Fin 8) :=
  ![{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,3,6}, {1,4,5}, {1,4,6},
    {2,3,5}, {2,3,6}, {2,4,5}, {0,1,3,5}, {0,1,4,6}, {0,2,3,6},
    {0,2,4,5}, {1,2,3,4}, {1,2,5,6}, {3,4,5,6}, {1,2,3,4,6}, {1,2,4,5,6},
    {2,3,4,5,6}]

def R : Fin 24 → Finset (Fin 8) :=
  ![{1}, {2}, {3}, {4}, {5}, {6}, {0,1}, {0,3},
    {0,5}, {1,4}, {1,6}, {2,3}, {2,5}, {3,6}, {4,5},
    {0,1,3,6}, {0,1,4,5}, {0,2,3,5}, {0,2,4,6}, {1,2,3,4,5}, {1,2,3,5,6},
    {1,3,4,5,6}, {1,2,3,4,5,6}, {0,1,2,3,4,5,6}]

def alpha : Fin 20 → Nat := ![2,2,2,1,4,4,1,4,1,1,2,2,2,2,1,1,1,2,2,2]
def beta : Fin 24 → Nat := ![3,2,3,2,3,2,2,2,2,3,3,3,3,3,3,1,1,1,3,1,1,1,4,2]

abbrev Full : X → Prop := fun _ => True

/-- F7 has a full-cube contraction map with its printed coefficients. Hippeläinen (2026, remark after Theorem 5.7) left this
open. It holds: `F7Cert.scale_1`, generated and checked by `f7-certificates/verify.sh`. -/
abbrev UnscaledFullCube : Prop := Nonempty (Cert L R alpha beta Full 1)

theorem alpha_sum : ∑ i, alpha i = 39 := by decide
theorem beta_sum : ∑ j, beta j = 54 := by decide

/-- Superbalance: every pair of the eight colours has Bell value zero. -/
theorem bell_zero (c d : Fin 8) :
    distance alpha (pin L c) (pin L d) = distance beta (pin R c) (pin R d) := by
  revert c d; decide

/-- The seven input terms containing A form an antichain, so Lemma 2.15(b) applies. -/
theorem a_terms_antichain (i j : Fin 20) (hi : 0 ∈ L i) (hj : 0 ∈ L j) (h : L i ⊆ L j) :
    i = j := by
  revert i j; decide

/-- Any F7 map, on any domain and at any scale, sends each point of a pin box onto an
output geodesic between the two pinned values, with both distances exact. -/
theorem box_forced {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k) (c d : Fin 8)
    {z : X} (hz : D z)
    (hgeo : distance alpha (pin L c) z + distance alpha z (pin L d) =
      distance alpha (pin L c) (pin L d)) :
    l1 (C.value (pin L c)) (C.value z) = k * distance alpha (pin L c) z ∧
      l1 (C.value z) (C.value (pin L d)) = k * distance alpha z (pin L d) :=
  pin_box_forced C c d (bell_zero c d) hz hgeo

end Emergence.F7
