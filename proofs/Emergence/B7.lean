module

public import Emergence.B7Table
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Hippeläinen, equation (3.1), with the left columns in the archived TSV order.
Colours 0 through 6 are A through G and colour 7 is O. -/
@[expose] public section
namespace Emergence.B7
open Weighted Counts

abbrev X := Fin 8 → Bool

def L : Fin 8 → Finset (Fin 8) :=
  ![{0}, {0,1,2,3,4,5}, {0,1,2,3,4,6}, {0,1,2,3,5,6}, {0,1,2,4,5,6},
    {0,1,3,4,5,6}, {0,2,3,4,5,6}, {1,2,3,4,5,6}]

def R : Fin 7 → Finset (Fin 8) :=
  ![{0,1,2}, {0,1,3}, {0,2,3}, {0,4,5}, {0,4,6}, {0,5,6}, {0,1,2,3,4,5,6}]

def alpha : Fin 8 → Nat := ![2,3,3,3,3,3,3,1]
def beta : Fin 7 → Nat := ![1,1,1,1,1,1,14]
def z : X := ![false,true,true,true,true,true,true,true]
abbrev Full : X → Prop := fun _ => True

private theorem tabulate (x : X) : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by
  funext i
  fin_cases i <;> rfl

private def sevenDistance (u v : Fin 7 → Nat) :=
  Nat.dist (u 0) (v 0) + (Nat.dist (u 1) (v 1) + (Nat.dist (u 2) (v 2) +
  (Nat.dist (u 3) (v 3) + (Nat.dist (u 4) (v 4) + (Nat.dist (u 5) (v 5) + Nat.dist (u 6) (v 6))))))

private theorem seven_eq (u v : Fin 7 → Nat) : l1 u v = sevenDistance u v := by
  simp [l1, sevenDistance, Fin.sum_univ_succ]

theorem table_bounds (x : X) (j : Fin 7) : table x j ≤ 2 * beta j := by
  rw [tabulate x]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f, x 6 = g, x 7 = h
  revert d e f g h j
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem table_edges (x : X) (i : Fin 8) :
    l1 (table x) (table (Function.update x i (!(x i)))) ≤ 2 * alpha i := by
  rw [seven_eq, tabulate x]
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d, x 4 = e, x 5 = f, x 6 = g, x 7 = h
  revert d e f g h i
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem table_pins : ∀ (c : Fin 8) (j : Fin 7),
    table (pin L c) j = if pin R c j then 2 * beta j else 0 := by decide

def doubled : Cert L R alpha beta Full 2 where
  value := table
  pin_mem _ := trivial
  bound x _ := table_bounds x
  boundary := table_pins
  contracts x _ y _ := edges_suffice table alpha 2 table_edges x y

theorem inequality {t b : Nat} (g : RTGraph 8 t b) :
    ∑ j, (beta j : NNReal) * g.entropy (R j) ≤ ∑ i, (alpha i : NNReal) * g.entropy (L i) :=
  doubled.sound (by decide) g (full_covered g L)

theorem z_realizable : realizable L z := by unfold realizable; decide

private theorem named_radius : ∀ c : Fin 7, distance alpha z (pin L c.castSucc) = 3 := by decide

/-- Integer output pinned at colour c for scale k. -/
def target (k : Nat) (c : Fin 8) (j : Fin 7) := if pin R c j then k * beta j else 0

/-- One bounded output satisfying the seven named balls must have first count k/2. -/
theorem local_half (k : Nat) (u : Fin 7 → Nat) (bound : ∀ j, u j ≤ k * beta j)
    (localBalls : ∀ c : Fin 7, l1 u (target k c.castSucc) ≤ k * 3) : 2 * u 0 = k := by
  let d : Fin 7 → Nat := fun j => Nat.dist (u j) (k * beta j)
  have balance (j : Fin 7) : d j + u j = k * beta j := by
    dsimp [d]
    rw [Nat.dist_eq_sub_of_le (bound j), Nat.sub_add_cancel (bound j)]
  have balls (c : Fin 7) :
      (∑ j, (if pin R c.castSucc j then d j else u j)) ≤ k * 3 := by
    convert localBalls c using 1
    unfold l1
    apply Finset.sum_congr rfl
    intro j _
    cases h : pin R c.castSucc j <;> simp [target, h, d, Nat.dist_zero_right]
  have hA : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 0
  have hB : d 0 + d 1 + u 2 + u 3 + u 4 + u 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 1
  have hC : d 0 + u 1 + d 2 + u 3 + u 4 + u 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 2
  have hD : u 0 + d 1 + d 2 + u 3 + u 4 + u 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 3
  have hE : u 0 + u 1 + u 2 + d 3 + d 4 + u 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 4
  have hF : u 0 + u 1 + u 2 + d 3 + u 4 + d 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 5
  have hG : u 0 + u 1 + u 2 + u 3 + d 4 + d 5 + d 6 ≤ k * 3 := by
    simpa +decide [Fin.sum_univ_succ, Nat.add_assoc] using balls 6
  have b0 : d 0 + u 0 = k := by simpa [beta] using balance 0
  have b1 : d 1 + u 1 = k := by simpa [beta] using balance 1
  have b2 : d 2 + u 2 = k := by simpa [beta] using balance 2
  have b3 : d 3 + u 3 = k := by simpa [beta] using balance 3
  have b4 : d 4 + u 4 = k := by simpa [beta] using balance 4
  have b5 : d 5 + u 5 = k := by simpa [beta] using balance 5
  have last : 0 ≤ d 6 := Nat.zero_le _
  apply Nat.le_antisymm <;> linarith only [hA,hB,hC,hD,hE,hF,hG,b0,b1,b2,b3,b4,b5,last]

theorem forced_half {D : X → Prop} {k : Nat} (C : Cert L R alpha beta D k) (hz : D z) :
    2 * C.value z 0 = k := by
  apply local_half k (C.value z) (C.bound z hz)
  intro c
  have h := C.contracts z hz _ (C.pin_mem c.castSucc)
  have hp : C.value (pin L c.castSucc) = target k c.castSucc := funext (C.boundary _)
  rwa [named_radius, hp] at h

theorem no_unscaled {D : X → Prop} (hz : D z) : ¬ Nonempty (Cert L R alpha beta D 1) := by
  rintro ⟨C⟩
  have h := forced_half C hz
  omega

/-- Exact scaling spectrum of this example on the full merged-input cube. -/
theorem full_spectrum (k : Nat) :
    Nonempty (Cert L R alpha beta Full k) ↔ 2 ∣ k := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.value z 0, (forced_half C trivial).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨by simpa [Nat.mul_comm] using doubled.scale m⟩

end Emergence.B7
