module

public import Emergence.ExtensionTheory

/-! # Exact Full-Cube Spectrum of the Six-Party Superbalanced Inequality `U6`

Resolves the explicit open full-cube question of Hippeläinen (`hexagon:2611.00252v1`, §4.1,
Proposition 4.3: *"We did not decide whether `2U6` has an integer map on the full cube,
so on the full cube we know only `kmin(U6) ≥ 2`"*):

1. `u6_realizable_2`: Kernel-checks a 580-row scale-2 integer count map on `A(U6)` stored
   in a balanced binary search tree (depth 10), verified along all `A(U6)`-internal
   Hamming-1 edges via an exact bitmask R1/R2 DFS completeness proof and
   `Emergence.Counts.realizable_edges_suffice`.
2. `u6_full_2`: Lifts the 580-row map to all `2^23 = 8,388,608` words of the full cube
   `{0, 1}^23` in one line via `Emergence.ExtensionTheory.uniform_weight_full_cube_iff_realizable`
   (since all 23 LHS regions of `U6` are distinct and have uniform weight `1`).
3. `even_of_cert`: Proves that every scale-`k` integer count map on any domain
   containing the single realizable word `U6.z` (the six 5-party terms) must have `Even k`.
4. `u6_full_spectrum` & `u6_realizable_spectrum`: Complete exact spectra
   `Nonempty (Cert U6.L U6.R (fun _ => 1) U6.beta D k) ↔ Even k` for both `D = Full`
   and `D = realizable U6.L` (so `kmin(U6) = kmin^A(U6) = 2`), plus `u6_inequality`
   establishing universal holographic validity of `U6` on all graphs. -/

@[expose] public section
namespace Emergence.U6

open Weighted Counts ExtensionTheory
open scoped BigOperators

abbrev X := Fin 23 → Bool

/-- The 23 distinct LHS regions of `U6` (colours `0..5` = `A..F`, colour `6` = purifier `O`).
Order: 15 pairs, 2 triangles `{A,B,C}` and `{D,E,F}`, and 6 five-party sets. -/
def L : Fin 23 → Finset (Fin 7) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}, {0, 1, 2}, {3, 4, 5}, {1, 2, 3, 4, 5}, {0, 2, 3, 4, 5}, {0, 1, 3, 4, 5}, {0, 1, 2, 4, 5}, {0, 1, 2, 3, 5}, {0, 1, 2, 3, 4}]

/-- The 13 RHS regions of `U6`: 6 singletons, 6 four-party sets, and `{A,B,C,D,E,F}`. -/
def R : Fin 13 → Finset (Fin 7) :=
  ![{0}, {1}, {2}, {3}, {4}, {5}, {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 3, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}, {0, 1, 2, 3, 4, 5}]

/-- Merged RHS coefficients (`|β| = 33`). All 23 LHS coefficients equal `1`. -/
def beta : Fin 13 → Nat :=
  ![4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 3]

abbrev alpha : Fin 23 → Nat := fun _ => 1
abbrev Full : X → Prop := fun _ => True

theorem L_injective : Function.Injective L := by decide

theorem bell_zero (c d : Fin 7) :
    distance alpha (pin L c) (pin L d) = distance beta (pin R c) (pin R d) := by
  revert c d; decide

/-- The obstructing realizable word `z`: the six 5-party terms (`bits 17..22`). -/
def z : X := fun i => decide (17 ≤ i.val)

theorem z_realizable : realizable L z := by
  constructor
  · intro i j hi hj
    revert i j hi hj; decide
  · intro i j hi hsub
    revert i j hi hsub; decide

section OddObstruction

private theorem dist_z_pin (c : Fin 7) :
    distance alpha z (pin L c) = if c.val = 6 then 6 else 7 := by
  revert c; decide

private theorem l1_to_pin_eq (k : Nat) (y : Fin 13 → Nat) (hb : ∀ j, y j ≤ k * beta j) (c : Fin 7) :
    l1 y (fun j => if pin R c j then k * beta j else 0) +
      2 * (∑ j, if pin R c j then y j else 0) =
      (∑ j, y j) + k * (∑ j, if pin R c j then beta j else 0) := by
  unfold l1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hbj := hb j
  cases h : pin R c j <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> unfold Nat.dist <;> omega

private theorem pin_rhs_sum (c : Fin 7) :
    (∑ j : Fin 13, if pin R c j then beta j else 0) = if c.val = 6 then 0 else 11 := by
  revert c; decide

private theorem sum_fin13 (f : Fin 13 → Nat) :
    (∑ j : Fin 13, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + f 12))))))))))) = _
  omega

private theorem sum_pin_R_0 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 0 j then y j else 0) = y 0 + y 6 + y 7 + y 8 + y 9 + y 12 := by
  rw [sum_fin13]
  have h : pin R 0 0 = true ∧ pin R 0 1 = false ∧ pin R 0 2 = false ∧ pin R 0 3 = false ∧ pin R 0 4 = false ∧ pin R 0 5 = false ∧ pin R 0 6 = true ∧ pin R 0 7 = true ∧ pin R 0 8 = true ∧ pin R 0 9 = true ∧ pin R 0 10 = false ∧ pin R 0 11 = false ∧ pin R 0 12 = true := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]

private theorem sum_pin_R_1 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 1 j then y j else 0) = y 1 + y 6 + y 7 + y 8 + y 10 + y 12 := by
  rw [sum_fin13]
  have h : pin R 1 0 = false ∧ pin R 1 1 = true ∧ pin R 1 2 = false ∧ pin R 1 3 = false ∧ pin R 1 4 = false ∧ pin R 1 5 = false ∧ pin R 1 6 = true ∧ pin R 1 7 = true ∧ pin R 1 8 = true ∧ pin R 1 9 = false ∧ pin R 1 10 = true ∧ pin R 1 11 = false ∧ pin R 1 12 = true := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]

private theorem sum_pin_R_2 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 2 j then y j else 0) = y 2 + y 6 + y 7 + y 8 + y 11 + y 12 := by
  rw [sum_fin13]
  have h : pin R 2 0 = false ∧ pin R 2 1 = false ∧ pin R 2 2 = true ∧ pin R 2 3 = false ∧ pin R 2 4 = false ∧ pin R 2 5 = false ∧ pin R 2 6 = true ∧ pin R 2 7 = true ∧ pin R 2 8 = true ∧ pin R 2 9 = false ∧ pin R 2 10 = false ∧ pin R 2 11 = true ∧ pin R 2 12 = true := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]

private theorem sum_pin_R_3 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 3 j then y j else 0) = y 3 + y 6 + y 9 + y 10 + y 11 + y 12 := by
  rw [sum_fin13]
  have h : pin R 3 0 = false ∧ pin R 3 1 = false ∧ pin R 3 2 = false ∧ pin R 3 3 = true ∧ pin R 3 4 = false ∧ pin R 3 5 = false ∧ pin R 3 6 = true ∧ pin R 3 7 = false ∧ pin R 3 8 = false ∧ pin R 3 9 = true ∧ pin R 3 10 = true ∧ pin R 3 11 = true ∧ pin R 3 12 = true := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]

private theorem sum_pin_R_4 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 4 j then y j else 0) = y 4 + y 7 + y 9 + y 10 + y 11 + y 12 := by
  rw [sum_fin13]
  have h : pin R 4 0 = false ∧ pin R 4 1 = false ∧ pin R 4 2 = false ∧ pin R 4 3 = false ∧ pin R 4 4 = true ∧ pin R 4 5 = false ∧ pin R 4 6 = false ∧ pin R 4 7 = true ∧ pin R 4 8 = false ∧ pin R 4 9 = true ∧ pin R 4 10 = true ∧ pin R 4 11 = true ∧ pin R 4 12 = true := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]

private theorem sum_pin_R_5 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 5 j then y j else 0) = y 5 + y 8 + y 9 + y 10 + y 11 + y 12 := by
  rw [sum_fin13]
  have h : pin R 5 0 = false ∧ pin R 5 1 = false ∧ pin R 5 2 = false ∧ pin R 5 3 = false ∧ pin R 5 4 = false ∧ pin R 5 5 = true ∧ pin R 5 6 = false ∧ pin R 5 7 = false ∧ pin R 5 8 = true ∧ pin R 5 9 = true ∧ pin R 5 10 = true ∧ pin R 5 11 = true ∧ pin R 5 12 = true := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.zero_add]

private theorem sum_pin_R_6 (y : Fin 13 → Nat) :
    (∑ j : Fin 13, if pin R 6 j then y j else 0) = 0 := by
  rw [sum_fin13]
  have h : pin R 6 0 = false ∧ pin R 6 1 = false ∧ pin R 6 2 = false ∧ pin R 6 3 = false ∧ pin R 6 4 = false ∧ pin R 6 5 = false ∧ pin R 6 6 = false ∧ pin R 6 7 = false ∧ pin R 6 8 = false ∧ pin R 6 9 = false ∧ pin R 6 10 = false ∧ pin R 6 11 = false ∧ pin R 6 12 = false := by decide
  simp only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]


private theorem even_of_pin_bounds (k : Nat) (y : Fin 13 → Nat)
    (hy12 : y 12 ≤ 3 * k)
    (hO : (∑ j, y j) + k * 0 ≤ k * 6 + 2 * (∑ j, if pin R 6 j then y j else 0))
    (hA : (∑ j, y j) + k * 11 ≤ k * 7 + 2 * (∑ j, if pin R 0 j then y j else 0))
    (hB : (∑ j, y j) + k * 11 ≤ k * 7 + 2 * (∑ j, if pin R 1 j then y j else 0))
    (hC : (∑ j, y j) + k * 11 ≤ k * 7 + 2 * (∑ j, if pin R 2 j then y j else 0))
    (hD : (∑ j, y j) + k * 11 ≤ k * 7 + 2 * (∑ j, if pin R 3 j then y j else 0))
    (hE : (∑ j, y j) + k * 11 ≤ k * 7 + 2 * (∑ j, if pin R 4 j then y j else 0))
    (hF : (∑ j, y j) + k * 11 ≤ k * 7 + 2 * (∑ j, if pin R 5 j then y j else 0)) :
    Even k := by
  rw [sum_fin13, sum_pin_R_6] at hO
  rw [sum_fin13, sum_pin_R_0] at hA
  rw [sum_fin13, sum_pin_R_1] at hB
  rw [sum_fin13, sum_pin_R_2] at hC
  rw [sum_fin13, sum_pin_R_3] at hD
  rw [sum_fin13, sum_pin_R_4] at hE
  rw [sum_fin13, sum_pin_R_5] at hF
  refine ⟨y 9 + y 10 + y 11 - k, ?_⟩
  omega

/-- Every scale-`k` integer count map for `U6` on any domain containing `U6.z` must have `Even k`. -/
theorem even_of_cert {D : X → Prop} (hz : D z) {k : Nat}
    (C : Cert L R alpha beta D k) : Even k := by
  have hb : ∀ j, C.value z j ≤ k * beta j := C.bound z hz
  have hpin : ∀ c : Fin 7,
      (∑ j, C.value z j) + k * (if c.val = 6 then 0 else 11) ≤
        k * (if c.val = 6 then 6 else 7) + 2 * (∑ j, if pin R c j then C.value z j else 0) := by
    intro c
    have hc := C.contracts z hz (pin L c) (C.pin_mem c)
    have hbd : C.value (pin L c) = fun j => if pin R c j then k * beta j else 0 := by
      funext j; exact C.boundary c j
    rw [hbd, dist_z_pin c] at hc
    have h1 := l1_to_pin_eq k (C.value z) hb c
    rw [pin_rhs_sum c] at h1
    omega
  exact even_of_pin_bounds k (C.value z)
    (by simpa [beta, Nat.mul_comm] using hb 12)
    (by simpa using hpin 6)
    (by simpa using hpin 0)
    (by simpa using hpin 1)
    (by simpa using hpin 2)
    (by simpa using hpin 3)
    (by simpa using hpin 4)
    (by simpa using hpin 5)

end OddObstruction

section ScaleTwoCertificate

private structure Val13 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat

private def Val13.get (v : Val13) (j : Fin 13) : Nat :=
  match j.val with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | 8 => v.v8
  | 9 => v.v9
  | 10 => v.v10
  | 11 => v.v11
  | _ => v.v12

private def Val13.boxOK (v : Val13) : Bool :=
  decide (v.v0 ≤ 8) && decide (v.v1 ≤ 8) && decide (v.v2 ≤ 8) &&
  decide (v.v3 ≤ 8) && decide (v.v4 ≤ 8) && decide (v.v5 ≤ 8) &&
  decide (v.v6 ≤ 2) && decide (v.v7 ≤ 2) && decide (v.v8 ≤ 2) &&
  decide (v.v9 ≤ 2) && decide (v.v10 ≤ 2) && decide (v.v11 ≤ 2) &&
  decide (v.v12 ≤ 6)

private theorem Val13.boxOK_sound (v : Val13) (h : v.boxOK = true) (j : Fin 13) :
    v.get j ≤ 2 * beta j := by
  simp only [Val13.boxOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases j with ⟨_|_|_|_|_|_|_|_|_|_|_|_|_|n, hj⟩
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
  · omega

private def Val13.l1 (a b : Val13) : Nat :=
  Nat.dist a.v0 b.v0 + Nat.dist a.v1 b.v1 + Nat.dist a.v2 b.v2 +
  Nat.dist a.v3 b.v3 + Nat.dist a.v4 b.v4 + Nat.dist a.v5 b.v5 +
  Nat.dist a.v6 b.v6 + Nat.dist a.v7 b.v7 + Nat.dist a.v8 b.v8 +
  Nat.dist a.v9 b.v9 + Nat.dist a.v10 b.v10 + Nat.dist a.v11 b.v11 +
  Nat.dist a.v12 b.v12

private theorem Val13.l1_eq (a b : Val13) :
    Counts.l1 a.get b.get = a.l1 b := by
  unfold Counts.l1 Val13.l1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Val13.get,
    Fin.val_zero, Fin.val_succ, Nat.add_zero]
  omega

private inductive U6Tree where
  | leaf
  | node (key : Nat) (val : Val13) (left right : U6Tree)

private def U6Tree.lookup : U6Tree → Nat → Option Val13
  | .leaf, _ => none
  | .node k v l r, m =>
    if m == k then some v
    else if m < k then l.lookup m
    else r.lookup m

private def u6Tree : U6Tree :=
(.node 8159234 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
  (.node 6946816 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 6⟩
    (.node 4153360 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
      (.node 3801344 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 6⟩
        (.node 2048000 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 6⟩
          (.node 1048576 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩
            (.node 524288 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩
              (.node 262144 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩
                (.node 131072 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩
                  (.node 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ .leaf .leaf)
                  .leaf)
                (.node 393216 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ .leaf .leaf))
              (.node 917504 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
                (.node 786432 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                  (.node 655360 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ .leaf .leaf)
                  .leaf)
                (.node 983040 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6⟩ .leaf .leaf)))
            (.node 1703936 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
              (.node 1441792 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
                (.node 1310720 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                  (.node 1179648 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ .leaf .leaf)
                  .leaf)
                (.node 1572864 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ .leaf .leaf))
              (.node 1966080 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 6⟩
                (.node 1835008 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5⟩ .leaf .leaf)
                (.node 2031616 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 6⟩ .leaf .leaf))))
          (.node 3080192 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 6⟩
            (.node 2621440 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
              (.node 2359296 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                (.node 2228224 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                  (.node 2097152 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩ .leaf .leaf)
                  .leaf)
                (.node 2490368 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩ .leaf .leaf))
              (.node 2883584 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
                (.node 2752512 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5⟩ .leaf .leaf)
                (.node 3014656 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 6⟩ .leaf .leaf)))
            (.node 3538944 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 6⟩
              (.node 3276800 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5⟩
                (.node 3145728 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                  (.node 3088384 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 3407872 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩ .leaf .leaf))
              (.node 3670016 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
                (.node 3540992 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                (.node 3801088 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 6⟩ .leaf .leaf)))))
        (.node 4131088 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
          (.node 4065536 ⟨0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 6⟩
            (.node 4063488 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 6⟩
              (.node 4063232 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 6⟩
                (.node 3932176 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 6⟩
                  (.node 3932160 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 4063248 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 6⟩ .leaf .leaf))
              (.node 4065280 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 6⟩
                (.node 4063504 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 4065296 ⟨0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 6⟩ .leaf .leaf)))
            (.node 4129040 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 4128784 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4128768 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 6⟩
                  (.node 4065552 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 4129024 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 4130832 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4130816 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 4131072 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))))
          (.node 4145152 ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 2, 2, 6⟩
            (.node 4139008 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 4137216 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4136976 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                  (.node 4136960 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 4137232 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 4139264 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4139024 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 4139280 ⟨0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 4147216 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 4145424 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4145408 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                  (.node 4145168 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 4147200 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 4147472 ⟨0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4147456 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 4153344 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))))))
      (.node 6226048 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
        (.node 5505024 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5⟩
          (.node 4587520 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
            (.node 4155648 ⟨0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 4155392 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 4153616 ⟨0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 6⟩
                  (.node 4153600 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 4155408 ⟨0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 4325376 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                (.node 4194304 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2⟩
                  (.node 4155664 ⟨0, 0, 0, 0, 0, 8, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 4456448 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ .leaf .leaf)))
            (.node 5177344 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 6⟩
              (.node 4980736 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
                (.node 4849664 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5⟩
                  (.node 4718592 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩ .leaf .leaf)
                  .leaf)
                (.node 5111808 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 6⟩ .leaf .leaf))
              (.node 5242880 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                (.node 5181440 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 5373952 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩ .leaf .leaf))))
          (.node 6160392 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1, 6⟩
            (.node 5898368 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 6⟩
              (.node 5767168 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
                (.node 5637120 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 6⟩
                  (.node 5636096 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 5898240 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 6⟩ .leaf .leaf))
              (.node 6029320 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 6⟩
                (.node 6029312 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 6⟩ .leaf .leaf)
                (.node 6160384 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 6⟩ .leaf .leaf)))
            (.node 6161536 ⟨0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 2, 2, 6⟩
              (.node 6161408 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 2, 6⟩
                (.node 6160520 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 6160512 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 6161416 ⟨0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 2, 6⟩ .leaf .leaf))
              (.node 6225920 ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 6⟩
                (.node 6161544 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 6225928 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)))))
        (.node 6243328 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
          (.node 6230152 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
            (.node 6227080 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
              (.node 6226952 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 6226944 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 6226056 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 6227072 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 6230024 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 6230016 ⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 6230144 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 6242304 ⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 2, 6⟩
              (.node 6231168 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 6231048 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 6231040 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 6231176 ⟨0, 0, 0, 0, 6, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 6242432 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 6242312 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 6242440 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))))
          (.node 6247432 ⟨0, 0, 0, 0, 6, 0, 0, 2, 0, 2, 2, 2, 6⟩
            (.node 6246408 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
              (.node 6243464 ⟨0, 0, 0, 0, 6, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 6243456 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 6243336 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 6246400 ⟨0, 0, 0, 0, 3, 0, 0, 1, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 6246536 ⟨0, 0, 0, 0, 6, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 6246528 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 6247424 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 6553600 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩
              (.node 6291456 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4⟩
                (.node 6247560 ⟨0, 0, 0, 0, 8, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 6247552 ⟨0, 0, 0, 0, 6, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 6422528 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩ .leaf .leaf))
              (.node 6685184 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 6⟩
                (.node 6684672 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 6⟩ .leaf .leaf)
                (.node 6815744 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6⟩ .leaf .leaf)))))))
    (.node 7767554 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
      (.node 7286788 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
        (.node 7275076 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
          (.node 7209536 ⟨0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 2, 2, 6⟩
            (.node 7208964 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 1, 6⟩
              (.node 7077892 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 6⟩
                (.node 7077888 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 6⟩
                  (.node 6946880 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7208960 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 6⟩ .leaf .leaf))
              (.node 7209472 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 2, 6⟩
                (.node 7209028 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 7209024 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 1, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7209476 ⟨0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 1, 2, 6⟩ .leaf .leaf)))
            (.node 7274564 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 7274500 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7274496 ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 2, 6⟩
                  (.node 7209540 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7274560 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 7275012 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7275008 ⟨0, 0, 0, 1, 0, 0, 2, 0, 0, 2, 1, 2, 6⟩ .leaf .leaf)
                (.node 7275072 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))))
          (.node 7282688 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
            (.node 7279104 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 7278656 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7278596 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 7278592 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7278660 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 7279168 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7279108 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 7279172 ⟨0, 0, 0, 6, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 7283204 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 7282756 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7282752 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 7282692 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7283200 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 7283268 ⟨0, 0, 0, 6, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7283264 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 7286784 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)))))
        (.node 7734784 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
          (.node 7471104 ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 6⟩
            (.node 7287360 ⟨0, 0, 0, 6, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 7287296 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 7286852 ⟨0, 0, 0, 6, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 7286848 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7287300 ⟨0, 0, 0, 6, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 7340032 ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5⟩
                (.node 7287364 ⟨0, 0, 0, 8, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 7372800 ⟨0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 5⟩ .leaf .leaf)))
            (.node 7634946 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 6⟩
              (.node 7602176 ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 6⟩
                (.node 7503904 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 6⟩
                  (.node 7503872 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7634944 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 6⟩ .leaf .leaf))
              (.node 7733760 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 2, 6⟩
                (.node 7733248 ⟨0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 6⟩ .leaf .leaf)
                (.node 7734272 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 2, 6⟩ .leaf .leaf))))
          (.node 7766528 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
            (.node 7766016 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 1, 6⟩
              (.node 7736320 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7735808 ⟨0, 0, 1, 0, 0, 0, 2, 1, 2, 0, 0, 2, 6⟩
                  (.node 7735296 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7736832 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))
              (.node 7766048 ⟨0, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 6⟩
                (.node 7766018 ⟨0, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 6⟩ .leaf .leaf)
                (.node 7766050 ⟨0, 0, 3, 0, 0, 0, 2, 2, 2, 0, 0, 1, 6⟩ .leaf .leaf)))
            (.node 7767042 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
              (.node 7766562 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7766560 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 7766530 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7767040 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))
              (.node 7767074 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7767072 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                (.node 7767552 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))))))
      (.node 8028256 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
        (.node 7769634 ⟨0, 0, 8, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
          (.node 7768608 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
            (.node 7768096 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
              (.node 7768064 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7767586 ⟨0, 0, 6, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 7767584 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7768066 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))
              (.node 7768576 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7768098 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                (.node 7768578 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)))
            (.node 7769122 ⟨0, 0, 6, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
              (.node 7769090 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7769088 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 7768610 ⟨0, 0, 6, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7769120 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))
              (.node 7769602 ⟨0, 0, 6, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 7769600 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                (.node 7769632 ⟨0, 0, 6, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))))
          (.node 7995712 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
            (.node 7995456 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 2, 0, 6⟩
              (.node 7897089 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 6⟩
                (.node 7897088 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 6⟩
                  (.node 7864320 ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 7995392 ⟨0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 6⟩ .leaf .leaf))
              (.node 7995584 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 7995520 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 7995648 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 2, 0, 6⟩ .leaf .leaf)))
            (.node 8028192 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8028160 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 1, 0, 6⟩
                (.node 7995840 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 7995776 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8028161 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8028224 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028193 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8028225 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)))))
        (.node 8028544 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
          (.node 8028385 ⟨0, 6, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
            (.node 8028321 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8028289 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028288 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 8028257 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8028320 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8028353 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028352 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8028384 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)))
            (.node 8028480 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8028448 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028417 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 8028416 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8028449 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8028512 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028481 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8028513 ⟨0, 6, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))))
          (.node 8126468 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 6⟩
            (.node 8028609 ⟨0, 6, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8028577 ⟨0, 6, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028576 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 8028545 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8028608 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8028641 ⟨0, 8, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8028640 ⟨0, 6, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8126464 ⟨0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 6⟩ .leaf .leaf)))
            (.node 8126488 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8126480 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 0, 6⟩
                (.node 8126476 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8126472 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8126484 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8159232 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 6⟩
                (.node 8126492 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                (.node 8159233 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))))))))
  (.node 8291336 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 2, 6⟩
    (.node 8290313 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
      (.node 8257564 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
        (.node 8159253 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
          (.node 8159244 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
            (.node 8159239 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8159237 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8159236 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8159235 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8159238 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8159242 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8159241 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8159240 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8159243 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)))
            (.node 8159249 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8159247 ⟨6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8159246 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8159245 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8159248 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8159251 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8159250 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                (.node 8159252 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))))
          (.node 8159262 ⟨6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
            (.node 8159258 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8159256 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8159255 ⟨6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8159254 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8159257 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8159260 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8159259 ⟨6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                (.node 8159261 ⟨6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)))
            (.node 8257548 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 1, 6⟩
              (.node 8257540 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 1, 1, 6⟩
                (.node 8257536 ⟨0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 6⟩
                  (.node 8159263 ⟨8, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8257544 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 1, 6⟩ .leaf .leaf))
              (.node 8257556 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 6⟩
                (.node 8257552 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 1, 1, 6⟩ .leaf .leaf)
                (.node 8257560 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 6⟩ .leaf .leaf)))))
        (.node 8258696 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
          (.node 8257920 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 2, 1, 6⟩
            (.node 8257728 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 0, 6⟩
              (.node 8257664 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 6⟩
                (.node 8257604 ⟨0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 2, 1, 6⟩
                  (.node 8257600 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 2, 1, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8257672 ⟨0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 6⟩ .leaf .leaf))
              (.node 8257808 ⟨0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 6⟩
                (.node 8257792 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 6⟩ .leaf .leaf)
                (.node 8257856 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 1, 6⟩ .leaf .leaf)))
            (.node 8258116 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 8258052 ⟨0, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1, 2, 6⟩
                (.node 8258048 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 2, 6⟩
                  (.node 8257984 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8258112 ⟨0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 2, 2, 6⟩ .leaf .leaf))
              (.node 8258568 ⟨0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 6⟩
                (.node 8258560 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 2, 6⟩ .leaf .leaf)
                (.node 8258688 ⟨0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 2, 6⟩ .leaf .leaf))))
          (.node 8290304 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1, 6⟩
            (.node 8259856 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 8259600 ⟨0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 6⟩
                (.node 8259584 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 1, 2, 6⟩
                  (.node 8259072 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8259840 ⟨0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 6⟩ .leaf .leaf))
              (.node 8260608 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 1, 2, 6⟩
                (.node 8260096 ⟨0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 1, 2, 6⟩ .leaf .leaf)
                (.node 8261120 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)))
            (.node 8290309 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8290307 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8290306 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 1, 6⟩
                  (.node 8290305 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290308 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 1, 6⟩ .leaf .leaf))
              (.node 8290311 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8290310 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                (.node 8290312 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 6⟩ .leaf .leaf))))))
      (.node 8290441 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 6⟩
        (.node 8290331 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
          (.node 8290322 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
            (.node 8290318 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8290316 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8290315 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8290314 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290317 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8290320 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 6⟩
                (.node 8290319 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                (.node 8290321 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)))
            (.node 8290327 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
              (.node 8290325 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8290324 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8290323 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290326 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8290329 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8290328 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                (.node 8290330 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))))
          (.node 8290368 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 2, 1, 6⟩
            (.node 8290336 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 1, 1, 6⟩
              (.node 8290334 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                (.node 8290333 ⟨4, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩
                  (.node 8290332 ⟨2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290335 ⟨6, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 6⟩ .leaf .leaf))
              (.node 8290338 ⟨0, 0, 1, 0, 0, 0, 2, 2, 2, 0, 0, 1, 6⟩
                (.node 8290337 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8290339 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 6⟩ .leaf .leaf)))
            (.node 8290401 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8290373 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 6⟩
                (.node 8290372 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 1, 6⟩
                  (.node 8290369 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290400 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8290433 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8290432 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 1, 6⟩ .leaf .leaf)
                (.node 8290440 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 1, 6⟩ .leaf .leaf)))))
        (.node 8290689 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
          (.node 8290576 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 1, 6⟩
            (.node 8290528 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8290496 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8290465 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 8290464 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290497 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8290560 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 1, 6⟩
                (.node 8290529 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8290561 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)))
            (.node 8290625 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8290593 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8290592 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 8290577 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290624 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8290657 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8290656 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8290688 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))))
          (.node 8290820 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 1, 2, 6⟩
            (.node 8290784 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
              (.node 8290752 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                (.node 8290721 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩
                  (.node 8290720 ⟨0, 2, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290753 ⟨0, 4, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf))
              (.node 8290816 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 1, 2, 6⟩
                (.node 8290785 ⟨0, 6, 0, 0, 0, 0, 2, 2, 2, 0, 2, 0, 6⟩ .leaf .leaf)
                (.node 8290818 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)))
            (.node 8290884 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 2, 2, 6⟩
              (.node 8290850 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 8290848 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 8290822 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8290880 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 2, 2, 6⟩ .leaf .leaf))
              (.node 8291328 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 6⟩
                (.node 8290912 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 6⟩ .leaf .leaf)
                (.node 8291330 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)))))))
    (.node 8327304 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
      (.node 8323092 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 6⟩
        (.node 8292640 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 6⟩
          (.node 8291874 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
            (.node 8291464 ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 6⟩
              (.node 8291362 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 8291360 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 8291338 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8291456 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2, 6⟩ .leaf .leaf))
              (.node 8291842 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 8291840 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 8291488 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8291872 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)))
            (.node 8292384 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
              (.node 8292368 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 2, 6⟩
                (.node 8292354 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 8292352 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8292370 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 6⟩ .leaf .leaf))
              (.node 8292608 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2, 6⟩
                (.node 8292386 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                (.node 8292624 ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 6⟩ .leaf .leaf))))
          (.node 8293888 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
            (.node 8293376 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
              (.node 8292896 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 8292866 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 8292864 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8292898 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf))
              (.node 8293408 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 8293378 ⟨0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                (.node 8293410 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)))
            (.node 8323076 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 2, 2, 6⟩
              (.node 8293922 ⟨0, 0, 6, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                (.node 8293920 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩
                  (.node 8293890 ⟨0, 0, 4, 0, 0, 0, 2, 2, 2, 0, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8323072 ⟨0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 6⟩ .leaf .leaf))
              (.node 8323084 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 1, 2, 6⟩
                (.node 8323080 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8323088 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 6⟩ .leaf .leaf)))))
        (.node 8324104 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
          (.node 8323344 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
            (.node 8323200 ⟨0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 2, 2, 6⟩
              (.node 8323136 ⟨0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 2, 2, 6⟩
                (.node 8323100 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 6⟩
                  (.node 8323096 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8323140 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8323264 ⟨0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 6⟩
                (.node 8323208 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8323328 ⟨0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 8323588 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 8323520 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 2, 1, 6⟩
                (.node 8323456 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2, 6⟩
                  (.node 8323392 ⟨0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8323584 ⟨0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 2, 6⟩ .leaf .leaf))
              (.node 8323652 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8323648 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8324096 ⟨0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 1, 2, 6⟩ .leaf .leaf))))
          (.node 8326144 ⟨0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 1, 2, 6⟩
            (.node 8325136 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 8324608 ⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 6⟩
                (.node 8324232 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 8324224 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8325120 ⟨0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 6⟩ .leaf .leaf))
              (.node 8325392 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8325376 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8325632 ⟨0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 2, 6⟩ .leaf .leaf)))
            (.node 8327180 ⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 6⟩
              (.node 8327172 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8327168 ⟨0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 2, 6⟩
                  (.node 8326656 ⟨0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8327176 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8327236 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8327232 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8327296 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))))))
      (.node 8335940 ⟨0, 0, 0, 6, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
        (.node 8331536 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
          (.node 8328328 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
            (.node 8327748 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 8327684 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8327680 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 8327360 ⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8327744 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8328200 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 8328192 ⟨0, 0, 0, 0, 1, 0, 1, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8328320 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 8331284 ⟨0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 6⟩
              (.node 8331268 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8331264 ⟨0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2, 2, 6⟩
                  (.node 8328704 ⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8331280 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8331332 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8331328 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8331520 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))))
          (.node 8333584 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
            (.node 8331844 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 8331780 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8331776 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 8331584 ⟨0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8331840 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8333328 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8333312 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8333568 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 8335428 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
              (.node 8335364 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8335360 ⟨0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                  (.node 8333824 ⟨0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8335424 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8335876 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩
                (.node 8335872 ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8335936 ⟨0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)))))
        (.node 8342528 ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 6⟩
          (.node 8339840 ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 6⟩
            (.node 8339584 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
              (.node 8339472 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8339464 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 8339456 ⟨0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8339480 ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8339712 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8339592 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8339728 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 8341504 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 8340608 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 8340488 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 8340480 ⟨0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8340616 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8341760 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8341520 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8341776 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))))
          (.node 8347648 ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 6⟩
            (.node 8344576 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
              (.node 8343680 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 8343560 ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 2, 6⟩
                  (.node 8343552 ⟨0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8343688 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8344704 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩
                (.node 8344584 ⟨0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8344712 ⟨0, 0, 0, 0, 6, 0, 0, 2, 0, 2, 2, 2, 6⟩ .leaf .leaf)))
            (.node 8349712 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
              (.node 8347920 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8347904 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩
                  (.node 8347664 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                  .leaf)
                (.node 8349696 ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf))
              (.node 8349968 ⟨0, 0, 0, 0, 0, 6, 0, 0, 2, 2, 2, 2, 6⟩
                (.node 8349952 ⟨0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 6⟩ .leaf .leaf)
                (.node 8351744 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 6⟩ .leaf .leaf)))))))))

private def encodeAux : Nat → X → Nat
  | 0, _ => 0
  | n + 1, x =>
    if h : n < 23 then
      if x ⟨n, h⟩ then encodeAux n x ||| (2 ^ n) else encodeAux n x
    else encodeAux n x

private def encode (x : X) : Nat :=
  encodeAux 23 x

private theorem encodeAux_testBit (n : Nat) (hn : n ≤ 23) (x : X) (k : Nat) :
    (encodeAux n x).testBit k = if hk : k < n then x ⟨k, by omega⟩ else false := by
  induction n with
  | zero => simp [encodeAux]
  | succ n ih =>
    unfold encodeAux
    have hlt : n < 23 := by omega
    simp only [hlt, ↓reduceDIte]
    cases hx : x ⟨n, hlt⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ih (by omega)]
      by_cases hkn : k < n
      · have hkn1 : k < n + 1 := by omega
        simp [hkn, hkn1]
      · by_cases hkeq : k = n
        · subst hkeq
          have hkn1 : k < k + 1 := by omega
          simp [hkn1, hx]
        · have hkn1 : ¬(k < n + 1) := by omega
          simp [hkn, hkn1]
    · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, ih (by omega)]
      by_cases hkn : k < n
      · have hkn1 : k < n + 1 := by omega
        have hne : n ≠ k := by omega
        simp [hkn, hkn1, hne]
      · by_cases hkeq : k = n
        · subst hkeq
          have hkn1 : k < k + 1 := by omega
          simp [hkn1, hx]
        · have hkn1 : ¬(k < n + 1) := by omega
          have hne : n ≠ k := by omega
          simp [hkn, hkn1, hne]

private theorem encode_testBit (x : X) (i : Fin 23) :
    (encode x).testBit i.val = x i := by
  simpa [encode, i.isLt] using encodeAux_testBit 23 (le_refl 23) x i.val

private theorem encode_testBit_ge (x : X) {k : Nat} (hk : ¬(k < 23)) :
    (encode x).testBit k = false := by
  simpa [encode, hk] using encodeAux_testBit 23 (le_refl 23) x k

private theorem encode_update_xor (x : X) (i : Fin 23) :
    encode (Function.update x i (!(x i))) = encode x ^^^ (2 ^ i.val) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hk : k < 23
  · have h1 := encode_testBit (Function.update x i (!(x i))) ⟨k, hk⟩
    have h2 := encode_testBit x ⟨k, hk⟩
    dsimp only at h1 h2
    rw [h1, h2, Nat.testBit_two_pow]
    by_cases hki : k = i.val
    · have hfin : (⟨k, hk⟩ : Fin 23) = i := Fin.ext hki
      subst hfin
      simp [Function.update_self]
    · have hne : (⟨k, hk⟩ : Fin 23) ≠ i := fun h => hki (congrArg Fin.val h)
      have hbf : decide (i.val = k) = false := decide_eq_false (Ne.symm hki)
      simp [Function.update_of_ne hne, hbf]
  · rw [encode_testBit_ge _ hk, encode_testBit_ge _ hk, Nat.testBit_two_pow]
    have hne : i.val ≠ k := by omega
    simp [hne]

private def u6Map (x : X) (j : Fin 13) : Nat :=
  match u6Tree.lookup (encode x) with
  | some v => v.get j
  | none => 0

-- Precomputed 23-bit R1 disjointness masks and R2 proper-superset masks
private def disjMask (i : Fin 23) : Nat :=
  match i.val with
  | 0 => 97792
  | 1 => 94656
  | 2 => 19872
  | 3 => 11104
  | 4 => 5856
  | 5 => 94236
  | 6 => 19482
  | 7 => 10774
  | 8 => 5646
  | 9 => 16793
  | 10 => 8533
  | 11 => 4301
  | 12 => 35123
  | 13 => 33963
  | 14 => 33383
  | 15 => 94208
  | 16 => 32803
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | _ => 0

private def supMask (i : Fin 23) : Nat :=
  match i.val with
  | 0 => 7897088
  | 1 => 7634944
  | 2 => 7077888
  | 3 => 6029312
  | 4 => 3932160
  | 5 => 7503872
  | 6 => 6946816
  | 7 => 5898240
  | 8 => 3801088
  | 9 => 6684672
  | 10 => 5636096
  | 11 => 3538944
  | 12 => 5177344
  | 13 => 3080192
  | 14 => 2031616
  | 15 => 7340032
  | 16 => 917504
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 0
  | _ => 0

private theorem disjMask_testBit (i j : Fin 23) :
    (disjMask i).testBit j.val = decide (¬(L i ∩ L j).Nonempty) := by
  revert i j; decide

private theorem disjMask_lt (i : Fin 23) : disjMask i < 2 ^ 23 := by
  revert i; decide

private theorem supMask_testBit (i j : Fin 23) :
    (supMask i).testBit j.val = decide (L i ⊆ L j ∧ i ≠ j) := by
  revert i j; decide

private theorem supMask_lt (i : Fin 23) : supMask i < 2 ^ 23 := by
  revert i; decide

private def dfsOrder : List (Fin 23) :=
  [17, 18, 19, 20, 21, 22, 15, 16, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

private theorem dfsOrder_nodup_and_topological :
    dfsOrder.Nodup ∧ (∀ i : Fin 23, i ∈ dfsOrder) ∧
    (∀ a b : Fin 23, L a ⊆ L b → a ≠ b →
      dfsOrder.idxOf b < dfsOrder.idxOf a) := by
  decide

-- Zero-allocation depth-23 R1/R2 DFS checking every realizable mask is present in `u6Tree`
private def checkRealizableDFS : List (Fin 23) → Nat → Bool
  | [], m => (u6Tree.lookup m).isSome
  | i :: rest, m =>
    checkRealizableDFS rest m &&
    if (m &&& disjMask i) == 0 && (m &&& supMask i) == supMask i then
      checkRealizableDFS rest (m ||| (2 ^ i.val))
    else
      true

private theorem checkRealizableDFS_ok : checkRealizableDFS dfsOrder 0 = true := by
  decide +kernel

private theorem lookup_isSome_of_dfs (x : X) (hx : realizable L x) :
    ∀ (pref suf : List (Fin 23)),
      pref ++ suf = dfsOrder →
      checkRealizableDFS suf (encode (fun k => decide (k ∈ pref) && x k)) = true →
      (u6Tree.lookup (encode x)).isSome = true := by
  intro pref suf
  induction suf generalizing pref with
  | nil =>
    intro happ hchk
    have hall : ∀ i : Fin 23, i ∈ pref := by
      intro i
      have hi := dfsOrder_nodup_and_topological.2.1 i
      rw [← happ, List.append_nil] at hi
      exact hi
    have hfun : (fun k => decide (k ∈ pref) && x k) = x := by
      funext k; simp [hall k]
    simpa [checkRealizableDFS, hfun] using hchk
  | cons i rest ih =>
    intro happ hchk
    have hnd : dfsOrder.Nodup := dfsOrder_nodup_and_topological.1
    rw [← happ] at hnd
    have hi_not_pref : i ∉ pref := by
      intro hp
      exact (List.nodup_append.mp hnd).2.2 i hp i (List.mem_cons_self ..) rfl
    set f : X := fun k => decide (k ∈ pref) && x k
    set m : Nat := encode f
    simp only [checkRealizableDFS, Bool.and_eq_true] at hchk
    have happ' : (pref ++ [i]) ++ rest = dfsOrder := by simpa [List.append_assoc] using happ
    cases hxi : x i
    · have hnext : encode (fun k => decide (k ∈ pref ++ [i]) && x k) = m := by
        congr 1; funext k
        by_cases hki : k = i
        · subst hki; simp [f, hxi]
        · simp [f, List.mem_append, hki]
      exact ih (pref ++ [i]) happ' (hnext.symm ▸ hchk.1)
    · have hdisj : (m &&& disjMask i) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k < 23
        · let kf : Fin 23 := ⟨k, hk⟩
          have hm : m.testBit k = (decide (kf ∈ pref) && x kf) := encode_testBit f kf
          have hd : (disjMask i).testBit k = decide (¬(L i ∩ L kf).Nonempty) := disjMask_testBit i kf
          rw [hm, hd]
          cases hjp : decide (kf ∈ pref) <;> cases hxj : x kf <;> simp only [Bool.false_and, Bool.true_and]
          exact decide_eq_false (not_not.mpr (hx.1 i kf hxi hxj))
        · have hlt : disjMask i < 2 ^ k :=
            lt_of_lt_of_le (disjMask_lt i) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
      have hsup : (m &&& supMask i) = supMask i := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_and]
        by_cases hk : k < 23
        · let kf : Fin 23 := ⟨k, hk⟩
          have hm : m.testBit k = (decide (kf ∈ pref) && x kf) := encode_testBit f kf
          have hs : (supMask i).testBit k = decide (L i ⊆ L kf ∧ i ≠ kf) := supMask_testBit i kf
          rw [hm, hs]
          by_cases hsub : L i ⊆ L kf ∧ i ≠ kf
          · rw [decide_eq_true hsub, Bool.and_true]
            have hxj : x kf = true := hx.2 i kf hxi hsub.1
            have hj_pref : kf ∈ pref := by
              have hlt := dfsOrder_nodup_and_topological.2.2 i kf hsub.1 hsub.2
              rw [← happ] at hlt
              have hi_idx : (pref ++ i :: rest).idxOf i = pref.length := by
                rw [List.idxOf_append_of_notMem hi_not_pref, List.idxOf_cons_self, Nat.add_zero]
              rw [hi_idx] at hlt
              by_contra hj_np
              have hge : pref.length ≤ (pref ++ i :: rest).idxOf kf := by
                rw [List.idxOf_append_of_notMem hj_np]; omega
              omega
            simp [hj_pref, hxj]
          · rw [decide_eq_false hsub, Bool.and_false]
        · have hlt : supMask i < 2 ^ k :=
            lt_of_lt_of_le (supMask_lt i) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
      have hnext : encode (fun k => decide (k ∈ pref ++ [i]) && x k) = m ||| (2 ^ i.val) := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hk : k < 23
        · let kf : Fin 23 := ⟨k, hk⟩
          have h1 : (encode (fun j => decide (j ∈ pref ++ [i]) && x j)).testBit k =
              (decide (kf ∈ pref ++ [i]) && x kf) := encode_testBit _ kf
          have h2 : m.testBit k = (decide (kf ∈ pref) && x kf) := encode_testBit f kf
          rw [h1, h2]
          by_cases hki : kf = i
          · subst hki
            have hmem_kf : kf ∈ pref ++ [kf] := List.mem_append_right _ (List.mem_cons_self ..)
            have hval_kf : kf.val = k := rfl
            simp [hmem_kf, hval_kf, hxi]
          · have hne : i.val ≠ k := fun h => hki (Fin.ext h.symm)
            simp [List.mem_append, hki, hne]
        · rw [encode_testBit_ge _ hk, encode_testBit_ge _ hk]
          have hne : i.val ≠ k := by omega
          simp [hne]
      have hbranch : checkRealizableDFS rest (m ||| (2 ^ i.val)) = true := by
        have h2 := hchk.2
        rw [hdisj, hsup] at h2
        simpa using h2
      exact ih (pref ++ [i]) happ' (hnext.symm ▸ hbranch)

private theorem lookup_of_realizable (x : X) (hx : realizable L x) :
    ∃ v : Val13, u6Tree.lookup (encode x) = some v := by
  have h0 : encode (fun k => decide (k ∈ ([] : List (Fin 23))) && x k) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 23
    · simpa using encode_testBit (fun j => decide (j ∈ ([] : List (Fin 23))) && x j) ⟨k, hk⟩
    · exact encode_testBit_ge _ hk
  have hs := lookup_isSome_of_dfs x hx [] dfsOrder rfl (h0.symm ▸ checkRealizableDFS_ok)
  exact Option.isSome_iff_exists.mp hs

private def checkEdge (w : Nat) (v : Val13) (b : Nat) : Bool :=
  match u6Tree.lookup (w ^^^ (2 ^ b)) with
  | some v2 => decide (v.l1 v2 ≤ 2)
  | none => true

private def checkNode (w : Nat) (v : Val13) : Bool :=
  v.boxOK &&
  checkEdge w v 0 && checkEdge w v 1 && checkEdge w v 2 && checkEdge w v 3 &&
  checkEdge w v 4 && checkEdge w v 5 && checkEdge w v 6 && checkEdge w v 7 &&
  checkEdge w v 8 && checkEdge w v 9 && checkEdge w v 10 && checkEdge w v 11 &&
  checkEdge w v 12 && checkEdge w v 13 && checkEdge w v 14 && checkEdge w v 15 &&
  checkEdge w v 16 && checkEdge w v 17 && checkEdge w v 18 && checkEdge w v 19 &&
  checkEdge w v 20 && checkEdge w v 21 && checkEdge w v 22

private def checkTree : U6Tree → Bool
  | .leaf => true
  | .node w v l r => checkNode w v && checkTree l && checkTree r

private theorem checkTree_ok : checkTree u6Tree = true := by
  decide +kernel

private theorem checkNode_of_lookup (t : U6Tree) (ht : checkTree t = true)
    (m : Nat) (v : Val13) (hl : t.lookup m = some v) :
    checkNode m v = true := by
  induction t with
  | leaf => simp [U6Tree.lookup] at hl
  | node k val l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at ht
    simp only [U6Tree.lookup] at hl
    split_ifs at hl with h1 h2
    · cases hl
      have hmk : m = k := beq_iff_eq.mp h1
      exact hmk ▸ ht.1.1
    · exact ihl ht.1.2 hl
    · exact ihr ht.2 hl

private theorem checkNode_box (w : Nat) (v : Val13) (h : checkNode w v = true) :
    v.boxOK = true := by
  simp only [checkNode, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

private theorem checkNode_edge (w : Nat) (v : Val13) (h : checkNode w v = true) (b : Fin 23) :
    checkEdge w v b.val = true := by
  simp only [checkNode, Bool.and_eq_true] at h
  rcases b with ⟨_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n, hb⟩
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2
  · omega

private theorem checkPins_ok :
    (List.finRange 7).all (fun c =>
      match u6Tree.lookup (encode (pin L c)) with
      | some v =>
        (List.finRange 13).all fun j =>
          decide (v.get j = if pin R c j then 2 * beta j else 0)
      | none => false) = true := by
  decide +kernel

/-- Kernel-verified scale-2 integer count map for `2·U6` on its 580-word realizable domain `A(U6)`. -/
private def certRealizable2 : Cert L R alpha beta (realizable L) 2 where
  value := u6Map
  pin_mem := pin_mem_realizable L
  bound := by
    intro x hx j
    obtain ⟨v, hv⟩ := lookup_of_realizable x hx
    have hn := checkNode_of_lookup u6Tree checkTree_ok (encode x) v hv
    have hb := Val13.boxOK_sound v (checkNode_box _ _ hn) j
    simpa [u6Map, hv] using hb
  boundary := by
    intro c j
    have hp := List.all_eq_true.mp checkPins_ok c (List.mem_finRange c)
    cases hf : u6Tree.lookup (encode (pin L c)) with
    | none => simp [hf] at hp
    | some v =>
      simp only [hf] at hp
      have hbj := decide_eq_true_eq.mp (List.all_eq_true.mp hp j (List.mem_finRange j))
      simpa [u6Map, hf] using hbj
  contracts := by
    intro x hx y hy
    apply realizable_edges_suffice L L_injective u6Map alpha 2
    · intro u hu b hb
      obtain ⟨v1, hv1⟩ := lookup_of_realizable u hu
      obtain ⟨v2, hv2⟩ := lookup_of_realizable (Function.update u b (!(u b))) hb
      rw [encode_update_xor u b] at hv2
      have hn := checkNode_of_lookup u6Tree checkTree_ok (encode u) v1 hv1
      have hedge := checkNode_edge (encode u) v1 hn b
      unfold checkEdge at hedge
      rw [hv2] at hedge
      have hle : v1.l1 v2 ≤ 2 := decide_eq_true_eq.mp hedge
      have hmap1 : u6Map u = v1.get := by funext j; simp [u6Map, hv1]
      have hmap2 : u6Map (Function.update u b (!(u b))) = v2.get := by
        funext j; simp [u6Map, encode_update_xor u b, hv2]
      rw [hmap1, hmap2, Val13.l1_eq]
      simpa [alpha] using hle
    · exact hx
    · exact hy

theorem u6_realizable_2 : Nonempty (Cert L R alpha beta (realizable L) 2) :=
  ⟨certRealizable2⟩

/-- **Resolution of the Open Full-Cube Question for `U6` (`hexagon:2611.00252v1`, §4.1):**
`2·U6` admits a scale-2 integer count map on ALL `2^23 = 8,388,608` words of the full cube,
lifted directly from the 580-word certificate on `A(U6)` via `uniform_weight_full_cube_iff_realizable`. -/
theorem u6_full_2 : Nonempty (Cert L R alpha beta Full 2) :=
  (uniform_weight_full_cube_iff_realizable L L_injective R 1 beta 2).mpr u6_realizable_2

/-- **Complete Exact Full-Cube Spectrum of `U6`:** `k·U6` admits an integer count map
on all `8,388,608` words of `{0, 1}^23` if and only if `k` is even (`kmin(U6) = 2`). -/
theorem u6_full_spectrum (k : Nat) :
    Nonempty (Cert L R alpha beta Full k) ↔ Even k := by
  constructor
  · rintro ⟨C⟩
    exact even_of_cert trivial C
  · rintro ⟨m, rfl⟩
    obtain ⟨C2⟩ := u6_full_2
    have h2m : m + m = m * 2 := by omega
    rw [h2m]
    exact ⟨C2.scale m⟩

/-- **Complete Exact Realizable-Domain Spectrum of `U6`:** `Spec^A(U6) = 2ℕ`. -/
theorem u6_realizable_spectrum (k : Nat) :
    Nonempty (Cert L R alpha beta (realizable L) k) ↔ Even k := by
  rw [← uniform_weight_full_cube_iff_realizable L L_injective R 1 beta k]
  exact u6_full_spectrum k

/-- Unconditional holographic validity of `U6` on all graphs, derived from `certRealizable2`. -/
theorem u6_inequality {t b : Nat} (g : RTGraph 7 t b) :
    ∑ j, (beta j : NNReal) * g.entropy (R j) ≤ ∑ i, (alpha i : NNReal) * g.entropy (L i) :=
  certRealizable2.sound (by decide) g (realizable_covered g L)

end ScaleTwoCertificate

end Emergence.U6
