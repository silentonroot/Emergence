module

public import Emergence.Cube
import Mathlib.Tactic.Linarith

/-! Geodesic forcing. If two domain points are mapped at exactly k times their input
distance, every domain point on an input geodesic between them is mapped onto an output
geodesic with both distances exact. For superbalanced inequalities every pair of pins
is tight (Bell value zero), so this applies to every pin box. -/
@[expose] public section
namespace Emergence.Counts
open Weighted

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

theorem geodesic_forced {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) {u v z : I → Bool} (hu : D u) (hv : D v) (hz : D z)
    (hgeo : distance a u z + distance a z v = distance a u v)
    (htight : l1 (C.value u) (C.value v) = k * distance a u v) :
    l1 (C.value u) (C.value z) = k * distance a u z ∧
      l1 (C.value z) (C.value v) = k * distance a z v := by
  have h1 := C.contracts u hu z hz
  have h2 := C.contracts z hz v hv
  have tri := l1_triangle (C.value u) (C.value z) (C.value v)
  have split : k * distance a u v = k * distance a u z + k * distance a z v := by
    rw [← hgeo, Nat.mul_add]
  constructor <;> omega

/-- Pinned values are k-scaled indicator vectors, so their l1 distance is k times the
weighted Hamming distance of the output occurrence words. -/
theorem pins_l1 {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (c d : Fin p) :
    l1 (C.value (pin L c)) (C.value (pin L d)) = k * distance b' (pin R c) (pin R d) := by
  unfold l1 distance
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.boundary c j, C.boundary d j]
  cases pin R c j <;> cases pin R d j <;> simp [Nat.dist_self, Nat.dist_zero_left, Nat.dist_zero_right]

/-- Superbalance makes every pin pair tight, so every pin box is geodesically forced. -/
theorem pin_box_forced {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (c d : Fin p)
    (bell : distance a (pin L c) (pin L d) = distance b' (pin R c) (pin R d))
    {z : I → Bool} (hz : D z)
    (hgeo : distance a (pin L c) z + distance a z (pin L d) = distance a (pin L c) (pin L d)) :
    l1 (C.value (pin L c)) (C.value z) = k * distance a (pin L c) z ∧
      l1 (C.value z) (C.value (pin L d)) = k * distance a z (pin L d) :=
  geodesic_forced C (C.pin_mem c) (C.pin_mem d) hz hgeo (by rw [pins_l1, bell])

end Emergence.Counts
