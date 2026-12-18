module

public import Emergence.Weighted
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Emergence.Counts

open Weighted
variable {I J : Type} [Fintype I] [Fintype J] {p t b : Nat}

def l1 (u v : J → Nat) := ∑ j, Nat.dist (u j) (v j)

/-- A total function is a convenient extension by arbitrary values off the declared domain.
The bounds and Lipschitz obligations apply exactly on D. All pins belong to D. -/
structure Cert (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) (D : (I → Bool) → Prop) (k : Nat) where
  value : (I → Bool) → J → Nat
  pin_mem : ∀ c, D (pin L c)
  bound : ∀ x, D x → ∀ j, value x j ≤ k * b' j
  boundary : ∀ c j, value (pin L c) j = if pin R c j then k * b' j else 0
  contracts : ∀ x, D x → ∀ y, D y → l1 (value x) (value y) ≤ k * distance a x y

variable {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}

def Cert.scale (C : Cert L R a b' D k) (m : Nat) : Cert L R a b' D (m * k) where
  value x j := m * C.value x j
  pin_mem := C.pin_mem
  bound x hx j := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left m (C.bound x hx j)
  boundary c j := by rw [C.boundary]; split <;> simp [Nat.mul_assoc]
  contracts x hx y hy := by
    simpa [l1, Nat.dist_mul_left, ← Finset.mul_sum, Nat.mul_assoc] using
      Nat.mul_le_mul_left m (C.contracts x hx y hy)

abbrev Slots (b' : J → Nat) := (j : J) × Fin (b' j)

def unary (b' : J → Nat) (u : J → Nat) (s : Slots b') : Bool := decide (s.2.val < u s.1)

private theorem block_dist (n u v : Nat) (hu : u ≤ n) (hv : v ≤ n) :
    (∑ s : Fin n, if decide (s.val < u) = decide (s.val < v) then 0 else 1) = Nat.dist u v := by
  induction n generalizing u v with
  | zero => simp_all
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    cases u <;> cases v <;> simp [Nat.dist_succ_succ, Nat.dist_zero_left, Nat.dist_zero_right,
      Fin.val_succ] at *
    · rename_i v
      rw [Nat.add_comm v 1]; congr 1; simpa [Nat.dist_zero_left] using ih 0 v (by omega) hv
    · rename_i u
      rw [Nat.add_comm u 1]; congr 1; simpa [Nat.dist_zero_right] using ih u 0 hu (by omega)
    · exact ih _ _ hu hv

theorem unary_distance (b' : J → Nat) (u v : J → Nat)
    (hu : ∀ j, u j ≤ b' j) (hv : ∀ j, v j ≤ b' j) :
    distance (fun _ : Slots b' => 1 : Slots b' → Nat) (unary b' u) (unary b' v) = l1 u v := by
  unfold distance l1 unary
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ => block_dist _ _ _ (hu j) (hv j)

theorem diagonal_distance (w : I → Nat) (x y : I → Bool) :
    distance (fun _ : Slots w => 1 : Slots w → Nat) (fun s => x s.1) (fun s => y s.1) =
      distance w x y := by
  unfold distance
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp

private theorem cast_distance {H : Type} [Fintype H] (w : H → Nat) (x y : H → Bool) :
    ((distance w x y : Nat) : NNReal) = distance (fun i => (w i : NNReal)) x y := by
  simp [distance, apply_ite Nat.cast]

/-- Each RHS integer count chooses that many nested unit cuts for the same region. -/
theorem Cert.sound (C : Cert L R a b' D k) (hk : 0 < k) (g : RTGraph p t b)
    (cover : Covered g L D) :
    ∑ j, (b' j : NNReal) * g.entropy (R j) ≤ ∑ i, (a i : NNReal) * g.entropy (L i) := by
  let caps := fun j => k * b' j
  let f := fun x => unary caps (C.value x)
  have pins (c : Fin p) : f (pin L c) = pin (fun s : Slots caps => R s.1) c := by
    funext s
    change decide (s.2.val < C.value (pin L c) s.1) = pin R c s.1
    rw [C.boundary]
    cases h : pin R c s.1 <;> simp [s.2.isLt, caps] at *
  have lip (x) (hx : D x) (y) (hy : D y) :
      distance (fun _ : Slots caps => (1 : NNReal)) (f x) (f y) ≤
        distance (fun i => ((k * a i : Nat) : NNReal)) x y := by
    have hn := C.contracts x hx y hy
    rw [← unary_distance caps _ _ (C.bound x hx) (C.bound y hy)] at hn
    have heq : distance (fun i => k * a i) x y = k * distance a x y := by
      simp only [distance, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp
    rw [← heq] at hn
    have hcast := (Nat.cast_le (α := NNReal)).mpr hn
    simpa only [cast_distance, Nat.cast_one] using hcast
  have h := sound_on g L (fun s : Slots caps => R s.1) _ _ D cover f pins lip
  rw [Fintype.sum_sigma] at h
  apply (scale_iff (fun i => (a i : NNReal)) (fun j => (b' j : NNReal))
    (fun i => g.entropy (L i)) (fun j => g.entropy (R j)) (k := (k : NNReal))
    (by exact_mod_cast hk)).mp
  simpa [caps, nsmul_eq_mul] using h

end Emergence.Counts
