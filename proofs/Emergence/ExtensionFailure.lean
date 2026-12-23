module

public import Emergence.CrossingWidth
public import Emergence.ExtensionTheory
public import Emergence.Cube
public import Emergence.GraphPrices
public import Emergence.Realizable
import Mathlib.Tactic.FinCases

/-! # Same-scale extension fails for unequal input weights

A valid graph inequality with a scale-one count map on its realizable words, no scale-one count map on the full cube, and a
scale-two count map on the full cube.

* `same_scale_extension_fails`: input weights `1, 2, 1, 1, 1`, three outputs. This instance is Proposition 5.1 of the anonymous,
  unrefereed manuscript "Extending contraction proofs of holographic entropy inequalities" (doi:10.5281/zenodo.24752793). The
  proof here does not use its text or code.
* `same_scale_extension_fails_parity_balanced`: the same inputs with a fourth output that records the parity defect. Now every
  label has even parity, so balance modulo two does not repair extension. Its four outputs cross pairwise, while
  `CrossingWidth.cert_iff_full` proves extension for at most two pairwise crossing outputs.

Neither instance is balanced in the usual sense; that case and three crossing outputs with even parity stay open. -/

@[expose] public section
namespace Emergence.ExtensionFailure

open Weighted Counts ExtensionTheory ParityLocking CrossingWidth Fractional
open scoped BigOperators

/-- Label `c` stands for the input word `(i, j, t)` with `(i, j)` equal to `00, 01, 11` for `c / 8 = 0, 1, 2` and `t = c % 8`.
Label `0` is the purifier. -/
def L : Fin 5 → Finset (Fin 24) :=
  ![{16, 17, 18, 19, 20, 21, 22, 23}, {8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23},
    {4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23}, {2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 22, 23},
    {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23}]

/-- Input weights. -/
def a : Fin 5 → Nat := ![1, 2, 1, 1, 1]

/-- The outputs; the last one records the parity defect of the first three. -/
def R4 : Fin 4 → Finset (Fin 24) :=
  ![{16, 18, 19, 20, 21, 22, 23}, {6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22},
    {5, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23}, {1, 2, 4, 5, 6, 7, 9, 12, 20}]

/-- The three outputs of the first instance. -/
def R3 : Fin 3 → Finset (Fin 24) := fun j => R4 j.castSucc

/-- The label of a word with `i ≤ j`; for `(1, 0, t)` the value is not used. -/
def lab (x : Fin 5 → Bool) : Fin 24 :=
  ⟨(if x 0 then 16 else if x 1 then 8 else 0) + ((if x 2 then 4 else 0) + (if x 3 then 2 else 0) + if x 4 then 1 else 0), by
    split_ifs <;> omega⟩

theorem L_injective : Function.Injective L := by decide +kernel
theorem R4_injective : Function.Injective R4 := by decide +kernel
theorem R3_injective : Function.Injective R3 := by decide +kernel

theorem pin_lab : ∀ x : Fin 5 → Bool, (x 0 = true → x 1 = true) → pin L (lab x) = x := by decide +kernel

theorem lab_pin : ∀ c, lab (pin L c) = c := by decide +kernel

/-- The realizable words are exactly the labels. -/
theorem eq_pin_of_realizable {x : Fin 5 → Bool} (hx : realizable L x) : pin L (lab x) = x :=
  pin_lab x fun h => hx.2 0 1 h (by decide +kernel)

theorem table_contracts : ∀ c d : Fin 24,
    l1 (fun j => if pin R4 c j then 1 else 0) (fun j => if pin R4 d j then 1 else 0) ≤ distance a (pin L c) (pin L d) := by
  decide +kernel

/-- The scale-one map on the realizable words, four outputs. -/
def realizableCert4 : Cert L R4 a (fun _ => 1) (realizable L) 1 where
  value x j := if pin R4 (lab x) j then 1 else 0
  pin_mem := pin_mem_realizable L
  bound x _ j := by split_ifs <;> omega
  boundary c j := by simp only [lab_pin]
  contracts x hx y hy := by
    have := table_contracts (lab x) (lab y)
    rwa [eq_pin_of_realizable hx, eq_pin_of_realizable hy, ← one_mul (distance a x y)] at this

theorem l1_castSucc_le {n : Nat} (u v : Fin (n + 1) → Nat) :
    l1 (fun j : Fin n => u j.castSucc) (fun j => v j.castSucc) ≤ l1 u v := by
  unfold l1; rw [Fin.sum_univ_castSucc]; exact Nat.le_add_right _ _

/-- Forgetting the last output. -/
def dropLast {D : (Fin 5 → Bool) → Prop} {k : Nat} (C : Cert L R4 a (fun _ => 1) D k) : Cert L R3 a (fun _ => 1) D k where
  value x j := C.value x j.castSucc
  pin_mem := C.pin_mem
  bound x hx j := C.bound x hx j.castSucc
  boundary c j := C.boundary c j.castSucc
  contracts x hx y hy := (l1_castSucc_le _ _).trans (C.contracts x hx y hy)

/-- The word `(1, 0, t)`. -/
def w (t : Fin 8) : Fin 5 → Bool := ![true, false, decide (4 ≤ t.val), decide (2 ≤ t.val % 4), decide (t.val % 2 = 1)]

/-- Row of the first three outputs at a label. -/
def row (c : Fin 24) (j : Fin 3) : Nat := if pin R3 c j then 1 else 0

/-- Output rows as numbers `4 y₀ + 2 y₁ + y₂`. -/
def dec (v : Nat) : Fin 3 → Nat := ![v / 4 % 2, v / 2 % 2, v % 2]

/-- The three rows allowed at `(1, 0, t)` by the labels `(0, 0, t)` and `(1, 1, t)`. -/
def cand : Fin 8 → Fin 3 → Nat :=
  ![![1, 2, 4], ![0, 1, 2], ![0, 2, 4], ![1, 2, 4], ![1, 2, 4], ![1, 3, 5], ![2, 3, 6], ![0, 1, 4]]

def low (t : Fin 8) : Fin 24 := ⟨t.val, by omega⟩
def high (t : Fin 8) : Fin 24 := ⟨16 + t.val, by omega⟩

theorem dist_low : ∀ t, distance a (w t) (pin L (low t)) = 1 := by decide +kernel
theorem dist_high : ∀ t, distance a (w t) (pin L (high t)) = 2 := by decide +kernel

theorem allowed_rows : ∀ (t : Fin 8) (v : Fin 3 → Bool), l1 (fun j => if v j then 1 else 0) (row (low t)) ≤ 1 →
    l1 (fun j => if v j then 1 else 0) (row (high t)) ≤ 2 → ∃ s, (fun j => if v j then 1 else 0) = dec (cand t s) := by
  decide +kernel

/-- The rows chosen at two neighbouring free words are within distance one. -/
abbrev Near (t u : Fin 8) (s s' : Fin 3) : Prop := l1 (dec (cand t s)) (dec (cand u s')) ≤ 1

theorem dist_edges : ∀ e ∈ ([(6, 7), (5, 7), (4, 6), (4, 5), (3, 7), (2, 6), (2, 3), (1, 5), (1, 3)] : List (Fin 8 × Fin 8)),
    distance a (w e.1) (w e.2) = 1 := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- No choice of allowed rows is consistent; the words are fixed in the order `7, 6, 5, 4, 3, 2, 1`. -/
theorem no_choice : ∀ s7 s6 : Fin 3, Near 6 7 s6 s7 → ∀ s5, Near 5 7 s5 s7 → ∀ s4, Near 4 6 s4 s6 → Near 4 5 s4 s5 →
    ∀ s3, Near 3 7 s3 s7 → ∀ s2, Near 2 6 s2 s6 → Near 2 3 s2 s3 → ∀ s1, Near 1 5 s1 s5 → Near 1 3 s1 s3 → False := by
  decide +kernel

theorem no_full_cert3 : IsEmpty (Cert L R3 a (fun _ => 1) (fun _ => True) 1) := by
  refine ⟨fun C => ?_⟩
  have key : ∀ t, ∃ s, C.value (w t) = dec (cand t s) := by
    intro t
    have hv : (fun j => if decide (C.value (w t) j = 1) then 1 else 0) = C.value (w t) := by
      funext j
      have := C.bound (w t) trivial j
      by_cases h : C.value (w t) j = 1 <;> simp [h]; omega
    have hb : ∀ c, C.value (pin L c) = row c := fun c => by funext j; rw [C.boundary]; rfl
    have h1 := C.contracts (w t) trivial (pin L (low t)) trivial
    have h2 := C.contracts (w t) trivial (pin L (high t)) trivial
    rw [hb, dist_low] at h1; rw [hb, dist_high] at h2
    have := allowed_rows t (fun j => decide (C.value (w t) j = 1))
    rw [hv] at this
    exact this h1 h2
  choose s hs using key
  have hn : ∀ e ∈ ([(6, 7), (5, 7), (4, 6), (4, 5), (3, 7), (2, 6), (2, 3), (1, 5), (1, 3)] : List (Fin 8 × Fin 8)),
      Near e.1 e.2 (s e.1) (s e.2) := by
    intro e he
    have := C.contracts (w e.1) trivial (w e.2) trivial
    rwa [dist_edges e he, hs, hs] at this
  simp only [List.forall_mem_cons] at hn
  obtain ⟨h67, h57, h46, h45, h37, h26, h23, h15, h13, -⟩ := hn
  exact no_choice (s 7) (s 6) h67 (s 5) h57 (s 4) h46 h45 (s 3) h37 (s 2) h26 h23 (s 1) h15 h13

theorem no_full_cert4 : IsEmpty (Cert L R4 a (fun _ => 1) (fun _ => True) 1) :=
  ⟨fun C => no_full_cert3.false (dropLast C)⟩

/-- The scale-two map: twice the table on labels, the sum of the rows `(0, 0, t)` and `(0, 1, t)` at `(1, 0, t)`. -/
def value2 (x : Fin 5 → Bool) (j : Fin 4) : Nat :=
  if x 0 = true ∧ x 1 = false then
    (if pin R4 (lab (Function.update x 0 false)) j then 1 else 0) +
      if pin R4 (lab (Function.update (Function.update x 0 false) 1 true)) j then 1 else 0
  else if pin R4 (lab x) j then 2 else 0

theorem value2_edges : ∀ (x : Fin 5 → Bool) (i : Fin 5), l1 (value2 x) (value2 (Function.update x i (!(x i)))) ≤ 2 * a i := by
  decide +kernel

def fullCert4 : Cert L R4 a (fun _ => 1) (fun _ => True) 2 where
  value := value2
  pin_mem _ := trivial
  bound x _ j := by unfold value2; split_ifs <;> omega
  boundary := by decide +kernel
  contracts x _ y _ := edges_suffice value2 a 2 value2_edges x y

theorem valid_of_realizable {m : Nat} {R : Fin m → Finset (Fin 24)} (C : Cert L R a (fun _ => 1) (realizable L) 1) :
    GraphValid L R (fun i => (a i : NNReal)) (fun _ => ((1 : Nat) : NNReal)) :=
  fun g => C.sound (by decide) g (realizable_covered g L)

theorem parity_balanced : Mod2Balanced L R4 a (fun _ => 1) := by unfold Mod2Balanced; decide +kernel

/-- The outputs of both instances cross pairwise. -/
theorem outputs_cross : ∀ s t : Fin 4, s ≠ t → Cross R4 s t := by unfold Cross; decide +kernel

/-- **Same-scale extension is false.** A valid inequality with pairwise different nonempty regions that avoid the purifier `0`,
three outputs of coefficient one and input weights `1, 2, 1, 1, 1`, has a count map on its realizable words at scale one, none
on the full cube at scale one, and one on the full cube at scale two. -/
theorem same_scale_extension_fails :
    ∃ (L : Fin 5 → Finset (Fin 24)) (R : Fin 3 → Finset (Fin 24)),
      Function.Injective L ∧ Function.Injective R ∧ (∀ i, (L i).Nonempty ∧ 0 ∉ L i) ∧
      (∀ j, (R j).Nonempty ∧ 0 ∉ R j) ∧
      GraphValid L R (fun i => ((![1, 2, 1, 1, 1] : Fin 5 → Nat) i : NNReal)) (fun _ => ((1 : Nat) : NNReal)) ∧
      Nonempty (Cert L R ![1, 2, 1, 1, 1] (fun _ => 1) (realizable L) 1) ∧ IsEmpty (Cert L R ![1, 2, 1, 1, 1] (fun _ => 1) (fun _ => True) 1) ∧
      Nonempty (Cert L R ![1, 2, 1, 1, 1] (fun _ => 1) (fun _ => True) 2) :=
  ⟨L, R3, L_injective, R3_injective, by decide +kernel, by decide +kernel,
    valid_of_realizable (dropLast realizableCert4), ⟨dropLast realizableCert4⟩, no_full_cert3, ⟨dropLast fullCert4⟩⟩

/-- **Balance modulo two does not repair it.** The same with a fourth output, now with even parity at every label. -/
theorem same_scale_extension_fails_parity_balanced :
    ∃ (L : Fin 5 → Finset (Fin 24)) (R : Fin 4 → Finset (Fin 24)),
      Function.Injective L ∧ Function.Injective R ∧ (∀ i, (L i).Nonempty ∧ 0 ∉ L i) ∧
      (∀ j, (R j).Nonempty ∧ 0 ∉ R j) ∧ Mod2Balanced L R ![1, 2, 1, 1, 1] (fun _ => 1) ∧
      GraphValid L R (fun i => ((![1, 2, 1, 1, 1] : Fin 5 → Nat) i : NNReal)) (fun _ => ((1 : Nat) : NNReal)) ∧
      Nonempty (Cert L R ![1, 2, 1, 1, 1] (fun _ => 1) (realizable L) 1) ∧ IsEmpty (Cert L R ![1, 2, 1, 1, 1] (fun _ => 1) (fun _ => True) 1) ∧
      Nonempty (Cert L R ![1, 2, 1, 1, 1] (fun _ => 1) (fun _ => True) 2) :=
  ⟨L, R4, L_injective, R4_injective, by decide +kernel, by decide +kernel, parity_balanced,
    valid_of_realizable realizableCert4, ⟨realizableCert4⟩, no_full_cert4, ⟨fullCert4⟩⟩

/-! ## Three outputs with even parity: a gap for distances that do not come from a cube

Whether three crossing outputs with even parity can fail on a weighted cube is open. For abstract distances they can: the six unknown rows below are
linked like the complete bipartite graph `K_{2,4}`, which is not a subgraph of any cube with the same distances. -/

/-- Rows of zeros and ones at distance at most one. -/
abbrev Close (y z : Fin 3 → Bool) : Prop := l1 (fun j => if y j then 1 else 0) (fun j => if z j then 1 else 0) ≤ 1

def corner : Fin 4 → Fin 3 → Bool := ![![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]]
def opposite (i : Fin 4) (j : Fin 3) : Bool := !corner i j

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem six_rows_no_integer_choice : ∀ u, Close u (opposite 2) → Close u (opposite 3) → ∀ v, Close v (opposite 0) → Close v (opposite 1) →
    ∀ w02, Close w02 (corner 1) → Close w02 (corner 3) → Close u w02 → Close v w02 →
    ∀ w03, Close w03 (corner 1) → Close w03 (corner 2) → Close u w03 → Close v w03 →
    ∀ w12, Close w12 (corner 0) → Close w12 (corner 3) → Close u w12 → Close v w12 →
    ∀ w13, Close w13 (corner 0) → Close w13 (corner 2) → Close u w13 → Close v w13 → False := by
  decide +kernel

/-- Twice a row of zeros and ones. -/
def twice (y : Fin 3 → Bool) (j : Fin 3) : Nat := if y j then 2 else 0

/-- The same constraints hold for half-integer rows (written with doubled entries). -/
theorem six_rows_half_integer_choice : ∃ u v w02 w03 w12 w13 : Fin 3 → Nat,
    (l1 u (twice (opposite 2)) ≤ 2 ∧ l1 u (twice (opposite 3)) ≤ 2 ∧ l1 v (twice (opposite 0)) ≤ 2 ∧ l1 v (twice (opposite 1)) ≤ 2) ∧
    (l1 w02 (twice (corner 1)) ≤ 2 ∧ l1 w02 (twice (corner 3)) ≤ 2 ∧ l1 w03 (twice (corner 1)) ≤ 2 ∧ l1 w03 (twice (corner 2)) ≤ 2) ∧
    (l1 w12 (twice (corner 0)) ≤ 2 ∧ l1 w12 (twice (corner 3)) ≤ 2 ∧ l1 w13 (twice (corner 0)) ≤ 2 ∧ l1 w13 (twice (corner 2)) ≤ 2) ∧
    (l1 u w02 ≤ 2 ∧ l1 u w03 ≤ 2 ∧ l1 u w12 ≤ 2 ∧ l1 u w13 ≤ 2) ∧ (l1 v w02 ≤ 2 ∧ l1 v w03 ≤ 2 ∧ l1 v w12 ≤ 2 ∧ l1 v w13 ≤ 2) :=
  ⟨![1, 1, 0], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1], ![0, 1, 1], ![1, 0, 1], by decide +kernel⟩

end Emergence.ExtensionFailure
