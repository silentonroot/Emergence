module

public import Emergence.ParityLocking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Folding normal form for contraction certificates

Let `C : Counts.Cert L R a b' D k` be a contraction certificate for any inequality, any number of parties, any domain
`D` and any scale `k`. Two moves on the values keep it a certificate:

* `cancelCert`: if the output terms `s ≠ t` have no common party, subtract `min (u s) (u t)` from both.
* `fillCert`: if `R s ⊆ R t`, move `min (u s) (k * b' t - u t)` from `s` to `t`.

In the two coordinates involved, each move is `(p, q) ↦ (max (p-q) 0, max (q-p) 0)` up to a reflection of `q`, so it is
1-Lipschitz for the `ℓ₁` distance. Every move lowers a natural-number potential, so the moves end. The result:

* `exists_normal`: a certificate exists only if one exists in which, at every word of `D`, output terms with no common
  party are never both positive, and a positive output forces every strictly larger term to its maximum.
* `exists_normal_even`: the same with even vertex parity (`ParityLocking.certParity = 0`) kept throughout.
* `exists_cert_iff_exists_normal`, `exists_cert_iff_exists_normal_even`: the resulting equivalences.

This is a statement about existence. A given certificate need not be in normal form. -/

@[expose] public section
namespace Emergence.FoldingNormalForm

open Weighted Counts ParityLocking
open scoped BigOperators

section Moves

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Subtract the common part of outputs `s` and `t`. -/
def cancel (s t : J) (u : J → Nat) (j : J) : Nat :=
  if j = s then u s - min (u s) (u t) else if j = t then u t - min (u s) (u t) else u j

/-- Move as much as fits below `M` from output `s` to output `t`. -/
def fill (M : Nat) (s t : J) (u : J → Nat) (j : J) : Nat :=
  if j = s then u s - min (u s) (M - u t) else if j = t then u t + min (u s) (M - u t) else u j

theorem sum_split {s t : J} (hst : s ≠ t) (f : J → Nat) :
    ∑ j, f j = f s + (f t + ∑ j ∈ (Finset.univ.erase s).erase t, f j) := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩),
    Finset.add_sum_erase _ _ (Finset.mem_univ s)]

theorem rest_congr {s t : J} {f g : J → Nat} (h : ∀ j, j ≠ s → j ≠ t → f j = g j) :
    ∑ j ∈ (Finset.univ.erase s).erase t, f j = ∑ j ∈ (Finset.univ.erase s).erase t, g j := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := Finset.mem_erase.mp hj
  exact h j (Finset.mem_erase.mp h1.2).1 h1.1

theorem cancel_l1_le {s t : J} (hst : s ≠ t) (u v : J → Nat) :
    l1 (cancel s t u) (cancel s t v) ≤ l1 u v := by
  unfold l1
  rw [sum_split hst, sum_split hst (fun j => Nat.dist (u j) (v j)),
    rest_congr (g := fun j => Nat.dist (u j) (v j)) (fun j h1 h2 => by simp [cancel, h1, h2])]
  have key : Nat.dist (cancel s t u s) (cancel s t v s) + Nat.dist (cancel s t u t) (cancel s t v t) ≤
      Nat.dist (u s) (v s) + Nat.dist (u t) (v t) := by
    simp only [cancel, ↓reduceIte, ite_eq_right hst.symm, Nat.dist]
    omega
  omega

theorem fill_l1_le {M : Nat} {s t : J} (hst : s ≠ t) {u v : J → Nat} (hu : u t ≤ M) (hv : v t ≤ M) :
    l1 (fill M s t u) (fill M s t v) ≤ l1 u v := by
  unfold l1
  rw [sum_split hst, sum_split hst (fun j => Nat.dist (u j) (v j)),
    rest_congr (g := fun j => Nat.dist (u j) (v j)) (fun j h1 h2 => by simp [fill, h1, h2])]
  have key : Nat.dist (fill M s t u s) (fill M s t v s) + Nat.dist (fill M s t u t) (fill M s t v t) ≤
      Nat.dist (u s) (v s) + Nat.dist (u t) (v t) := by
    simp only [fill, ↓reduceIte, ite_eq_right hst.symm, Nat.dist]
    omega
  omega

/-- Weighted size of a row. -/
def size (w : J → Nat) (u : J → Nat) : Nat := ∑ j, w j * u j

theorem cancel_size {s t : J} (hst : s ≠ t) (w u : J → Nat) :
    size w (cancel s t u) + (w s + w t) * min (u s) (u t) = size w u := by
  unfold size
  rw [sum_split hst, sum_split hst (fun j => w j * u j),
    rest_congr (g := fun j => w j * u j) (fun j h1 h2 => by simp [cancel, h1, h2])]
  simp only [cancel, ↓reduceIte, ite_eq_right hst.symm]
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (Nat.min_le_left (u s) (u t))
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.min_le_right (u s) (u t))
  generalize min (u s) (u t) = m at *
  rw [hp, hq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  ring

theorem fill_size {M : Nat} {s t : J} (hst : s ≠ t) (w u : J → Nat) :
    size w (fill M s t u) + w s * min (u s) (M - u t) = size w u + w t * min (u s) (M - u t) := by
  unfold size
  rw [sum_split hst, sum_split hst (fun j => w j * u j),
    rest_congr (g := fun j => w j * u j) (fun j h1 h2 => by simp [fill, h1, h2])]
  simp only [fill, ↓reduceIte, ite_eq_right hst.symm]
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (Nat.min_le_left (u s) (M - u t))
  generalize min (u s) (M - u t) = m at *
  rw [hp, Nat.add_sub_cancel_left]
  ring

omit [DecidableEq J] in
theorem outSum_eq_size (u : J → Nat) : outSum u = size (fun _ => 1) u := by
  simp [outSum, size]

end Moves

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {p : Nat}
  {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
  {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}

/-- Cancelling two outputs without a common party keeps a certificate a certificate. -/
def cancelCert (C : Cert L R a b' D k) {s t : J} (hst : s ≠ t) (hd : Disjoint (R s) (R t)) :
    Cert L R a b' D k where
  value x := cancel s t (C.value x)
  pin_mem := C.pin_mem
  bound x hx j := by
    have h1 := C.bound x hx j
    unfold cancel
    split_ifs with h h'
    · subst h; omega
    · subst h'; omega
    · exact h1
  boundary c j := by
    have hs := C.boundary c s
    have ht := C.boundary c t
    have hj := C.boundary c j
    have h0 : min (C.value (pin L c) s) (C.value (pin L c) t) = 0 := by
      rw [hs, ht]
      by_cases h1 : c ∈ R s
      · have h2 : c ∉ R t := Finset.disjoint_left.mp hd h1
        simp [pin, h2]
      · simp [pin, h1]
    unfold cancel
    rw [h0]
    split_ifs with h h' <;> simp_all
  contracts x hx y hy := (cancel_l1_le hst _ _).trans (C.contracts x hx y hy)

/-- Filling a larger output from a smaller one keeps a certificate a certificate. -/
def fillCert (C : Cert L R a b' D k) {s t : J} (hst : s ≠ t) (hsub : R s ⊆ R t) :
    Cert L R a b' D k where
  value x := fill (k * b' t) s t (C.value x)
  pin_mem := C.pin_mem
  bound x hx j := by
    have h1 := C.bound x hx j
    have h2 := C.bound x hx t
    unfold fill
    split_ifs with h h'
    · subst h; omega
    · subst h'; omega
    · exact h1
  boundary c j := by
    have hs := C.boundary c s
    have ht := C.boundary c t
    have hj := C.boundary c j
    have h0 : min (C.value (pin L c) s) (k * b' t - C.value (pin L c) t) = 0 := by
      rw [hs, ht]
      by_cases h1 : c ∈ R s
      · have h2 : c ∈ R t := hsub h1
        simp [pin, h2]
      · simp [pin, h1]
    unfold fill
    rw [h0]
    split_ifs with h h' <;> simp_all
  contracts x hx y hy :=
    (fill_l1_le hst (C.bound x hx t) (C.bound y hy t)).trans (C.contracts x hx y hy)

/-- The normal form at every word of the domain. -/
def Normal (C : Cert L R a b' D k) : Prop :=
  ∀ x, D x → (∀ s t, s ≠ t → Disjoint (R s) (R t) → C.value x s = 0 ∨ C.value x t = 0) ∧
    (∀ s t, R s ⊂ R t → C.value x s = 0 ∨ C.value x t = k * b' t)

/-- Even vertex parity on the domain. -/
def Even (C : Cert L R a b' D k) : Prop := ∀ x, D x → certParity a k C.value x = 0

/-- Weight of an output: larger terms are cheaper, and every weight is positive. -/
def weight (R : J → Finset (Fin p)) (j : J) : Nat := p + 1 - (R j).card

omit [Fintype J] [DecidableEq J] in
theorem weight_pos (R : J → Finset (Fin p)) (j : J) : 0 < weight R j := by
  have h := Finset.card_le_univ (R j)
  rw [Fintype.card_fin] at h
  unfold weight; omega

omit [Fintype J] [DecidableEq J] in
theorem weight_lt {s t : J} (h : R s ⊂ R t) : weight R t < weight R s := by
  have h1 := Finset.card_lt_card h
  have h2 := Finset.card_le_univ (R t)
  rw [Fintype.card_fin] at h2
  unfold weight; omega

open Classical in
/-- Total potential of a certificate. -/
noncomputable def potential (C : Cert L R a b' D k) : Nat := ∑ x : I → Bool, size (weight R) (C.value x)

omit [DecidableEq J] in
theorem potential_lt {C C' : Cert L R a b' D k}
    (hle : ∀ x, size (weight R) (C'.value x) ≤ size (weight R) (C.value x))
    {x₀ : I → Bool} (hlt : size (weight R) (C'.value x₀) < size (weight R) (C.value x₀)) :
    potential C' < potential C := by
  classical
  exact Finset.sum_lt_sum (fun x _ => hle x) ⟨x₀, Finset.mem_univ _, hlt⟩

theorem cancelCert_potential_lt (C : Cert L R a b' D k) {s t : J} (hst : s ≠ t)
    (hd : Disjoint (R s) (R t)) {x₀ : I → Bool} (hs : C.value x₀ s ≠ 0) (ht : C.value x₀ t ≠ 0) :
    potential (cancelCert C hst hd) < potential C := by
  have key := fun x => cancel_size hst (weight R) (C.value x)
  refine potential_lt (x₀ := x₀) (fun x => ?_) ?_
  · have h := key x
    change size _ (cancel s t (C.value x)) ≤ _
    omega
  · have h := key x₀
    change size _ (cancel s t (C.value x₀)) < _
    have hm : 0 < min (C.value x₀ s) (C.value x₀ t) := by omega
    have hw : 0 < weight R s + weight R t := by have := weight_pos R s; omega
    have := Nat.mul_pos hw hm
    omega

theorem fillCert_potential_lt (C : Cert L R a b' D k) {s t : J} (hst : s ≠ t) (hsub : R s ⊂ R t)
    {x₀ : I → Bool} (hs : C.value x₀ s ≠ 0) (ht : C.value x₀ t < k * b' t) :
    potential (fillCert C hst hsub.subset) < potential C := by
  have key := fun x => fill_size (M := k * b' t) hst (weight R) (C.value x)
  have hw := weight_lt hsub
  refine potential_lt (x₀ := x₀) (fun x => ?_) ?_
  · have h := key x
    change size _ (fill (k * b' t) s t (C.value x)) ≤ _
    have := Nat.mul_le_mul_right (min (C.value x s) (k * b' t - C.value x t)) hw.le
    omega
  · have h := key x₀
    change size _ (fill (k * b' t) s t (C.value x₀)) < _
    have hm : 0 < min (C.value x₀ s) (k * b' t - C.value x₀ t) := by omega
    have := Nat.mul_lt_mul_of_pos_right hw hm
    omega

theorem cancelCert_even {C : Cert L R a b' D k} (hC : Even C) {s t : J} (hst : s ≠ t)
    (hd : Disjoint (R s) (R t)) : Even (cancelCert C hst hd) := by
  intro x hx
  have h := hC x hx
  have key := cancel_size hst (fun _ => 1) (C.value x)
  unfold certParity at h ⊢
  change (outSum (cancel s t (C.value x)) + _) % 2 = 0
  rw [outSum_eq_size] at h ⊢
  omega

theorem fillCert_even {C : Cert L R a b' D k} (hC : Even C) {s t : J} (hst : s ≠ t)
    (hsub : R s ⊆ R t) : Even (fillCert C hst hsub) := by
  intro x hx
  have h := hC x hx
  have key := fill_size (M := k * b' t) hst (fun _ => 1) (C.value x)
  unfold certParity at h ⊢
  change (outSum (fill (k * b' t) s t (C.value x)) + _) % 2 = 0
  rw [outSum_eq_size] at h ⊢
  omega

/-- A property kept by both moves holds for some certificate in normal form. -/
theorem exists_normal_of_stable (P : Cert L R a b' D k → Prop)
    (hc : ∀ C, P C → ∀ s t (hst : s ≠ t) (hd : Disjoint (R s) (R t)), P (cancelCert C hst hd))
    (hf : ∀ C, P C → ∀ s t (hst : s ≠ t) (hsub : R s ⊆ R t), P (fillCert C hst hsub)) :
    ∀ n, ∀ C : Cert L R a b' D k, potential C = n → P C → ∃ C' : Cert L R a b' D k, Normal C' ∧ P C' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C hn hP
    by_cases hN : Normal C
    · exact ⟨C, hN, hP⟩
    unfold Normal at hN
    push Not at hN
    obtain ⟨x, hx, hx2⟩ := hN
    by_cases h1 : ∀ s t, s ≠ t → Disjoint (R s) (R t) → C.value x s = 0 ∨ C.value x t = 0
    · obtain ⟨s, t, hsub, hs, ht⟩ := hx2 h1
      have hst : s ≠ t := by rintro rfl; exact (ssubset_irrefl _ hsub)
      have hlt := fillCert_potential_lt C hst hsub hs (lt_of_le_of_ne (C.bound x hx t) ht)
      exact ih _ (hn ▸ hlt) _ rfl (hf C hP s t hst hsub.subset)
    · push Not at h1
      obtain ⟨s, t, hst, hd, hs, ht⟩ := h1
      exact ih _ (hn ▸ cancelCert_potential_lt C hst hd hs ht) _ rfl (hc C hP s t hst hd)

/-- **Folding theorem.** Every certificate can be replaced by one in normal form at the same scale and domain. -/
theorem exists_normal (C : Cert L R a b' D k) : ∃ C' : Cert L R a b' D k, Normal C' := by
  obtain ⟨C', h, _⟩ := exists_normal_of_stable (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) _ C rfl trivial
  exact ⟨C', h⟩

/-- **Folding keeps even parity.** -/
theorem exists_normal_even (C : Cert L R a b' D k) (hC : Even C) :
    ∃ C' : Cert L R a b' D k, Normal C' ∧ Even C' :=
  exists_normal_of_stable Even (fun _ h _ _ hst hd => cancelCert_even h hst hd)
    (fun _ h _ _ hst hs => fillCert_even h hst hs) _ C rfl hC

theorem exists_cert_iff_exists_normal :
    Nonempty (Cert L R a b' D k) ↔ ∃ C : Cert L R a b' D k, Normal C :=
  ⟨fun ⟨C⟩ => exists_normal C, fun ⟨C, _⟩ => ⟨C⟩⟩

/-- **Existence, parity and normal form together.** For a mod-2 balanced inequality with a positive output weight, a
certificate at scale `k ≥ 1` exists exactly when one exists that is in normal form and has even vertex parity. -/
theorem exists_cert_iff_exists_normal_even (hbal : Mod2Balanced L R a b') (hr0 : ∃ r0 : J, 1 ≤ b' r0) (hk : 1 ≤ k) :
    Nonempty (Cert L R a b' D k) ↔ ∃ C : Cert L R a b' D k, Normal C ∧ Even C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := (exists_cert_iff_exists_checkerboard_cert hbal hr0 hk).mp h
    exact exists_normal_even C hC
  · rintro ⟨C, _⟩
    exact ⟨C⟩

end Emergence.FoldingNormalForm
