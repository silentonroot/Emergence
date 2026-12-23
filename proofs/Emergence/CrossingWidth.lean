module

public import Emergence.FoldingNormalForm
public import Emergence.ParityKirszbraun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Crossing width of the output terms and integer extension

Rows in folded normal form (`FoldRow`) satisfy one condition for every pair of output terms that are disjoint or strictly
nested. Two outputs are `Free` if they satisfy neither relation. For different regions this means that they cross: they
overlap and neither contains the other. `NoFreeTriple` says that no three outputs of positive capacity are pairwise free,
so the crossing width is at most two.

* `exists_common_row`: with `NoFreeTriple`, folded centres with radii of one common parity that meet pairwise have a
  common folded row. The proof lowers the largest excess by one unit step at a time.
* `partial_extension`: a parity-compatible folded partial assignment on any set of words of a weighted cube extends to
  the whole cube, and every given value is kept.
* `full_cert_of_pinLipschitz`, `cert_iff_full`: the pin inequalities with mod-2 balance (or an even scale) already give a
  full-cube certificate, so extension from any domain at the same scale holds.
* `partial_extension_of_noFreePair` and its corollaries: with no free pair no parity hypothesis is needed.
* `extension_iff_noFreeTriple`: the extension property holds for all weighted cubes exactly when there is no free triple.

Any number of parties, inputs and outputs, and arbitrary natural weights. The graph-theoretic background (bipartite
graphs whose balls have the Helly property) is known (Bandelt and Chepoi,
"Metric graph theory and geometry: a survey"; Chandgotia, Pak and Tassy, "Kirszbraun-type theorems for graphs"). The
condition on crossing regions is the one in the locking theorem of Karzanov and Lomonosov. -/

@[expose] public section
namespace Emergence.CrossingWidth

open Weighted Counts ParityLocking FoldingNormalForm ParityKirszbraun
open scoped BigOperators

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {p : Nat}

/-- Integer rows in the box `0 ≤ y ≤ B` that are in folded normal form. -/
def FoldRow (R : J → Finset (Fin p)) (B : J → Nat) (y : J → Nat) : Prop :=
  (∀ j, y j ≤ B j) ∧ (∀ s t, s ≠ t → Disjoint (R s) (R t) → y s = 0 ∨ y t = 0) ∧
    (∀ s t, R s ⊂ R t → y s = 0 ∨ y t = B t)

/-- Two outputs that are neither disjoint nor strictly nested. -/
def Free (R : J → Finset (Fin p)) (s t : J) : Prop :=
  s ≠ t ∧ ¬ Disjoint (R s) (R t) ∧ ¬ R s ⊂ R t ∧ ¬ R t ⊂ R s

/-- Two regions cross: they overlap and neither contains the other. -/
def Cross (R : J → Finset (Fin p)) (s t : J) : Prop :=
  ¬ Disjoint (R s) (R t) ∧ ¬ R s ⊆ R t ∧ ¬ R t ⊆ R s

/-- No three outputs of positive capacity are pairwise free. -/
def NoFreeTriple (R : J → Finset (Fin p)) (B : J → Nat) : Prop :=
  ∀ s t u, 1 ≤ B s → 1 ≤ B t → 1 ≤ B u → Free R s t → Free R t u → Free R s u → False

/-- No two outputs of positive capacity are free. -/
def NoFreePair (R : J → Finset (Fin p)) (B : J → Nat) : Prop :=
  ∀ s t, 1 ≤ B s → 1 ≤ B t → Free R s t → False

omit [Fintype J] [DecidableEq J] in
/-- For pairwise different regions, free means crossing. -/
theorem free_iff_cross {R : J → Finset (Fin p)} (hR : Function.Injective R) {s t : J} :
    Free R s t ↔ Cross R s t := by
  constructor
  · rintro ⟨hne, hd, h1, h2⟩
    exact ⟨hd, fun h => h1 (lt_of_le_of_ne h fun e => hne (hR e)),
      fun h => h2 (lt_of_le_of_ne h fun e => hne (hR e).symm)⟩
  · rintro ⟨hd, h1, h2⟩
    exact ⟨fun e => h1 (e ▸ Finset.Subset.refl _), hd, fun h => h1 h.1, fun h => h2 h.1⟩

/-! ## Unit steps -/

/-- One unit step in output `m.1`, up or down. -/
def mv (y : J → Nat) (m : J × Bool) : J → Nat :=
  Function.update y m.1 (if m.2 then y m.1 + 1 else y m.1 - 1)

/-- The step `m` from `y` goes toward `c`. -/
def Side (y c : J → Nat) (m : J × Bool) : Prop :=
  if m.2 then y m.1 < c m.1 else c m.1 < y m.1

theorem l1_split (y c : J → Nat) (j : J) :
    l1 y c = Nat.dist (y j) (c j) + ∑ i ∈ Finset.univ.erase j, Nat.dist (y i) (c i) :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm

theorem l1_mv (y c : J → Nat) (m : J × Bool) :
    l1 (mv y m) c = Nat.dist (if m.2 then y m.1 + 1 else y m.1 - 1) (c m.1) +
      ∑ i ∈ Finset.univ.erase m.1, Nat.dist (y i) (c i) := by
  rw [l1_split _ _ m.1]
  congr 1
  · simp [mv]
  · exact Finset.sum_congr rfl fun i hi => by simp [mv, Finset.ne_of_mem_erase hi]

theorem l1_mv_side {y c : J → Nat} {m : J × Bool} (h : Side y c m) : l1 (mv y m) c + 1 = l1 y c := by
  rw [l1_mv, l1_split y c m.1]
  obtain ⟨j, b⟩ := m
  cases b <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true, Nat.dist] at h ⊢ <;> omega

theorem l1_mv_le (y c : J → Nat) (m : J × Bool) : l1 (mv y m) c ≤ l1 y c + 1 := by
  rw [l1_mv, l1_split y c m.1]
  obtain ⟨j, b⟩ := m
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.dist] <;> omega

/-- A step changes the coordinate sum by one, up to a real change. -/
theorem outSum_mv {y : J → Nat} {m : J × Bool} (h : m.2 = false → 0 < y m.1) :
    outSum (mv y m) % 2 = (outSum y + 1) % 2 := by
  have e1 : outSum y = y m.1 + ∑ i ∈ Finset.univ.erase m.1, y i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ m.1)).symm
  have e2 : outSum (mv y m) = (if m.2 then y m.1 + 1 else y m.1 - 1) + ∑ i ∈ Finset.univ.erase m.1, y i := by
    rw [outSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m.1)]
    congr 1
    · simp [mv]
    · exact Finset.sum_congr rfl fun i hi => by simp [mv, Finset.ne_of_mem_erase hi]
  rw [e1, e2]
  obtain ⟨j, b⟩ := m
  cases b
  · have := h rfl
    simp only [Bool.false_eq_true, ite_false] at this ⊢; omega
  · simp only [ite_true]; omega

omit [Fintype J] in
theorem mv_same (y : J → Nat) (j : J) (b : Bool) : mv y (j, b) j = if b then y j + 1 else y j - 1 := by
  simp [mv]

omit [Fintype J] in
theorem mv_ne (y : J → Nat) {j i : J} (b : Bool) (h : i ≠ j) : mv y (j, b) i = y i := by
  simp [mv, h]

/-- **A step toward any other folded row stays folded.** Lower an output with a smallest region, or else raise one with a
largest region. -/
theorem exists_step {R : J → Finset (Fin p)} {B : J → Nat} {y c : J → Nat}
    (hy : FoldRow R B y) (hc : FoldRow R B c) (hne : y ≠ c) :
    ∃ m : J × Bool, Side y c m ∧ FoldRow R B (mv y m) := by
  by_cases h : ∃ j, c j < y j
  · obtain ⟨j0, hj0⟩ := h
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => c j < y j)
      (fun j => (R j).card) ⟨j0, by simpa using hj0⟩
    have hj' : c j < y j := by simpa using hj
    have hle : ∀ i, mv y (j, false) i ≤ y i := by
      intro i
      by_cases hi : i = j
      · subst hi; rw [mv_same]; simp
      · rw [mv_ne _ _ hi]
    refine ⟨(j, false), by simpa [Side] using hj', fun i => (hle i).trans (hy.1 i), ?_, ?_⟩
    · intro s t hst hd
      rcases hy.2.1 s t hst hd with h | h
      · left; have := hle s; omega
      · right; have := hle t; omega
    · intro s t hst
      rcases hy.2.2 s t hst with h | h
      · left; have := hle s; omega
      by_cases hs : y s = 0
      · left; have := hle s; omega
      by_cases ht : t = j
      · subst ht
        exfalso
        rcases hc.2.2 s t hst with h' | h'
        · have hmem : s ∈ Finset.univ.filter fun j => c j < y j := by simp; omega
          have h1 := hmin s hmem
          have h2 := Finset.card_lt_card hst
          omega
        · omega
      · right; rw [mv_ne _ _ ht]; exact h
  · push Not at h
    have hex : ∃ j, y j < c j := by
      by_contra hcon
      push Not at hcon
      exact hne (funext fun j => le_antisymm (h j) (hcon j))
    obtain ⟨j0, hj0⟩ := hex
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => y j < c j)
      (fun j => (R j).card) ⟨j0, by simpa using hj0⟩
    have hj' : y j < c j := by simpa using hj
    have hself : mv y (j, true) j = y j + 1 := by rw [mv_same]; simp
    refine ⟨(j, true), by simpa [Side] using hj', ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst hi; rw [hself]; have := hc.1 i; omega
      · rw [mv_ne _ _ hi]; exact hy.1 i
    · intro s t hst hd
      by_cases hs : s = j
      · subst hs
        right; rw [mv_ne _ _ (Ne.symm hst)]
        have := h t
        rcases hc.2.1 s t hst hd with h' | h' <;> omega
      by_cases ht : t = j
      · subst ht
        left; rw [mv_ne _ _ hst]
        have := h s
        rcases hc.2.1 s t hst hd with h' | h' <;> omega
      · rw [mv_ne _ _ hs, mv_ne _ _ ht]; exact hy.2.1 s t hst hd
    · intro s t hst
      by_cases hs : s = j
      · subst hs
        have hts : t ≠ s := by rintro rfl; exact (ssubset_irrefl _ hst)
        right; rw [mv_ne _ _ hts]
        rcases hc.2.2 s t hst with h' | h'
        · omega
        by_contra hcon
        have hmem : t ∈ Finset.univ.filter fun j => y j < c j := by
          have := h t; simp; omega
        have h1 := hmax t hmem
        have h2 := Finset.card_lt_card hst
        omega
      by_cases ht : t = j
      · subst ht
        left; rw [mv_ne _ _ hs]
        have := hc.1 t
        rcases hy.2.2 s t hst with h' | h' <;> omega
      · rw [mv_ne _ _ hs, mv_ne _ _ ht]; exact hy.2.2 s t hst

/-! ## Medians and common steps -/

/-- Median of three natural numbers. -/
def med (a b c : Nat) : Nat := max (min a b) (min c (max a b))

omit [Fintype J] [DecidableEq J] in
/-- Folded rows are closed under the coordinatewise median. -/
theorem foldRow_med {R : J → Finset (Fin p)} {B : J → Nat} {x y z : J → Nat}
    (hx : FoldRow R B x) (hy : FoldRow R B y) (hz : FoldRow R B z) :
    FoldRow R B (fun j => med (x j) (y j) (z j)) := by
  refine ⟨fun j => ?_, fun s t hst hd => ?_, fun s t hst => ?_⟩
  · have := hx.1 j; have := hy.1 j; have := hz.1 j
    simp only [med]; omega
  · have h1 := hx.2.1 s t hst hd; have h2 := hy.2.1 s t hst hd; have h3 := hz.2.1 s t hst hd
    simp only [med]; omega
  · have h1 := hx.2.2 s t hst; have h2 := hy.2.2 s t hst; have h3 := hz.2.2 s t hst
    have := hx.1 t; have := hy.1 t; have := hz.1 t
    simp only [med]; omega

/-- **Pair lemma.** If `y` is not between two folded rows, one folded unit step goes toward both. -/
theorem exists_common_step {R : J → Finset (Fin p)} {B : J → Nat} {y c c' : J → Nat}
    (hy : FoldRow R B y) (hc : FoldRow R B c) (hc' : FoldRow R B c') (hlt : l1 c c' < l1 y c + l1 y c') :
    ∃ m : J × Bool, Side y c m ∧ Side y c' m ∧ FoldRow R B (mv y m) := by
  have hne : y ≠ fun j => med (y j) (c j) (c' j) := by
    intro he
    apply absurd hlt
    unfold l1
    rw [← Finset.sum_add_distrib, not_lt]
    refine Finset.sum_le_sum fun j _ => ?_
    have := congrFun he j
    simp only [med] at this
    unfold Nat.dist; omega
  obtain ⟨m, hs, hm⟩ := exists_step hy (foldRow_med hy hc hc') hne
  refine ⟨m, ?_, ?_, hm⟩ <;>
  · obtain ⟨j, b⟩ := m
    cases b <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true, med] at hs ⊢ <;> omega

omit [Fintype J] in
/-- **Two folded steps toward one folded row use free outputs.** -/
theorem free_of_steps {R : J → Finset (Fin p)} {B : J → Nat} {y c : J → Nat} {m m' : J × Bool}
    (hy : FoldRow R B y) (hc : FoldRow R B c) (hs : Side y c m) (hm : FoldRow R B (mv y m))
    (hs' : Side y c m') (hm' : FoldRow R B (mv y m')) (hne : m ≠ m') : Free R m.1 m'.1 := by
  obtain ⟨j, b⟩ := m
  obtain ⟨j', b'⟩ := m'
  have hjj : j ≠ j' := by
    rintro rfl
    apply hne
    cases b <;> cases b' <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true] at hs hs' <;>
      first | rfl | omega
  have e1 := mv_same y j b
  have e2 := mv_ne y b (Ne.symm hjj)
  have e3 := mv_same y j' b'
  have e4 := mv_ne y b' hjj
  have b1 := hy.1 j; have b2 := hy.1 j'; have b3 := hc.1 j; have b4 := hc.1 j'
  have b5 := hm.1 j; have b6 := hm'.1 j'
  refine ⟨hjj, fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · have h1 := hy.2.1 _ _ hjj hd; have h2 := hc.2.1 _ _ hjj hd
    have h3 := hm.2.1 _ _ hjj hd; have h4 := hm'.2.1 _ _ hjj hd
    rw [e1, e2] at h3; rw [e3, e4] at h4
    cases b <;> cases b' <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true] at * <;> omega
  · have h1 := hy.2.2 _ _ hd; have h2 := hc.2.2 _ _ hd
    have h3 := hm.2.2 _ _ hd; have h4 := hm'.2.2 _ _ hd
    rw [e1, e2] at h3; rw [e3, e4] at h4; rw [e1] at b5; rw [e3] at b6
    cases b <;> cases b' <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true] at * <;> omega
  · have h1 := hy.2.2 _ _ hd; have h2 := hc.2.2 _ _ hd
    have h3 := hm.2.2 _ _ hd; have h4 := hm'.2.2 _ _ hd
    rw [e1, e2] at h3; rw [e3, e4] at h4; rw [e1] at b5; rw [e3] at b6
    cases b <;> cases b' <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

omit [Fintype J] [DecidableEq J] in
theorem capacity_pos {R : J → Finset (Fin p)} {B : J → Nat} {y c : J → Nat} {m : J × Bool}
    (hy : FoldRow R B y) (hc : FoldRow R B c) (hs : Side y c m) : 1 ≤ B m.1 := by
  have := hy.1 m.1; have := hc.1 m.1
  obtain ⟨j, b⟩ := m
  cases b <;> simp only [Side, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

/-- Pairwise intersecting families without a common element contain a triangle. -/
theorem exists_common_of_no_triangle {ι M : Type*} (W : Finset ι) (hW : W.Nonempty) (T : ι → M → Prop)
    (F : M → M → Prop) (hF : ∀ i ∈ W, ∀ m m', T i m → T i m' → m ≠ m' → F m m')
    (hpair : ∀ i ∈ W, ∀ i' ∈ W, ∃ m, T i m ∧ T i' m)
    (hno : ∀ a b c, F a b → F b c → F a c → False) : ∃ m, ∀ i ∈ W, T i m := by
  obtain ⟨i0, h0⟩ := hW
  obtain ⟨a, ha, -⟩ := hpair i0 h0 i0 h0
  by_contra hcon
  push Not at hcon
  obtain ⟨i1, h1, ha1⟩ := hcon a
  obtain ⟨b, hb0, hb1⟩ := hpair i0 h0 i1 h1
  obtain ⟨i2, h2, hb2⟩ := hcon b
  obtain ⟨c, hc0, hc2⟩ := hpair i0 h0 i2 h2
  have hab : a ≠ b := by rintro rfl; exact ha1 hb1
  have hbc : b ≠ c := by rintro rfl; exact hb2 hc2
  by_cases hac : a = c
  · subst hac
    obtain ⟨d, hd1, hd2⟩ := hpair i1 h1 i2 h2
    have hbd : b ≠ d := by rintro rfl; exact hb2 hd2
    have had : a ≠ d := by rintro rfl; exact ha1 hd1
    exact hno a b d (hF i0 h0 _ _ ha hb0 hab) (hF i1 h1 _ _ hb1 hd1 hbd) (hF i2 h2 _ _ hc2 hd2 had)
  · exact hno a b c (hF i0 h0 _ _ ha hb0 hab) (hF i0 h0 _ _ hb0 hc0 hbc) (hF i0 h0 _ _ ha hc0 hac)

/-! ## The descent -/

section Descent

variable {ι : Type*} {R : J → Finset (Fin p)} {B : J → Nat}

/-- **Descent.** From any folded row, unit steps lower the largest excess to zero. -/
theorem descent (hfree : NoFreeTriple R B) (S : Finset ι) (c : ι → J → Nat) (r : ι → Nat)
    (hc : ∀ i ∈ S, FoldRow R B (c i)) (hpair : ∀ i ∈ S, ∀ i' ∈ S, l1 (c i) (c i') ≤ r i + r i')
    {e : Nat} (hpar : ∀ i ∈ S, (outSum (c i) + r i) % 2 = e) :
    ∀ n y, FoldRow R B y → (∀ i ∈ S, l1 y (c i) ≤ r i + n) →
      ∃ z, FoldRow R B z ∧ ∀ i ∈ S, l1 z (c i) ≤ r i := by
  classical
  intro n
  induction n with
  | zero => exact fun y hy h => ⟨y, hy, h⟩
  | succ n ih =>
    intro y hy h
    set W := S.filter fun i => l1 y (c i) = r i + (n + 1) with hWdef
    have hWS : ∀ i ∈ W, i ∈ S ∧ l1 y (c i) = r i + (n + 1) := fun i hi => Finset.mem_filter.mp hi
    by_cases hW : W.Nonempty
    · obtain ⟨m, hm⟩ := exists_common_of_no_triangle W hW
        (fun i m => Side y (c i) m ∧ FoldRow R B (mv y m))
        (fun m m' => 1 ≤ B m.1 ∧ 1 ≤ B m'.1 ∧ Free R m.1 m'.1)
        (fun i hi m m' h1 h2 hne => ⟨capacity_pos hy (hc i (hWS i hi).1) h1.1,
          capacity_pos hy (hc i (hWS i hi).1) h2.1,
          free_of_steps hy (hc i (hWS i hi).1) h1.1 h1.2 h2.1 h2.2 hne⟩)
        (fun i hi i' hi' => by
          obtain ⟨hS, hi⟩ := hWS i hi
          obtain ⟨hS', hi'⟩ := hWS i' hi'
          obtain ⟨m, h1, h2, h3⟩ := exists_common_step hy (hc i hS) (hc i' hS')
            (by have := hpair i hS i' hS'; omega)
          exact ⟨m, ⟨h1, h3⟩, ⟨h2, h3⟩⟩)
        (fun a b c h1 h2 h3 => hfree a.1 b.1 c.1 h1.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2 h3.2.2)
      obtain ⟨i0, hi0⟩ := hW
      refine ih (mv y m) (hm i0 hi0).2 fun i hi => ?_
      by_cases hiW : i ∈ W
      · have h1 := l1_mv_side (hm i hiW).1
        have h2 := (hWS i hiW).2
        omega
      · have h0 := hWS i0 hi0
        have h1 := l1_mv_le y (c i) m
        have h2 := h i hi
        have h3 : l1 y (c i) ≠ r i + (n + 1) := fun he => hiW (Finset.mem_filter.mpr ⟨hi, he⟩)
        have h4 := l1_mod_two y (c i)
        have h5 := l1_mod_two y (c i0)
        have h6 := hpar i hi
        have h7 := hpar i0 h0.1
        omega
    · refine ih y hy fun i hi => ?_
      have h1 := h i hi
      have h2 : l1 y (c i) ≠ r i + (n + 1) := fun he => hW ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
      omega

/-- The same descent without parity when no two outputs are free. -/
theorem descent_of_noFreePair (hfree : NoFreePair R B) (S : Finset ι) (c : ι → J → Nat) (r : ι → Nat)
    (hc : ∀ i ∈ S, FoldRow R B (c i)) (hpair : ∀ i ∈ S, ∀ i' ∈ S, l1 (c i) (c i') ≤ r i + r i') :
    ∀ n y, FoldRow R B y → (∀ i ∈ S, l1 y (c i) ≤ r i + n) →
      ∃ z, FoldRow R B z ∧ ∀ i ∈ S, l1 z (c i) ≤ r i := by
  intro n
  induction n with
  | zero => exact fun y hy h => ⟨y, hy, h⟩
  | succ n ih =>
    intro y hy h
    by_cases hW : ∃ i ∈ S, l1 y (c i) = r i + (n + 1)
    · obtain ⟨i0, h0, he0⟩ := hW
      obtain ⟨m, hm1, -, hm⟩ := exists_common_step hy (hc i0 h0) (hc i0 h0)
        (by have := hpair i0 h0 i0 h0; omega)
      refine ih (mv y m) hm fun i hi => ?_
      by_cases hbig : r i + n ≤ l1 y (c i)
      · obtain ⟨m', h1, h2, h3⟩ := exists_common_step hy (hc i0 h0) (hc i hi)
          (by have := hpair i0 h0 i hi; omega)
        have hmm : m' = m := by
          by_contra hne
          exact hfree _ _ (capacity_pos hy (hc i0 h0) h1) (capacity_pos hy (hc i0 h0) hm1)
            (free_of_steps hy (hc i0 h0) h1 h3 hm1 hm hne)
        subst hmm
        have h4 := l1_mv_side h2
        have h5 := h i hi
        omega
      · have := l1_mv_le y (c i) m
        omega
    · push Not at hW
      exact ih y hy fun i hi => by have := h i hi; have := hW i hi; omega

omit [Fintype J] [DecidableEq J] in
theorem foldRow_zero : FoldRow R B (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _, fun _ _ _ _ => Or.inl rfl, fun _ _ _ => Or.inl rfl⟩

/-- If some capacity is positive, no folded row is alone. -/
theorem exists_ne_row (hB : ∃ j, 1 ≤ B j) (y : J → Nat) : ∃ z, FoldRow R B z ∧ y ≠ z := by
  by_cases hy : y = fun _ => 0
  · obtain ⟨j0, hj0⟩ := hB
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => 1 ≤ B j)
      (fun j => (R j).card) ⟨j0, by simpa using hj0⟩
    have hj' : 1 ≤ B j := by simpa using hj
    refine ⟨mv (fun _ => 0) (j, true), ⟨fun i => ?_, fun s t hst _ => ?_, fun s t hst => ?_⟩, ?_⟩
    · by_cases hi : i = j
      · subst hi; rw [mv_same]; simpa using hj'
      · rw [mv_ne _ _ hi]; exact Nat.zero_le _
    · by_cases hs : s = j
      · right; subst hs; rw [mv_ne _ _ (Ne.symm hst)]
      · left; rw [mv_ne _ _ hs]
    · by_cases hs : s = j
      · subst hs
        have hts : t ≠ s := by rintro rfl; exact (ssubset_irrefl _ hst)
        right; rw [mv_ne _ _ hts]
        by_contra hcon
        have h1 := hmax t (by simp; omega)
        have h2 := Finset.card_lt_card hst
        omega
      · left; rw [mv_ne _ _ hs]
    · subst hy
      intro he
      have := congrFun he j
      rw [mv_same] at this
      simp at this
  · exact ⟨_, foldRow_zero, hy⟩

/-- **Common row (one-word extension).** With no free triple, parity-compatible folded centres that meet pairwise have a
common folded row of the right parity. -/
theorem exists_common_row (hfree : NoFreeTriple R B) (hB : ∃ j, 1 ≤ B j) (S : Finset ι)
    (c : ι → J → Nat) (r : ι → Nat) (hc : ∀ i ∈ S, FoldRow R B (c i))
    (hpair : ∀ i ∈ S, ∀ i' ∈ S, l1 (c i) (c i') ≤ r i + r i')
    {e : Nat} (he : e < 2) (hpar : ∀ i ∈ S, (outSum (c i) + r i) % 2 = e) :
    ∃ z, FoldRow R B z ∧ outSum z % 2 = e ∧ ∀ i ∈ S, l1 z (c i) ≤ r i := by
  obtain ⟨z, hz, hzr⟩ := descent hfree S c r hc hpair hpar
    (∑ i ∈ S, l1 (fun _ => 0) (c i)) (fun _ => 0) foldRow_zero fun i hi => by
      have := Finset.single_le_sum (f := fun i => l1 (fun _ => 0) (c i)) (fun _ _ => Nat.zero_le _) hi
      omega
  by_cases hp : outSum z % 2 = e
  · exact ⟨z, hz, hp, hzr⟩
  · obtain ⟨w, hw, hne⟩ := exists_ne_row (R := R) hB z
    obtain ⟨m, hs, hm⟩ := exists_step hz hw hne
    have hsum := outSum_mv (y := z) (m := m) (by
      intro hb; simp only [Side, hb, Bool.false_eq_true, ite_false] at hs; omega)
    refine ⟨mv z m, hm, by omega, fun i hi => ?_⟩
    have h1 := l1_mv_le z (c i) m
    have h2 := l1_mod_two z (c i)
    have h3 := hpar i hi
    have h4 := hzr i hi
    omega

end Descent

/-! ## Extension over a weighted cube -/

section Cube

variable {R : J → Finset (Fin p)} {B : J → Nat}

omit [DecidableEq J] in
theorem l1_symm (u v : J → Nat) : l1 u v = l1 v u :=
  Finset.sum_congr rfl fun j _ => Nat.dist_comm (u j) (v j)

omit [DecidableEq J] in
theorem l1_zero_of_self (u : J → Nat) : l1 u u = 0 := by simp [l1, Nat.dist_self]

theorem dist_symm (a : I → Nat) (x y : I → Bool) : distance a x y = distance a y x :=
  Finset.sum_congr rfl fun i _ => by simp [eq_comm]

theorem dist_tri (a : I → Nat) (x y z : I → Bool) :
    distance a y z ≤ distance a x y + distance a x z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> simp

omit [DecidableEq J] in
/-- One-word extension, used once for every missing word, gives a full extension. -/
theorem extend_of_step (a : I → Nat) (k : Nat) (P : (I → Bool) → (J → Nat) → Prop)
    (step : ∀ (S : Finset (I → Bool)) (f : (I → Bool) → J → Nat), (∀ x ∈ S, P x (f x)) →
      (∀ x ∈ S, ∀ y ∈ S, l1 (f x) (f y) ≤ k * distance a x y) →
      ∀ x, ∃ z, P x z ∧ ∀ y ∈ S, l1 z (f y) ≤ k * distance a x y)
    (S : Finset (I → Bool)) (f : (I → Bool) → J → Nat) (hP : ∀ x ∈ S, P x (f x))
    (hcon : ∀ x ∈ S, ∀ y ∈ S, l1 (f x) (f y) ≤ k * distance a x y) :
    ∃ g : (I → Bool) → J → Nat, (∀ x ∈ S, g x = f x) ∧ (∀ x, P x (g x)) ∧
      ∀ x y, l1 (g x) (g y) ≤ k * distance a x y := by
  classical
  have key : ∀ T : Finset (I → Bool), ∃ g : (I → Bool) → J → Nat, (∀ x ∈ S, g x = f x) ∧
      (∀ x ∈ S ∪ T, P x (g x)) ∧ ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, l1 (g x) (g y) ≤ k * distance a x y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨f, fun _ _ => rfl, by simpa using hP, by simpa using hcon⟩
    | @insert w T _ ih =>
      obtain ⟨g, hg, hgP, hgc⟩ := ih
      by_cases hw : w ∈ S ∪ T
      · have hU : S ∪ insert w T = S ∪ T := by rw [Finset.union_insert, Finset.insert_eq_of_mem hw]
        exact ⟨g, hg, by rwa [hU], by rwa [hU]⟩
      · obtain ⟨z, hz, hzc⟩ := step (S ∪ T) g hgP hgc w
        have hne : ∀ x ∈ S ∪ T, x ≠ w := fun x hx h => hw (h ▸ hx)
        have hval : ∀ x ∈ S ∪ T, Function.update g w z x = g x := fun x hx =>
          Function.update_of_ne (hne x hx) _ _
        refine ⟨Function.update g w z, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
        · rw [hval x (Finset.mem_union_left _ hx)]; exact hg x hx
        · rw [Finset.union_insert, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · rw [Function.update_self]; exact hz
          · rw [hval x hx]; exact hgP x hx
        · rw [Finset.union_insert, Finset.mem_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rw [l1_zero_of_self]; exact Nat.zero_le _
          · rw [Function.update_self, hval y hy]; exact hzc y hy
          · rw [Function.update_self, hval x hx, l1_symm, dist_symm]; exact hzc x hx
          · rw [hval x hx, hval y hy]; exact hgc x hx y hy
  obtain ⟨g, h1, h2, h3⟩ := key Finset.univ
  exact ⟨g, h1, fun x => h2 x (by simp), fun x y => h3 x (by simp) y (by simp)⟩

/-- **Partial extension.** Crossing width at most two: every folded, parity-compatible, pairwise contracting partial
assignment on a weighted cube extends to the whole cube, with every given value kept. -/
theorem partial_extension (hfree : NoFreeTriple R B) (hB : ∃ j, 1 ≤ B j) (a : I → Nat) (k : Nat)
    (S : Finset (I → Bool)) (f : (I → Bool) → J → Nat) {e : Nat} (he : e < 2)
    (hrow : ∀ x ∈ S, FoldRow R B (f x)) (hpar : ∀ x ∈ S, certParity a k f x = e)
    (hcon : ∀ x ∈ S, ∀ y ∈ S, l1 (f x) (f y) ≤ k * distance a x y) :
    ∃ g : (I → Bool) → J → Nat, (∀ x ∈ S, g x = f x) ∧ (∀ x, FoldRow R B (g x)) ∧
      (∀ x, certParity a k g x = e) ∧ ∀ x y, l1 (g x) (g y) ≤ k * distance a x y := by
  classical
  obtain ⟨g, h1, h2, h3⟩ := extend_of_step a k
    (fun x z => FoldRow R B z ∧ (outSum z + k * wordWt a x) % 2 = e)
    (fun S f hP hc x => by
      obtain ⟨z, hz, hzp, hzr⟩ := exists_common_row hfree hB S f (fun y => k * distance a x y)
        (fun y hy => (hP y hy).1)
        (fun y hy y' hy' => by
          have h1 := hc y hy y' hy'
          have h2 := Nat.mul_le_mul_left k (dist_tri a x y y')
          rw [Nat.mul_add] at h2; exact h1.trans h2)
        (e := (e + k * wordWt a x) % 2) (Nat.mod_lt _ (by omega))
        (fun y hy => by
          have h1 := (hP y hy).2
          have h2 := distance_mod_two a x y
          have h3 : (k * distance a x y) % 2 = (k * wordWt a x + k * wordWt a y) % 2 := by
            rw [Nat.mul_mod, h2, ← Nat.mul_mod, Nat.mul_add]
          omega)
      exact ⟨z, ⟨hz, by omega⟩, hzr⟩)
    S f (fun x hx => ⟨hrow x hx, hpar x hx⟩) hcon
  exact ⟨g, h1, fun x => (h2 x).1, fun x => (h2 x).2, h3⟩

/-- **Partial extension without parity**, when no two outputs are free. -/
theorem partial_extension_of_noFreePair (hfree : NoFreePair R B) (a : I → Nat) (k : Nat)
    (S : Finset (I → Bool)) (f : (I → Bool) → J → Nat) (hrow : ∀ x ∈ S, FoldRow R B (f x))
    (hcon : ∀ x ∈ S, ∀ y ∈ S, l1 (f x) (f y) ≤ k * distance a x y) :
    ∃ g : (I → Bool) → J → Nat, (∀ x ∈ S, g x = f x) ∧ (∀ x, FoldRow R B (g x)) ∧
      ∀ x y, l1 (g x) (g y) ≤ k * distance a x y := by
  classical
  refine extend_of_step a k (fun _ z => FoldRow R B z) (fun S f hP hc x => ?_) S f hrow hcon
  obtain ⟨z, hz, hzr⟩ := descent_of_noFreePair hfree S f (fun y => k * distance a x y) hP
    (fun y hy y' hy' => by
      have h1 := hc y hy y' hy'
      have h2 := Nat.mul_le_mul_left k (dist_tri a x y y')
      rw [Nat.mul_add] at h2; exact h1.trans h2)
    (∑ i ∈ S, l1 (fun _ => 0) (f i)) (fun _ => 0) foldRow_zero fun i hi => by
      have := Finset.single_le_sum (f := fun i => l1 (fun _ => 0) (f i)) (fun _ _ => Nat.zero_le _) hi
      omega
  exact ⟨z, hz, hzr⟩

end Cube

/-! ## Certificates -/

section Certificates

variable {L : I → Finset (Fin p)} {R : J → Finset (Fin p)} {a : I → Nat} {b' : J → Nat}
  {D : (I → Bool) → Prop} {k : Nat}

/-- The value forced at the pin of party `c`. -/
def pinRow (R : J → Finset (Fin p)) (B : J → Nat) (c : Fin p) (j : J) : Nat := if pin R c j then B j else 0

omit [Fintype J] [DecidableEq J] in
theorem foldRow_pinRow (R : J → Finset (Fin p)) (B : J → Nat) (c : Fin p) : FoldRow R B (pinRow R B c) := by
  refine ⟨fun j => ?_, fun s t _ hd => ?_, fun s t hst => ?_⟩
  · unfold pinRow; split_ifs <;> omega
  · by_cases hs : c ∈ R s
    · right; simp [pinRow, pin, Finset.disjoint_left.mp hd hs]
    · left; simp [pinRow, pin, hs]
  · by_cases hs : c ∈ R s
    · right; simp [pinRow, pin, hst.1 hs]
    · left; simp [pinRow, pin, hs]

omit [DecidableEq J] in
theorem pinLipschitz_of_cert (C : Cert L R a b' D k) : PinLipschitz L R a b' k := by
  intro c₁ c₂
  have h := C.contracts (pin L c₁) (C.pin_mem c₁) (pin L c₂) (C.pin_mem c₂)
  rwa [funext (C.boundary c₁), funext (C.boundary c₂)] at h

omit [Fintype J] [DecidableEq J] in
/-- The pin values as one function on words. -/
theorem exists_pinMap [Fintype J] (hlip : PinLipschitz L R a b' k) :
    ∃ f : (I → Bool) → J → Nat, ∀ c, f (pin L c) = pinRow R (fun j => k * b' j) c := by
  classical
  refine ⟨fun x => if hx : ∃ c : Fin p, pin L c = x then pinRow R (fun j => k * b' j) (Classical.choose hx)
    else fun _ => 0, fun c => ?_⟩
  have hex : ∃ c', pin L c' = pin L c := ⟨c, rfl⟩
  have hsp : pin L (Classical.choose hex) = pin L c := Classical.choose_spec hex
  have h0 : l1 (pinRow R (fun j => k * b' j) (Classical.choose hex)) (pinRow R (fun j => k * b' j) c) = 0 := by
    have h := hlip (Classical.choose hex) c
    rw [hsp] at h
    have hd0 : distance a (pin L c) (pin L c) = 0 := by simp [distance]
    rw [hd0, Nat.mul_zero] at h
    exact Nat.le_zero.mp h
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  funext j
  have := (Finset.sum_eq_zero_iff.mp h0) j (Finset.mem_univ j)
  exact Nat.eq_of_dist_eq_zero this

omit [DecidableEq J] in
/-- Build a full certificate from an extension of the pin values. -/
theorem cert_of_extension {g : (I → Bool) → J → Nat}
    (hpin : ∀ c, g (pin L c) = pinRow R (fun j => k * b' j) c) (hrow : ∀ x, FoldRow R (fun j => k * b' j) (g x))
    (hcon : ∀ x y, l1 (g x) (g y) ≤ k * distance a x y) :
    Nonempty (Cert L R a b' (fun _ => True) k) :=
  ⟨{ value := g
     pin_mem := fun _ => trivial
     bound := fun x _ j => (hrow x).1 j
     boundary := fun c j => by rw [hpin c]; rfl
     contracts := fun x _ y _ => hcon x y }⟩

omit [DecidableEq J] in
theorem outSum_pinRow (c : Fin p) :
    outSum (pinRow R (fun j => k * b' j) c) = k * ∑ j : J, if pin R c j then b' j else 0 := by
  unfold outSum pinRow
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- **Pins suffice.** Crossing width at most two, with mod-2 balance or an even scale: the pairwise pin inequalities alone
give a full-cube certificate at scale `k`. -/
theorem full_cert_of_pinLipschitz (hfree : NoFreeTriple R (fun j => k * b' j))
    (hpar : Mod2Balanced L R a b' ∨ Even k) (hlip : PinLipschitz L R a b' k) :
    Nonempty (Cert L R a b' (fun _ => True) k) := by
  classical
  by_cases hB : ∃ j, 1 ≤ k * b' j
  · obtain ⟨f, hf⟩ := exists_pinMap hlip
    obtain ⟨g, hg, hrow, -, hcon⟩ := partial_extension hfree hB a k (Finset.univ.image (pin L)) f
      (e := 0) (by omega)
      (fun x hx => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        rw [hf c]; exact foldRow_pinRow _ _ _)
      (fun x hx => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        unfold certParity
        rw [hf c, outSum_pinRow, ← Nat.mul_add]
        rcases hpar with h | ⟨m, rfl⟩
        · have := h c
          have hwt : wordWt a (pin L c) = ∑ i : I, if pin L c i then a i else 0 := rfl
          rw [hwt, Nat.mul_mod, this]; simp
        · rw [← Nat.two_mul, Nat.mul_assoc]; omega)
      (fun x hx y hy => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hy
        rw [hf c, hf c']; exact hlip c c')
    exact cert_of_extension (fun c => by
      rw [hg _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩), hf c]) hrow hcon
  · push Not at hB
    refine ⟨{ value := fun _ _ => 0, pin_mem := fun _ => trivial, bound := fun _ _ _ => Nat.zero_le _,
              boundary := fun c j => ?_, contracts := fun _ _ _ _ => ?_ }⟩
    · have := hB j; split_ifs <;> omega
    · rw [l1_zero_of_self]; exact Nat.zero_le _

/-- **Pins suffice without any balance or parity** when no two outputs are free. -/
theorem full_cert_of_noFreePair (hfree : NoFreePair R (fun j => k * b' j)) (hlip : PinLipschitz L R a b' k) :
    Nonempty (Cert L R a b' (fun _ => True) k) := by
  classical
  obtain ⟨f, hf⟩ := exists_pinMap hlip
  obtain ⟨g, hg, hrow, hcon⟩ := partial_extension_of_noFreePair hfree a k (Finset.univ.image (pin L)) f
    (fun x hx => by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hf c]; exact foldRow_pinRow _ _ _)
    (fun x hx y hy => by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hy
      rw [hf c, hf c']; exact hlip c c')
  exact cert_of_extension (fun c => by
    rw [hg _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩), hf c]) hrow hcon

omit [DecidableEq J] in
/-- Restricting a full certificate to a domain with all pins. -/
theorem restrict (hD : ∀ c, D (pin L c)) (h : Nonempty (Cert L R a b' (fun _ => True) k)) :
    Nonempty (Cert L R a b' D k) := by
  obtain ⟨C⟩ := h
  exact ⟨{ value := C.value, pin_mem := hD, bound := fun x _ j => C.bound x trivial j,
           boundary := C.boundary, contracts := fun x _ y _ => C.contracts x trivial y trivial }⟩

/-- **Same-scale extension (X-A) for crossing width at most two**, from any domain that contains the pins. -/
theorem cert_iff_full (hfree : NoFreeTriple R (fun j => k * b' j)) (hpar : Mod2Balanced L R a b' ∨ Even k)
    (hD : ∀ c, D (pin L c)) :
    Nonempty (Cert L R a b' D k) ↔ Nonempty (Cert L R a b' (fun _ => True) k) :=
  ⟨fun ⟨C⟩ => full_cert_of_pinLipschitz hfree hpar (pinLipschitz_of_cert C), restrict hD⟩

/-- The same without balance for crossing width at most one. -/
theorem cert_iff_full_of_noFreePair (hfree : NoFreePair R (fun j => k * b' j)) (hD : ∀ c, D (pin L c)) :
    Nonempty (Cert L R a b' D k) ↔ Nonempty (Cert L R a b' (fun _ => True) k) :=
  ⟨fun ⟨C⟩ => full_cert_of_noFreePair hfree (pinLipschitz_of_cert C), restrict hD⟩

/-- **Values are kept.** A certificate on `D` in folded normal form with even parity is the restriction of a full one. -/
theorem normal_even_cert_extends (hfree : NoFreeTriple R (fun j => k * b' j)) (hB : ∃ j, 1 ≤ k * b' j)
    (C : Cert L R a b' D k) (hN : Normal C) (hE : FoldingNormalForm.Even C) :
    ∃ C' : Cert L R a b' (fun _ => True) k, ∀ x, D x → C'.value x = C.value x := by
  classical
  obtain ⟨g, hg, hrow, -, hcon⟩ := partial_extension hfree hB a k (Finset.univ.filter D) C.value (e := 0) (by omega)
    (fun x hx => ⟨C.bound x (Finset.mem_filter.mp hx).2, hN x (Finset.mem_filter.mp hx).2⟩)
    (fun x hx => hE x (Finset.mem_filter.mp hx).2)
    (fun x hx y hy => C.contracts x (Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).2)
  have hD : ∀ x, D x → g x = C.value x := fun x hx => hg x (by simpa using hx)
  exact ⟨{ value := g, pin_mem := fun _ => trivial, bound := fun x _ j => (hrow x).1 j,
           boundary := fun c j => by rw [hD _ (C.pin_mem c), C.boundary],
           contracts := fun x _ y _ => hcon x y }, hD⟩

omit [Fintype J] [DecidableEq J] in
/-- For pairwise different regions, no three pairwise crossing outputs means no free triple. -/
theorem noFreeTriple_of_cross (hR : Function.Injective R)
    (h : ∀ s t u, Cross R s t → Cross R t u → Cross R s u → False) (B : J → Nat) : NoFreeTriple R B :=
  fun s t u _ _ _ h1 h2 h3 => h s t u ((free_iff_cross hR).mp h1) ((free_iff_cross hR).mp h2)
    ((free_iff_cross hR).mp h3)

/-- **Main statement in terms of crossing regions.** Pairwise different output regions, no three of them pairwise
crossing, mod-2 balance and the pin inequalities at scale one: a scale-one full-cube contraction map exists. -/
theorem scale_one_of_crossing_width_two (hR : Function.Injective R)
    (h : ∀ s t u, Cross R s t → Cross R t u → Cross R s u → False)
    (hbal : Mod2Balanced L R a b') (hlip : PinLipschitz L R a b' 1) :
    Nonempty (Cert L R a b' (fun _ => True) 1) :=
  full_cert_of_pinLipschitz (noFreeTriple_of_cross hR h _) (Or.inl hbal) hlip

omit [DecidableEq J] in
/-- Two outputs never contain a free triple, so the earlier two-output theorem is a special case. -/
theorem noFreeTriple_of_card_le_two (hcard : Fintype.card J ≤ 2) (B : J → Nat) : NoFreeTriple R B := by
  classical
  intro s t u _ _ _ h1 h2 h3
  have : ({s, t, u} : Finset J).card = 3 := Finset.card_eq_three.mpr ⟨s, t, u, h1.1, h3.1, h2.1, rfl⟩
  have := Finset.card_le_univ ({s, t, u} : Finset J)
  omega

end Certificates

/-! ## Three free outputs: the extension property fails -/

section Sharp

variable {R : J → Finset (Fin p)} {B : J → Nat}

/-- The extension property for all weighted cubes: parity-compatible folded partial assignments extend. -/
def ExtensionProperty (R : J → Finset (Fin p)) (B : J → Nat) : Prop :=
  ∀ (n : Nat) (a : Fin n → Nat) (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → J → Nat),
    (∀ x ∈ S, FoldRow R B (f x)) → (∃ e, ∀ x ∈ S, certParity a 1 f x = e) →
    (∀ x ∈ S, ∀ y ∈ S, l1 (f x) (f y) ≤ distance a x y) →
    ∃ g : (Fin n → Bool) → J → Nat, (∀ x ∈ S, g x = f x) ∧ (∀ x, FoldRow R B (g x)) ∧
      ∀ x y, l1 (g x) (g y) ≤ distance a x y

open Classical in
/-- Values `e₁ e₂ e₃` on `s t u`, capacity on every output strictly containing one of them, zero elsewhere. -/
noncomputable def tri (R : J → Finset (Fin p)) (B : J → Nat) (s t u : J) (e₁ e₂ e₃ : Nat) (v : J) : Nat :=
  if v = s then e₁ else if v = t then e₂ else if v = u then e₃ else
    if R s ⊂ R v ∨ R t ⊂ R v ∨ R u ⊂ R v then B v else 0

omit [Fintype J] [DecidableEq J] in
theorem free_symm {s t : J} (h : Free R s t) : Free R t s :=
  ⟨h.1.symm, fun hd => h.2.1 hd.symm, h.2.2.2, h.2.2.1⟩

omit [Fintype J] in
theorem foldRow_tri {s t u : J} (hs : 1 ≤ B s) (ht : 1 ≤ B t) (hu : 1 ≤ B u) (h1 : Free R s t) (h2 : Free R t u)
    (h3 : Free R s u) {e₁ e₂ e₃ : Nat} (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (he₃ : e₃ ≤ 1) :
    FoldRow R B (tri R B s t u e₁ e₂ e₃) := by
  have hT : ∀ q q', (q = s ∨ q = t ∨ q = u) → (q' = s ∨ q' = t ∨ q' = u) → q ≠ q' → Free R q q' := by
    rintro q q' (rfl | rfl | rfl) (rfl | rfl | rfl) hne
    all_goals first
      | exact absurd rfl hne
      | assumption
      | exact free_symm (by assumption)
  have hself : ∀ q, (q = s ∨ q = t ∨ q = u) → ¬ Disjoint (R q) (R q) := by
    intro q hq hd
    have he : R q = ∅ := by simpa using hd
    rcases hq with rfl | rfl | rfl
    · exact h1.2.1 (by simp [he])
    · exact h2.2.1 (by simp [he])
    · exact h2.2.1 (by simp [he])
  have hsup : ∀ v, tri R B s t u e₁ e₂ e₃ v ≠ 0 → ∃ q, (q = s ∨ q = t ∨ q = u) ∧ R q ⊆ R v := by
    intro v hv
    unfold tri at hv
    split_ifs at hv with h4 h5 h6 h7
    · exact ⟨s, by simp, by rw [h4]⟩
    · exact ⟨t, by simp, by rw [h5]⟩
    · exact ⟨u, by simp, by rw [h6]⟩
    · rcases h7 with h | h | h
      · exact ⟨s, by simp, h.1⟩
      · exact ⟨t, by simp, h.1⟩
      · exact ⟨u, by simp, h.1⟩
    · exact absurd rfl hv
  refine ⟨fun v => ?_, fun v w _ hd => ?_, fun v w hvw => ?_⟩
  · unfold tri; split_ifs with h4 h5 h6
    · subst h4; omega
    · subst h5; omega
    · subst h6; omega
    · exact le_rfl
    · exact Nat.zero_le _
  · by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, hqv⟩ := hsup v hcon.1
    obtain ⟨q', hq', hqw⟩ := hsup w hcon.2
    have hdd : Disjoint (R q) (R q') := Finset.disjoint_of_subset_left hqv (Finset.disjoint_of_subset_right hqw hd)
    by_cases hqq : q = q'
    · subst hqq; exact hself q hq hdd
    · exact (hT q q' hq hq' hqq).2.1 hdd
  · by_cases hv : tri R B s t u e₁ e₂ e₃ v = 0
    · exact Or.inl hv
    right
    obtain ⟨q, hq, hqv⟩ := hsup v hv
    have hqw : R q ⊂ R w := lt_of_le_of_lt hqv hvw
    have hwT : ∀ q', (q' = s ∨ q' = t ∨ q' = u) → w ≠ q' := by
      rintro q' hq' rfl
      by_cases hqq : q = w
      · subst hqq; exact ssubset_irrefl _ hqw
      · exact (hT q w hq hq' hqq).2.2.1 hqw
    have hcond : R s ⊂ R w ∨ R t ⊂ R w ∨ R u ⊂ R w := by
      rcases hq with rfl | rfl | rfl
      · exact Or.inl hqw
      · exact Or.inr (Or.inl hqw)
      · exact Or.inr (Or.inr hqw)
    simp [tri, hwT s (by simp), hwT t (by simp), hwT u (by simp), hcond]

/-- Three coordinates bound the `ℓ₁` distance from below. -/
theorem three_le_l1 {s t u : J} (h1 : s ≠ t) (h2 : t ≠ u) (h3 : s ≠ u) (y z : J → Nat) :
    Nat.dist (y s) (z s) + Nat.dist (y t) (z t) + Nat.dist (y u) (z u) ≤ l1 y z := by
  have h := Finset.sum_le_sum_of_subset (f := fun j => Nat.dist (y j) (z j)) (Finset.subset_univ ({s, t, u} : Finset J))
  rw [Finset.sum_insert (by simp [h1, h3]), Finset.sum_insert (by simp [h2]), Finset.sum_singleton] at h
  unfold l1; omega

theorem l1_tri {s t u : J} (h1 : s ≠ t) (h2 : t ≠ u) (h3 : s ≠ u) (e₁ e₂ e₃ d₁ d₂ d₃ : Nat) :
    l1 (tri R B s t u e₁ e₂ e₃) (tri R B s t u d₁ d₂ d₃) = Nat.dist e₁ d₁ + Nat.dist e₂ d₂ + Nat.dist e₃ d₃ := by
  have h := Finset.sum_subset (Finset.subset_univ ({s, t, u} : Finset J))
    (f := fun j => Nat.dist (tri R B s t u e₁ e₂ e₃ j) (tri R B s t u d₁ d₂ d₃ j)) (fun j _ hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [tri, hj.1, hj.2.1, hj.2.2, Nat.dist_self])
  rw [Finset.sum_insert (by simp [h1, h3]), Finset.sum_insert (by simp [h2]), Finset.sum_singleton] at h
  unfold l1
  rw [← h]
  simp [tri, h1.symm, h2.symm, h3.symm]
  omega

/-- The word of `{0,1}^4` with a single one in position `i`. -/
def unitWord (i : Fin 4) : Fin 4 → Bool := fun j => decide (j = i)

/-- **Sharpness.** With three free outputs of positive capacity, four rows on the four unit words of `{0,1}^4` contract
pairwise and have equal parity, but no row fits the zero word. -/
theorem not_extensionProperty {s t u : J} (hs : 1 ≤ B s) (ht : 1 ≤ B t) (hu : 1 ≤ B u) (h1 : Free R s t)
    (h2 : Free R t u) (h3 : Free R s u) : ¬ ExtensionProperty R B := by
  intro hE
  let r : Fin 4 → J → Nat := ![tri R B s t u 0 0 0, tri R B s t u 1 1 0, tri R B s t u 1 0 1, tri R B s t u 0 1 1]
  let f : (Fin 4 → Bool) → J → Nat := fun x => if x 0 then r 0 else if x 1 then r 1 else if x 2 then r 2 else r 3
  have hf : ∀ i, f (unitWord i) = r i := by
    intro i; fin_cases i <;> simp [f, unitWord]
  have hd : ∀ i j, distance (fun _ : Fin 4 => 1 : Fin 4 → Nat) (unitWord i) (unitWord j) = if i = j then 0 else 2 := by
    decide
  have hd0 : ∀ i, distance (fun _ : Fin 4 => 1 : Fin 4 → Nat) (fun _ => false) (unitWord i) = 1 := by decide
  have hl : ∀ i j, l1 (r i) (r j) = if i = j then 0 else 2 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r, l1_tri h1.1 h2.1 h3.1, Nat.dist]
  have hr : ∀ i, FoldRow R B (r i) := by
    intro i
    fin_cases i <;> exact foldRow_tri hs ht hu h1 h2 h3 (by omega) (by omega) (by omega)
  obtain ⟨g, hg, -, hgc⟩ := hE 4 (fun _ => 1) (Finset.univ.image unitWord) f
    (fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; rw [hf]; exact hr i)
    ⟨certParity (fun _ => 1) 1 f (unitWord 0), fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have h := l1_add_kdist_mod_two (fun _ : Fin 4 => 1) 1 f (unitWord i) (unitWord 0)
      rw [hf, hf, hl, hd] at h
      have h5 : certParity (fun _ : Fin 4 => 1) 1 f (unitWord i) < 2 := Nat.mod_lt _ (by omega)
      have h6 : certParity (fun _ : Fin 4 => 1) 1 f (unitWord 0) < 2 := Nat.mod_lt _ (by omega)
      split_ifs at h <;> omega⟩
    (fun x hx y hy => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      rw [hf, hf, hl, hd])
  have hz : ∀ i, l1 (g fun _ => false) (r i) ≤ 1 := by
    intro i
    have h := hgc (fun _ => false) (unitWord i)
    rwa [hg _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hf, hd0] at h
  have hc : ∀ i, Nat.dist (g (fun _ => false) s) (r i s) + Nat.dist (g (fun _ => false) t) (r i t) +
      Nat.dist (g (fun _ => false) u) (r i u) ≤ 1 := fun i => (three_le_l1 h1.1 h2.1 h3.1 _ _).trans (hz i)
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
  simp [r, tri, h1.1.symm, h2.1.symm, h3.1.symm, Nat.dist] at c0 c1 c2 c3
  omega

/-- **Exact boundary.** Parity-compatible folded partial assignments extend on every weighted cube exactly when no three
outputs of positive capacity are pairwise free. -/
theorem extension_iff_noFreeTriple : ExtensionProperty R B ↔ NoFreeTriple R B := by
  constructor
  · intro hE s t u hs ht hu h1 h2 h3
    exact not_extensionProperty hs ht hu h1 h2 h3 hE
  · intro hfree n a S f hrow ⟨e, hpar⟩ hcon
    by_cases hB : ∃ j, 1 ≤ B j
    · by_cases hS : S.Nonempty
      · obtain ⟨x0, hx0⟩ := hS
        have he : e < 2 := by rw [← hpar x0 hx0]; exact Nat.mod_lt _ (by omega)
        obtain ⟨g, h1, h2, -, h3⟩ := partial_extension hfree hB a 1 S f he hrow hpar
          (fun x hx y hy => by rw [Nat.one_mul]; exact hcon x hx y hy)
        exact ⟨g, h1, h2, fun x y => by have := h3 x y; rwa [Nat.one_mul] at this⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨fun _ _ => 0, by simp, fun _ => foldRow_zero, fun _ _ => by rw [l1_zero_of_self]; exact Nat.zero_le _⟩
    · push Not at hB
      refine ⟨fun _ _ => 0, fun x hx => ?_, fun _ => foldRow_zero,
        fun _ _ => by rw [l1_zero_of_self]; exact Nat.zero_le _⟩
      funext j
      have h1 := (hrow x hx).1 j
      have h2 := hB j
      show 0 = f x j
      omega

end Sharp

end Emergence.CrossingWidth
