module

public import Emergence.Reconstruction.EI065Cert
public import Emergence.Reconstruction.Q4b.Checker
import Mathlib.Tactic.Linarith

/-!
# Bridge from `Q4b.Realizes` to `EI065Cert.RealizesBip`

Connects the Phase XV upgraded `EI065Cert` checker (over `ℝ`, with fixed-`n` ICNF `icnf_exists`
and subset-subsumption `.symm`) directly to the native `Q4b.Realizes k S w` predicate used across
all `Q4b` uniqueness and non-uniqueness files (`Ray2`..`Ray19`, `NonUnique`).
-/

@[expose] public section

namespace Emergence.Reconstruction.Q4b.EI065Bridge

open Finset

/-- Convert a subset of `{0..4}` (as a `List ℕ`) into its 6-bit terminal mask. -/
def splitMask (X : List ℕ) : ℕ :=
  X.foldl (fun acc c => acc ||| (1 <<< c)) 0

/-- Map a nonempty party bitmask `Z ∈ 1..31` to its index `0..30` in `Q4b.splits`. -/
def splitIdx (Z : ℕ) : ℕ :=
  ((List.range 31).find? (fun i => splitMask (Q4b.splits.getD i []) == Z)).getD 0

/-- Full 64-entry symmetric `ℤ` table matching `Q4b`'s 31-entry vector `S`. -/
def rT_of_S (S : List ℕ) : List ℤ :=
  (List.range 64).map fun Z =>
    if Z = 0 ∨ Z = 63 then 0
    else if Z < 32 then (S.getD (splitIdx Z) 0 : ℤ)
    else (S.getD (splitIdx (Z ^^^ 63)) 0 : ℤ)

/-- Symmetrized edge weight from `Q4b`'s upper-triangular weighting `w` (`u < v`). -/
def symWeight (w : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  if x < y then w x y else if y < x then w y x else 0

lemma splitIdx_spec_lt : ∀ Z < 32, 0 < Z →
    splitIdx Z < 31 ∧ splitMask (Q4b.splits.getD (splitIdx Z) []) = Z := by
  decide

lemma splitIdx_spec (Z : ℕ) (h0 : 0 < Z) (h32 : Z < 32) :
    splitIdx Z < 31 ∧ splitMask (Q4b.splits.getD (splitIdx Z) []) = Z :=
  splitIdx_spec_lt Z h32 h0

lemma testBit_splitMask_iff : ∀ i < 31, ∀ c < 6,
    (splitMask (Q4b.splits.getD i [])).testBit c = decide (c ∈ Q4b.splits.getD i []) := by
  decide

lemma tableOK_rT_of_S (S : List ℕ) : EI065Cert.TableOK (rT_of_S S) := by
  have hget : ∀ Z < 64, (rT_of_S S).getD Z 0 =
      if Z = 0 ∨ Z = 63 then 0
      else if Z < 32 then (S.getD (splitIdx Z) 0 : ℤ)
      else (S.getD (splitIdx (Z ^^^ 63)) 0 : ℤ) := by
    intro Z hZ
    simp [rT_of_S, List.getD_eq_getElem?_getD, hZ]
  refine ⟨?_, ?_, ?_⟩
  · rw [hget 0 (by omega)]; simp
  · rw [hget 63 (by omega)]; simp
  · intro Z hZ
    have hZ' : Z ^^^ 63 < 64 := by
      have := Nat.xor_lt_two_pow (n := 6) (by simpa using hZ) (by norm_num : (63 : ℕ) < 2 ^ 6)
      simpa using this
    rw [hget _ hZ', hget _ hZ]
    have hxx : Z ^^^ 63 ^^^ 63 = Z := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    by_cases h0 : Z = 0
    · subst h0; simp
    · by_cases h63 : Z = 63
      · subst h63; simp
      · by_cases hlo : Z < 32
        · have hne0 : Z ^^^ 63 ≠ 0 := by intro h; apply h63; rw [← hxx, h]; decide
          have hne63 : Z ^^^ 63 ≠ 63 := by intro h; apply h0; rw [← hxx, h]; decide
          have hhi : ¬ (Z ^^^ 63 < 32) := by
            have hfact : ∀ x < 32, 0 < x → ¬ (x ^^^ 63 < 32) := by decide
            exact hfact Z hlo (by omega)
          simp [h0, h63, hlo, hne0, hne63, hhi, hxx]
        · have hne0 : Z ^^^ 63 ≠ 0 := by intro h; apply h63; rw [← hxx, h]; decide
          have hne63 : Z ^^^ 63 ≠ 63 := by intro h; apply h0; rw [← hxx, h]; decide
          have hlo' : Z ^^^ 63 < 32 := (EI065Cert.xor63_facts Z hZ (by omega) h63).2
          simp [h0, h63, hlo, hne0, hne63, hlo']

lemma sum_range_eq_list_sum {m : ℕ} (f : ℕ → ℝ) :
    ∑ x ∈ range m, f x = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]

lemma sum_filter_lt_eq_list_sum (m x : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ (range m).filter (x < ·), f y = (((List.range m).filter (x < ·)).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.filter_append,
        List.map_append, List.sum_append]
    by_cases hxm : x < m
    · have hnot : m ∉ (range m).filter (x < ·) := by simp
      simp [hxm, Finset.sum_insert hnot, ih, add_comm]
    · simp [hxm, ih]

lemma list_sum_flatMap {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma sum_pairs_eq_double_sum (k : ℕ) (f : ℕ × ℕ → ℝ) :
    ((Q4b.pairs k).map f).sum =
      ∑ x ∈ range (6 + k), ∑ y ∈ (range (6 + k)).filter (x < ·), f (x, y) := by
  unfold Q4b.pairs
  rw [List.map_flatMap, list_sum_flatMap, sum_range_eq_list_sum]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [List.map_map, sum_filter_lt_eq_list_sum]
  rfl

lemma symWeight_nonneg {k : ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ p ∈ Q4b.pairs k, 0 ≤ w p.1 p.2)
    (x y : ℕ) (hx : x < 6 + k) (hy : y < 6 + k) : 0 ≤ symWeight w x y := by
  have hmem : ∀ a b, a < b → b < 6 + k → (a, b) ∈ Q4b.pairs k := by
    intro a b hab hb
    simp [Q4b.pairs, List.mem_flatMap, List.mem_range, hab, hb, show a < 6 + k by omega]
  unfold symWeight
  split_ifs with h1 h2
  · exact hw (x, y) (hmem x y h1 hy)
  · exact hw (y, x) (hmem y x h2 hx)
  · exact le_rfl

/-- Clamped symmetric weight (0 outside `0 .. 5+k`) so `nonneg` holds globally on `ℕ × ℕ`. -/
def symWeightN (k : ℕ) (w : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  if x < 6 + k ∧ y < 6 + k then symWeight w x y else 0

lemma symWeightN_nonneg {k : ℕ} {w : ℕ → ℕ → ℝ} (hw : ∀ p ∈ Q4b.pairs k, 0 ≤ w p.1 p.2) :
    ∀ x y, 0 ≤ symWeightN k w x y := by
  intro x y
  unfold symWeightN
  split_ifs with h
  · exact symWeight_nonneg hw x y h.1 h.2
  · exact le_rfl

lemma symWeightN_symm (k : ℕ) (w : ℕ → ℕ → ℝ) : ∀ x y, symWeightN k w x y = symWeightN k w y x := by
  intro x y
  unfold symWeightN symWeight
  by_cases h1 : x < 6 + k ∧ y < 6 + k
  · have h2 : y < 6 + k ∧ x < 6 + k := ⟨h1.2, h1.1⟩
    simp only [h1.1, h1.2, and_self, ↓reduceIte]
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp
    · simp [hgt, not_lt.mpr hgt.le]
  · have h2 : ¬ (y < 6 + k ∧ x < 6 + k) := fun ⟨hy, hx⟩ => h1 ⟨hx, hy⟩
    simp [h1, h2]

/-- Exact equality between `EI065Cert.cut` on `symWeightN k w` and `Q4b.cut` on `w`. -/
theorem cut_symWeightN_eq {k : ℕ} (w : ℕ → ℕ → ℝ) {i B U : ℕ}
    (hU : ∀ u < 6 + k, U.testBit u = Q4b.side (Q4b.splits.getD i []) B u) :
    EI065Cert.cut (6 + k) (symWeightN k w) U = Q4b.cut k (Q4b.splits.getD i []) B w := by
  unfold EI065Cert.cut Q4b.cut
  rw [sum_pairs_eq_double_sum]
  -- Split the double sum over range (6+k) × range (6+k) into x < y and y < x (x = y gives 0)
  have hsplit : ∀ x ∈ range (6 + k),
      (∑ y ∈ range (6 + k), if EI065Cert.ind U x y then symWeightN k w x y else 0) =
      (∑ y ∈ (range (6 + k)).filter (x < ·), if EI065Cert.ind U x y then w x y else 0) +
      (∑ y ∈ (range (6 + k)).filter (· < x), if EI065Cert.ind U x y then w y x else 0) := by
    intro x hx
    rw [mem_range] at hx
    have hdisj : Disjoint ((range (6 + k)).filter (x < ·)) ((range (6 + k)).filter (· < x)) := by
      rw [Finset.disjoint_filter]; intro y _ h1 h2; omega
    have hsub : (range (6 + k)).filter (x < ·) ∪ (range (6 + k)).filter (· < x) =
        (range (6 + k)).erase x := by
      ext y; simp only [mem_union, mem_filter, mem_range, mem_erase]; omega
    have hx_zero : (if EI065Cert.ind U x x then symWeightN k w x x else 0) = 0 := by
      simp [EI065Cert.ind_diag]
    rw [← Finset.add_sum_erase _ _ (mem_range.2 hx), hx_zero, zero_add, ← hsub,
        Finset.sum_union hdisj]
    congr 1
    · refine sum_congr rfl fun y hy => ?_
      rw [mem_filter, mem_range] at hy
      simp [symWeightN, symWeight, hx, hy.1, hy.2]
    · refine sum_congr rfl fun y hy => ?_
      rw [mem_filter, mem_range] at hy
      simp [symWeightN, symWeight, hx, hy.1, hy.2, not_lt.mpr hy.2.le]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  -- Swap sums in the second term: ∑ x ∑_{y < x} f(y, x) = ∑ y ∑_{y < x} f(y, x)
  have hswap :
      (∑ x ∈ range (6 + k), ∑ y ∈ (range (6 + k)).filter (· < x),
        if EI065Cert.ind U x y then w y x else 0) =
      (∑ y ∈ range (6 + k), ∑ x ∈ (range (6 + k)).filter (y < ·),
        if EI065Cert.ind U x y then w y x else 0) := by
    have h1 : ∀ x ∈ range (6 + k),
        (∑ y ∈ (range (6 + k)).filter (· < x), if EI065Cert.ind U x y then w y x else 0) =
        ∑ y ∈ range (6 + k), if y < x then (if EI065Cert.ind U x y then w y x else 0) else 0 := by
      intro x _; rw [Finset.sum_filter]
    have h2 : ∀ y ∈ range (6 + k),
        (∑ x ∈ (range (6 + k)).filter (y < ·), if EI065Cert.ind U x y then w y x else 0) =
        ∑ x ∈ range (6 + k), if y < x then (if EI065Cert.ind U x y then w y x else 0) else 0 := by
      intro y _; rw [Finset.sum_filter]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun y hy => (h2 y hy).symm
  rw [hswap, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_range] at hx
  rw [mem_filter, mem_range] at hy
  simp only [EI065Cert.ind, Q4b.crosses, hU x hx, hU y hy.1]
  have hbool : ∀ a b : Bool,
      ((if (a && !b) = true then w x y else 0) + (if (b && !a) = true then w x y else 0)) =
        (if (a != b) = true then w x y else 0) := by
    intro a b; cases a <;> cases b <;> simp
  exact hbool _ _

/-- Every `Q4b.Realizes k S w` induces an `EI065Cert.RealizesBip (6 + k) (rr (rT_of_S S)) (symWeightN k w)`. -/
theorem q4b_realizes_to_ei065 {k : ℕ} {S : List ℕ} {w : ℕ → ℕ → ℝ} (hw : Q4b.Realizes k S w) :
    EI065Cert.RealizesBip (6 + k) (EI065Cert.rr (rT_of_S S)) (symWeightN k w) := by
  have hrr : ∀ X, 0 < X → X < 32 →
      EI065Cert.rr (rT_of_S S) X = ((S.getD (splitIdx X) 0 : ℕ) : ℝ) := by
    intro X hX0 hX32
    simp [EI065Cert.rr, rT_of_S, List.getD_eq_getElem?_getD,
      show X < 64 by omega, show X ≠ 0 by omega, show X ≠ 63 by omega, hX32]
  refine ⟨symWeightN_nonneg hw.1, symWeightN_symm k w, ?_, ?_⟩
  · intro X hX0 hX32 U hU_col
    obtain ⟨hi, hmask⟩ := splitIdx_spec X hX0 hX32
    let B := (U % 2 ^ (6 + k)) >>> 6
    have hB : B < 2 ^ k := by
      dsimp only [B]
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      calc U % 2 ^ (6 + k) < 2 ^ (6 + k) := Nat.mod_lt _ (by positivity)
        _ = 2 ^ 6 * 2 ^ k := by rw [pow_add]
    have hU_side : ∀ u < 6 + k, U.testBit u = Q4b.side (Q4b.splits.getD (splitIdx X) []) B u := by
      intro u hu
      unfold Q4b.side
      by_cases hu6 : u < 6
      · simp only [hu6, ↓reduceIte]
        rw [← testBit_splitMask_iff (splitIdx X) hi u hu6, hmask, ← hU_col, EI065Cert.testBit_col]
        simp [hu6]
      · simp only [hu6, ↓reduceIte, B, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
        have hadd : 6 + (u - 6) = u := by omega
        simp [hadd, hu]
    rw [hrr X hX0 hX32, cut_symWeightN_eq w hU_side]
    exact (hw.2 (splitIdx X) hi).1 B hB
  · intro X hX0 hX32
    obtain ⟨hi, hmask⟩ := splitIdx_spec X hX0 hX32
    obtain ⟨B, hB, hBcut⟩ := (hw.2 (splitIdx X) hi).2
    let U := X ||| (B <<< 6)
    have hU_col : EI065Cert.col U = X := by
      apply Nat.eq_of_testBit_eq; intro c
      rw [EI065Cert.testBit_col]
      by_cases hc : c < 6
      · simp [U, hc, Nat.testBit_or, Nat.testBit_shiftLeft]
      · have hXc : X.testBit c = false := by
          apply Nat.testBit_eq_false_of_lt
          calc X < 32 := hX32
            _ = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [hc, hXc]
    have hU_side : ∀ u < 6 + k, U.testBit u = Q4b.side (Q4b.splits.getD (splitIdx X) []) B u := by
      intro u hu
      unfold Q4b.side
      by_cases hu6 : u < 6
      · simp only [hu6, ↓reduceIte]
        rw [← testBit_splitMask_iff (splitIdx X) hi u hu6, hmask]
        simp [U, Nat.testBit_or, Nat.testBit_shiftLeft, hu6]
      · have hXu : X.testBit u = false := by
          apply Nat.testBit_eq_false_of_lt
          calc X < 32 := hX32
            _ = 2 ^ 5 := by norm_num
            _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [U, hu6, Nat.testBit_or, Nat.testBit_shiftLeft, hXu, show 6 ≤ u by omega]
    refine ⟨U, hU_col, ?_⟩
    rw [hrr X hX0 hX32, cut_symWeightN_eq w hU_side, hBcut]

/-- **Main Bridge Theorem:** Any ICNF certificate accepted by `EI065Cert.acceptICNF k (rT_of_S S) L`
rules out every `Q4b.Realizes k S w` over `ℝ`. -/
theorem q4b_no_realization_of_acceptICNF {k : ℕ} {S : List ℕ} (L : List EI065Cert.Node)
    (h : EI065Cert.acceptICNF k (rT_of_S S) L = true) :
    ¬ ∃ w, Q4b.Realizes k S w := by
  rintro ⟨w, hw⟩
  have hbip := q4b_realizes_to_ei065 hw
  have h1 : EI065Cert.RealizesBip (6 + k) (fun Z => (1 : ℝ) * EI065Cert.rr (rT_of_S S) Z)
      (symWeightN k w) := by
    simpa only [one_mul] using hbip
  exact EI065Cert.no_realization_icnf_of_accept (tableOK_rT_of_S S) L h 1 (by norm_num) _ h1

/-- **Zero-weight isolated-vertex padding (`Q4b.Realizes` monotonicity in `k`):**
Any realization with `k₁ ≤ k₂` interior vertices pads to a realization with `k₂` interior vertices
by assigning weight `0` to all edges touching the extra `k₂ - k₁` vertices. -/
theorem q4b_realizes_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {S : List ℕ} {w : ℕ → ℕ → ℝ}
    (hw : Q4b.Realizes k₁ S w) :
    Q4b.Realizes k₂ S (fun u v => if u < 6 + k₁ ∧ v < 6 + k₁ then w u v else 0) := by
  let w' : ℕ → ℕ → ℝ := fun u v => if u < 6 + k₁ ∧ v < 6 + k₁ then w u v else 0
  have hside : ∀ (X : List ℕ) (B u : ℕ), u < 6 + k₁ →
      Q4b.side X B u = Q4b.side X (B % 2 ^ k₁) u := by
    intro X B u hu
    unfold Q4b.side
    by_cases hu6 : u < 6
    · simp [hu6]
    · simp [hu6, Nat.testBit_mod_two_pow, show u - 6 < k₁ by omega]
  have hcut : ∀ (X : List ℕ) (B : ℕ), Q4b.cut k₂ X B w' = Q4b.cut k₁ X (B % 2 ^ k₁) w := by
    intro X B
    unfold Q4b.cut
    rw [sum_pairs_eq_double_sum k₂, sum_pairs_eq_double_sum k₁]
    have hsubx : range (6 + k₁) ⊆ range (6 + k₂) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsubx]
    · refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      have hsuby : (range (6 + k₁)).filter (x < ·) ⊆ (range (6 + k₂)).filter (x < ·) :=
        Finset.filter_subset_filter _ hsubx
      rw [← Finset.sum_subset hsuby]
      · refine sum_congr rfl fun y hy => ?_
        rw [mem_filter, mem_range] at hy
        simp only [w', hx, hy.1, and_self, ↓reduceIte, Q4b.crosses, hside X B x hx, hside X B y hy.1]
        rfl
      · intro y hy hnot
        rw [mem_filter, mem_range] at hy hnot
        have hge : ¬ y < 6 + k₁ := fun hlt => hnot ⟨hlt, hy.2⟩
        simp [w', hge]
    · intro x hx hnot
      rw [mem_range] at hx hnot
      refine sum_eq_zero fun y _ => ?_
      simp [w', hnot]
  refine ⟨?_, ?_⟩
  · intro p hp
    dsimp only [w']
    split_ifs with hlt
    · have hp1 : p ∈ Q4b.pairs k₁ := by
        simp only [Q4b.pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
          decide_eq_true_eq] at hp ⊢
        obtain ⟨u, _, v, ⟨_, huv⟩, rfl⟩ := hp
        exact ⟨u, hlt.1, v, ⟨hlt.2, huv⟩, rfl⟩
      exact hw.1 p hp1
    · exact le_rfl
  · intro i hi
    refine ⟨fun B _ => ?_, ?_⟩
    · rw [hcut]
      exact (hw.2 i hi).1 (B % 2 ^ k₁) (Nat.mod_lt _ (by positivity))
    · obtain ⟨B, hB, hBeq⟩ := (hw.2 i hi).2
      have hB2 : B < 2 ^ k₂ := lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) hle)
      refine ⟨B, hB2, ?_⟩
      rw [hcut, Nat.mod_eq_of_lt hB, hBeq]

/-- **All-`k' ≤ k` Lower Bound:** Any ICNF certificate accepted by `EI065Cert.acceptICNF k (rT_of_S S) L`
rules out every `Q4b.Realizes k' S w` over `ℝ` for **all** `k' ≤ k` (zero-weight padding discharged
inside Lean 4). -/
theorem q4b_no_realization_le_of_acceptICNF {k : ℕ} {S : List ℕ} (L : List EI065Cert.Node)
    (h : EI065Cert.acceptICNF k (rT_of_S S) L = true) :
    ∀ k' ≤ k, ¬ ∃ w, Q4b.Realizes k' S w := by
  intro k' hle ⟨w, hw⟩
  exact q4b_no_realization_of_acceptICNF L h ⟨_, q4b_realizes_mono hle hw⟩

end Emergence.Reconstruction.Q4b.EI065Bridge
