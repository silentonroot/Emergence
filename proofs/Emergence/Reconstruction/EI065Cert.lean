module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Emergence.Reconstruction.EI065Cert

/-!
# EI-065: Kernel-checkable flat-DAG obstruction certificate checker over `ℝ`

Ported from EI (`EI-P-026`, Verifier 16 PASS) into Project Emergence with Phase XIV & XV upgrades:
1. **Lifted `ℚ → ℝ` (Phase XIV):** `Realizes`, `RealizesBip`, `cut`, and `no_realization_of_accept`
   quantify over arbitrary nonnegative symmetric **real** edge weights `w : ℕ → ℕ → ℝ` and arbitrary
   positive **real** scale `t : ℝ` (`0 < t`), while keeping the executable checker purely computable
   over `ℕ`/`ℤ`.
2. **`O(N)` `Array` accumulator (Phase XIV) & halved `leafOK` inner loop (Phase XV):** Checks only
   unordered pairs `y < x` (`coefL L x x = 0`, `coefZ ze x x = 0`), halving leaf reduction cost.
3. **Fixed-`n` ICNF (Phase XV, Theorem EI-063.1, `icnf_exists` / `acceptICNF`):** Proves inside Lean
   that every realization on `n ≥ 6` vertices admits a realization on the **same** `n` vertices
   where all six singleton cuts `icnfRoot = [1, 2, 4, 8, 16, 32]` are simultaneously tight.
4. **Subset-subsumption `.symm` rule (Phase XV, Theorem EI-055.1, `realizes_pullback_perm`):**
   Checks terminal automorphism `pT ∈ Aut(rT)`, interior permutation `pI ∈ S_k`, and subset
   subsumption up to complement (`T'.all (u => T.contains (permMask u) || T.contains (cmp (permMask u)))`).

**Explicit Trusted-Base Boundaries (documented, not overstated):**
- `no_realization` / `no_realization_icnf` rule out all realizations on `6 + k` vertices (`0..5`
  terminals, `6..5+k` interior). Padding `< k` interior vertices to `k` via weight-0 vertices
  and bridging to `Q4b.Realizes` are handled externally (`Q4b.EI065Bridge` discharges the
  `Q4b.Realizes → RealizesBip` bridge directly in Lean).
- `TableOK rT` (symmetry and zero empty/full cuts) is an explicit hypothesis of the main theorems.
-/

open Finset

/-! ## 1. Specification (over `ℝ`) -/

/-- `x ∈ U` and `y ∉ U`. -/
def ind (U x y : ℕ) : Bool := U.testBit x && !U.testBit y

/-- Weight of the ordered pairs leaving `U` (vertices `0 .. n-1`). -/
def cut (n : ℕ) (w : ℕ → ℕ → ℝ) (U : ℕ) : ℝ :=
  ∑ x ∈ range n, ∑ y ∈ range n, if ind U x y then w x y else 0

/-- Colours (terminals `0..5`) of a vertex set. -/
def col (U : ℕ) : ℕ := U % 64

/-- Complement within `0 .. n-1`. -/
def cmp (n U : ℕ) : ℕ := U ^^^ (2 ^ n - 1)

/-- Realization of `r` on all 64 colour sets (internal form, over `ℝ`). -/
structure Realizes (n : ℕ) (r : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  lower : ∀ U, r (col U) ≤ cut n w U
  attained : ∀ Z, Z < 64 → ∃ U, col U = Z ∧ cut n w U = r Z

/-- Realization of `r` on the 31 bipartitions `0 < X < 32` (the problem statement, over `ℝ`). -/
structure RealizesBip (n : ℕ) (r : ℕ → ℝ) (w : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ w x y
  symm : ∀ x y, w x y = w y x
  lower : ∀ X, 0 < X → X < 32 → ∀ U, col U = X → r X ≤ cut n w U
  attained : ∀ X, 0 < X → X < 32 → ∃ U, col U = X ∧ cut n w U = r X

def Tight (n : ℕ) (r : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (T : List ℕ) : Prop :=
  ∀ U ∈ T, cut n w U = r (col U)

/-- No realization makes every set of `T` tight. -/
def Obs (n : ℕ) (r : ℕ → ℝ) (T : List ℕ) : Prop :=
  ∀ w, Realizes n r w → ¬ Tight n r w T

/-- The target as an integer table over colour masks `0..63`, coerced to `ℝ`. -/
def rr (rT : List ℤ) (Z : ℕ) : ℝ := (rT.getD Z 0 : ℝ)

/-! ## 2. Cut lemmas -/

lemma ind_submod (a b c d : Bool) (v : ℝ) (hv : 0 ≤ v) :
    ((if (a || b) && !(c || d) then v else 0) + (if (a && b) && !(c && d) then v else 0) : ℝ) ≤
      (if a && !c then v else 0) + (if b && !d then v else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [hv]

theorem cut_submod (n : ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y) (U V : ℕ) :
    cut n w (U ||| V) + cut n w (U &&& V) ≤ cut n w U + cut n w V := by
  unfold cut
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have := ind_submod (U.testBit x) (V.testBit x) (U.testBit y) (V.testBit y) (w x y) (hw x y)
  simp only [ind, Nat.testBit_or, Nat.testBit_and]
  exact this

lemma cut_nonneg (n : ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y) (U : ℕ) : 0 ≤ cut n w U := by
  unfold cut
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> simp [hw]

lemma testBit_cmp {n U x : ℕ} (hx : x < n) : (cmp n U).testBit x = !U.testBit x := by
  simp [cmp, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hx]

theorem cut_cmp (n : ℕ) (w : ℕ → ℕ → ℝ) (hs : ∀ x y, w x y = w y x) (U : ℕ) :
    cut n w (cmp n U) = cut n w U := by
  unfold cut
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [mem_range] at hx hy
  simp only [ind, testBit_cmp hx, testBit_cmp hy]
  by_cases h1 : U.testBit x = true <;> by_cases h2 : U.testBit y = true <;> simp [h1, h2, hs x y]

/-- `cut` only sees bits below `n`. -/
theorem cut_mod (n : ℕ) (w : ℕ → ℕ → ℝ) (U : ℕ) : cut n w (U % 2 ^ n) = cut n w U := by
  unfold cut
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [mem_range] at hx hy
  simp [ind, Nat.testBit_mod_two_pow, hx, hy]

/-! ## 3. Colour lemmas -/

lemma col_lt (U : ℕ) : col U < 64 := Nat.mod_lt _ (by norm_num)

lemma testBit_col (U i : ℕ) : (col U).testBit i = (decide (i < 6) && U.testBit i) := by
  rw [col, show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow]

lemma col_or (U V : ℕ) : col (U ||| V) = col U ||| col V := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_col, Nat.testBit_or]
  cases decide (i < 6) <;> simp

lemma col_and (U V : ℕ) : col (U &&& V) = col U &&& col V := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [testBit_col, Nat.testBit_and]
  cases decide (i < 6) <;> cases U.testBit i <;> simp

lemma testBit_63 (i : ℕ) : (63 : ℕ).testBit i = decide (i < 6) := by
  rw [show (63 : ℕ) = 2 ^ 6 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

lemma col_cmp {n : ℕ} (hn : 6 ≤ n) (U : ℕ) : col (cmp n U) = col U ^^^ 63 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_col, Nat.testBit_xor, testBit_col, testBit_63]
  by_cases hi : i < 6
  · have : i < n := by omega
    simp [hi, testBit_cmp this]
  · simp [hi]

lemma col_mod {n : ℕ} (hn : 6 ≤ n) (U : ℕ) : col (U % 2 ^ n) = col U := by
  unfold col
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)

/-! ## 4. Consequences of a realization -/

theorem r_cmp {n : ℕ} {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (hn : 6 ≤ n) (h : Realizes n r w) {Z : ℕ} (hZ : Z < 64) :
    r (Z ^^^ 63) = r Z := by
  have hZ' : Z ^^^ 63 < 64 := by
    have := Nat.xor_lt_two_pow (n := 6) (by simpa using hZ) (by norm_num : (63 : ℕ) < 2 ^ 6)
    simpa using this
  obtain ⟨U, hU, cU⟩ := h.attained Z hZ
  obtain ⟨V, hV, cV⟩ := h.attained _ hZ'
  have a1 := h.lower (cmp n U)
  have a2 := h.lower (cmp n V)
  rw [col_cmp hn, hU, cut_cmp n w h.symm, cU] at a1
  rw [col_cmp hn, hV, cut_cmp n w h.symm, cV, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at a2
  linarith

/-- Lemma EI-059.1 on bitmasks (over `ℝ`). -/
theorem closure_step {n : ℕ} {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (h : Realizes n r w) {U V : ℕ}
    (hU : cut n w U = r (col U)) (hV : cut n w V = r (col V))
    (hsat : r (col U) + r (col V) = r (col U ||| col V) + r (col U &&& col V)) :
    cut n w (U ||| V) = r (col (U ||| V)) ∧ cut n w (U &&& V) = r (col (U &&& V)) := by
  have m1 := h.lower (U ||| V); have m2 := h.lower (U &&& V)
  rw [col_or] at m1 ⊢; rw [col_and] at m2 ⊢
  have sm := cut_submod n w h.nonneg U V
  constructor <;> linarith

lemma pt_sa (a b c d : Bool) (v e : ℝ) (hv : 0 ≤ v)
    (he : e = 0 ∨ (e = v ∧ a = true ∧ b = false ∧ c = false ∧ d = true) ∨
      (e = v ∧ a = false ∧ b = true ∧ c = true ∧ d = false)) :
    ((if (a || b) && !(c || d) then v else 0) + (if (a && b) && !(c && d) then v else 0) + e : ℝ) ≤
      (if a && !c then v else 0) + (if b && !d then v else 0) := by
  rcases he with he | ⟨he, rfl, rfl, rfl, rfl⟩ | ⟨he, rfl, rfl, rfl, rfl⟩
  · subst he; simpa using ind_submod a b c d v hv
  · simp [he]
  · simp [he]

lemma sum_pair (n : ℕ) (w : ℕ → ℕ → ℝ) {c d : ℕ} (hc : c < n) (hd : d < n) :
    ∑ x ∈ range n, ∑ y ∈ range n, (if x = c ∧ y = d then w x y else 0) = w c d := by
  simp only [ite_and]
  rw [sum_eq_single c]
  · rw [sum_eq_single d]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (mem_range.2 hd) h
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (mem_range.2 hc) h

/-- Lemma EI-059.2 on bitmasks (graph-level over `ℝ`): `I_r(c:d) = 0` forces terminal edge `cd` to have weight 0. -/
theorem sa_zero {n : ℕ} {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (hn : 6 ≤ n) (h : Realizes n r w) {c d : ℕ}
    (hc : c < 6) (hd : d < 6) (hcd : c ≠ d) (hI : r (2 ^ c) + r (2 ^ d) = r (2 ^ c ||| 2 ^ d)) :
    w c d = 0 := by
  have hc64 : 2 ^ c < 64 := by
    calc 2 ^ c < 2 ^ 6 := Nat.pow_lt_pow_right (by norm_num) hc
      _ = 64 := by norm_num
  have hd64 : 2 ^ d < 64 := by
    calc 2 ^ d < 2 ^ 6 := Nat.pow_lt_pow_right (by norm_num) hd
      _ = 64 := by norm_num
  obtain ⟨A, hA, cA⟩ := h.attained _ hc64
  obtain ⟨B, hB, cB⟩ := h.attained _ hd64
  have bit : ∀ (X e i : ℕ), col X = 2 ^ e → i < 6 → X.testBit i = decide (i = e) := by
    intro X e i hX hi
    have := testBit_col X i
    rw [hX, Nat.testBit_two_pow] at this
    simp only [hi, decide_true, Bool.true_and] at this
    rw [← this]; exact Bool.decide_congr (Iff.intro (fun h => h.symm) (fun h => h.symm))
  have Ac := bit A c c hA hc; have Ad := bit A c d hA hd
  have Bc := bit B d c hB hc; have Bd := bit B d d hB hd
  simp only [decide_true] at Ac Bd
  simp only [show (d = c) = False from propext ⟨fun e => hcd e.symm, False.elim⟩, decide_false] at Ad
  simp only [show (c = d) = False from propext ⟨fun e => hcd e, False.elim⟩, decide_false] at Bc
  have key : cut n w (A ||| B) + cut n w (A &&& B) +
      (∑ x ∈ range n, ∑ y ∈ range n, (if x = c ∧ y = d then w x y else 0)) +
      (∑ x ∈ range n, ∑ y ∈ range n, (if x = d ∧ y = c then w x y else 0)) ≤ cut n w A + cut n w B := by
    unfold cut
    simp only [← sum_add_distrib]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have := pt_sa (A.testBit x) (B.testBit x) (A.testBit y) (B.testBit y) (w x y)
      ((if x = c ∧ y = d then w x y else 0) + (if x = d ∧ y = c then w x y else 0)) (h.nonneg x y) ?_
    · simp only [ind, Nat.testBit_or, Nat.testBit_and, add_assoc] at this ⊢
      exact this
    · by_cases h1 : x = c ∧ y = d
      · obtain ⟨rfl, rfl⟩ := h1
        right; left
        refine ⟨by simp [hcd, Ne.symm hcd], Ac, Bc, Ad, Bd⟩
      · by_cases h2 : x = d ∧ y = c
        · obtain ⟨rfl, rfl⟩ := h2
          right; right
          refine ⟨by simp [hcd, Ne.symm hcd], Ad, Bd, Ac, Bc⟩
        · left; simp [h1, h2]
  have hcn : c < n := by omega
  have hdn : d < n := by omega
  rw [sum_pair n w hcn hdn, sum_pair n w hdn hcn, ← h.symm c d] at key
  have m1 := h.lower (A ||| B)
  rw [col_or, hA, hB] at m1
  have m2 := cut_nonneg n w h.nonneg (A &&& B)
  have := h.nonneg c d
  linarith

/-! ## 5. Exact integer Farkas leaves -/

def coefL : List (ℕ × ℕ) → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | (U, m) :: L, x, y => (if ind U x y then (m : ℤ) else 0) + coefL L x y

def coefZ : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | (c, d, m) :: L, x, y => (if x = c ∧ y = d then (m : ℤ) else 0) + coefZ L x y

def rhsL (rT : List ℤ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (U, m) :: L => (m : ℤ) * rT.getD (col U) 0 + rhsL rT L

/-- `Σ m · cut U` over a row list. -/
def wsum (n : ℕ) (w : ℕ → ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (U, m) :: L => (m : ℝ) * cut n w U + wsum n w L

def zsum (w : ℕ → ℕ → ℝ) : List (ℕ × ℕ × ℕ) → ℝ
  | [] => 0
  | (c, d, m) :: L => (m : ℝ) * w c d + zsum w L

theorem wsum_eq (n : ℕ) (w : ℕ → ℕ → ℝ) : ∀ L : List (ℕ × ℕ),
    wsum n w L = ∑ x ∈ range n, ∑ y ∈ range n, w x y * (coefL L x y : ℝ)
  | [] => by simp [wsum, coefL]
  | (U, m) :: L => by
    rw [wsum, wsum_eq n w L, cut, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [coefL]; push_cast
    split_ifs <;> ring

theorem zsum_eq (n : ℕ) (w : ℕ → ℕ → ℝ) : ∀ L : List (ℕ × ℕ × ℕ), (∀ q ∈ L, q.1 < n ∧ q.2.1 < n) →
    zsum w L = ∑ x ∈ range n, ∑ y ∈ range n, w x y * (coefZ L x y : ℝ)
  | [], _ => by simp [zsum, coefZ]
  | (c, d, m) :: L, hL => by
    have hcd := hL (c, d, m) (by simp)
    rw [zsum, zsum_eq n w L (fun q hq => hL q (by simp [hq]))]
    have e : ∑ x ∈ range n, ∑ y ∈ range n, w x y * (coefZ ((c, d, m) :: L) x y : ℝ) =
        ∑ x ∈ range n, ∑ y ∈ range n, ((if x = c ∧ y = d then (m : ℝ) * w x y else 0) +
          w x y * (coefZ L x y : ℝ)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [coefZ]; push_cast
      split_ifs <;> ring
    rw [e]
    simp only [sum_add_distrib]
    congr 1
    have := sum_pair n (fun x y => (m : ℝ) * w x y) hcd.1 hcd.2
    simpa using this.symm

lemma sym_nonpos (n : ℕ) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (c : ℕ → ℕ → ℝ) (hc : ∀ x < n, ∀ y < n, c x y + c y x ≤ 0) :
    ∑ x ∈ range n, ∑ y ∈ range n, w x y * c x y ≤ 0 := by
  have e : ∑ x ∈ range n, ∑ y ∈ range n, w x y * c x y = ∑ x ∈ range n, ∑ y ∈ range n, w x y * c y x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hs]
  have two : 2 * (∑ x ∈ range n, ∑ y ∈ range n, w x y * c x y) =
      ∑ x ∈ range n, ∑ y ∈ range n, w x y * (c x y + c y x) := by
    rw [two_mul]
    conv_lhs => arg 2; rw [e]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    ring
  have : ∑ x ∈ range n, ∑ y ∈ range n, w x y * (c x y + c y x) ≤ 0 := by
    refine sum_nonpos fun x hx => sum_nonpos fun y hy => ?_
    rw [mem_range] at hx hy
    have := mul_le_mul_of_nonneg_left (hc x hx y hy) (hw x y)
    simpa using this
  linarith

/-- The leaf test (pure computable `Bool`, checked by the kernel).
Checks only `y < x` (halving the inner loop; `x = y` vanishes automatically since `ind U x x = false`
and `q.1 ≠ q.2.1` for every `q ∈ ze`). -/
def leafOK (n : ℕ) (rT : List ℤ) (T : List ℕ) (ge le : List (ℕ × ℕ)) (ze : List (ℕ × ℕ × ℕ)) : Bool :=
  le.all (fun p => T.contains p.1) &&
  ze.all (fun q => decide (q.1 < 6) && decide (q.2.1 < 6) && decide (q.1 ≠ q.2.1) &&
    decide (rT.getD (2 ^ q.1) 0 + rT.getD (2 ^ q.2.1) 0 = rT.getD (2 ^ q.1 ||| 2 ^ q.2.1) 0)) &&
  (List.range n).all (fun x => (List.range x).all (fun y =>
    decide (coefL ge x y - coefL le x y - coefZ ze x y + (coefL ge y x - coefL le y x - coefZ ze y x) ≤ 0))) &&
  decide (0 < rhsL rT ge - rhsL rT le)

lemma ind_diag (U x : ℕ) : ind U x x = false := by
  simp [ind]

lemma coefL_diag : ∀ (L : List (ℕ × ℕ)) (x : ℕ), coefL L x x = 0
  | [], _ => rfl
  | (U, _) :: L, x => by simp [coefL, ind_diag, coefL_diag L x]

lemma coefZ_diag : ∀ (L : List (ℕ × ℕ × ℕ)), (∀ q ∈ L, q.1 ≠ q.2.1) → ∀ x, coefZ L x x = 0
  | [], _, _ => rfl
  | (c, d, m) :: L, hL, x => by
    have hcd : c ≠ d := hL (c, d, m) (by simp)
    have hne : ¬ (x = c ∧ x = d) := fun ⟨h1, h2⟩ => hcd (h1.symm.trans h2)
    simp [coefZ, hne, coefZ_diag L (fun q hq => hL q (by simp [hq])) x]

lemma wsum_ge {n : ℕ} {rT : List ℤ} {w : ℕ → ℕ → ℝ} (h : Realizes n (rr rT) w) :
    ∀ L : List (ℕ × ℕ), (rhsL rT L : ℝ) ≤ wsum n w L
  | [] => by simp [rhsL, wsum]
  | (U, m) :: L => by
    have := wsum_ge h L
    have l := h.lower U
    simp only [rr] at l
    simp only [rhsL, wsum]; push_cast
    have : (m : ℝ) * (rT.getD (col U) 0 : ℝ) ≤ (m : ℝ) * cut n w U :=
      mul_le_mul_of_nonneg_left l (by positivity)
    linarith

lemma wsum_tight {n : ℕ} {rT : List ℤ} {w : ℕ → ℕ → ℝ} {T : List ℕ} (hT : Tight n (rr rT) w T) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.1 ∈ T) → wsum n w L = (rhsL rT L : ℝ)
  | [], _ => by simp [rhsL, wsum]
  | (U, m) :: L, hL => by
    have := wsum_tight hT L (fun p hp => hL p (by simp [hp]))
    have t := hT U (hL (U, m) (by simp))
    simp only [rr] at t
    simp only [rhsL, wsum]; push_cast
    rw [this, t]

lemma zsum_zero {n : ℕ} {rT : List ℤ} {w : ℕ → ℕ → ℝ} (hn : 6 ≤ n) (h : Realizes n (rr rT) w) :
    ∀ L : List (ℕ × ℕ × ℕ), (∀ q ∈ L, q.1 < 6 ∧ q.2.1 < 6 ∧ q.1 ≠ q.2.1 ∧
      rT.getD (2 ^ q.1) 0 + rT.getD (2 ^ q.2.1) 0 = rT.getD (2 ^ q.1 ||| 2 ^ q.2.1) 0) → zsum w L = 0
  | [], _ => by simp [zsum]
  | (c, d, m) :: L, hL => by
    have := zsum_zero hn h L (fun q hq => hL q (by simp [hq]))
    obtain ⟨hc, hd, hcd, hI⟩ := hL (c, d, m) (by simp)
    have z := sa_zero hn h hc hd hcd (by simp only [rr]; exact_mod_cast hI)
    simp [zsum, this, z]

theorem leaf_sound {n : ℕ} {rT : List ℤ} (hn : 6 ≤ n) {T : List ℕ} {ge le : List (ℕ × ℕ)}
    {ze : List (ℕ × ℕ × ℕ)} (hok : leafOK n rT T ge le ze = true) : Obs n (rr rT) T := by
  intro w h hT
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    List.mem_range] at hok
  obtain ⟨⟨⟨hle, hze⟩, hco⟩, hrhs⟩ := hok
  have S1 := wsum_ge h ge
  have S2 := wsum_tight hT le (fun p hp => hle p hp)
  have S3 := zsum_zero hn h ze (fun q hq => by have := hze q hq; tauto)
  have hzn : ∀ q ∈ ze, q.1 < n ∧ q.2.1 < n := fun q hq => by have := hze q hq; omega
  have hzne : ∀ q ∈ ze, q.1 ≠ q.2.1 := fun q hq => by have := hze q hq; tauto
  rw [wsum_eq] at S1 S2; rw [zsum_eq n w ze hzn] at S3
  have N := sym_nonpos n w h.nonneg h.symm
    (fun x y => ((coefL ge x y - coefL le x y - coefZ ze x y : ℤ) : ℝ))
    (fun x hx y hy => by
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · have := hco x hx y hlt; exact_mod_cast this
      · simp [coefL_diag, coefZ_diag ze hzne]
      · have := hco y hy x hgt
        have h' : ((coefL ge y x - coefL le y x - coefZ ze y x : ℤ) : ℝ) +
            ((coefL ge x y - coefL le x y - coefZ ze x y : ℤ) : ℝ) ≤ 0 := by exact_mod_cast this
        linarith)
  have E : ∑ x ∈ range n, ∑ y ∈ range n, w x y * (((coefL ge x y - coefL le x y - coefZ ze x y : ℤ) : ℝ)) =
      (∑ x ∈ range n, ∑ y ∈ range n, w x y * (coefL ge x y : ℝ)) -
      (∑ x ∈ range n, ∑ y ∈ range n, w x y * (coefL le x y : ℝ)) -
      (∑ x ∈ range n, ∑ y ∈ range n, w x y * (coefZ ze x y : ℝ)) := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    push_cast; ring
  have R : (0 : ℝ) < (rhsL rT ge : ℝ) - (rhsL rT le : ℝ) := by exact_mod_cast hrhs
  linarith

/-! ## 5b. Bitmask builders, Fixed-`n` Singleton Contraction (Theorem EI-063.1), and Symmetry (Theorem EI-055.1) -/

/-- Build an `m`-bit mask from a Boolean predicate on `0 .. m-1`. -/
def mkMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => mkMask f m ||| (if f m then 2 ^ m else 0)

lemma testBit_mkMask (f : ℕ → Bool) : ∀ (m x : ℕ), (mkMask f m).testBit x = (decide (x < m) && f x)
  | 0, x => by simp [mkMask]
  | m + 1, x => by
    rw [mkMask, Nat.testBit_or, testBit_mkMask f m x]
    by_cases hxm : x < m
    · have hne : m ≠ x := by omega
      have hlt : x < m + 1 := by omega
      cases hfm : f m <;> simp [hxm, hlt, hne]
    · by_cases heq : x = m
      · subst heq
        cases hfm : f x <;> simp
      · have hne : m ≠ x := by omega
        have hgt : ¬ x < m + 1 := by omega
        cases hfm : f m <;> simp [hxm, hgt, hne]

lemma col_of_testBit_eq {U V : ℕ} (h : ∀ i < 6, U.testBit i = V.testBit i) : col U = col V := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_col, testBit_col]
  by_cases hi : i < 6
  · simp [hi, h i hi]
  · simp [hi]

lemma cut_of_testBit_eq {n : ℕ} {w : ℕ → ℕ → ℝ} {U V : ℕ} (h : ∀ x < n, U.testBit x = V.testBit x) :
    cut n w U = cut n w V := by
  unfold cut
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [mem_range] at hx hy
  simp only [ind, h x hx, h y hy]
  rfl

/-- Single-terminal contraction at fixed vertex count `n` (step of Theorem EI-063.1):
given any realization `w` and terminal `c < 6`, contracting a minimal `2^c`-cut `U_c` into `c`
yields a realization `w'` on the same `n` vertices where `{c}` is tight and every previously-tight
singleton `{d}` (`d < 6, d ≠ c`) remains tight. -/
theorem contract_singleton {n : ℕ} (hn : 6 ≤ n) {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ}
    (h : Realizes n r w) {c : ℕ} (hc : c < 6) :
    ∃ w', Realizes n r w' ∧ cut n w' (2 ^ c) = r (2 ^ c) ∧
      ∀ d < 6, d ≠ c → cut n w' (2 ^ d) = cut n w (2 ^ d) := by
  have hc64 : 2 ^ c < 64 := by
    calc 2 ^ c < 2 ^ 6 := Nat.pow_lt_pow_right (by norm_num) hc
      _ = 64 := by norm_num
  have hcn : c < n := by omega
  obtain ⟨Uc, hUc_col, hUc_cut⟩ := h.attained (2 ^ c) hc64
  have hUc_term : ∀ i < 6, Uc.testBit i = decide (i = c) := by
    intro i hi
    have hb := testBit_col Uc i
    rw [hUc_col, Nat.testBit_two_pow] at hb
    simp only [hi, decide_true, Bool.true_and] at hb
    rw [← hb]; exact Bool.decide_congr ⟨Eq.symm, Eq.symm⟩
  have hUc_c : Uc.testBit c = true := by simpa using hUc_term c hc
  let φ : ℕ → ℕ := fun x => if Uc.testBit x then c else x
  have hφ_lt : ∀ x < n, φ x < n := fun x hx => by
    dsimp only [φ]; split_ifs <;> omega
  have hφ_term : ∀ i < 6, φ i = i := fun i hi => by
    dsimp only [φ]; rw [hUc_term i hi]; by_cases hic : i = c <;> simp [hic]
  let w' : ℕ → ℕ → ℝ := fun a b =>
    ∑ x ∈ range n, ∑ y ∈ range n, if φ x = a ∧ φ y = b then w x y else 0
  have hw'_nonneg : ∀ a b, 0 ≤ w' a b := fun a b =>
    sum_nonneg fun x _ => sum_nonneg fun y _ => by split_ifs <;> [exact h.nonneg x y; exact le_rfl]
  have hw'_symm : ∀ a b, w' a b = w' b a := fun a b => by
    dsimp only [w']
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : φ x = b ∧ φ y = a
    · simp [h1.1, h1.2, h.symm x y]
    · have h2 : ¬ (φ y = a ∧ φ x = b) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
      simp [h1, h2]
  let pull : ℕ → ℕ := fun V => mkMask (fun x => V.testBit (φ x)) n
  have hpull_bit : ∀ V x, x < n → (pull V).testBit x = V.testBit (φ x) := fun V x hx => by
    simp [pull, testBit_mkMask, hx]
  have hpull_col : ∀ V, col (pull V) = col V := fun V =>
    col_of_testBit_eq fun i hi => by rw [hpull_bit V i (by omega), hφ_term i hi]
  have hcut_pull : ∀ V, cut n w' V = cut n w (pull V) := by
    intro V
    unfold cut
    dsimp only [w']
    have hinner : ∀ a b, (if ind V a b then ∑ x ∈ range n, ∑ y ∈ range n, if φ x = a ∧ φ y = b then w x y else 0 else 0) =
        ∑ x ∈ range n, ∑ y ∈ range n, if φ x = a ∧ φ y = b then (if ind V a b then w x y else 0) else 0 := by
      intro a b
      by_cases hab : ind V a b = true
      · simp [hab]
      · simp [hab]
    simp_rw [hinner]
    conv_lhs =>
      arg 2; ext a
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    conv_lhs =>
      arg 2; ext a
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_range] at hx hy
    rw [sum_eq_single (φ x)]
    · rw [sum_eq_single (φ y)]
      · simp [ind, hpull_bit V x hx, hpull_bit V y hy]
      · intro b _ hne; simp [hne.symm]
      · intro hm; exact absurd (mem_range.2 (hφ_lt y hy)) hm
    · intro a _ hne
      refine sum_eq_zero fun b _ => ?_
      simp [hne.symm]
    · intro hm; exact absurd (mem_range.2 (hφ_lt x hx)) hm
  have hlower : ∀ V, r (col V) ≤ cut n w' V := fun V => by
    rw [hcut_pull V, ← hpull_col V]
    exact h.lower (pull V)
  have hatt_pos : ∀ Z < 64, Z.testBit c = true → ∃ V, col V = Z ∧ cut n w' V = r Z := by
    intro Z hZ hZc
    obtain ⟨W, hW_col, hW_cut⟩ := h.attained Z hZ
    let V := W ||| Uc
    have hV_col : col V = Z := by
      rw [col_or, hW_col, hUc_col]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hic : c = i
      · subst hic; simp [hZc]
      · simp [hic]
    have hWU_col : col (W &&& Uc) = 2 ^ c := by
      rw [col_and, hW_col, hUc_col]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hic : c = i
      · subst hic; simp [hZc]
      · simp [hic]
    have hsat : r (col W) + r (col Uc) = r (col W ||| col Uc) + r (col W &&& col Uc) := by
      rw [← col_or, ← col_and, hV_col, hWU_col, hW_col, hUc_col]
    have hV_cut : cut n w V = r Z := by
      have hcl := (closure_step h (by rwa [hW_col]) (by rwa [hUc_col]) hsat).1
      rwa [hV_col] at hcl
    have hpull_V : ∀ x < n, (pull V).testBit x = V.testBit x := by
      intro x hx
      rw [hpull_bit V x hx]
      dsimp only [φ]
      by_cases hux : Uc.testBit x = true
      · simp only [hux, ↓reduceIte, V, Nat.testBit_or, hUc_c, Bool.or_true]
      · simp [hux]
    refine ⟨V, hV_col, ?_⟩
    rw [hcut_pull V, cut_of_testBit_eq hpull_V, hV_cut]
  have hatt : ∀ Z < 64, ∃ V, col V = Z ∧ cut n w' V = r Z := by
    intro Z hZ
    by_cases hZc : Z.testBit c = true
    · exact hatt_pos Z hZ hZc
    · have hZ' : Z ^^^ 63 < 64 := by
        have := Nat.xor_lt_two_pow (n := 6) (by simpa using hZ) (by norm_num : (63 : ℕ) < 2 ^ 6)
        simpa using this
      have hZ'c : (Z ^^^ 63).testBit c = true := by
        rw [Nat.testBit_xor, testBit_63]
        simp [hc, hZc]
      obtain ⟨V', hV'_col, hV'_cut⟩ := hatt_pos (Z ^^^ 63) hZ' hZ'c
      refine ⟨cmp n V', ?_, ?_⟩
      · rw [col_cmp hn, hV'_col, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · rw [cut_cmp n w' hw'_symm, hV'_cut, r_cmp hn h hZ]
  have htight_c : cut n w' (2 ^ c) = r (2 ^ c) := by
    rw [hcut_pull (2 ^ c)]
    have heq : ∀ x < n, (pull (2 ^ c)).testBit x = Uc.testBit x := by
      intro x hx
      rw [hpull_bit (2 ^ c) x hx, Nat.testBit_two_pow]
      dsimp only [φ]
      by_cases hux : Uc.testBit x = true
      · simp [hux]
      · have hne : c ≠ x := fun hxc => hux (hxc ▸ hUc_c)
        simp [hux, hne]
    rw [cut_of_testBit_eq heq, hUc_cut]
  have hpres : ∀ d < 6, d ≠ c → cut n w' (2 ^ d) = cut n w (2 ^ d) := by
    intro d hd hdc
    rw [hcut_pull (2 ^ d)]
    have hUd : Uc.testBit d = false := by
      have := hUc_term d hd
      simpa [hdc] using this
    have heq : ∀ x < n, (pull (2 ^ d)).testBit x = (2 ^ d).testBit x := by
      intro x hx
      rw [hpull_bit (2 ^ d) x hx, Nat.testBit_two_pow, Nat.testBit_two_pow]
      dsimp only [φ]
      by_cases hux : Uc.testBit x = true
      · have hne : d ≠ x := fun hdx => by rw [← hdx, hUd] at hux; exact Bool.false_ne_true hux
        simp [hux, hdc, hne]
      · simp [hux]
    exact cut_of_testBit_eq heq
  exact ⟨w', ⟨hw'_nonneg, hw'_symm, hlower, hatt⟩, htight_c, hpres⟩

/-- The six singleton colour masks `[1, 2, 4, 8, 16, 32]`. -/
def icnfRoot : List ℕ := [1, 2, 4, 8, 16, 32]

/-- **Theorem EI-063.1 (Fixed-`n` ICNF):** Every realization `w` on `n ≥ 6` vertices admits a
realization `w'` on the **same** `n` vertices in which all six singleton cuts `1, 2, 4, 8, 16, 32`
are simultaneously tight. -/
theorem icnf_exists {n : ℕ} (hn : 6 ≤ n) {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (h : Realizes n r w) :
    ∃ w', Realizes n r w' ∧ Tight n r w' icnfRoot := by
  obtain ⟨w0, h0, c0, _⟩ := contract_singleton hn h (c := 0) (by omega)
  obtain ⟨w1, h1, c1, p1⟩ := contract_singleton hn h0 (c := 1) (by omega)
  obtain ⟨w2, h2, c2, p2⟩ := contract_singleton hn h1 (c := 2) (by omega)
  obtain ⟨w3, h3, c3, p3⟩ := contract_singleton hn h2 (c := 3) (by omega)
  obtain ⟨w4, h4, c4, p4⟩ := contract_singleton hn h3 (c := 4) (by omega)
  obtain ⟨w5, h5, c5, p5⟩ := contract_singleton hn h4 (c := 5) (by omega)
  refine ⟨w5, h5, ?_⟩
  intro U hU
  simp only [icnfRoot, List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show col 1 = 1 by decide, show (1 : ℕ) = 2 ^ 0 by norm_num,
        p5 0 (by omega) (by omega), p4 0 (by omega) (by omega), p3 0 (by omega) (by omega),
        p2 0 (by omega) (by omega), p1 0 (by omega) (by omega), c0]
  · rw [show col 2 = 2 by decide, show (2 : ℕ) = 2 ^ 1 by norm_num,
        p5 1 (by omega) (by omega), p4 1 (by omega) (by omega), p3 1 (by omega) (by omega),
        p2 1 (by omega) (by omega), c1]
  · rw [show col 4 = 4 by decide, show (4 : ℕ) = 2 ^ 2 by norm_num,
        p5 2 (by omega) (by omega), p4 2 (by omega) (by omega), p3 2 (by omega) (by omega), c2]
  · rw [show col 8 = 8 by decide, show (8 : ℕ) = 2 ^ 3 by norm_num,
        p5 3 (by omega) (by omega), p4 3 (by omega) (by omega), c3]
  · rw [show col 16 = 16 by decide, show (16 : ℕ) = 2 ^ 4 by norm_num,
        p5 4 (by omega) (by omega), c4]
  · rw [show col 32 = 32 by decide, show (32 : ℕ) = 2 ^ 5 by norm_num, c5]

/-- Check that `p` is a permutation of `0 .. m-1`. -/
def isPermList (m : ℕ) (p : List ℕ) : Bool :=
  decide (p.length = m) && p.all (fun x => decide (x < m)) &&
    (List.range m).all (fun y => p.contains y)

/-- Vertex action of a pair `(pT, pI)` of terminal and interior permutations. -/
def permV (pT pI : List ℕ) (v : ℕ) : ℕ :=
  if v < 6 then pT.getD v v else 6 + pI.getD (v - 6) (v - 6)

/-- Recursive bitmask image under vertex map `f` on `0 .. m-1`. -/
def permMaskGo (f : ℕ → ℕ) (U : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => permMaskGo f U m ||| (if U.testBit m then 1 <<< f m else 0)

def permMask (n : ℕ) (pT pI : List ℕ) (U : ℕ) : ℕ :=
  permMaskGo (permV pT pI) U n

/-- Check that terminal permutation `pT` preserves `rT` on all 64 colour masks. -/
def permAutOK (rT : List ℤ) (pT : List ℕ) : Bool :=
  (List.range 64).all (fun Z => decide (rT.getD (permMask 6 pT [] Z) 0 = rT.getD Z 0))

lemma testBit_permMaskGo (f : ℕ → ℕ) (U : ℕ) : ∀ (m w : ℕ),
    (permMaskGo f U m).testBit w = true ↔ ∃ v < m, U.testBit v = true ∧ f v = w
  | 0, w => by simp [permMaskGo]
  | m + 1, w => by
    rw [permMaskGo, Nat.testBit_or, Bool.or_eq_true, testBit_permMaskGo f U m w]
    constructor
    · rintro (⟨v, hv, hUv, hfv⟩ | hlast)
      · exact ⟨v, by omega, hUv, hfv⟩
      · cases hUm : U.testBit m
        · simp [hUm] at hlast
        · simp only [hUm, ↓reduceIte, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
            decide_eq_true_eq] at hlast
          exact ⟨m, by omega, hUm, hlast⟩
    · rintro ⟨v, hv, hUv, hfv⟩
      by_cases hvm : v < m
      · left; exact ⟨v, hvm, hUv, hfv⟩
      · have hveq : v = m := by omega
        subst hveq
        right
        simp [hUv, Nat.shiftLeft_eq, hfv]

lemma isPermList_bij {m : ℕ} {p : List ℕ} (hp : isPermList m p = true) :
    (∀ i < m, p.getD i i < m) ∧
    (∀ y < m, ∃ i < m, p.getD i i = y) ∧
    (∀ i < m, ∀ j < m, p.getD i i = p.getD j j → i = j) := by
  simp only [isPermList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem] at hp
  obtain ⟨⟨hlen, hlt⟩, hsurj⟩ := hp
  have hmaps : ∀ i < m, p.getD i i < m := by
    intro i hi
    have hi' : i < p.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hlt _ (List.getElem_mem hi')
  have honto : ∀ y < m, ∃ i < m, p.getD i i = y := by
    intro y hy
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem (hsurj y hy)
    refine ⟨i, by omega, ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hpi
  have himg : (range m).image (fun i => p.getD i i) = range m := by
    ext y
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hmaps i hi
    · intro hy; exact honto y hy
  have hcard : ((range m).image (fun i => p.getD i i)).card = (range m).card := by rw [himg]
  have hinj := Finset.card_image_iff.mp hcard
  exact ⟨hmaps, honto, fun i hi j hj heq => hinj (mem_range.2 hi) (mem_range.2 hj) heq⟩

lemma permV_bij {k : ℕ} {pT pI : List ℕ} (hT : isPermList 6 pT = true) (hI : isPermList k pI = true) :
    (∀ v < 6 + k, permV pT pI v < 6 + k) ∧
    (∀ y < 6 + k, ∃ v < 6 + k, permV pT pI v = y) ∧
    (∀ u < 6 + k, ∀ v < 6 + k, permV pT pI u = permV pT pI v → u = v) := by
  obtain ⟨mT, oT, iT⟩ := isPermList_bij hT
  obtain ⟨mI, oI, iI⟩ := isPermList_bij hI
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    unfold permV
    by_cases h6 : v < 6
    · simp only [h6, ↓reduceIte]; have := mT v h6; omega
    · simp only [h6, ↓reduceIte]; have := mI (v - 6) (by omega); omega
  · intro y hy
    by_cases h6 : y < 6
    · obtain ⟨v, hv, hvy⟩ := oT y h6
      exact ⟨v, by omega, by simp only [permV, hv, ↓reduceIte, hvy]⟩
    · obtain ⟨j, hj, hjy⟩ := oI (y - 6) (by omega)
      refine ⟨6 + j, by omega, ?_⟩
      have hge : ¬ 6 + j < 6 := by omega
      simp only [permV, hge, ↓reduceIte, Nat.add_sub_cancel_left, hjy]
      omega
  · intro u hu v hv heq
    unfold permV at heq
    by_cases hu6 : u < 6 <;> by_cases hv6 : v < 6
    · simp only [hu6, hv6, ↓reduceIte] at heq
      exact iT u hu6 v hv6 heq
    · simp only [hu6, hv6, ↓reduceIte] at heq
      have := mT u hu6; omega
    · simp only [hu6, hv6, ↓reduceIte] at heq
      have := mT v hv6; omega
    · simp only [hu6, hv6, ↓reduceIte] at heq
      have hsub : pI.getD (u - 6) (u - 6) = pI.getD (v - 6) (v - 6) := by omega
      have := iI (u - 6) (by omega) (v - 6) (by omega) hsub
      omega

lemma testBit_permMask_apply {k : ℕ} {pT pI : List ℕ}
    (hT : isPermList 6 pT = true) (hI : isPermList k pI = true) (U v : ℕ) (hv : v < 6 + k) :
    (permMask (6 + k) pT pI U).testBit (permV pT pI v) = U.testBit v := by
  obtain ⟨_, _, hinj⟩ := permV_bij hT hI
  apply Bool.eq_iff_iff.mpr
  unfold permMask
  rw [testBit_permMaskGo]
  constructor
  · rintro ⟨u, hu, hUu, hfeq⟩
    have := hinj u hu v hv hfeq
    subst this; exact hUu
  · intro hUv
    exact ⟨v, hv, hUv, rfl⟩

lemma col_permMask {k : ℕ} {pT pI : List ℕ}
    (hT : isPermList 6 pT = true) (hI : isPermList k pI = true) (U : ℕ) :
    col (permMask (6 + k) pT pI U) = permMask 6 pT [] (col U) := by
  obtain ⟨mT, _, _⟩ := isPermList_bij hT
  obtain ⟨_, _, _⟩ := isPermList_bij hI
  apply Nat.eq_of_testBit_eq; intro w
  apply Bool.eq_iff_iff.mpr
  rw [testBit_col, Bool.and_eq_true, decide_eq_true_eq]
  unfold permMask
  rw [testBit_permMaskGo, testBit_permMaskGo]
  constructor
  · rintro ⟨hw6, v, hv, hUv, hfv⟩
    have hv6 : v < 6 := by
      by_contra hge
      unfold permV at hfv
      simp only [hge, ↓reduceIte] at hfv
      omega
    refine ⟨v, hv6, ?_, ?_⟩
    · rw [testBit_col]; simp [hv6, hUv]
    · unfold permV at hfv ⊢; simp only [hv6, ↓reduceIte] at hfv ⊢; exact hfv
  · rintro ⟨v, hv6, hUv, hfv⟩
    rw [testBit_col] at hUv
    simp only [hv6, decide_true, Bool.true_and] at hUv
    have hw6 : w < 6 := by
      unfold permV at hfv; simp only [hv6, ↓reduceIte] at hfv
      rw [← hfv]; exact mT v hv6
    refine ⟨hw6, v, by omega, hUv, ?_⟩
    unfold permV at hfv ⊢; simp only [hv6, ↓reduceIte] at hfv ⊢; exact hfv

lemma permMask_lt_64 {pT : List ℕ} (hT : isPermList 6 pT = true) (Z : ℕ) :
    permMask 6 pT [] Z < 64 := by
  obtain ⟨mT, _, _⟩ := isPermList_bij hT
  have hlt : ∀ m ≤ 6, permMaskGo (permV pT []) Z m < 2 ^ 6 := by
    intro m hm
    induction m with
    | zero => simp [permMaskGo]
    | succ m ih =>
      rw [permMaskGo]
      apply Nat.or_lt_two_pow (ih (by omega))
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul]
        have hv : permV pT [] m < 6 := by
          unfold permV; simp only [show m < 6 by omega, ↓reduceIte]; exact mT m (by omega)
        exact Nat.pow_lt_pow_right (by norm_num) hv
      · norm_num
  simpa [permMask] using hlt 6 le_rfl

lemma cut_pullback_perm {k : ℕ} {pT pI : List ℕ}
    (hT : isPermList 6 pT = true) (hI : isPermList k pI = true) (w : ℕ → ℕ → ℝ) (U : ℕ) :
    cut (6 + k) (fun x y => w (permV pT pI x) (permV pT pI y)) U =
      cut (6 + k) w (permMask (6 + k) pT pI U) := by
  obtain ⟨hmaps, honto, hinj⟩ := permV_bij hT hI
  unfold cut
  refine Finset.sum_bij (fun x _ => permV pT pI x)
    (fun x hx => mem_range.2 (hmaps x (mem_range.1 hx)))
    (fun x₁ hx₁ x₂ hx₂ heq => hinj x₁ (mem_range.1 hx₁) x₂ (mem_range.1 hx₂) heq)
    (fun y hy => by obtain ⟨x, hx, hxy⟩ := honto y (mem_range.1 hy); exact ⟨x, mem_range.2 hx, hxy⟩)
    (fun x hx => ?_)
  refine Finset.sum_bij (fun y _ => permV pT pI y)
    (fun y hy => mem_range.2 (hmaps y (mem_range.1 hy)))
    (fun y₁ hy₁ y₂ hy₂ heq => hinj y₁ (mem_range.1 hy₁) y₂ (mem_range.1 hy₂) heq)
    (fun z hz => by obtain ⟨y, hy, hyz⟩ := honto z (mem_range.1 hz); exact ⟨y, mem_range.2 hy, hyz⟩)
    (fun y hy => ?_)
  simp only [ind, testBit_permMask_apply hT hI U x (mem_range.1 hx),
    testBit_permMask_apply hT hI U y (mem_range.1 hy)]
  rfl

/-- **Theorem EI-055.1 (Symmetry pullback of realizations):** If `(pT, pI)` permutes terminals
preserving `rT` and permutes interior vertices, pulling back a realization `w` yields a
realization `w_π` whose cuts satisfy `cut w_π U = cut w (permMask U)`. -/
theorem realizes_pullback_perm {k : ℕ} {rT : List ℤ} {pT pI : List ℕ}
    (hT : isPermList 6 pT = true) (hI : isPermList k pI = true) (hAut : permAutOK rT pT = true)
    {w : ℕ → ℕ → ℝ} (h : Realizes (6 + k) (rr rT) w) :
    Realizes (6 + k) (rr rT) (fun x y => w (permV pT pI x) (permV pT pI y)) := by
  simp only [permAutOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hAut
  have hr_inv : ∀ Z < 64, rr rT (permMask 6 pT [] Z) = rr rT Z := fun Z hZ => by
    simp only [rr]; rw [hAut Z hZ]
  obtain ⟨hmaps, honto, hinj⟩ := permV_bij hT hI
  refine ⟨fun x y => h.nonneg _ _, fun x y => h.symm _ _, ?_, ?_⟩
  · intro U
    rw [cut_pullback_perm hT hI w U, ← hr_inv (col U) (col_lt U), ← col_permMask hT hI U]
    exact h.lower (permMask (6 + k) pT pI U)
  · intro Z hZ
    have hZ' : permMask 6 pT [] Z < 64 := permMask_lt_64 hT Z
    obtain ⟨U', hU'_col, hU'_cut⟩ := h.attained (permMask 6 pT [] Z) hZ'
    let U := mkMask (fun v => U'.testBit (permV pT pI v)) (6 + k)
    have hpm_eq : ∀ y < 6 + k, (permMask (6 + k) pT pI U).testBit y = U'.testBit y := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := honto y hy
      rw [testBit_permMask_apply hT hI U v hv]
      simp [U, testBit_mkMask, hv]
    have hU_col : col U = Z := by
      obtain ⟨mT, _, iT⟩ := isPermList_bij hT
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_col]
      by_cases hi6 : i < 6
      · simp only [hi6, decide_true, Bool.true_and, U, testBit_mkMask, show i < 6 + k by omega]
        have hpi : permV pT pI i = permV pT [] i := by simp [permV, hi6]
        have hpi6 : permV pT [] i < 6 := by simp [permV, hi6]; exact mT i hi6
        rw [hpi]
        have h1 := testBit_col U' (permV pT [] i)
        rw [hU'_col] at h1
        simp only [hpi6, decide_true, Bool.true_and] at h1
        rw [← h1]
        apply Bool.eq_iff_iff.mpr
        unfold permMask
        rw [testBit_permMaskGo]
        constructor
        · rintro ⟨v, hv6, hZv, hfv⟩
          unfold permV at hfv; simp only [hv6, hi6, ↓reduceIte] at hfv
          have := iT v hv6 i hi6 hfv; subst this; exact hZv
        · intro hZi
          exact ⟨i, hi6, hZi, rfl⟩
      · have hZi : Z.testBit i = false := by
          apply Nat.testBit_eq_false_of_lt
          calc Z < 64 := hZ
            _ = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp [hi6, hZi]
    refine ⟨U, hU_col, ?_⟩
    rw [cut_pullback_perm hT hI w U, cut_of_testBit_eq hpm_eq, hU'_cut, hr_inv Z hZ]

/-! ## 6. The flat certificate and its `O(N)` `Array`-backed checker -/

inductive Node
  | leaf (T : List ℕ) (ge le : List (ℕ × ℕ)) (ze : List (ℕ × ℕ × ℕ))
  | close (T : List ℕ) (U V : ℕ) (prem : ℕ)
  | compl (T : List ℕ) (U : ℕ) (prem : ℕ)
  | branch (T : List ℕ) (Z : ℕ) (prems : List ℕ)
  | symm (T : List ℕ) (pT pI : List ℕ) (prem : ℕ)

def Node.T : Node → List ℕ
  | .leaf T _ _ _ => T
  | .close T _ _ _ => T
  | .compl T _ _ => T
  | .branch T _ _ => T
  | .symm T _ _ _ => T

/-- Premise `i` exists in the `Array` accumulator and its tight list is contained in `T ++ extra`. -/
def premOK (acc : Array (List ℕ)) (i : ℕ) (T extra : List ℕ) : Bool :=
  match acc[i]? with
  | some T' => T'.all (fun u => T.contains u || extra.contains u)
  | none => false

def nodeOK (n k : ℕ) (rT : List ℤ) (acc : Array (List ℕ)) : Node → Bool
  | .leaf T ge le ze => leafOK n rT T ge le ze
  | .close T U V p => T.contains U && T.contains V &&
      decide (rT.getD (col U) 0 + rT.getD (col V) 0 = rT.getD (col U ||| col V) 0 + rT.getD (col U &&& col V) 0) &&
      premOK acc p T [U ||| V, U &&& V]
  | .compl T U p => T.contains U && premOK acc p T [cmp n U]
  | .branch T Z ps => decide (Z < 64) && decide (ps.length = 2 ^ k) &&
      (List.range (2 ^ k)).all (fun j => match ps[j]? with
        | some p => premOK acc p T [Z ||| (j <<< 6)]
        | none => false)
  | .symm T pT pI p =>
      isPermList 6 pT && isPermList k pI && permAutOK rT pT &&
      match acc[p]? with
      | some T' => T'.all (fun u =>
          let pu := permMask n pT pI u
          T.contains pu || T.contains (cmp n pu))
      | none => false

def run (n k : ℕ) (rT : List ℤ) : List Node → Array (List ℕ) → Option (Array (List ℕ))
  | [], acc => some acc
  | nd :: L, acc => if nodeOK n k rT acc nd then run n k rT L (acc.push nd.T) else none

lemma premOK_sound {n : ℕ} {r : ℕ → ℝ} {acc : Array (List ℕ)} (hacc : ∀ T ∈ acc, Obs n r T) {i : ℕ}
    {T extra : List ℕ} (hp : premOK acc i T extra = true) {w : ℕ → ℕ → ℝ} (h : Realizes n r w)
    (hT : Tight n r w T) (hx : Tight n r w extra) : False := by
  unfold premOK at hp
  split at hp
  · rename_i T' hT'
    have hm : T' ∈ acc := Array.mem_of_getElem? hT'
    apply hacc T' hm w h
    intro u hu
    have := List.all_eq_true.1 hp u hu
    simp only [Bool.or_eq_true, List.contains_iff_mem] at this
    rcases this with h1 | h1
    · exact hT u h1
    · exact hx u h1
  · exact absurd hp (by simp)

theorem branch_cover {n k : ℕ} (hn : n = 6 + k) {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ} (h : Realizes n r w) {Z : ℕ}
    (hZ : Z < 64) : ∃ j < 2 ^ k, cut n w (Z ||| (j <<< 6)) = r (col (Z ||| (j <<< 6))) := by
  obtain ⟨U, hU, cU⟩ := h.attained Z hZ
  set U' := U % 2 ^ n with hU'
  have h6 : 6 ≤ n := by omega
  have cU' : cut n w U' = r Z := by rw [hU', cut_mod, cU]
  have colU' : col U' = Z := by rw [hU', col_mod h6, hU]
  have lt : U' < 2 ^ n := Nat.mod_lt _ (by positivity)
  refine ⟨U' >>> 6, ?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    calc U' < 2 ^ n := lt
      _ = 2 ^ 6 * 2 ^ k := by rw [hn, pow_add]
  · have eq : Z ||| ((U' >>> 6) <<< 6) = U' := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hi : i < 6
      · have := testBit_col U' i
        rw [colU'] at this
        simp [hi, this]
      · have hZi : Z.testBit i = false := by
          apply Nat.testBit_eq_false_of_lt
          calc Z < 64 := hZ
            _ = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 6 + (i - 6) = i := by omega
        simp [hZi, show i ≥ 6 by omega, this]
    rw [eq, cU', colU']

theorem nodeOK_sound {n k : ℕ} (hn : n = 6 + k) {rT : List ℤ} {acc : Array (List ℕ)}
    (hacc : ∀ T ∈ acc, Obs n (rr rT) T) (nd : Node) (hok : nodeOK n k rT acc nd = true) :
    Obs n (rr rT) nd.T := by
  have h6 : 6 ≤ n := by omega
  cases nd with
  | leaf T ge le ze => exact leaf_sound h6 hok
  | close T U V p =>
    intro w h hT
    simp only [nodeOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hU, hV⟩, hsat⟩, hp⟩ := hok
    have cl := closure_step h (hT U hU) (hT V hV) (by simp only [rr]; exact_mod_cast hsat)
    refine premOK_sound hacc hp h hT ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact cl.1
    · exact cl.2
  | compl T U p =>
    intro w h hT
    simp only [nodeOK, Bool.and_eq_true, List.contains_iff_mem] at hok
    obtain ⟨hU, hp⟩ := hok
    refine premOK_sound hacc hp h hT ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu
    rw [cut_cmp n w h.symm, hT U hU, col_cmp h6, r_cmp h6 h (col_lt U)]
  | branch T Z ps =>
    intro w h hT
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
    obtain ⟨⟨hZ, hlen⟩, hall⟩ := hok
    obtain ⟨j, hj, cj⟩ := branch_cover hn h hZ
    have hj' := hall j hj
    have hlt : j < ps.length := by rw [hlen]; exact hj
    rw [List.getElem?_eq_getElem hlt] at hj'
    refine premOK_sound hacc hj' h hT ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu; exact cj
  | symm T pT pI p =>
    subst hn
    intro w h hT
    simp only [nodeOK, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨hpT, hpI⟩, hAut⟩, hmatch⟩ := hok
    split at hmatch
    · rename_i T' hT'
      have hm : T' ∈ acc := Array.mem_of_getElem? hT'
      have hw' := realizes_pullback_perm hpT hpI hAut h
      have hAut' : ∀ Z < 64, rr rT (permMask 6 pT [] Z) = rr rT Z := by
        simp only [permAutOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hAut
        intro Z hZ; simp only [rr]; rw [hAut Z hZ]
      apply hacc T' hm _ hw'
      intro u hu
      have hall := List.all_eq_true.1 hmatch u hu
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hall
      rw [cut_pullback_perm hpT hpI w u]
      have hcol : rr rT (col (permMask (6 + k) pT pI u)) = rr rT (col u) := by
        rw [col_permMask hpT hpI u, hAut' (col u) (col_lt u)]
      rcases hall with h1 | h2
      · rw [hT _ h1, hcol]
      · rw [← cut_cmp (6 + k) w h.symm (permMask (6 + k) pT pI u), hT _ h2,
            col_cmp (by omega), r_cmp (by omega) h (col_lt _), hcol]
    · exact absurd hmatch (by simp)

theorem run_sound {n k : ℕ} (hn : n = 6 + k) {rT : List ℤ} :
    ∀ (L : List Node) (acc acc' : Array (List ℕ)), (∀ T ∈ acc, Obs n (rr rT) T) →
      run n k rT L acc = some acc' → ∀ T ∈ acc', Obs n (rr rT) T
  | [], acc, acc', hacc, hr => by
    simp only [run, Option.some.injEq] at hr; subst hr; exact hacc
  | nd :: L, acc, acc', hacc, hr => by
    simp only [run] at hr
    split at hr
    · rename_i hok
      refine run_sound hn L _ acc' ?_ hr
      intro T hT
      rcases Array.mem_push.1 hT with h1 | rfl
      · exact hacc T h1
      · exact nodeOK_sound hn hacc nd hok
    · exact absurd hr (by simp)

/-! ## 7. From the bipartition problem to the internal form, and the final theorem (over `ℝ`) -/

/-- The table is the complete symmetric extension of a bipartition vector. -/
def TableOK (rT : List ℤ) : Prop :=
  rT.getD 0 0 = 0 ∧ rT.getD 63 0 = 0 ∧ ∀ Z < 64, rT.getD (Z ^^^ 63) 0 = rT.getD Z 0

lemma xor63_facts : ∀ Z < 64, 32 ≤ Z → Z ≠ 63 → 0 < Z ^^^ 63 ∧ Z ^^^ 63 < 32 := by decide

theorem bip_to_full {n : ℕ} (hn : 6 ≤ n) {rT : List ℤ} (ht : TableOK rT) {w : ℕ → ℕ → ℝ}
    (h : RealizesBip n (rr rT) w) : Realizes n (rr rT) w := by
  obtain ⟨t0, t63, tc⟩ := ht
  have rc : ∀ Z < 64, rr rT (Z ^^^ 63) = rr rT Z := fun Z hZ => by simp only [rr]; rw [tc Z hZ]
  have xx : ∀ Z : ℕ, Z ^^^ 63 ^^^ 63 = Z := fun Z => by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  refine ⟨h.nonneg, h.symm, ?_, ?_⟩
  · intro U
    have hZ := col_lt U
    rcases Nat.lt_or_ge (col U) 32 with hlo | hhi
    · rcases Nat.eq_zero_or_pos (col U) with h0 | hpos
      · rw [h0]; simp only [rr, t0]; push_cast; exact cut_nonneg n w h.nonneg U
      · exact h.lower _ hpos hlo U rfl
    · by_cases h63 : col U = 63
      · rw [h63]; simp only [rr, t63]; push_cast; exact cut_nonneg n w h.nonneg U
      · obtain ⟨p, q⟩ := xor63_facts _ hZ hhi h63
        have := h.lower _ p q (cmp n U) (by rw [col_cmp hn])
        rw [rc _ hZ, cut_cmp n w h.symm] at this
        exact this
  · intro Z hZ
    rcases Nat.lt_or_ge Z 32 with hlo | hhi
    · rcases Nat.eq_zero_or_pos Z with h0 | hpos
      · refine ⟨0, by simp [col, h0], ?_⟩
        subst h0
        have : cut n w 0 = 0 := by simp [cut, ind]
        rw [this]; simp only [rr, t0]; push_cast; rfl
      · exact h.attained _ hpos hlo
    · by_cases h63 : Z = 63
      · refine ⟨2 ^ n - 1, ?_, ?_⟩
        · apply Nat.eq_of_testBit_eq; intro i
          rw [testBit_col, Nat.testBit_two_pow_sub_one, h63, testBit_63]
          by_cases hi : i < 6
          · have : i < n := by omega
            simp [hi, this]
          · simp [hi]
        · subst h63
          simp only [rr, t63]; push_cast
          unfold cut
          refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
          rw [mem_range] at hy
          simp [ind, Nat.testBit_two_pow_sub_one, hy]
      · obtain ⟨p, q⟩ := xor63_facts _ hZ hhi h63
        obtain ⟨V, hV, cV⟩ := h.attained _ p q
        refine ⟨cmp n V, by rw [col_cmp hn, hV, xx], ?_⟩
        rw [cut_cmp n w h.symm, cV, rc _ hZ]

/-- Scaling over `ℝ`: a realization of `t • r` gives one of `r`. -/
theorem bip_scale {n : ℕ} {r : ℕ → ℝ} {w : ℕ → ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (h : RealizesBip n (fun Z => t * r Z) w) : RealizesBip n r (fun x y => w x y / t) := by
  have cs : ∀ U, cut n (fun x y => w x y / t) U = cut n w U / t := by
    intro U; unfold cut; rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  refine ⟨fun x y => div_nonneg (h.nonneg x y) ht.le, fun x y => by simp only [h.symm x y], ?_, ?_⟩
  · intro X p q U hU
    rw [cs, le_div_iff₀ ht, mul_comm]
    exact h.lower X p q U hU
  · intro X p q
    obtain ⟨U, hU, cU⟩ := h.attained X p q
    refine ⟨U, hU, ?_⟩
    rw [cs, cU, mul_div_cancel_left₀ _ ht.ne']

/-- **Certificate soundness over `ℝ`.** If `run` accepts the certificate and the empty tight list is
among the proven ones, no symmetric nonnegative **real** weighting of `6 + k` vertices (terminals
`0..5`) realizes any positive **real** multiple of `r` on the 31 bipartitions. -/
theorem no_realization {k : ℕ} {rT : List ℤ} (ht : TableOK rT) (L : List Node) (acc : Array (List ℕ))
    (hrun : run (6 + k) k rT L #[] = some acc) (hroot : [] ∈ acc) :
    ∀ t : ℝ, 0 < t → ∀ w, ¬ RealizesBip (6 + k) (fun Z => t * rr rT Z) w := by
  intro t htp w hw
  have h1 := bip_scale htp hw
  have h2 := bip_to_full (by omega) ht h1
  have := run_sound rfl L #[] acc (by simp) hrun [] hroot
  exact this _ h2 (by simp [Tight])

/-- Accept a certificate: `run` succeeds and proves the empty tight list. -/
def accept (k : ℕ) (rT : List ℤ) (L : List Node) : Bool :=
  match run (6 + k) k rT L #[] with
  | some acc => acc.contains []
  | none => false

theorem no_realization_of_accept {k : ℕ} {rT : List ℤ} (ht : TableOK rT) (L : List Node)
    (h : accept k rT L = true) : ∀ t : ℝ, 0 < t → ∀ w, ¬ RealizesBip (6 + k) (fun Z => t * rr rT Z) w := by
  unfold accept at h
  split at h
  · rename_i acc hacc
    exact no_realization ht L acc hacc (Array.contains_iff_mem.1 h)
  · exact absurd h (by simp)

/-- Accept an ICNF certificate: `run` succeeds and proves a subset of the six singleton cuts
`icnfRoot = [1, 2, 4, 8, 16, 32]`. By Theorem EI-063.1 (`icnf_exists`), this suffices to refute
all realizations on `6 + k` vertices over `ℝ`. -/
def acceptICNF (k : ℕ) (rT : List ℤ) (L : List Node) : Bool :=
  match run (6 + k) k rT L #[] with
  | some acc => acc.any (fun T => T.all (fun u => icnfRoot.contains u))
  | none => false

theorem no_realization_icnf {k : ℕ} {rT : List ℤ} (ht : TableOK rT) (L : List Node)
    (acc : Array (List ℕ)) (hrun : run (6 + k) k rT L #[] = some acc)
    {T : List ℕ} (hT : T ∈ acc) (hsub : ∀ u ∈ T, u ∈ icnfRoot) :
    ∀ t : ℝ, 0 < t → ∀ w, ¬ RealizesBip (6 + k) (fun Z => t * rr rT Z) w := by
  intro t htp w hw
  have h1 := bip_scale htp hw
  have h2 := bip_to_full (by omega) ht h1
  obtain ⟨w', hw', htight⟩ := icnf_exists (by omega) h2
  have hobs := run_sound rfl L #[] acc (by simp) hrun T hT
  exact hobs w' hw' (fun u hu => htight u (hsub u hu))

theorem no_realization_icnf_of_accept {k : ℕ} {rT : List ℤ} (ht : TableOK rT) (L : List Node)
    (h : acceptICNF k rT L = true) :
    ∀ t : ℝ, 0 < t → ∀ w, ¬ RealizesBip (6 + k) (fun Z => t * rr rT Z) w := by
  unfold acceptICNF at h
  split at h
  · rename_i acc hacc
    rw [Array.any_eq_true] at h
    obtain ⟨i, hi, hsub⟩ := h
    simp only [List.all_eq_true, List.contains_iff_mem] at hsub
    exact no_realization_icnf ht L acc hacc (Array.getElem_mem hi) hsub
  · exact absurd h (by simp)

/-! ## 8. Kernel-checked Controls (positive & negative) -/

/-- Negative control 1: a leaf with zero RHS is rejected. -/
theorem control_bad_leaf_rejected :
    leafOK 7 ((List.range 64).map fun _ => (0 : ℤ)) [] [(1, 1)] [] [] = false := by decide +kernel

/-- Negative control 2: a certificate missing the empty root is rejected. -/
theorem control_empty_cert_rejected :
    accept 1 ((List.range 64).map fun _ => (0 : ℤ)) [] = false := by decide +kernel

/-- Positive control: a 3-node certificate (`branch {0} -> branch {1} -> leaf`) refuting an
SA-violating target (`r({0}) = 1, r({1}) = 1, r({0,1}) = 3`) at `k = 0` is accepted. -/
theorem control_sa_violation_accepted :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 then 1
      else if Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 3
      else 0
    accept 0 rT [
      .leaf [1, 2] [(3, 1)] [(1, 1), (2, 1)] [],
      .branch [1] 2 [0],
      .branch [] 1 [1]
    ] = true := by decide +kernel

/-- Negative control 3: corrupting the same SA-violation target to satisfy SA (`r({0,1}) = 2`)
causes the identical 3-node certificate to be rejected. -/
theorem control_sa_violation_corrupted_rejected :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 then 1
      else if Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 2
      else 0
    accept 0 rT [
      .leaf [1, 2] [(3, 1)] [(1, 1), (2, 1)] [],
      .branch [1] 2 [0],
      .branch [] 1 [1]
    ] = false := by decide +kernel

/-- Positive control 2 (Phase XV `acceptICNF` + `.symm`): a 2-node ICNF + symmetry certificate
using terminal swap `(0 1)` refutes an SA-violating target at `k = 1`. -/
theorem control_icnf_symm_accepted :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 ∨ Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 3
      else 0
    acceptICNF 1 rT [
      .leaf [1, 2] [(3, 1)] [(1, 1), (2, 1)] [],
      .symm [1, 2, 4, 8, 16, 32] [1, 0, 2, 3, 4, 5] [0] 0
    ] = true := by decide +kernel

/-- Negative control 4 (Phase XV `.symm` bad `pT ∉ Aut(rT)`): swapping terminal `0 ↔ 2` when
`r({0}) = 1 ≠ 0 = r({2})` is rejected. -/
theorem control_symm_bad_pT_rejected :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 ∨ Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 3
      else 0
    acceptICNF 1 rT [
      .leaf [1, 2] [(3, 1)] [(1, 1), (2, 1)] [],
      .symm [1, 2, 4, 8, 16, 32] [2, 1, 0, 3, 4, 5] [0] 0
    ] = false := by decide +kernel

/-- Negative control 5 (Phase XV `.symm` non-bijective `pI`): duplicate interior image `[0, 0]`
for `k = 2` is rejected. -/
theorem control_symm_nonbij_pI_rejected :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 ∨ Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 3
      else 0
    acceptICNF 2 rT [
      .leaf [1, 2] [(3, 1)] [(1, 1), (2, 1)] [],
      .symm [1, 2, 4, 8, 16, 32] [1, 0, 2, 3, 4, 5] [0, 0] 0
    ] = false := by decide +kernel

/-- Negative control 6 (Phase XV `acceptICNF` missing singleton root): proving a non-singleton set
`[3]` without discharging `icnfRoot` is rejected. -/
theorem control_icnf_missing_root_rejected :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 ∨ Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 3
      else 0
    acceptICNF 1 rT [
      .leaf [1, 2, 3] [(3, 1)] [(1, 1), (2, 1)] []
    ] = false := by decide +kernel

/-- Negative control 7 (Phase XV `acceptICNF` corrupted `rT`): changing `r({0,1}) = 3 → 2` rejects
the identical ICNF + `.symm` certificate. -/
theorem control_icnf_corrupted_rT_rejected :
    let rT : List ℤ := (List.range 64).map fun Z =>
      if Z = 1 ∨ Z = 62 ∨ Z = 2 ∨ Z = 61 then 1
      else if Z = 3 ∨ Z = 60 then 2
      else 0
    acceptICNF 1 rT [
      .leaf [1, 2] [(3, 1)] [(1, 1), (2, 1)] [],
      .symm [1, 2, 4, 8, 16, 32] [1, 0, 2, 3, 4, 5] [0] 0
    ] = false := by decide +kernel

end Emergence.Reconstruction.EI065Cert
