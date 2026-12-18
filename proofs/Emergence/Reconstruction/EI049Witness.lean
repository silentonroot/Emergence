module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Emergence.Reconstruction

/-!
# EI-049: explicit two-vertex witness, T = 4 terminals (cycle 12)

Self-contained (Mathlib imports only). Namespace `EI049Witness`. Definitions `cut`, `leg`, `cost`,
`M`, `cost1`, `M1` are copied verbatim from `EI042Anchor.lean`.

## STATEMENT AUDIT
* Model (all weights `/997`, in `ℝ`): `P = (18424, 3738, 35038, 37975)`, `Q = (16343, 16807, 25143, 23067)`,
  `Bw = 9684`, `Lam i j` for `i < j`: 01: 3027, 02: 2580, 03: 2678, 12: 972, 13: 2832, 23: 251
  (entries with `i ≥ j` are `0` and never read by `cut`).
* One-vertex data: `S = (34767, 20545, 54052, 54913)`, `LamS = Lam` except `LamS 2 3 = 6380`.
* Control: `LamC = LamS` except `LamC 2 3 = 6381`.
* Partitions of `Fin 4` with ≥ 2 blocks are the 14 restricted-growth labellings `gabcd = ![a,b,c,d]`
  into `Fin m`, `m` = number of blocks (no empty labels).
* (1) `not_collapsed`: `∀ A : Fin 3, M .. g0012 < cost .. g0012 A A`.
* (2) `not_anchored_v1_a{a}` : `∀ B, M .. f < cost .. f (f a) B`;
      `not_anchored_v2_a{a}` : `∀ A, M .. f < cost .. f A (f a)`, explicit `f` each.
* (3) `one_vertex_{f}` : `M Lam P Q Bw f = M1 LamS S f` for each of the 14; conjunction `one_vertex_data`.
* Negative control `control_ne` : `M1 LamC S g0012 ≠ M Lam P Q Bw g0012`.
-/

open Finset

namespace EI049Witness

variable {T m : ℕ}

noncomputable def cut (lam : Fin T → Fin T → ℝ) (f : Fin T → Fin m) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ f i ≠ f j then lam i j else 0

noncomputable def leg (w : Fin T → ℝ) (f : Fin T → Fin m) (A : Fin m) : ℝ :=
  ∑ t, if f t ≠ A then w t else 0

noncomputable def cost (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (f : Fin T → Fin m) (A B : Fin m) : ℝ :=
  cut lam f + leg p f A + leg q f B + (if A ≠ B then b else 0)

noncomputable def M [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (fun AB : Fin m × Fin m => cost lam p q b f AB.1 AB.2)

noncomputable def cost1 (lam : Fin T → Fin T → ℝ) (s : Fin T → ℝ) (f : Fin T → Fin m)
    (B : Fin m) : ℝ :=
  cut lam f + leg s f B

noncomputable def M1 [NeZero m] (lam : Fin T → Fin T → ℝ) (s : Fin T → ℝ)
    (f : Fin T → Fin m) : ℝ :=
  univ.inf' univ_nonempty (cost1 lam s f)

/-! ### Generic evaluation lemmas -/

theorem M_eq_of [NeZero m] (lam : Fin T → Fin T → ℝ) (p q : Fin T → ℝ) (b : ℝ)
    (f : Fin T → Fin m) (c : ℝ) (A0 B0 : Fin m) (h0 : cost lam p q b f A0 B0 = c)
    (h : ∀ A B, c ≤ cost lam p q b f A B) : M lam p q b f = c := by
  unfold M
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun AB _ => h AB.1 AB.2)
  rw [← h0]
  exact Finset.inf'_le (fun AB : Fin m × Fin m => cost lam p q b f AB.1 AB.2)
    (Finset.mem_univ (A0, B0))

theorem M1_eq_of [NeZero m] (lam : Fin T → Fin T → ℝ) (s : Fin T → ℝ) (f : Fin T → Fin m)
    (c : ℝ) (B0 : Fin m) (h0 : cost1 lam s f B0 = c) (h : ∀ B, c ≤ cost1 lam s f B) :
    M1 lam s f = c := by
  unfold M1
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun B _ => h B)
  rw [← h0]
  exact Finset.inf'_le _ (Finset.mem_univ B0)

theorem cut_four (lam : Fin 4 → Fin 4 → ℝ) (f : Fin 4 → Fin m) :
    cut lam f = (if f 0 ≠ f 1 then lam 0 1 else 0) + (if f 0 ≠ f 2 then lam 0 2 else 0) +
      (if f 0 ≠ f 3 then lam 0 3 else 0) + (if f 1 ≠ f 2 then lam 1 2 else 0) +
      (if f 1 ≠ f 3 then lam 1 3 else 0) + (if f 2 ≠ f 3 then lam 2 3 else 0) := by
  simp [cut, Fin.sum_univ_four]
  ring

theorem leg_four (w : Fin 4 → ℝ) (f : Fin 4 → Fin m) (A : Fin m) :
    leg w f A = (if f 0 ≠ A then w 0 else 0) + (if f 1 ≠ A then w 1 else 0) +
      (if f 2 ≠ A then w 2 else 0) + (if f 3 ≠ A then w 3 else 0) := by
  simp [leg, Fin.sum_univ_four]

/-! ### The model -/

noncomputable def P : Fin 4 → ℝ := ![18424/997, 3738/997, 35038/997, 37975/997]
noncomputable def Q : Fin 4 → ℝ := ![16343/997, 16807/997, 25143/997, 23067/997]
noncomputable def Bw : ℝ := 9684/997
noncomputable def S : Fin 4 → ℝ := ![34767/997, 20545/997, 54052/997, 54913/997]
noncomputable def Lam : Fin 4 → Fin 4 → ℝ :=
  ![![0, 3027/997, 2580/997, 2678/997],
    ![0, 0, 972/997, 2832/997],
    ![0, 0, 0, 251/997],
    ![0, 0, 0, 0]]
noncomputable def LamS : Fin 4 → Fin 4 → ℝ :=
  ![![0, 3027/997, 2580/997, 2678/997],
    ![0, 0, 972/997, 2832/997],
    ![0, 0, 0, 6380/997],
    ![0, 0, 0, 0]]
noncomputable def LamC : Fin 4 → Fin 4 → ℝ :=
  ![![0, 3027/997, 2580/997, 2678/997],
    ![0, 0, 972/997, 2832/997],
    ![0, 0, 0, 6381/997],
    ![0, 0, 0, 0]]

def g0001 : Fin 4 → Fin 2 := ![0, 0, 0, 1]
def g0010 : Fin 4 → Fin 2 := ![0, 0, 1, 0]
def g0011 : Fin 4 → Fin 2 := ![0, 0, 1, 1]
def g0012 : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def g0100 : Fin 4 → Fin 2 := ![0, 1, 0, 0]
def g0101 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
def g0102 : Fin 4 → Fin 3 := ![0, 1, 0, 2]
def g0110 : Fin 4 → Fin 2 := ![0, 1, 1, 0]
def g0111 : Fin 4 → Fin 2 := ![0, 1, 1, 1]
def g0112 : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def g0120 : Fin 4 → Fin 3 := ![0, 1, 2, 0]
def g0121 : Fin 4 → Fin 3 := ![0, 1, 2, 1]
def g0122 : Fin 4 → Fin 3 := ![0, 1, 2, 2]
def g0123 : Fin 4 → Fin 4 := ![0, 1, 2, 3]

theorem cut_g0001 : cut Lam g0001 = (5761/997 : ℝ) := by
  norm_num [cut_four, g0001, Lam]

theorem cutS_g0001 : cut LamS g0001 = (11890/997 : ℝ) := by
  norm_num [cut_four, g0001, LamS]

theorem M_g0001 : M Lam P Q Bw g0001 = (66803/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0001 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0001]; norm_num [leg_four, g0001, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0001]; norm_num [leg_four, g0001, P, Q, Bw])

theorem M1_g0001 : M1 LamS S g0001 = (66803/997 : ℝ) := by
  refine M1_eq_of LamS S g0001 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0001]; norm_num [leg_four, g0001, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0001]; norm_num [leg_four, g0001, S])

theorem one_vertex_g0001 : M Lam P Q Bw g0001 = M1 LamS S g0001 := by
  rw [M_g0001, M1_g0001]

theorem cut_g0010 : cut Lam g0010 = (3803/997 : ℝ) := by
  norm_num [cut_four, g0010, Lam]

theorem cutS_g0010 : cut LamS g0010 = (9932/997 : ℝ) := by
  norm_num [cut_four, g0010, LamS]

theorem M_g0010 : M Lam P Q Bw g0010 = (63984/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0010 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0010]; norm_num [leg_four, g0010, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0010]; norm_num [leg_four, g0010, P, Q, Bw])

theorem M1_g0010 : M1 LamS S g0010 = (63984/997 : ℝ) := by
  refine M1_eq_of LamS S g0010 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0010]; norm_num [leg_four, g0010, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0010]; norm_num [leg_four, g0010, S])

theorem one_vertex_g0010 : M Lam P Q Bw g0010 = M1 LamS S g0010 := by
  rw [M_g0010, M1_g0010]

theorem cut_g0011 : cut Lam g0011 = (9062/997 : ℝ) := by
  norm_num [cut_four, g0011, Lam]

theorem cutS_g0011 : cut LamS g0011 = (9062/997 : ℝ) := by
  norm_num [cut_four, g0011, LamS]

theorem M_g0011 : M Lam P Q Bw g0011 = (64374/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0011 _ 1 1 ?_ ?_
  · (simp only [cost, cut_g0011]; norm_num [leg_four, g0011, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0011]; norm_num [leg_four, g0011, P, Q, Bw])

theorem M1_g0011 : M1 LamS S g0011 = (64374/997 : ℝ) := by
  refine M1_eq_of LamS S g0011 _ 1 ?_ ?_
  · (simp only [cost1, cutS_g0011]; norm_num [leg_four, g0011, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0011]; norm_num [leg_four, g0011, S])

theorem one_vertex_g0011 : M Lam P Q Bw g0011 = M1 LamS S g0011 := by
  rw [M_g0011, M1_g0011]

theorem cut_g0012 : cut Lam g0012 = (9313/997 : ℝ) := by
  norm_num [cut_four, g0012, Lam]

theorem cutS_g0012 : cut LamS g0012 = (15442/997 : ℝ) := by
  norm_num [cut_four, g0012, LamS]

theorem M_g0012 : M Lam P Q Bw g0012 = (124407/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0012 _ 2 0 ?_ ?_
  · (simp only [cost, cut_g0012]; norm_num [leg_four, g0012, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0012]; norm_num [leg_four, g0012, P, Q, Bw])

theorem M1_g0012 : M1 LamS S g0012 = (124407/997 : ℝ) := by
  refine M1_eq_of LamS S g0012 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0012]; norm_num [leg_four, g0012, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0012]; norm_num [leg_four, g0012, S])

theorem one_vertex_g0012 : M Lam P Q Bw g0012 = M1 LamS S g0012 := by
  rw [M_g0012, M1_g0012]

theorem cut_g0100 : cut Lam g0100 = (6831/997 : ℝ) := by
  norm_num [cut_four, g0100, Lam]

theorem cutS_g0100 : cut LamS g0100 = (6831/997 : ℝ) := by
  norm_num [cut_four, g0100, LamS]

theorem M_g0100 : M Lam P Q Bw g0100 = (27376/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0100 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0100]; norm_num [leg_four, g0100, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0100]; norm_num [leg_four, g0100, P, Q, Bw])

theorem M1_g0100 : M1 LamS S g0100 = (27376/997 : ℝ) := by
  refine M1_eq_of LamS S g0100 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0100]; norm_num [leg_four, g0100, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0100]; norm_num [leg_four, g0100, S])

theorem one_vertex_g0100 : M Lam P Q Bw g0100 = M1 LamS S g0100 := by
  rw [M_g0100, M1_g0100]

theorem cut_g0101 : cut Lam g0101 = (6928/997 : ℝ) := by
  norm_num [cut_four, g0101, Lam]

theorem cutS_g0101 : cut LamS g0101 = (13057/997 : ℝ) := by
  norm_num [cut_four, g0101, LamS]

theorem M_g0101 : M Lam P Q Bw g0101 = (88515/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0101 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0101]; norm_num [leg_four, g0101, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0101]; norm_num [leg_four, g0101, P, Q, Bw])

theorem M1_g0101 : M1 LamS S g0101 = (88515/997 : ℝ) := by
  refine M1_eq_of LamS S g0101 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0101]; norm_num [leg_four, g0101, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0101]; norm_num [leg_four, g0101, S])

theorem one_vertex_g0101 : M Lam P Q Bw g0101 = M1 LamS S g0101 := by
  rw [M_g0101, M1_g0101]

theorem cut_g0102 : cut Lam g0102 = (9760/997 : ℝ) := by
  norm_num [cut_four, g0102, Lam]

theorem cutS_g0102 : cut LamS g0102 = (15889/997 : ℝ) := by
  norm_num [cut_four, g0102, LamS]

theorem M_g0102 : M Lam P Q Bw g0102 = (91347/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0102 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0102]; norm_num [leg_four, g0102, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0102]; norm_num [leg_four, g0102, P, Q, Bw])

theorem M1_g0102 : M1 LamS S g0102 = (91347/997 : ℝ) := by
  refine M1_eq_of LamS S g0102 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0102]; norm_num [leg_four, g0102, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0102]; norm_num [leg_four, g0102, S])

theorem one_vertex_g0102 : M Lam P Q Bw g0102 = M1 LamS S g0102 := by
  rw [M_g0102, M1_g0102]

theorem cut_g0110 : cut Lam g0110 = (8690/997 : ℝ) := by
  norm_num [cut_four, g0110, Lam]

theorem cutS_g0110 : cut LamS g0110 = (14819/997 : ℝ) := by
  norm_num [cut_four, g0110, LamS]

theorem M_g0110 : M Lam P Q Bw g0110 = (89416/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0110 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0110]; norm_num [leg_four, g0110, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0110]; norm_num [leg_four, g0110, P, Q, Bw])

theorem M1_g0110 : M1 LamS S g0110 = (89416/997 : ℝ) := by
  refine M1_eq_of LamS S g0110 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0110]; norm_num [leg_four, g0110, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0110]; norm_num [leg_four, g0110, S])

theorem one_vertex_g0110 : M Lam P Q Bw g0110 = M1 LamS S g0110 := by
  rw [M_g0110, M1_g0110]

theorem cut_g0111 : cut Lam g0111 = (8285/997 : ℝ) := by
  norm_num [cut_four, g0111, Lam]

theorem cutS_g0111 : cut LamS g0111 = (8285/997 : ℝ) := by
  norm_num [cut_four, g0111, LamS]

theorem M_g0111 : M Lam P Q Bw g0111 = (43052/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0111 _ 1 1 ?_ ?_
  · (simp only [cost, cut_g0111]; norm_num [leg_four, g0111, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0111]; norm_num [leg_four, g0111, P, Q, Bw])

theorem M1_g0111 : M1 LamS S g0111 = (43052/997 : ℝ) := by
  refine M1_eq_of LamS S g0111 _ 1 ?_ ?_
  · (simp only [cost1, cutS_g0111]; norm_num [leg_four, g0111, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0111]; norm_num [leg_four, g0111, S])

theorem one_vertex_g0111 : M Lam P Q Bw g0111 = M1 LamS S g0111 := by
  rw [M_g0111, M1_g0111]

theorem cut_g0112 : cut Lam g0112 = (11368/997 : ℝ) := by
  norm_num [cut_four, g0112, Lam]

theorem cutS_g0112 : cut LamS g0112 = (17497/997 : ℝ) := by
  norm_num [cut_four, g0112, LamS]

theorem M_g0112 : M Lam P Q Bw g0112 = (107177/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0112 _ 1 1 ?_ ?_
  · (simp only [cost, cut_g0112]; norm_num [leg_four, g0112, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0112]; norm_num [leg_four, g0112, P, Q, Bw])

theorem M1_g0112 : M1 LamS S g0112 = (107177/997 : ℝ) := by
  refine M1_eq_of LamS S g0112 _ 1 ?_ ?_
  · (simp only [cost1, cutS_g0112]; norm_num [leg_four, g0112, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0112]; norm_num [leg_four, g0112, S])

theorem one_vertex_g0112 : M Lam P Q Bw g0112 = M1 LamS S g0112 := by
  rw [M_g0112, M1_g0112]

theorem cut_g0120 : cut Lam g0120 = (9662/997 : ℝ) := by
  norm_num [cut_four, g0120, Lam]

theorem cutS_g0120 : cut LamS g0120 = (15791/997 : ℝ) := by
  norm_num [cut_four, g0120, LamS]

theorem M_g0120 : M Lam P Q Bw g0120 = (90388/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0120 _ 0 0 ?_ ?_
  · (simp only [cost, cut_g0120]; norm_num [leg_four, g0120, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0120]; norm_num [leg_four, g0120, P, Q, Bw])

theorem M1_g0120 : M1 LamS S g0120 = (90388/997 : ℝ) := by
  refine M1_eq_of LamS S g0120 _ 0 ?_ ?_
  · (simp only [cost1, cutS_g0120]; norm_num [leg_four, g0120, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0120]; norm_num [leg_four, g0120, S])

theorem one_vertex_g0120 : M Lam P Q Bw g0120 = M1 LamS S g0120 := by
  rw [M_g0120, M1_g0120]

theorem cut_g0121 : cut Lam g0121 = (9508/997 : ℝ) := by
  norm_num [cut_four, g0121, Lam]

theorem cutS_g0121 : cut LamS g0121 = (15637/997 : ℝ) := by
  norm_num [cut_four, g0121, LamS]

theorem M_g0121 : M Lam P Q Bw g0121 = (104456/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0121 _ 1 1 ?_ ?_
  · (simp only [cost, cut_g0121]; norm_num [leg_four, g0121, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0121]; norm_num [leg_four, g0121, P, Q, Bw])

theorem M1_g0121 : M1 LamS S g0121 = (104456/997 : ℝ) := by
  refine M1_eq_of LamS S g0121 _ 1 ?_ ?_
  · (simp only [cost1, cutS_g0121]; norm_num [leg_four, g0121, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0121]; norm_num [leg_four, g0121, S])

theorem one_vertex_g0121 : M Lam P Q Bw g0121 = M1 LamS S g0121 := by
  rw [M_g0121, M1_g0121]

theorem cut_g0122 : cut Lam g0122 = (12089/997 : ℝ) := by
  norm_num [cut_four, g0122, Lam]

theorem cutS_g0122 : cut LamS g0122 = (12089/997 : ℝ) := by
  norm_num [cut_four, g0122, LamS]

theorem M_g0122 : M Lam P Q Bw g0122 = (67401/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0122 _ 2 2 ?_ ?_
  · (simp only [cost, cut_g0122]; norm_num [leg_four, g0122, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0122]; norm_num [leg_four, g0122, P, Q, Bw])

theorem M1_g0122 : M1 LamS S g0122 = (67401/997 : ℝ) := by
  refine M1_eq_of LamS S g0122 _ 2 ?_ ?_
  · (simp only [cost1, cutS_g0122]; norm_num [leg_four, g0122, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0122]; norm_num [leg_four, g0122, S])

theorem one_vertex_g0122 : M Lam P Q Bw g0122 = M1 LamS S g0122 := by
  rw [M_g0122, M1_g0122]

theorem cut_g0123 : cut Lam g0123 = (12340/997 : ℝ) := by
  norm_num [cut_four, g0123, Lam]

theorem cutS_g0123 : cut LamS g0123 = (18469/997 : ℝ) := by
  norm_num [cut_four, g0123, LamS]

theorem M_g0123 : M Lam P Q Bw g0123 = (127833/997 : ℝ) := by
  refine M_eq_of Lam P Q Bw g0123 _ 3 3 ?_ ?_
  · (simp only [cost, cut_g0123]; norm_num [leg_four, g0123, P, Q, Bw])
  · intro A B
    fin_cases A <;> fin_cases B <;> (simp only [cost, cut_g0123]; norm_num [leg_four, g0123, P, Q, Bw])

theorem M1_g0123 : M1 LamS S g0123 = (127833/997 : ℝ) := by
  refine M1_eq_of LamS S g0123 _ 3 ?_ ?_
  · (simp only [cost1, cutS_g0123]; norm_num [leg_four, g0123, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutS_g0123]; norm_num [leg_four, g0123, S])

theorem one_vertex_g0123 : M Lam P Q Bw g0123 = M1 LamS S g0123 := by
  rw [M_g0123, M1_g0123]

/-- (3) all 14 partitions of `Fin 4` into ≥ 2 blocks. -/
theorem one_vertex_data : M Lam P Q Bw g0001 = M1 LamS S g0001 ∧ M Lam P Q Bw g0010 = M1 LamS S g0010 ∧ M Lam P Q Bw g0011 = M1 LamS S g0011 ∧ M Lam P Q Bw g0012 = M1 LamS S g0012 ∧ M Lam P Q Bw g0100 = M1 LamS S g0100 ∧ M Lam P Q Bw g0101 = M1 LamS S g0101 ∧ M Lam P Q Bw g0102 = M1 LamS S g0102 ∧ M Lam P Q Bw g0110 = M1 LamS S g0110 ∧ M Lam P Q Bw g0111 = M1 LamS S g0111 ∧ M Lam P Q Bw g0112 = M1 LamS S g0112 ∧ M Lam P Q Bw g0120 = M1 LamS S g0120 ∧ M Lam P Q Bw g0121 = M1 LamS S g0121 ∧ M Lam P Q Bw g0122 = M1 LamS S g0122 ∧ M Lam P Q Bw g0123 = M1 LamS S g0123 := by
  exact ⟨one_vertex_g0001, one_vertex_g0010, one_vertex_g0011, one_vertex_g0012, one_vertex_g0100, one_vertex_g0101, one_vertex_g0102, one_vertex_g0110, one_vertex_g0111, one_vertex_g0112, one_vertex_g0120, one_vertex_g0121, one_vertex_g0122, one_vertex_g0123⟩

/-- (1) not collapsed at the partition {0,1 | 2 | 3}. -/
theorem not_collapsed : ∀ A : Fin 3, M Lam P Q Bw g0012 < cost Lam P Q Bw g0012 A A := by
  intro A
  rw [M_g0012]
  fin_cases A <;> (simp only [cost, cut_g0012]; norm_num [leg_four, g0012, P, Q, Bw])

/-- (2) v1 not anchored at terminal 0. -/
theorem not_anchored_v1_a0 : ∀ B : Fin 2, M Lam P Q Bw g0111 < cost Lam P Q Bw g0111 (g0111 0) B := by
  intro X
  rw [M_g0111]
  fin_cases X <;> (simp only [cost, cut_g0111]; norm_num [leg_four, g0111, P, Q, Bw])

/-- (2) v1 not anchored at terminal 1. -/
theorem not_anchored_v1_a1 : ∀ B : Fin 2, M Lam P Q Bw g0100 < cost Lam P Q Bw g0100 (g0100 1) B := by
  intro X
  rw [M_g0100]
  fin_cases X <;> (simp only [cost, cut_g0100]; norm_num [leg_four, g0100, P, Q, Bw])

/-- (2) v1 not anchored at terminal 2. -/
theorem not_anchored_v1_a2 : ∀ B : Fin 2, M Lam P Q Bw g0010 < cost Lam P Q Bw g0010 (g0010 2) B := by
  intro X
  rw [M_g0010]
  fin_cases X <;> (simp only [cost, cut_g0010]; norm_num [leg_four, g0010, P, Q, Bw])

/-- (2) v1 not anchored at terminal 3. -/
theorem not_anchored_v1_a3 : ∀ B : Fin 2, M Lam P Q Bw g0001 < cost Lam P Q Bw g0001 (g0001 3) B := by
  intro X
  rw [M_g0001]
  fin_cases X <;> (simp only [cost, cut_g0001]; norm_num [leg_four, g0001, P, Q, Bw])

/-- (2) v2 not anchored at terminal 0. -/
theorem not_anchored_v2_a0 : ∀ A : Fin 2, M Lam P Q Bw g0111 < cost Lam P Q Bw g0111 A (g0111 0) := by
  intro X
  rw [M_g0111]
  fin_cases X <;> (simp only [cost, cut_g0111]; norm_num [leg_four, g0111, P, Q, Bw])

/-- (2) v2 not anchored at terminal 1. -/
theorem not_anchored_v2_a1 : ∀ A : Fin 2, M Lam P Q Bw g0100 < cost Lam P Q Bw g0100 A (g0100 1) := by
  intro X
  rw [M_g0100]
  fin_cases X <;> (simp only [cost, cut_g0100]; norm_num [leg_four, g0100, P, Q, Bw])

/-- (2) v2 not anchored at terminal 2. -/
theorem not_anchored_v2_a2 : ∀ A : Fin 2, M Lam P Q Bw g0010 < cost Lam P Q Bw g0010 A (g0010 2) := by
  intro X
  rw [M_g0010]
  fin_cases X <;> (simp only [cost, cut_g0010]; norm_num [leg_four, g0010, P, Q, Bw])

/-- (2) v2 not anchored at terminal 3. -/
theorem not_anchored_v2_a3 : ∀ A : Fin 2, M Lam P Q Bw g0001 < cost Lam P Q Bw g0001 A (g0001 3) := by
  intro X
  rw [M_g0001]
  fin_cases X <;> (simp only [cost, cut_g0001]; norm_num [leg_four, g0001, P, Q, Bw])

theorem cutC_g0012 : cut LamC g0012 = (15443/997 : ℝ) := by
  norm_num [cut_four, g0012, LamC]

theorem M1C_g0012 : M1 LamC S g0012 = (124408/997 : ℝ) := by
  refine M1_eq_of LamC S g0012 _ 0 ?_ ?_
  · (simp only [cost1, cutC_g0012]; norm_num [leg_four, g0012, S])
  · intro B
    fin_cases B <;> (simp only [cost1, cutC_g0012]; norm_num [leg_four, g0012, S])

/-- Negative control: with `LamC 2 3 = 6381/997` the one-vertex data fail at `g0012`. -/
theorem control_ne : M1 LamC S g0012 ≠ M Lam P Q Bw g0012 := by
  rw [M1C_g0012, M_g0012]
  norm_num

end EI049Witness

end Emergence.Reconstruction
