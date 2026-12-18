module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Q4b: a checked certificate format for six-terminal realizations

**The model.** The model is the complete graph on 6 terminals and `k` interior vertices.
Vertices are natural numbers:

* 0–4 are the parties A–E and 5 is the purifier O;
* `6, …, 5 + k` are the interior vertices.

The edges are `pairs k`, the pairs `(u, v)` with `u < v < 6 + k`. A weighting is any
`w : ℕ → ℕ → ℝ`, of which only the values `w u v` with `(u, v) ∈ pairs k` are used.

**Cuts and entropies.** For a split `X` of the parties and an interior assignment `B < 2 ^ k`:

* a vertex lies on side 1 if it is a terminal in `X`, or the interior vertex `6 + j` when bit
  `j` of `B` is set;
* `cut k X B w` is the total weight of the edges between the two sides.

`Realizes k S w` says that `w ≥ 0` and that, for each of the 31 splits `X`, the minimum of the
cut over all `B` equals `S X`. This is the minimum-cut entropy, with the interior vertices
free.

**Certificates.** `checkNode` is a Boolean checker for a search tree.

* *Empty node.* A sparse Farkas combination proves that no realization satisfies the node's
  equalities.
* *Point node.* For every edge, two bound certificates show that `w` takes one prescribed
  value on that edge.
* *Branch node.* The node branches on a split, over every assignment `B`.

`checkNode_sound` proves the checker sound: every realization agrees with one of the listed
points. Each ray file runs the checker with `decide +kernel`. -/

@[expose] public section

namespace Emergence.Reconstruction.Q4b

/-! ## The model -/

/-- The 31 splits: the nonempty subsets of the parties {0,…,4}, by size, then lexicographically.
This is the ordering of arXiv:1903.09148 and `experiments/reconstruction/q4/common.py`. -/
def splits : List (List ℕ) :=
  [[0], [1], [2], [3], [4],
   [0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [1, 4], [2, 3], [2, 4], [3, 4],
   [0, 1, 2], [0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4], [0, 3, 4], [1, 2, 3], [1, 2, 4],
   [1, 3, 4], [2, 3, 4],
   [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4], [0, 2, 3, 4], [1, 2, 3, 4], [0, 1, 2, 3, 4]]

/-- The edges of the complete graph on the vertices `0, …, 5 + k`: the pairs `u < v`. -/
def pairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (6 + k)).flatMap fun u => ((List.range (6 + k)).filter (u < ·)).map (u, ·)

/-- The side of vertex `u` for split `X` and interior assignment `B`. -/
def side (X : List ℕ) (B u : ℕ) : Bool :=
  if u < 6 then decide (u ∈ X) else B.testBit (u - 6)

/-- Whether edge `p` crosses the cut. -/
def crosses (X : List ℕ) (B : ℕ) (p : ℕ × ℕ) : Bool := side X B p.1 != side X B p.2

/-- The weight of the cut `(X, B)`. -/
def cut (k : ℕ) (X : List ℕ) (B : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ((pairs k).map fun p => if crosses X B p then w p.1 p.2 else 0).sum

/-- `w` is a realization of the entropy vector `S` (31 values, in the order of `splits`) with
`k` interior vertices: nonnegative weights, and for each split the minimum cut over the
interior assignments equals `S`. -/
def Realizes (k : ℕ) (S : List ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ p ∈ pairs k, 0 ≤ w p.1 p.2) ∧
  ∀ i < 31, (∀ B < 2 ^ k, ((S.getD i 0 : ℕ) : ℝ) ≤ cut k (splits.getD i []) B w) ∧
    ∃ B < 2 ^ k, cut k (splits.getD i []) B w = ((S.getD i 0 : ℕ) : ℝ)

/-- Relabel the interior vertices by `π`; terminals are fixed. -/
def liftV {k : ℕ} (π : Equiv.Perm (Fin k)) (u : ℕ) : ℕ :=
  if h : 6 ≤ u ∧ u < 6 + k then 6 + (π ⟨u - 6, by omega⟩ : ℕ) else u

/-- An exact rational weighting, given by numerators aligned with `pairs k` and a common
denominator. The table is read symmetrically. -/
def pval (k : ℕ) (xn : List ℤ) (p : ℕ × ℕ) : ℤ :=
  ((List.zip (pairs k) xn).lookup p).getD 0

/-- The real weighting given by a point `(numerators, denominator)`. -/
noncomputable def ptw (k : ℕ) (x : List ℤ × ℕ) (u v : ℕ) : ℝ :=
  (pval k x.1 (min u v, max u v) : ℝ) / (x.2 : ℝ)

/-! ## List lemmas -/

section Lists
variable {α β : Type*}

theorem lsum_le {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem lsum_congr {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a = g a) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem lsum_add (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_mul (l : List α) (c : ℝ) (f : α → ℝ) :
    c * (l.map f).sum = (l.map fun a => c * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

theorem lsum_div (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map f).sum / c = (l.map fun a => f a / c).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, add_div, ih]

theorem lsum_zero (l : List α) : (l.map fun _ => (0 : ℝ)).sum = 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp

theorem lsum_comm (l₁ : List α) (l₂ : List β) (f : α → β → ℝ) :
    (l₁.map fun a => (l₂.map (f a)).sum).sum = (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← lsum_add]

theorem lsum_cast (l : List α) (f : α → ℤ) :
    (((l.map f).sum : ℤ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- On a duplicate-free list, a sum of `c` times the indicator of `p` is `c` times its value. -/
theorem lsum_single [DecidableEq α] {l : List α} (hl : l.Nodup) {p : α} (hp : p ∈ l)
    (c : ℝ) (f : α → ℝ) :
    (l.map fun q => (if q = p then c else 0) * f q).sum = c * f p := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hap : a = p
    · subst hap
      have h0 : (l.map fun q => (if q = a then c else 0) * f q).sum = 0 := by
        rw [lsum_congr (g := fun _ => 0) fun q hq => by
          have hqa : q ≠ a := fun (h : q = a) => hl.1 (h ▸ hq)
          simp [hqa]]
        exact lsum_zero l
      rw [h0]
      simp
    · have hp' : p ∈ l := by
        rcases List.mem_cons.mp hp with h | h
        · exact absurd h.symm hap
        · exact h
      rw [ih hl.2 hp']
      simp [hap]

end Lists

/-! ## Bound certificates -/

/-- A row `(i, B, y)` puts multiplier `y` on the cut `(splits[i], B)`. -/
abbrev Row := ℕ × ℕ × ℤ

/-- A row is admissible under the equalities `F` if its multiplier is nonnegative, or its cut
is one of the equalities. -/
def rowOk (k : ℕ) (F : List (ℕ × ℕ)) (r : Row) : Bool :=
  decide (r.1 < 31) && decide (r.2.1 < 2 ^ k) && (decide (0 ≤ r.2.2) || decide ((r.1, r.2.1) ∈ F))

/-- The coefficient of edge `p` in the combination `Σ y · cut`. -/
def gcoef (ys : List Row) (p : ℕ × ℕ) : ℤ :=
  (ys.map fun r => if crosses (splits.getD r.1 []) r.2.1 p then r.2.2 else 0).sum

/-- The right-hand side `Σ y · S` of the combination. -/
def beta (S : List ℕ) (ys : List Row) : ℤ :=
  (ys.map fun r => r.2.2 * ((S.getD r.1 0 : ℕ) : ℤ)).sum

/-- `ys` certifies `Σ_p c p · w p ≥ beta S ys` for every realization satisfying `F`. -/
def boundOk (k : ℕ) (F : List (ℕ × ℕ)) (c : ℕ × ℕ → ℤ) (ys : List Row) : Bool :=
  ys.all (rowOk k F) && (pairs k).all fun p => decide (gcoef ys p ≤ c p)

/-- The equalities `F` hold for `w`. -/
def SatEq (k : ℕ) (S : List ℕ) (F : List (ℕ × ℕ)) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ q ∈ F, cut k (splits.getD q.1 []) q.2 w = ((S.getD q.1 0 : ℕ) : ℝ)

theorem cut_comb (k : ℕ) (ys : List Row) (w : ℕ → ℕ → ℝ) :
    (ys.map fun r => (r.2.2 : ℝ) * cut k (splits.getD r.1 []) r.2.1 w).sum =
      ((pairs k).map fun p => (gcoef ys p : ℝ) * w p.1 p.2).sum := by
  unfold cut gcoef
  simp only [lsum_mul]
  rw [lsum_comm]
  refine lsum_congr fun p _ => ?_
  rw [lsum_cast, mul_comm, lsum_mul]
  refine lsum_congr fun r _ => ?_
  split_ifs <;> simp [mul_comm]

/-- Soundness of a bound certificate. -/
theorem boundOk_sound {k : ℕ} {S : List ℕ} {F : List (ℕ × ℕ)} {c : ℕ × ℕ → ℤ}
    {ys : List Row} (h : boundOk k F c ys = true) {w : ℕ → ℕ → ℝ} (hw : Realizes k S w)
    (hF : SatEq k S F w) :
    (beta S ys : ℝ) ≤ ((pairs k).map fun p => (c p : ℝ) * w p.1 p.2).sum := by
  simp only [boundOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hrows, hg⟩ := h
  have step1 : (beta S ys : ℝ) ≤
      (ys.map fun r => (r.2.2 : ℝ) * cut k (splits.getD r.1 []) r.2.1 w).sum := by
    unfold beta
    rw [lsum_cast]
    refine lsum_le fun r hr => ?_
    have hr' := hrows r hr
    simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr'
    obtain ⟨⟨hi, hB⟩, hy | hmem⟩ := hr'
    · have := (hw.2 r.1 hi).1 r.2.1 hB
      push_cast
      exact mul_le_mul_of_nonneg_left this (by exact_mod_cast hy)
    · rw [hF _ hmem]
      push_cast
      exact le_refl _
  rw [cut_comb] at step1
  refine step1.trans (lsum_le fun p hp => ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg p hp) (hw.1 p hp)

/-! ## Point and empty nodes -/

/-- The indicator coefficient vector `c · [q = p]`. -/
def unit (p : ℕ × ℕ) (c : ℤ) (q : ℕ × ℕ) : ℤ := if q = p then c else 0

/-- Bound certificates `(D₁, y₁), (D₂, y₂)` for edge `p` give `D₁ · w p ≥ β₁` and
`-D₂ · w p ≥ β₂`, and these pin `w p` to `a / d`. -/
def edgeOk (k : ℕ) (S : List ℕ) (F : List (ℕ × ℕ)) (p : ℕ × ℕ) (a : ℤ) (d : ℕ)
    (lo up : ℕ × List Row) : Bool :=
  decide (0 < lo.1) && decide (0 < up.1) &&
    boundOk k F (unit p lo.1) lo.2 && decide ((lo.1 : ℤ) * a ≤ beta S lo.2 * d) &&
    boundOk k F (unit p (-(up.1 : ℤ))) up.2 && decide (-(beta S up.2 * d) ≤ (up.1 : ℤ) * a)

/-- Point-node check: the realizations satisfying `F` are exactly pinned to `x` on every edge. -/
def pointOk (k : ℕ) (S : List ℕ) (F : List (ℕ × ℕ)) (x : List ℤ × ℕ)
    (bnds : List ((ℕ × ℕ) × (ℕ × List Row) × (ℕ × List Row))) : Bool :=
  decide (0 < x.2) && (pairs k).all fun p =>
    match bnds.lookup p with
    | some b => edgeOk k S F p (pval k x.1 p) x.2 b.1 b.2
    | none => false

theorem mem_pairs {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs k) : p.1 < p.2 := by
  unfold pairs at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨u, -, v, ⟨-, huv⟩, rfl⟩ := hp
  exact huv

theorem ptw_pair {k : ℕ} {x : List ℤ × ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs k) :
    ptw k x p.1 p.2 = (pval k x.1 p : ℝ) / x.2 := by
  have h := mem_pairs hp
  unfold ptw
  rw [min_eq_left h.le, max_eq_right h.le]

theorem edgeOk_sound {k : ℕ} {S : List ℕ} {F : List (ℕ × ℕ)} {p : ℕ × ℕ} {a : ℤ} {d : ℕ}
    {lo up : ℕ × List Row} (hnd : (pairs k).Nodup) (hp : p ∈ pairs k) (hd : 0 < d)
    (h : edgeOk k S F p a d lo up = true) {w : ℕ → ℕ → ℝ} (hw : Realizes k S w)
    (hF : SatEq k S F w) : w p.1 p.2 = (a : ℝ) / d := by
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hD1, hD2⟩, hb1⟩, hc1⟩, hb2⟩, hc2⟩ := h
  have e1 := boundOk_sound hb1 hw hF
  have e2 := boundOk_sound hb2 hw hF
  simp only [unit, Int.cast_ite, Int.cast_zero] at e1 e2
  rw [lsum_single hnd hp] at e1 e2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD1R : (0 : ℝ) < lo.1 := by exact_mod_cast hD1
  have hD2R : (0 : ℝ) < up.1 := by exact_mod_cast hD2
  have c1 : (lo.1 : ℝ) * a ≤ (beta S lo.2 : ℝ) * d := by exact_mod_cast hc1
  have c2 : -((beta S up.2 : ℝ) * d) ≤ (up.1 : ℝ) * a := by exact_mod_cast hc2
  push_cast at e1 e2
  rw [eq_div_iff hdR.ne']
  apply le_antisymm
  · -- from the upper certificate: -D₂ w ≥ β₂, so D₂ w d ≤ -β₂ d ≤ D₂ a
    have : (up.1 : ℝ) * (w p.1 p.2 * d) ≤ (up.1 : ℝ) * a := by
      nlinarith
    exact le_of_mul_le_mul_left this hD2R
  · have : (lo.1 : ℝ) * a ≤ (lo.1 : ℝ) * (w p.1 p.2 * d) := by
      nlinarith
    exact le_of_mul_le_mul_left this hD1R

theorem pointOk_sound {k : ℕ} {S : List ℕ} {F : List (ℕ × ℕ)} {x : List ℤ × ℕ}
    {bnds : List ((ℕ × ℕ) × (ℕ × List Row) × (ℕ × List Row))} (hnd : (pairs k).Nodup)
    (h : pointOk k S F x bnds = true) {w : ℕ → ℕ → ℝ} (hw : Realizes k S w)
    (hF : SatEq k S F w) : ∀ p ∈ pairs k, w p.1 p.2 = ptw k x p.1 p.2 := by
  simp only [pointOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, hall⟩ := h
  intro p hp
  have hb := hall p hp
  rw [ptw_pair hp]
  split at hb
  · exact edgeOk_sound hnd hp hd hb hw hF
  · exact absurd hb (by simp)

/-- An empty-node certificate rules out every realization satisfying `F`. -/
theorem empty_sound {k : ℕ} {S : List ℕ} {F : List (ℕ × ℕ)} {ys : List Row}
    (h : boundOk k F (fun _ => 0) ys = true) (hpos : 0 < beta S ys) {w : ℕ → ℕ → ℝ}
    (hw : Realizes k S w) (hF : SatEq k S F w) : False := by
  have e := boundOk_sound h hw hF
  simp only [Int.cast_zero, zero_mul, lsum_zero] at e
  have : (0 : ℝ) < beta S ys := by exact_mod_cast hpos
  linarith

/-! ## Search trees -/

/-- A node of a flattened search tree. -/
inductive Node where
  /-- No realization: a Farkas combination with zero edge coefficients and positive bound. -/
  | empty (ys : List Row)
  /-- The realization is the listed point `j`, pinned edge by edge. -/
  | point (j : ℕ) (bnds : List ((ℕ × ℕ) × (ℕ × List Row) × (ℕ × List Row)))
  /-- Branch on split `i`: each child `(B, id)` adds the equality for assignment `B`. -/
  | branch (i : ℕ) (kids : List (ℕ × ℕ))

instance : Inhabited Node := ⟨.empty []⟩

/-- Check the subtree at node `id` under the equalities `F`, with recursion depth `fuel`. -/
def checkNode (k : ℕ) (S : List ℕ) (nodes : List Node) (pts : List (List ℤ × ℕ)) :
    ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | fuel + 1, id, F =>
    match nodes.getD id default with
    | .empty ys => boundOk k F (fun _ => 0) ys && decide (0 < beta S ys)
    | .point j bnds => decide (j < pts.length) && pointOk k S F (pts.getD j ([], 1)) bnds
    | .branch i kids =>
      decide (i < 31) && (List.range (2 ^ k)).all (fun B => kids.any (·.1 == B)) &&
        kids.all fun c => checkNode k S nodes pts fuel c.2 ((i, c.1) :: F)

/-- Soundness of the tree checker: every realization satisfying `F` agrees with a listed point
on every edge. -/
theorem checkNode_sound {k : ℕ} {S : List ℕ} {nodes : List Node} {pts : List (List ℤ × ℕ)}
    (hnd : (pairs k).Nodup) :
    ∀ fuel id F, checkNode k S nodes pts fuel id F = true → ∀ w, Realizes k S w →
      SatEq k S F w → ∃ j < pts.length, ∀ p ∈ pairs k, w p.1 p.2 = ptw k (pts.getD j ([], 1)) p.1 p.2
  | 0, _, _, h, _, _, _ => by simp [checkNode] at h
  | fuel + 1, id, F, h, w, hw, hF => by
    unfold checkNode at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact (empty_sound h.1 h.2 hw hF).elim
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, h.1, pointOk_sound hnd h.2 hw hF⟩
    · rename_i i kids _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_range, beq_iff_eq] at h
      obtain ⟨⟨hi, hcov⟩, hkids⟩ := h
      obtain ⟨B, hB, hcut⟩ := (hw.2 i hi).2
      obtain ⟨c, hc, hcB⟩ := hcov B hB
      refine checkNode_sound hnd fuel c.2 ((i, c.1) :: F) (hkids c hc) w hw ?_
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa [hcB] using hcut
      · exact hF q hq

/-! ## Exact points and relabelling -/

/-- Integer cut of a point's numerators. -/
def icut (k : ℕ) (xn : List ℤ) (X : List ℕ) (B : ℕ) : ℤ :=
  ((pairs k).map fun p => if crosses X B p then pval k xn p else 0).sum

/-- Integer check that a point realizes `S`. -/
def realizesOk (k : ℕ) (S : List ℕ) (x : List ℤ × ℕ) : Bool :=
  decide (0 < x.2) && (pairs k).all (fun p => decide (0 ≤ pval k x.1 p)) &&
    (List.range 31).all fun i =>
      (List.range (2 ^ k)).all (fun B =>
        decide (((S.getD i 0 : ℕ) : ℤ) * x.2 ≤ icut k x.1 (splits.getD i []) B)) &&
      (List.range (2 ^ k)).any fun B =>
        decide (icut k x.1 (splits.getD i []) B = ((S.getD i 0 : ℕ) : ℤ) * x.2)

theorem cut_ptw (k : ℕ) (x : List ℤ × ℕ) (X : List ℕ) (B : ℕ) :
    cut k X B (ptw k x) = (icut k x.1 X B : ℝ) / x.2 := by
  unfold cut icut
  rw [lsum_cast, lsum_div]
  refine lsum_congr fun p hp => ?_
  rw [ptw_pair hp]
  split_ifs <;> simp

theorem realizesOk_sound {k : ℕ} {S : List ℕ} {x : List ℤ × ℕ} (h : realizesOk k S x = true) :
    Realizes k S (ptw k x) := by
  simp only [realizesOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨hd, hnn⟩, hS⟩ := h
  have hdR : (0 : ℝ) < x.2 := by exact_mod_cast hd
  refine ⟨fun p hp => ?_, fun i hi => ⟨fun B hB => ?_, ?_⟩⟩
  · rw [ptw_pair hp]
    exact div_nonneg (by exact_mod_cast hnn p hp) hdR.le
  · rw [cut_ptw, le_div_iff₀ hdR]
    exact_mod_cast (hS i hi).1 B hB
  · obtain ⟨B, hB, he⟩ := (hS i hi).2
    refine ⟨B, hB, ?_⟩
    rw [cut_ptw, div_eq_iff hdR.ne']
    exact_mod_cast he

/-- Integer check that point `y` is the relabelling of `x` by `π`, edge by edge. -/
def relabelOk (k : ℕ) (π : Equiv.Perm (Fin k)) (y x : List ℤ × ℕ) : Bool :=
  decide (0 < y.2) && decide (0 < x.2) && (pairs k).all fun p =>
    decide (pval k y.1 p * x.2 =
      pval k x.1 (min (liftV π p.1) (liftV π p.2), max (liftV π p.1) (liftV π p.2)) * y.2)

theorem relabelOk_sound {k : ℕ} {π : Equiv.Perm (Fin k)} {y x : List ℤ × ℕ}
    (h : relabelOk k π y x = true) :
    ∀ p ∈ pairs k, ptw k y p.1 p.2 = ptw k x (liftV π p.1) (liftV π p.2) := by
  simp only [relabelOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hy, hx⟩, hall⟩ := h
  intro p hp
  have hyR : (0 : ℝ) < y.2 := by exact_mod_cast hy
  have hxR : (0 : ℝ) < x.2 := by exact_mod_cast hx
  rw [ptw_pair hp, ptw, div_eq_div_iff hyR.ne' hxR.ne']
  exact_mod_cast hall p hp

/-- **Uniqueness from a checked tree.** If the tree checks, every listed point is a relabelling
of `x`, and `x` realizes `S`, then the realizations of `S` with `k` interior vertices are
exactly the relabellings of `x`, edge by edge. -/
theorem unique_of_check {k : ℕ} {S : List ℕ} {nodes : List Node} {pts : List (List ℤ × ℕ)}
    {x : List ℤ × ℕ} {fuel : ℕ} (hnd : (pairs k).Nodup)
    (hcheck : checkNode k S nodes pts fuel 0 [] = true) (hx : realizesOk k S x = true)
    (hrel : ∀ j < pts.length, ∃ π : Equiv.Perm (Fin k), relabelOk k π (pts.getD j ([], 1)) x = true) :
    Realizes k S (ptw k x) ∧
      ∀ w, Realizes k S w → ∃ π : Equiv.Perm (Fin k),
        ∀ p ∈ pairs k, w p.1 p.2 = ptw k x (liftV π p.1) (liftV π p.2) := by
  refine ⟨realizesOk_sound hx, fun w hw => ?_⟩
  obtain ⟨j, hj, hpt⟩ := checkNode_sound hnd fuel 0 [] hcheck w hw (fun q hq => by simp at hq)
  obtain ⟨π, hπ⟩ := hrel j hj
  exact ⟨π, fun p hp => (hpt p hp).trans (relabelOk_sound hπ p hp)⟩

/-- **Infeasibility from a checked tree.** A tree with no points that passes the check rules out
every realization of `S` with `k` interior vertices. -/
theorem infeasible_of_check {k : ℕ} {S : List ℕ} {nodes : List Node} {fuel : ℕ}
    (hnd : (pairs k).Nodup) (hcheck : checkNode k S nodes [] fuel 0 [] = true) :
    ∀ w, ¬ Realizes k S w := by
  intro w hw
  obtain ⟨j, hj, -⟩ := checkNode_sound hnd fuel 0 [] hcheck w hw (fun q hq => by simp at hq)
  simp at hj

end Emergence.Reconstruction.Q4b
