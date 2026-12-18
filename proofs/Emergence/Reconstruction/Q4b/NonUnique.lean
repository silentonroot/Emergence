module

public import Emergence.Reconstruction.Q4b.Checker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # Q4b: non-unique minimal realizations

The minimal realizations are not unique for the following rays (arXiv:1903.09148v3, Table 3):

* **Ray 9 (k = 2).** It has a one-parameter family: `fam t = (1 - t) · a + t · b` realizes the
  ray for every `t ∈ [0, 1]` (`ray9_family`), and distinct parameters give graphs that are not
  relabellings of each other (`ray9_injective`). Here `a` and `b` are the weights of
  `reports/phase2/Q4b-uniqueness.md` at t = 0 and t = 1.
* **Rays 16, 17 and 18 (k = 3).** Each has two exact realizations that are not related by any
  relabelling of the interior vertices.

The witnesses come from `logs/reconstruction/q4/q4b-pointbb-k23.json` and
`q4b-second-point.json`. -/

@[expose] public section

namespace Emergence.Reconstruction.Q4b

/-! ## General lemmas -/

theorem relabelOk_complete {k : ℕ} {π : Equiv.Perm (Fin k)} {y x : List ℤ × ℕ}
    (hy : 0 < y.2) (hx : 0 < x.2)
    (h : ∀ p ∈ pairs k, ptw k y p.1 p.2 = ptw k x (liftV π p.1) (liftV π p.2)) :
    relabelOk k π y x = true := by
  simp only [relabelOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨hy, hx⟩, fun p hp => ?_⟩
  have hyR : (0 : ℝ) < y.2 := by exact_mod_cast hy
  have hxR : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have e := h p hp
  rw [ptw_pair hp, ptw, div_eq_div_iff hyR.ne' hxR.ne'] at e
  exact_mod_cast e

/-- If no relabelling passes the integer check, the two points are inequivalent. -/
theorem not_relabel {k : ℕ} {y x : List ℤ × ℕ} (hy : 0 < y.2) (hx : 0 < x.2)
    (h : ∀ π : Equiv.Perm (Fin k), relabelOk k π y x = false) :
    ¬ ∃ π : Equiv.Perm (Fin k),
      ∀ p ∈ pairs k, ptw k y p.1 p.2 = ptw k x (liftV π p.1) (liftV π p.2) := by
  rintro ⟨π, hπ⟩
  have := relabelOk_complete hy hx hπ
  rw [h π] at this
  exact Bool.false_ne_true this

/-- Relabelling by a function on interior indices (used to decide over all permutations). -/
def liftF (k : ℕ) (f : ℕ → ℕ) (u : ℕ) : ℕ := if 6 ≤ u ∧ u < 6 + k then 6 + f (u - 6) else u

/-- `relabelOk` with the relabelling given by `liftF`. -/
def relabelOkF (k : ℕ) (f : ℕ → ℕ) (y x : List ℤ × ℕ) : Bool :=
  decide (0 < y.2) && decide (0 < x.2) && (pairs k).all fun p =>
    decide (pval k y.1 p * x.2 =
      pval k x.1 (min (liftF k f p.1) (liftF k f p.2), max (liftF k f p.1) (liftF k f p.2)) * y.2)

theorem liftV_eq_liftF {k : ℕ} (π : Equiv.Perm (Fin k)) (f : ℕ → ℕ)
    (hf : ∀ j (h : j < k), f j = π ⟨j, h⟩) (u : ℕ) : liftV π u = liftF k f u := by
  unfold liftV liftF
  by_cases h : 6 ≤ u ∧ u < 6 + k
  · simp only [h, and_self, dite_true, ite_true, hf (u - 6) (by omega)]
  · simp [h]

theorem liftF_congr {k : ℕ} {f g : ℕ → ℕ} (hfg : ∀ j < k, f j = g j) (u : ℕ) :
    liftF k f u = liftF k g u := by
  unfold liftF
  by_cases h : 6 ≤ u ∧ u < 6 + k
  · simp only [h, and_self, ite_true, hfg (u - 6) (by omega)]
  · simp [h]

/-- For three interior vertices it suffices to check every map `{0,1,2} → {0,1,2}`. -/
theorem all_perm3 {y x : List ℤ × ℕ}
    (h : ∀ a < 3, ∀ b < 3, ∀ c < 3, relabelOkF 3 (fun j => [a, b, c].getD j 0) y x = false) :
    ∀ π : Equiv.Perm (Fin 3), relabelOk 3 π y x = false := by
  intro π
  let f : ℕ → ℕ := fun j => if h : j < 3 then (π ⟨j, h⟩ : ℕ) else 0
  have hf : ∀ j (h : j < 3), f j = π ⟨j, h⟩ := fun j h => by simp [f, h]
  have e1 : relabelOk 3 π y x = relabelOkF 3 f y x := by
    simp only [relabelOk, relabelOkF, liftV_eq_liftF π f hf]
  have hg : ∀ j < 3, f j = [f 0, f 1, f 2].getD j 0 := by
    intro j hj
    interval_cases j <;> rfl
  have e2 : relabelOkF 3 f y x = relabelOkF 3 (fun j => [f 0, f 1, f 2].getD j 0) y x := by
    simp only [relabelOkF, liftF_congr hg]
  rw [e1, e2]
  exact h _ (by simp [f]) _ (by simp [f]) _ (by simp [f])

theorem cut_lin (k : ℕ) (X : List ℕ) (B : ℕ) (a b : ℝ) (w₀ w₁ : ℕ → ℕ → ℝ) :
    cut k X B (fun u v => a * w₀ u v + b * w₁ u v) = a * cut k X B w₀ + b * cut k X B w₁ := by
  unfold cut
  rw [lsum_mul, lsum_mul, ← lsum_add]
  refine lsum_congr fun p _ => ?_
  split_ifs <;> simp

/-- If `w₀` and `w₁` realize `S` and every split has a common minimizing assignment, the
whole segment between them realizes `S`. -/
theorem realizes_segment {k : ℕ} {S : List ℕ} {w₀ w₁ : ℕ → ℕ → ℝ}
    (h₀ : Realizes k S w₀) (h₁ : Realizes k S w₁)
    (hc : ∀ i < 31, ∃ B < 2 ^ k, cut k (splits.getD i []) B w₀ = ((S.getD i 0 : ℕ) : ℝ) ∧
      cut k (splits.getD i []) B w₁ = ((S.getD i 0 : ℕ) : ℝ))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Realizes k S (fun u v => (1 - t) * w₀ u v + t * w₁ u v) := by
  have hs : 0 ≤ 1 - t := by linarith
  refine ⟨fun p hp => ?_, fun i hi => ⟨fun B hB => ?_, ?_⟩⟩
  · exact add_nonneg (mul_nonneg hs (h₀.1 p hp)) (mul_nonneg ht₀ (h₁.1 p hp))
  · rw [cut_lin]
    have a := (h₀.2 i hi).1 B hB
    have b := (h₁.2 i hi).1 B hB
    nlinarith
  · obtain ⟨B, hB, e₀, e₁⟩ := hc i hi
    exact ⟨B, hB, by rw [cut_lin, e₀, e₁]; ring⟩

/-- Integer check that two points share a minimizing assignment on every split. -/
def commonOk (k : ℕ) (S : List ℕ) (x y : List ℤ × ℕ) : Bool :=
  (List.range 31).all fun i => (List.range (2 ^ k)).any fun B =>
    decide (icut k x.1 (splits.getD i []) B = ((S.getD i 0 : ℕ) : ℤ) * x.2) &&
    decide (icut k y.1 (splits.getD i []) B = ((S.getD i 0 : ℕ) : ℤ) * y.2)

theorem commonOk_sound {k : ℕ} {S : List ℕ} {x y : List ℤ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2)
    (h : commonOk k S x y = true) :
    ∀ i < 31, ∃ B < 2 ^ k, cut k (splits.getD i []) B (ptw k x) = ((S.getD i 0 : ℕ) : ℝ) ∧
      cut k (splits.getD i []) B (ptw k y) = ((S.getD i 0 : ℕ) : ℝ) := by
  simp only [commonOk, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  intro i hi
  obtain ⟨B, hB, e₁, e₂⟩ := h i hi
  have hxR : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y.2 := by exact_mod_cast hy
  refine ⟨B, hB, ?_, ?_⟩
  · rw [cut_ptw, div_eq_iff hxR.ne']; exact_mod_cast e₁
  · rw [cut_ptw, div_eq_iff hyR.ne']; exact_mod_cast e₂

/-! ## Ray 9: a one-parameter family -/

namespace Ray9NU

/-- Ray 9, in the order of `splits`. -/
def S : List ℕ := [1, 1, 1, 1, 2, 2, 2, 2, 3, 2, 2, 3, 2, 3, 3, 3, 3, 4, 3, 4, 4, 3, 4, 4, 2, 4,
  3, 3, 3, 3, 2]

/-- t = 0: edges 0–7, 1–7, 2–6, 3–6, 4–6, 4–7, 6–7 of weight 1 and 5–7 of weight 2. -/
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1,
  1, 0, 2, 1], 1)

/-- t = 1: edges 0–7, 1–7, 2–6, 3–6, 5–6, 5–7, 6–7 of weight 1 and 4–6 of weight 2. -/
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2,
  0, 1, 1, 1], 1)

/-- The family: weight `1 + t` on 4–6, `1 - t` on 4–7, `t` on 5–6 and `2 - t` on 5–7. -/
noncomputable def fam (t : ℝ) : ℕ → ℕ → ℝ := fun u v => (1 - t) * ptw 2 a u v + t * ptw 2 b u v

/-- **Ray 9.** Every point of the segment realizes ray 9 with two interior vertices. -/
theorem ray9_family {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Realizes 2 S (fam t) :=
  realizes_segment (realizesOk_sound (by decide +kernel)) (realizesOk_sound (by decide +kernel))
    (commonOk_sound (by decide) (by decide) (by decide +kernel)) h₀ h₁

theorem fam_06 (t : ℝ) : fam t 0 6 = 0 := by
  simp only [fam, ptw]
  rw [show pval 2 a.1 (min 0 6, max 0 6) = 0 by decide +kernel,
    show pval 2 b.1 (min 0 6, max 0 6) = 0 by decide +kernel]
  simp

theorem fam_07 (t : ℝ) : fam t 0 7 = 1 := by
  simp only [fam, ptw]
  rw [show pval 2 a.1 (min 0 7, max 0 7) = 1 by decide +kernel,
    show pval 2 b.1 (min 0 7, max 0 7) = 1 by decide +kernel]
  simp [a, b]

theorem fam_56 (t : ℝ) : fam t 5 6 = t := by
  simp only [fam, ptw]
  rw [show pval 2 a.1 (min 5 6, max 5 6) = 0 by decide +kernel,
    show pval 2 b.1 (min 5 6, max 5 6) = 1 by decide +kernel]
  simp [b]

theorem liftV_6 (π : Equiv.Perm (Fin 2)) : liftV π 6 = 6 + (π 0 : ℕ) := by
  simp [liftV]

theorem liftV_small (π : Equiv.Perm (Fin 2)) {u : ℕ} (hu : u < 6) : liftV π u = u := by
  have : ¬ (6 ≤ u ∧ u < 6 + 2) := by omega
  simp [liftV, this]

/-- **Ray 9.** Distinct parameters give realizations that are not relabellings of each other,
so ray 9 has infinitely many inequivalent minimal realizations. -/
theorem ray9_injective {t t' : ℝ}
    (h : ∃ π : Equiv.Perm (Fin 2),
      ∀ p ∈ pairs 2, fam t p.1 p.2 = fam t' (liftV π p.1) (liftV π p.2)) : t = t' := by
  obtain ⟨π, hπ⟩ := h
  have m06 : ((0, 6) : ℕ × ℕ) ∈ pairs 2 := by decide
  have m56 : ((5, 6) : ℕ × ℕ) ∈ pairs 2 := by decide
  have e06 := hπ _ m06
  have e56 := hπ _ m56
  simp only at e06 e56
  rw [liftV_small π (by norm_num), liftV_6] at e06 e56
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (π 0) with h0 | h0
  · rw [h0] at e56
    simpa [fam_56] using e56
  · rw [h0] at e06
    rw [fam_06] at e06
    have : fam t' 0 7 = 1 := fam_07 t'
    norm_num at e06
    linarith

end Ray9NU

/-! ## Rays 16, 17, 18: two inequivalent realizations each -/

namespace Ray16NU
def S : List ℕ := [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 2,
  2, 2, 2, 2, 1]
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2,
  0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1], 2)
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 2,
  0, 0, 0, 0, 0, 2, 1, 0, 1, 2, 0, 1], 2)

/-- **Ray 16.** Two realizations with three interior vertices that are not relabellings of each
other. -/
theorem nonunique : Realizes 3 S (ptw 3 a) ∧ Realizes 3 S (ptw 3 b) ∧
    ¬ ∃ π : Equiv.Perm (Fin 3), ∀ p ∈ pairs 3, ptw 3 a p.1 p.2 = ptw 3 b (liftV π p.1) (liftV π p.2) :=
  ⟨realizesOk_sound (by decide +kernel), realizesOk_sound (by decide +kernel),
    not_relabel (by decide) (by decide) (all_perm3 (by decide +kernel))⟩
end Ray16NU

namespace Ray17NU
def S : List ℕ := [2, 2, 2, 2, 3, 4, 4, 4, 5, 4, 4, 5, 4, 5, 5, 4, 6, 5, 6, 7, 5, 6, 7, 7, 7, 6,
  5, 5, 5, 5, 3]
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0,
  1, 1, 0, 0, 2, 1, 0, 1, 2, 1, 1, 0], 1)
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0,
  1, 1, 0, 0, 2, 1, 0, 0, 3, 1, 1, 1], 1)

/-- **Ray 17.** Two realizations with three interior vertices that are not relabellings of each
other. -/
theorem nonunique : Realizes 3 S (ptw 3 a) ∧ Realizes 3 S (ptw 3 b) ∧
    ¬ ∃ π : Equiv.Perm (Fin 3), ∀ p ∈ pairs 3, ptw 3 a p.1 p.2 = ptw 3 b (liftV π p.1) (liftV π p.2) :=
  ⟨realizesOk_sound (by decide +kernel), realizesOk_sound (by decide +kernel),
    not_relabel (by decide) (by decide) (all_perm3 (by decide +kernel))⟩
end Ray17NU

namespace Ray18NU
def S : List ℕ := [3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 9, 7, 9, 9, 7, 7, 9, 9, 7, 6,
  6, 6, 6, 6, 3]
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0,
  2, 1, 0, 0, 1, 2, 1, 1, 1, 1, 1, 0], 1)
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0,
  3, 0, 0, 0, 1, 2, 1, 1, 1, 1, 1, 1], 1)

/-- **Ray 18.** Two realizations with three interior vertices that are not relabellings of each
other. -/
theorem nonunique : Realizes 3 S (ptw 3 a) ∧ Realizes 3 S (ptw 3 b) ∧
    ¬ ∃ π : Equiv.Perm (Fin 3), ∀ p ∈ pairs 3, ptw 3 a p.1 p.2 = ptw 3 b (liftV π p.1) (liftV π p.2) :=
  ⟨realizesOk_sound (by decide +kernel), realizesOk_sound (by decide +kernel),
    not_relabel (by decide) (by decide) (all_perm3 (by decide +kernel))⟩
end Ray18NU

namespace Ray10NU
/-- Ray 10, in the order of `splits` (matching `Ray10Lower.S`). Discovered via cross-project
transfer of EI `CAP-obstruct` V3 lemmas (symmetry transfer, lattice closure, SA zero-MI
terminal-edge elimination). -/
def S : List ℕ := [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2, 3, 3, 2, 2,
  2, 2, 2, 2, 1]
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0,
  2, 0, 0, 0, 1, 1, 0, 0, 2, 1, 1, 1], 2)
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1,
  0, 1, 0, 0, 0, 2, 0, 1, 1, 1, 1, 1], 2)

/-- **Ray 10.** Two realizations with three interior vertices that are not relabellings of each
other (dual parity swap of single-leg terminals {1,3,5} vs {0,2,4}). -/
theorem nonunique : Realizes 3 S (ptw 3 a) ∧ Realizes 3 S (ptw 3 b) ∧
    ¬ ∃ π : Equiv.Perm (Fin 3), ∀ p ∈ pairs 3, ptw 3 a p.1 p.2 = ptw 3 b (liftV π p.1) (liftV π p.2) :=
  ⟨realizesOk_sound (by decide +kernel), realizesOk_sound (by decide +kernel),
    not_relabel (by decide) (by decide) (all_perm3 (by decide +kernel))⟩
end Ray10NU

namespace Ray19NU
/-- Ray 19 (HC2019 Table 3 row 19, `|G| = 2`, `κ_bip = 4` certified in EI-P-023), in `splits` order.
Discovered via the Phase XIV Symmetry Dichotomy (`Aut(w0) -> Stab(S)` non-surjective under
`σ = [2, 3, 0, 1, 5, 4]`, plus positive-dimensional chamber). -/
def S : List ℕ := [3, 3, 3, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 9, 5, 7, 9, 7, 9, 9, 9, 7, 6,
  6, 6, 6, 6, 3]
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0,
  0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 0, 1], 1)
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0,
  0, 2, 0, 0, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 1, 1, 0, 1], 1)

/-- **Ray 19.** Two integer realizations with four interior vertices that are not interior
relabellings of each other (terminal `0` has an incident edge of weight `2` in `a`, whereas all
interior edges incident to terminal `0` in `b` have weight `≤ 1`). -/
theorem nonunique : Realizes 4 S (ptw 4 a) ∧ Realizes 4 S (ptw 4 b) ∧
    ¬ ∃ π : Equiv.Perm (Fin 4), ∀ p ∈ pairs 4, ptw 4 a p.1 p.2 = ptw 4 b (liftV π p.1) (liftV π p.2) := by
  refine ⟨realizesOk_sound (by decide +kernel), realizesOk_sound (by decide +kernel), ?_⟩
  rintro ⟨π, hπ⟩
  have h06 := hπ (0, 6) (by decide)
  have hl0 : liftV π 0 = 0 := by simp [liftV]
  have hl6 : liftV π 6 = 6 + (π 0 : ℕ) := by simp [liftV]
  rw [hl0, hl6] at h06
  have ha06 : ptw 4 a 0 6 = 2 := by
    simp only [ptw]
    rw [show pval 4 a.1 (min 0 6, max 0 6) = 2 by decide +kernel]
    simp [a]
  rw [ha06] at h06
  have hi : (π 0 : ℕ) = 0 ∨ (π 0 : ℕ) = 1 ∨ (π 0 : ℕ) = 2 ∨ (π 0 : ℕ) = 3 := by omega
  rcases hi with h | h | h | h <;> rw [h] at h06 <;> simp only [ptw] at h06
  · rw [show pval 4 b.1 (min 0 (6 + 0), max 0 (6 + 0)) = 0 by decide +kernel] at h06; simp [b] at h06
  · rw [show pval 4 b.1 (min 0 (6 + 1), max 0 (6 + 1)) = 1 by decide +kernel] at h06; simp [b] at h06
  · rw [show pval 4 b.1 (min 0 (6 + 2), max 0 (6 + 2)) = 1 by decide +kernel] at h06; simp [b] at h06
  · rw [show pval 4 b.1 (min 0 (6 + 3), max 0 (6 + 3)) = 1 by decide +kernel] at h06; simp [b] at h06
end Ray19NU

namespace Ray12NU
/-- Ray 12 (HC2019 Table 3 row 12, `|G| = 48`, `κ_bip = 5` certified in EI-P-023), in `splits` order.
Discovered via the Phase XIV Symmetry Dichotomy (`Aut(w0) -> Stab(S)` non-surjective under
terminal swap `4 ↔ 5`, despite `w0` being a rigid 0-dimensional Stiemke point). -/
def S : List ℕ := [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 3, 3, 2, 3, 2, 3, 2, 2,
  2, 2, 2, 2, 1]
def a : List ℤ × ℕ := ([0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0,
  1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0], 2)
def b : List ℤ × ℕ := ([0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0,
  1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0], 2)

/-- **Ray 12.** Two half-integer realizations with five interior vertices that are not interior
relabellings of each other (interior vertex `7` is jointly adjacent to terminals `{0, 1, 4}` in `a`,
whereas no interior vertex in `b` is jointly adjacent to `{0, 1, 4}`). -/
theorem nonunique : Realizes 5 S (ptw 5 a) ∧ Realizes 5 S (ptw 5 b) ∧
    ¬ ∃ π : Equiv.Perm (Fin 5), ∀ p ∈ pairs 5, ptw 5 a p.1 p.2 = ptw 5 b (liftV π p.1) (liftV π p.2) := by
  refine ⟨realizesOk_sound (by decide +kernel), realizesOk_sound (by decide +kernel), ?_⟩
  rintro ⟨π, hπ⟩
  have h07 := hπ (0, 7) (by decide)
  have h17 := hπ (1, 7) (by decide)
  have h47 := hπ (4, 7) (by decide)
  have hl0 : liftV π 0 = 0 := by simp [liftV]
  have hl1 : liftV π 1 = 1 := by simp [liftV]
  have hl4 : liftV π 4 = 4 := by simp [liftV]
  have hl7 : liftV π 7 = 6 + (π 1 : ℕ) := by simp [liftV]
  rw [hl0, hl7] at h07
  rw [hl1, hl7] at h17
  rw [hl4, hl7] at h47
  have ha07 : ptw 5 a 0 7 = 1 / 2 := by
    simp only [ptw]; rw [show pval 5 a.1 (min 0 7, max 0 7) = 1 by decide +kernel]; simp [a]
  have ha17 : ptw 5 a 1 7 = 1 / 2 := by
    simp only [ptw]; rw [show pval 5 a.1 (min 1 7, max 1 7) = 1 by decide +kernel]; simp [a]
  have ha47 : ptw 5 a 4 7 = 1 / 2 := by
    simp only [ptw]; rw [show pval 5 a.1 (min 4 7, max 4 7) = 1 by decide +kernel]; simp [a]
  rw [ha07] at h07; rw [ha17] at h17; rw [ha47] at h47
  have hi : (π 1 : ℕ) = 0 ∨ (π 1 : ℕ) = 1 ∨ (π 1 : ℕ) = 2 ∨ (π 1 : ℕ) = 3 ∨ (π 1 : ℕ) = 4 := by omega
  rcases hi with h | h | h | h | h
  · rw [h] at h07; simp only [ptw] at h07
    rw [show pval 5 b.1 (min 0 (6 + 0), max 0 (6 + 0)) = 0 by decide +kernel] at h07; simp [b] at h07
  · rw [h] at h47; simp only [ptw] at h47
    rw [show pval 5 b.1 (min 4 (6 + 1), max 4 (6 + 1)) = 0 by decide +kernel] at h47; simp [b] at h47
  · rw [h] at h07; simp only [ptw] at h07
    rw [show pval 5 b.1 (min 0 (6 + 2), max 0 (6 + 2)) = 0 by decide +kernel] at h07; simp [b] at h07
  · rw [h] at h07; simp only [ptw] at h07
    rw [show pval 5 b.1 (min 0 (6 + 3), max 0 (6 + 3)) = 0 by decide +kernel] at h07; simp [b] at h07
  · rw [h] at h17; simp only [ptw] at h17
    rw [show pval 5 b.1 (min 1 (6 + 4), max 1 (6 + 4)) = 0 by decide +kernel] at h17; simp [b] at h17
end Ray12NU

end Emergence.Reconstruction.Q4b
