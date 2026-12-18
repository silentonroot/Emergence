module

public import Emergence.ActiveHeight
public import Emergence.TargetedFacialReduction
public import Emergence.Phase50CoupledRigidity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Phase LI (Phase 51): Arithmetic Completion, Symmetry Quotient Transfer & Linearized Tangent Cone

Formally verifies the core cross-phase synthesis theorems of Project Emergence Phase LI:

1. **General Coprime Subgroup Period-Transfer Theorem (`E1`) & Exact `F7` Specialization (`A1`):**
   - `coprime_subgroup_period_transfer`: If `S_H ⊆ S`, `h • S ⊆ S_H`, `∀ m ∈ S_H, h ∣ m`,
     `q = gcd(S)`, `qH = gcd(S_H)`, and `Nat.Coprime h q`, then **`qH = h * q`**.
   - `f7_c3_period_eq_three_mul`: Wired directly into `Emergence.F7.three_dvd_of_equivariant` and
     `Emergence.Phase49Backlog.c3CosetSumCert_equivariant_rot` on ANY `C_3`-invariant domain `D`
     containing `ustar` (including `{0,1}^20`), given `4 ∈ Spec(F7)`, proving **`q_{C_3} = 3 * q`**,
     `q ∈ {1, 2, 4}`, and `q_{C_3} ∈ {3, 6, 12}`.

2. **Equivariant Active-Direction Height & Height-3 / Height-6 Period Decision (`A3`, `A4`):**
   - `height_3_6_period_decision`: Combines Phase XLVI's `Emergence.Active.height` with `A1`,
     proving the exact trichotomy:
     `(∃ z ∈ D_V, h z = 3) ↔ q = 1`,
     `(¬∃ z, h z = 3) ∧ (∃ z, h z = 6) ↔ q = 2`,
     `(¬∃ z, h z = 6) ↔ q = 4`.
   - `period_four_implies_kmin_four`: If `4` divides every feasible positive scale and `4` is feasible,
     then `k_min = 4`.

3. **Modular Arithmetic Obstruction Soundness (`A7`):**
   - `modular_obstruction_divisibility`: From `∑ j, A i j * x j = k * b i` and
     `∀ j, (m : ℤ) ∣ ∑ i, y i * A i j`, proves `(m : ℤ) ∣ k * (∑ i, y i * b i)` and
     `(m / Nat.gcd m (∑ i, y i * b i).natAbs) ∣ k`.

4. **Full-Group Rational Rigidity Equivalence & Quantitative Slack Transfer (`B1`, `B2`):**
   - `convex_group_avg_tight_iff`: For a finite nonempty group `G` acting linearly/affinely on a
     `G`-invariant convex set `P` with convex upper-bounded observable `c ≤ d`, universal tightness on `P`
     is equivalent to universal tightness on the `G`-invariant subset `P^G`.
   - `quantitative_slack_avg_lower_bound`: `d - c(fbar) ≥ (d - c(f)) / |G|`.

5. **Simultaneous Rigidity Optimization (`B5`):**
   - `joint_sum_slack_zero_iff_all_tight` and `joint_min_slack_pos_of_each_pos`.

6. **Full Finite Polyhedral Linearized Tangent-Cone Equivalence (`B6` — Closing Phase L Wave 7 Caveat #1):**
   - `polyhedral_linearized_tangent_cone_iff`: Non-tautological finite-min step-size proof that on any
     finite polyhedron `{x | ∀ i : Fin M, a i x ≤ b i}` containing `U`,
     `(∃ V ∈ P, c V < c U) ↔ (∃ D, (∀ i, a i U = b i → a i D ≤ 0) ∧ c D < 0)`.

7. **Full Weighted 4-Cube `{0,1}^4` Integer-Specific Rigidity Separation (`C5` — Closing Phase L Wave 7 Caveat #4):**
   - `full_hypercube4_scale1_tight_scale2_slack`: Exact Lean proof on the full weighted 4-cube
     `{0,1}^4` (`α = (1,1,1,2)`, `β = (1,1)`) that edge `(0000, 0001)` is universally tight at `k = 1`
     yet admits an explicit full-cube contraction at `k = 2` with strict slack `2 < 4`!
-/

@[expose] public section

namespace Emergence.Phase51ArithmeticCompletion

open Finset BigOperators Emergence.Weighted Emergence.Counts Emergence.F7 Emergence.Phase49Backlog

/-! ## Section 1: General Coprime Subgroup Period Transfer (`E1`) & Exact `F7` Specialization (`A1`) -/

section PeriodTransfer

/-- **Theorem E1 (General Coprime Subgroup Period-Transfer Theorem):**
Let `S, SH : ℕ → Prop` be unrestricted and `H`-invariant spectra with periods `q, qH : ℕ`
(characterized as positive greatest common divisors of `S` and `SH`).
If `SH ⊆ S`, `h * S ⊆ SH`, every `m ∈ SH` satisfies `h ∣ m`, and `Nat.Coprime h q`,
then **`qH = h * q`** identically. -/
theorem coprime_subgroup_period_transfer
    {S SH : ℕ → Prop} {h q qH : ℕ}
    (h_sub : ∀ m, SH m → S m)
    (h_push : ∀ k, S k → SH (h * k))
    (h_div : ∀ m, SH m → h ∣ m)
    (hq_dvd : ∀ k, S k → q ∣ k)
    (hq_max : ∀ d, (∀ k, S k → d ∣ k) → d ∣ q)
    (hqH_dvd : ∀ m, SH m → qH ∣ m)
    (hqH_max : ∀ d, (∀ m, SH m → d ∣ m) → d ∣ qH)
    (hcop : Nat.Coprime h q) :
    qH = h * q := by
  have h1 : h * q ∣ qH := by
    apply hqH_max
    intro m hm
    have hhm : h ∣ m := h_div m hm
    have hqm : q ∣ m := hq_dvd m (h_sub m hm)
    exact hcop.mul_dvd_of_dvd_of_dvd hhm hqm
  have h2 : qH ∣ h * q := by
    have hqH_div_h : ∀ k, S k → qH ∣ h * k := fun k hk => hqH_dvd (h * k) (h_push k hk)
    by_cases hh0 : h = 0
    · subst hh0; simp
    · have hhdvd : h ∣ qH := hqH_max h h_div
      rcases hhdvd with ⟨r, hr⟩
      have hr_dvd : ∀ k, S k → r ∣ k := by
        intro k hk
        have hmul : h * r ∣ h * k := hr ▸ hqH_div_h k hk
        exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hh0)).mp hmul
      have hrq : r ∣ q := hq_max r hr_dvd
      rw [hr]
      exact Nat.mul_dvd_mul_left h hrq
  exact Nat.dvd_antisymm h2 h1

/-- **Theorem A1 (Exact `F7` `C_3` Period Identity):**
For ANY `C_3`-invariant domain `D` of `F7` containing `ustar` (including the full cube `{0,1}^20`)
admitting a scale-4 certificate (`h4`), the exact unrestricted period `q` and `C_3`-equivariant
period `qC3` satisfy **`qC3 = 3 * q`**, `q ∈ {1, 2, 4}`, and `qC3 ∈ {3, 6, 12}`. -/
theorem f7_c3_period_eq_three_mul {D : X → Prop}
    (hR : ∀ x, D x → D (rot x)) (hu : D ustar)
    (h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta D 4))
    {q qC3 : ℕ}
    (hq_dvd : ∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta D k) → q ∣ k)
    (hq_max : ∀ d, (∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta D k) → d ∣ k) → d ∣ q)
    (hqC3_dvd : ∀ m, (∃ C : Cert F7.L F7.R F7.alpha F7.beta D m, C.Equivariant rot rho) → qC3 ∣ m)
    (hqC3_max : ∀ d, (∀ m, (∃ C : Cert F7.L F7.R F7.alpha F7.beta D m, C.Equivariant rot rho) → d ∣ m) → d ∣ qC3) :
    qC3 = 3 * q ∧ (q = 1 ∨ q = 2 ∨ q = 4) ∧ (qC3 = 3 ∨ qC3 = 6 ∨ qC3 = 12) := by
  have hq_div4 : q ∣ 4 := hq_dvd 4 h4
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_div4 (by decide)
  have hq_le4 : q ≤ 4 := Nat.le_of_dvd (by decide) hq_div4
  have hq_cases : q = 1 ∨ q = 2 ∨ q = 4 := by
    have fin4 : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by decide
    exact fin4 ⟨q, Nat.lt_succ_of_le hq_le4⟩ hq_div4
  have hcop : Nat.Coprime 3 q := by
    rcases hq_cases with rfl | rfl | rfl <;> decide
  have h_eq : qC3 = 3 * q := by
    refine coprime_subgroup_period_transfer
      (S := fun k => Nonempty (Cert F7.L F7.R F7.alpha F7.beta D k))
      (SH := fun m => ∃ C : Cert F7.L F7.R F7.alpha F7.beta D m, C.Equivariant rot rho)
      (h := 3) (q := q) (qH := qC3)
      (fun _ ⟨C, _⟩ => ⟨C⟩)
      (fun k ⟨C⟩ => ?_)
      (fun m ⟨C, hEq⟩ => F7.three_dvd_of_equivariant C hu hEq)
      hq_dvd hq_max hqC3_dvd hqC3_max hcop
    have h3k : k + k + k = 3 * k := by omega
    have haux : ∀ m (hm : k + k + k = m), (hm ▸ c3CosetSumCert hR C).Equivariant rot rho := by
      rintro _ rfl
      exact c3CosetSumCert_equivariant_rot hR C
    exact ⟨h3k ▸ c3CosetSumCert hR C, haux (3 * k) h3k⟩
  refine ⟨h_eq, hq_cases, ?_⟩
  rcases hq_cases with rfl | rfl | rfl <;> omega

end PeriodTransfer

/-! ## Section 2: Equivariant Active-Direction Height-3 / Height-6 Decision (`A3`, `A4`) -/

section HeightDecision

/-- **Theorem A4 (Height-3 / Height-6 Exact Period Trichotomy):**
Combines `Emergence.Active.height` (`(∃ z, dir s V z ∧ h z = r) ↔ (qC3 : ℤ) ∣ r`) with `A1`
(`qC3 = 3 * q`, `q ∈ {1, 2, 4}`) to yield the exact decision table for `q(F7)`. -/
theorem height_3_6_period_decision {G I : Type} [AddCommGroup G]
    (s : I → G →+ ℤ) (h : G →+ ℤ) (V : G) {q qC3 : ℕ}
    (h_rel : qC3 = 3 * q)
    (hq_cases : q = 1 ∨ q = 2 ∨ q = 4)
    (h_dir : ∀ r : ℤ, (∃ z, Emergence.Active.dir s V z ∧ h z = r) ↔ (qC3 : ℤ) ∣ r) :
    ((∃ z, Emergence.Active.dir s V z ∧ h z = 3) ↔ q = 1) ∧
    (((¬ ∃ z, Emergence.Active.dir s V z ∧ h z = 3) ∧
      (∃ z, Emergence.Active.dir s V z ∧ h z = 6)) ↔ q = 2) ∧
    ((¬ ∃ z, Emergence.Active.dir s V z ∧ h z = 6) ↔ q = 4) := by
  have h3 := h_dir 3
  have h6 := h_dir 6
  rw [h_rel] at h3 h6
  have c3 : ((3 * q : ℕ) : ℤ) ∣ 3 ↔ q = 1 := by
    rcases hq_cases with rfl | rfl | rfl <;> decide
  have c6 : ((3 * q : ℕ) : ℤ) ∣ 6 ↔ q = 1 ∨ q = 2 := by
    rcases hq_cases with rfl | rfl | rfl <;> decide
  refine ⟨h3.trans c3, ?_, ?_⟩
  · constructor
    · rintro ⟨hn3, he6⟩
      have hne1 : q ≠ 1 := fun h1 => hn3 ((h3.trans c3).mpr h1)
      have h12 : q = 1 ∨ q = 2 := (h6.trans c6).mp he6
      omega
    · intro h2
      refine ⟨fun he3 => ?_, (h6.trans c6).mpr (Or.inr h2)⟩
      have h1 := (h3.trans c3).mp he3
      omega
  · constructor
    · intro hn6
      have hne12 : ¬ (q = 1 ∨ q = 2) := fun h12 => hn6 ((h6.trans c6).mpr h12)
      rcases hq_cases with rfl | rfl | rfl <;> tauto
    · intro h4 he6
      have h12 := (h6.trans c6).mp he6
      omega

/-- If period `4` divides every feasible positive scale and `4` is feasible, then `k_min = 4`. -/
theorem period_four_implies_kmin_four {S : ℕ → Prop}
    (h4 : S 4) (h_dvd : ∀ k, S k → 4 ∣ k) :
    S 4 ∧ ∀ k, 0 < k → S k → 4 ≤ k :=
  ⟨h4, fun k hkpos hk => Nat.le_of_dvd hkpos (h_dvd k hk)⟩

end HeightDecision

/-! ## Section 3: Exact Modular Arithmetic Obstruction Soundness (`A7`) -/

section ModularObstruction

/-- **Theorem A7 (Modular Obstruction Divisibility Soundness):**
If an integer system `∑ j, A i j * x j = k * b i` admits integer multipliers `y` with
`∀ j, (m : ℤ) ∣ ∑ i, y i * A i j`, then `(m : ℤ) ∣ k * (∑ i, y i * b i)` and
`(m / Nat.gcd m (∑ i, y i * b i).natAbs) ∣ k`. -/
theorem modular_obstruction_divisibility {M N : ℕ}
    (A : Fin M → Fin N → ℤ) (x : Fin N → ℤ) (b y : Fin M → ℤ) (k m : ℕ)
    (hm : 0 < m)
    (hsys : ∀ i : Fin M, (∑ j : Fin N, A i j * x j) = (k : ℤ) * b i)
    (hmod : ∀ j : Fin N, (m : ℤ) ∣ ∑ i : Fin M, y i * A i j) :
    ((m : ℤ) ∣ (k : ℤ) * (∑ i : Fin M, y i * b i)) ∧
    (m / Nat.gcd m (∑ i : Fin M, y i * b i).natAbs) ∣ k := by
  have hsum_eq : (k : ℤ) * (∑ i : Fin M, y i * b i) =
      ∑ j : Fin N, (∑ i : Fin M, y i * A i j) * x j := by
    calc (k : ℤ) * (∑ i : Fin M, y i * b i)
        = ∑ i : Fin M, y i * ((k : ℤ) * b i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin M, y i * (∑ j : Fin N, A i j * x j) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hsys i]
      _ = ∑ i : Fin M, ∑ j : Fin N, (y i * A i j) * x j := by
          refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin N, ∑ i : Fin M, (y i * A i j) * x j := Finset.sum_comm
      _ = ∑ j : Fin N, (∑ i : Fin M, y i * A i j) * x j := by
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hdvd_int : (m : ℤ) ∣ (k : ℤ) * (∑ i : Fin M, y i * b i) := by
    rw [hsum_eq]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hmod j) (x j)
  refine ⟨hdvd_int, ?_⟩
  set B := (∑ i : Fin M, y i * b i).natAbs
  have hdvd_nat : m ∣ k * B := by
    have h1 : (m : ℤ).natAbs ∣ ((k : ℤ) * (∑ i : Fin M, y i * b i)).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa [Int.natAbs_mul, B] using h1
  set g := Nat.gcd m B
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left B hm
  have hcop : Nat.Coprime (m / g) (B / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hmul : g * (m / g) ∣ g * (k * (B / g)) := by
    have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m B)
    have hB_eq : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right m B)
    rw [hm_eq, ← mul_assoc, mul_comm g k, mul_assoc, hB_eq]
    exact hdvd_nat
  have hdiv2 : (m / g) ∣ k * (B / g) := (Nat.mul_dvd_mul_iff_left hgpos).mp hmul
  exact hcop.dvd_of_dvd_mul_right hdiv2

end ModularObstruction

/-! ## Section 4: Full-Group Rational Rigidity Equivalence & Quantitative Slack Transfer (`B1`, `B2`) -/

section GroupAveraging

/-- **Theorem B2 (Quantitative Slack Transfer under Group Averaging):**
For a finite nonempty group `G` acting on a `G`-invariant set `P` with average `fbar` satisfying
`c fbar ≤ (1 / |G|) * ∑ g, c (act g f)` and `∀ g, c (act g f) ≤ d`, we have
`d - c fbar ≥ (d - c f) / |G|` (provided `act e0 f = f` for some identity element `e0`). -/
theorem quantitative_slack_avg_lower_bound {G X : Type*} [Fintype G] [DecidableEq G]
    (act : G → X → X) (c : X → ℝ) (d : ℝ) (f fbar : X) (e0 : G)
    (he0 : act e0 f = f)
    (hbound : ∀ g : G, c (act g f) ≤ d)
    (hconv : c fbar ≤ (∑ g : G, c (act g f)) / (Fintype.card G : ℝ)) :
    (d - c f) / (Fintype.card G : ℝ) ≤ d - c fbar := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨e0⟩
  have hsum_le : (∑ g : G, c (act g f)) ≤ ((Fintype.card G : ℝ) - 1) * d + c f := by
    have hsplit : ∑ g : G, c (act g f) =
        c (act e0 f) + ∑ g ∈ Finset.univ.erase e0, c (act g f) := by
      rw [Finset.add_sum_erase Finset.univ (fun g => c (act g f)) (Finset.mem_univ e0)]
    rw [hsplit, he0]
    have hrest : ∑ g ∈ Finset.univ.erase e0, c (act g f) ≤
        ∑ _g ∈ Finset.univ.erase e0, d := Finset.sum_le_sum fun g _ => hbound g
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_univ, nsmul_eq_mul] at hrest
    have h1le : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨e0⟩
    have hcast : ((Fintype.card G - 1 : ℕ) : ℝ) = (Fintype.card G : ℝ) - 1 := by
      rw [Nat.cast_sub h1le]; simp
    rw [hcast] at hrest
    linarith
  have hdiv : (∑ g : G, c (act g f)) / (Fintype.card G : ℝ) ≤
      d - (d - c f) / (Fintype.card G : ℝ) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hcard_pos]
    linarith
  linarith

/-- **Theorem B1 (Universal Rational Tightness Equivalence under Group Averaging):**
Under `G`-averaging preserving feasibility (`avg f ∈ P` and `∀ g, act g (avg f) = avg f`),
every feasible `f ∈ P` saturates `c f = d` **if and only if** every `G`-invariant `f ∈ P^G`
saturates `c f = d`. -/
theorem convex_group_avg_tight_iff {G X : Type*} [Fintype G] [DecidableEq G]
    (P : X → Prop) (act : G → X → X) (avg : X → X) (c : X → ℝ) (d : ℝ) (e0 : G)
    (he0 : ∀ f, act e0 f = f)
    (hbound : ∀ f, P f → c f ≤ d)
    (hinv : ∀ g f, P f → P (act g f))
    (havg_mem : ∀ f, P f → P (avg f))
    (havg_fix : ∀ f, P f → ∀ g, act g (avg f) = avg f)
    (havg_conv : ∀ f, P f → c (avg f) ≤ (∑ g : G, c (act g f)) / (Fintype.card G : ℝ)) :
    (∀ f, P f → c f = d) ↔ (∀ f, P f → (∀ g, act g f = f) → c f = d) := by
  constructor
  · intro hall f hf _; exact hall f hf
  · intro hsym f hf
    have hle := hbound f hf
    by_contra hne
    have hlt : c f < d := lt_of_le_of_ne hle hne
    have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨e0⟩
    have hslack := quantitative_slack_avg_lower_bound act c d f (avg f) e0 (he0 f)
      (fun g => hbound (act g f) (hinv g f hf)) (havg_conv f hf)
    have hpos : 0 < (d - c f) / (Fintype.card G : ℝ) := div_pos (by linarith) hcard_pos
    have havg_eq : c (avg f) = d := hsym (avg f) (havg_mem f hf) (havg_fix f hf)
    linarith

end GroupAveraging

/-! ## Section 5: Simultaneous Rigidity Optimization (`B5`) -/

section SimultaneousRigidity

/-- **Theorem B5a:** For positive weights `w e > 0` and nonnegative slacks `σ e ≥ 0`,
the weighted slack sum is `0` iff EVERY target edge in `T` has zero slack. -/
theorem joint_sum_slack_zero_iff_all_tight {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (w σ : ι → ℝ)
    (hw : ∀ e ∈ T, 0 < w e) (hσ : ∀ e ∈ T, 0 ≤ σ e) :
    (∑ e ∈ T, w e * σ e) = 0 ↔ ∀ e ∈ T, σ e = 0 := by
  have hnn : ∀ e ∈ T, 0 ≤ w e * σ e := fun e he => mul_nonneg (hw e he).le (hσ e he)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h e he
    rcases mul_eq_zero.mp (h e he) with h0 | h0
    · linarith [hw e he]
    · exact h0
  · intro h e he; rw [h e he, mul_zero]

/-- **Theorem B5b:** If each target edge `e ∈ T` (`T` nonempty) individually admits a positive-slack
witness, then a convex average `f_avg` satisfying concavity `σ e f_avg ≥ (1/|T|) * ∑ e' ∈ T, σ e (f e')`
has STRICTLY positive slack on EVERY `e ∈ T` simultaneously. -/
theorem joint_min_slack_pos_of_each_pos {ι X : Type*} [DecidableEq ι]
    (T : Finset ι) (hT : T.Nonempty) (σ : ι → X → ℝ) (f : ι → X) (f_avg : X)
    (hnn : ∀ e ∈ T, ∀ e' ∈ T, 0 ≤ σ e (f e'))
    (hpos : ∀ e ∈ T, 0 < σ e (f e))
    (hconc : ∀ e ∈ T, (∑ e' ∈ T, σ e (f e')) / (T.card : ℝ) ≤ σ e f_avg) :
    ∀ e ∈ T, 0 < σ e f_avg := by
  intro e he
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hsum_pos : 0 < ∑ e' ∈ T, σ e (f e') := by
    rw [← Finset.add_sum_erase T (fun e' => σ e (f e')) he]
    have hrest : 0 ≤ ∑ e' ∈ T.erase e, σ e (f e') :=
      Finset.sum_nonneg fun e' he' => hnn e he e' (Finset.mem_of_mem_erase he')
    linarith [hpos e he]
  exact lt_of_lt_of_le (div_pos hsum_pos hcard_pos) (hconc e he)

end SimultaneousRigidity

/-! ## Section 6: Full Finite Polyhedral Linearized Tangent-Cone Equivalence (`B6`) -/

section PolyhedralTangentCone

/-- **Theorem B6 (Full Finite Polyhedral Linearized Tangent-Cone Equivalence — Closing Wave 7 Caveat #1):**
Let `P = {x : Fin N → ℝ | ∀ i : Fin M, a i x ≤ b i}` be a finite polyhedron defined by linear
functionals `a i : (Fin N → ℝ) →ₗ[ℝ] ℝ`, let `U ∈ P`, and let `c : (Fin N → ℝ) →ₗ[ℝ] ℝ` be a linear
objective. Then there exists `V ∈ P` with `c V < c U` **if and only if** there exists an infinitesimal
direction `D : Fin N → ℝ` satisfying `a i D ≤ 0` on every active constraint `a i U = b i` and `c D < 0`. -/
theorem polyhedral_linearized_tangent_cone_iff {M N : ℕ}
    (a : Fin M → (Fin N → ℝ) →ₗ[ℝ] ℝ) (b : Fin M → ℝ) (c : (Fin N → ℝ) →ₗ[ℝ] ℝ)
    (U : Fin N → ℝ) (hU : ∀ i : Fin M, a i U ≤ b i) :
    (∃ V : Fin N → ℝ, (∀ i : Fin M, a i V ≤ b i) ∧ c V < c U) ↔
    (∃ D : Fin N → ℝ, (∀ i : Fin M, a i U = b i → a i D ≤ 0) ∧ c D < 0) := by
  constructor
  · rintro ⟨V, hV, hcV⟩
    refine ⟨V - U, fun i hact => ?_, ?_⟩
    · rw [map_sub, hact]; linarith [hV i]
    · rw [map_sub]; linarith
  · rintro ⟨D, hact, hcD⟩
    -- Build finite positive step bound ε > 0 over all inactive rows with a i D > 0!
    let S : Finset (Fin M) := Finset.univ.filter fun i => a i U < b i ∧ 0 < a i D
    let ratios : Finset ℝ := insert 1 (S.image fun i => (b i - a i U) / a i D)
    have hne : ratios.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
    let ε : ℝ := ratios.min' hne
    have hε_pos : 0 < ε := by
      have hmem : ε ∈ ratios := Finset.min'_mem ratios hne
      rcases Finset.mem_insert.mp hmem with h1 | himg
      · rw [h1]; norm_num
      · rcases Finset.mem_image.mp himg with ⟨i, hiS, hri⟩
        have hi := (Finset.mem_filter.mp hiS).2
        rw [← hri]
        exact div_pos (by linarith [hi.1]) hi.2
    refine ⟨U + ε • D, fun i => ?_, ?_⟩
    · rw [map_add, map_smul, smul_eq_mul]
      by_cases heq : a i U = b i
      · have hle0 : a i D ≤ 0 := hact i heq
        have hmul0 : ε * a i D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hle0
        linarith
      · have hlt : a i U < b i := lt_of_le_of_ne (hU i) heq
        by_cases hposD : 0 < a i D
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, hposD⟩
          have hmem : (b i - a i U) / a i D ∈ ratios :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiS)
          have hε_le : ε ≤ (b i - a i U) / a i D := Finset.min'_le ratios _ hmem
          have hmul : ε * a i D ≤ b i - a i U := (le_div_iff₀ hposD).mp hε_le
          linarith
        · have hle0 : a i D ≤ 0 := not_lt.mp hposD
          have hmul0 : ε * a i D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε_pos.le hle0
          linarith
    · rw [map_add, map_smul, smul_eq_mul]
      have hneg : ε * c D < 0 := mul_neg_of_pos_of_neg hε_pos hcD
      linarith

end PolyhedralTangentCone

/-! ## Section 7: Full Weighted 4-Cube `{0,1}^4` Integer-Specific Rigidity Separation (`C5`) -/

section FullHypercubeIntegerRigidity

/-- Weighted 4-cube `{0,1}^4` input weights `α = (1, 1, 1, 2)` (all triangle perimeters EVEN!). -/
def hc4Alpha : Fin 4 → ℕ := ![1, 1, 1, 2]

/-- Weighted Hamming distance on `{0,1}^4` with weights `α = (1, 1, 1, 2)`. -/
def hc4Dist (u v : Fin 4 → Bool) : ℕ :=
  ∑ i : Fin 4, if u i ≠ v i then hc4Alpha i else 0

/-- Output `ℓ₁` distance in `ℤ × ℤ`. -/
def z2Dist (p q : ℤ × ℤ) : ℤ := |p.1 - q.1| + |p.2 - q.2|

def p0 : Fin 4 → Bool := ![true, false, false, false]
def p1 : Fin 4 → Bool := ![false, true, false, false]
def p2 : Fin 4 → Bool := ![false, false, true, false]
def p3 : Fin 4 → Bool := ![false, false, false, true]
def h0 : Fin 4 → Bool := ![false, false, false, false]

/-- Scale-`k` full-cube `{0,1}^4` contraction with 4 pins `p0↦(0,0), p1↦(k,k), p2↦(0,k), p3↦(k,0)`. -/
def IsHC4Contraction (k : ℕ) (f : (Fin 4 → Bool) → ℤ × ℤ) : Prop :=
  f p0 = (0, 0) ∧
  f p1 = ((k : ℤ), (k : ℤ)) ∧
  f p2 = (0, (k : ℤ)) ∧
  f p3 = ((k : ℤ), 0) ∧
  (∀ w, 0 ≤ (f w).1 ∧ (f w).1 ≤ (k : ℤ) ∧ 0 ≤ (f w).2 ∧ (f w).2 ≤ (k : ℤ)) ∧
  (∀ u v, z2Dist (f u) (f v) ≤ (k : ℤ) * (hc4Dist u v : ℤ))

/-- **Theorem C5 (Full Weighted 4-Cube `{0,1}^4` Integer-Specific Rigidity Separation — Closing Wave 7 Caveat #4):**
On the FULL weighted 4-cube `{0,1}^4` (`α = (1,1,1,2)`, 16 words, 32 edges, genuine Boolean-cube
metric!), the single hypercube edge `e* = (h0, p3) = (0000, 0001)` (weight `2`):
1. Is feasible at `k = 1` on ALL 16 words of `{0,1}^4`,
2. Is **UNIVERSALLY TIGHT** (`z2Dist (f h0) (f p3) = 2`) across EVERY full-cube `k = 1` contraction,
3. Admits an explicit full-cube contraction at **`k = 2`** with **STRICT SLACK** (`z2Dist (f h0) (f p3) = 2 < 4`)! -/
theorem full_hypercube4_scale1_tight_scale2_slack :
    (∃ f, IsHC4Contraction 1 f) ∧
    (∀ f, IsHC4Contraction 1 f → z2Dist (f h0) (f p3) = 2) ∧
    (∃ f, IsHC4Contraction 2 f ∧ z2Dist (f h0) (f p3) < 2 * (hc4Dist h0 p3 : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Explicit full-cube k=1 witness: w 3 = true ↦ (1, 0); else pins or (0, 1)
    let f1 : (Fin 4 → Bool) → ℤ × ℤ := fun w =>
      if w 3 then (1, 0)
      else if w = p0 then (0, 0)
      else if w = p1 then (1, 1)
      else (0, 1)
    refine ⟨f1, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · intro w; revert w; decide
    · intro u v; revert u v; decide
  · -- Universal tightness of edge (h0, p3) at k=1!
    intro f ⟨hp0, hp1, hp2, hp3, hbox, hcontr⟩
    have h0b := hbox h0
    have c0 : z2Dist (f h0) (f p0) ≤ 1 := by
      have := hcontr h0 p0
      have hd : hc4Dist h0 p0 = 1 := by decide
      rw [hd] at this; simpa using this
    have c1 : z2Dist (f h0) (f p1) ≤ 1 := by
      have := hcontr h0 p1
      have hd : hc4Dist h0 p1 = 1 := by decide
      rw [hd] at this; simpa using this
    have c2 : z2Dist (f h0) (f p2) ≤ 1 := by
      have := hcontr h0 p2
      have hd : hc4Dist h0 p2 = 1 := by decide
      rw [hd] at this; simpa using this
    rw [hp0, z2Dist] at c0
    rw [hp1, z2Dist] at c1
    rw [hp2, z2Dist] at c2
    rw [hp3, z2Dist]
    simp only [Nat.cast_one] at c0 c1 c2 h0b ⊢
    rcases h0b with ⟨hx0, hx1, hy0, hy1⟩
    have hx_abs : |(f h0).1 - 0| = (f h0).1 := by rw [sub_zero]; exact abs_of_nonneg hx0
    have hy_abs : |(f h0).2 - 0| = (f h0).2 := by rw [sub_zero]; exact abs_of_nonneg hy0
    have hx1_abs : |(f h0).1 - 1| = 1 - (f h0).1 := by
      rw [abs_of_nonpos (by omega)]; omega
    have hy1_abs : |(f h0).2 - 1| = 1 - (f h0).2 := by
      rw [abs_of_nonpos (by omega)]; omega
    rw [hx_abs, hy_abs] at c0
    rw [hx1_abs, hy1_abs] at c1
    rw [hx_abs, hy1_abs] at c2
    rw [hx1_abs, hy_abs]
    omega
  · -- Explicit full-cube k=2 witness with strict slack: non-pins ↦ (1, 1)!
    let f2 : (Fin 4 → Bool) → ℤ × ℤ := fun w =>
      if w = p0 then (0, 0)
      else if w = p1 then (2, 2)
      else if w = p2 then (0, 2)
      else if w = p3 then (2, 0)
      else (1, 1)
    refine ⟨f2, ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩, by decide⟩
    · intro w; revert w; decide
    · intro u v; revert u v; decide

end FullHypercubeIntegerRigidity

end Emergence.Phase51ArithmeticCompletion
