module

public import Emergence.ParityLocking
import Mathlib.Tactic.Linarith

/-! # Parity-Lattice Kirszbraun Extension for `R ≤ 2` and Unconditional Scale-1 Existence

Machine-checked Lean 4 formalization of Captain Wave `CW-20261209-P33` Rank 2
(Captain 3 Proposal 1 + Independent Adversarial Audit Upgrade):

1. **Exact 1-Point Parity-Lattice Kirszbraun Step (`r2_parity_kirszbraun_step`):**
   Given a finite nonempty subset `S : Finset (I → Bool)` and a checkerboard parity-locked
   scale-`k` contraction `f : (I → Bool) → Fin 2 → Nat` on `S` with box bounds
   `f y 0 ≤ M₀`, `f y 1 ≤ M₁` (`1 ≤ M₀ + M₁`), any new word `x : I → Bool` admits an explicit
   integer pair `(y₀, y₁) ∈ [0, M₀] × [0, M₁]` via rotated coordinates `u₊ = y₀ + y₁`,
   `u₋ = y₀ - y₁` preserving both contraction to every `y ∈ S` and exact vertex parity
   `(y₀ + y₁ + k * wordWt a x) % 2 = 0`.
2. **Full-Cube Parity-Kirszbraun Extension (`r2_fin2_extend_to_full_cube`):**
   By induction on `Finset.univ \ S`, any checkerboard-locked contraction on `S` extends to
   the entire hypercube `{0,1}^I` at the exact same scale `k`.
3. **Exact Scale-by-Scale `X-A` for All `Mod2Balanced` `R ≤ 2` HEIs (`r2_mod2Balanced_xa_iff`):**
   For ANY `Mod2Balanced` HEI `(L, R, a, b')` with `Fintype.card J ≤ 2` (arbitrary parties `p`,
   arbitrary crossing LHS regions `L`, arbitrary non-uniform weights `a, b'`), any domain `D`
   containing all pins (in particular `D = Weighted.realizable L`), and ANY scale `k ≥ 1`:
   `Nonempty (Cert L R a b' D k) ↔ Nonempty (Cert L R a b' (fun _ => True) k)`.
   *(Prior-work attribution: the companion even-scale theorem for arbitrary unbalanced `R ≤ 2`
   HEIs is already formally proved in `Emergence.LaminarAndSemigroup.r2_even_full_cube_iff_realizable`.)*
4. **Unconditional `k_min = 1` Theorem (`r2_mod2Balanced_pinLipschitz_k1`):**
   Starting the parity-locked induction directly from the pin image `S₀ = Finset.univ.image (pin L)`
   proves that EVERY `Mod2Balanced`, pin-Lipschitz HEI with `Fintype.card J ≤ 2` admits an
   unrestricted scale-1 full-cube integer contraction map (`Nonempty (Cert L R a b' (fun _ => True) 1)`),
   and therefore `Spec(Q) = Spec^A(Q) = ℕ_{≥1}`. Hence balanced/superbalanced `k_min ≥ 2` and
   balanced `X-A` obstructions begin strictly at `R ≥ 3`.
5. **Sharpness Counterexample (`unbalanced_r2_k1_extension_fails`):**
   Explicit 4-word unbalanced `R = 2` map at `k = 1` whose 1-point extension to `0000` is
   forced to `(1/2, 1/2) ∉ ℤ²`, showing `Mod2Balanced` (at odd scale `k`) is strictly sharp. -/

@[expose] public section
namespace Emergence.ParityKirszbraun

open Weighted Counts ParityLocking
open scoped BigOperators

/-! ## Section 1 · Elementary `Fin 2` `ℓ₁` and Rotated-Coordinate Helpers -/

private theorem dist_int_eq (u v : Nat) :
    (Nat.dist u v : Int) = |(u : Int) - (v : Int)| := by
  unfold Nat.dist
  by_cases h : v ≤ u
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

private theorem l1_fin2_int (u v : Fin 2 → Nat) :
    (l1 u v : Int) = |(u 0 : Int) - (v 0 : Int)| + |(u 1 : Int) - (v 1 : Int)| := by
  unfold l1
  rw [Fin.sum_univ_two]
  push_cast
  rw [dist_int_eq, dist_int_eq]

private theorem l1_fin2_eq_max_rot (u v : Fin 2 → Nat) :
    (l1 u v : Int) =
      max |((u 0 : Int) + (u 1 : Int)) - ((v 0 : Int) + (v 1 : Int))|
          |((u 0 : Int) - (u 1 : Int)) - ((v 0 : Int) - (v 1 : Int))| := by
  rw [l1_fin2_int]
  set a : Int := (u 0 : Int) - (v 0 : Int)
  set b : Int := (u 1 : Int) - (v 1 : Int)
  have h1 : ((u 0 : Int) + (u 1 : Int)) - ((v 0 : Int) + (v 1 : Int)) = a + b := by omega
  have h2 : ((u 0 : Int) - (u 1 : Int)) - ((v 0 : Int) - (v 1 : Int)) = a - b := by omega
  rw [h1, h2]
  rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 (a + b) with hp | hp <;>
    rcases le_total 0 (a - b) with hm | hm
  all_goals
    try rw [abs_of_nonneg ha]
    try rw [abs_of_nonpos ha]
    try rw [abs_of_nonneg hb]
    try rw [abs_of_nonpos hb]
    try rw [abs_of_nonneg hp]
    try rw [abs_of_nonpos hp]
    try rw [abs_of_nonneg hm]
    try rw [abs_of_nonpos hm]
    omega

private theorem distance_triangle_nat {I : Type} [Fintype I] (a : I → Nat) (x y z : I → Bool) :
    distance a x z ≤ distance a x y + distance a y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases x i <;> cases y i <;> cases z i <;> simp

private theorem distance_symm_nat {I : Type} [Fintype I] (a : I → Nat) (x y : I → Bool) :
    distance a x y = distance a y x := by
  unfold distance
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp

private theorem finset_exists_max {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (g : α → Int) : ∃ m : Int, (∃ y ∈ S, g y = m) ∧ ∀ y ∈ S, g y ≤ m := by
  obtain ⟨y₀, hy₀, hmax⟩ := S.exists_max_image g hS
  exact ⟨g y₀, ⟨y₀, hy₀, rfl⟩, hmax⟩

private theorem finset_exists_min {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (g : α → Int) : ∃ m : Int, (∃ y ∈ S, g y = m) ∧ ∀ y ∈ S, m ≤ g y := by
  obtain ⟨y₀, hy₀, hmin⟩ := S.exists_min_image g hS
  exact ⟨g y₀, ⟨y₀, hy₀, rfl⟩, hmin⟩

/-! ## Section 2 · Exact 1-Point Parity-Lattice Kirszbraun Step (`Fin 2`) -/

section Fin2Kirszbraun

variable {I : Type} [Fintype I]

/-- Core 1-point parity-preserving extension lemma for `Fin 2` on a nonempty finite subset `S`. -/
theorem r2_parity_kirszbraun_step [DecidableEq (I → Bool)]
    (a : I → Nat) (k M0 M1 : Nat) (hM : 1 ≤ M0 + M1)
    (S : Finset (I → Bool)) (hS : S.Nonempty)
    (f : (I → Bool) → Fin 2 → Nat)
    (hbound : ∀ y ∈ S, f y 0 ≤ M0 ∧ f y 1 ≤ M1)
    (hcon : ∀ y ∈ S, ∀ z ∈ S, l1 (f y) (f z) ≤ k * distance a y z)
    (hpar : ∀ y ∈ S, (f y 0 + f y 1 + k * wordWt a y) % 2 = 0)
    (x : I → Bool) :
    ∃ u : Fin 2 → Nat,
      u 0 ≤ M0 ∧ u 1 ≤ M1 ∧
      (u 0 + u 1 + k * wordWt a x) % 2 = 0 ∧
      ∀ y ∈ S, l1 u (f y) ≤ k * distance a x y := by
  -- Define rotated upper/lower envelopes Lp, Up, Lm, Um over S
  let gp_lo : (I → Bool) → Int := fun y => (f y 0 : Int) + (f y 1 : Int) - (k * distance a x y : Int)
  let gp_hi : (I → Bool) → Int := fun y => (f y 0 : Int) + (f y 1 : Int) + (k * distance a x y : Int)
  let gm_lo : (I → Bool) → Int := fun y => (f y 0 : Int) - (f y 1 : Int) - (k * distance a x y : Int)
  let gm_hi : (I → Bool) → Int := fun y => (f y 0 : Int) - (f y 1 : Int) + (k * distance a x y : Int)
  obtain ⟨Lp, ⟨yp_l, hyp_l, hLp_eq⟩, hLp_ge⟩ := finset_exists_max S hS gp_lo
  obtain ⟨Up, ⟨yp_u, hyp_u, hUp_eq⟩, hUp_le⟩ := finset_exists_min S hS gp_hi
  obtain ⟨Lm, ⟨ym_l, hym_l, hLm_eq⟩, hLm_ge⟩ := finset_exists_max S hS gm_lo
  obtain ⟨Um, ⟨ym_u, hym_u, hUm_eq⟩, hUm_le⟩ := finset_exists_min S hS gm_hi

  -- Helper: four sign-expanded Lipschitz inequalities between any y, z ∈ S via x (zero `abs`!)
  have hlip : ∀ y ∈ S, ∀ z ∈ S,
      ((f y 0 : Int) - (f z 0 : Int) + ((f y 1 : Int) - (f z 1 : Int)) ≤ (k * distance a x y : Int) + (k * distance a x z : Int)) ∧
      ((f y 0 : Int) - (f z 0 : Int) - ((f y 1 : Int) - (f z 1 : Int)) ≤ (k * distance a x y : Int) + (k * distance a x z : Int)) ∧
      (-((f y 0 : Int) - (f z 0 : Int)) + ((f y 1 : Int) - (f z 1 : Int)) ≤ (k * distance a x y : Int) + (k * distance a x z : Int)) ∧
      (-((f y 0 : Int) - (f z 0 : Int)) - ((f y 1 : Int) - (f z 1 : Int)) ≤ (k * distance a x y : Int) + (k * distance a x z : Int)) := by
    intro y hy z hz
    have h1 : (l1 (f y) (f z) : Int) ≤ (k * distance a y z : Int) := by exact_mod_cast hcon y hy z hz
    have htri : distance a y z ≤ distance a y x + distance a x z := distance_triangle_nat a y x z
    rw [distance_symm_nat a y x] at htri
    have h2 : (k * distance a y z : Int) ≤ (k * distance a x y : Int) + (k * distance a x z : Int) := by
      have : k * distance a y z ≤ k * distance a x y + k * distance a x z := by
        calc k * distance a y z ≤ k * (distance a x y + distance a x z) := Nat.mul_le_mul_left k htri
          _ = k * distance a x y + k * distance a x z := Nat.mul_add _ _ _
      exact_mod_cast this
    rw [l1_fin2_int] at h1
    have ha0 := le_abs_self ((f y 0 : Int) - (f z 0 : Int))
    have hb0 := neg_le_abs ((f y 0 : Int) - (f z 0 : Int))
    have ha1 := le_abs_self ((f y 1 : Int) - (f z 1 : Int))
    have hb1 := neg_le_abs ((f y 1 : Int) - (f z 1 : Int))
    exact ⟨by omega, by omega, by omega, by omega⟩

  -- All key envelope inequalities (zero `abs`, instant `omega`!)
  have hLp_Up : Lp ≤ Up := by
    have := (hlip yp_l hyp_l yp_u hyp_u).1
    dsimp [gp_lo, gp_hi] at hLp_eq hUp_eq; omega
  have hLm_Um : Lm ≤ Um := by
    have := (hlip ym_l hym_l ym_u hym_u).2.1
    dsimp [gm_lo, gm_hi] at hLm_eq hUm_eq; omega
  have hLp_Lm : Lp + Lm ≤ 2 * (M0 : Int) := by
    have h1 := (hlip yp_l hyp_l ym_l hym_l).2.2.1
    have h2 := (hlip yp_l hyp_l ym_l hym_l).1
    have hb1 : (f yp_l 0 : Int) ≤ M0 := by exact_mod_cast (hbound yp_l hyp_l).1
    have hb2 : (f ym_l 0 : Int) ≤ M0 := by exact_mod_cast (hbound ym_l hym_l).1
    dsimp [gp_lo, gm_lo] at hLp_eq hLm_eq; omega
  have hUp_Um : 0 ≤ Up + Um := by
    have h1 := (hlip ym_u hym_u yp_u hyp_u).2.2.1
    have h2 := (hlip ym_u hym_u yp_u hyp_u).1
    dsimp [gp_hi, gm_hi] at hUp_eq hUm_eq; omega
  have hLp_Um : Lp - Um ≤ 2 * (M1 : Int) := by
    have h1 := (hlip yp_l hyp_l ym_u hym_u).1
    have h2 := (hlip yp_l hyp_l ym_u hym_u).2.2.1
    have hb1 : (f yp_l 1 : Int) ≤ M1 := by exact_mod_cast (hbound yp_l hyp_l).2
    have hb2 : (f ym_u 1 : Int) ≤ M1 := by exact_mod_cast (hbound ym_u hym_u).2
    dsimp [gp_lo, gm_hi] at hLp_eq hUm_eq; omega
  have hLm_Up : Lm ≤ Up := by
    have h1 := (hlip ym_l hym_l yp_u hyp_u).2.1
    have h2 := (hlip ym_l hym_l yp_u hyp_u).1
    dsimp [gm_lo, gp_hi] at hLm_eq hUp_eq; omega
  have hNegUm_Up : -Um ≤ Up := by omega
  have h0_Up : 0 ≤ Up := by
    have h0 : (0 : Int) ≤ (f yp_u 0 : Int) := Int.natCast_nonneg _
    have h1 : (0 : Int) ≤ (f yp_u 1 : Int) := Int.natCast_nonneg _
    have hd : (0 : Int) ≤ (k * distance a x yp_u : Int) := Int.natCast_nonneg _
    dsimp [gp_hi] at hUp_eq; omega
  have hLp_M : Lp ≤ (M0 : Int) + (M1 : Int) := by
    have hb1 : (f yp_l 0 : Int) ≤ M0 := by exact_mod_cast (hbound yp_l hyp_l).1
    have hb2 : (f yp_l 1 : Int) ≤ M1 := by exact_mod_cast (hbound yp_l hyp_l).2
    have hd : (0 : Int) ≤ (k * distance a x yp_l : Int) := Int.natCast_nonneg _
    dsimp [gp_lo] at hLp_eq; omega
  have hLm_M0 : Lm ≤ (M0 : Int) := by
    have hb1 : (f ym_l 0 : Int) ≤ M0 := by exact_mod_cast (hbound ym_l hym_l).1
    have h1 : (0 : Int) ≤ (f ym_l 1 : Int) := Int.natCast_nonneg _
    have hd : (0 : Int) ≤ (k * distance a x ym_l : Int) := Int.natCast_nonneg _
    dsimp [gm_lo] at hLm_eq; omega
  have hNegM1_Um : -(M1 : Int) ≤ Um := by
    have h0 : (0 : Int) ≤ (f ym_u 0 : Int) := Int.natCast_nonneg _
    have hb2 : (f ym_u 1 : Int) ≤ M1 := by exact_mod_cast (hbound ym_u hym_u).2
    have hd : (0 : Int) ≤ (k * distance a x ym_u : Int) := Int.natCast_nonneg _
    dsimp [gm_hi] at hUm_eq; omega

  -- Exact parity of all 4 envelopes: each ≡ (k * wordWt a x) (mod 2)
  let px : Int := ((k * wordWt a x) % 2 : Nat)
  have hpx_01 : px = 0 ∨ px = 1 := by
    dsimp [px]
    have : (k * wordWt a x) % 2 < 2 := Nat.mod_lt _ (by omega)
    omega
  have henv_par : ∀ y ∈ S,
      (gp_lo y) % 2 = px ∧ (gp_hi y) % 2 = px ∧ (gm_lo y) % 2 = px ∧ (gm_hi y) % 2 = px := by
    intro y hy
    have hp := hpar y hy
    have hd := distance_mod_two a x y
    have hmul : (k * distance a x y) % 2 = (k * (wordWt a x + wordWt a y)) % 2 := by
      rw [Nat.mul_mod, hd, ← Nat.mul_mod]
    have hkd : (k * distance a x y) % 2 = ((k * wordWt a x) + (k * wordWt a y)) % 2 := by
      rw [hmul, Nat.mul_add]
    dsimp [gp_lo, gp_hi, gm_lo, gm_hi, px]
    omega

  have hLp_par : Lp % 2 = px := hLp_eq ▸ (henv_par yp_l hyp_l).1
  have hUp_par : Up % 2 = px := hUp_eq ▸ (henv_par yp_u hyp_u).2.1
  have hLm_par : Lm % 2 = px := hLm_eq ▸ (henv_par ym_l hym_l).2.2.1
  have hUm_par : Um % 2 = px := hUm_eq ▸ (henv_par ym_u hym_u).2.2.2

  -- Step 3: Interval [Ap, Bp] for u₊ (decompose max/min cleanly -> zero heartbeat overhead!)
  let Ap : Int := max (max Lp 0) (max Lm (-Um))
  let Bp : Int := min (min Up ((M0 : Int) + (M1 : Int))) (min (2 * (M0 : Int) - Lm) (Um + 2 * (M1 : Int)))
  have hAp_le_Bp : Ap ≤ Bp := by
    have h1 : max Lp 0 ≤ Up := max_le hLp_Up h0_Up
    have h2 : max Lp 0 ≤ (M0 : Int) + (M1 : Int) := max_le hLp_M (by omega)
    have h3 : max Lp 0 ≤ 2 * (M0 : Int) - Lm := max_le (by omega) (by omega)
    have h4 : max Lp 0 ≤ Um + 2 * (M1 : Int) := max_le (by omega) (by omega)
    have h5 : max Lm (-Um) ≤ Up := max_le hLm_Up hNegUm_Up
    have h6 : max Lm (-Um) ≤ (M0 : Int) + (M1 : Int) := max_le (by omega) (by omega)
    have h7 : max Lm (-Um) ≤ 2 * (M0 : Int) - Lm := max_le (by omega) (by omega)
    have h8 : max Lm (-Um) ≤ Um + 2 * (M1 : Int) := max_le (by omega) (by omega)
    exact le_min (le_min (max_le h1 h5) (max_le h2 h6)) (le_min (max_le h3 h7) (max_le h4 h8))

  -- Step 4: Choose u₊ ∈ [Ap, Bp] with u₊ % 2 = px
  let up : Int := if Ap % 2 = px then Ap else Ap + 1
  have hup_par : up % 2 = px := by
    dsimp [up]; split_ifs <;> omega
  have hup_ge : Ap ≤ up := by
    dsimp [up]; split_ifs <;> omega
  have hup_le : up ≤ Bp := by
    dsimp [up]
    split_ifs with h
    · exact hAp_le_Bp
    · -- Since Ap % 2 ≠ px, Ap must equal 0 (the ONLY branch of Ap not ≡ px mod 2), so Ap = 0 and px = 1!
      have hAp_zero : Ap = 0 ∧ px = 1 := by
        have hAp_mem : Ap = Lp ∨ Ap = 0 ∨ Ap = Lm ∨ Ap = -Um := by
          rcases max_choice (max Lp 0) (max Lm (-Um)) with hA | hA
          · rcases max_choice Lp 0 with hB | hB
            · left; exact hA.trans hB
            · right; left; exact hA.trans hB
          · rcases max_choice Lm (-Um) with hB | hB
            · right; right; left; exact hA.trans hB
            · right; right; right; exact hA.trans hB
        rcases hAp_mem with heq | heq | heq | heq
        · exfalso; apply h; rw [heq]; exact hLp_par
        · exact ⟨heq, by omega⟩
        · exfalso; apply h; rw [heq]; exact hLm_par
        · exfalso; apply h; rw [heq]; omega
      -- Now Ap + 1 = 1 ≤ each of the 4 branches of Bp!
      have hBp_ge1 : (1 : Int) ≤ Bp := by
        have hBp0 : (0 : Int) ≤ Bp := by linarith [hAp_zero.1, hAp_le_Bp]
        have h1 : (1 : Int) ≤ Up := by have := le_trans hBp0 (le_trans (min_le_left _ _) (min_le_left _ _)); omega
        have h2 : (1 : Int) ≤ (M0 : Int) + (M1 : Int) := by omega
        have h3 : (1 : Int) ≤ 2 * (M0 : Int) - Lm := by have := le_trans hBp0 (le_trans (min_le_right _ _) (min_le_left _ _)); omega
        have h4 : (1 : Int) ≤ Um + 2 * (M1 : Int) := by have := le_trans hBp0 (le_trans (min_le_right _ _) (min_le_right _ _)); omega
        exact le_min (le_min h1 h2) (le_min h3 h4)
      linarith [hAp_zero.1, hBp_ge1]

  -- Step 5: Interval [Am, Bm] for u₋; every lower bound has parity px!
  let Am : Int := max Lm (max (-up) (up - 2 * (M1 : Int)))
  let Bm : Int := min Um (min (2 * (M0 : Int) - up) up)
  have hup_Lp : Lp ≤ up := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hup_ge
  have hup_0 : 0 ≤ up := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hup_ge
  have hup_Lm : Lm ≤ up := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hup_ge
  have hup_nUm : -Um ≤ up := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hup_ge
  have hup_Up : up ≤ Up := le_trans hup_le (le_trans (min_le_left _ _) (min_le_left _ _))
  have hup_M : up ≤ (M0 : Int) + (M1 : Int) := le_trans hup_le (le_trans (min_le_left _ _) (min_le_right _ _))
  have hup_2M0 : up ≤ 2 * (M0 : Int) - Lm := le_trans hup_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hup_2M1 : up ≤ Um + 2 * (M1 : Int) := le_trans hup_le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hAm_le_Bm : Am ≤ Bm := by
    exact le_min
      (max_le hLm_Um (max_le (by omega) (by omega)))
      (le_min (max_le (by omega) (max_le (by omega) (by omega)))
              (max_le hup_Lm (max_le (by omega) (by omega))))
  have hAm_par : Am % 2 = px := by
    dsimp only [Am]
    rcases max_choice Lm (max (-up) (up - 2 * (M1 : Int))) with h1 | h1
    · rw [h1]; exact hLm_par
    · rcases max_choice (-up) (up - 2 * (M1 : Int)) with h2 | h2
      · rw [h1, h2]; omega
      · rw [h1, h2]; omega

  let um : Int := Am
  have hum_Lm : Lm ≤ um := le_max_left _ _
  have hum_nup : -up ≤ um := le_trans (le_max_left _ _) (le_max_right _ _)
  have hum_2M1 : up - 2 * (M1 : Int) ≤ um := le_trans (le_max_right _ _) (le_max_right _ _)
  have hum_Um : um ≤ Um := le_trans hAm_le_Bm (min_le_left _ _)
  have hum_2M0 : um ≤ 2 * (M0 : Int) - up := le_trans hAm_le_Bm (le_trans (min_le_right _ _) (min_le_left _ _))
  have hum_up : um ≤ up := le_trans hAm_le_Bm (le_trans (min_le_right _ _) (min_le_right _ _))
  have hum_par : um % 2 = px := hAm_par

  -- Step 6: Recover exact Nat coordinates y0 = (up + um)/2, y1 = (up - um)/2
  have hsum_even : (up + um) % 2 = 0 := by omega
  have hdiff_even : (up - um) % 2 = 0 := by omega
  have hy0_nn : 0 ≤ (up + um) / 2 := by omega
  have hy1_nn : 0 ≤ (up - um) / 2 := by omega
  let y0 : Nat := ((up + um) / 2).toNat
  let y1 : Nat := ((up - um) / 2).toNat
  have hy0_eq : (y0 : Int) = (up + um) / 2 := Int.toNat_of_nonneg hy0_nn
  have hy1_eq : (y1 : Int) = (up - um) / 2 := Int.toNat_of_nonneg hy1_nn
  have hrot_p : (y0 : Int) + (y1 : Int) = up := by omega
  have hrot_m : (y0 : Int) - (y1 : Int) = um := by omega

  refine ⟨![y0, y1], ?_, ?_, ?_, ?_⟩
  · -- y0 ≤ M0
    have : (y0 : Int) ≤ (M0 : Int) := by omega
    exact_mod_cast this
  · -- y1 ≤ M1
    have : (y1 : Int) ≤ (M1 : Int) := by omega
    exact_mod_cast this
  · -- parity: (y0 + y1 + k * wordWt a x) % 2 = 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [px] at hup_par
    omega
  · -- contraction to every y ∈ S
    intro y hy
    have h1 : gp_lo y ≤ Lp := hLp_ge y hy
    have h2 : Up ≤ gp_hi y := hUp_le y hy
    have h3 : gm_lo y ≤ Lm := hLm_ge y hy
    have h4 : Um ≤ gm_hi y := hUm_le y hy
    have h_int : (l1 ![y0, y1] (f y) : Int) ≤ (k * distance a x y : Int) := by
      rw [l1_fin2_eq_max_rot]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hrot_p, hrot_m]
      apply max_le
      · rw [abs_le]
        dsimp [gp_lo, gp_hi] at h1 h2
        exact ⟨by omega, by omega⟩
      · rw [abs_le]
        dsimp [gm_lo, gm_hi] at h3 h4
        exact ⟨by omega, by omega⟩
    exact_mod_cast h_int

/-- Inductively extend any checkerboard-locked `Fin 2` contraction on a nonempty `S` to the full cube `{0,1}^I`. -/
theorem r2_fin2_extend_to_full_cube [DecidableEq (I → Bool)]
    (a : I → Nat) (k M0 M1 : Nat) (hM : 1 ≤ M0 + M1)
    (S : Finset (I → Bool)) (hS : S.Nonempty)
    (f : (I → Bool) → Fin 2 → Nat)
    (hbound : ∀ y ∈ S, f y 0 ≤ M0 ∧ f y 1 ≤ M1)
    (hcon : ∀ y ∈ S, ∀ z ∈ S, l1 (f y) (f z) ≤ k * distance a y z)
    (hpar : ∀ y ∈ S, (f y 0 + f y 1 + k * wordWt a y) % 2 = 0) :
    ∃ g : (I → Bool) → Fin 2 → Nat,
      (∀ y ∈ S, g y = f y) ∧
      (∀ x, g x 0 ≤ M0 ∧ g x 1 ≤ M1) ∧
      (∀ x y, l1 (g x) (g y) ≤ k * distance a x y) ∧
      (∀ x, (g x 0 + g x 1 + k * wordWt a x) % 2 = 0) := by
  classical
  -- Induct on cardinality of complement `T = Finset.univ \ S`
  suffices ∀ (n : Nat) (S : Finset (I → Bool)),
      (Finset.univ \ S).card = n →
      S.Nonempty →
      ∀ f : (I → Bool) → Fin 2 → Nat,
      (∀ y ∈ S, f y 0 ≤ M0 ∧ f y 1 ≤ M1) →
      (∀ y ∈ S, ∀ z ∈ S, l1 (f y) (f z) ≤ k * distance a y z) →
      (∀ y ∈ S, (f y 0 + f y 1 + k * wordWt a y) % 2 = 0) →
      ∃ g : (I → Bool) → Fin 2 → Nat,
        (∀ y ∈ S, g y = f y) ∧
        (∀ x, g x 0 ≤ M0 ∧ g x 1 ≤ M1) ∧
        (∀ x y, l1 (g x) (g y) ≤ k * distance a x y) ∧
        (∀ x, (g x 0 + g x 1 + k * wordWt a x) % 2 = 0) by
    exact this (Finset.univ \ S).card S rfl hS f hbound hcon hpar
  intro n
  induction n with
  | zero =>
    intro S hcard _ f hbound hcon hpar
    have hS_univ : ∀ x, x ∈ S := by
      intro x
      by_contra hx
      have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hpos : 0 < (Finset.univ \ S).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    exact ⟨f, fun _ _ => rfl, fun x => hbound x (hS_univ x),
      fun x y => hcon x (hS_univ x) y (hS_univ y), fun x => hpar x (hS_univ x)⟩
  | succ m ih =>
    intro S hcard hS f hbound hcon hpar
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x0, hx_sdiff⟩ := hne
    have hx_not : x0 ∉ S := (Finset.mem_sdiff.mp hx_sdiff).2
    obtain ⟨u, hu0, hu1, hup, hucon⟩ :=
      r2_parity_kirszbraun_step a k M0 M1 hM S hS f hbound hcon hpar x0
    let f' : (I → Bool) → Fin 2 → Nat := fun z => if z = x0 then u else f z
    let S' : Finset (I → Bool) := insert x0 S
    have hcard' : (Finset.univ \ S').card = m := by
      have hsub : Finset.univ \ S' = (Finset.univ \ S).erase x0 := by
        ext z; simp [S', Finset.mem_sdiff, Finset.mem_erase]
      rw [hsub, Finset.card_erase_of_mem hx_sdiff, hcard]; omega
    have hbound' : ∀ y ∈ S', f' y 0 ≤ M0 ∧ f' y 1 ≤ M1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · simp [f', hu0, hu1]
      · have hne' : y ≠ x0 := fun h => hx_not (h ▸ hyS)
        simp [f', hne', hbound y hyS]
    have hcon' : ∀ y ∈ S', ∀ z ∈ S', l1 (f' y) (f' z) ≤ k * distance a y z := by
      intro y hy z hz
      rcases Finset.mem_insert.mp hy with hy_eq | hyS <;> rcases Finset.mem_insert.mp hz with hz_eq | hzS
      · rw [hy_eq, hz_eq]; simp [f', l1, Nat.dist]
      · have hne' : z ≠ x0 := fun h => hx_not (h ▸ hzS)
        rw [hy_eq]; simp only [f', ↓reduceIte, hne']
        exact hucon z hzS
      · have hne' : y ≠ x0 := fun h => hx_not (h ▸ hyS)
        rw [hz_eq]; simp only [f', ↓reduceIte, hne']
        have hsymm : l1 (f y) u = l1 u (f y) := by
          unfold l1; apply Finset.sum_congr rfl; intro j _; exact Nat.dist_comm _ _
        rw [hsymm, distance_symm_nat]
        exact hucon y hyS
      · have hney : y ≠ x0 := fun h => hx_not (h ▸ hyS)
        have hnez : z ≠ x0 := fun h => hx_not (h ▸ hzS)
        simp only [f', hney, hnez, ↓reduceIte]
        exact hcon y hyS z hzS
    have hpar' : ∀ y ∈ S', (f' y 0 + f' y 1 + k * wordWt a y) % 2 = 0 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with hy_eq | hyS
      · rw [hy_eq]; simp [f', hup]
      · have hne' : y ≠ x0 := fun h => hx_not (h ▸ hyS)
        simp [f', hne', hpar y hyS]
    obtain ⟨g, hg_eq, hg_bnd, hg_con, hg_par⟩ :=
      ih S' hcard' (Finset.insert_nonempty x0 S) f' hbound' hcon' hpar'
    refine ⟨g, ?_, hg_bnd, hg_con, hg_par⟩
    intro y hy
    have hne' : y ≠ x0 := fun h => hx_not (h ▸ hy)
    rw [hg_eq y (Finset.mem_insert_of_mem hy)]
    simp [f', hne']

end Fin2Kirszbraun

/-! ## Section 3 · Main Theorems for Arbitrary `Fintype.card J ≤ 2` HEIs -/

section MainTheorems

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}

/-- Pin-Lipschitz condition at scale `k`: the native pins `(pin L c ↦ k·b'·pin R c)`
satisfy pairwise weighted `ℓ₁`-contraction (implied automatically by RT-graph validity
or existence of any certificate on any domain containing the pins). -/
def PinLipschitz (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) (k : Nat) : Prop :=
  ∀ c₁ c₂ : Fin p,
    l1 (fun j => if pin R c₁ j then k * b' j else 0)
       (fun j => if pin R c₂ j then k * b' j else 0) ≤
      k * distance a (pin L c₁) (pin L c₂)

/-- Helper: `Fin 0` (empty `J`) always has a trivial full-cube certificate. -/
private theorem cert_of_card_zero (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) (k : Nat) (h0 : Fintype.card J = 0) :
    Nonempty (Cert L R a b' (fun _ => True) k) := by
  have : IsEmpty J := Fintype.card_eq_zero_iff.mp h0
  exact ⟨{
    value := fun _ j => isEmptyElim j
    pin_mem := fun _ => trivial
    bound := fun _ _ j => isEmptyElim j
    boundary := fun _ j => isEmptyElim j
    contracts := fun _ _ _ _ => by simp [l1]
  }⟩

/-- Helper: `Fin 1` (`|J| = 1`) extends any pin-Lipschitz HEI at any scale `k` unconditionally
via 1D McShane–Whitney extension `y ↦ min (k * b' j₀) (min_{c} (pinVal c + k * d(x, pin L c)))`. -/
private theorem cert_of_card_one (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) (k : Nat)
    (h1 : Fintype.card J = 1) (hp : PinLipschitz L R a b' k) :
    Nonempty (Cert L R a b' (fun _ => True) k) := by
  classical
  obtain ⟨e⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h1
  let j0 : J := default
  let M : Nat := k * b' j0
  -- If p = 0, constant 0 works immediately
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨{
      value := fun _ _ => 0
      pin_mem := fun c => c.elim0
      bound := fun _ _ _ => Nat.zero_le _
      boundary := fun c => c.elim0
      contracts := fun _ _ _ _ => by simp [l1, Nat.dist]
    }⟩
  · have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp0⟩⟩
    -- 1D McShane extension from all pins!
    let pv : Fin p → Nat := fun c => if pin R c j0 then M else 0
    have hpv_le : ∀ c, pv c ≤ M := fun c => by dsimp [pv]; split_ifs <;> omega
    have hpv_lip : ∀ c₁ c₂, Nat.dist (pv c₁) (pv c₂) ≤ k * distance a (pin L c₁) (pin L c₂) := by
      intro c₁ c₂
      have h := hp c₁ c₂
      have hl1 : l1 (fun j => if pin R c₁ j then k * b' j else 0)
                    (fun j => if pin R c₂ j then k * b' j else 0) = Nat.dist (pv c₁) (pv c₂) := by
        unfold l1
        rw [Fintype.sum_unique]
      omega
    let g : (I → Bool) → Nat := fun x =>
      Finset.univ.inf' Finset.univ_nonempty (fun c : Fin p => pv c + k * distance a x (pin L c))
    have hg_le : ∀ x c, g x ≤ pv c + k * distance a x (pin L c) := fun x c =>
      Finset.inf'_le _ (Finset.mem_univ c)
    -- Use clamped g'(x) = min M (g x)
    let g' : (I → Bool) → Nat := fun x => min M (g x)
    have hg'_pin : ∀ c, g' (pin L c) = pv c := by
      intro c
      have hle : g (pin L c) ≤ pv c := by
        have h := hg_le (pin L c) c
        have hd0 : distance a (pin L c) (pin L c) = 0 := by unfold distance; simp
        rw [hd0, Nat.mul_zero, Nat.add_zero] at h
        exact h
      have hge : pv c ≤ g (pin L c) := by
        apply Finset.le_inf'
        intro c' _
        have hlip := hpv_lip c c'
        unfold Nat.dist at hlip
        omega
      have hge_eq : g (pin L c) = pv c := Nat.le_antisymm hle hge
      dsimp [g']; rw [hge_eq]; exact Nat.min_eq_right (hpv_le c)
    have hg'_lip : ∀ x y, Nat.dist (g' x) (g' y) ≤ k * distance a x y := by
      intro x y
      -- First prove g x ≤ g y + k * d(x, y)
      have hstep : ∀ u v, g u ≤ g v + k * distance a u v := by
        intro u v
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun c : Fin p => pv c + k * distance a v (pin L c))
        have h1 := hg_le u c
        have htri := distance_triangle_nat a u v (pin L c)
        have h2 : k * distance a u (pin L c) ≤ k * distance a u v + k * distance a v (pin L c) := by
          calc k * distance a u (pin L c) ≤ k * (distance a u v + distance a v (pin L c)) := Nat.mul_le_mul_left k htri
            _ = k * distance a u v + k * distance a v (pin L c) := Nat.mul_add _ _ _
        change g v = pv c + k * distance a v (pin L c) at hc
        omega
      have hxy := hstep x y
      have hyx := hstep y x
      rw [distance_symm_nat a y x] at hyx
      dsimp [g', Nat.dist]
      omega
    exact ⟨{
      value := fun x _ => g' x
      pin_mem := fun _ => trivial
      bound := fun x _ j => by
        rw [Subsingleton.elim j j0]
        exact Nat.min_le_left M (g x)
      boundary := fun c j => by
        rw [Subsingleton.elim j j0]
        exact hg'_pin c
      contracts := fun x _ y _ => by
        unfold l1
        rw [Fintype.sum_unique]
        exact hg'_lip x y
    }⟩

/-- **Upgraded Theorem (`r2_mod2Balanced_pinLipschitz_k1`, CW33 Rank 2 + Adversarial Audit Upgrade):**
Every `Mod2Balanced`, pin-Lipschitz HEI `(L, R, a, b')` with `Fintype.card J ≤ 2` (arbitrary
parties `p`, arbitrary crossing LHS `L`, arbitrary non-uniform weights `a, b'`) admits an
unrestricted full-cube integer contraction map at ANY positive scale `k ≥ 1` — and in
particular has `k_min = 1` (`Spec(Q) = Spec^A(Q) = ℕ_{≥1}`). -/
theorem r2_mod2Balanced_full_cube_of_pinLipschitz
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {k : Nat}
    (hcard : Fintype.card J ≤ 2)
    (hbal : Mod2Balanced L R a b')
    (hlip : PinLipschitz L R a b' k) :
    Nonempty (Cert L R a b' (fun _ => True) k) := by
  classical
  by_cases h0 : Fintype.card J = 0
  · exact cert_of_card_zero L R a b' k h0
  by_cases h1 : Fintype.card J = 1
  · exact cert_of_card_one L R a b' k h1 hlip
  -- Remaining case: Fintype.card J = 2
  have h2 : Fintype.card J = 2 := by omega
  -- Reindex J ≃ Fin 2
  let e : Fin 2 ≃ J := (Fintype.equivFinOfCardEq h2).symm
  -- If k * (b' (e 0) + b' (e 1)) = 0, then all boxes are [0, 0] and constant 0 is a valid Cert!
  by_cases hM0 : k * b' (e 0) + k * b' (e 1) = 0
  · refine ⟨{
      value := fun _ _ => 0
      pin_mem := fun _ => trivial
      bound := fun _ _ _ => Nat.zero_le _
      boundary := fun c j => by
        have hj : k * b' j = 0 := by
          have hfin : e.symm j = 0 ∨ e.symm j = 1 := by
            have := (e.symm j).isLt
            cases hidx : (e.symm j).val with
            | zero => left; exact Fin.ext hidx
            | succ n => right; exact Fin.ext (by omega)
          rcases hfin with h | h
          · have : j = e 0 := by simpa using congrArg e h
            rw [this]; omega
          · have : j = e 1 := by simpa using congrArg e h
            rw [this]; omega
        simp [hj]
      contracts := fun _ _ _ _ => by simp [l1, Nat.dist]
    }⟩
  -- If p = 0, constant 0 works immediately
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨{
      value := fun _ _ => 0
      pin_mem := fun c => c.elim0
      bound := fun _ _ _ => Nat.zero_le _
      boundary := fun c => c.elim0
      contracts := fun _ _ _ _ => by simp [l1, Nat.dist]
    }⟩
  have : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp0⟩⟩
  let S₀ : Finset (I → Bool) := Finset.univ.image (pin L)
  have hS₀_ne : S₀.Nonempty := Finset.univ_nonempty.image (pin L)
  -- Define initial map f₀ on S₀ from the pins (well-defined because pin-Lipschitz forces equal pins -> equal values!)
  let pinVal : Fin p → Fin 2 → Nat := fun c i => if pin R c (e i) then k * b' (e i) else 0
  have hpin_l1 : ∀ c₁ c₂, l1 (pinVal c₁) (pinVal c₂) ≤ k * distance a (pin L c₁) (pin L c₂) := by
    intro c₁ c₂
    have h := hlip c₁ c₂
    have heq : l1 (pinVal c₁) (pinVal c₂) =
        l1 (fun j => if pin R c₁ j then k * b' j else 0)
           (fun j => if pin R c₂ j then k * b' j else 0) := by
      unfold l1
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [heq]; exact h
  have hpin_wd : ∀ c₁ c₂, pin L c₁ = pin L c₂ → pinVal c₁ = pinVal c₂ := by
    intro c₁ c₂ hEq
    have h := hpin_l1 c₁ c₂
    rw [hEq] at h
    have hd0 : distance a (pin L c₂) (pin L c₂) = 0 := by unfold distance; simp
    rw [hd0, Nat.mul_zero] at h
    funext i
    have hi : Nat.dist (pinVal c₁ i) (pinVal c₂ i) = 0 := by
      have hle : Nat.dist (pinVal c₁ i) (pinVal c₂ i) ≤ l1 (pinVal c₁) (pinVal c₂) := by
        unfold l1
        exact Finset.single_le_sum (f := fun j => Nat.dist (pinVal c₁ j) (pinVal c₂ j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    unfold Nat.dist at hi; omega
  let f₀ : (I → Bool) → Fin 2 → Nat := fun x =>
    if hx : ∃ c : Fin p, pin L c = x then pinVal (Classical.choose hx) else fun _ => 0
  have hf₀_pin : ∀ c, f₀ (pin L c) = pinVal c := by
    intro c
    have hex : ∃ c', pin L c' = pin L c := ⟨c, rfl⟩
    dsimp only [f₀]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hpin_wd _ c (Classical.choose_spec hex)
  have hf₀_bound : ∀ y ∈ S₀, f₀ y 0 ≤ k * b' (e 0) ∧ f₀ y 1 ≤ k * b' (e 1) := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hf₀_pin c]; dsimp [pinVal]; split_ifs <;> omega
  have hf₀_con : ∀ y ∈ S₀, ∀ z ∈ S₀, l1 (f₀ y) (f₀ z) ≤ k * distance a y z := by
    intro y hy z hz
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hz
    rw [hf₀_pin c₁, hf₀_pin c₂]; exact hpin_l1 c₁ c₂
  have hf₀_par : ∀ y ∈ S₀, (f₀ y 0 + f₀ y 1 + k * wordWt a y) % 2 = 0 := by
    intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hf₀_pin c]
    have hsum : pinVal c 0 + pinVal c 1 = k * ∑ j : J, if pin R c j then b' j else 0 := by
      have hre : (∑ j : J, if pin R c j then b' j else 0) =
          (∑ i : Fin 2, if pin R c (e i) then b' (e i) else 0) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [hre, Fin.sum_univ_two, Nat.mul_add]
      dsimp [pinVal]; split_ifs <;> simp
    have hwt : wordWt a (pin L c) = ∑ i : I, if pin L c i then a i else 0 := rfl
    rw [hsum, hwt, ← Nat.mul_add, Nat.mul_mod, hbal c]
    simp
  -- Apply exact parity-lattice Kirszbraun induction from S₀ to the FULL cube!
  obtain ⟨g, hg_eq, hg_bnd, hg_con, _⟩ :=
    r2_fin2_extend_to_full_cube a k (k * b' (e 0)) (k * b' (e 1)) (by omega)
      S₀ hS₀_ne f₀ hf₀_bound hf₀_con hf₀_par
  refine ⟨{
    value := fun x j => g x (e.symm j)
    pin_mem := fun _ => trivial
    bound := fun x _ j => by
      have hfin : e.symm j = 0 ∨ e.symm j = 1 := by
        have := (e.symm j).isLt
        cases hidx : (e.symm j).val with
        | zero => left; exact Fin.ext hidx
        | succ n => right; exact Fin.ext (by omega)
      rcases hfin with h | h
      · have hj : j = e 0 := by simpa using congrArg e h
        rw [h, hj]; exact (hg_bnd x).1
      · have hj : j = e 1 := by simpa using congrArg e h
        rw [h, hj]; exact (hg_bnd x).2
    boundary := fun c j => by
      have hmem : pin L c ∈ S₀ := Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
      rw [hg_eq (pin L c) hmem, hf₀_pin c]
      dsimp [pinVal]; simp
    contracts := fun x _ y _ => by
      have heq : l1 (fun j => g x (e.symm j)) (fun j => g y (e.symm j)) = l1 (g x) (g y) := by
        unfold l1
        exact (Fintype.sum_equiv e _ _ (fun i => by simp)).symm
      rw [heq]; exact hg_con x y
  }⟩

/-- **Exact Scale-by-Scale `X-A` Theorem (`r2_mod2Balanced_xa_iff`, Captain 3 Theorem 1.3):**
For every `Mod2Balanced` HEI with `Fintype.card J ≤ 2` (arbitrary parties, crossing LHS,
non-uniform weights `a, b'`), every domain `D` containing all pins (e.g. `Weighted.realizable L`),
and every scale `k : Nat`, a scale-`k` certificate on `D` exists iff a full-cube scale-`k`
certificate exists. -/
theorem r2_mod2Balanced_xa_iff
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (hcard : Fintype.card J ≤ 2)
    (hbal : Mod2Balanced L R a b')
    (hpins : ∀ c : Fin p, D (pin L c)) :
    Nonempty (Cert L R a b' D k) ↔ Nonempty (Cert L R a b' (fun _ => True) k) := by
  constructor
  · rintro ⟨C⟩
    have hlip : PinLipschitz L R a b' k := by
      intro c₁ c₂
      have h := C.contracts (pin L c₁) (C.pin_mem c₁) (pin L c₂) (C.pin_mem c₂)
      have hb₁ : C.value (pin L c₁) = fun j => if pin R c₁ j then k * b' j else 0 := funext (C.boundary c₁)
      have hb₂ : C.value (pin L c₂) = fun j => if pin R c₂ j then k * b' j else 0 := funext (C.boundary c₂)
      rwa [hb₁, hb₂] at h
    exact r2_mod2Balanced_full_cube_of_pinLipschitz hcard hbal hlip
  · rintro ⟨C⟩
    exact ⟨{
      value := C.value
      pin_mem := hpins
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial
    }⟩

/-- **Unconditional `k_min = 1` Corollary:** Every `Mod2Balanced`, pin-Lipschitz HEI with
`Fintype.card J ≤ 2` admits a scale-1 full-cube integer contraction map. -/
theorem r2_mod2Balanced_pinLipschitz_k1
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat}
    (hcard : Fintype.card J ≤ 2)
    (hbal : Mod2Balanced L R a b')
    (hlip : PinLipschitz L R a b' 1) :
    Nonempty (Cert L R a b' (fun _ => True) 1) :=
  r2_mod2Balanced_full_cube_of_pinLipschitz hcard hbal hlip

end MainTheorems

/-! ## Section 4 · Sharpness Counterexample (Why `Mod2Balanced` Is Necessary at Odd `k = 1`) -/

/-- Explicit 4-word unbalanced `R = 2` counterexample at `k = 1`:
on `{0,1}^4` with unit weights `a = (1,1,1,1)` and `b' = (1,1)`, the 4 weight-1 words
`e₀ ↦ (0,0)`, `e₁ ↦ (1,1)`, `e₂ ↦ (1,0)`, `e₃ ↦ (0,1)` form a valid scale-1 contraction
(`d(eᵢ, eⱼ) = 2 ≥ l1`), yet NO integer `u : Fin 2 → Nat` satisfies `l1 u (f eᵢ) ≤ 1` for
all `i : Fin 4` (the unique real extension at `0000` is `(1/2, 1/2) ∉ ℤ²`). -/
theorem unbalanced_r2_k1_extension_fails :
    ¬ ∃ u : Fin 2 → Nat,
      l1 u ![0, 0] ≤ 1 ∧ l1 u ![1, 1] ≤ 1 ∧ l1 u ![1, 0] ≤ 1 ∧ l1 u ![0, 1] ≤ 1 := by
  rintro ⟨u, h00, h11, h10, h01⟩
  simp only [l1, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.dist] at h00 h11 h10 h01
  omega

end Emergence.ParityKirszbraun
