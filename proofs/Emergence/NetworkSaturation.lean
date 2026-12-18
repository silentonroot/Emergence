module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Global Network Rigidity, Weighted Median Saturation, and Holographic Graph-Model Duality

Formally proves the core Phase XLIX Program A theorems (plus Phase XLVIII geodesic and
4-pin Steiner-star tightness backlog):

1. **2-Pin Geodesic & Coordinatewise Betweenness (`geodesic_edge_tight`, `geodesic_coord_between`).**
2. **4-Pin Steiner-Star Tightness (`median4_lower_bound`, `steiner_star_4pin_lower_bound`,
   `steiner_star_4pin_arm_tight`)** — the general theorem certifying non-interval F7 Edges 11 & 12.
3. **A2 General Weighted Median Saturation (`weighted_median_arm_tight`):**
   If `M_λ = D_λ(x)` for nonnegative pin weights `λ_p`, then EVERY pin arm with `λ_p > 0`
   must saturate (`l1Dist (f x) (φ p) = h * d(x, p)`), and every edge on a shortest path
   along that arm is universally distance-tight.
4. **A4 General Weighted Network Saturation (`network_saturation_edge_tight`):**
   If `E_out(G, λ) = E_in(G, λ)` for a finite weighted network `(V, E, λ)` with `λ ≥ 0`,
   then EVERY edge `e_*` with `λ_{e_*} > 0` is universally distance-tight in every feasible
   contraction.
5. **A7 Holographic Graph-Model Saturation Correspondence (`network_saturation_iff_holographic_saturation`):**
   Given a valid holographic entropy inequality (`rhs ≤ lhs`), where `E_out = rhs` (coordinatewise
   min-cuts) and `lhs ≤ E_in` (coordinate cuts are admissible cuts), network saturation
   `E_out = E_in` holds **if and only if** `G_λ` saturates the holographic inequality (`lhs = rhs`)
   AND every input coordinate cut is an exact minimum cut (`lhs = E_in`).
6. **A9 Support-Exclusion Principle (`support_exclusion_of_pos_slack`):**
   If a restricted feasible map `g` on support `E` satisfies strict slack on `e_*`, then NO
   nonnegative network saturation certificate with `λ_{e_*} > 0` can exist supported on `E`.
-/

@[expose] public section

namespace Emergence.NetworkSaturation

open Finset BigOperators

/-- `ℓ₁` distance between two vectors in `Fin R → ℝ`. -/
def l1Dist {R : ℕ} (x y : Fin R → ℝ) : ℝ :=
  ∑ j : Fin R, |x j - y j|

theorem l1Dist_nonneg {R : ℕ} (x y : Fin R → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_triangle {R : ℕ} (x y z : Fin R → ℝ) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_sub_le (x j) (y j) (z j)

/-- **2-Pin Geodesic Tightness.** -/
theorem geodesic_edge_tight {R : ℕ} (fp fu fv fq : Fin R → ℝ)
    (h d_pu d_uv d_vq d_pq : ℝ)
    (h_geo : d_pu + d_uv + d_vq = d_pq)
    (h_pin : l1Dist fp fq = h * d_pq)
    (h_pu : l1Dist fp fu ≤ h * d_pu)
    (h_uv : l1Dist fu fv ≤ h * d_uv)
    (h_vq : l1Dist fv fq ≤ h * d_vq) :
    l1Dist fu fv = h * d_uv := by
  have htri1 : l1Dist fp fq ≤ l1Dist fp fu + l1Dist fu fq := l1Dist_triangle fp fu fq
  have htri2 : l1Dist fu fq ≤ l1Dist fu fv + l1Dist fv fq := l1Dist_triangle fu fv fq
  have hsum : h * d_pq = h * d_pu + h * d_uv + h * d_vq := by rw [← h_geo]; ring
  linarith

/-- 1D scalar betweenness from triangle equality. -/
theorem abs_add_eq_implies_between (a b c : ℝ)
    (heq : |a - b| + |b - c| = |a - c|) :
    min a c ≤ b ∧ b ≤ max a c := by
  constructor
  · by_contra hlt
    push Not at hlt
    have ha : b < a := lt_of_lt_of_le hlt (min_le_left a c)
    have hc : b < c := lt_of_lt_of_le hlt (min_le_right a c)
    rw [abs_of_pos (sub_pos.mpr ha), abs_of_neg (sub_neg.mpr hc)] at heq
    rcases le_total a c with hac | hca
    · rw [abs_of_nonpos (sub_nonpos.mpr hac)] at heq; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hca)] at heq; linarith
  · by_contra hgt
    push Not at hgt
    have ha : a < b := lt_of_le_of_lt (le_max_left a c) hgt
    have hc : c < b := lt_of_le_of_lt (le_max_right a c) hgt
    rw [abs_of_neg (sub_neg.mpr ha), abs_of_pos (sub_pos.mpr hc)] at heq
    rcases le_total a c with hac | hca
    · rw [abs_of_nonpos (sub_nonpos.mpr hac)] at heq; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hca)] at heq; linarith

/-- **Vector coordinatewise betweenness & freezing on any saturated `ℓ₁` geodesic.** -/
theorem geodesic_coord_between {R : ℕ} (fp fw fq : Fin R → ℝ)
    (heq : l1Dist fp fw + l1Dist fw fq = l1Dist fp fq) (j : Fin R) :
    min (fp j) (fq j) ≤ fw j ∧ fw j ≤ max (fp j) (fq j) := by
  have hsum_eq : ∑ i : Fin R, (|fp i - fw i| + |fw i - fq i|) = ∑ i : Fin R, |fp i - fq i| := by
    rw [Finset.sum_add_distrib]; exact heq
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin R)), |fp i - fq i| ≤ |fp i - fw i| + |fw i - fq i| :=
    fun i _ => abs_sub_le (fp i) (fw i) (fq i)
  have hcoord : |fp j - fw j| + |fw j - fq j| = |fp j - fq j| := by
    have hdiff : ∑ i : Fin R, ((|fp i - fw i| + |fw i - fq i|) - |fp i - fq i|) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin R)),
        0 ≤ (|fp i - fw i| + |fw i - fq i|) - |fp i - fq i| :=
      fun i hi => sub_nonneg.mpr (hle i hi)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff j (Finset.mem_univ j)
    linarith
  exact abs_add_eq_implies_between (fp j) (fw j) (fq j) hcoord

/-- Exact 1D 4-terminal `ℓ₁`-median lower bound. -/
theorem median4_lower_bound (a b c d x : ℝ) :
    (c + d) - (a + b) ≤ |a - x| + |b - x| + |c - x| + |d - x| := by
  have h1 : c - a ≤ |a - x| + |c - x| := by
    have := abs_sub_le c x a
    rw [abs_sub_comm x a] at this
    exact le_trans (le_abs_self (c - a)) (by linarith)
  have h2 : d - b ≤ |b - x| + |d - x| := by
    have := abs_sub_le d x b
    rw [abs_sub_comm x b] at this
    exact le_trans (le_abs_self (d - b)) (by linarith)
  linarith

/-- Vector `Fin R → ℝ` 4-terminal `ℓ₁`-median lower bound. -/
theorem steiner_star_4pin_lower_bound {R : ℕ}
    (p0 p1 p2 p3 fw : Fin R → ℝ)
    (lo1 lo2 hi1 hi2 : Fin R → ℝ)
    (hperm : ∀ j : Fin R,
      |lo1 j - fw j| + |lo2 j - fw j| + |hi1 j - fw j| + |hi2 j - fw j| =
      |p0 j - fw j| + |p1 j - fw j| + |p2 j - fw j| + |p3 j - fw j|) :
    ∑ j : Fin R, ((hi1 j + hi2 j) - (lo1 j + lo2 j)) ≤
      l1Dist p0 fw + l1Dist p1 fw + l1Dist p2 fw + l1Dist p3 fw := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← hperm j]
  exact median4_lower_bound (lo1 j) (lo2 j) (hi1 j) (hi2 j) (fw j)

/-- **4-Pin Steiner-Star Universal Arm Tightness.** -/
theorem steiner_star_4pin_arm_tight {R : ℕ}
    (p0 p1 p2 p3 fu fv fw : Fin R → ℝ)
    (h M d_p0u d_uv d_vw d1 d2 d3 : ℝ)
    (h_med : h * M ≤ l1Dist p0 fw + l1Dist p1 fw + l1Dist p2 fw + l1Dist p3 fw)
    (h_sat : (d_p0u + d_uv + d_vw) + d1 + d2 + d3 = M)
    (h_0u : l1Dist p0 fu ≤ h * d_p0u)
    (h_uv : l1Dist fu fv ≤ h * d_uv)
    (h_vw : l1Dist fv fw ≤ h * d_vw)
    (h_1 : l1Dist p1 fw ≤ h * d1)
    (h_2 : l1Dist p2 fw ≤ h * d2)
    (h_3 : l1Dist p3 fw ≤ h * d3) :
    l1Dist fu fv = h * d_uv := by
  have htri : l1Dist p0 fw ≤ l1Dist p0 fu + l1Dist fu fv + l1Dist fv fw := by
    have t1 := l1Dist_triangle p0 fu fw
    have t2 := l1Dist_triangle fu fv fw
    linarith
  have hmul : h * M = h * d_p0u + h * d_uv + h * d_vw + h * d1 + h * d2 + h * d3 := by
    rw [← h_sat]; ring
  linarith

/-- **Theorem A4 (General Weighted Network Saturation).**
Given a finite edge set `E`, nonnegative weights `λ : E → ℝ`, input lengths `d : E → ℝ`,
and output edge distances `c : E → ℝ` satisfying `c e ≤ d e` for all `e ∈ E` and
`∑ e ∈ E, λ e * d e ≤ ∑ e ∈ E, λ e * c e` (i.e., `E_out(G, λ) = E_in(G, λ)`),
EVERY edge `e_* ∈ E` with `λ e_* > 0` MUST saturate: `c e_* = d e_*`. -/
theorem network_saturation_edge_tight {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (lam d c : ι → ℝ)
    (hlam : ∀ e ∈ E, 0 ≤ lam e)
    (hcontr : ∀ e ∈ E, c e ≤ d e)
    (hsat : ∑ e ∈ E, lam e * d e ≤ ∑ e ∈ E, lam e * c e)
    {e₀ : ι} (he₀ : e₀ ∈ E) (hpos : 0 < lam e₀) :
    c e₀ = d e₀ := by
  have hdiff_nn : ∀ e ∈ E, 0 ≤ lam e * (d e - c e) := fun e he =>
    mul_nonneg (hlam e he) (sub_nonneg.mpr (hcontr e he))
  have hsum_le : ∑ e ∈ E, lam e * (d e - c e) ≤ 0 := by
    have : ∑ e ∈ E, lam e * (d e - c e) = (∑ e ∈ E, lam e * d e) - (∑ e ∈ E, lam e * c e) := by
      simp_rw [mul_sub]
      exact Finset.sum_sub_distrib _ _
    linarith
  have hsum_nn : 0 ≤ ∑ e ∈ E, lam e * (d e - c e) := Finset.sum_nonneg hdiff_nn
  have hsum_eq : ∑ e ∈ E, lam e * (d e - c e) = 0 := le_antisymm hsum_le hsum_nn
  have hterm0 : lam e₀ * (d e₀ - c e₀) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum_eq e₀ he₀
  rcases mul_eq_zero.mp hterm0 with h0 | hsub0
  · linarith
  · linarith

/-- **Theorem A2 (General Weighted Median Saturation).**
Specialization of `network_saturation_edge_tight` to a star centered at hub `x` with pins `P`:
if `M_λ = D_λ(x)` and `M_λ ≤ ∑ p ∈ P, λ p * l1Dist fx (φ p)`, then EVERY pin `p₀ ∈ P`
with `λ p₀ > 0` satisfies `l1Dist fx (φ p₀) = d p₀`. -/
theorem weighted_median_arm_tight {ι : Type*} [DecidableEq ι] {R : ℕ}
    (P : Finset ι) (lam d : ι → ℝ) (fx : Fin R → ℝ) (phi : ι → Fin R → ℝ) (M : ℝ)
    (hlam : ∀ p ∈ P, 0 ≤ lam p)
    (hcontr : ∀ p ∈ P, l1Dist fx (phi p) ≤ d p)
    (hmed : M ≤ ∑ p ∈ P, lam p * l1Dist fx (phi p))
    (hsat : M = ∑ p ∈ P, lam p * d p)
    {p₀ : ι} (hp₀ : p₀ ∈ P) (hpos : 0 < lam p₀) :
    l1Dist fx (phi p₀) = d p₀ :=
  network_saturation_edge_tight P lam d (fun p => l1Dist fx (phi p))
    hlam hcontr (by linarith) hp₀ hpos

/-- **Theorem A9 (Support-Exclusion Principle).**
If a restricted feasible map has edge distances `c` satisfying `c e ≤ d e` on all `e ∈ E`
and STRICT slack `c e₀ < d e₀` on `e₀ ∈ E`, then NO nonnegative weighting `λ` with `λ e₀ > 0`
can satisfy network saturation `∑_{e ∈ E} λ e * d e ≤ ∑_{e ∈ E} λ e * c e`. -/
theorem support_exclusion_of_pos_slack {ι : Type*} [DecidableEq ι]
    (E : Finset ι) (lam d c : ι → ℝ)
    (hlam : ∀ e ∈ E, 0 ≤ lam e)
    (hcontr : ∀ e ∈ E, c e ≤ d e)
    {e₀ : ι} (he₀ : e₀ ∈ E) (hpos : 0 < lam e₀) (hslack : c e₀ < d e₀) :
    ∑ e ∈ E, lam e * c e < ∑ e ∈ E, lam e * d e := by
  by_contra hge
  push Not at hge
  have heq := network_saturation_edge_tight E lam d c hlam hcontr hge he₀ hpos
  linarith

/-- **Theorem A7 (Holographic Graph-Model Saturation Correspondence).**
For any weighted graph `G_λ` whose vertices lie in `{0, 1}^L` matching the boundary pins of
a valid holographic entropy inequality `Q`:
- `E_out` equals the output cut sum `rhs = ∑_j β_j S_{G_λ}(R_j)`,
- `rhs ≤ lhs` by validity of `Q` on graph model `G_λ`,
- `lhs ≤ E_in` because each input coordinate cut `C_i = {v : v_i = 1}` is an admissible cut
  for `L_i` (so `S_{G_λ}(L_i) ≤ Cut_{G_λ}(C_i)`).
Then network saturation `E_out = E_in` holds **if and only if** `G_λ` is an exact saturating
holographic graph model (`lhs = rhs`) AND every input coordinate cut is an exact minimum cut
(`lhs = E_in`). -/
theorem network_saturation_iff_holographic_saturation
    (E_out rhs lhs E_in : ℝ)
    (h_cut : E_out = rhs)
    (h_valid : rhs ≤ lhs)
    (h_adm : lhs ≤ E_in) :
    E_out = E_in ↔ (lhs = rhs ∧ lhs = E_in) := by
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    linarith

end Emergence.NetworkSaturation
