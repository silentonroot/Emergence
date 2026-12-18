module

public import Emergence.StarSpectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # General Weighted Coin-Weighing Stars, Balanced-Star Dichotomy, `Z_7`, and Weighing-Matrix Bridge

Completes the machine-checked Lean 4 formalization of Sections 6.3–6.5 of Hippeläinen
(`hexagon:2611.00252v1`) on top of `Emergence.StarSpectrum`:

1. `weighted_coin_weighing_full_spectrum` & `weighted_coin_weighing_realizable_spectrum`
   (Full General Theorem 6.14): Arbitrary positive-weight `(W2)` balance systems
   `∑_{i : K ∈ T i} γ i = ∑_{i : K ∉ T i} γ i` (not restricted to paired complements!),
   proving both full-cube and realizable-domain spectra equal `q ℕ`.
2. `balanced_star_polytope_zero` & `balanced_star_dichotomy` (Section 6.5 Universal Structural
   Theorem): For **every** balanced star inequality on arbitrary `N` parties and `m` RHS
   terms (each missing at least one party), `Π(Q) ⊆ {0}` and hence for all `k ≥ 1`, scale-`k`
   full-cube realizability is equivalent to scale-1 full-cube realizability (`kmin(Q) ∈ {1, ∞}`).
   No balanced star inequality can ever have `1 < kmin(Q) < ∞`.
3. `z7_full_spectrum`, `z7_realizable_spectrum`, `z7_valid`, `z7_rhs_injective`,
   `z7_rhs_card_bounds`, and `z7_no_complementary_pair` (Example 6.19, eq. 6.20): Complete
   exact spectrum `Spec(Z_7) = Spec^A(Z_7) = 8 ℕ` (`kmin(Z_7) = 8`) for the non-paired
   7-party star inequality `Z_7`.
4. `weighing_matrix_star_spectrum` & `weighing_matrix_star_valid` (Corollary 6.22(i)): Converts
   any `n × m` (`n ≥ 1`, `m ≥ 2`) `±1` weighing matrix `B` with a primitive all-nonzero integer
   kernel vector `w` spanning the `ℕ`-balance space into an explicit valid `(2n + 1)`-party star
   inequality whose exact full-cube and realizable-domain spectra are `q ℕ` with
   `q = ∑ K, |w K| ≥ max_K |w K|`, bridging Alon-Vu weighing matrices to superexponential
   minimal scaling. -/

@[expose] public section
namespace Emergence.CoinWeighingStar

open Weighted Counts StarSpectrum
open scoped BigOperators

section GeneralWeightedCoinWeighing

/-- RHS regions of a general weighted coin-weighing star inequality on `N = n + 1` parties
(`n + 2` colours): party `i < n` has coin-set `T i`, party `n` has all coins, and colour
`Fin.last (n + 1)` is the purifier `O`. -/
def wCoinR {m n : Nat} (T : Fin n → Finset (Fin m)) (K : Fin m) : Finset (Fin ((n + 1) + 1)) :=
  Finset.univ.filter fun c =>
    if h : c.val < n then K ∈ T ⟨c.val, h⟩
    else c.val = n

/-- Radii `rho` of the general weighted coin-weighing star inequality: `|T i|` for party `i < n`,
`m - 1` for party `n`, and `1` for purifier `O`. -/
def wCoinRho {m n : Nat} (T : Fin n → Finset (Fin m)) (c : Fin ((n + 1) + 1)) : Nat :=
  if h : c.val < n then (T ⟨c.val, h⟩).card
  else if c.val = n then m - 1
  else 1

theorem wCoinR_last_notMem {m n : Nat} (T : Fin n → Finset (Fin m)) (K : Fin m) :
    Fin.last (n + 1) ∉ wCoinR T K := by
  simp only [wCoinR, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
  split_ifs <;> omega

private theorem pin_wCoinR_party {m n : Nat} (T : Fin n → Finset (Fin m)) (r : Fin n)
    (c : Fin ((n + 1) + 1)) (hc : c.val = r.val) (K : Fin m) :
    pin (wCoinR T) c K = decide (K ∈ T r) := by
  unfold pin wCoinR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hr := r.isLt
  have hlt : c.val < n := by omega
  have heq : (⟨c.val, hlt⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
  simp only [hlt, ↓reduceDIte, heq]

private theorem pin_wCoinR_all {m n : Nat} (T : Fin n → Finset (Fin m))
    (c : Fin ((n + 1) + 1)) (hc : c.val = n) (K : Fin m) :
    pin (wCoinR T) c K = true := by
  unfold pin wCoinR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : ¬(c.val < n) := by omega
  simp [hc]

private theorem pin_wCoinR_purifier {m n : Nat} (T : Fin n → Finset (Fin m)) (K : Fin m) :
    pin (wCoinR T) (Fin.last (n + 1)) K = false :=
  decide_eq_false (wCoinR_last_notMem T K)

private theorem l1_ind_eq {m : Nat} (S : Finset (Fin m)) (k : Nat) (y : Fin m → Nat)
    (hy : ∀ K, y K ≤ k) :
    l1 y (fun K => if K ∈ S then k else 0) + 2 * (∑ K ∈ S, y K) =
      (∑ K : Fin m, y K) + k * S.card := by
  have hS : (∑ K ∈ S, y K) = ∑ K : Fin m, if K ∈ S then y K else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcard : k * S.card = ∑ K : Fin m, if K ∈ S then k else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hS, hcard]
  unfold l1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K _
  have hK := hy K
  by_cases hmem : K ∈ S <;> simp only [hmem, ↓reduceIte] <;> unfold Nat.dist <;> omega

/-- **Full General Theorem 6.14 (Arbitrary Positive-Weight Coin-Weighing Star Spectrum):**
For any `m ≥ 2` coins, `n` weighings `T : Fin n → Finset (Fin m)` with arbitrary positive
integer weights `γ : Fin n → Nat` satisfying `(W2)` (every coin has equal total `γ`-weight
inside and outside the `T i`), and coprime nonnegative coin weights `ω : Fin m → Nat` summing
to `q` spanning the `ℕ`-balance space `(W1)`, the full-cube integer contraction spectrum is
identically `q ℕ`. -/
theorem weighted_coin_weighing_full_spectrum {m n : Nat} (hm : 2 ≤ m)
    (T : Fin n → Finset (Fin m))
    (γ : Fin n → Nat) (hγ_pos : ∀ i, 0 < γ i)
    (hW2 : ∀ K : Fin m,
      (∑ i : Fin n, if K ∈ T i then γ i else 0) = (∑ i : Fin n, if K ∉ T i then γ i else 0))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin n, 2 * (∑ K ∈ T r, ω K) = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin n, 2 * (∑ K ∈ T r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K)
    (k : Nat) :
    Nonempty (Cert (starL (n + 1)) (wCoinR T) (wCoinRho T) (fun _ => 1) (StarFull (n + 1)) k) ↔
      q ∣ k := by
  rw [star_full_cube_iff_polytope (wCoinR T) (wCoinR_last_notMem T)]
  constructor
  · rintro ⟨y, hy_box, hy_pin⟩
    have hy_le : ∀ K, y K ≤ k := fun K => by simpa using hy_box K
    -- Purifier O gives ∑ y ≤ k
    have hO : (∑ K : Fin m, y K) ≤ k := by
      have h := hy_pin (Fin.last (n + 1))
      have hrho : wCoinRho T (Fin.last (n + 1)) = 1 := by unfold wCoinRho; simp
      rw [hrho, Nat.mul_one] at h
      have hl : l1 y (fun K => if pin (wCoinR T) (Fin.last (n + 1)) K then k * 1 else 0) =
          ∑ K : Fin m, y K := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_wCoinR_purifier]; simp [Nat.dist]
      dsimp only at h
      rwa [hl] at h
    -- Party n gives k ≤ ∑ y, hence ∑ y = k
    have hN : k ≤ ∑ K : Fin m, y K := by
      let cN : Fin ((n + 1) + 1) := ⟨n, by omega⟩
      have h := hy_pin cN
      have hrho : wCoinRho T cN = m - 1 := by unfold wCoinRho; simp [cN]
      rw [hrho] at h
      have hl : l1 y (fun K => if pin (wCoinR T) cN K then k * 1 else 0) +
          (∑ K : Fin m, y K) = k * m := by
        unfold l1; rw [← Finset.sum_add_distrib]
        have hkm : k * m = ∑ _K : Fin m, k := by simp [Nat.mul_comm]
        rw [hkm]
        apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_wCoinR_all T cN rfl]; simp only [↓reduceIte, Nat.mul_one]
        have hK := hy_le K
        unfold Nat.dist; omega
      have hkm_sub : k * (m - 1) + k = k * m := by
        rw [← Nat.mul_succ]; congr 1; omega
      dsimp only at h
      omega
    have hysum : ∑ K : Fin m, y K = k := le_antisymm hO hN
    -- Every party r < n gives ∑_{K ∉ T r} y K ≤ ∑_{K ∈ T r} y K (equivalently k ≤ 2 * ∑_{T r} y)
    have hge_half : ∀ r : Fin n, (∑ K : Fin m, if K ∉ T r then y K else 0) ≤
        (∑ K : Fin m, if K ∈ T r then y K else 0) := by
      intro r
      let cr : Fin ((n + 1) + 1) := ⟨r.val, by omega⟩
      have h := hy_pin cr
      have hrho : wCoinRho T cr = (T r).card := by
        unfold wCoinRho
        have hlt : cr.val < n := r.isLt
        have heq : (⟨cr.val, hlt⟩ : Fin n) = r := Fin.ext rfl
        simp only [hlt, ↓reduceDIte, heq]
      rw [hrho] at h
      have hl : l1 y (fun K => if pin (wCoinR T) cr K then k * 1 else 0) =
          l1 y (fun K => if K ∈ T r then k else 0) := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_wCoinR_party T r cr rfl]; by_cases hm : K ∈ T r <;> simp [hm]
      dsimp only at h
      rw [hl] at h
      have heq := l1_ind_eq (T r) k y hy_le
      have hsplit : (∑ K : Fin m, if K ∈ T r then y K else 0) +
          (∑ K : Fin m, if K ∉ T r then y K else 0) = ∑ K : Fin m, y K := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro K _
        by_cases hK : K ∈ T r <;> simp [hK]
      have hS : (∑ K ∈ T r, y K) = ∑ K : Fin m, if K ∈ T r then y K else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      omega
    -- By (W2), the γ-weighted sum of (∑_{K ∈ T r} y - ∑_{K ∉ T r} y) vanishes!
    have hsum_eq :
        (∑ r : Fin n, γ r * ∑ K : Fin m, if K ∈ T r then y K else 0) =
        (∑ r : Fin n, γ r * ∑ K : Fin m, if K ∉ T r then y K else 0) := by
      calc (∑ r : Fin n, γ r * ∑ K : Fin m, if K ∈ T r then y K else 0)
          = ∑ r : Fin n, ∑ K : Fin m, if K ∈ T r then γ r * y K else 0 := by
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro K _
              split_ifs <;> simp
        _ = ∑ K : Fin m, ∑ r : Fin n, if K ∈ T r then γ r * y K else 0 := Finset.sum_comm
        _ = ∑ K : Fin m, (∑ r : Fin n, if K ∈ T r then γ r else 0) * y K := by
              apply Finset.sum_congr rfl; intro K _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
              split_ifs <;> simp
        _ = ∑ K : Fin m, (∑ r : Fin n, if K ∉ T r then γ r else 0) * y K := by
              apply Finset.sum_congr rfl; intro K _; rw [hW2 K]
        _ = ∑ K : Fin m, ∑ r : Fin n, if K ∉ T r then γ r * y K else 0 := by
              apply Finset.sum_congr rfl; intro K _
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
              split_ifs <;> simp
        _ = ∑ r : Fin n, ∑ K : Fin m, if K ∉ T r then γ r * y K else 0 := Finset.sum_comm
        _ = ∑ r : Fin n, γ r * ∑ K : Fin m, if K ∉ T r then y K else 0 := by
              apply Finset.sum_congr rfl; intro r _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro K _
              split_ifs <;> simp
    -- Every term in the sum satisfies `a r ≤ b r` and `∑ a = ∑ b`, so `a r = b r` for every `r`!
    have heq_each : ∀ r : Fin n,
        γ r * (∑ K : Fin m, if K ∈ T r then y K else 0) =
        γ r * (∑ K : Fin m, if K ∉ T r then y K else 0) := by
      intro r
      have hle_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          γ i * (∑ K : Fin m, if K ∉ T i then y K else 0) ≤
          γ i * (∑ K : Fin m, if K ∈ T i then y K else 0) :=
        fun i _ => Nat.mul_le_mul_left (γ i) (hge_half i)
      exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq.symm r (Finset.mem_univ r)).symm
    have hybal : ∀ r : Fin n, 2 * (∑ K ∈ T r, y K) = ∑ K : Fin m, y K := by
      intro r
      have h1 : (∑ K : Fin m, if K ∈ T r then y K else 0) =
          (∑ K : Fin m, if K ∉ T r then y K else 0) :=
        Nat.eq_of_mul_eq_mul_left (hγ_pos r) (heq_each r)
      have hsplit : (∑ K : Fin m, if K ∈ T r then y K else 0) +
          (∑ K : Fin m, if K ∉ T r then y K else 0) = ∑ K : Fin m, y K := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro K _
        by_cases hK : K ∈ T r <;> simp [hK]
      have hS : (∑ K ∈ T r, y K) = ∑ K : Fin m, if K ∈ T r then y K else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      omega
    have hprop := huniq y hybal
    obtain ⟨u, hu⟩ := hcoprime
    have hdiv_int : ((q : Int)) ∣ (k : Int) := by
      refine ⟨∑ K : Fin m, u K * (y K : Int), ?_⟩
      calc (k : Int) = (k : Int) * 1 := (mul_one _).symm
        _ = (k : Int) * ∑ K : Fin m, u K * (ω K : Int) := by rw [hu]
        _ = ∑ K : Fin m, u K * ((k : Int) * (ω K : Int)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro K _; ring
        _ = ∑ K : Fin m, u K * ((q : Int) * (y K : Int)) := by
            apply Finset.sum_congr rfl; intro K _
            have hK : q * y K = k * ω K := hysum ▸ hprop K
            have hKi : (q : Int) * (y K : Int) = (k : Int) * (ω K : Int) := by exact_mod_cast hK
            rw [hKi]
        _ = (q : Int) * ∑ K : Fin m, u K * (y K : Int) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro K _; ring
    exact Int.ofNat_dvd.mp hdiv_int
  · rintro ⟨t, rfl⟩
    refine ⟨fun K => t * ω K, ?_, ?_⟩
    · intro K
      simp only [Nat.mul_one]
      have hle : ω K ≤ q := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)
      calc t * ω K ≤ t * q := Nat.mul_le_mul_left t hle
        _ = q * t := Nat.mul_comm t q
    · intro c
      have hy_le : ∀ K, t * ω K ≤ q * t := fun K => by
        have hle : ω K ≤ q := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)
        calc t * ω K ≤ t * q := Nat.mul_le_mul_left t hle
          _ = q * t := Nat.mul_comm t q
      have hysum : ∑ K : Fin m, t * ω K = q * t := by
        rw [← Finset.mul_sum, hsum, Nat.mul_comm]
      by_cases hlt : c.val < n
      · let r : Fin n := ⟨c.val, hlt⟩
        have hrho : wCoinRho T c = (T r).card := by
          unfold wCoinRho; simp only [hlt, ↓reduceDIte]; rfl
        rw [hrho]
        have hl : l1 (fun K => t * ω K) (fun K => if pin (wCoinR T) c K then q * t * 1 else 0) =
            l1 (fun K => t * ω K) (fun K => if K ∈ T r then q * t else 0) := by
          unfold l1; apply Finset.sum_congr rfl; intro K _
          dsimp only; rw [pin_wCoinR_party T r c rfl]; by_cases hm : K ∈ T r <;> simp [hm]
        dsimp only
        rw [hl]
        have heq := l1_ind_eq (T r) (q * t) (fun K => t * ω K) hy_le
        have h2T : 2 * (∑ K ∈ T r, t * ω K) = q * t := by
          rw [← Finset.mul_sum]
          have hb := hbal r
          calc 2 * (t * ∑ K ∈ T r, ω K) = t * (2 * ∑ K ∈ T r, ω K) := by ring
            _ = t * q := by rw [hb]
            _ = q * t := Nat.mul_comm t q
        omega
      · by_cases heqn : c.val = n
        · have hrho : wCoinRho T c = m - 1 := by unfold wCoinRho; simp [heqn]
          rw [hrho]
          have hl : l1 (fun K => t * ω K) (fun K => if pin (wCoinR T) c K then q * t * 1 else 0) +
              (∑ K : Fin m, t * ω K) = (q * t) * m := by
            unfold l1; rw [← Finset.sum_add_distrib]
            have hkm : (q * t) * m = ∑ _K : Fin m, q * t := by simp [Nat.mul_comm]
            rw [hkm]
            apply Finset.sum_congr rfl; intro K _
            dsimp only; rw [pin_wCoinR_all T c heqn]; simp only [↓reduceIte, Nat.mul_one]
            have hK := hy_le K
            unfold Nat.dist; omega
          have hkm_sub : (q * t) * (m - 1) + (q * t) = (q * t) * m := by
            rw [← Nat.mul_succ]; congr 1; omega
          dsimp only
          omega
        · have hc : c = Fin.last (n + 1) := Fin.ext (by have := c.isLt; simp; omega)
          rw [hc]
          have hrho : wCoinRho T (Fin.last (n + 1)) = 1 := by unfold wCoinRho; simp
          rw [hrho, Nat.mul_one]
          have hl : l1 (fun K => t * ω K) (fun K => if pin (wCoinR T) (Fin.last (n + 1)) K then q * t * 1 else 0) =
              ∑ K : Fin m, t * ω K := by
            unfold l1; apply Finset.sum_congr rfl; intro K _
            dsimp only; rw [pin_wCoinR_purifier]; simp [Nat.dist]
          dsimp only
          omega

/-- Realizable-domain counterpart of Full General Theorem 6.14 (for `1 ≤ n`, i.e., `N ≥ 2` parties). -/
theorem weighted_coin_weighing_realizable_spectrum {m n : Nat} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (T : Fin n → Finset (Fin m))
    (γ : Fin n → Nat) (hγ_pos : ∀ i, 0 < γ i)
    (hW2 : ∀ K : Fin m,
      (∑ i : Fin n, if K ∈ T i then γ i else 0) = (∑ i : Fin n, if K ∉ T i then γ i else 0))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin n, 2 * (∑ K ∈ T r, ω K) = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin n, 2 * (∑ K ∈ T r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K)
    (k : Nat) :
    Nonempty (Cert (starL (n + 1)) (wCoinR T) (wCoinRho T) (fun _ => 1) (realizable (starL (n + 1))) k) ↔
      q ∣ k := by
  rw [← star_full_cube_iff_realizable (by omega) (wCoinR T) (wCoinR_last_notMem T)]
  exact weighted_coin_weighing_full_spectrum hm T γ hγ_pos hW2 ω q hsum hcoprime hbal huniq k

end GeneralWeightedCoinWeighing

section BalancedStarDichotomy

/-- **Section 6.5 Structural Lemma (`Π(Q) ⊆ {0}` for Balanced Stars):**
If a star inequality on `N` parties is balanced (`rho i + rho O = ∑_{K : i ∈ R K} beta K`
for every party `i < N`) and every RHS region misses at least one party (`∀ K, ∃ i ≠ O, i ∉ R K`),
then the ONLY possible point in its star polytope at ANY scale `k` is `y = 0`. -/
theorem balanced_star_polytope_zero {N m : Nat}
    (R : Fin m → Finset (Fin (N + 1))) (hR : ∀ K, Fin.last N ∉ R K)
    (hproper : ∀ K : Fin m, ∃ i : Fin (N + 1), i ≠ Fin.last N ∧ i ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat)
    (hbal : ∀ i : Fin (N + 1), i ≠ Fin.last N →
      rho i + rho (Fin.last N) = ∑ K : Fin m, if i ∈ R K then beta K else 0)
    (k : Nat) (y : Fin m → Nat) (hy : InStarPolytope N m R rho beta k y) :
    ∀ K : Fin m, y K = 0 := by
  intro K0
  obtain ⟨i, hi_ne, hi_nmem⟩ := hproper K0
  have hO := hy.2 (Fin.last N)
  have hi := hy.2 i
  have hlO : l1 y (fun K => if pin R (Fin.last N) K then k * beta K else 0) =
      ∑ K : Fin m, y K := by
    unfold l1; apply Finset.sum_congr rfl; intro K _
    have hp : pin R (Fin.last N) K = false := decide_eq_false (hR K)
    dsimp only; rw [hp]; simp [Nat.dist]
  rw [hlO] at hO
  have hli : l1 y (fun K => if pin R i K then k * beta K else 0) +
      (∑ K : Fin m, y K) =
      (∑ K : Fin m, if i ∈ R K then k * beta K else 0) +
      2 * (∑ K : Fin m, if i ∉ R K then y K else 0) := by
    unfold l1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro K _
    have hbk := hy.1 K
    dsimp only
    by_cases hmem : i ∈ R K
    · have hp : pin R i K = true := decide_eq_true hmem
      rw [hp]; simp only [hmem, not_true_eq_false, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      unfold Nat.dist; omega
    · have hp : pin R i K = false := decide_eq_false hmem
      rw [hp]; simp only [hmem, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      unfold Nat.dist; omega
  have hsum_bal : (∑ K : Fin m, if i ∈ R K then k * beta K else 0) =
      k * rho i + k * rho (Fin.last N) := by
    rw [← Nat.mul_add, hbal i hi_ne, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro K _
    split_ifs <;> simp
  have hzero_sum : (∑ K : Fin m, if i ∉ R K then y K else 0) = 0 := by omega
  have hle : y K0 ≤ ∑ K : Fin m, if i ∉ R K then y K else 0 := by
    have hterm : y K0 = (if i ∉ R K0 then y K0 else 0) := by simp [hi_nmem]
    rw [hterm]
    exact Finset.single_le_sum (f := fun K => if i ∉ R K then y K else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ K0)
  omega

/-- **Section 6.5 Balanced-Star Dichotomy (Arbitrary `N`):**
For EVERY balanced star inequality on arbitrary `N` parties whose RHS regions each miss at
least one party, for EVERY `k ≥ 1`, a full-cube scale-`k` integer count map exists if and only
if an unscaled (`k = 1`) full-cube integer count map exists. In particular, no balanced star
inequality on any number of parties can have `1 < kmin(Q) < ∞`. -/
theorem balanced_star_dichotomy {N m : Nat}
    (R : Fin m → Finset (Fin (N + 1))) (hR : ∀ K, Fin.last N ∉ R K)
    (hproper : ∀ K : Fin m, ∃ i : Fin (N + 1), i ≠ Fin.last N ∧ i ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat)
    (hbal : ∀ i : Fin (N + 1), i ≠ Fin.last N →
      rho i + rho (Fin.last N) = ∑ K : Fin m, if i ∈ R K then beta K else 0)
    {k : Nat} (hk : 0 < k) :
    Nonempty (Cert (starL N) R rho beta (StarFull N) k) ↔
      Nonempty (Cert (starL N) R rho beta (StarFull N) 1) := by
  rw [star_full_cube_iff_polytope R hR, star_full_cube_iff_polytope R hR]
  constructor
  · rintro ⟨y, hy⟩
    have hy0 := balanced_star_polytope_zero R hR hproper rho beta hbal k y hy
    refine ⟨fun _ => 0, fun K => Nat.zero_le _, ?_⟩
    intro c
    have hc := hy.2 c
    have hfun : y = fun _ => 0 := funext hy0
    rw [hfun] at hc
    have hl_scale : ∀ s : Nat,
        l1 (fun _ : Fin m => 0) (fun K => if pin R c K then s * beta K else 0) =
          s * ∑ K : Fin m, if pin R c K then beta K else 0 := by
      intro s
      unfold l1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro K _
      dsimp only; split_ifs <;> simp [Nat.dist]
    rw [hl_scale k] at hc
    rw [hl_scale 1]
    have hle := Nat.le_of_mul_le_mul_left hc hk
    simpa using hle
  · rintro ⟨y, hy⟩
    refine ⟨fun K => k * y K, fun K => by
        have := hy.1 K; simpa [Nat.mul_one] using Nat.mul_le_mul_left k this, ?_⟩
    intro c
    have hc := hy.2 c
    have hscale : l1 (fun K => k * y K) (fun K => if pin R c K then k * beta K else 0) =
        k * l1 y (fun K => if pin R c K then 1 * beta K else 0) := by
      unfold l1; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro K _
      dsimp only
      cases hp : pin R c K
      · simp [Nat.dist_zero_right]
      · simp [Nat.dist_mul_left]
    rw [hscale]
    simpa [Nat.one_mul] using Nat.mul_le_mul_left k hc

end BalancedStarDichotomy

section ExampleZ7

/-- The 7 RHS regions of Example 6.19 (`Z_7`, eq. 6.20):
`ABCG, ABDE, ACEF, BCEF, BEFG, CDEG, CDFG` on parties `0..6 = A..G` (purifier `7 = O`). -/
def z7R : Fin 7 → Finset (Fin 8) :=
  ![{0, 1, 2, 6}, {0, 1, 3, 4}, {0, 2, 4, 5}, {1, 2, 4, 5}, {1, 4, 5, 6}, {2, 3, 4, 6}, {2, 3, 5, 6}]

/-- Radii of `Z_7`: `4A + 3B + 4C + 4D + 4E + 3F + 4G + 2ABCDEFG`. -/
def z7Rho : Fin 8 → Nat :=
  ![4, 3, 4, 4, 4, 3, 4, 2]

theorem z7R_last_notMem (K : Fin 7) : Fin.last 7 ∉ z7R K := by
  revert K; decide

theorem z7_rhs_injective : Function.Injective z7R := by decide

theorem z7_rhs_card_bounds (K : Fin 7) : 2 ≤ (z7R K).card ∧ (z7R K).card ≤ 6 := by
  revert K; decide

/-- `Z_7` has NO complementary pair of pin words (unlike all paired coin-weighing stars `D_j`). -/
theorem z7_no_complementary_pair (a b : Fin 8) :
    ∃ K : Fin 7, pin z7R a K = pin z7R b K := by
  revert a b; decide

private theorem z7_l1_expand (k : Nat) (y : Fin 7 → Nat) (hy : ∀ K, y K ≤ k) :
    (l1 y (fun K => if pin z7R 0 K then k * 1 else 0) + (y 0 + y 1 + y 2) = 3 * k + (y 3 + y 4 + y 5 + y 6)) ∧
    (l1 y (fun K => if pin z7R 1 K then k * 1 else 0) + (y 0 + y 1 + y 3 + y 4) = 4 * k + (y 2 + y 5 + y 6)) ∧
    (l1 y (fun K => if pin z7R 2 K then k * 1 else 0) + (y 0 + y 2 + y 3 + y 5 + y 6) = 5 * k + (y 1 + y 4)) ∧
    (l1 y (fun K => if pin z7R 3 K then k * 1 else 0) + (y 1 + y 5 + y 6) = 3 * k + (y 0 + y 2 + y 3 + y 4)) ∧
    (l1 y (fun K => if pin z7R 4 K then k * 1 else 0) + (y 1 + y 2 + y 3 + y 4 + y 5) = 5 * k + (y 0 + y 6)) ∧
    (l1 y (fun K => if pin z7R 5 K then k * 1 else 0) + (y 2 + y 3 + y 4 + y 6) = 4 * k + (y 0 + y 1 + y 5)) ∧
    (l1 y (fun K => if pin z7R 6 K then k * 1 else 0) + (y 0 + y 4 + y 5 + y 6) = 4 * k + (y 1 + y 2 + y 3)) ∧
    (l1 y (fun K => if pin z7R 7 K then k * 1 else 0) = y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) := by
  have hsum7 : ∀ f : Fin 7 → Nat, (∑ K : Fin 7, f K) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
    intro f; simp [Fin.sum_univ_succ]; omega
  have hd0 : ∀ a, Nat.dist a 0 = a := fun a => by unfold Nat.dist; omega
  have hdk : ∀ K, Nat.dist (y K) k + y K = k := fun K => by have := hy K; unfold Nat.dist; omega
  have hpins :
      (pin z7R 0 0 = true ∧ pin z7R 0 1 = true ∧ pin z7R 0 2 = true ∧ pin z7R 0 3 = false ∧ pin z7R 0 4 = false ∧ pin z7R 0 5 = false ∧ pin z7R 0 6 = false) ∧
      (pin z7R 1 0 = true ∧ pin z7R 1 1 = true ∧ pin z7R 1 2 = false ∧ pin z7R 1 3 = true ∧ pin z7R 1 4 = true ∧ pin z7R 1 5 = false ∧ pin z7R 1 6 = false) ∧
      (pin z7R 2 0 = true ∧ pin z7R 2 1 = false ∧ pin z7R 2 2 = true ∧ pin z7R 2 3 = true ∧ pin z7R 2 4 = false ∧ pin z7R 2 5 = true ∧ pin z7R 2 6 = true) ∧
      (pin z7R 3 0 = false ∧ pin z7R 3 1 = true ∧ pin z7R 3 2 = false ∧ pin z7R 3 3 = false ∧ pin z7R 3 4 = false ∧ pin z7R 3 5 = true ∧ pin z7R 3 6 = true) ∧
      (pin z7R 4 0 = false ∧ pin z7R 4 1 = true ∧ pin z7R 4 2 = true ∧ pin z7R 4 3 = true ∧ pin z7R 4 4 = true ∧ pin z7R 4 5 = true ∧ pin z7R 4 6 = false) ∧
      (pin z7R 5 0 = false ∧ pin z7R 5 1 = false ∧ pin z7R 5 2 = true ∧ pin z7R 5 3 = true ∧ pin z7R 5 4 = true ∧ pin z7R 5 5 = false ∧ pin z7R 5 6 = true) ∧
      (pin z7R 6 0 = true ∧ pin z7R 6 1 = false ∧ pin z7R 6 2 = false ∧ pin z7R 6 3 = false ∧ pin z7R 6 4 = true ∧ pin z7R 6 5 = true ∧ pin z7R 6 6 = true) ∧
      (pin z7R 7 0 = false ∧ pin z7R 7 1 = false ∧ pin z7R 7 2 = false ∧ pin z7R 7 3 = false ∧ pin z7R 7 4 = false ∧ pin z7R 7 5 = false ∧ pin z7R 7 6 = false) := by
    decide
  rcases hpins with ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩
  have d0 := hdk 0; have d1 := hdk 1; have d2 := hdk 2; have d3 := hdk 3
  have d4 := hdk 4; have d5 := hdk 5; have d6 := hdk 6
  unfold l1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsum7] <;>
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, ↓reduceIte, Bool.false_eq_true, Nat.mul_one, hd0] <;>
    linarith [d0, d1, d2, d3, d4, d5, d6]

private def z7Y (t : Nat) : Fin 7 → Nat
  | ⟨0, _⟩ => 2 * t
  | ⟨1, _⟩ => t
  | ⟨2, _⟩ => t
  | ⟨3, _⟩ => 6 * t
  | ⟨4, _⟩ => 3 * t
  | ⟨5, _⟩ => t
  | ⟨6, _⟩ => 2 * t

/-- **Example 6.19 (Complete Exact Full-Cube Spectrum of `Z_7`):**
`k · Z_7` admits a full-cube integer count map on `{0, 1}^8` if and only if `8 ∣ k` (`kmin(Z_7) = 8`). -/
theorem z7_full_spectrum (k : Nat) :
    Nonempty (Cert (starL 7) z7R z7Rho (fun _ => 1) (StarFull 7) k) ↔ 8 ∣ k := by
  rw [star_full_cube_iff_polytope z7R z7R_last_notMem]
  constructor
  · rintro ⟨y, hy_box, hy_pin⟩
    have hy : ∀ K, y K ≤ k := fun K => by simpa using hy_box K
    have hex := z7_l1_expand k y hy
    have hr : z7Rho 0 = 4 ∧ z7Rho 1 = 3 ∧ z7Rho 2 = 4 ∧ z7Rho 3 = 4 ∧
        z7Rho 4 = 4 ∧ z7Rho 5 = 3 ∧ z7Rho 6 = 4 ∧ z7Rho 7 = 2 := by decide
    have h0 := hy_pin 0; have h1 := hy_pin 1; have h2 := hy_pin 2; have h3 := hy_pin 3
    have h4 := hy_pin 4; have h5 := hy_pin 5; have h6 := hy_pin 6; have h7 := hy_pin 7
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
    rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2; rw [hr.2.2.2.1] at h3
    rw [hr.2.2.2.2.1] at h4; rw [hr.2.2.2.2.2.1] at h5; rw [hr.2.2.2.2.2.2.1] at h6
    rw [hr.2.2.2.2.2.2.2] at h7
    have e0 : y 3 + y 4 + y 5 + y 6 ≤ k + y 0 + y 1 + y 2 := by linarith [h0, hex.1]
    have e1 : k + y 2 + y 5 + y 6 ≤ y 0 + y 1 + y 3 + y 4 := by linarith [h1, hex.2.1]
    have e2 : k + y 1 + y 4 ≤ y 0 + y 2 + y 3 + y 5 + y 6 := by linarith [h2, hex.2.2.1]
    have e3 : y 0 + y 2 + y 3 + y 4 ≤ k + y 1 + y 5 + y 6 := by linarith [h3, hex.2.2.2.1]
    have e4 : k + y 0 + y 6 ≤ y 1 + y 2 + y 3 + y 4 + y 5 := by linarith [h4, hex.2.2.2.2.1]
    have e5 : k + y 0 + y 1 + y 5 ≤ y 2 + y 3 + y 4 + y 6 := by linarith [h5, hex.2.2.2.2.2.1]
    have e6 : y 1 + y 2 + y 3 ≤ y 0 + y 4 + y 5 + y 6 := by linarith [h6, hex.2.2.2.2.2.2.1]
    have e7 : y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 ≤ 2 * k := by linarith [h7, hex.2.2.2.2.2.2.2]
    -- Explicit Farkas certificate [3, 3, 1, 4, 2, 2, 1, 0] proves k ≤ 8 * y 1
    have hlo : k ≤ 8 * y 1 := by
      have hcomb :
          3 * (y 3 + y 4 + y 5 + y 6) + 3 * (k + y 2 + y 5 + y 6) + (k + y 1 + y 4) +
            4 * (y 0 + y 2 + y 3 + y 4) + 2 * (k + y 0 + y 6) + 2 * (k + y 0 + y 1 + y 5) +
            (y 1 + y 2 + y 3) ≤
          3 * (k + y 0 + y 1 + y 2) + 3 * (y 0 + y 1 + y 3 + y 4) + (y 0 + y 2 + y 3 + y 5 + y 6) +
            4 * (k + y 1 + y 5 + y 6) + 2 * (y 1 + y 2 + y 3 + y 4 + y 5) +
            2 * (y 2 + y 3 + y 4 + y 6) + (y 0 + y 4 + y 5 + y 6) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left 3 e0) (Nat.mul_le_mul_left 3 e1)) e2)
            (Nat.mul_le_mul_left 4 e3)) (Nat.mul_le_mul_left 2 e4))
            (Nat.mul_le_mul_left 2 e5)) e6
      linarith [hcomb]
    -- Explicit Farkas certificate [1, 1, 3, 0, 2, 2, 3, 4] proves 8 * y 1 ≤ k
    have hhi : 8 * y 1 ≤ k := by
      have hcomb :
          (y 3 + y 4 + y 5 + y 6) + (k + y 2 + y 5 + y 6) + 3 * (k + y 1 + y 4) +
            2 * (k + y 0 + y 6) + 2 * (k + y 0 + y 1 + y 5) + 3 * (y 1 + y 2 + y 3) +
            4 * (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6) ≤
          (k + y 0 + y 1 + y 2) + (y 0 + y 1 + y 3 + y 4) + 3 * (y 0 + y 2 + y 3 + y 5 + y 6) +
            2 * (y 1 + y 2 + y 3 + y 4 + y 5) + 2 * (y 2 + y 3 + y 4 + y 6) +
            3 * (y 0 + y 4 + y 5 + y 6) + 4 * (2 * k) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add e0 e1)
            (Nat.mul_le_mul_left 3 e2)) (Nat.mul_le_mul_left 2 e4))
            (Nat.mul_le_mul_left 2 e5)) (Nat.mul_le_mul_left 3 e6))
            (Nat.mul_le_mul_left 4 e7)
      linarith [hcomb]
    exact ⟨y 1, le_antisymm hlo hhi⟩
  · rintro ⟨t, rfl⟩
    have hy : ∀ K, z7Y t K ≤ 8 * t := by
      intro K
      rcases K with ⟨_|_|_|_|_|_|_|n, hK⟩ <;> simp [z7Y] <;> omega
    refine ⟨z7Y t, fun K => by simpa using hy K, ?_⟩
    have hex := z7_l1_expand (8 * t) (z7Y t) hy
    have hr : z7Rho 0 = 4 ∧ z7Rho 1 = 3 ∧ z7Rho 2 = 4 ∧ z7Rho 3 = 4 ∧
        z7Rho 4 = 4 ∧ z7Rho 5 = 3 ∧ z7Rho 6 = 4 ∧ z7Rho 7 = 2 := by decide
    have hy0 : z7Y t 0 = 2 * t := rfl
    have hy1 : z7Y t 1 = t := rfl
    have hy2 : z7Y t 2 = t := rfl
    have hy3 : z7Y t 3 = 6 * t := rfl
    have hy4 : z7Y t 4 = 3 * t := rfl
    have hy5 : z7Y t 5 = t := rfl
    have hy6 : z7Y t 6 = 2 * t := rfl
    intro c
    rcases c with ⟨_|_|_|_|_|_|_|_|n, hc⟩
    · change l1 (z7Y t) (fun K => if pin z7R 0 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 0
      have h := hex.1; rw [hr.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 1 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 1
      have h := hex.2.1; rw [hr.2.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 2 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 2
      have h := hex.2.2.1; rw [hr.2.2.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 3 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 3
      have h := hex.2.2.2.1; rw [hr.2.2.2.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 4 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 4
      have h := hex.2.2.2.2.1; rw [hr.2.2.2.2.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 5 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 5
      have h := hex.2.2.2.2.2.1; rw [hr.2.2.2.2.2.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 6 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 6
      have h := hex.2.2.2.2.2.2.1; rw [hr.2.2.2.2.2.2.1]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · change l1 (z7Y t) (fun K => if pin z7R 7 K then 8 * t * 1 else 0) ≤ 8 * t * z7Rho 7
      have h := hex.2.2.2.2.2.2.2; rw [hr.2.2.2.2.2.2.2]; rw [hy0, hy1, hy2, hy3, hy4, hy5, hy6] at h; clear hex hr hy; omega
    · omega

/-- Realizable-domain spectrum of `Z_7`: `Spec^A(Z_7) = 8 ℕ`. -/
theorem z7_realizable_spectrum (k : Nat) :
    Nonempty (Cert (starL 7) z7R z7Rho (fun _ => 1) (realizable (starL 7)) k) ↔ 8 ∣ k := by
  rw [← star_full_cube_iff_realizable (by decide) z7R z7R_last_notMem]
  exact z7_full_spectrum k

/-- Universal holographic validity of `Z_7` on all RT graphs. -/
theorem z7_valid {t b : Nat} (g : RTGraph 8 t b) :
    ∑ K : Fin 7, g.entropy (z7R K) ≤ ∑ i : Fin 8, (z7Rho i : NNReal) * g.entropy (starL 7 i) := by
  obtain ⟨C⟩ := (z7_full_spectrum 8).mpr (dvd_refl 8)
  simpa using C.sound (by decide) g (full_covered g (starL 7))

end ExampleZ7

section WeighingMatrixBridge

/-- Sign-flip a Boolean `±1` matrix `B` along columns where `w K < 0`, returning the row
subsets `T i = {K : signedB i K = true}` (`signedB = B` XOR `w < 0`). -/
def matrixToWeighings {n m : Nat} (B : Fin n → Fin m → Bool) (w : Fin m → Int)
    (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun K => xor (B i K) (decide (w K < 0))

/-- **Corollary 6.22(i) (Weighing-Matrix to Star-Inequality Bridge):**
Given ANY `n × m` `±1` matrix `B` (`n ≥ 1`, `m ≥ 2`, `B i K = true` representing `-1`,
`false` representing `+1`) whose signed integer kernel contains a primitive all-nonzero vector
`w : Fin m → Int` (`∀ K, w K ≠ 0`, Bézout coprime `∑ u K * |w K| = 1`) spanning the `ℕ`-balance
space of `matrixToWeighings B w`, the paired star inequality on `2n + 1` parties built from
`matrixToWeighings B w`:
1. has exact full-cube spectrum `q ℕ` where `q = ∑ K, (w K).natAbs`,
2. has exact realizable-domain spectrum `q ℕ`, and
3. satisfies `∀ K, (w K).natAbs ≤ q` (so `kmin = q ≥ max_K |w K|`). -/
theorem weighing_matrix_star_spectrum {n m : Nat} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (B : Fin n → Fin m → Bool) (w : Fin m → Int)
    (hw_nz : ∀ K, w K ≠ 0)
    (hw_ker : ∀ i : Fin n,
      (∑ K : Fin m, (if B i K then (-1 : Int) else 1) * w K) = 0)
    (hw_coprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * ((w K).natAbs : Int) = 1)
    (hw_uniq : ∀ y : Fin m → Nat,
      (∀ i : Fin n, 2 * (∑ K ∈ matrixToWeighings B w i, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, (∑ J : Fin m, (w J).natAbs) * y K = (∑ J : Fin m, y J) * (w K).natAbs) :
    let T := matrixToWeighings B w
    let q := ∑ K : Fin m, (w K).natAbs
    (∀ k : Nat,
      Nonempty (Cert (starL (2 * n + 1)) (coinR T) (coinRho T) (fun _ => 1) (StarFull (2 * n + 1)) k) ↔
        q ∣ k) ∧
    (∀ k : Nat,
      Nonempty (Cert (starL (2 * n + 1)) (coinR T) (coinRho T) (fun _ => 1) (realizable (starL (2 * n + 1))) k) ↔
        q ∣ k) ∧
    (∀ K : Fin m, (w K).natAbs ≤ q) := by
  intro T q
  let ω : Fin m → Nat := fun K => (w K).natAbs
  have hpos : ∀ K, 0 < ω K := fun K => Int.natAbs_pos.mpr (hw_nz K)
  have hbal : ∀ i : Fin n, 2 * (∑ K ∈ T i, ω K) = q := by
    intro i
    have hker := hw_ker i
    have hterm : ∀ K : Fin m,
        (if B i K then (-1 : Int) else 1) * w K =
          if K ∈ T i then -((ω K : Int)) else (ω K : Int) := by
      intro K
      have hmem : (K ∈ T i) ↔ (xor (B i K) (decide (w K < 0)) = true) := by
        simp [T, matrixToWeighings]
      by_cases hneg : w K < 0
      · have habs : (ω K : Int) = -w K := by dsimp [ω]; omega
        cases hB : B i K
        · have ht : K ∈ T i := hmem.mpr (by simp [hB, hneg])
          simp [ht, habs]
        · have hf : K ∉ T i := fun h => by have := hmem.mp h; simp [hB, hneg] at this
          simp [hf, habs]
      · have habs : (ω K : Int) = w K := by dsimp [ω]; omega
        cases hB : B i K
        · have hf : K ∉ T i := fun h => by have := hmem.mp h; simp [hB, hneg] at this
          simp [hf, habs]
        · have ht : K ∈ T i := hmem.mpr (by simp [hB, hneg])
          simp [ht, habs]
    have hsum_int : (∑ K : Fin m, if K ∈ T i then (ω K : Int) else 0) =
        (∑ K : Fin m, if K ∉ T i then (ω K : Int) else 0) := by
      have hsub : (∑ K : Fin m, if K ∉ T i then (ω K : Int) else 0) -
          (∑ K : Fin m, if K ∈ T i then (ω K : Int) else 0) = 0 := by
        rw [← Finset.sum_sub_distrib]
        calc (∑ K : Fin m, ((if K ∉ T i then (ω K : Int) else 0) - (if K ∈ T i then (ω K : Int) else 0)))
            = ∑ K : Fin m, (if K ∈ T i then -(ω K : Int) else (ω K : Int)) := by
                apply Finset.sum_congr rfl; intro K _
                by_cases hK : K ∈ T i <;> simp [hK]
          _ = ∑ K : Fin m, (if B i K then (-1 : Int) else 1) * w K :=
                Finset.sum_congr rfl fun K _ => (hterm K).symm
          _ = 0 := hker
      omega
    have hsum_nat : (∑ K : Fin m, if K ∈ T i then ω K else 0) =
        (∑ K : Fin m, if K ∉ T i then ω K else 0) := by
      have hcast : ((∑ K : Fin m, if K ∈ T i then ω K else 0 : Nat) : Int) =
          ((∑ K : Fin m, if K ∉ T i then ω K else 0 : Nat) : Int) := by
        simpa [Nat.cast_sum, apply_ite Nat.cast] using hsum_int
      exact Int.ofNat.inj hcast
    have hsplit : (∑ K : Fin m, if K ∈ T i then ω K else 0) +
        (∑ K : Fin m, if K ∉ T i then ω K else 0) = q := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro K _
      by_cases hK : K ∈ T i <;> simp [hK, ω]
    have hS : (∑ K ∈ T i, ω K) = ∑ K : Fin m, if K ∈ T i then ω K else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    omega
  have hfull : ∀ k : Nat,
      Nonempty (Cert (starL (2 * n + 1)) (coinR T) (coinRho T) (fun _ => 1) (StarFull (2 * n + 1)) k) ↔
        q ∣ k := fun k =>
    paired_coin_weighing_spectrum hm T ω q rfl hpos hw_coprime hbal hw_uniq k
  refine ⟨hfull, ?_, ?_⟩
  · intro k
    rw [← star_full_cube_iff_realizable (by omega) (coinR T) (coinR_last_notMem T)]
    exact hfull k
  · intro K
    exact Finset.single_le_sum (f := fun J => (w J).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ K)

/-- Universal holographic RT-graph validity of the weighing-matrix star inequality from
`weighing_matrix_star_spectrum` (since `q > 0` by `hm : 2 ≤ m` and `hw_nz`). -/
theorem weighing_matrix_star_valid {n m t b : Nat} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (B : Fin n → Fin m → Bool) (w : Fin m → Int)
    (hw_nz : ∀ K, w K ≠ 0)
    (hw_ker : ∀ i : Fin n,
      (∑ K : Fin m, (if B i K then (-1 : Int) else 1) * w K) = 0)
    (hw_coprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * ((w K).natAbs : Int) = 1)
    (hw_uniq : ∀ y : Fin m → Nat,
      (∀ i : Fin n, 2 * (∑ K ∈ matrixToWeighings B w i, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, (∑ J : Fin m, (w J).natAbs) * y K = (∑ J : Fin m, y J) * (w K).natAbs)
    (g : RTGraph ((2 * n + 1) + 1) t b) :
    ∑ K : Fin m, g.entropy (coinR (matrixToWeighings B w) K) ≤
      ∑ i : Fin ((2 * n + 1) + 1), (coinRho (matrixToWeighings B w) i : NNReal) *
        g.entropy (starL (2 * n + 1) i) := by
  have hspec := weighing_matrix_star_spectrum hn hm B w hw_nz hw_ker hw_coprime hw_uniq
  let q := ∑ K : Fin m, (w K).natAbs
  have hq_pos : 0 < q := by
    let K0 : Fin m := ⟨0, by omega⟩
    have hpos0 : 0 < (w K0).natAbs := Int.natAbs_pos.mpr (hw_nz K0)
    have hle : (w K0).natAbs ≤ q := hspec.2.2 K0
    omega
  obtain ⟨C⟩ := (hspec.1 q).mpr (dvd_refl q)
  simpa using C.sound hq_pos g (full_covered g (starL (2 * n + 1)))

end WeighingMatrixBridge

end Emergence.CoinWeighingStar
