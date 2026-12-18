module

public import Emergence.ExtensionTheory
public import Emergence.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arbitrary-`N` Star Inequality Spectra and Exponential Minimal Scaling (`D_j`)

Machine-checked Lean 4 formalization of the general-$N$ star inequality spectrum theorems
and the explicit exponential minimal-scaling family `D_j` (Theorems 6.10, 6.14, and 6.17 of
Hippeläinen, `hexagon:2611.00252v1`, previously only paper-argued for general `N` / `j`):

1. `star_full_cube_iff_polytope` (Theorem 6.10): For **every** `N, m, k : Nat` and any star
   inequality with LHS regions `{i}` (`i < N`) and `[N]` (weights `rho`), and RHS regions
   `R K ⊆ [N]` (weights `beta`), a scale-`k` integer count map exists on the full cube
   `{0, 1}^{N+1}` if and only if the star polytope contains a grid point `y / k`.
2. `star_full_cube_iff_realizable`: For every `N ≥ 2` and every `k : Nat`, full-cube and
   realizable-domain scale-`k` integer realizability coincide for all star inequalities
   (even with non-uniform LHS weights `rho`), via the realizable center word `starZ N`.
3. `paired_coin_weighing_spectrum` (Theorem 6.14, paired case): For any paired coin-weighing
   system `(T, ω)` with coprime positive integer weights summing to `q` whose balance space
   is spanned by `ω`, the full-cube spectrum equals `q ℕ` (and the realizable-domain
   spectrum equals `q ℕ` whenever `2 ≤ 2n + 1`, via `star_full_cube_iff_realizable`).
4. `dj_full_spectrum`, `dj_realizable_spectrum`, `dj_valid`, `dj_rhs_injective`,
   `dj_rhs_card_bounds`, and `unbounded_kmin_star` (Theorem 6.17): For **every** `j : Nat`,
   the `(4j + 7)`-party star inequality `D_j` has `2j + 4` pairwise distinct nontrivial RHS
   regions, is universally valid on all RT graphs, and has exact full-cube and realizable-domain
   integer contraction spectrum `2^(j+2) ℕ` (`kmin(D_j) = kmin^A(D_j) = 2^((N_j + 1)/4)`). -/

@[expose] public section
namespace Emergence.StarSpectrum

open Weighted Counts ExtensionTheory
open scoped BigOperators

section GeneralStar

/-- LHS regions of an `N`-party star inequality (colours `0..N-1` are parties, `Fin.last N` is
the purifier `O`): singletons `{i}` for `i < N`, and `[N] = univ \ {O}` at `Fin.last N`. -/
def starL (N : Nat) (i : Fin (N + 1)) : Finset (Fin (N + 1)) :=
  if i = Fin.last N then Finset.univ.erase (Fin.last N) else {i}

/-- Full-cube domain on `{0, 1}^{N+1}`. -/
abbrev StarFull (N : Nat) : (Fin (N + 1) → Bool) → Prop := fun _ => True

/-- The center word `z` with only the `S([N])` bit (`Fin.last N`) set to `true`. -/
def starZ (N : Nat) : Fin (N + 1) → Bool := fun i => decide (i = Fin.last N)

theorem pin_starL_last (N : Nat) (i : Fin (N + 1)) :
    pin (starL N) (Fin.last N) i = false := by
  unfold pin starL
  by_cases hi : i = Fin.last N
  · subst hi; simp
  · simp [hi, Ne.symm hi]

theorem pin_starL_party (N : Nat) {c : Fin (N + 1)} (hc : c ≠ Fin.last N) (i : Fin (N + 1)) :
    pin (starL N) c i = decide (i = c ∨ i = Fin.last N) := by
  unfold pin starL
  by_cases hi : i = Fin.last N
  · subst hi; simp [hc]
  · simp [hi, eq_comm]

/-- For every `N ≥ 2`, the single-bit center word `starZ N` lies in `realizable (starL N)`. -/
theorem starZ_realizable {N : Nat} (hN : 2 ≤ N) : realizable (starL N) (starZ N) := by
  constructor
  · intro i j hi hj
    have hi' : i = Fin.last N := of_decide_eq_true hi
    have hj' : j = Fin.last N := of_decide_eq_true hj
    subst hi'; subst hj'
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [starL, Fin.ext_iff]
    omega
  · intro i j hi hsub
    have hi' : i = Fin.last N := of_decide_eq_true hi
    subst hi'
    by_cases hj : j = Fin.last N
    · subst hj; simp [starZ]
    · exfalso
      have hcard : (starL N (Fin.last N)).card ≤ (starL N j).card := Finset.card_le_card hsub
      simp only [starL, ↓reduceIte, hj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hcard
      omega

/-- The weighted distance from `starZ N` to `pin (starL N) c` is identically `rho c`. -/
theorem distance_starZ_pin (N : Nat) (rho : Fin (N + 1) → Nat) (c : Fin (N + 1)) :
    distance rho (starZ N) (pin (starL N) c) = rho c := by
  unfold distance
  by_cases hc : c = Fin.last N
  · subst hc
    have hterm : ∀ i : Fin (N + 1),
        (if starZ N i = pin (starL N) (Fin.last N) i then 0 else rho i) =
          if Fin.last N = i then rho i else 0 := by
      intro i
      rw [pin_starL_last]
      unfold starZ
      by_cases hi : i = Fin.last N <;> simp [hi, eq_comm]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp
  · have hterm : ∀ i : Fin (N + 1),
        (if starZ N i = pin (starL N) c i then 0 else rho i) =
          if c = i then rho i else 0 := by
      intro i
      rw [pin_starL_party N hc]
      unfold starZ
      by_cases hi1 : i = Fin.last N
      · subst hi1; simp [hc, Ne.symm hc]
      · by_cases hi2 : i = c
        · subst hi2; simp [hc]
        · simp [hi1, hi2, Ne.symm hi2]
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp

/-- Scale-`k` integer grid point membership in the star polytope `Π(Q)`. -/
def InStarPolytope (N m : Nat) (R : Fin m → Finset (Fin (N + 1)))
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) (k : Nat) (y : Fin m → Nat) : Prop :=
  (∀ K, y K ≤ k * beta K) ∧
  (∀ c : Fin (N + 1), l1 y (fun K => if pin R c K then k * beta K else 0) ≤ k * rho c)

private def f1 {N m : Nat} (R : Fin m → Finset (Fin (N + 1))) (x : Fin (N + 1) → Bool)
    (K : Fin m) : Bool :=
  decide (∃ i ∈ R K, x i = true)

private def f2 {N m : Nat} (R : Fin m → Finset (Fin (N + 1))) (x : Fin (N + 1) → Bool)
    (K : Fin m) : Bool :=
  x (Fin.last N) && decide (∀ i : Fin (N + 1), i ≠ Fin.last N → i ∉ R K → x i = false)

private def starMap {N m : Nat} (R : Fin m → Finset (Fin (N + 1)))
    (beta : Fin m → Nat) (k : Nat) (y : Fin m → Nat)
    (x : Fin (N + 1) → Bool) (K : Fin m) : Nat :=
  (if f1 R x K then k * beta K - y K else 0) + (if f2 R x K then y K else 0)

private theorem dist_starMap_of_f1_eq {N m : Nat} (R : Fin m → Finset (Fin (N + 1)))
    (beta : Fin m → Nat) (k : Nat) (y : Fin m → Nat)
    (x x' : Fin (N + 1) → Bool) (K : Fin m)
    (hf1 : f1 R x K = f1 R x' K) :
    Nat.dist (starMap R beta k y x K) (starMap R beta k y x' K) ≤ y K := by
  unfold starMap
  rw [hf1]
  cases f2 R x K <;> cases f2 R x' K <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;>
    unfold Nat.dist <;> omega

private theorem dist_starMap_of_f2_eq {N m : Nat} (R : Fin m → Finset (Fin (N + 1)))
    (beta : Fin m → Nat) (k : Nat) (y : Fin m → Nat)
    (x x' : Fin (N + 1) → Bool) (K : Fin m)
    (hf2 : f2 R x K = f2 R x' K) :
    Nat.dist (starMap R beta k y x K) (starMap R beta k y x' K) ≤ k * beta K - y K := by
  unfold starMap
  rw [hf2]
  cases f1 R x K <;> cases f1 R x' K <;>
    simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;>
    unfold Nat.dist <;> omega

/-- Construct a full-cube integer count certificate for any star inequality directly from a
scale-`k` integer grid point in its star polytope. -/
private def certOfStarPolytope {N m : Nat} (R : Fin m → Finset (Fin (N + 1)))
    (hR : ∀ K, Fin.last N ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) (k : Nat)
    (y : Fin m → Nat) (hy : InStarPolytope N m R rho beta k y) :
    Cert (starL N) R rho beta (StarFull N) k where
  value := starMap R beta k y
  pin_mem _ := trivial
  bound x _ K := by
    have hbk := hy.1 K
    unfold starMap
    cases f1 R x K <;> cases f2 R x K <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  boundary c K := by
    have hbk := hy.1 K
    unfold starMap
    by_cases hc : c = Fin.last N
    · subst hc
      have hpinR : pin R (Fin.last N) K = false := decide_eq_false (hR K)
      have hf1 : f1 R (pin (starL N) (Fin.last N)) K = false := by
        unfold f1; simp [pin_starL_last]
      have hf2 : f2 R (pin (starL N) (Fin.last N)) K = false := by
        unfold f2; simp [pin_starL_last]
      simp [hpinR, hf1, hf2]
    · by_cases hmem : c ∈ R K
      · have hpinR : pin R c K = true := decide_eq_true hmem
        have hf1 : f1 R (pin (starL N) c) K = true := by
          unfold f1
          exact decide_eq_true ⟨c, hmem, by rw [pin_starL_party N hc]; simp⟩
        have hf2 : f2 R (pin (starL N) c) K = true := by
          unfold f2
          have hlast : pin (starL N) c (Fin.last N) = true := by
            rw [pin_starL_party N hc]; simp
          rw [hlast, Bool.true_and]
          apply decide_eq_true
          intro i hi hni
          rw [pin_starL_party N hc]
          have hne : i ≠ c := fun h => hni (h ▸ hmem)
          simp [hi, hne]
        simp only [hpinR, hf1, hf2, ↓reduceIte]
        omega
      · have hpinR : pin R c K = false := decide_eq_false hmem
        have hf1 : f1 R (pin (starL N) c) K = false := by
          unfold f1
          apply decide_eq_false
          rintro ⟨i, hiR, hi⟩
          rw [pin_starL_party N hc] at hi
          rcases of_decide_eq_true hi with rfl | rfl
          · exact hmem hiR
          · exact hR K hiR
        have hf2 : f2 R (pin (starL N) c) K = false := by
          unfold f2
          have hfa : decide (∀ i : Fin (N + 1), i ≠ Fin.last N → i ∉ R K → pin (starL N) c i = false) = false := by
            apply decide_eq_false
            intro hall
            have hcc := hall c hc hmem
            rw [pin_starL_party N hc] at hcc
            simp at hcc
          simp [hfa]
        simp [hpinR, hf1, hf2]
  contracts x _ x' _ := by
    apply edges_suffice (starMap R beta k y) rho k
    intro u i
    set u' := Function.update u i (!(u i))
    have hstep : l1 (starMap R beta k y u) (starMap R beta k y u') ≤
        l1 y (fun K => if pin R i K then k * beta K else 0) := by
      unfold l1
      apply Finset.sum_le_sum
      intro K _
      have hbk := hy.1 K
      by_cases hi : i = Fin.last N
      · subst hi
        have hpinR : pin R (Fin.last N) K = false := decide_eq_false (hR K)
        have hf1 : f1 R u K = f1 R u' K := by
          unfold f1
          congr 1; apply propext
          constructor <;> rintro ⟨j, hjR, hj⟩ <;> refine ⟨j, hjR, ?_⟩
          · have hne : j ≠ Fin.last N := fun h => hR K (h ▸ hjR)
            simpa [u', Function.update_of_ne hne] using hj
          · have hne : j ≠ Fin.last N := fun h => hR K (h ▸ hjR)
            simpa [u', Function.update_of_ne hne] using hj
        have hd := dist_starMap_of_f1_eq R beta k y u u' K hf1
        dsimp only
        rw [hpinR]
        simp only [Bool.false_eq_true, ↓reduceIte]
        simpa [Nat.dist] using hd
      · by_cases hmem : i ∈ R K
        · have hpinR : pin R i K = true := decide_eq_true hmem
          have hf2 : f2 R u K = f2 R u' K := by
            unfold f2
            have hlast : u' (Fin.last N) = u (Fin.last N) :=
              Function.update_of_ne (Ne.symm hi) _ _
            rw [hlast]
            congr 2; apply propext
            constructor <;> intro hall j hjL hjR
            · have hne : j ≠ i := fun h => hjR (h ▸ hmem)
              dsimp only [u']; rw [Function.update_of_ne hne]; exact hall j hjL hjR
            · have hne : j ≠ i := fun h => hjR (h ▸ hmem)
              have h := hall j hjL hjR
              dsimp only [u'] at h; rwa [Function.update_of_ne hne] at h
          have hd := dist_starMap_of_f2_eq R beta k y u u' K hf2
          dsimp only
          rw [hpinR]
          simp only [↓reduceIte]
          have hdist : Nat.dist (y K) (k * beta K) = k * beta K - y K := by
            unfold Nat.dist; omega
          omega
        · have hpinR : pin R i K = false := decide_eq_false hmem
          have hf1 : f1 R u K = f1 R u' K := by
            unfold f1
            congr 1; apply propext
            constructor <;> rintro ⟨j, hjR, hj⟩ <;> refine ⟨j, hjR, ?_⟩
            · have hne : j ≠ i := fun h => hmem (h ▸ hjR)
              simpa [u', Function.update_of_ne hne] using hj
            · have hne : j ≠ i := fun h => hmem (h ▸ hjR)
              simpa [u', Function.update_of_ne hne] using hj
          have hd := dist_starMap_of_f1_eq R beta k y u u' K hf1
          dsimp only
          rw [hpinR]
          simp only [Bool.false_eq_true, ↓reduceIte]
          simpa [Nat.dist] using hd
    exact hstep.trans (hy.2 i)

/-- **Theorem 6.10 (General Star Polytope Criterion, Full Cube):**
For arbitrary `N, m, k : Nat` and any star inequality `(starL N, R, rho, beta)` with
`∀ K, Fin.last N ∉ R K`, a full-cube scale-`k` integer count map exists if and only if
the star polytope contains a `1/k`-grid point. -/
theorem star_full_cube_iff_polytope {N m : Nat} (R : Fin m → Finset (Fin (N + 1)))
    (hR : ∀ K, Fin.last N ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) (k : Nat) :
    Nonempty (Cert (starL N) R rho beta (StarFull N) k) ↔
      ∃ y, InStarPolytope N m R rho beta k y := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C.value (starZ N), C.bound (starZ N) trivial, ?_⟩
    intro c
    have hc := C.contracts (starZ N) trivial (pin (starL N) c) trivial
    have hbd : C.value (pin (starL N) c) = fun K => if pin R c K then k * beta K else 0 := by
      funext K; exact C.boundary c K
    rw [hbd, distance_starZ_pin] at hc
    exact hc
  · rintro ⟨y, hy⟩
    exact ⟨certOfStarPolytope R hR rho beta k y hy⟩

/-- For every `N ≥ 2`, realizable-domain scale-`k` realizability of a star inequality is
also equivalent to star-polytope grid membership (via `starZ N ∈ realizable (starL N)`). -/
theorem star_realizable_iff_polytope {N m : Nat} (hN : 2 ≤ N)
    (R : Fin m → Finset (Fin (N + 1))) (hR : ∀ K, Fin.last N ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) (k : Nat) :
    Nonempty (Cert (starL N) R rho beta (realizable (starL N)) k) ↔
      ∃ y, InStarPolytope N m R rho beta k y := by
  constructor
  · rintro ⟨C⟩
    have hz : realizable (starL N) (starZ N) := starZ_realizable hN
    refine ⟨C.value (starZ N), C.bound (starZ N) hz, ?_⟩
    intro c
    have hc := C.contracts (starZ N) hz (pin (starL N) c) (C.pin_mem c)
    have hbd : C.value (pin (starL N) c) = fun K => if pin R c K then k * beta K else 0 := by
      funext K; exact C.boundary c K
    rw [hbd, distance_starZ_pin] at hc
    exact hc
  · rintro ⟨y, hy⟩
    let C := certOfStarPolytope R hR rho beta k y hy
    exact ⟨{
      value := C.value
      pin_mem := pin_mem_realizable (starL N)
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial
    }⟩

/-- Full-cube and realizable-domain integer spectra coincide for every star inequality (`N ≥ 2`),
even with arbitrary non-uniform LHS weights `rho`. -/
theorem star_full_cube_iff_realizable {N m : Nat} (hN : 2 ≤ N)
    (R : Fin m → Finset (Fin (N + 1))) (hR : ∀ K, Fin.last N ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) (k : Nat) :
    Nonempty (Cert (starL N) R rho beta (StarFull N) k) ↔
      Nonempty (Cert (starL N) R rho beta (realizable (starL N)) k) := by
  rw [star_full_cube_iff_polytope R hR, star_realizable_iff_polytope hN R hR]

/-- Universal RT-graph validity of any star inequality whose star polytope has a scale-`k`
integer point (`k > 0`). -/
theorem star_valid_of_polytope {N m t b : Nat} (R : Fin m → Finset (Fin (N + 1)))
    (hR : ∀ K, Fin.last N ∉ R K)
    (rho : Fin (N + 1) → Nat) (beta : Fin m → Nat) {k : Nat} (hk : 0 < k)
    (y : Fin m → Nat) (hy : InStarPolytope N m R rho beta k y)
    (g : RTGraph (N + 1) t b) :
    ∑ K, (beta K : NNReal) * g.entropy (R K) ≤ ∑ i, (rho i : NNReal) * g.entropy (starL N i) :=
  (certOfStarPolytope R hR rho beta k y hy).sound hk g (full_covered g (starL N))

end GeneralStar

section PairedCoinWeighing

/-- RHS regions of a paired coin-weighing star inequality on `2n + 1` parties (`2n + 2` colours):
party `2r` has coin-set `T r`, party `2r + 1` has complement `(T r)ᶜ`, party `2n` has all coins,
and colour `2n + 1 = Fin.last (2n + 1)` is the purifier `O`. -/
def coinR {m n : Nat} (T : Fin n → Finset (Fin m)) (K : Fin m) : Finset (Fin ((2 * n + 1) + 1)) :=
  Finset.univ.filter fun c =>
    if h : c.val < 2 * n then
      if c.val % 2 = 0 then K ∈ T ⟨c.val / 2, by omega⟩
      else K ∉ T ⟨c.val / 2, by omega⟩
    else c.val = 2 * n

/-- Radii `rho` of the paired coin-weighing star inequality: `|T r|` for party `2r`,
`m - |T r|` for party `2r + 1`, `m - 1` for party `2n`, and `1` for purifier `O`. -/
def coinRho {m n : Nat} (T : Fin n → Finset (Fin m)) (c : Fin ((2 * n + 1) + 1)) : Nat :=
  if h : c.val < 2 * n then
    if c.val % 2 = 0 then (T ⟨c.val / 2, by omega⟩).card
    else m - (T ⟨c.val / 2, by omega⟩).card
  else if c.val = 2 * n then m - 1
  else 1

theorem coinR_last_notMem {m n : Nat} (T : Fin n → Finset (Fin m)) (K : Fin m) :
    Fin.last (2 * n + 1) ∉ coinR T K := by
  simp only [coinR, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
  split_ifs <;> omega

private theorem l1_indicator_eq {m : Nat} (S : Finset (Fin m)) (k : Nat) (y : Fin m → Nat)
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

private theorem pin_coinR_even {m n : Nat} (T : Fin n → Finset (Fin m)) (r : Fin n)
    (c : Fin ((2 * n + 1) + 1)) (hc : c.val = 2 * r.val) (K : Fin m) :
    pin (coinR T) c K = decide (K ∈ T r) := by
  unfold pin coinR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hr := r.isLt
  have hlt : c.val < 2 * n := by omega
  have hmod : c.val % 2 = 0 := by omega
  have hdiv : (⟨c.val / 2, by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
  simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, hdiv]

private theorem pin_coinR_odd {m n : Nat} (T : Fin n → Finset (Fin m)) (r : Fin n)
    (c : Fin ((2 * n + 1) + 1)) (hc : c.val = 2 * r.val + 1) (K : Fin m) :
    pin (coinR T) c K = decide (K ∉ T r) := by
  unfold pin coinR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hr := r.isLt
  have hlt : c.val < 2 * n := by omega
  have hmod : c.val % 2 ≠ 0 := by omega
  have hdiv : (⟨c.val / 2, by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
  simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, hdiv]

private theorem pin_coinR_all {m n : Nat} (T : Fin n → Finset (Fin m))
    (c : Fin ((2 * n + 1) + 1)) (hc : c.val = 2 * n) (K : Fin m) :
    pin (coinR T) c K = true := by
  unfold pin coinR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlt : ¬(c.val < 2 * n) := by omega
  simp [hc]

private theorem pin_coinR_purifier {m n : Nat} (T : Fin n → Finset (Fin m)) (K : Fin m) :
    pin (coinR T) (Fin.last (2 * n + 1)) K = false :=
  decide_eq_false (coinR_last_notMem T K)

private theorem sum_compl_add {m : Nat} (S : Finset (Fin m)) (f : Fin m → Nat) :
    (∑ K ∈ S, f K) + (∑ K ∈ Sᶜ, f K) = ∑ K : Fin m, f K :=
  Finset.sum_add_sum_compl S f

/-- **Theorem 6.14 (Paired Coin-Weighing Star Spectrum):**
For any paired coin-weighing system `(T, ω)` on `m ≥ 2` coins with positive coprime integer
weights summing to `q` whose balance space is uniquely determined by `ω`, the full-cube
integer contraction spectrum is identically `q ℕ`. -/
theorem paired_coin_weighing_spectrum {m n : Nat} (hm : 2 ≤ m)
    (T : Fin n → Finset (Fin m))
    (ω : Fin m → Nat) (q : Nat)
    (hsum : ∑ K : Fin m, ω K = q)
    (hpos : ∀ K, 0 < ω K)
    (hcoprime : ∃ u : Fin m → Int, ∑ K : Fin m, u K * (ω K : Int) = 1)
    (hbal : ∀ r : Fin n, 2 * (∑ K ∈ T r, ω K) = q)
    (huniq : ∀ y : Fin m → Nat, (∀ r : Fin n, 2 * (∑ K ∈ T r, y K) = ∑ K : Fin m, y K) →
      ∀ K : Fin m, q * y K = (∑ J : Fin m, y J) * ω K)
    (k : Nat) :
    Nonempty (Cert (starL (2 * n + 1)) (coinR T) (coinRho T) (fun _ => 1) (StarFull (2 * n + 1)) k) ↔
      q ∣ k := by
  rw [star_full_cube_iff_polytope (coinR T) (coinR_last_notMem T)]
  have hq_pos : 0 < q := by
    have h0 : 0 < ω ⟨0, by omega⟩ := hpos ⟨0, by omega⟩
    have hle : ω ⟨0, by omega⟩ ≤ ∑ K : Fin m, ω K :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  constructor
  · rintro ⟨y, hy_box, hy_pin⟩
    have hy_le : ∀ K, y K ≤ k := fun K => by simpa using hy_box K
    -- Purifier O forces ∑ y ≤ k
    have hO : (∑ K : Fin m, y K) ≤ k := by
      have h := hy_pin (Fin.last (2 * n + 1))
      have hrho : coinRho T (Fin.last (2 * n + 1)) = 1 := by
        unfold coinRho; simp
      rw [hrho, Nat.mul_one] at h
      have hl : l1 y (fun K => if pin (coinR T) (Fin.last (2 * n + 1)) K then k * 1 else 0) =
          ∑ K : Fin m, y K := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_coinR_purifier]; simp [Nat.dist]
      rwa [hl] at h
    -- Party 2n forces k * m - ∑ y ≤ k * (m - 1), hence ∑ y = k
    have hN : k ≤ ∑ K : Fin m, y K := by
      let cN : Fin ((2 * n + 1) + 1) := ⟨2 * n, by omega⟩
      have h := hy_pin cN
      have hrho : coinRho T cN = m - 1 := by
        unfold coinRho; simp [cN]
      rw [hrho] at h
      have hl : l1 y (fun K => if pin (coinR T) cN K then k * 1 else 0) +
          (∑ K : Fin m, y K) = k * m := by
        unfold l1
        rw [← Finset.sum_add_distrib]
        have hkm : k * m = ∑ _K : Fin m, k := by simp [Nat.mul_comm]
        rw [hkm]
        apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_coinR_all T cN rfl]; simp only [↓reduceIte, Nat.mul_one]
        have hK := hy_le K
        unfold Nat.dist; omega
      have hkm_sub : k * (m - 1) + k = k * m := by
        rw [← Nat.mul_succ]; congr 1; omega
      dsimp only at h
      omega
    have hysum : ∑ K : Fin m, y K = k := le_antisymm hO hN
    -- Paired parties (2r, 2r+1) force 2 * ∑_{T r} y = k
    have hybal : ∀ r : Fin n, 2 * (∑ K ∈ T r, y K) = ∑ K : Fin m, y K := by
      intro r
      have hr := r.isLt
      let ce : Fin ((2 * n + 1) + 1) := ⟨2 * r.val, by omega⟩
      let co : Fin ((2 * n + 1) + 1) := ⟨2 * r.val + 1, by omega⟩
      have h_even := hy_pin ce
      have h_odd := hy_pin co
      have hrho_e : coinRho T ce = (T r).card := by
        unfold coinRho
        have hlt : ce.val < 2 * n := by dsimp [ce]; omega
        have hmod : ce.val % 2 = 0 := by dsimp [ce]; omega
        have hdiv : (⟨ce.val / 2, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [ce]; omega)
        simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
      have hrho_o : coinRho T co = (T r)ᶜ.card := by
        unfold coinRho
        have hlt : co.val < 2 * n := by dsimp [co]; omega
        have hmod : co.val % 2 ≠ 0 := by dsimp [co]; omega
        have hdiv : (⟨co.val / 2, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [co]; omega)
        simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
        rw [Finset.card_compl, Fintype.card_fin]
      rw [hrho_e] at h_even
      rw [hrho_o] at h_odd
      have hl_e : l1 y (fun K => if pin (coinR T) ce K then k * 1 else 0) =
          l1 y (fun K => if K ∈ T r then k else 0) := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_coinR_even T r ce rfl]; by_cases hm : K ∈ T r <;> simp [hm]
      have hl_o : l1 y (fun K => if pin (coinR T) co K then k * 1 else 0) =
          l1 y (fun K => if K ∈ (T r)ᶜ then k else 0) := by
        unfold l1; apply Finset.sum_congr rfl; intro K _
        dsimp only; rw [pin_coinR_odd T r co rfl]; by_cases hm : K ∈ T r <;> simp [hm]
      rw [hl_e] at h_even
      rw [hl_o] at h_odd
      have heq_e := l1_indicator_eq (T r) k y hy_le
      have heq_o := l1_indicator_eq (T r)ᶜ k y hy_le
      have hcompl := sum_compl_add (T r) y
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
      by_cases hlt : c.val < 2 * n
      · let r : Fin n := ⟨c.val / 2, by omega⟩
        by_cases hmod : c.val % 2 = 0
        · have hc : c.val = 2 * r.val := by dsimp [r]; omega
          have hrho : coinRho T c = (T r).card := by
            unfold coinRho
            have hdiv : (⟨c.val / 2, by omega⟩ : Fin n) = r := Fin.ext rfl
            simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
          rw [hrho]
          have hl : l1 (fun K => t * ω K) (fun K => if pin (coinR T) c K then q * t * 1 else 0) =
              l1 (fun K => t * ω K) (fun K => if K ∈ T r then q * t else 0) := by
            unfold l1; apply Finset.sum_congr rfl; intro K _
            dsimp only; rw [pin_coinR_even T r c hc]; by_cases hm : K ∈ T r <;> simp [hm]
          rw [hl]
          have heq := l1_indicator_eq (T r) (q * t) (fun K => t * ω K) hy_le
          have h2T : 2 * (∑ K ∈ T r, t * ω K) = q * t := by
            rw [← Finset.mul_sum]
            have hb := hbal r
            calc 2 * (t * ∑ K ∈ T r, ω K) = t * (2 * ∑ K ∈ T r, ω K) := by ring
              _ = t * q := by rw [hb]
              _ = q * t := Nat.mul_comm t q
          omega
        · have hc : c.val = 2 * r.val + 1 := by dsimp [r]; omega
          have hrho : coinRho T c = (T r)ᶜ.card := by
            unfold coinRho
            have hdiv : (⟨c.val / 2, by omega⟩ : Fin n) = r := Fin.ext rfl
            simp only [hlt, ↓reduceDIte, hmod, ↓reduceIte, hdiv]
            rw [Finset.card_compl, Fintype.card_fin]
          rw [hrho]
          have hl : l1 (fun K => t * ω K) (fun K => if pin (coinR T) c K then q * t * 1 else 0) =
              l1 (fun K => t * ω K) (fun K => if K ∈ (T r)ᶜ then q * t else 0) := by
            unfold l1; apply Finset.sum_congr rfl; intro K _
            dsimp only; rw [pin_coinR_odd T r c hc]; by_cases hm : K ∈ T r <;> simp [hm]
          rw [hl]
          have heq := l1_indicator_eq (T r)ᶜ (q * t) (fun K => t * ω K) hy_le
          have hcompl := sum_compl_add (T r) (fun K => t * ω K)
          have h2T : 2 * (∑ K ∈ T r, t * ω K) = q * t := by
            rw [← Finset.mul_sum]
            have hb := hbal r
            calc 2 * (t * ∑ K ∈ T r, ω K) = t * (2 * ∑ K ∈ T r, ω K) := by ring
              _ = t * q := by rw [hb]
              _ = q * t := Nat.mul_comm t q
          omega
      · by_cases heq2n : c.val = 2 * n
        · have hrho : coinRho T c = m - 1 := by
            unfold coinRho; simp [heq2n]
          rw [hrho]
          have hl : l1 (fun K => t * ω K) (fun K => if pin (coinR T) c K then q * t * 1 else 0) +
              (∑ K : Fin m, t * ω K) = (q * t) * m := by
            unfold l1; rw [← Finset.sum_add_distrib]
            have hkm : (q * t) * m = ∑ _K : Fin m, q * t := by simp [Nat.mul_comm]
            rw [hkm]
            apply Finset.sum_congr rfl; intro K _
            dsimp only; rw [pin_coinR_all T c heq2n]; simp only [↓reduceIte, Nat.mul_one]
            have hK := hy_le K
            unfold Nat.dist; omega
          have hkm_sub : (q * t) * (m - 1) + (q * t) = (q * t) * m := by
            rw [← Nat.mul_succ]; congr 1; omega
          dsimp only
          omega
        · have hc : c = Fin.last (2 * n + 1) := Fin.ext (by have := c.isLt; simp; omega)
          rw [hc]
          have hrho : coinRho T (Fin.last (2 * n + 1)) = 1 := by unfold coinRho; simp
          rw [hrho, Nat.mul_one]
          have hl : l1 (fun K => t * ω K) (fun K => if pin (coinR T) (Fin.last (2 * n + 1)) K then q * t * 1 else 0) =
              ∑ K : Fin m, t * ω K := by
            unfold l1; apply Finset.sum_congr rfl; intro K _
            dsimp only; rw [pin_coinR_purifier]; simp [Nat.dist]
          dsimp only
          omega

end PairedCoinWeighing

section ExponentialFamilyDj

/-- Recursive coin weights `ω^(j)` on `m_j = 2j + 4` coins:
`ω^(0) = (1, 1, 1, 1)` and `ω^(j+1) = (ω^(j), 2^(j+1), 2^(j+1))`. -/
def djOmega : (j : Nat) → Fin (2 * j + 4) → Nat
  | 0, _ => 1
  | j + 1, K =>
    if h : K.val < 2 * j + 4 then djOmega j ⟨K.val, h⟩
    else 2 ^ (j + 1)

theorem djOmega_zero (j : Nat) : djOmega j ⟨0, by omega⟩ = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold djOmega
    have h : (0 : Nat) < 2 * j + 4 := by omega
    simpa [h] using ih

theorem djOmega_pos (j : Nat) (K : Fin (2 * j + 4)) : 0 < djOmega j K := by
  induction j with
  | zero => simp [djOmega]
  | succ j ih =>
    unfold djOmega
    split_ifs with h
    · exact ih ⟨K.val, h⟩
    · positivity

/-- Embedding `Fin (2j + 4) ↪ Fin (2(j+1) + 4)` preserving value. -/
def embOld (j : Nat) : Fin (2 * j + 4) ↪ Fin (2 * (j + 1) + 4) :=
  Fin.castLEEmb (by omega)

private theorem sum_fin_step (j : Nat) (f : Fin (2 * (j + 1) + 4) → Nat) :
    (∑ K : Fin (2 * (j + 1) + 4), f K) =
      (∑ K : Fin (2 * j + 4), f (embOld j K)) + f ⟨2 * j + 4, by omega⟩ + f ⟨2 * j + 5, by omega⟩ := by
  have hlen : 2 * (j + 1) + 4 = (2 * j + 4) + 2 := by omega
  let g : Fin ((2 * j + 4) + 2) → Nat := fun K => f (Fin.cast hlen.symm K)
  have hcast : (∑ K : Fin (2 * (j + 1) + 4), f K) = ∑ K : Fin ((2 * j + 4) + 2), g K :=
    Fintype.sum_equiv (finCongr hlen) f g (fun K => by simp [g])
  rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

private theorem djOmega_succ_old (j : Nat) (K : Fin (2 * j + 4)) :
    djOmega (j + 1) (embOld j K) = djOmega j K := by
  rw [djOmega]
  simp [embOld, K.isLt]

theorem djOmega_sum (j : Nat) : ∑ K : Fin (2 * j + 4), djOmega j K = 2 ^ (j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [sum_fin_step j (djOmega (j + 1))]
    have hold : (∑ K : Fin (2 * j + 4), djOmega (j + 1) (embOld j K)) =
        ∑ K : Fin (2 * j + 4), djOmega j K :=
      Finset.sum_congr rfl fun K _ => djOmega_succ_old j K
    have hu : djOmega (j + 1) ⟨2 * j + 4, by omega⟩ = 2 ^ (j + 1) := by rw [djOmega]; simp
    have hv : djOmega (j + 1) ⟨2 * j + 5, by omega⟩ = 2 ^ (j + 1) := by rw [djOmega]; simp
    rw [hold, ih, hu, hv]
    have hpow1 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ]; omega
    omega

/-- Recursive half-list `T_j` of `2j + 3` subsets of `Fin (2j + 4)`:
- `T_0 = ({0,1}, {0,2}, {0,3})`
- `T_{j+1}` lifts each `T ∈ T_j` to `T ∪ {u_j}`, adds `T_1 ∪ {v_j}`, and adds `{u_j, v_j}`. -/
def djT : (j : Nat) → Fin (2 * j + 3) → Finset (Fin (2 * j + 4))
  | 0, r =>
    match r.val with
    | 0 => {0, 1}
    | 1 => {0, 2}
    | _ => {0, 3}
  | j + 1, r =>
    let u : Fin (2 * (j + 1) + 4) := ⟨2 * j + 4, by omega⟩
    let v : Fin (2 * (j + 1) + 4) := ⟨2 * j + 5, by omega⟩
    if h : r.val < 2 * j + 3 then
      insert u ((djT j ⟨r.val, h⟩).map (embOld j))
    else if r.val = 2 * j + 3 then
      insert v ((djT j ⟨0, by omega⟩).map (embOld j))
    else
      {u, v}

private theorem u_notMem_map (j : Nat) (S : Finset (Fin (2 * j + 4))) :
    (⟨2 * j + 4, by omega⟩ : Fin (2 * (j + 1) + 4)) ∉ S.map (embOld j) := by
  simp only [Finset.mem_map, embOld, Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
  rintro ⟨x, _, hx⟩
  omega

private theorem v_notMem_map (j : Nat) (S : Finset (Fin (2 * j + 4))) :
    (⟨2 * j + 5, by omega⟩ : Fin (2 * (j + 1) + 4)) ∉ S.map (embOld j) := by
  simp only [Finset.mem_map, embOld, Fin.castLEEmb_apply, Fin.ext_iff, Fin.val_castLE]
  rintro ⟨x, _, hx⟩
  omega

theorem djT_balanced (j : Nat) (r : Fin (2 * j + 3)) :
    2 * (∑ K ∈ djT j r, djOmega j K) = 2 ^ (j + 2) := by
  induction j with
  | zero => revert r; decide
  | succ j ih =>
    unfold djT
    dsimp only
    split_ifs with h1 h2
    · rw [Finset.sum_insert (u_notMem_map j _), Finset.sum_map]
      have hu : djOmega (j + 1) ⟨2 * j + 4, by omega⟩ = 2 ^ (j + 1) := by rw [djOmega]; simp
      have hold : (∑ x ∈ djT j ⟨r.val, h1⟩, djOmega (j + 1) (embOld j x)) =
          ∑ x ∈ djT j ⟨r.val, h1⟩, djOmega j x :=
        Finset.sum_congr rfl fun x _ => djOmega_succ_old j x
      rw [hu, hold]
      have hih := ih ⟨r.val, h1⟩
      have hpow1 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      have hpow2 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
        rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ]; omega
      omega
    · rw [Finset.sum_insert (v_notMem_map j _), Finset.sum_map]
      have hv : djOmega (j + 1) ⟨2 * j + 5, by omega⟩ = 2 ^ (j + 1) := by rw [djOmega]; simp
      have hold : (∑ x ∈ djT j ⟨0, by omega⟩, djOmega (j + 1) (embOld j x)) =
          ∑ x ∈ djT j ⟨0, by omega⟩, djOmega j x :=
        Finset.sum_congr rfl fun x _ => djOmega_succ_old j x
      rw [hv, hold]
      have hih := ih ⟨0, by omega⟩
      have hpow1 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      have hpow2 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
        rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ]; omega
      omega
    · have hne : (⟨2 * j + 4, by omega⟩ : Fin (2 * (j + 1) + 4)) ≠ ⟨2 * j + 5, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_pair hne]
      have hu : djOmega (j + 1) ⟨2 * j + 4, by omega⟩ = 2 ^ (j + 1) := by rw [djOmega]; simp
      have hv : djOmega (j + 1) ⟨2 * j + 5, by omega⟩ = 2 ^ (j + 1) := by rw [djOmega]; simp
      rw [hu, hv]
      have hpow1 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
      have hpow2 : 2 ^ (j + 1 + 2) = 2 * 2 ^ (j + 2) := by
        rw [show j + 1 + 2 = (j + 2) + 1 by omega, Nat.pow_succ]; omega
      omega

/-- Pure `Nat` inductive proof of `(W1)` for `D_j`: every natural vector balancing `djT j`
is a scalar multiple of `djOmega j`. -/
theorem djT_unique_balance (j : Nat) (y : Fin (2 * j + 4) → Nat)
    (hy : ∀ r : Fin (2 * j + 3), 2 * (∑ K ∈ djT j r, y K) = ∑ K : Fin (2 * j + 4), y K) :
    ∀ K : Fin (2 * j + 4), y K = y ⟨0, by omega⟩ * djOmega j K := by
  induction j with
  | zero =>
    have h0 := hy ⟨0, by decide⟩
    have h1 := hy ⟨1, by decide⟩
    have h2 := hy ⟨2, by decide⟩
    have hsum : (∑ K : Fin 4, y K) = y 0 + y 1 + y 2 + y 3 := by
      simp [Fin.sum_univ_succ]; omega
    have hs0 : (∑ K ∈ djT 0 ⟨0, by decide⟩, y K) = y 0 + y 1 := by
      change (∑ K ∈ ({0, 1} : Finset (Fin 4)), y K) = y 0 + y 1
      rw [Finset.sum_pair (by decide)]
    have hs1 : (∑ K ∈ djT 0 ⟨1, by decide⟩, y K) = y 0 + y 2 := by
      change (∑ K ∈ ({0, 2} : Finset (Fin 4)), y K) = y 0 + y 2
      rw [Finset.sum_pair (by decide)]
    have hs2 : (∑ K ∈ djT 0 ⟨2, by decide⟩, y K) = y 0 + y 3 := by
      change (∑ K ∈ ({0, 3} : Finset (Fin 4)), y K) = y 0 + y 3
      rw [Finset.sum_pair (by decide)]
    rw [hsum, hs0] at h0
    rw [hsum, hs1] at h1
    rw [hsum, hs2] at h2
    intro K
    rcases K with ⟨_|_|_|_|n, hK⟩
    · change y 0 = y 0 * 1; omega
    · change y 1 = y 0 * 1; omega
    · change y 2 = y 0 * 1; omega
    · change y 3 = y 0 * 1; omega
    · omega
  | succ j ih =>
    let u : Fin (2 * (j + 1) + 4) := ⟨2 * j + 4, by omega⟩
    let v : Fin (2 * (j + 1) + 4) := ⟨2 * j + 5, by omega⟩
    let y' : Fin (2 * j + 4) → Nat := fun K => y (embOld j K)
    have htot : (∑ K : Fin (2 * (j + 1) + 4), y K) = (∑ K : Fin (2 * j + 4), y' K) + y u + y v :=
      sum_fin_step j y
    -- Equation for T_1 ∪ {u} and T_1 ∪ {v} force y u = y v
    have hT1u : 2 * (y u + ∑ K ∈ djT j ⟨0, by omega⟩, y' K) = ∑ K : Fin (2 * (j + 1) + 4), y K := by
      have h := hy ⟨0, by omega⟩
      unfold djT at h
      have hlt : (0 : Nat) < 2 * j + 3 := by omega
      simp only [hlt, ↓reduceDIte] at h
      rw [Finset.sum_insert (u_notMem_map j _), Finset.sum_map] at h
      exact h
    have hT1v : 2 * (y v + ∑ K ∈ djT j ⟨0, by omega⟩, y' K) = ∑ K : Fin (2 * (j + 1) + 4), y K := by
      have h := hy ⟨2 * j + 3, by omega⟩
      unfold djT at h
      have hlt : ¬(2 * j + 3 < 2 * j + 3) := by omega
      simp only [hlt, ↓reduceDIte, ↓reduceIte] at h
      rw [Finset.sum_insert (v_notMem_map j _), Finset.sum_map] at h
      exact h
    have huv : y u = y v := by omega
    -- Hence y' balances every T ∈ djT j
    have hy' : ∀ r : Fin (2 * j + 3), 2 * (∑ K ∈ djT j r, y' K) = ∑ K : Fin (2 * j + 4), y' K := by
      intro r
      have h := hy ⟨r.val, by omega⟩
      unfold djT at h
      simp only [r.isLt, ↓reduceDIte] at h
      rw [Finset.sum_insert (u_notMem_map j _), Finset.sum_map] at h
      have hreq : (⟨r.val, r.isLt⟩ : Fin (2 * j + 3)) = r := Fin.ext rfl
      rw [hreq] at h
      change 2 * (y u + ∑ K ∈ djT j r, y' K) = ∑ K : Fin (2 * (j + 1) + 4), y K at h
      omega
    have hold : ∀ K : Fin (2 * j + 4), y' K = y' ⟨0, by omega⟩ * djOmega j K := ih y' hy'
    -- Equation for {u, v} forces y u = y v = y 0 * 2^(j+1)
    have hpair : 2 * (y u + y v) = ∑ K : Fin (2 * (j + 1) + 4), y K := by
      have h := hy ⟨2 * j + 4, by omega⟩
      unfold djT at h
      have hlt : ¬(2 * j + 4 < 2 * j + 3) := by omega
      have hne1 : (2 * j + 4 : Nat) ≠ 2 * j + 3 := by omega
      simp only [hlt, hne1, ↓reduceDIte, ↓reduceIte] at h
      have hne : u ≠ v := by intro he; have := congrArg Fin.val he; dsimp [u, v] at this; omega
      rw [Finset.sum_pair hne] at h
      exact h
    have hy'sum : (∑ K : Fin (2 * j + 4), y' K) = y' ⟨0, by omega⟩ * 2 ^ (j + 2) := by
      calc (∑ K : Fin (2 * j + 4), y' K)
          = ∑ K : Fin (2 * j + 4), y' ⟨0, by omega⟩ * djOmega j K :=
              Finset.sum_congr rfl fun K _ => hold K
        _ = y' ⟨0, by omega⟩ * ∑ K : Fin (2 * j + 4), djOmega j K := (Finset.mul_sum ..).symm
        _ = y' ⟨0, by omega⟩ * 2 ^ (j + 2) := by rw [djOmega_sum]
    have hpow : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have hyu : y u = y' ⟨0, by omega⟩ * 2 ^ (j + 1) := by
      have h2u : 2 * y u = 2 * (y' ⟨0, by omega⟩ * 2 ^ (j + 1)) := by
        calc 2 * y u = y u + y v := by omega
          _ = ∑ K : Fin (2 * j + 4), y' K := by omega
          _ = y' ⟨0, by omega⟩ * (2 * 2 ^ (j + 1)) := by rw [hy'sum, hpow]
          _ = 2 * (y' ⟨0, by omega⟩ * 2 ^ (j + 1)) := by ring
      omega
    have hy0 : y' ⟨0, by omega⟩ = y ⟨0, by omega⟩ := rfl
    intro K
    by_cases hK : K.val < 2 * j + 4
    · have hKe : K = embOld j ⟨K.val, hK⟩ := Fin.ext rfl
      have h1 := hold ⟨K.val, hK⟩
      rw [hy0] at h1
      unfold djOmega
      simp only [hK, ↓reduceDIte]
      simpa [y', ← hKe] using h1
    · unfold djOmega
      simp only [hK, ↓reduceDIte]
      by_cases hKu : K.val = 2 * j + 4
      · have hKe : K = u := Fin.ext hKu
        rw [hKe, hyu, hy0]
      · have hKe : K = v := Fin.ext (by have := K.isLt; dsimp [v]; omega)
        rw [hKe, ← huv, hyu, hy0]

/-- Number of parties of `D_j`: `djN j = 2 * (2 * j + 3) + 1 = 4 * j + 7`. -/
abbrev djN (j : Nat) : Nat := 2 * (2 * j + 3) + 1

theorem djN_eq (j : Nat) : djN j = 4 * j + 7 := by unfold djN; omega

/-- LHS regions of `D_j` on `djN j = 4j + 7` parties (`djN j + 1 = 4j + 8` colours including purifier `O`). -/
abbrev djL (j : Nat) : Fin (djN j + 1) → Finset (Fin (djN j + 1)) :=
  starL (djN j)

/-- RHS regions of `D_j` (`m_j = 2j + 4` distinct subsets of the `4j + 7` parties). -/
abbrev djR (j : Nat) : Fin (2 * j + 4) → Finset (Fin (djN j + 1)) :=
  coinR (djT j)

/-- LHS radii of `D_j`. -/
abbrev djRho (j : Nat) : Fin (djN j + 1) → Nat :=
  coinRho (djT j)

/-- **Theorem 6.17(c) (Full-Cube Exponential Scaling Spectrum of `D_j`):**
For EVERY `j : Nat` and EVERY `k : Nat`, the `(4j + 7)`-party star inequality `k · D_j`
admits a full-cube integer count map on `{0, 1}^{4j + 8}` if and only if `2^(j+2) ∣ k`
(so `kmin(D_j) = 2^(j+2) = 2^((N_j + 1)/4)`). -/
theorem dj_full_spectrum (j k : Nat) :
    Nonempty (Cert (djL j) (djR j) (djRho j) (fun _ => 1) (StarFull (djN j)) k) ↔
      2 ^ (j + 2) ∣ k := by
  apply paired_coin_weighing_spectrum (m := 2 * j + 4) (n := 2 * j + 3) (by omega)
    (djT j) (djOmega j) (2 ^ (j + 2)) (djOmega_sum j) (djOmega_pos j)
  · refine ⟨fun K => if K = 0 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single (0 : Fin (2 * j + 4)) (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    have h0 : djOmega j (0 : Fin (2 * j + 4)) = 1 := djOmega_zero j
    simp [h0]
  · exact djT_balanced j
  · intro y hy K
    have hK := djT_unique_balance j y hy K
    have hysum : (∑ J : Fin (2 * j + 4), y J) = y ⟨0, by omega⟩ * 2 ^ (j + 2) := by
      calc (∑ J : Fin (2 * j + 4), y J)
          = ∑ J : Fin (2 * j + 4), y ⟨0, by omega⟩ * djOmega j J :=
              Finset.sum_congr rfl fun J _ => djT_unique_balance j y hy J
        _ = y ⟨0, by omega⟩ * 2 ^ (j + 2) := by rw [← Finset.mul_sum, djOmega_sum]
    rw [hK, hysum]
    ring

/-- Realizable-domain spectrum of `D_j`: `Spec^A(D_j) = 2^(j+2) ℕ` for every `j : Nat`. -/
theorem dj_realizable_spectrum (j k : Nat) :
    Nonempty (Cert (djL j) (djR j) (djRho j) (fun _ => 1) (realizable (djL j)) k) ↔
      2 ^ (j + 2) ∣ k := by
  rw [← star_full_cube_iff_realizable (by unfold djN; omega) (djR j) (coinR_last_notMem (djT j))]
  exact dj_full_spectrum j k

/-- Universal holographic validity of the entire infinite family `D_j` on all RT graphs. -/
theorem dj_valid (j : Nat) {t b : Nat} (g : RTGraph (djN j + 1) t b) :
    ∑ K : Fin (2 * j + 4), g.entropy (djR j K) ≤
      ∑ i : Fin (djN j + 1), (djRho j i : NNReal) * g.entropy (djL j i) := by
  obtain ⟨C⟩ := (dj_full_spectrum j (2 ^ (j + 2))).mpr (dvd_refl _)
  simpa using C.sound (by positivity) g (full_covered g (djL j))

/-- Every RHS region of `D_j` has cardinality in `[2, djN j - 1]` (i.e., `2 ≤ |J_K| ≤ 4j + 6`),
verifying the non-degeneracy condition of Definition 6.2. -/
theorem dj_rhs_card_bounds (j : Nat) (K : Fin (2 * j + 4)) :
    2 ≤ (djR j K).card ∧ (djR j K).card ≤ djN j - 1 := by
  let cAll : Fin (djN j + 1) := ⟨2 * (2 * j + 3), by unfold djN; omega⟩
  let c0 : Fin (djN j + 1) := ⟨0, by unfold djN; omega⟩
  let c1 : Fin (djN j + 1) := ⟨1, by unfold djN; omega⟩
  have hparty : cAll ∈ djR j K := of_decide_eq_true (pin_coinR_all (djT j) cAll rfl K)
  have hmem0 : c0 ∈ djR j K ∨ c1 ∈ djR j K := by
    by_cases hK : K ∈ djT j ⟨0, by omega⟩
    · left
      have h := pin_coinR_even (djT j) ⟨0, by omega⟩ c0 rfl K
      simp only [hK, decide_true] at h
      exact of_decide_eq_true h
    · right
      have h := pin_coinR_odd (djT j) ⟨0, by omega⟩ c1 rfl K
      simp only [hK, not_false_eq_true, decide_true] at h
      exact of_decide_eq_true h
  have hnotmem0 : c0 ∉ djR j K ∨ c1 ∉ djR j K := by
    by_cases hK : K ∈ djT j ⟨0, by omega⟩
    · right
      have h := pin_coinR_odd (djT j) ⟨0, by omega⟩ c1 rfl K
      simp only [hK, not_true_eq_false, decide_false] at h
      exact of_decide_eq_false h
    · left
      have h := pin_coinR_even (djT j) ⟨0, by omega⟩ c0 rfl K
      simp only [hK, decide_false] at h
      exact of_decide_eq_false h
  constructor
  · rcases hmem0 with h0 | h1
    · have hne : c0 ≠ cAll := by intro h; have := congrArg Fin.val h; dsimp [c0, cAll] at this; omega
      have hsub : ({c0, cAll} : Finset (Fin (djN j + 1))) ⊆ djR j K := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({c0, cAll} : Finset (Fin (djN j + 1))).card := (Finset.card_pair hne).symm
        _ ≤ (djR j K).card := Finset.card_le_card hsub
    · have hne : c1 ≠ cAll := by
        intro h
        have hv : (1 : Nat) = 2 * (2 * j + 3) := congrArg Fin.val h
        omega
      have hsub : ({c1, cAll} : Finset (Fin (djN j + 1))) ⊆ djR j K := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({c1, cAll} : Finset (Fin (djN j + 1))).card := (Finset.card_pair hne).symm
        _ ≤ (djR j K).card := Finset.card_le_card hsub
  · have hlast : Fin.last (djN j) ∉ djR j K := coinR_last_notMem (djT j) K
    rcases hnotmem0 with hn0 | hn1
    · have hsub : djR j K ⊆ (Finset.univ.erase (Fin.last (djN j))).erase c0 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => hn0 (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hlast (h ▸ hx), Finset.mem_univ x⟩⟩
      have hmem_er : c0 ∈ Finset.univ.erase (Fin.last (djN j)) := by
        simp [Fin.ext_iff, c0]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem_er, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
    · have hsub : djR j K ⊆ (Finset.univ.erase (Fin.last (djN j))).erase c1 := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun h => hn1 (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hlast (h ▸ hx), Finset.mem_univ x⟩⟩
      have hmem_er : c1 ∈ Finset.univ.erase (Fin.last (djN j)) := by
        simp [Fin.ext_iff, c1]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem_er, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at hle
      omega

/-- The `2j + 4` RHS regions of `D_j` are pairwise distinct for every `j : Nat`. -/
theorem dj_rhs_injective (j : Nat) : Function.Injective (djR j) := by
  intro K1 K2 hEq
  have hsame : ∀ r : Fin (2 * j + 3), (K1 ∈ djT j r) ↔ (K2 ∈ djT j r) := by
    intro r
    have hr := r.isLt
    let ce : Fin (djN j + 1) := ⟨2 * r.val, by unfold djN; omega⟩
    have h1 := pin_coinR_even (djT j) r ce rfl K1
    have h2 := pin_coinR_even (djT j) r ce rfl K2
    have hpin : pin (djR j) ce K1 = pin (djR j) ce K2 := by
      unfold pin; rw [hEq]
    rw [hpin] at h1
    have hd : decide (K1 ∈ djT j r) = decide (K2 ∈ djT j r) := h1.symm.trans h2
    exact ⟨fun h => of_decide_eq_true (hd.symm.trans (decide_eq_true h)),
           fun h => of_decide_eq_true (hd.trans (decide_eq_true h))⟩
  by_contra hne
  let y : Fin (2 * j + 4) → Nat := fun K =>
    2 * djOmega j K + (if K = K1 then 1 else 0) - (if K = K2 then 1 else 0)
  have hge : ∀ K, (if K = K2 then 1 else 0) ≤ 2 * djOmega j K := fun K => by
    have := djOmega_pos j K; split_ifs <;> omega
  have hsum_y : ∑ K : Fin (2 * j + 4), y K = 2 * 2 ^ (j + 2) := by
    have h1 : (∑ K : Fin (2 * j + 4), (y K + if K = K2 then 1 else 0)) =
        ∑ K : Fin (2 * j + 4), (2 * djOmega j K + if K = K1 then 1 else 0) := by
      apply Finset.sum_congr rfl; intro K _
      have := hge K; dsimp [y]; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, djOmega_sum] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    omega
  have hy_bal : ∀ r : Fin (2 * j + 3), 2 * (∑ K ∈ djT j r, y K) = ∑ K : Fin (2 * j + 4), y K := by
    intro r
    have h1 : (∑ K ∈ djT j r, (y K + if K = K2 then 1 else 0)) =
        ∑ K ∈ djT j r, (2 * djOmega j K + if K = K1 then 1 else 0) := by
      apply Finset.sum_congr rfl; intro K _
      have := hge K; dsimp [y]; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have h_ind : (∑ K ∈ djT j r, if K = K2 then (1 : Nat) else 0) =
        (∑ K ∈ djT j r, if K = K1 then (1 : Nat) else 0) := by
      simp only [Finset.sum_ite_eq']
      by_cases hK1 : K1 ∈ djT j r
      · have hK2 : K2 ∈ djT j r := (hsame r).mp hK1
        simp [hK1, hK2]
      · have hK2 : K2 ∉ djT j r := fun h => hK1 ((hsame r).mpr h)
        simp [hK1, hK2]
    have hbal := djT_balanced j r
    rw [hsum_y]; omega
  have huniq := djT_unique_balance j y hy_bal
  have hy0_eq : y ⟨0, by omega⟩ * 2 ^ (j + 2) = 2 * 2 ^ (j + 2) := by
    calc y ⟨0, by omega⟩ * 2 ^ (j + 2)
        = y ⟨0, by omega⟩ * ∑ K : Fin (2 * j + 4), djOmega j K := by rw [djOmega_sum]
      _ = ∑ K : Fin (2 * j + 4), y ⟨0, by omega⟩ * djOmega j K := Finset.mul_sum ..
      _ = ∑ K : Fin (2 * j + 4), y K := Finset.sum_congr rfl fun K _ => (huniq K).symm
      _ = 2 * 2 ^ (j + 2) := hsum_y
  have hpow_pos : 0 < 2 ^ (j + 2) := by positivity
  have hy0_val : y ⟨0, by omega⟩ = 2 := Nat.eq_of_mul_eq_mul_right hpow_pos hy0_eq
  have hK1_eq := huniq K1
  rw [hy0_val] at hK1_eq
  have hK1_ge := hge K1
  dsimp [y] at hK1_eq
  simp only [↓reduceIte, hne] at hK1_eq
  omega

/-- **Unbounded Minimal Scaling Across Arbitrary `N`:**
For every threshold `B : Nat`, the valid `(4B + 7)`-party star inequality `D_B` admits a
full-cube integer count map at `k = 2^(B + 2)` (so `kmin(D_B) < ∞`), yet admits NO integer
count map on either the full cube or `A(D_B)` at any positive scale `k ≤ B`. -/
theorem unbounded_kmin_star (B : Nat) :
    Nonempty (Cert (djL B) (djR B) (djRho B) (fun _ => 1) (StarFull (djN B)) (2 ^ (B + 2))) ∧
    ∀ k : Nat, 0 < k → k ≤ B →
      ¬ Nonempty (Cert (djL B) (djR B) (djRho B) (fun _ => 1) (StarFull (djN B)) k) ∧
      ¬ Nonempty (Cert (djL B) (djR B) (djRho B) (fun _ => 1) (realizable (djL B)) k) := by
  refine ⟨(dj_full_spectrum B (2 ^ (B + 2))).mpr (dvd_refl _), ?_⟩
  intro k hk hle
  have hlt : k < 2 ^ (B + 2) := by
    have hpow : B + 2 < 2 ^ (B + 2) := Nat.lt_two_pow_self
    omega
  have hndvd : ¬ (2 ^ (B + 2) ∣ k) := Nat.not_dvd_of_pos_of_lt hk hlt
  exact ⟨fun h => hndvd ((dj_full_spectrum B k).mp h),
         fun h => hndvd ((dj_realizable_spectrum B k).mp h)⟩

end ExponentialFamilyDj

end Emergence.StarSpectrum
