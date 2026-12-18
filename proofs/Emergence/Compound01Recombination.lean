module

public import Mathlib.Tactic
public import Emergence.Phase55ArithmeticResidues

/-!
# EMERGENCE-COMPOUND-01 — Mathematical Recombination, Local Arithmetic Collapse Spectra,
# Pin-Quota Generalization, Q_R / CMP-12 Symmetry Gaps, and Hadamard D_3 Obstruction

All original mathematical claims in `EMERGENCE-COMPOUND-01` (Rounds 0–7 + Supplemental Research
Direction A–E), formally verified in Lean 4.36 strictly within `{propext, Classical.choice, Quot.sound}`:

1. **Section 1 (Supplement A + Alpha R1):** General `CollapseSpec(E)` & `δ_e(k)` theory:
   additive subsemigroup closure, antitone monotonicity, subadditivity of `δ_e(k)`, Schur/Frobenius
   eventual periodicity, Alpha's `CapacityDecrement_FH02_Transfer` bridge, explicit finite coprime
   realizability (`CollapseSpec(e₁) = 2ℕ+`, `CollapseSpec(e₂) = 3ℕ+`, joint `6ℕ+`, `F₁ ≠ ∅`),
   and strict-inclusion witness `CollapseSpec({e₁,e₂}) ⊊ CollapseSpec(e₁) ∩ CollapseSpec(e₂)`.
2. **Section 2 (Supplement A — Infinite Theorem):** `HEIvectors.txt` line 14 edge `(3, 11)`:
   four-pin overlap proof (`O, A, B, C`, mass `2k`, quotas `⌈3k/2⌉`, shared capacity `k`) proving
   `δ_{(3,11)}(k) = k % 2` and `CollapseSpec(3, 11) = {k ≥ 1 | 2 ∣ k}` for ALL `k ≥ 1`, bridged
   directly to `Phase55ArithmeticResidues.IsN6Line14Contraction`, `n6F1`, and `n6F2`.
3. **Section 3 (Section 9.2 / CMP-04):** Binary Pin-Quota lemma, weighted aggregate subset theorem,
   and general lossless unary threshold expansion for arbitrary integer boxes `[0, β]` **including
   interior pins `0 ≤ p ≤ β`**.
4. **Section 4 (Gamma R1 + CMP-12):** Arbitrary-`R ≥ 3` `Q_R` spectrum (`k_min = 2`, `Spec = {k ≥ 2}`),
   exact `Q_4` rank-1 Pin-Quota survival witness (`(1/2)^4` satisfies all 16 rounded quotas), and
   `CMP-12` (`Q_3 × C_m` purifier-glued abstract weighted-cube family with unrestricted spectrum
   `{k ≥ 2}` and `C_m`-equivariant spectrum `mℕ+` for all `m ≥ 2`).
5. **Section 5 (Delta R1, Independently Verified by Gamma):** Exact Hadamard `ℓ₁(ℤ³) ≅ ℓ_∞(ℤ⁴)`
   isometry and Delta's parity-matched 17-vertex abstract `D_3` coupled-parity obstruction
   (every 1-vertex pin neighborhood is `k=1` SAT, global `k=1` is UNSAT, `k=2` SAT).
6. **Section 6 (Round 3):** Sound monotone deflationary closure confluence on partial orders
   and an explicit 2-vertex strict-descent order-sensitive contraction-repair counterexample.
-/

@[expose] public section

namespace Emergence.Compound01Recombination

open Emergence.Phase55ArithmeticResidues

/-! ## Section 1: General Collapse Spectra `CollapseSpec(E)`, `δ_e(k)`, and `FH-02` Transfer -/

section CollapseSpecGeneral

/-- A finite pinned weighted-box `ℓ₁`-contraction system on vertex set `V` and coordinates `Fin R`. -/
structure PinnedSystem (V : Type) (R : ℕ) where
  beta : Fin R → ℕ
  isPin : V → Prop
  pinVal : V → Fin R → ℕ
  pinVal_le : ∀ v j, isPin v → pinVal v j ≤ beta j
  edgeCap : V → V → Option ℕ

/-- Scale-`k` integer contraction on a `PinnedSystem`. -/
def IsScaleKContraction {V : Type} {R : ℕ} (S : PinnedSystem V R) (k : ℕ) (f : V → Fin R → ℤ) : Prop :=
  (∀ v j, 0 ≤ f v j ∧ f v j ≤ (k : ℤ) * (S.beta j : ℤ)) ∧
  (∀ v, S.isPin v → ∀ j, f v j = (k : ℤ) * (S.pinVal v j : ℤ)) ∧
  (∀ u v c, S.edgeCap u v = some c → ∑ j : Fin R, |f u j - f v j| ≤ (k : ℤ) * (c : ℤ))

/-- `ℓ₁` output distance between two vertices under `f`. -/
def outDist {V : Type} {R : ℕ} (f : V → Fin R → ℤ) (u v : V) : ℤ :=
  ∑ j : Fin R, |f u j - f v j|

lemma outDist_nonneg {V : Type} {R : ℕ} (f : V → Fin R → ℤ) (u v : V) :
    0 ≤ outDist f u v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma outDist_add_le {V : Type} {R : ℕ} (f g : V → Fin R → ℤ) (u v : V) :
    outDist (fun w j => f w j + g w j) u v ≤ outDist f u v + outDist g u v := by
  unfold outDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := abs_add_le (f u j - f v j) (g u j - g v j)
  have heq : (f u j + g u j) - (f v j + g v j) = (f u j - f v j) + (g u j - g v j) := by ring
  rw [heq]
  exact h

/-- Additive closure of scale-`k` contractions (`k₁ + k₂`). -/
theorem contraction_add {V : Type} {R : ℕ} {S : PinnedSystem V R} {k₁ k₂ : ℕ}
    {f₁ f₂ : V → Fin R → ℤ}
    (hf₁ : IsScaleKContraction S k₁ f₁) (hf₂ : IsScaleKContraction S k₂ f₂) :
    IsScaleKContraction S (k₁ + k₂) (fun v j => f₁ v j + f₂ v j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v j
    have h1 := hf₁.1 v j
    have h2 := hf₂.1 v j
    push_cast
    constructor <;> nlinarith
  · intro v hv j
    dsimp only
    rw [hf₁.2.1 v hv j, hf₂.2.1 v hv j]
    push_cast; ring
  · intro u v c hc
    have htri := outDist_add_le f₁ f₂ u v
    have h1 : outDist f₁ u v ≤ (k₁ : ℤ) * (c : ℤ) := hf₁.2.2 u v c hc
    have h2 : outDist f₂ u v ≤ (k₂ : ℤ) * (c : ℤ) := hf₂.2.2 u v c hc
    change outDist (fun w j => f₁ w j + f₂ w j) u v ≤ ((k₁ + k₂ : ℕ) : ℤ) * (c : ℤ)
    push_cast
    linarith

/-- Joint collapse spectrum of a set of edges `E ⊆ V × V`. -/
def CollapseSpec {V : Type} {R : ℕ} (S : PinnedSystem V R) (E : Set (V × V)) : Set ℕ :=
  {k | 1 ≤ k ∧ ∃ f, IsScaleKContraction S k f ∧ ∀ e ∈ E, f e.1 = f e.2}

/-- **Additive Subsemigroup Closure of `CollapseSpec(E)`:** -/
theorem collapseSpec_add_mem {V : Type} {R : ℕ} (S : PinnedSystem V R) (E : Set (V × V))
    {k₁ k₂ : ℕ} (h1 : k₁ ∈ CollapseSpec S E) (h2 : k₂ ∈ CollapseSpec S E) :
    k₁ + k₂ ∈ CollapseSpec S E := by
  obtain ⟨hk1, f1, hf1, hc1⟩ := h1
  obtain ⟨hk2, f2, hf2, hc2⟩ := h2
  refine ⟨by omega, fun v j => f1 v j + f2 v j, contraction_add hf1 hf2, ?_⟩
  intro e he
  funext j
  dsimp only
  rw [congrFun (hc1 e he) j, congrFun (hc2 e he) j]

/-- **Antitone Monotonicity of `CollapseSpec(E)`:** larger edge sets have smaller collapse spectra. -/
theorem collapseSpec_antitone {V : Type} {R : ℕ} (S : PinnedSystem V R)
    {E₁ E₂ : Set (V × V)} (hsub : E₁ ⊆ E₂) :
    CollapseSpec S E₂ ⊆ CollapseSpec S E₁ := by
  intro k ⟨hk, f, hf, hc⟩
  exact ⟨hk, f, hf, fun e he => hc e (hsub he)⟩

/-- Attainable output distance predicate on edge `(u, v)` at scale `k`. -/
def AttainsEdgeDist {V : Type} {R : ℕ} (S : PinnedSystem V R) (u v : V) (k : ℕ) (d : ℕ) : Prop :=
  ∃ f, IsScaleKContraction S k f ∧ outDist f u v ≤ (d : ℤ)

/-- **Subadditivity of Minimal Attainable Edge Distance `δ_e(k)`:** -/
theorem delta_subadditive {V : Type} {R : ℕ} (S : PinnedSystem V R) (u v : V)
    {k₁ k₂ d₁ d₂ : ℕ}
    (h1 : AttainsEdgeDist S u v k₁ d₁) (h2 : AttainsEdgeDist S u v k₂ d₂) :
    AttainsEdgeDist S u v (k₁ + k₂) (d₁ + d₂) := by
  obtain ⟨f1, hf1, hd1⟩ := h1
  obtain ⟨f2, hf2, hd2⟩ := h2
  refine ⟨fun w j => f1 w j + f2 w j, contraction_add hf1 hf2, ?_⟩
  have htri := outDist_add_le f1 f2 u v
  push_cast
  linarith

/-- **Elementary Schur / Frobenius Eventual Periodicity of Any Additive Subsemigroup of `ℕ₊`:**
If `M ⊆ ℕ` is closed under addition and contains positive `a, b ∈ M` with `d = Nat.gcd a b`,
then every `n * d` with `(a / d) * (b / d) ≤ n` lies in `M`. -/
theorem subsemigroup_eventually_periodic_pair
    (M : Set ℕ) (hadd : ∀ x ∈ M, ∀ y ∈ M, x + y ∈ M)
    {a b : ℕ} (ha : a ∈ M) (hb : b ∈ M) (ha0 : 0 < a) (hb0 : 0 < b) :
    let d := Nat.gcd a b
    ∀ n : ℕ, (a / d) * (b / d) ≤ n → n * d ∈ M := by
  intro d n hn
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha0
  have hd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hd_b : d ∣ b := Nat.gcd_dvd_right a b
  set a' := a / d
  set b' := b / d
  have ha_eq : a' * d = a := Nat.div_mul_cancel hd_a
  have hb_eq : b' * d = b := Nat.div_mul_cancel hd_b
  have ha'_pos : 0 < a' := Nat.pos_of_mul_pos_right (by rw [ha_eq]; exact ha0)
  have hb'_pos : 0 < b' := Nat.pos_of_mul_pos_right (by rw [hb_eq]; exact hb0)
  have hcop : Nat.Coprime a' b' := by
    have := Nat.coprime_div_gcd_div_gcd hd_pos (m := a) (n := b)
    simpa [d, a', b'] using this
  have hmul : ∀ m : ℕ, 0 < m → ∀ x ∈ M, m * x ∈ M := by
    intro m hm x hx
    induction m with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hx
      | succ k' =>
        have hprev : (k' + 1) * x ∈ M := ih (by omega)
        have heq : (k' + 1 + 1) * x = (k' + 1) * x + x := by ring
        rw [heq]
        exact hadd _ hprev x hx
  have hbez := Nat.gcd_eq_gcd_ab a' b'
  rw [hcop.gcd_eq_one] at hbez
  have ha'_zpos : (0 : ℤ) < (a' : ℤ) := by exact_mod_cast ha'_pos
  set rZ : ℤ := ((n : ℤ) * Nat.gcdB a' b') % (a' : ℤ)
  have hrZ_nn : 0 ≤ rZ := Int.emod_nonneg _ (by omega)
  have hrZ_lt : rZ < (a' : ℤ) := Int.emod_lt_of_pos _ ha'_zpos
  set r : ℕ := rZ.toNat
  have hr_cast : (r : ℤ) = rZ := Int.toNat_of_nonneg hrZ_nn
  have hr_lt : r < a' := by omega
  have hcong : (a' : ℤ) ∣ ((n : ℤ) - (r : ℤ) * (b' : ℤ)) := by
    have h1 : (r : ℤ) * (b' : ℤ) % (a' : ℤ) = (n : ℤ) % (a' : ℤ) := by
      rw [hr_cast]
      dsimp [rZ]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_assoc]
      have hbb : (Nat.gcdB a' b' * (b' : ℤ)) % (a' : ℤ) = 1 % (a' : ℤ) := by
        have hbez' : (1 : ℤ) = (a' : ℤ) * Nat.gcdA a' b' + (b' : ℤ) * Nat.gcdB a' b' := by
          simpa using hbez
        have hdvd : (a' : ℤ) ∣ (1 - Nat.gcdB a' b' * (b' : ℤ)) :=
          ⟨Nat.gcdA a' b', by linarith⟩
        exact Int.modEq_iff_dvd.mpr hdvd
      rw [Int.mul_emod, hbb, ← Int.mul_emod, mul_one]
    exact Int.modEq_iff_dvd.mp h1
  have hrb_lt : r * b' < a' * b' := Nat.mul_lt_mul_of_pos_right hr_lt hb'_pos
  have hdiff_pos : 0 < n - r * b' := by omega
  have hdiff_dvd : a' ∣ (n - r * b') := by
    have hcast : ((n - r * b' : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) * (b' : ℤ) := by omega
    rw [← Int.natCast_dvd_natCast, hcast]
    exact hcong
  obtain ⟨q, hq⟩ := hdiff_dvd
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq; omega
  have hdecomp : n * d = q * a + r * b := by
    have hn_eq : n = q * a' + r * b' := by
      have hq' : n - r * b' = q * a' := by rw [hq, mul_comm]
      omega
    calc n * d = (q * a' + r * b') * d := by rw [hn_eq]
      _ = q * (a' * d) + r * (b' * d) := by ring
      _ = q * a + r * b := by rw [ha_eq, hb_eq]
  rw [hdecomp]
  by_cases hr0 : r = 0
  · rw [hr0, zero_mul, add_zero]
    exact hmul q hq_pos a ha
  · exact hadd _ (hmul q hq_pos a ha) _ (hmul r (by omega) b hb)

/-- **Alpha's Round 1 `CapacityDecrement_FH02_Transfer` Bridge:** -/
theorem capacity_decrement_fh02_transfer {V : Type} {R : ℕ} (S : PinnedSystem V R) (u v : V)
    (hcap : S.edgeCap u v = some 1)
    (h1_not : 1 ∉ CollapseSpec S {(u, v)})
    (hk_mem : ∃ k, 2 ≤ k ∧ k ∈ CollapseSpec S {(u, v)}) :
    (∀ f, IsScaleKContraction S 1 f → outDist f u v = 1) ∧
    (∃ k ≥ 2, ∃ g, IsScaleKContraction S k g ∧ outDist g u v = 0) := by
  constructor
  · intro f hf
    have hle : outDist f u v ≤ 1 := by
      have := hf.2.2 u v 1 hcap
      simpa [outDist] using this
    have hnn : 0 ≤ outDist f u v := outDist_nonneg f u v
    by_contra hne
    have hzero : outDist f u v = 0 := by omega
    apply h1_not
    refine ⟨le_rfl, f, hf, ?_⟩
    intro e he
    have heq : e = (u, v) := he
    subst heq
    funext j
    have hle_sum : |f u j - f v j| ≤ ∑ i : Fin R, |f u i - f v i| :=
      Finset.single_le_sum (f := fun i : Fin R => |f u i - f v i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have hterm : |f u j - f v j| ≤ 0 := by
      change ∑ i : Fin R, |f u i - f v i| = 0 at hzero
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hterm (abs_nonneg _)))
  · obtain ⟨k, hk2, _, g, hg, hgc⟩ := hk_mem
    refine ⟨k, hk2, g, hg, ?_⟩
    have heq : g u = g v := hgc (u, v) rfl
    unfold outDist
    simp [heq]

/-- Compact `R = 8` binary pinned system realizing coprime collapse spectra `2ℕ+`, `3ℕ+`, joint `6ℕ+`. -/
def coprime23System : PinnedSystem (Fin 18) 8 where
  beta := fun _ => 1
  isPin := fun v => v.1 < 14
  pinVal := fun v j =>
    match v.1, j.1 with
    | 1, 0 | 1, 1 => 1
    | 2, 0 => 1
    | 3, 1 => 1
    | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6 | 4, 7 => 1
    | 5, 2 | 5, 3 | 5, 4 => 1
    | 6, 5 | 6, 6 | 6, 7 => 1
    | 7, 2 | 7, 3 | 7, 5 => 1
    | 8, 4 | 8, 6 | 8, 7 => 1
    | 9, 2 | 9, 4 | 9, 5 => 1
    | 10, 3 | 10, 6 | 10, 7 => 1
    | 11, 3 | 11, 4 | 11, 5 => 1
    | 12, 2 | 12, 6 | 12, 7 => 1
    | _, _ => 0
  pinVal_le := by intro v j _; fin_cases v <;> fin_cases j <;> decide
  edgeCap := fun u v =>
    match u.1, v.1 with
    | 0, 14 => some 1 | 1, 14 => some 1
    | 2, 15 => some 1 | 3, 15 => some 1
    | 14, 15 => some 1
    | 0, 16 => some 2 | 4, 16 => some 4 | 5, 16 => some 3 | 6, 16 => some 3
    | 0, 17 => some 2 | 4, 17 => some 4
    | 7, 17 => some 3 | 8, 17 => some 3 | 9, 17 => some 3
    | 10, 17 => some 3 | 11, 17 => some 3 | 12, 17 => some 3
    | 16, 17 => some 2
    | _, _ => none

/-- Fast scale-1 base contraction on `coprime23System`. -/
def coprime23Base1 : Fin 18 → Fin 8 → ℤ := fun v j =>
  if v.1 < 14 then (coprime23System.pinVal v j : ℤ)
  else match v.1, j.1 with
    | 14, 0 => 1
    | 16, 2 | 16, 5 => 1
    | 17, 5 | 17, 6 => 1
    | _, _ => 0

/-- Fast scale-2 contraction collapsing `e₁ = (14, 15)` on `coprime23System`. -/
def coprime23Coll1 : Fin 18 → Fin 8 → ℤ := fun v j =>
  if v.1 < 14 then 2 * (coprime23System.pinVal v j : ℤ)
  else if v.1 = 14 ∨ v.1 = 15 then (if j.1 < 2 then 1 else 0)
  else 2 * coprime23Base1 v j

/-- Fast scale-3 contraction collapsing `e₂ = (16, 17)` on `coprime23System`. -/
def coprime23Coll2 : Fin 18 → Fin 8 → ℤ := fun v j =>
  if v.1 < 14 then 3 * (coprime23System.pinVal v j : ℤ)
  else if v.1 = 16 ∨ v.1 = 17 then (if 2 ≤ j.1 then 1 else 0)
  else 3 * coprime23Base1 v j

/-- Fast scale-6 contraction collapsing BOTH `e₁` and `e₂` on `coprime23System`. -/
def coprime23CollBoth : Fin 18 → Fin 8 → ℤ := fun v j =>
  if v.1 < 14 then 6 * (coprime23System.pinVal v j : ℤ)
  else if v.1 = 14 ∨ v.1 = 15 then (if j.1 < 2 then 3 else 0)
  else (if 2 ≤ j.1 then 2 else 0)

lemma contraction_smul {V : Type} {R : ℕ} {S : PinnedSystem V R} {s : ℕ} {f : V → Fin R → ℤ}
    (m : ℕ) (hf : IsScaleKContraction S s f) :
    IsScaleKContraction S (m * s) (fun v j => (m : ℤ) * f v j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v j
    have a := hf.1 v j
    push_cast
    exact ⟨mul_nonneg (Nat.cast_nonneg m) a.1,
           by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg m)⟩
  · intro v hv j
    dsimp only; rw [hf.2.1 v hv j]; push_cast; ring
  · intro u v c hc
    have he := hf.2.2 u v c hc
    have hfac : ∑ j : Fin R, |(m : ℤ) * f u j - (m : ℤ) * f v j| =
        (m : ℤ) * ∑ j : Fin R, |f u j - f v j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [hfac]; push_cast; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)

/-- Fast Boolean verifier for `IsScaleKContraction coprime23System k f`. -/
def checkCoprime23 (k : ℕ) (f : Fin 18 → Fin 8 → ℤ) : Bool :=
  ((List.finRange 18).all fun v => (List.finRange 8).all fun j =>
      decide (0 ≤ f v j ∧ f v j ≤ (k : ℤ))) &&
  ((List.finRange 18).all fun v =>
      if v.1 < 14 then (List.finRange 8).all fun j =>
        decide (f v j = (k : ℤ) * (coprime23System.pinVal v j : ℤ))
      else true) &&
  ((List.finRange 18).all fun u => (List.finRange 18).all fun v =>
      match coprime23System.edgeCap u v with
      | none => true
      | some c => decide (∑ j : Fin 8, |f u j - f v j| ≤ (k : ℤ) * (c : ℤ)))

lemma checkCoprime23_sound (k : ℕ) (f : Fin 18 → Fin 8 → ℤ)
    (hok : checkCoprime23 k f = true) : IsScaleKContraction coprime23System k f := by
  unfold checkCoprime23 at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨hbox, hpin⟩, hedge⟩ := hok
  refine ⟨?_, ?_, ?_⟩
  · intro v j
    have hv := (List.all_eq_true.mp hbox) v (List.mem_finRange v)
    have hj := (List.all_eq_true.mp hv) j (List.mem_finRange j)
    simp only [decide_eq_true_eq] at hj
    simpa [coprime23System] using hj
  · intro v hv j
    have hv' := (List.all_eq_true.mp hpin) v (List.mem_finRange v)
    have hlt : v.1 < 14 := hv
    simp only [hlt, ↓reduceIte] at hv'
    have hj := (List.all_eq_true.mp hv') j (List.mem_finRange j)
    simp only [decide_eq_true_eq] at hj
    exact hj
  · intro u v c hc
    have hu := (List.all_eq_true.mp hedge) u (List.mem_finRange u)
    have hv := (List.all_eq_true.mp hu) v (List.mem_finRange v)
    rw [hc] at hv
    simpa [decide_eq_true_eq] using hv

lemma coprime23Base1_valid : IsScaleKContraction coprime23System 1 coprime23Base1 :=
  checkCoprime23_sound 1 coprime23Base1 (by decide)

lemma coprime23Coll1_valid : IsScaleKContraction coprime23System 2 coprime23Coll1 :=
  checkCoprime23_sound 2 coprime23Coll1 (by decide)

lemma coprime23Coll2_valid : IsScaleKContraction coprime23System 3 coprime23Coll2 :=
  checkCoprime23_sound 3 coprime23Coll2 (by decide)

lemma coprime23CollBoth_valid : IsScaleKContraction coprime23System 6 coprime23CollBoth :=
  checkCoprime23_sound 6 coprime23CollBoth (by decide)

/-- Helper: expand `∑ j : Fin 8, |f u j - y j|` for a pin `u` of `coprime23System` in O(1) heartbeats. -/
private lemma c23_pin_bound {k : ℕ} {f : Fin 18 → Fin 8 → ℤ} (hf : IsScaleKContraction coprime23System k f)
    (u w : Fin 18) (hu : u.1 < 14) (c : ℕ) (hc : coprime23System.edgeCap u w = some c)
    (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (h0 : coprime23System.pinVal u 0 = b0) (h1 : coprime23System.pinVal u 1 = b1)
    (h2 : coprime23System.pinVal u 2 = b2) (h3 : coprime23System.pinVal u 3 = b3)
    (h4 : coprime23System.pinVal u 4 = b4) (h5 : coprime23System.pinVal u 5 = b5)
    (h6 : coprime23System.pinVal u 6 = b6) (h7 : coprime23System.pinVal u 7 = b7) :
    |(k : ℤ) * b0 - f w 0| + |(k : ℤ) * b1 - f w 1| + |(k : ℤ) * b2 - f w 2| + |(k : ℤ) * b3 - f w 3| +
    |(k : ℤ) * b4 - f w 4| + |(k : ℤ) * b5 - f w 5| + |(k : ℤ) * b6 - f w 6| + |(k : ℤ) * b7 - f w 7| ≤
    (k : ℤ) * (c : ℤ) := by
  have he := hf.2.2 u w c hc
  have hp := hf.2.1 u hu
  rw [Fin.sum_univ_eight] at he
  rw [hp 0, hp 1, hp 2, hp 3, hp 4, hp 5, hp 6, hp 7, h0, h1, h2, h3, h4, h5, h6, h7] at he
  exact he

/-- **Arithmetic Independence & Coprime Collapse-Spectrum Realizability (`2ℕ+`, `3ℕ+`, joint `6ℕ+`):** -/
theorem coprime_collapseSpec_2_3_realizable :
    (∃ f, IsScaleKContraction coprime23System 1 f) ∧
    (∀ k : ℕ, k ∈ CollapseSpec coprime23System {(⟨14, by decide⟩, ⟨15, by decide⟩)} ↔ 1 ≤ k ∧ 2 ∣ k) ∧
    (∀ k : ℕ, k ∈ CollapseSpec coprime23System {(⟨16, by decide⟩, ⟨17, by decide⟩)} ↔ 1 ≤ k ∧ 3 ∣ k) ∧
    (∀ k : ℕ, k ∈ CollapseSpec coprime23System
        {(⟨14, by decide⟩, ⟨15, by decide⟩), (⟨16, by decide⟩, ⟨17, by decide⟩)} ↔ 1 ≤ k ∧ 6 ∣ k) := by
  have hnec2 : ∀ {k f}, IsScaleKContraction coprime23System k f →
      f ⟨14, by decide⟩ = f ⟨15, by decide⟩ → 2 ∣ k := by
    intro k f hf heq
    have hb := fun j : Fin 8 => hf.1 ⟨14, by decide⟩ j
    have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
    have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
    simp only [coprime23System, Nat.cast_one, mul_one] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    have h0' := c23_pin_bound hf ⟨0, by decide⟩ ⟨14, by decide⟩ (by decide) 1 rfl 0 0 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h1' := c23_pin_bound hf ⟨1, by decide⟩ ⟨14, by decide⟩ (by decide) 1 rfl 1 1 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h2' := c23_pin_bound hf ⟨2, by decide⟩ ⟨15, by decide⟩ (by decide) 1 rfl 1 0 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h3' := c23_pin_bound hf ⟨3, by decide⟩ ⟨15, by decide⟩ (by decide) 1 rfl 0 1 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    rw [← heq] at h2' h3'
    simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, zero_sub, abs_neg] at h0' h1' h2' h3'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h0'
    rw [abs_of_nonneg (sub_nonneg.mpr hb0.2), abs_of_nonneg (sub_nonneg.mpr hb1.2), abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h1'
    rw [abs_of_nonneg (sub_nonneg.mpr hb0.2), abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h2'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg (sub_nonneg.mpr hb1.2), abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h3'
    have h2x : 2 * f ⟨14, by decide⟩ 0 = (k : ℤ) := by omega
    have hto : ((f ⟨14, by decide⟩ 0).toNat : ℤ) = f ⟨14, by decide⟩ 0 := Int.toNat_of_nonneg hb0.1
    refine ⟨(f ⟨14, by decide⟩ 0).toNat, ?_⟩
    have hmulz : ((2 * (f ⟨14, by decide⟩ 0).toNat : ℕ) : ℤ) = (k : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hto]; exact h2x
    exact_mod_cast hmulz.symm
  have hnec3 : ∀ {k f}, IsScaleKContraction coprime23System k f →
      f ⟨16, by decide⟩ = f ⟨17, by decide⟩ → 3 ∣ k := by
    intro k f hf heq
    have hb := fun j : Fin 8 => hf.1 ⟨16, by decide⟩ j
    have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
    have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6; have hb7 := hb 7
    simp only [coprime23System, Nat.cast_one, mul_one] at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
    have h0'  := c23_pin_bound hf ⟨0, by decide⟩  ⟨16, by decide⟩ (by decide) 2 rfl 0 0 0 0 0 0 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h4'  := c23_pin_bound hf ⟨4, by decide⟩  ⟨16, by decide⟩ (by decide) 4 rfl 0 0 1 1 1 1 1 1 rfl rfl rfl rfl rfl rfl rfl rfl
    have h5'  := c23_pin_bound hf ⟨5, by decide⟩  ⟨16, by decide⟩ (by decide) 3 rfl 0 0 1 1 1 0 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h6'  := c23_pin_bound hf ⟨6, by decide⟩  ⟨16, by decide⟩ (by decide) 3 rfl 0 0 0 0 0 1 1 1 rfl rfl rfl rfl rfl rfl rfl rfl
    have h7'  := c23_pin_bound hf ⟨7, by decide⟩  ⟨17, by decide⟩ (by decide) 3 rfl 0 0 1 1 0 1 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h8'  := c23_pin_bound hf ⟨8, by decide⟩  ⟨17, by decide⟩ (by decide) 3 rfl 0 0 0 0 1 0 1 1 rfl rfl rfl rfl rfl rfl rfl rfl
    have h9'  := c23_pin_bound hf ⟨9, by decide⟩  ⟨17, by decide⟩ (by decide) 3 rfl 0 0 1 0 1 1 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h10' := c23_pin_bound hf ⟨10, by decide⟩ ⟨17, by decide⟩ (by decide) 3 rfl 0 0 0 1 0 0 1 1 rfl rfl rfl rfl rfl rfl rfl rfl
    have h11' := c23_pin_bound hf ⟨11, by decide⟩ ⟨17, by decide⟩ (by decide) 3 rfl 0 0 0 1 1 1 0 0 rfl rfl rfl rfl rfl rfl rfl rfl
    have h12' := c23_pin_bound hf ⟨12, by decide⟩ ⟨17, by decide⟩ (by decide) 3 rfl 0 0 1 0 0 0 1 1 rfl rfl rfl rfl rfl rfl rfl rfl
    rw [← heq] at h7' h8' h9' h10' h11' h12'
    simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one, zero_sub, abs_neg] at h0' h4' h5' h6' h7' h8' h9' h10' h11' h12'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h0'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg (sub_nonneg.mpr hb2.2), abs_of_nonneg (sub_nonneg.mpr hb3.2),
        abs_of_nonneg (sub_nonneg.mpr hb4.2), abs_of_nonneg (sub_nonneg.mpr hb5.2), abs_of_nonneg (sub_nonneg.mpr hb6.2), abs_of_nonneg (sub_nonneg.mpr hb7.2)] at h4'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg (sub_nonneg.mpr hb2.2), abs_of_nonneg (sub_nonneg.mpr hb3.2),
        abs_of_nonneg (sub_nonneg.mpr hb4.2), abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h5'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg (sub_nonneg.mpr hb5.2), abs_of_nonneg (sub_nonneg.mpr hb6.2), abs_of_nonneg (sub_nonneg.mpr hb7.2)] at h6'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg (sub_nonneg.mpr hb2.2), abs_of_nonneg (sub_nonneg.mpr hb3.2),
        abs_of_nonneg hb4.1, abs_of_nonneg (sub_nonneg.mpr hb5.2), abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h7'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
        abs_of_nonneg (sub_nonneg.mpr hb4.2), abs_of_nonneg hb5.1, abs_of_nonneg (sub_nonneg.mpr hb6.2), abs_of_nonneg (sub_nonneg.mpr hb7.2)] at h8'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg (sub_nonneg.mpr hb2.2), abs_of_nonneg hb3.1,
        abs_of_nonneg (sub_nonneg.mpr hb4.2), abs_of_nonneg (sub_nonneg.mpr hb5.2), abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h9'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg (sub_nonneg.mpr hb3.2),
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg (sub_nonneg.mpr hb6.2), abs_of_nonneg (sub_nonneg.mpr hb7.2)] at h10'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg (sub_nonneg.mpr hb3.2),
        abs_of_nonneg (sub_nonneg.mpr hb4.2), abs_of_nonneg (sub_nonneg.mpr hb5.2), abs_of_nonneg hb6.1, abs_of_nonneg hb7.1] at h11'
    rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg (sub_nonneg.mpr hb2.2), abs_of_nonneg hb3.1,
        abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg (sub_nonneg.mpr hb6.2), abs_of_nonneg (sub_nonneg.mpr hb7.2)] at h12'
    have h3y5 : 3 * f ⟨16, by decide⟩ 5 = (k : ℤ) := by omega
    have hto : ((f ⟨16, by decide⟩ 5).toNat : ℤ) = f ⟨16, by decide⟩ 5 := Int.toNat_of_nonneg hb5.1
    refine ⟨(f ⟨16, by decide⟩ 5).toNat, ?_⟩
    have hmulz : ((3 * (f ⟨16, by decide⟩ 5).toNat : ℕ) : ℤ) = (k : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, hto]; exact h3y5
    exact_mod_cast hmulz.symm
  refine ⟨⟨coprime23Base1, coprime23Base1_valid⟩, ?_, ?_, ?_⟩
  · intro k; constructor
    · rintro ⟨hk, f, hf, hc⟩; exact ⟨hk, hnec2 hf (hc _ rfl)⟩
    · rintro ⟨hk, ⟨m, hm⟩⟩
      have hmul : m * 2 = k := by omega
      have hval := contraction_smul m coprime23Coll1_valid
      rw [hmul] at hval
      refine ⟨hk, _, hval, fun e he => ?_⟩
      rw [he]; funext j; dsimp only; simp [coprime23Coll1]
  · intro k; constructor
    · rintro ⟨hk, f, hf, hc⟩; exact ⟨hk, hnec3 hf (hc _ rfl)⟩
    · rintro ⟨hk, ⟨m, hm⟩⟩
      have hmul : m * 3 = k := by omega
      have hval := contraction_smul m coprime23Coll2_valid
      rw [hmul] at hval
      refine ⟨hk, _, hval, fun e he => ?_⟩
      rw [he]; funext j; dsimp only; simp [coprime23Coll2]
  · intro k; constructor
    · rintro ⟨hk, f, hf, hc⟩
      have h2 := hnec2 hf (hc _ (Or.inl rfl))
      have h3 := hnec3 hf (hc _ (Or.inr rfl))
      exact ⟨hk, by omega⟩
    · rintro ⟨hk, ⟨m, hm⟩⟩
      have hmul : m * 6 = k := by omega
      have hval := contraction_smul m coprime23CollBoth_valid
      rw [hmul] at hval
      refine ⟨hk, _, hval, fun e he => ?_⟩
      rcases he with rfl | rfl <;> (funext j; dsimp only; simp [coprime23CollBoth])

/-- **Strict Inclusion Witness (`CollapseSpec({e₁, e₂}) ⊊ CollapseSpec(e₁) ∩ CollapseSpec(e₂)`):** -/
theorem collapseSpec_joint_strict_subset_witness :
    let S : PinnedSystem (Fin 3) 1 :=
      { beta := fun _ => 1
        isPin := fun v => v = 0 ∨ v = 2
        pinVal := fun v _ => if v = 2 then 1 else 0
        pinVal_le := fun v _ _ => by fin_cases v <;> decide
        edgeCap := fun u v => if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then some 1 else none }
    (∀ k ≥ 1, k ∈ CollapseSpec S {(0, 1)}) ∧
    (∀ k ≥ 1, k ∈ CollapseSpec S {(1, 2)}) ∧
    (∀ k ≥ 1, k ∉ CollapseSpec S {(0, 1), (1, 2)}) := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    refine ⟨hk, fun v _ => if v = 2 then (k : ℤ) else 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v j; fin_cases v <;> fin_cases j <;> simp [S]
    · intro v hv j; rcases hv with rfl | rfl <;> simp [S]
    · intro u v c hc; fin_cases u <;> fin_cases v <;> simp [S] at hc
      all_goals subst hc; simp [abs_of_nonneg]
    · intro e he; rw [he]; funext j; rfl
  · intro k hk
    refine ⟨hk, fun v _ => if v = 0 then 0 else (k : ℤ), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro v j; fin_cases v <;> fin_cases j <;> simp [S]
    · intro v hv j; rcases hv with rfl | rfl <;> simp [S]
    · intro u v c hc; fin_cases u <;> fin_cases v <;> simp [S] at hc
      all_goals subst hc; simp [abs_of_nonneg]
    · intro e he; rw [he]; funext j; rfl
  · intro k hk ⟨_, f, hf, hc⟩
    have h01 : f 0 = f 1 := hc (0, 1) (Or.inl rfl)
    have h12 : f 1 = f 2 := hc (1, 2) (Or.inr rfl)
    have hp0 : f 0 0 = 0 := by simpa [S] using hf.2.1 0 (Or.inl rfl) 0
    have hp2 : f 2 0 = (k : ℤ) := by simpa [S] using hf.2.1 2 (Or.inr rfl) 0
    have h02 : f 0 0 = f 2 0 := by rw [congrFun h01 0, congrFun h12 0]
    omega

end CollapseSpecGeneral

/-! ## Section 2: Supplement A Infinite Theorem on `HEIvectors.txt` Line 14 Edge `(3, 11)` -/

section N6Line14InfiniteSpectrum

/-- Additive closure of `IsN6Line14Contraction`. -/
lemma isN6Line14Contraction_add {s₁ s₂ : ℕ} {f₁ f₂ : Fin 128 → Fin 9 → ℤ}
    (h1 : IsN6Line14Contraction s₁ f₁) (h2 : IsN6Line14Contraction s₂ f₂) :
    IsN6Line14Contraction (s₁ + s₂) (fun w j => f₁ w j + f₂ w j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w j
    have a := h1.1 w j; have b := h2.1 w j
    push_cast; constructor <;> omega
  · intro p j
    dsimp only
    rw [h1.2.1 p j, h2.2.1 p j]
    push_cast; ring
  · intro w b
    have e1 := h1.2.2 w b; have e2 := h2.2.2 w b
    have hsum : ∑ j : Fin 9, |(f₁ w j + f₂ w j) - (f₁ (xorBit7 w b) j + f₂ (xorBit7 w b) j)| ≤
        (∑ j : Fin 9, |f₁ w j - f₁ (xorBit7 w b) j|) + (∑ j : Fin 9, |f₂ w j - f₂ (xorBit7 w b) j|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := abs_add_le (f₁ w j - f₁ (xorBit7 w b) j) (f₂ w j - f₂ (xorBit7 w b) j)
      have heq : (f₁ w j + f₂ w j) - (f₁ (xorBit7 w b) j + f₂ (xorBit7 w b) j) =
          (f₁ w j - f₁ (xorBit7 w b) j) + (f₂ w j - f₂ (xorBit7 w b) j) := by ring
      rw [heq]; exact this
    push_cast; linarith

/-- Scalar multiplication closure of `IsN6Line14Contraction` by any `m : ℕ`. -/
lemma isN6Line14Contraction_smul (m : ℕ) {s : ℕ} {f : Fin 128 → Fin 9 → ℤ}
    (hf : IsN6Line14Contraction s f) :
    IsN6Line14Contraction (m * s) (fun w j => (m : ℤ) * f w j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w j
    have a := hf.1 w j
    push_cast
    exact ⟨mul_nonneg (Nat.cast_nonneg m) a.1, mul_le_mul_of_nonneg_left a.2 (Nat.cast_nonneg m)⟩
  · intro p j
    dsimp only
    rw [hf.2.1 p j]
    push_cast; ring
  · intro w b
    have he := hf.2.2 w b
    have hfac : ∑ j : Fin 9, |(m : ℤ) * f w j - (m : ℤ) * f (xorBit7 w b) j| =
        (m : ℤ) * ∑ j : Fin 9, |f w j - f (xorBit7 w b) j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    rw [hfac]
    push_cast
    exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)

/-- **Four-Pin Overlap Lower Bound for ALL Odd Scales `k` on `HEIvectors.txt` Line 14 Edge `(3, 11)`:** -/
theorem n6_line14_odd_no_collapse (k : ℕ) (hodd : k % 2 = 1)
    (f : Fin 128 → Fin 9 → ℤ) (hf : IsN6Line14Contraction k f) :
    f ⟨3, by decide⟩ ≠ f ⟨11, by decide⟩ := by
  intro heq
  have hO3 : ∑ j : Fin 9, |f ⟨0, by decide⟩ j - f ⟨3, by decide⟩ j| ≤ 2 * (k : ℤ) := by
    have s1 := l1_step_bound hf ⟨0, by decide⟩ ⟨0, by decide⟩
    have s2 := l1_step_bound hf ⟨1, by decide⟩ ⟨1, by decide⟩
    have t1 := l1_tri9 (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) (f ⟨3, by decide⟩)
    have h01 : xorBit7 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
    have h13 : xorBit7 ⟨1, by decide⟩ ⟨1, by decide⟩ = ⟨3, by decide⟩ := by decide
    rw [h01] at s1; rw [h13] at s2; linarith
  have hB3 : ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨103, by decide⟩ j| ≤ 3 * (k : ℤ) := by
    have s1 := l1_step_bound hf ⟨3, by decide⟩ ⟨2, by decide⟩
    have s2 := l1_step_bound hf ⟨7, by decide⟩ ⟨5, by decide⟩
    have s3 := l1_step_bound hf ⟨39, by decide⟩ ⟨6, by decide⟩
    have h37 : xorBit7 ⟨3, by decide⟩ ⟨2, by decide⟩ = ⟨7, by decide⟩ := by decide
    have h739 : xorBit7 ⟨7, by decide⟩ ⟨5, by decide⟩ = ⟨39, by decide⟩ := by decide
    have h39103 : xorBit7 ⟨39, by decide⟩ ⟨6, by decide⟩ = ⟨103, by decide⟩ := by decide
    rw [h37] at s1; rw [h739] at s2; rw [h39103] at s3
    have t1 := l1_tri9 (f ⟨3, by decide⟩) (f ⟨7, by decide⟩) (f ⟨39, by decide⟩)
    have t2 := l1_tri9 (f ⟨3, by decide⟩) (f ⟨39, by decide⟩) (f ⟨103, by decide⟩)
    linarith
  have hA11 : ∑ j : Fin 9, |f ⟨11, by decide⟩ j - f ⟨30, by decide⟩ j| ≤ 3 * (k : ℤ) := by
    have s1 := l1_step_bound hf ⟨11, by decide⟩ ⟨0, by decide⟩
    have s2 := l1_step_bound hf ⟨10, by decide⟩ ⟨2, by decide⟩
    have s3 := l1_step_bound hf ⟨14, by decide⟩ ⟨4, by decide⟩
    have h1 : xorBit7 ⟨11, by decide⟩ ⟨0, by decide⟩ = ⟨10, by decide⟩ := by decide
    have h2 : xorBit7 ⟨10, by decide⟩ ⟨2, by decide⟩ = ⟨14, by decide⟩ := by decide
    have h3 : xorBit7 ⟨14, by decide⟩ ⟨4, by decide⟩ = ⟨30, by decide⟩ := by decide
    rw [h1] at s1; rw [h2] at s2; rw [h3] at s3
    have t1 := l1_tri9 (f ⟨11, by decide⟩) (f ⟨10, by decide⟩) (f ⟨14, by decide⟩)
    have t2 := l1_tri9 (f ⟨11, by decide⟩) (f ⟨14, by decide⟩) (f ⟨30, by decide⟩)
    linarith
  have hC11 : ∑ j : Fin 9, |f ⟨11, by decide⟩ j - f ⟨73, by decide⟩ j| ≤ 2 * (k : ℤ) := by
    have s1 := l1_step_bound hf ⟨11, by decide⟩ ⟨1, by decide⟩
    have s2 := l1_step_bound hf ⟨9, by decide⟩ ⟨6, by decide⟩
    have h1 : xorBit7 ⟨11, by decide⟩ ⟨1, by decide⟩ = ⟨9, by decide⟩ := by decide
    have h2 : xorBit7 ⟨9, by decide⟩ ⟨6, by decide⟩ = ⟨73, by decide⟩ := by decide
    rw [h1] at s1; rw [h2] at s2
    have t1 := l1_tri9 (f ⟨11, by decide⟩) (f ⟨9, by decide⟩) (f ⟨73, by decide⟩)
    linarith
  have hpO : ∀ j : Fin 9, f ⟨0, by decide⟩ j = (k : ℤ) * bitInt (n6PinRHS 0) j.1 := hf.2.1 0
  have hpA : ∀ j : Fin 9, f ⟨30, by decide⟩ j = (k : ℤ) * bitInt (n6PinRHS 1) j.1 := hf.2.1 1
  have hpB : ∀ j : Fin 9, f ⟨103, by decide⟩ j = (k : ℤ) * bitInt (n6PinRHS 2) j.1 := hf.2.1 2
  have hpC : ∀ j : Fin 9, f ⟨73, by decide⟩ j = (k : ℤ) * bitInt (n6PinRHS 3) j.1 := hf.2.1 3
  rw [← heq] at hA11 hC11
  set y : Fin 9 → ℤ := f ⟨3, by decide⟩
  have hb := fun j : Fin 9 => hf.1 ⟨3, by decide⟩ j
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  have hb3 := hb 3; have hb4 := hb 4; have hb5 := hb 5
  have hb6 := hb 6; have hb7 := hb 7; have hb8 := hb 8
  -- Concrete 9-coordinate evaluation using Fin.sum_univ_succ
  have hO3' : |0 - y 0| + |0 - y 1| + |0 - y 2| + |0 - y 3| + |0 - y 4| + |0 - y 5| +
      |0 - y 6| + |0 - y 7| + |0 - y 8| ≤ 2 * (k : ℤ) := by
    have hsum : ∑ j : Fin 9, |f ⟨0, by decide⟩ j - y j| =
        |0 - y 0| + |0 - y 1| + |0 - y 2| + |0 - y 3| + |0 - y 4| + |0 - y 5| +
        |0 - y 6| + |0 - y 7| + |0 - y 8| := by
      simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        hpO, n6PinRHS, bitInt]
      norm_num; ring
    linarith
  have hB3' : |y 0| + |y 1 - k| + |y 2| + |y 3| + |y 4 - k| + |y 5| +
      |y 6 - k| + |y 7 - k| + |y 8 - k| ≤ 3 * (k : ℤ) := by
    have hsum : ∑ j : Fin 9, |y j - f ⟨103, by decide⟩ j| =
        |y 0| + |y 1 - k| + |y 2| + |y 3| + |y 4 - k| + |y 5| +
        |y 6 - k| + |y 7 - k| + |y 8 - k| := by
      simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        hpB, n6PinRHS, bitInt]
      norm_num; ring
    linarith
  have hA11' : |y 0 - k| + |y 1| + |y 2| + |y 3 - k| + |y 4| + |y 5| +
      |y 6| + |y 7 - k| + |y 8 - k| ≤ 3 * (k : ℤ) := by
    have hsum : ∑ j : Fin 9, |y j - f ⟨30, by decide⟩ j| =
        |y 0 - k| + |y 1| + |y 2| + |y 3 - k| + |y 4| + |y 5| +
        |y 6| + |y 7 - k| + |y 8 - k| := by
      simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        hpA, n6PinRHS, bitInt]
      norm_num; ring
    linarith
  have hC11' : |y 0| + |y 1| + |y 2 - k| + |y 3| + |y 4| + |y 5| +
      |y 6 - k| + |y 7| + |y 8 - k| ≤ 2 * (k : ℤ) := by
    have hsum : ∑ j : Fin 9, |y j - f ⟨73, by decide⟩ j| =
        |y 0| + |y 1| + |y 2 - k| + |y 3| + |y 4| + |y 5| +
        |y 6 - k| + |y 7| + |y 8 - k| := by
      simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        hpC, n6PinRHS, bitInt]
      norm_num; ring
    linarith
  simp only [zero_sub, abs_neg] at hO3'
  rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
      abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1, abs_of_nonneg hb7.1,
      abs_of_nonneg hb8.1] at hO3'
  rw [abs_of_nonneg hb0.1, abs_of_nonpos (sub_nonpos.mpr hb1.2), abs_of_nonneg hb2.1, abs_of_nonneg hb3.1,
      abs_of_nonpos (sub_nonpos.mpr hb4.2), abs_of_nonneg hb5.1, abs_of_nonpos (sub_nonpos.mpr hb6.2),
      abs_of_nonpos (sub_nonpos.mpr hb7.2), abs_of_nonpos (sub_nonpos.mpr hb8.2)] at hB3'
  rw [abs_of_nonpos (sub_nonpos.mpr hb0.2), abs_of_nonneg hb1.1, abs_of_nonneg hb2.1, abs_of_nonpos (sub_nonpos.mpr hb3.2),
      abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonneg hb6.1,
      abs_of_nonpos (sub_nonpos.mpr hb7.2), abs_of_nonpos (sub_nonpos.mpr hb8.2)] at hA11'
  rw [abs_of_nonneg hb0.1, abs_of_nonneg hb1.1, abs_of_nonpos (sub_nonpos.mpr hb2.2), abs_of_nonneg hb3.1,
      abs_of_nonneg hb4.1, abs_of_nonneg hb5.1, abs_of_nonpos (sub_nonpos.mpr hb6.2),
      abs_of_nonneg hb7.1, abs_of_nonpos (sub_nonpos.mpr hb8.2)] at hC11'
  omega

/-- **SUPPLEMENT A INFINITE THEOREM (`δ_{(3,11)}(k) = k % 2` for ALL `k ≥ 1` on `HEIvectors.txt` Line 14):** -/
theorem n6_line14_delta_e_eq_mod_two (k : ℕ) (_hk : 1 ≤ k) :
    (∀ f, IsN6Line14Contraction k f → ((k % 2 : ℕ) : ℤ) ≤ ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j|) ∧
    (∃ f, IsN6Line14Contraction k f ∧ ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| = ((k % 2 : ℕ) : ℤ)) := by
  constructor
  · intro f hf
    have hnn : 0 ≤ ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    by_cases hmod : k % 2 = 0
    · rw [hmod]; simpa using hnn
    · have hodd : k % 2 = 1 := by omega
      rw [hodd]
      by_contra hlt
      have h0 : ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| = 0 := by omega
      apply n6_line14_odd_no_collapse k hodd f hf
      funext j
      have hle : |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| ≤ 0 := by
        have := Finset.single_le_sum (f := fun i : Fin 9 => |f ⟨3, by decide⟩ i - f ⟨11, by decide⟩ i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · let f : Fin 128 → Fin 9 → ℤ := fun w j =>
      ((k / 2 : ℕ) : ℤ) * n6F2 w j + ((k % 2 : ℕ) : ℤ) * n6F1 w j
    have hf_valid : IsN6Line14Contraction k f := by
      have hdiv : (k / 2) * 2 + (k % 2) * 1 = k := by omega
      have hsum := isN6Line14Contraction_add
        (isN6Line14Contraction_smul (k / 2) checkN6F2_sound)
        (isN6Line14Contraction_smul (k % 2) checkN6F1_sound)
      rw [hdiv] at hsum
      exact hsum
    have hF2_eq : ∀ j : Fin 9, n6F2 ⟨3, by decide⟩ j = n6F2 ⟨11, by decide⟩ j := by
      intro j; fin_cases j <;> decide
    have hF1_dist : ∑ j : Fin 9, |n6F1 ⟨3, by decide⟩ j - n6F1 ⟨11, by decide⟩ j| = 1 := by decide
    refine ⟨f, hf_valid, ?_⟩
    have hcalc : ∑ j : Fin 9, |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| =
        ((k % 2 : ℕ) : ℤ) * ∑ j : Fin 9, |n6F1 ⟨3, by decide⟩ j - n6F1 ⟨11, by decide⟩ j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      rw [hF2_eq j]
      have hsub : ((k / 2 : ℕ) : ℤ) * n6F2 ⟨11, by decide⟩ j + ((k % 2 : ℕ) : ℤ) * n6F1 ⟨3, by decide⟩ j -
          (((k / 2 : ℕ) : ℤ) * n6F2 ⟨11, by decide⟩ j + ((k % 2 : ℕ) : ℤ) * n6F1 ⟨11, by decide⟩ j) =
          ((k % 2 : ℕ) : ℤ) * (n6F1 ⟨3, by decide⟩ j - n6F1 ⟨11, by decide⟩ j) := by ring
      rw [hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hcalc, hF1_dist, mul_one]

/-- **Corollary (`CollapseSpec(3, 11) = 2ℕ+` on `HEIvectors.txt` Line 14):** -/
theorem n6_line14_collapseSpec_eq_even (k : ℕ) (hk : 1 ≤ k) :
    (∃ f, IsN6Line14Contraction k f ∧ f ⟨3, by decide⟩ = f ⟨11, by decide⟩) ↔ 2 ∣ k := by
  constructor
  · rintro ⟨f, hf, heq⟩
    by_contra hndvd
    exact n6_line14_odd_no_collapse k (by omega) f hf heq
  · intro hdvd
    have hmod : k % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    obtain ⟨f, hf, hdist⟩ := (n6_line14_delta_e_eq_mod_two k hk).2
    rw [hmod] at hdist
    refine ⟨f, hf, ?_⟩
    funext j
    have hle : |f ⟨3, by decide⟩ j - f ⟨11, by decide⟩ j| ≤ 0 := by
      have := Finset.single_le_sum (f := fun i : Fin 9 => |f ⟨3, by decide⟩ i - f ⟨11, by decide⟩ i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have hz : ∑ i : Fin 9, |f ⟨3, by decide⟩ i - f ⟨11, by decide⟩ i| = 0 := by simpa using hdist
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

end N6Line14InfiniteSpectrum

/-! ## Section 3: Pin-Quota Criterion, Weighted Aggregate Bound & General Unary Threshold Expansion -/

section PinQuotaAndThreshold

/-- Necessary integer quota `b(t, |P|, r) = ⌈(t + |P| - r) / 2⌉₊` for binary vectors. -/
def pinQuota (t pCard r : ℕ) : ℕ :=
  if t + pCard ≤ r then 0 else (t + pCard - r + 1) / 2

/-- **Binary Pin-Quota Necessary Inequality (Section 9.2):** -/
theorem pin_quota_binary_bound {R : ℕ} (Y P : Finset (Fin R)) (r : ℕ)
    (hdist : (Y \ P).card + (P \ Y).card ≤ r) :
    pinQuota Y.card P.card r ≤ (Y ∩ P).card := by
  have hY : (Y \ P).card + (Y ∩ P).card = Y.card := Finset.card_sdiff_add_card_inter Y P
  have hP : (P \ Y).card + (P ∩ Y).card = P.card := Finset.card_sdiff_add_card_inter P Y
  rw [Finset.inter_comm] at hP
  unfold pinQuota
  split_ifs with h
  · exact Nat.zero_le _
  · omega

/-- **Weighted Aggregate Pin-Quota Soundness Theorem (Section 9.2):** -/
theorem pin_quota_weighted_aggregate_sound {R : ℕ} {I : Type}
    (S : Finset I) (P : I → Finset (Fin R)) (r w : I → ℕ)
    (Y : Finset (Fin R))
    (hY : ∀ i ∈ S, (Y \ P i).card + (P i \ Y).card ≤ r i) :
    ∑ i ∈ S, w i * pinQuota Y.card (P i).card (r i) ≤
      ∑ j ∈ Y, ∑ i ∈ S, (if j ∈ P i then w i else 0) := by
  have h1 : ∑ i ∈ S, w i * pinQuota Y.card (P i).card (r i) ≤
      ∑ i ∈ S, w i * (Y ∩ P i).card := by
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left (w i) (pin_quota_binary_bound Y (P i) (r i) (hY i hi))
  have h2 : ∑ i ∈ S, w i * (Y ∩ P i).card =
      ∑ j ∈ Y, ∑ i ∈ S, (if j ∈ P i then w i else 0) := by
    calc ∑ i ∈ S, w i * (Y ∩ P i).card
        = ∑ i ∈ S, ∑ j ∈ Y, (if j ∈ P i then w i else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          have hfilt : Y.filter (fun j => j ∈ P i) = Y ∩ P i := by
            ext j; simp [Finset.mem_inter]
          rw [hfilt, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ j ∈ Y, ∑ i ∈ S, (if j ∈ P i then w i else 0) := Finset.sum_comm
  omega

/-- Unary prefix encoding `prefixSet β y := {a : Fin β | a.1 < y}`. -/
def prefixSet (β y : ℕ) : Finset (Fin β) :=
  Finset.univ.filter fun a => a.1 < y

lemma card_prefixSet {β y : ℕ} (hy : y ≤ β) : (prefixSet β y).card = y := by
  have hbij : (prefixSet β y).card = (Finset.range y).card := by
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha; simp [prefixSet] at ha ⊢; exact ha
    · intro a1 _ a2 _ h; exact Fin.ext h
    · intro n hn
      simp at hn
      exact ⟨⟨n, by omega⟩, by simp [prefixSet, hn], rfl⟩
  rw [hbij, Finset.card_range]

/-- **General Lossless Unary Threshold Expansion Theorem (Sound & Exact EVEN for Interior Pins!):** -/
theorem unary_threshold_expansion_sound_general (β y p : ℕ) (hy : y ≤ β) (hp : p ≤ β) :
    ((prefixSet β y \ prefixSet β p).card + (prefixSet β p \ prefixSet β y).card : ℤ) = |(y : ℤ) - (p : ℤ)| ∧
    ∀ Z : Finset (Fin β), Z.card = y →
      |(y : ℤ) - (p : ℤ)| ≤ ((Z \ prefixSet β p).card + (prefixSet β p \ Z).card : ℤ) := by
  have hcp := card_prefixSet hp
  have hcy := card_prefixSet hy
  constructor
  · by_cases hle : y ≤ p
    · have hsub : prefixSet β y ⊆ prefixSet β p := by
        intro a ha; simp [prefixSet] at ha ⊢; omega
      have h1 : (prefixSet β y \ prefixSet β p).card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact hsub
      have h2 : (prefixSet β p \ prefixSet β y).card = p - y := by
        rw [Finset.card_sdiff_of_subset hsub, hcp, hcy]
      rw [h1, h2]
      simp only [Nat.cast_zero, zero_add]
      rw [abs_of_nonpos (by omega)]
      omega
    · have hsub : prefixSet β p ⊆ prefixSet β y := by
        intro a ha; simp [prefixSet] at ha ⊢; omega
      have h1 : (prefixSet β p \ prefixSet β y).card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact hsub
      have h2 : (prefixSet β y \ prefixSet β p).card = y - p := by
        rw [Finset.card_sdiff_of_subset hsub, hcy, hcp]
      rw [h1, h2]
      simp only [Nat.cast_zero, add_zero]
      rw [abs_of_nonneg (by omega)]
      omega
  · intro Z hZ
    have h1 := Finset.card_sdiff_add_card_inter Z (prefixSet β p)
    have h2 := Finset.card_sdiff_add_card_inter (prefixSet β p) Z
    rw [Finset.inter_comm] at h2
    rw [hZ] at h1
    rw [hcp] at h2
    have hle1 : (y : ℤ) - (p : ℤ) ≤ ((Z \ prefixSet β p).card + (prefixSet β p \ Z).card : ℤ) := by omega
    have hle2 : (p : ℤ) - (y : ℤ) ≤ ((Z \ prefixSet β p).card + (prefixSet β p \ Z).card : ℤ) := by omega
    exact abs_le.mpr ⟨by omega, hle1⟩

end PinQuotaAndThreshold

/-! ## Section 4: Gamma's `Q_R` Family, `Q_4` Rank-1 Survival Witness & `CMP-12` (`Q_3 × C_m`) -/

section QRAndCMP12

/-- **`Q_R` Spectrum Theorem (`R ≥ 3`):** `Spec(Q_R) = {k ≥ 2} = ⟨2, 3⟩` for ALL `R ≥ 3`. -/
theorem qr_spectrum_eq_ge_two (R : ℕ) (hR : 3 ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    (∃ y : Fin R → ℤ, (∀ j, 0 ≤ y j ∧ y j ≤ (k : ℤ)) ∧
      ∀ p : Fin R → Bool, ∑ j : Fin R, |y j - (if p j then (k : ℤ) else 0)| ≤ (k : ℤ) * ((R : ℤ) - 1)) ↔
    2 ≤ k := by
  constructor
  · rintro ⟨y, hbox, hpin⟩
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    let p : Fin R → Bool := fun j => decide (y j = 0)
    have hbad := hpin p
    have hterm : ∀ j : Fin R, |y j - (if p j then (1 : ℤ) else 0)| = 1 := by
      intro j
      have hb := hbox j
      dsimp [p]
      by_cases h0 : y j = 0
      · simp [h0]
      · have h1 : y j = 1 := by omega
        simp [h1]
    have hsum : ∑ j : Fin R, |y j - (if p j then (1 : ℤ) else 0)| = (R : ℤ) := by
      simp [hterm]
    norm_num at hbad
    rw [hsum] at hbad
    omega
  · intro hk2
    have hdiv_le : k / 2 ≤ k := Nat.div_le_self k 2
    refine ⟨fun _ => ((k / 2 : ℕ) : ℤ), fun _ => ⟨Nat.cast_nonneg (α := ℤ) (k / 2), Int.ofNat_le.mpr hdiv_le⟩, fun p => ?_⟩
    have hterm : ∀ j : Fin R, |((k / 2 : ℕ) : ℤ) - (if p j then (k : ℤ) else 0)| ≤ ((k - k / 2 : ℕ) : ℤ) := by
      intro j
      cases p j
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (k / 2))]
        omega
      · simp only [↓reduceIte]
        rw [abs_of_nonpos (by omega)]
        omega
    have hsum : ∑ j : Fin R, |((k / 2 : ℕ) : ℤ) - (if p j then (k : ℤ) else 0)| ≤
        (R : ℤ) * ((k - k / 2 : ℕ) : ℤ) := by
      calc ∑ j : Fin R, |((k / 2 : ℕ) : ℤ) - (if p j then (k : ℤ) else 0)|
          ≤ ∑ _j : Fin R, ((k - k / 2 : ℕ) : ℤ) := Finset.sum_le_sum fun j _ => hterm j
        _ = (R : ℤ) * ((k - k / 2 : ℕ) : ℤ) := by simp
    have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    have hmod_le : k % 2 ≤ 1 := by omega
    have hkdiv_ge : 1 ≤ k / 2 := by omega
    have hsub_cast : ((k - k / 2 : ℕ) : ℤ) = (k : ℤ) - ((k / 2 : ℕ) : ℤ) := by omega
    have hbound : (R : ℤ) * ((k - k / 2 : ℕ) : ℤ) ≤ (k : ℤ) * ((R : ℤ) - 1) := by
      rw [hsub_cast]
      have hR3 : (3 : ℤ) ≤ (R : ℤ) := by exact_mod_cast hR
      have h1 : (k : ℤ) ≤ 3 * ((k / 2 : ℕ) : ℤ) := by omega
      have h2 : 3 * ((k / 2 : ℕ) : ℤ) ≤ (R : ℤ) * ((k / 2 : ℕ) : ℤ) := by nlinarith
      nlinarith
    linarith

/-- **Exact Smallest-Failure Witness for Rank-1 Pin-Quota (`Q_4` at `t = 2`):** -/
theorem q4_pin_quota_rank1_survives :
    ∀ P : Finset (Fin 4), (pinQuota 2 P.card 3 : ℚ) ≤ ∑ _j ∈ P, (1 / 2 : ℚ) := by
  intro P
  have hcard : P.card ≤ 4 := by
    calc P.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ P)
      _ = 4 := by decide
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcase : P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 := by omega
  rcases hcase with h | h | h | h | h <;> simp [h, pinQuota] <;> norm_num

/-- **`CMP-12` Formal Theorem (`Q_3 × C_m` Unbounded Symmetry & Period Gap — Remediates `AUD-C01-05`):**
*(Explicit scope: abstract pinned weighted-box contraction family, not claimed to be a primitive HEI facet.)* -/
theorem cmp12_q3_times_cm_unbounded_symmetry_gap (m : ℕ) (hm : 2 ≤ m) :
    let IsUnres (k : ℕ) (y : Fin 3 → ℤ) (v : Fin m → ℤ) : Prop :=
      (∀ j, 0 ≤ y j ∧ y j ≤ (k : ℤ)) ∧
      (∀ p : Fin 3 → Bool, ∑ j : Fin 3, |y j - (if p j then (k : ℤ) else 0)| ≤ (k : ℤ) * 2) ∧
      (∀ i, 0 ≤ v i ∧ v i ≤ (k : ℤ)) ∧
      (∑ i : Fin m, |v i| ≤ (k : ℤ)) ∧
      (∑ i : Fin m, |v i - (k : ℤ)| ≤ (k : ℤ) * ((m : ℤ) - 1))
    let IsCmEquiv (v : Fin m → ℤ) : Prop :=
      ∀ i j : Fin m, v i = v j
    (∀ k ≥ 1, (∃ y v, IsUnres k y v) ↔ 2 ≤ k) ∧
    (∀ k ≥ 1, (∃ y v, IsUnres k y v ∧ IsCmEquiv v) ↔ m ∣ k) := by
  intro IsUnres IsCmEquiv
  constructor
  · intro k hk
    constructor
    · rintro ⟨y, _, hyb, hyp, _⟩
      exact (qr_spectrum_eq_ge_two 3 (by decide) k hk).mp ⟨y, hyb, fun p => by simpa using hyp p⟩
    · intro hk2
      obtain ⟨y, hyb, hyp⟩ := (qr_spectrum_eq_ge_two 3 (by decide) k hk).mpr hk2
      let v : Fin m → ℤ := fun i => if i.1 = 0 then (k : ℤ) else 0
      refine ⟨y, v, hyb, fun p => by simpa using hyp p, ?_, ?_, ?_⟩
      · intro i; dsimp [v]; split_ifs <;> omega
      · have h0 : ∑ i : Fin m, |v i| = (k : ℤ) := by
          have hmem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), |v i| = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            simp [v, hne]
          rw [hrest, add_zero]
          simp [v, abs_of_nonneg]
        omega
      · have h1 : ∑ i : Fin m, |v i - (k : ℤ)| = (k : ℤ) * ((m : ℤ) - 1) := by
          have hmem : (⟨0, by omega⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]
          have hzero : |v ⟨0, by omega⟩ - (k : ℤ)| = 0 := by simp [v]
          have hrest : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), |v i - (k : ℤ)| =
              ((m - 1 : ℕ) : ℤ) * (k : ℤ) := by
            have hcongr : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), |v i - (k : ℤ)| =
                ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), (k : ℤ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp [v, hne, abs_of_nonneg]
            rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hzero, zero_add, hrest]
          have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          rw [hm1]; ring
        omega
  · intro k hk
    constructor
    · rintro ⟨y, v, ⟨_, _, hvb, hv0, hv1⟩, hequiv⟩
      have h0 : Fin m := ⟨0, by omega⟩
      have hsum0 : ∑ i : Fin m, v i = (m : ℤ) * v h0 := by
        have : ∀ i : Fin m, v i = v h0 := fun i => hequiv i h0
        simp [this]
      have hle : ∑ i : Fin m, v i ≤ (k : ℤ) := by
        have hcongr : ∑ i : Fin m, |v i| = ∑ i : Fin m, v i :=
          Finset.sum_congr rfl fun i _ => abs_of_nonneg (hvb i).1
        linarith
      have hge : (k : ℤ) ≤ ∑ i : Fin m, v i := by
        have hcongr : ∑ i : Fin m, |v i - (k : ℤ)| = ∑ i : Fin m, ((k : ℤ) - v i) :=
          Finset.sum_congr rfl fun i _ => by rw [abs_of_nonpos (by have := (hvb i).2; omega)]; ring
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv1
        linarith
      have hmk : (m : ℤ) * v h0 = (k : ℤ) := by linarith
      have hv0_nn : 0 ≤ v h0 := (hvb h0).1
      refine ⟨(v h0).toNat, ?_⟩
      have hto : ((v h0).toNat : ℤ) = v h0 := Int.toNat_of_nonneg hv0_nn
      have hmulz : ((m * (v h0).toNat : ℕ) : ℤ) = (k : ℤ) := by push_cast; rw [hto]; exact hmk
      exact_mod_cast hmulz.symm
    · intro hdvd
      have hk2 : 2 ≤ k := by
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        nlinarith
      obtain ⟨y, hyb, hyp⟩ := (qr_spectrum_eq_ge_two 3 (by decide) k hk).mpr hk2
      let v : Fin m → ℤ := fun _ => ((k / m : ℕ) : ℤ)
      have hmul : m * (k / m) = k := Nat.mul_div_cancel' hdvd
      have hkm_le : k / m ≤ k := Nat.div_le_self k m
      refine ⟨y, v, ⟨hyb, fun p => by simpa using hyp p, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
      · intro _; dsimp [v]; exact ⟨Nat.cast_nonneg (α := ℤ) (k / m), Int.ofNat_le.mpr hkm_le⟩
      · have hsum_v : ∑ _i : Fin m, |((k / m : ℕ) : ℤ)| = (k : ℤ) := by
          simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (k / m)), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact_mod_cast hmul
        simpa [v] using hsum_v.le
      · have hkm_leZ : ((k / m : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hkm_le
        have hsum_v2 : ∑ _i : Fin m, |((k / m : ℕ) : ℤ) - (k : ℤ)| = (k : ℤ) * ((m : ℤ) - 1) := by
          have habs : |((k / m : ℕ) : ℤ) - (k : ℤ)| = (k : ℤ) - ((k / m : ℕ) : ℤ) := by
            rw [abs_of_nonpos (by omega)]; ring
          simp only [habs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmz : (m : ℤ) * ((k / m : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast hmul
          linarith
        simpa [v] using hsum_v2.le

end QRAndCMP12

/-! ## Section 5: Delta's Hadamard `D_3` Isometry & 17-Vertex Parity-Matched Obstruction
(Independently Verified by Specialist Gamma; Delta Recused) -/

section DeltaHadamardD3

/-- **Exact Hadamard / Octahedral `ℓ₁(ℤ³) ≅ ℓ_∞(ℤ⁴)` Isometry (Delta Round 1):** -/
theorem hadamard_d3_l1_eq_linf (x₁ x₂ x₃ : ℤ) :
    |x₁| + |x₂| + |x₃| =
      max (max |x₁ + x₂ + x₃| |x₁ + x₂ - x₃|) (max |x₁ - x₂ + x₃| |-x₁ + x₂ + x₃|) := by
  have hle : |x₁| + |x₂| + |x₃| ≤
      max (max |x₁ + x₂ + x₃| |x₁ + x₂ - x₃|) (max |x₁ - x₂ + x₃| |-x₁ + x₂ + x₃|) := by
    rcases le_total 0 x₁ with h1 | h1 <;> rcases le_total 0 x₂ with h2 | h2 <;> rcases le_total 0 x₃ with h3 | h3
    · have : |x₁| + |x₂| + |x₃| = |x₁ + x₂ + x₃| := by
        rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg (by omega)]
      rw [this]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have : |x₁| + |x₂| + |x₃| = |x₁ + x₂ - x₃| := by
        rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonpos h3, abs_of_nonneg (by omega)]; ring
      rw [this]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · have : |x₁| + |x₂| + |x₃| = |x₁ - x₂ + x₃| := by
        rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg h3, abs_of_nonneg (by omega)]; ring
      rw [this]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have : |x₁| + |x₂| + |x₃| = |-x₁ + x₂ + x₃| := by
        rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonpos h3, abs_of_nonpos (by omega)]; ring
      rw [this]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · have : |x₁| + |x₂| + |x₃| = |-x₁ + x₂ + x₃| := by
        rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg (by omega)]
      rw [this]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · have : |x₁| + |x₂| + |x₃| = |x₁ - x₂ + x₃| := by
        rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonpos h3, abs_of_nonpos (by omega)]; ring
      rw [this]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have : |x₁| + |x₂| + |x₃| = |x₁ + x₂ - x₃| := by
        rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonneg h3, abs_of_nonpos (by omega)]; ring
      rw [this]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · have : |x₁| + |x₂| + |x₃| = |x₁ + x₂ + x₃| := by
        rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos h3, abs_of_nonpos (by omega)]; ring
      rw [this]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hge : max (max |x₁ + x₂ + x₃| |x₁ + x₂ - x₃|) (max |x₁ - x₂ + x₃| |-x₁ + x₂ + x₃|) ≤
      |x₁| + |x₂| + |x₃| := by
    have a1 := le_abs_self x₁; have a1' := neg_le_abs x₁
    have a2 := le_abs_self x₂; have a2' := neg_le_abs x₂
    have a3 := le_abs_self x₃; have a3' := neg_le_abs x₃
    refine max_le (max_le (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩))
                  (max_le (abs_le.mpr ⟨by omega, by omega⟩) (abs_le.mpr ⟨by omega, by omega⟩))
  exact le_antisymm hle hge

/-- Helper: extract tight coordinate identities from 4 unit-distance bounds on `[0, 3]³`. -/
lemma abs_sum_three_le_one {a b c : ℤ} (h : |a| + |b| + |c| ≤ 1) (ha : |a| = 1) : b = 0 ∧ c = 0 := by
  have hb := abs_nonneg b; have hc := abs_nonneg c
  have hb0 : |b| = 0 := by omega
  have hc0 : |c| = 0 := by omega
  exact ⟨abs_eq_zero.mp hb0, abs_eq_zero.mp hc0⟩

/-- Helper: from `|1 - y| + |y - 2| ≥ 1`, `|x - 2| + |1 - x| ≥ 1`, and
`|1 - y| + |a - b| + |x - 2| ≤ 1` and `|y - 2| + |b - a| + |1 - x| ≤ 1`, conclude `a = b`. -/
lemma d3_pair_eq {a b x y : ℤ}
    (h1 : |1 - y| + |a - b| + |x - 2| ≤ 1)
    (h2 : |y - 2| + |b - a| + |1 - x| ≤ 1) : a = b := by
  have hy : 1 ≤ |1 - y| + |y - 2| := by
    have := abs_add_le (1 - y) (y - 2)
    have heq : (1 - y) + (y - 2) = -1 := by ring
    rw [heq] at this; norm_num at this; linarith
  have hx : 1 ≤ |x - 2| + |1 - x| := by
    have := abs_add_le (x - 2) (1 - x)
    have heq : (x - 2) + (1 - x) = -1 := by ring
    rw [heq] at this; norm_num at this; linarith
  have hab : |a - b| = |b - a| := abs_sub_comm a b
  have h0 : |a - b| ≤ 0 := by linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))

/-- **Delta's 17-Vertex Parity-Matched Abstract `D_3` Coupled-Parity Obstruction (Verified by Gamma):** -/
theorem delta_17v_d3_locally_sat_globally_kmin2 :
    let Box (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      0 ≤ v.1 ∧ v.1 ≤ 3 * k ∧ 0 ≤ v.2.1 ∧ v.2.1 ≤ 3 * k ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ 3 * k
    let L1 (a b : ℤ × ℤ × ℤ) : ℤ := |a.1 - b.1| + |a.2.1 - b.2.1| + |a.2.2 - b.2.2|
    let PinX (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      Box k v ∧ L1 v (0, 0, 0) ≤ 5 * k ∧ L1 v (3*k, 3*k, 3*k) ≤ 4 * k ∧
      L1 v (3*k, 0, 0) ≤ 4 * k ∧ L1 v (0, 3*k, 3*k) ≤ 5 * k
    let PinY (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      Box k v ∧ L1 v (0, 0, 0) ≤ 5 * k ∧ L1 v (3*k, 3*k, 3*k) ≤ 4 * k ∧
      L1 v (0, 0, 3*k) ≤ 4 * k ∧ L1 v (3*k, 3*k, 0) ≤ 5 * k
    let PinZ (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      Box k v ∧ L1 v (0, 0, 0) ≤ 5 * k ∧ L1 v (3*k, 3*k, 3*k) ≤ 4 * k ∧
      L1 v (0, 3*k, 0) ≤ 4 * k ∧ L1 v (3*k, 0, 3*k) ≤ 5 * k
    let PinB (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      Box k v ∧ L1 v (0, 0, 0) ≤ 4 * k ∧ L1 v (3*k, 3*k, 3*k) ≤ 5 * k ∧
      L1 v (0, 3*k, 3*k) ≤ 4 * k ∧ L1 v (3*k, 0, 0) ≤ 5 * k
    let PinBp (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      Box k v ∧ L1 v (0, 0, 0) ≤ 4 * k ∧ L1 v (3*k, 3*k, 3*k) ≤ 5 * k ∧
      L1 v (3*k, 3*k, 0) ≤ 4 * k ∧ L1 v (0, 0, 3*k) ≤ 5 * k
    let PinCp (k : ℤ) (v : ℤ × ℤ × ℤ) : Prop :=
      Box k v ∧ L1 v (0, 0, 0) ≤ 4 * k ∧ L1 v (3*k, 3*k, 3*k) ≤ 5 * k ∧
      L1 v (3*k, 0, 3*k) ≤ 4 * k ∧ L1 v (0, 3*k, 0) ≤ 5 * k
    ((∃ v, PinX 1 v) ∧ (∃ v, PinY 1 v) ∧ (∃ v, PinZ 1 v) ∧
     (∃ v, PinB 1 v) ∧ (∃ v, PinBp 1 v) ∧ (∃ v, PinCp 1 v)) ∧
    (¬ ∃ X Y Z B Bp C Cp D Dp : ℤ × ℤ × ℤ,
      PinX 1 X ∧ PinY 1 Y ∧ PinZ 1 Z ∧
      PinB 1 B ∧ PinBp 1 Bp ∧ PinBp 1 C ∧ PinCp 1 Cp ∧ PinCp 1 D ∧ PinB 1 Dp ∧
      L1 B X ≤ 1 ∧ L1 B Y ≤ 1 ∧ L1 Bp X ≤ 1 ∧ L1 Bp Y ≤ 1 ∧
      L1 C Y ≤ 1 ∧ L1 C Z ≤ 1 ∧ L1 Cp Y ≤ 1 ∧ L1 Cp Z ≤ 1 ∧
      L1 D Z ≤ 1 ∧ L1 D X ≤ 1 ∧ L1 Dp Z ≤ 1 ∧ L1 Dp X ≤ 1) ∧
    (∃ X Y Z B Bp C Cp D Dp : ℤ × ℤ × ℤ,
      PinX 2 X ∧ PinY 2 Y ∧ PinZ 2 Z ∧
      PinB 2 B ∧ PinBp 2 Bp ∧ PinBp 2 C ∧ PinCp 2 Cp ∧ PinCp 2 D ∧ PinB 2 Dp ∧
      L1 B X ≤ 2 ∧ L1 B Y ≤ 2 ∧ L1 Bp X ≤ 2 ∧ L1 Bp Y ≤ 2 ∧
      L1 C Y ≤ 2 ∧ L1 C Z ≤ 2 ∧ L1 Cp Y ≤ 2 ∧ L1 Cp Z ≤ 2 ∧
      L1 D Z ≤ 2 ∧ L1 D X ≤ 2 ∧ L1 Dp Z ≤ 2 ∧ L1 Dp X ≤ 2) := by
  intro Box L1 PinX PinY PinZ PinB PinBp PinCp
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨⟨(2, 1, 2), by decide⟩, ⟨(1, 2, 2), by decide⟩, ⟨(2, 2, 1), by decide⟩,
           ⟨(1, 1, 2), by decide⟩, ⟨(2, 1, 1), by decide⟩, ⟨(1, 1, 2), by decide⟩⟩
  · rintro ⟨⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, ⟨z1, z2, z3⟩,
            ⟨b1, b2, b3⟩, ⟨bp1, bp2, bp3⟩, ⟨c1, c2, c3⟩,
            ⟨cp1, cp2, cp3⟩, ⟨d1, d2, d3⟩, ⟨dp1, dp2, dp3⟩,
            hX, hY, hZ, hB, hBp, hC, hCp, hD, hDp,
            hBX, hBY, hBpX, hBpY, hCY, hCZ, hCpY, hCpZ, hDZ, hDX, hDpZ, hDpX⟩
    dsimp only [PinX, PinY, PinZ, PinB, PinBp, PinCp, Box, L1] at *
    have hX_eq : x1 = 2 ∧ x2 + x3 = 3 := by
      rcases hX with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ x1),
        abs_of_nonneg (by omega : 0 ≤ x2), abs_of_nonneg (by omega : 0 ≤ x3),
        abs_of_nonpos (by omega : x1 - 3 ≤ 0), abs_of_nonpos (by omega : x2 - 3 ≤ 0),
        abs_of_nonpos (by omega : x3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hY_eq : y3 = 2 ∧ y1 + y2 = 3 := by
      rcases hY with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ y1),
        abs_of_nonneg (by omega : 0 ≤ y2), abs_of_nonneg (by omega : 0 ≤ y3),
        abs_of_nonpos (by omega : y1 - 3 ≤ 0), abs_of_nonpos (by omega : y2 - 3 ≤ 0),
        abs_of_nonpos (by omega : y3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hZ_eq : z2 = 2 ∧ z1 + z3 = 3 := by
      rcases hZ with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ z1),
        abs_of_nonneg (by omega : 0 ≤ z2), abs_of_nonneg (by omega : 0 ≤ z3),
        abs_of_nonpos (by omega : z1 - 3 ≤ 0), abs_of_nonpos (by omega : z2 - 3 ≤ 0),
        abs_of_nonpos (by omega : z3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hB_eq : b1 = 1 ∧ b2 + b3 = 3 := by
      rcases hB with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ b1),
        abs_of_nonneg (by omega : 0 ≤ b2), abs_of_nonneg (by omega : 0 ≤ b3),
        abs_of_nonpos (by omega : b1 - 3 ≤ 0), abs_of_nonpos (by omega : b2 - 3 ≤ 0),
        abs_of_nonpos (by omega : b3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hBp_eq : bp3 = 1 ∧ bp1 + bp2 = 3 := by
      rcases hBp with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ bp1),
        abs_of_nonneg (by omega : 0 ≤ bp2), abs_of_nonneg (by omega : 0 ≤ bp3),
        abs_of_nonpos (by omega : bp1 - 3 ≤ 0), abs_of_nonpos (by omega : bp2 - 3 ≤ 0),
        abs_of_nonpos (by omega : bp3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hC_eq : c3 = 1 ∧ c1 + c2 = 3 := by
      rcases hC with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ c1),
        abs_of_nonneg (by omega : 0 ≤ c2), abs_of_nonneg (by omega : 0 ≤ c3),
        abs_of_nonpos (by omega : c1 - 3 ≤ 0), abs_of_nonpos (by omega : c2 - 3 ≤ 0),
        abs_of_nonpos (by omega : c3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hCp_eq : cp2 = 1 ∧ cp1 + cp3 = 3 := by
      rcases hCp with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ cp1),
        abs_of_nonneg (by omega : 0 ≤ cp2), abs_of_nonneg (by omega : 0 ≤ cp3),
        abs_of_nonpos (by omega : cp1 - 3 ≤ 0), abs_of_nonpos (by omega : cp2 - 3 ≤ 0),
        abs_of_nonpos (by omega : cp3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hD_eq : d2 = 1 ∧ d1 + d3 = 3 := by
      rcases hD with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ d1),
        abs_of_nonneg (by omega : 0 ≤ d2), abs_of_nonneg (by omega : 0 ≤ d3),
        abs_of_nonpos (by omega : d1 - 3 ≤ 0), abs_of_nonpos (by omega : d2 - 3 ≤ 0),
        abs_of_nonpos (by omega : d3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    have hDp_eq : dp1 = 1 ∧ dp2 + dp3 = 3 := by
      rcases hDp with ⟨⟨_, _, _, _, _, _⟩, h1, h2, h3, h4⟩
      simp only [sub_zero, mul_one, abs_of_nonneg (by omega : 0 ≤ dp1),
        abs_of_nonneg (by omega : 0 ≤ dp2), abs_of_nonneg (by omega : 0 ≤ dp3),
        abs_of_nonpos (by omega : dp1 - 3 ≤ 0), abs_of_nonpos (by omega : dp2 - 3 ≤ 0),
        abs_of_nonpos (by omega : dp3 - 3 ≤ 0)] at h1 h2 h3 h4; omega
    -- Extract exact equalities for the 6 bridge vertices using abs_sum_three_le_one
    have hB_xy : b2 = x2 ∧ b3 = x3 := by
      have ⟨h2, h3⟩ := abs_sum_three_le_one hBX (by rw [hB_eq.1, hX_eq.1]; decide)
      exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
    have hBp_xy : bp1 = y1 ∧ bp2 = y2 := by
      have h' : |bp3 - y3| + |bp1 - y1| + |bp2 - y2| ≤ 1 := by linarith
      have ⟨h1, h2⟩ := abs_sum_three_le_one h' (by rw [hBp_eq.1, hY_eq.1]; decide)
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
    have hC_yz : c1 = y1 ∧ c2 = y2 := by
      have h' : |c3 - y3| + |c1 - y1| + |c2 - y2| ≤ 1 := by linarith
      have ⟨h1, h2⟩ := abs_sum_three_le_one h' (by rw [hC_eq.1, hY_eq.1]; decide)
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
    have hCp_yz : cp1 = z1 ∧ cp3 = z3 := by
      have h' : |cp2 - z2| + |cp1 - z1| + |cp3 - z3| ≤ 1 := by linarith
      have ⟨h1, h3⟩ := abs_sum_three_le_one h' (by rw [hCp_eq.1, hZ_eq.1]; decide)
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h3⟩
    have hD_zx : d1 = z1 ∧ d3 = z3 := by
      have h' : |d2 - z2| + |d1 - z1| + |d3 - z3| ≤ 1 := by linarith
      have ⟨h1, h3⟩ := abs_sum_three_le_one h' (by rw [hD_eq.1, hZ_eq.1]; decide)
      exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h3⟩
    have hDp_zx : dp2 = x2 ∧ dp3 = x3 := by
      have ⟨h2, h3⟩ := abs_sum_three_le_one hDpX (by rw [hDp_eq.1, hX_eq.1]; decide)
      exact ⟨sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
    -- Apply d3_pair_eq on all 3 pairs: x2 = y2, y1 = z1, z3 = x3 => 2*(x2 + x3 + z1) = 9 (ODD!)
    have hx2y2 : x2 = y2 := by
      rw [hB_eq.1, hB_xy.1, hB_xy.2, hY_eq.1] at hBY
      rw [hBp_xy.1, hBp_xy.2, hBp_eq.1, hX_eq.1] at hBpX
      exact d3_pair_eq hBY hBpX
    have hy1z1 : y1 = z1 := by
      rw [hC_yz.1, hC_yz.2, hC_eq.1, hZ_eq.1] at hCZ
      rw [hCp_yz.1, hCp_eq.1, hCp_yz.2, hY_eq.1] at hCpY
      have h1' : |1 - z3| + |y1 - z1| + |y2 - 2| ≤ 1 := by linarith
      have h2' : |z3 - 2| + |z1 - y1| + |1 - y2| ≤ 1 := by linarith
      exact d3_pair_eq h1' h2'
    have hz3x3 : z3 = x3 := by
      rw [hD_zx.1, hD_eq.1, hD_zx.2, hX_eq.1] at hDX
      rw [hDp_eq.1, hDp_zx.1, hDp_zx.2, hZ_eq.1] at hDpZ
      have h1' : |1 - x2| + |z3 - x3| + |z1 - 2| ≤ 1 := by linarith
      have h2' : |x2 - 2| + |x3 - z3| + |1 - z1| ≤ 1 := by linarith
      exact d3_pair_eq h1' h2'
    omega
  · refine ⟨(4, 3, 3), (3, 3, 4), (3, 4, 3),
            (2, 3, 3), (3, 3, 2), (3, 3, 2), (3, 2, 3), (3, 2, 3), (2, 3, 3), ?_⟩
    dsimp only [PinX, PinY, PinZ, PinB, PinBp, PinCp, Box, L1]
    norm_num

end DeltaHadamardD3

/-! ## Section 6: Round 3 Sound Monotone Closure Confluence vs Order-Sensitive Repair Counterexample -/

section CompositionOrderTheory

/-- **Sound Monotone Deflationary Closure Confluence Theorem (Round 3 Section 7):** -/
theorem monotone_deflationary_common_fixed_point_unique {α : Type*} [PartialOrder α]
    (A B : α → α)
    (_hAm : Monotone A) (_hBm : Monotone B)
    (_hAd : ∀ x, A x ≤ x) (_hBd : ∀ x, B x ≤ x)
    (x₀ f₁ f₂ : α)
    (hf1_le : f₁ ≤ x₀) (hf1_A : A f₁ = f₁) (hf1_B : B f₁ = f₁)
    (hf2_le : f₂ ≤ x₀) (hf2_A : A f₂ = f₂) (hf2_B : B f₂ = f₂)
    (hreach1 : ∀ y ≤ x₀, A y = y → B y = y → y ≤ f₁)
    (hreach2 : ∀ y ≤ x₀, A y = y → B y = y → y ≤ f₂) :
    f₁ = f₂ :=
  le_antisymm (hreach2 f₁ hf1_le hf1_A hf1_B) (hreach1 f₂ hf2_le hf2_A hf2_B)

/-- Any finite sequence of monotone deflationary steps preserves any common fixed point below `x₀`. -/
theorem monotone_deflationary_seq_preserves_lower_fp {α : Type*} [PartialOrder α]
    (A B : α → α)
    (hAm : Monotone A) (hBm : Monotone B)
    (y : α) (hyA : A y = y) (hyB : B y = y) :
    ∀ (ops : List Bool) (x : α), y ≤ x →
      y ≤ ops.foldl (fun acc b => if b then A acc else B acc) x := by
  intro ops
  induction ops with
  | nil => intro x hx; exact hx
  | cons b tl ih =>
    intro x hx
    simp only [List.foldl_cons]
    apply ih
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      calc y = B y := hyB.symm
        _ ≤ B x := hBm hx
    · simp only [↓reduceIte]
      calc y = A y := hyA.symm
        _ ≤ A x := hAm hx

/-- **Minimal Order-Sensitive Contraction-Repair Counterexample (Round 3 Section 7):** -/
def orderExCost (v1 v2 : Bool × Bool) : ℕ :=
  let l1 (a b : Bool × Bool) : ℕ :=
    (if a.1 ≠ b.1 then 1 else 0) + (if a.2 ≠ b.2 then 1 else 0)
  (l1 v1 (false, false) - 1) + (l1 v1 (true, false) - 1) + (l1 v1 (false, true) - 1) +
  (l1 v2 (true, true) - 1) + (l1 v2 (false, true) - 1) + (l1 v1 v2 - 1)

def allB2 : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def strictOptA (s : (Bool × Bool) × (Bool × Bool)) : (Bool × Bool) × (Bool × Bool) :=
  let best := allB2.foldl (fun acc c => if orderExCost c s.2 < orderExCost acc s.2 then c else acc) s.1
  (best, s.2)

def strictOptB (s : (Bool × Bool) × (Bool × Bool)) : (Bool × Bool) × (Bool × Bool) :=
  let best := allB2.foldl (fun acc c => if orderExCost s.1 c < orderExCost s.1 acc then c else acc) s.2
  (s.1, best)

theorem order_sensitive_repair_counterexample :
    let s0 : (Bool × Bool) × (Bool × Bool) := ((true, false), (false, true))
    orderExCost s0.1 s0.2 = 2 ∧
    orderExCost (strictOptB (strictOptA s0)).1 (strictOptB (strictOptA s0)).2 = 0 ∧
    orderExCost (strictOptA (strictOptB s0)).1 (strictOptA (strictOptB s0)).2 = 1 := by
  decide

end CompositionOrderTheory

end Emergence.Compound01Recombination
