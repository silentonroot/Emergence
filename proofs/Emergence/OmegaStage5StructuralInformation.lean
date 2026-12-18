module

public import Emergence.OmegaStage4Generative
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Project Ω Stage 5 — Generative Classification, Joint Information, Global Exactification & Structural Information

Machine-checked Lean 4.36 formalization (`Emergence.OmegaStage5StructuralInformation`) establishing
six theorem groups from Project Ω Stage 5 and Emergence Phase XLI:

1. **Section 1 — Flagship A1: Finite-Prime Saturated Bornology Classification on `ℤ[P⁻¹]` & Sharpness:**
   - `ZInvPSet P`: additive localization `ℤ[P⁻¹] ≤ ℚ` for any finite prime set `P : Finset ℕ`.
   - `primeBorn P J hP`: covering group bornology bounding `p`-adic denominators for `p ∈ P \ J`.
   - `finite_prime_saturated_classification`: Every subgroup-saturated covering group bornology on
     `ZInvPSet P` is **uniquely** `primeBorn P J hP` for `J ⊆ P`, yielding an order-isomorphism
     with the Boolean lattice `𝒫(P)` (size `2^|P|`).
   - `bqEnd_ZInvPSet_ringEquiv_prod`: For every `J ⊆ P`,
     `BQEnd (ZInvPSet P) (primeBorn P J hP) ≃+* ∀ p : {p // p ∈ P ∧ p ∉ J}, ℚ_[p.val]`
     (empty product convention: terminal zero ring `Subsingleton` when `J = P`; extending Hermans / Kionke).
   - `primeBorn_inclusion_induces_ringHom`: Rank-1 functorial descent under `J₁ ⊆ J₂`
     (contrasting sharply with rank-2 non-descent `S4-BL-09`).
   - `infinite_prime_classification_counterexample`: On `ℚ` (infinite primes), `finSuppBornQ` is a
     subgroup-saturated covering bornology containing `ℤ[1/p]` for EVERY prime `p`, yet
     `finSuppBornQ ≠ topBorn ℚ` and `¬ Subsingleton (BQEnd ℚ finSuppBornQ)`.

2. **Section 2 — Flagship A2: Arbitrary Characteristic `m ≥ 2` & Exact Algebraic Calkin Ring Isomorphism:**
   - `pGPlusFinBorn_saturated`: For every `m ≥ 2`, `pGPlusFinBorn m` on `ℕ →₀ ℤ` is already subgroup-saturated.
   - `char_m_for_all_m_ge_2`: Exact characteristic `m` (`1 ≠ 0`, `(m : BQEnd) = 0`, `∀ 0 < k < m, (k : BQEnd) ≠ 0`).
   - `bqEnd_free_Bm_ringEquiv_calkin`: Exact ring isomorphism
     `BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m) ≃+* CalkinRing m := End(ℕ →₀ ZMod m) / FiniteRankIdeal m`
     (cf. Calkin 1941 / Jacobson).
   - `calkinRing_noncomm_and_nilpotent`: Proves `CalkinRing m` is noncommutative and admits nonzero
     nilpotents (`x ≠ 0 ∧ x * x = 0`), hence zero divisors and never a field.

3. **Section 3 — Flagship B1 & B3: Joint Information, Non-Nucleus Saturation & Arbitrary-`r` Borromean Threshold:**
   - `covBornGen A`: smallest covering group bornology containing `A` (proved minimal).
   - `joint_info_rapid_growth_b1`: On `ZInvP p`, with `B₁ = archBorn p` and
     `B₂ = covBornGen {p^(n^2) + p^(-n) | n ≥ 1}`, proves `subgroupClosure B₁ = subgroupClosure B₂ = topBorn`
     (both `BQEnd`s `Subsingleton`), yet `B₁ ∩ B₂ = finBorn`, `subgroupClosure (B₁ ∩ B₂) = padicBorn p`,
     and `BQEnd (ZInvP p) (subgroupClosure (B₁ ∩ B₂)) ≃+* ℚ_[p]` (proving `subgroupClosure` is NOT a
     nucleus in the sense of Birkhoff / Johnstone / Erné).
   - `multiway_joint_information_threshold`: For EVERY prime `p` and EVERY `r ≥ 2`, constructs `r` covering
     bornologies `B_0, ..., B_{r-1}` on `ZInvP p` such that EVERY proper subfamily `I ⊊ Finset.univ`
     saturates to `topBorn` (`Subsingleton` zero ring), while the full `r`-way intersection equals
     `finBorn` and saturates to `padicBorn p` (recovering `ℚ_[p]`).

4. **Section 4 — Flagship C1–C3: Universal Global Exactification & Sharp Archimedean Obstruction:**
   - `IndQuotEnd G B`: ring of compatible exact homomorphisms `φ : G →+ G ⧸ K₀` (`K₀ ∈ B`) modulo
     eventual agreement (representing `End_{Ind-Ab}((G/H)_{H ∈ ℋ(B)})`).
   - `global_exactification_ringEquiv`: For EVERY abelian group `G` and EVERY subgroup-saturated
     `GroupBornologyIdeal G` `B`, `BQEnd G B ≃+* IndQuotEnd G B` (covering NOT required).
   - `exactifiable_iff_defect_subgroup_bounded` & `archimedean_half_not_exactifiable`: Proves exactification
     inside `B` holds iff `⟨D_f⟩ ∈ B`, and on `(ℤ, finBorn ℤ)` no representative of `1/2 ∈ ℝ` is exactifiable.

5. **Section 5 — Flagships D & E: Canonical Saturation Sandwich & Inverse-Tomography Indistinguishability Limit:**
   - `subgroupInterior B`: largest subgroup-saturated sub-bornology inside `B`, with
     `subgroupInterior B ⊆ B ⊆ subgroupClosure B` and `subgroupInterior B = B ↔ subgroupClosure B = B`.
   - `inverse_tomography_indistinguishable_distinct_bornologies`: On `ZInvP p`, `B_sq ≠ B_cube` are strictly
     distinct covering bornologies sharing identical `subgroupInterior = botIdeal`, identical
     `subgroupClosure = topBorn`, and identical meet `archBorn p ∩ · = finBorn`.

6. **Section 6 — Phase XLI Universal Open-Slab Level-2 Lasserre Positivstellensatz:**
   - `universal_open_slab_level2_positivstellensatz` & `universal_open_slab_bool_unsat`: Exact degree-3
     SOS-weighted identity `(1 - U)⁻¹ a²(U - a) + L⁻¹ (1 - a)²(a - L) = -1` mod `a² = a` for all
     `0 < L ≤ U < 1`, unifying `Q_dom` (`1/2`), `Q_tri3` (`[1/3, 2/3]`), and arbitrary 1D empty slabs.
-/

@[expose] public section

open Filter Topology
open Emergence.OmegaStage4Generative

namespace Emergence.OmegaStage5StructuralInformation

/-! ## Section 1 · Flagship A1: Finite-Prime Saturated Bornology Classification on `ℤ[P⁻¹]` & Sharpness -/

section FinitePrimeClassification

/-- The additive localization `ℤ[P⁻¹] ≤ ℚ` consisting of rationals whose reduced denominator has
    all prime factors inside `P`. -/
def ZInvPSet (P : Finset ℕ) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∀ p : ℕ, p.Prime → p ∉ P → ¬ (p ∣ q.den)}
  zero_mem' := fun p hp _ hdvd => hp.not_dvd_one (by simpa using hdvd)
  add_mem' := by
    intro x y hx hy p hp hpP hdvd
    have hmul : p ∣ x.den * y.den := dvd_trans hdvd (Rat.add_den_dvd x y)
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact hx p hp hpP h1
    · exact hy p hp hpP h2
  neg_mem' := by
    intro x hx p hp hpP hdvd
    exact hx p hp hpP (by simpa using hdvd)

/-- Helper: denominator of `(a : ℚ) / (b : ℚ)` divides `b` (as `ℕ`). -/
private theorem rat_div_nat_den_dvd (a : ℤ) (b : ℕ) : ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have hq : ((a : ℚ) / (b : ℚ)) = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hq]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a (b : ℤ))

/-- Helper: rational cast into `ℚ_[p]` splits as `num / den`. -/
private theorem rat_cast_padic_eq_num_div_den {p : ℕ} [Fact p.Prime] (q : ℚ) :
    (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
  have h : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [h]
  simp

/-- Helper: `p`-adic norm of a nonzero natural number `n` equals `p ^ (- n.factorization p)`. -/
private theorem padic_norm_natCast_eq_factorization {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖ = (p : ℝ) ^ (-(n.factorization p : ℤ)) := by
  rcases Nat.ordProj_dvd n p with ⟨m, hm⟩
  have hm_ne : m ≠ 0 := fun h0 => hn (by rw [hm, h0, mul_zero])
  have hnotp : ¬ (p ∣ m) := by
    intro hpm
    have h1 : n.factorization p = n.factorization p + m.factorization p := by
      conv_lhs => rw [hm]
      rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hm_ne, Finsupp.add_apply,
          hp.out.factorization_pow, Finsupp.single_eq_same]
    have h2 : 1 ≤ m.factorization p := (hp.out.dvd_iff_one_le_factorization hm_ne).mp hpm
    omega
  have hm_unit : ‖(m : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hnotp)
  have hcast : (n : ℚ_[p]) = (p : ℚ_[p]) ^ (n.factorization p) * (m : ℚ_[p]) := by
    conv_lhs => rw [hm]
    push_cast; rfl
  rw [hcast, norm_mul, norm_pow, Padic.norm_p, hm_unit, mul_one, inv_pow, zpow_neg, zpow_natCast]

/-- Helper: if a prime `r` divides `∏ x ∈ s, f x` in `ℕ`, then `r ∣ f x` for some `x ∈ s`. -/
private theorem prime_dvd_finset_prod_nat {ι : Type*} {r : ℕ} (hr : r.Prime) (s : Finset ι) (f : ι → ℕ)
    (hdvd : r ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, r ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact False.elim (hr.ne_one hdvd)
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · rcases ih h2 with ⟨b, hb, hrb⟩
      exact ⟨b, Finset.mem_insert_of_mem hb, hrb⟩

/-- Helper: `factorization p` bound on `a * b` gives `¬ (p ^ (N1 + N2 + 1) ∣ a * b)`. -/
private theorem not_pow_succ_dvd_mul {p : ℕ} (hp : p.Prime) {a b N1 N2 : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : ¬ (p ^ (N1 + 1) ∣ a)) (h2 : ¬ (p ^ (N2 + 1) ∣ b)) :
    ¬ (p ^ (N1 + N2 + 1) ∣ a * b) := by
  intro hdvd
  have hle : N1 + N2 + 1 ≤ (a * b).factorization p :=
    (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha hb)).mp hdvd
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at hle
  have hv1 : a.factorization p ≤ N1 := by
    by_contra hgt
    exact h1 ((hp.pow_dvd_iff_le_factorization ha).mpr (by omega))
  have hv2 : b.factorization p ≤ N2 := by
    by_contra hgt
    exact h2 ((hp.pow_dvd_iff_le_factorization hb).mpr (by omega))
  omega

/-- For `P` a finite set of primes and `J ⊆ P`, `primeBorn P J hP` bounds `p`-adic denominators
    for all `p ∈ P \ J` while leaving `p ∈ J` unbounded. -/
def primeBorn (P J : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) : CoveringGroupBornology (ZInvPSet P) where
  sets := {S | ∀ p ∈ P, p ∉ J → ∃ N : ℕ, ∀ x ∈ S, ¬ (p ^ (N + 1) ∣ x.val.den)}
  zero_mem := fun p hp _ => ⟨0, fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]
    have hprime := hP p hp
    simpa using hprime.not_dvd_one⟩
  subset_mem hAB hB := fun p hp hpJ => by
    rcases hB p hp hpJ with ⟨N, hN⟩
    exact ⟨N, fun x hx => hN x (hAB hx)⟩
  union_mem hA hB := fun p hp hpJ => by
    rcases hA p hp hpJ with ⟨N1, h1⟩
    rcases hB p hp hpJ with ⟨N2, h2⟩
    refine ⟨max N1 N2, fun x hx hdvd => ?_⟩
    rcases hx with hx1 | hx2
    · exact h1 x hx1 (dvd_trans (pow_dvd_pow p (Nat.add_le_add_right (le_max_left N1 N2) 1)) hdvd)
    · exact h2 x hx2 (dvd_trans (pow_dvd_pow p (Nat.add_le_add_right (le_max_right N1 N2) 1)) hdvd)
  neg_mem hA := fun p hp hpJ => by
    rcases hA p hp hpJ with ⟨N, hN⟩
    exact ⟨N, fun _ ⟨x, hx, hneg⟩ => by rw [← hneg]; exact hN x hx⟩
  add_mem hA hB := fun p hp hpJ => by
    rcases hA p hp hpJ with ⟨N1, h1⟩
    rcases hB p hp hpJ with ⟨N2, h2⟩
    refine ⟨N1 + N2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ hdvd => ?_⟩
    rw [← hsum] at hdvd
    have hmul : p ^ (N1 + N2 + 1) ∣ a.val.den * b.val.den := dvd_trans hdvd (Rat.add_den_dvd a.val b.val)
    exact not_pow_succ_dvd_mul (hP p hp) a.val.den_nz b.val.den_nz (h1 a ha) (h2 b hb) hmul
  singleton_mem x := fun p hp _ => by
    refine ⟨x.val.den.factorization p, fun y hy hdvd => ?_⟩
    rw [Set.mem_singleton_iff.mp hy] at hdvd
    have hle := ((hP p hp).pow_dvd_iff_le_factorization x.val.den_nz).mp hdvd
    omega

/-- The subgroup of `ZInvPSet P` supported purely at a single prime `p ∈ P`. -/
def zInvSingleSet (P : Finset ℕ) (p : ℕ) : Set (ZInvPSet P) :=
  {x : ZInvPSet P | ∀ r : ℕ, r.Prime → r ≠ p → ¬ (r ∣ x.val.den)}

private theorem zInvPSet_one_mem (P : Finset ℕ) : (1 : ℚ) ∈ ZInvPSet P :=
  fun p hp _ hdvd => hp.not_dvd_one (by simpa using hdvd)

private theorem zInvPSet_inv_pow_mem (P : Finset ℕ) {p : ℕ} (hp : p ∈ P) (hpr : p.Prime) (k : ℕ) :
    ((1 : ℚ) / (p : ℚ) ^ k) ∈ ZInvPSet P := by
  intro r hr hrP hdvd
  have hden : ((1 : ℚ) / (p : ℚ) ^ k).den ∣ p ^ k := by
    simpa [Nat.cast_pow] using rat_div_nat_den_dvd 1 (p ^ k)
  have hrp : r ∣ p := hr.dvd_of_dvd_pow (dvd_trans hdvd hden)
  have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hpr).mp hrp
  exact hrP (hreq ▸ hp)

/-- Helper: `primeBorn P J hP` is subgroup-saturated. -/
theorem primeBorn_saturated (P J : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    subgroupClosure (primeBorn P J hP).toGroupBornologyIdeal = (primeBorn P J hP).toGroupBornologyIdeal := by
  ext S
  constructor
  · rintro ⟨A, hA, hS⟩ p hp hpJ
    rcases hA p hp hpJ with ⟨N, hN⟩
    have : Fact p.Prime := ⟨hP p hp⟩
    let H : AddSubgroup (ZInvPSet P) :=
      { carrier := {x : ZInvPSet P | ¬ (p ^ (N + 1) ∣ x.val.den)}
        zero_mem' := by simpa using (hP p hp).not_dvd_one
        add_mem' := by
          intro x y hx hy hdvd
          have hx' : ‖(x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
            have hle : x.val.den.factorization p ≤ N := by
              by_contra hgt; exact hx (((hP p hp).pow_dvd_iff_le_factorization x.val.den_nz).mpr (by omega))
            have hnum : ‖(x.val.num : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one x.val.num
            rw [rat_cast_padic_eq_num_div_den, norm_div,
                padic_norm_natCast_eq_factorization x.val.den_nz, zpow_neg, zpow_natCast, div_inv_eq_mul]
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt (hP p hp).one_lt
            calc ‖(x.val.num : ℚ_[p])‖ * (p : ℝ) ^ (x.val.den.factorization p)
                ≤ 1 * (p : ℝ) ^ N := mul_le_mul hnum (pow_le_pow_right₀ hp1 hle) (by positivity) zero_le_one
              _ = (p : ℝ) ^ N := one_mul _
          have hy' : ‖(y.val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
            have hle : y.val.den.factorization p ≤ N := by
              by_contra hgt; exact hy (((hP p hp).pow_dvd_iff_le_factorization y.val.den_nz).mpr (by omega))
            have hnum : ‖(y.val.num : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one y.val.num
            rw [rat_cast_padic_eq_num_div_den, norm_div,
                padic_norm_natCast_eq_factorization y.val.den_nz, zpow_neg, zpow_natCast, div_inv_eq_mul]
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt (hP p hp).one_lt
            calc ‖(y.val.num : ℚ_[p])‖ * (p : ℝ) ^ (y.val.den.factorization p)
                ≤ 1 * (p : ℝ) ^ N := mul_le_mul hnum (pow_le_pow_right₀ hp1 hle) (by positivity) zero_le_one
              _ = (p : ℝ) ^ N := one_mul _
          have hxy' : ‖((x + y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
            change ‖((x.val + y.val : ℚ) : ℚ_[p])‖ ≤ _
            push_cast
            exact le_trans (Padic.nonarchimedean _ _) (max_le hx' hy')
          have hcop : Nat.Coprime (x + y).val.num.natAbs (x + y).val.den := (x + y).val.reduced
          have hnotp_num : ¬ (p ∣ (x + y).val.num.natAbs) := fun hpn =>
            (hP p hp).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero N)) hdvd))
          have hnum_norm : ‖((x + y).val.num : ℚ_[p])‖ = 1 := by
            have hnat : ‖((x + y).val.num.natAbs : ℚ_[p])‖ = 1 :=
              Padic.norm_natCast_eq_one_iff.mpr ((hP p hp).coprime_iff_not_dvd.mpr hnotp_num)
            have hcast : ‖((x + y).val.num : ℚ_[p])‖ = ‖((x + y).val.num.natAbs : ℚ_[p])‖ := by
              rcases Int.natAbs_eq (x + y).val.num with h | h
              · conv_lhs => rw [h]
                simp
              · conv_lhs => rw [h]
                simp
            exact hcast.trans hnat
          have hden_le : N + 1 ≤ (x + y).val.den.factorization p :=
            ((hP p hp).pow_dvd_iff_le_factorization (x + y).val.den_nz).mp hdvd
          rw [rat_cast_padic_eq_num_div_den, norm_div, hnum_norm,
              padic_norm_natCast_eq_factorization (x + y).val.den_nz,
              zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul] at hxy'
          have hgt : (p : ℝ) ^ N < (p : ℝ) ^ ((x + y).val.den.factorization p) := by
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p hp).one_lt
            exact (pow_lt_pow_iff_right₀ hp1).mpr (by omega)
          linarith
        neg_mem' := fun hx => hx }
    exact ⟨N, fun x hx => (AddSubgroup.closure_le (K := H)).mpr hN (hS hx)⟩
  · intro hS
    exact ⟨S, hS, AddSubgroup.subset_closure⟩

/-- Helper: Any `x : ZInvPSet P` whose denominator is divisible only by primes in `Q ⊆ P` plus a
    fixed factor `M` lies in `AddSubgroup.closure {1/M} ⊔ ⨆ p ∈ Q, zInvSingleSet P p`. -/
private theorem zInvPSet_partial_fraction_mem {P : Finset ℕ} {H : AddSubgroup (ZInvPSet P)}
    (hP : ∀ p ∈ P, p.Prime)
    {J : Finset ℕ} (hJP : J ⊆ P)
    (hJ : ∀ p ∈ J, zInvSingleSet P p ⊆ (H : Set (ZInvPSet P)))
    (M : ℕ) (hM_pos : 0 < M) (hM_mem : ∀ r : ℕ, r.Prime → r ∉ P → ¬ (r ∣ M))
    (h1M : (⟨(1 : ℚ) / (M : ℚ), by
      intro r hr hrP hdvd
      exact hM_mem r hr hrP (dvd_trans hdvd (rat_div_nat_den_dvd 1 M))⟩ : ZInvPSet P) ∈ H) :
    ∀ x : ZInvPSet P, (∀ p ∈ P, p ∉ J → x.val.den.factorization p ≤ M.factorization p) → x ∈ H := by
  intro x hbd
  have hden_split : ∃ (dJ dRest : ℕ), x.val.den = dJ * dRest ∧
      (∀ r : ℕ, r.Prime → r ∣ dJ → r ∈ J) ∧ dRest ∣ M ∧ Nat.Coprime dJ dRest := by
    let dJ := ∏ p ∈ J, p ^ (x.val.den.factorization p)
    have hdJ_dvd : dJ ∣ x.val.den := by
      have hprod : ∀ (K : Finset ℕ), K ⊆ J → (∏ p ∈ K, p ^ (x.val.den.factorization p)) ∣ x.val.den := by
        intro K
        induction K using Finset.induction_on with
        | empty => intro _; simp
        | @insert p K' hpK' ih =>
          intro hsub
          rw [Finset.prod_insert hpK']
          have hcop_pk : Nat.Coprime (p ^ (x.val.den.factorization p)) (∏ q ∈ K', q ^ (x.val.den.factorization q)) := by
            have hcp : ∀ (T : Finset ℕ), T ⊆ K' →
                Nat.Coprime (p ^ (x.val.den.factorization p)) (∏ q ∈ T, q ^ (x.val.den.factorization q)) := by
              intro T; induction T using Finset.induction_on with
              | empty => intro _; simp
              | @insert q T' hqT' ihT =>
                intro hTsub
                rw [Finset.prod_insert hqT']
                have hqK' : q ∈ K' := hTsub (Finset.mem_insert_self q T')
                have hpq : p ≠ q := fun h => hpK' (h ▸ hqK')
                have h1 := ((Nat.coprime_primes (hP p (hJP (hsub (Finset.mem_insert_self p K'))))
                  (hP q (hJP (hsub (Finset.mem_insert_of_mem hqK'))))).mpr hpq).pow
                  (x.val.den.factorization p) (x.val.den.factorization q)
                exact h1.mul_right (ihT (Finset.Subset.trans (Finset.subset_insert q T') hTsub))
            exact hcp K' (Finset.Subset.refl K')
          exact hcop_pk.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd x.val.den p)
            (ih (Finset.Subset.trans (Finset.subset_insert p K') hsub))
      exact hprod J (Finset.Subset.refl J)
    rcases hdJ_dvd with ⟨dRest, hdRest⟩
    have hdJ_ne : dJ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p (hJP hp)).ne_zero
    have hdRest_ne : dRest ≠ 0 := fun h0 => x.val.den_nz (by rw [hdRest, h0, mul_zero])
    have hdJ_pr : ∀ r : ℕ, r.Prime → r ∣ dJ → r ∈ J := by
      intro r hr hrd
      obtain ⟨p, hpJ, hrp⟩ := prime_dvd_finset_prod_nat hr J _ hrd
      have := (Nat.prime_dvd_prime_iff_eq hr (hP p (hJP hpJ))).mp (hr.dvd_of_dvd_pow hrp)
      exact this ▸ hpJ
    have hcop : Nat.Coprime dJ dRest := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
      have hrJ : r ∈ J := hdJ_pr r hr (dvd_trans hrd (Nat.gcd_dvd_left _ _))
      have hrRest : r ∣ dRest := dvd_trans hrd (Nat.gcd_dvd_right _ _)
      have h1 : x.val.den.factorization r = dJ.factorization r + dRest.factorization r := by
        rw [hdRest, Nat.factorization_mul hdJ_ne hdRest_ne, Finsupp.add_apply]
      have h2 : x.val.den.factorization r ≤ dJ.factorization r := by
        have hpow : r ^ (x.val.den.factorization r) ∣ dJ :=
          Finset.dvd_prod_of_mem (fun p => p ^ (x.val.den.factorization p)) hrJ
        exact (hr.pow_dvd_iff_le_factorization hdJ_ne).mp hpow
      have h3 : 1 ≤ dRest.factorization r := (hr.dvd_iff_one_le_factorization hdRest_ne).mp hrRest
      omega
    have hdRest_dvd_M : dRest ∣ M := by
      rw [← Nat.factorization_le_iff_dvd hdRest_ne (Nat.ne_of_gt hM_pos)]
      intro r
      by_cases hr : r.Prime
      · by_cases hrP : r ∈ P
        · by_cases hrJ : r ∈ J
          · have hnot : ¬ (r ∣ dRest) := by
              intro hrr
              have hr_dJ : r ∣ dJ := by
                have hrr' : r ∣ x.val.den := by rw [hdRest]; exact dvd_mul_of_dvd_right hrr dJ
                have hpos : 1 ≤ x.val.den.factorization r := (hr.dvd_iff_one_le_factorization x.val.den_nz).mp hrr'
                exact dvd_trans (by simpa using pow_dvd_pow r hpos)
                  (Finset.dvd_prod_of_mem (fun p => p ^ (x.val.den.factorization p)) hrJ)
              exact hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hr_dJ hrr)
            simp [Nat.factorization_eq_zero_of_not_dvd hnot]
          · have hle1 : dRest.factorization r ≤ x.val.den.factorization r := by
              rw [hdRest, Nat.factorization_mul hdJ_ne hdRest_ne, Finsupp.add_apply]; omega
            exact le_trans hle1 (hbd r hrP hrJ)
        · have hnot : ¬ (r ∣ dRest) := fun hrr =>
            x.property r hr hrP (by rw [hdRest]; exact dvd_mul_of_dvd_right hrr dJ)
          simp [Nat.factorization_eq_zero_of_not_dvd hnot]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
    exact ⟨dJ, dRest, hdRest, hdJ_pr, hdRest_dvd_M, hcop⟩
  rcases hden_split with ⟨dJ, dRest, hden_eq, hdJ_pr, hdRest_M, hcop⟩
  have hbez : (Nat.gcdA dJ dRest : ℤ) * (dJ : ℤ) + (Nat.gcdB dJ dRest : ℤ) * (dRest : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab dJ dRest
    rw [hcop.gcd_eq_one] at h
    push_cast at h; linarith
  rcases hdRest_M with ⟨t, ht⟩
  let qRest : ZInvPSet P := (x.val.num * Nat.gcdA dJ dRest * (t : ℤ)) •
    ⟨(1 : ℚ) / (M : ℚ), by
      intro r hr hrP hdvd
      exact hM_mem r hr hrP (dvd_trans hdvd (rat_div_nat_den_dvd 1 M))⟩
  have hqRest_mem : qRest ∈ H := zsmul_mem h1M _
  have hrem_mem : ∀ (K : Finset ℕ), K ⊆ J →
      ∀ (y : ZInvPSet P), (∀ r : ℕ, r.Prime → r ∣ y.val.den → r ∈ K) → y ∈ H := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
      intro _ y hy
      have hden1 : y.val.den = 1 := by
        by_contra hne
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
        exact Finset.notMem_empty r (hy r hr hrd)
      have hy_eq : y = (y.val.num * (M : ℤ)) • ⟨(1 : ℚ) / (M : ℚ), by
        intro r hr hrP hdvd
        exact hM_mem r hr hrP (dvd_trans hdvd (rat_div_nat_den_dvd 1 M))⟩ := by
        ext
        have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
        change y.val = ((y.val.num * (M : ℤ) : ℤ) : ℚ) * ((1 : ℚ) / (M : ℚ))
        conv_lhs => rw [← Rat.num_div_den y.val, hden1]
        push_cast; field_simp [hMq]
      rw [hy_eq]; exact zsmul_mem h1M _
    | @insert p K' hpK' ih =>
      intro hsub y hy
      have hpJ : p ∈ J := hsub (Finset.mem_insert_self p K')
      have hpP : p ∈ P := hJP hpJ
      have hp_pr : p.Prime := hP p hpP
      let e := y.val.den.factorization p
      rcases Nat.ordProj_dvd y.val.den p with ⟨d', hd'⟩
      have hd'_ne : d' ≠ 0 := fun h0 => y.val.den_nz (by rw [hd', h0, mul_zero])
      have hnotp : ¬ (p ∣ d') := by
        intro hpd
        have h1 : y.val.den.factorization p = e + d'.factorization p := by
          conv_lhs => rw [hd']
          rw [Nat.factorization_mul (pow_ne_zero e hp_pr.ne_zero) hd'_ne, Finsupp.add_apply,
              hp_pr.factorization_pow, Finsupp.single_eq_same]
        have h2 : 1 ≤ d'.factorization p := (hp_pr.dvd_iff_one_le_factorization hd'_ne).mp hpd
        omega
      have hcop' : Nat.Coprime (p ^ e) d' :=
        ((hp_pr.coprime_iff_not_dvd).mpr hnotp).pow_left e
      have hbez' : (Nat.gcdA (p ^ e) d' : ℤ) * ((p ^ e : ℕ) : ℤ) + (Nat.gcdB (p ^ e) d' : ℤ) * (d' : ℤ) = 1 := by
        have h := Nat.gcd_eq_gcd_ab (p ^ e) d'
        rw [hcop'.gcd_eq_one] at h; push_cast at h ⊢; linarith
      let y1 : ZInvPSet P := ⟨(y.val.num * Nat.gcdB (p ^ e) d' : ℚ) / ((p : ℚ) ^ e), by
        intro r hr hrP hdvd
        have hden : ((y.val.num * Nat.gcdB (p ^ e) d' : ℚ) / ((p : ℚ) ^ e)).den ∣ p ^ e := by
          simpa [Int.cast_mul, Nat.cast_pow] using rat_div_nat_den_dvd (y.val.num * Nat.gcdB (p ^ e) d') (p ^ e)
        have hreq := (Nat.prime_dvd_prime_iff_eq hr hp_pr).mp (hr.dvd_of_dvd_pow (dvd_trans hdvd hden))
        exact hrP (hreq ▸ hpP)⟩
      have hy1_mem : y1 ∈ H := hJ p hpJ <| by
        intro r hr hrp hdvd
        have hden : y1.val.den ∣ p ^ e := by
          simpa [y1, Int.cast_mul, Nat.cast_pow] using rat_div_nat_den_dvd (y.val.num * Nat.gcdB (p ^ e) d') (p ^ e)
        exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp_pr).mp (hr.dvd_of_dvd_pow (dvd_trans hdvd hden)))
      have hy2_val : (y - y1).val = (y.val.num * Nat.gcdA (p ^ e) d' : ℚ) / (d' : ℚ) := by
        change y.val - y1.val = _
        have hpeQ : ((p : ℚ) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp_pr.ne_zero)
        have hd'Q : (d' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_ne
        have hbezQ : (Nat.gcdA (p ^ e) d' : ℚ) * ((p : ℚ) ^ e) + (Nat.gcdB (p ^ e) d' : ℚ) * (d' : ℚ) = 1 := by
          exact_mod_cast hbez'
        conv_lhs => rw [← Rat.num_div_den y.val, hd']
        change (y.val.num : ℚ) / ((p ^ e * d' : ℕ) : ℚ) - (y.val.num * Nat.gcdB (p ^ e) d' : ℚ) / ((p : ℚ) ^ e) = _
        push_cast
        field_simp [hpeQ, hd'Q]
        linear_combination -(y.val.num : ℚ) * hbezQ
      have hy2_mem : y - y1 ∈ H := ih (Finset.Subset.trans (Finset.subset_insert p K') hsub) (y - y1) <| by
        intro r hr hrd
        have hden : (y - y1).val.den ∣ d' := by
          rw [hy2_val]
          simpa [Int.cast_mul] using rat_div_nat_den_dvd (y.val.num * Nat.gcdA (p ^ e) d') d'
        have hrd' : r ∣ d' := dvd_trans hrd hden
        have hry : r ∣ y.val.den := by rw [hd']; exact dvd_mul_of_dvd_right hrd' _
        rcases Finset.mem_insert.mp (hy r hr hry) with rfl | hmem
        · exact False.elim (hnotp hrd')
        · exact hmem
      have hdecomp : y = y1 + (y - y1) := by abel
      rw [hdecomp]
      exact add_mem hy1_mem hy2_mem
  have hrem_val : (x - qRest).val = (x.val.num * Nat.gcdB dJ dRest : ℚ) / (dJ : ℚ) := by
    change x.val - qRest.val = _
    have hqR : qRest.val = (x.val.num * Nat.gcdA dJ dRest : ℚ) / (dRest : ℚ) := by
      have hzsm : ∀ (k : ℤ) (z : ZInvPSet P), (k • z).val = (k : ℚ) * z.val := fun k z => by
        have hn : ∀ (n : ℕ) (w : ZInvPSet P), (n • w).val = (n : ℚ) * w.val := fun n w => by
          induction n with
          | zero => simp
          | succ m ih => rw [succ_nsmul]; change (m • w).val + w.val = _; rw [ih]; push_cast; ring
        cases k with
        | ofNat n => exact hn n z
        | negSucc n => rw [negSucc_zsmul]; change -(((n + 1) • z).val) = _; rw [hn]; push_cast; ring
      dsimp only [qRest]
      rw [hzsm]
      change ((x.val.num * Nat.gcdA dJ dRest * (t : ℤ) : ℤ) : ℚ) * ((1 : ℚ) / (M : ℚ)) = _
      have hdRest_ne : dRest ≠ 0 := fun h0 => x.val.den_nz (by rw [hden_eq, h0, mul_zero])
      have ht_ne : t ≠ 0 := fun h0 => (Nat.ne_of_gt hM_pos) (by rw [ht, h0, mul_zero])
      have hdRestQ : (dRest : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdRest_ne
      have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht_ne
      have hMQ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
      rw [ht]; push_cast; field_simp [hdRestQ, htQ, hMQ]
    rw [hqR]
    have hdJ_ne : dJ ≠ 0 := fun h0 => x.val.den_nz (by rw [hden_eq, h0, zero_mul])
    have hdRest_ne : dRest ≠ 0 := fun h0 => x.val.den_nz (by rw [hden_eq, h0, mul_zero])
    have hdJQ : (dJ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdJ_ne
    have hdRestQ : (dRest : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdRest_ne
    have hbezQ : (Nat.gcdA dJ dRest : ℚ) * (dJ : ℚ) + (Nat.gcdB dJ dRest : ℚ) * (dRest : ℚ) = 1 := by
      exact_mod_cast hbez
    have hxq : x.val = (x.val.num : ℚ) / ((dJ * dRest : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x.val, hden_eq]
    conv_lhs => lhs; rw [hxq]
    push_cast
    field_simp [hdJQ, hdRestQ]
    linear_combination -(x.val.num : ℚ) * hbezQ
  have hx_rem : x - qRest ∈ H := hrem_mem J (Finset.Subset.refl J) (x - qRest) <| by
    intro r hr hrd
    have hden : (x - qRest).val.den ∣ dJ := by
      rw [hrem_val]
      simpa [Int.cast_mul] using rat_div_nat_den_dvd (x.val.num * Nat.gcdB dJ dRest) dJ
    exact hdJ_pr r hr (dvd_trans hrd hden)
  have hx_decomp : x = qRest + (x - qRest) := by abel
  rw [hx_decomp]
  exact add_mem hqRest_mem hx_rem

/-- **Stage 5 Theorem A1.1 (Boolean Classification of Subgroup-Saturated Covering Bornologies on `ℤ[P⁻¹]`):**
    For any finite set `P` of primes, a covering group bornology `B` on `ZInvPSet P` is
    subgroup-saturated (`subgroupClosure B = B`) IF AND ONLY IF there exists a unique `J ⊆ P`
    such that `B = primeBorn P J hP`. Moreover, `J₁ ⊆ J₂ ↔ (primeBorn P J₁ hP).sets ⊆ (primeBorn P J₂ hP).sets`. -/
theorem finite_prime_saturated_classification (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∀ B : CoveringGroupBornology (ZInvPSet P),
      subgroupClosure B.toGroupBornologyIdeal = B.toGroupBornologyIdeal →
      ∃! J : Finset ℕ, J ⊆ P ∧ B.toGroupBornologyIdeal = (primeBorn P J hP).toGroupBornologyIdeal) ∧
    (∀ J₁ J₂ : Finset ℕ, J₁ ⊆ P → J₂ ⊆ P →
      (J₁ ⊆ J₂ ↔ (primeBorn P J₁ hP).sets ⊆ (primeBorn P J₂ hP).sets)) := by
  have hsingle_mem_iff : ∀ (J : Finset ℕ) (p : ℕ), J ⊆ P → p ∈ P →
      (zInvSingleSet P p ∈ (primeBorn P J hP).sets ↔ p ∈ J) := by
    intro J p _ hpP
    constructor
    · intro hmem
      by_contra hpJ
      rcases hmem p hpP hpJ with ⟨N, hN⟩
      let x : ZInvPSet P := ⟨(1 : ℚ) / (p : ℚ) ^ (N + 1), zInvPSet_inv_pow_mem P hpP (hP p hpP) (N + 1)⟩
      have hx_single : x ∈ zInvSingleSet P p := by
        intro r hr hrp hdvd
        have hden : x.val.den ∣ p ^ (N + 1) := by
          simpa [x, Nat.cast_pow] using rat_div_nat_den_dvd 1 (p ^ (N + 1))
        exact hrp ((Nat.prime_dvd_prime_iff_eq hr (hP p hpP)).mp (hr.dvd_of_dvd_pow (dvd_trans hdvd hden)))
      have hx_dvd : p ^ (N + 1) ∣ x.val.den := by
        have hmul : ((p ^ (N + 1) : ℕ) : ℚ) * x.val = 1 := by
          change ((p ^ (N + 1) : ℕ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ (N + 1)) = 1
          have hp0 : (p : ℚ) ^ (N + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (hP p hpP).ne_zero)
          push_cast; field_simp [hp0]
        have hnum_eq : ((p ^ (N + 1) : ℕ) : ℤ) * x.val.num = (x.val.den : ℤ) := by
          have hq : ((p ^ (N + 1) : ℕ) : ℚ) * ((x.val.num : ℚ) / (x.val.den : ℚ)) = 1 := by
            rwa [Rat.num_div_den]
          have hd0 : (x.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.val.den_nz
          have hq2 : ((p ^ (N + 1) : ℕ) : ℚ) * (x.val.num : ℚ) = (x.val.den : ℚ) := by
            field_simp [hd0] at hq; linarith
          exact_mod_cast hq2
        have hdvdZ : ((p ^ (N + 1) : ℕ) : ℤ) ∣ (x.val.den : ℤ) := ⟨x.val.num, hnum_eq.symm⟩
        exact Int.natCast_dvd_natCast.mp hdvdZ
      exact hN x hx_single hx_dvd
    · intro hpJ q hqP hqJ
      refine ⟨0, fun x hx hdvd => ?_⟩
      have hqp : q ≠ p := fun h => hqJ (h ▸ hpJ)
      exact hx q (hP q hqP) hqp (by simpa using hdvd)
  refine ⟨?_, ?_⟩
  · intro B hsat
    classical
    let J : Finset ℕ := P.filter (fun p => zInvSingleSet P p ∈ B.sets)
    have hJP : J ⊆ P := Finset.filter_subset _ P
    have hBeq : B.toGroupBornologyIdeal = (primeBorn P J hP).toGroupBornologyIdeal := by
      ext S
      constructor
      · intro hS p hpP hpJ
        have hnotB : zInvSingleSet P p ∉ B.sets := fun h => hpJ (Finset.mem_filter.mpr ⟨hpP, h⟩)
        by_contra hnotbd
        push Not at hnotbd
        let oneZ : ZInvPSet P := ⟨1, zInvPSet_one_mem P⟩
        have hcl_mem : (AddSubgroup.closure (S ∪ {oneZ}) : Set (ZInvPSet P)) ∈ B.sets := by
          rw [← hsat]
          exact ⟨S ∪ {oneZ}, B.union_mem hS (B.singleton_mem oneZ), Set.Subset.rfl⟩
        have hsub : zInvSingleSet P p ⊆ (AddSubgroup.closure (S ∪ {oneZ}) : Set (ZInvPSet P)) := by
          intro y hy
          let k := y.val.den.factorization p
          have hy_den : y.val.den = p ^ k := by
            rcases Nat.ordProj_dvd y.val.den p with ⟨m, hm⟩
            have hm1 : m = 1 := by
              by_contra hne
              obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hne
              have hry : r ∣ y.val.den := by rw [hm]; exact dvd_mul_of_dvd_right hrm _
              by_cases hrp : r = p
              · subst hrp
                have hmne : m ≠ 0 := fun h0 => y.val.den_nz (by rw [hm, h0, mul_zero])
                have h1 : y.val.den.factorization r = k + m.factorization r := by
                  conv_lhs => rw [hm]
                  rw [Nat.factorization_mul (pow_ne_zero k hr.ne_zero) hmne, Finsupp.add_apply,
                      hr.factorization_pow, Finsupp.single_eq_same]
                have h2 : 1 ≤ m.factorization r := (hr.dvd_iff_one_le_factorization hmne).mp hrm
                omega
              · exact hy r hr hrp hry
            rw [hm, hm1, mul_one]
          rcases hnotbd k with ⟨x, hxS, hpk_dvd⟩
          let e := x.val.den.factorization p
          have hke : k ≤ e :=
            ((hP p hpP).pow_dvd_iff_le_factorization x.val.den_nz).mp (dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hpk_dvd)
          rcases Nat.ordProj_dvd x.val.den p with ⟨m', hm'⟩
          have hm'_ne : m' ≠ 0 := fun h0 => x.val.den_nz (by rw [hm', h0, mul_zero])
          have hx_cl : x ∈ AddSubgroup.closure (S ∪ {oneZ}) := AddSubgroup.subset_closure (Or.inl hxS)
          have hone_cl : oneZ ∈ AddSubgroup.closure (S ∪ {oneZ}) := AddSubgroup.subset_closure (Or.inr rfl)
          let z0 : ZInvPSet P := (p ^ (e - k) * m') • x
          have hz0_cl : z0 ∈ AddSubgroup.closure (S ∪ {oneZ}) := nsmul_mem hx_cl _
          have hz0_val : z0.val = (x.val.num : ℚ) / (p : ℚ) ^ k := by
            have hns : ∀ (n : ℕ) (w : ZInvPSet P), (n • w).val = (n : ℚ) * w.val := fun n w => by
              induction n with
              | zero => simp
              | succ t ih => rw [succ_nsmul]; change (t • w).val + w.val = _; rw [ih]; push_cast; ring
            dsimp only [z0]; rw [hns]
            conv_lhs => rw [← Rat.num_div_den x.val, hm']
            have hpow : p ^ e = p ^ k * p ^ (e - k) := by rw [← pow_add, Nat.add_sub_of_le hke]
            rw [hpow]; push_cast
            have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP p hpP).ne_zero
            have hm'Q : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_ne
            field_simp [hpQ, hm'Q]
          have hcop : Nat.Coprime x.val.num.natAbs (p ^ k) :=
            x.val.reduced.coprime_dvd_right (dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hpk_dvd)
          obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * x.val.num + v * ((p : ℤ) ^ k) = 1 := by
            have h := Nat.gcd_eq_gcd_ab x.val.num.natAbs (p ^ k)
            rw [hcop.gcd_eq_one] at h
            rcases Int.natAbs_eq x.val.num with hpos | hneg
            · refine ⟨Nat.gcdA x.val.num.natAbs (p ^ k), Nat.gcdB x.val.num.natAbs (p ^ k), ?_⟩
              have h1 : (1 : ℤ) = (x.val.num.natAbs : ℤ) * Nat.gcdA x.val.num.natAbs (p ^ k) +
                  ((p ^ k : ℕ) : ℤ) * Nat.gcdB x.val.num.natAbs (p ^ k) := by simpa using h
              rw [← hpos] at h1; push_cast at h1 ⊢; linarith
            · refine ⟨-Nat.gcdA x.val.num.natAbs (p ^ k), Nat.gcdB x.val.num.natAbs (p ^ k), ?_⟩
              have h1 : (1 : ℤ) = (x.val.num.natAbs : ℤ) * Nat.gcdA x.val.num.natAbs (p ^ k) +
                  ((p ^ k : ℕ) : ℤ) * Nat.gcdB x.val.num.natAbs (p ^ k) := by simpa using h
              have hneg' : (x.val.num.natAbs : ℤ) = -x.val.num := by linarith
              rw [hneg'] at h1; push_cast at h1 ⊢; linarith
          have hy_eq : y = (y.val.num * u) • z0 + (y.val.num * v) • oneZ := by
            have hzs : ∀ (k0 : ℤ) (w : ZInvPSet P), (k0 • w).val = (k0 : ℚ) * w.val := fun k0 w => by
              have hns : ∀ (n : ℕ) (z : ZInvPSet P), (n • z).val = (n : ℚ) * z.val := fun n z => by
                induction n with
                | zero => simp
                | succ t ih => rw [succ_nsmul]; change (t • z).val + z.val = _; rw [ih]; push_cast; ring
              cases k0 with
              | ofNat n => exact hns n w
              | negSucc n => rw [negSucc_zsmul]; change -(((n + 1) • w).val) = _; rw [hns]; push_cast; ring
            ext
            change y.val = ((y.val.num * u) • z0).val + ((y.val.num * v) • oneZ).val
            rw [hzs, hzs, hz0_val]
            have hyq : y.val = (y.val.num : ℚ) / ((p ^ k : ℕ) : ℚ) := by
              conv_lhs => rw [← Rat.num_div_den y.val, hy_den]
            conv_lhs => rw [hyq]
            have huvQ : (u : ℚ) * (x.val.num : ℚ) + (v : ℚ) * ((p : ℚ) ^ k) = 1 := by exact_mod_cast huv
            have hpQ : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (hP p hpP).ne_zero)
            change (y.val.num : ℚ) / ((p ^ k : ℕ) : ℚ) =
              ((y.val.num * u : ℤ) : ℚ) * ((x.val.num : ℚ) / (p : ℚ) ^ k) + ((y.val.num * v : ℤ) : ℚ) * 1
            push_cast
            field_simp [hpQ]
            linear_combination -(y.val.num : ℚ) * huvQ
          rw [hy_eq]
          exact add_mem (zsmul_mem hz0_cl _) (zsmul_mem hone_cl _)
        exact hnotB (B.subset_mem hsub hcl_mem)
      · intro hS
        have hexN : ∀ p ∈ P \ J, ∃ N : ℕ, ∀ x ∈ S, ¬ (p ^ (N + 1) ∣ x.val.den) :=
          fun p hp => hS p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
        choose Np hNp using hexN
        let M : ℕ := ∏ p ∈ (P \ J).attach, p.val ^ Np p.val p.property
        have hM_pos : 0 < M :=
          Finset.prod_pos fun p _ => pow_pos (hP p.val (Finset.mem_sdiff.mp p.property).1).pos _
        have hM_mem : ∀ r : ℕ, r.Prime → r ∉ P → ¬ (r ∣ M) := by
          intro r hr hrP hdvd
          obtain ⟨q, _, hrq⟩ := prime_dvd_finset_prod_nat hr (P \ J).attach _ hdvd
          have hqP : q.val ∈ P := (Finset.mem_sdiff.mp q.property).1
          have hreq := (Nat.prime_dvd_prime_iff_eq hr (hP q.val hqP)).mp (hr.dvd_of_dvd_pow hrq)
          exact hrP (hreq ▸ hqP)
        let invM : ZInvPSet P := ⟨(1 : ℚ) / (M : ℚ), by
          intro r hr hrP hdvd
          exact hM_mem r hr hrP (dvd_trans hdvd (rat_div_nat_den_dvd 1 M))⟩
        let GenSet : Set (ZInvPSet P) := {invM} ∪ ⋃ p ∈ J, zInvSingleSet P p
        have hGen_mem : GenSet ∈ B.sets := by
          have hU_mem : ∀ (K : Finset ℕ), K ⊆ J → (⋃ p ∈ K, zInvSingleSet P p) ∈ B.sets := by
            intro K
            induction K using Finset.induction_on with
            | empty => intro _; simpa using B.empty_mem
            | @insert p K' _ ih =>
              intro hsub
              have hpB : zInvSingleSet P p ∈ B.sets :=
                (Finset.mem_filter.mp (hsub (Finset.mem_insert_self p K'))).2
              have hrew : (⋃ q ∈ insert p K', zInvSingleSet P q) =
                  zInvSingleSet P p ∪ (⋃ q ∈ K', zInvSingleSet P q) := by
                ext z; simp
              rw [hrew]
              exact B.union_mem hpB (ih (Finset.Subset.trans (Finset.subset_insert p K') hsub))
          exact B.union_mem (B.singleton_mem invM) (hU_mem J (Finset.Subset.refl J))
        have hH_mem : (AddSubgroup.closure GenSet : Set (ZInvPSet P)) ∈ B.sets := by
          rw [← hsat]; exact ⟨GenSet, hGen_mem, Set.Subset.rfl⟩
        refine B.subset_mem (fun x hx => ?_) hH_mem
        apply zInvPSet_partial_fraction_mem hP hJP
          (fun p hpJ z hz => AddSubgroup.subset_closure (Or.inr (Set.mem_biUnion hpJ hz)))
          M hM_pos hM_mem (AddSubgroup.subset_closure (Or.inl rfl)) x
        intro p hpP hpJ
        have hpS : p ∈ P \ J := Finset.mem_sdiff.mpr ⟨hpP, hpJ⟩
        have hvx : x.val.den.factorization p ≤ Np p hpS := by
          by_contra hgt
          exact hNp p hpS x hx (((hP p hpP).pow_dvd_iff_le_factorization x.val.den_nz).mpr (by omega))
        have hvM : Np p hpS ≤ M.factorization p := by
          have hdvd : p ^ Np p hpS ∣ M :=
            Finset.dvd_prod_of_mem (fun q : {q // q ∈ P \ J} => q.val ^ Np q.val q.property)
              (Finset.mem_attach (P \ J) ⟨p, hpS⟩)
          exact ((hP p hpP).pow_dvd_iff_le_factorization (Nat.ne_of_gt hM_pos)).mp hdvd
        exact le_trans hvx hvM
    refine ⟨J, ⟨hJP, hBeq⟩, ?_⟩
    rintro J' ⟨hJ'P, hB'eq⟩
    ext p
    constructor
    · intro hpJ'
      have hpP : p ∈ P := hJ'P hpJ'
      have h1 : zInvSingleSet P p ∈ (primeBorn P J' hP).sets := (hsingle_mem_iff J' p hJ'P hpP).mpr hpJ'
      have h2 : zInvSingleSet P p ∈ B.sets := by rw [hB'eq]; exact h1
      exact Finset.mem_filter.mpr ⟨hpP, h2⟩
    · intro hpJ
      have hpP : p ∈ P := hJP hpJ
      have h1 : zInvSingleSet P p ∈ B.sets := (Finset.mem_filter.mp hpJ).2
      have h2 : zInvSingleSet P p ∈ (primeBorn P J' hP).sets := by rw [← hB'eq]; exact h1
      exact (hsingle_mem_iff J' p hJ'P hpP).mp h2
  · intro J₁ J₂ hJ₁ hJ₂
    constructor
    · intro hsub S hS p hpP hpJ₂
      exact hS p hpP (fun h => hpJ₂ (hsub h))
    · intro hsub p hpJ₁
      have hpP : p ∈ P := hJ₁ hpJ₁
      have h1 : zInvSingleSet P p ∈ (primeBorn P J₁ hP).sets := (hsingle_mem_iff J₁ p hJ₁ hpP).mpr hpJ₁
      exact (hsingle_mem_iff J₂ p hJ₂ hpP).mp (hsub h1)

/-- Helper: `factorization p` equivalence with `ℚ_[p]` norm bound on `ZInvPSet P`. -/
private theorem zInvPSet_norm_le_iff {P : Finset ℕ} {p : ℕ} [hp : Fact p.Prime] (x : ZInvPSet P) (N : ℕ) :
    ‖(x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ N ↔ ¬ (p ^ (N + 1) ∣ x.val.den) := by
  constructor
  · intro hle hdvd
    have hcop : Nat.Coprime x.val.num.natAbs x.val.den := x.val.reduced
    have hnotp : ¬ (p ∣ x.val.num.natAbs) := fun hpn =>
      hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero N)) hdvd))
    have hnum_norm : ‖(x.val.num : ℚ_[p])‖ = 1 := by
      have hnat : ‖(x.val.num.natAbs : ℚ_[p])‖ = 1 :=
        Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hnotp)
      have hcast : ‖(x.val.num : ℚ_[p])‖ = ‖(x.val.num.natAbs : ℚ_[p])‖ := by
        rcases Int.natAbs_eq x.val.num with h | h
        · conv_lhs => rw [h]
          simp
        · conv_lhs => rw [h]
          simp
      exact hcast.trans hnat
    rw [rat_cast_padic_eq_num_div_den, norm_div, hnum_norm,
        padic_norm_natCast_eq_factorization x.val.den_nz,
        zpow_neg, zpow_natCast, div_inv_eq_mul, one_mul] at hle
    have hval_ge : N + 1 ≤ x.val.den.factorization p :=
      (hp.out.pow_dvd_iff_le_factorization x.val.den_nz).mp hdvd
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hgt : (p : ℝ) ^ N < (p : ℝ) ^ (x.val.den.factorization p) := (pow_lt_pow_iff_right₀ hp1).mpr (by omega)
    linarith
  · intro hnot
    have hv : x.val.den.factorization p ≤ N := by
      by_contra hgt; exact hnot ((hp.out.pow_dvd_iff_le_factorization x.val.den_nz).mpr (by omega))
    rw [rat_cast_padic_eq_num_div_den, norm_div,
        padic_norm_natCast_eq_factorization x.val.den_nz, zpow_neg, zpow_natCast, div_inv_eq_mul]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp.out.one_lt
    calc ‖(x.val.num : ℚ_[p])‖ * (p : ℝ) ^ (x.val.den.factorization p)
        ≤ 1 * (p : ℝ) ^ N := mul_le_mul (Padic.norm_int_le_one x.val.num) (pow_le_pow_right₀ hp1 hv)
          (by positivity) zero_le_one
      _ = (p : ℝ) ^ N := one_mul _

/-- Helper: `padic_defect_zsmul` on `ZInvPSet P` for any prime `p`. -/
private theorem zInvPSet_padic_defect_zsmul {P : Finset ℕ} {p : ℕ} [hp : Fact p.Prime]
    (f : ZInvPSet P → ZInvPSet P) (N : ℕ)
    (hdef : ∀ x y : ZInvPSet P, ‖((f (x + y) - f x - f y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N) :
    ∀ (m : ℤ) (x : ZInvPSet P), ‖((f (m • x) - m • f x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
  have hval_nsmul : ∀ (n : ℕ) (x : ZInvPSet P), (n • x).val = (n : ℚ) * x.val := by
    intro n x; induction n with
    | zero => simp
    | succ k ih => rw [succ_nsmul]; change (k • x).val + x.val = _; rw [ih]; push_cast; ring
  have hval_zsmul : ∀ (m : ℤ) (x : ZInvPSet P), (m • x).val = (m : ℚ) * x.val := by
    intro m x; cases m with
    | ofNat n => exact hval_nsmul n x
    | negSucc n => rw [negSucc_zsmul]; change -(((n + 1) • x).val) = _; rw [hval_nsmul]; push_cast; ring
  have hnat : ∀ (n : ℕ) (x : ZInvPSet P), ‖((f (n • x) - n • f x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
    intro n x; induction n with
    | zero =>
      have h0 := hdef 0 0; simp only [zero_add, zero_smul, sub_zero] at h0 ⊢
      have heq : (f 0 - f 0 - f 0).val = -(f 0).val := by
        change (f 0).val - (f 0).val - (f 0).val = -(f 0).val; ring
      rw [heq] at h0; simpa using h0
    | succ k ih =>
      have hstep := hdef (k • x) x
      have hrew : ((f ((k + 1) • x) - (k + 1) • f x).val : ℚ_[p]) =
          ((f (k • x + x) - f (k • x) - f x).val : ℚ_[p]) + ((f (k • x) - k • f x).val : ℚ_[p]) := by
        rw [succ_nsmul x k, succ_nsmul (f x) k]
        have hval : (f (k • x + x) - (k • f x + f x)).val =
            (f (k • x + x) - f (k • x) - f x).val + (f (k • x) - k • f x).val := by
          change (f (k • x + x)).val - ((k • f x).val + (f x).val) =
            ((f (k • x + x)).val - (f (k • x)).val - (f x).val) + ((f (k • x)).val - (k • f x).val); ring
        rw [hval]; push_cast; rfl
      rw [hrew]; exact le_trans (Padic.nonarchimedean _ _) (max_le hstep ih)
  intro m x; cases m with
  | ofNat n => simpa using hnat n x
  | negSucc n =>
    have hf0 : ‖((f 0).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
      have h0 := hdef 0 0; simp only [zero_add] at h0
      have heq : (f 0 - f 0 - f 0).val = -(f 0).val := by
        change (f 0).val - (f 0).val - (f 0).val = -(f 0).val; ring
      rw [heq] at h0; simpa using h0
    have hneg : ∀ y : ZInvPSet P, ‖((f (-y) + f y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
      intro y; have hd := hdef (-y) y; rw [neg_add_cancel] at hd
      have hrew : ((f (-y) + f y).val : ℚ_[p]) = ((f 0).val : ℚ_[p]) - ((f 0 - f (-y) - f y).val : ℚ_[p]) := by
        have hval : (f (-y) + f y).val = (f 0).val - (f 0 - f (-y) - f y).val := by
          change (f (-y)).val + (f y).val = (f 0).val - ((f 0).val - (f (-y)).val - (f y).val); ring
        rw [hval]; push_cast; rfl
      rw [hrew, sub_eq_add_neg]
      exact le_trans (Padic.nonarchimedean _ _) (max_le hf0 (by rw [norm_neg]; exact hd))
    have hrew : ((f (Int.negSucc n • x) - Int.negSucc n • f x).val : ℚ_[p]) =
        ((f ((n + 1) • (-x)) - (n + 1) • f (-x)).val : ℚ_[p]) + ((n + 1 : ℕ) : ℚ_[p]) * ((f (-x) + f x).val : ℚ_[p]) := by
      rw [negSucc_zsmul, negSucc_zsmul, ← smul_neg]
      have hval : (f ((n + 1) • (-x)) - -((n + 1) • f x)).val =
          (f ((n + 1) • (-x)) - (n + 1) • f (-x)).val + ((n + 1 : ℕ) : ℚ) * (f (-x) + f x).val := by
        change (f ((n + 1) • (-x))).val - -(((n + 1) • f x).val) =
          ((f ((n + 1) • (-x))).val - ((n + 1) • f (-x)).val) + ((n + 1 : ℕ) : ℚ) * ((f (-x)).val + (f x).val)
        rw [hval_nsmul, hval_nsmul]; ring
      rw [hval]; push_cast; rfl
    rw [hrew]
    refine le_trans (Padic.nonarchimedean _ _) (max_le (hnat (n + 1) (-x)) ?_)
    rw [norm_mul]
    have hn1 : ‖((n + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (n + 1 : ℤ)
    calc ‖((n + 1 : ℕ) : ℚ_[p])‖ * ‖((f (-x) + f x).val : ℚ_[p])‖
        ≤ 1 * (p : ℝ) ^ N := mul_le_mul hn1 (hneg x) (norm_nonneg _) zero_le_one
      _ = (p : ℝ) ^ N := one_mul _

/-- Helper: Canonical single-prime `p`-adic partial-fraction projection on `ZInvPSet P` followed by
    multiplication by `α : ℚ_[p]`, mapping into `ℤ[1/p] ⊆ ZInvPSet P` with `r`-adic norm `≤ 1` at all `r ≠ p`. -/
private theorem zInvPSet_padic_component_map (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime)
    {p : ℕ} [hp : Fact p.Prime] (hpP : p ∈ P) (α : ℚ_[p]) :
    ∃ (K : ℕ) (g : ZInvPSet P → ZInvPSet P),
      (∀ x : ZInvPSet P, ∀ r : ℕ, r.Prime → r ≠ p → ¬ (r ∣ (g x).val.den)) ∧
      (∀ x y : ZInvPSet P, ‖((g (x + y) - g x - g y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ K) ∧
      (∀ x : ZInvPSet P, ‖((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p])‖ ≤ max ((p : ℝ) ^ K) ‖α‖) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖(p : ℚ_[p]) ^ K * α‖ ≤ 1 := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one (by linarith [norm_nonneg α] : 0 < ‖α‖ + 1))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < (p : ℝ)))
    refine ⟨K, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have hlt : ((p : ℝ) ^ K)⁻¹ * (‖α‖ + 1) < 1 := by
      have := (lt_div_iff₀ (by linarith [norm_nonneg α])).mp hK; rwa [inv_pow] at this
    have hnn : 0 ≤ ((p : ℝ) ^ K)⁻¹ := by positivity
    nlinarith
  let u : ℤ_[p] := ⟨(p : ℚ_[p]) ^ K * α, hK⟩
  have hsplit : ∀ x : ZInvPSet P, ∃ (k : ℕ) (a : ℤ),
      ‖(x.val : ℚ_[p]) - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
    intro x
    let k := x.val.den.factorization p
    rcases Nat.ordProj_dvd x.val.den p with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := fun h0 => x.val.den_nz (by rw [hm, h0, mul_zero])
    have hnotp : ¬ (p ∣ m) := by
      intro hpm
      have h1 : x.val.den.factorization p = k + m.factorization p := by
        conv_lhs => rw [hm]
        rw [Nat.factorization_mul (pow_ne_zero k hp.out.ne_zero) hm_ne, Finsupp.add_apply,
            hp.out.factorization_pow, Finsupp.single_eq_same]
      have h2 : 1 ≤ m.factorization p := (hp.out.dvd_iff_one_le_factorization hm_ne).mp hpm
      omega
    have hcop : Nat.Coprime (p ^ k) m := ((hp.out.coprime_iff_not_dvd).mpr hnotp).pow_left k
    have hbez : (Nat.gcdA (p ^ k) m : ℤ) * ((p ^ k : ℕ) : ℤ) + (Nat.gcdB (p ^ k) m : ℤ) * (m : ℤ) = 1 := by
      have h := Nat.gcd_eq_gcd_ab (p ^ k) m; rw [hcop.gcd_eq_one] at h; push_cast at h ⊢; linarith
    refine ⟨k, x.val.num * Nat.gcdB (p ^ k) m, ?_⟩
    have hrew : (x.val : ℚ_[p]) - ((x.val.num * Nat.gcdB (p ^ k) m : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ k =
        ((x.val.num * Nat.gcdA (p ^ k) m : ℤ) : ℚ_[p]) / (m : ℚ_[p]) := by
      have hq : (x.val : ℚ_[p]) = (x.val.num : ℚ_[p]) / (((p ^ k * m : ℕ) : ℚ_[p])) := by
        rw [rat_cast_padic_eq_num_div_den, hm]
      rw [hq]
      have hpQ : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hmQ : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
      have hbezQ : (Nat.gcdA (p ^ k) m : ℚ_[p]) * (p : ℚ_[p]) ^ k + (Nat.gcdB (p ^ k) m : ℚ_[p]) * (m : ℚ_[p]) = 1 := by
        exact_mod_cast hbez
      push_cast; field_simp [hpQ, hmQ]; linear_combination -(x.val.num : ℚ_[p]) * hbezQ
    rw [hrew, norm_div, Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hnotp), div_one]
    exact Padic.norm_int_le_one _
  choose kx ax hax using hsplit
  let g : ZInvPSet P → ZInvPSet P := fun x =>
    ⟨((((u.appr (kx x) : ℤ) * ax x) % ((p : ℤ) ^ (kx x)) : ℤ) : ℚ) / (p : ℚ) ^ (K + kx x), by
      intro r hr hrP hdvd
      have hden : (((((u.appr (kx x) : ℤ) * ax x) % ((p : ℤ) ^ (kx x)) : ℤ) : ℚ) / (p : ℚ) ^ (K + kx x)).den ∣
          p ^ (K + kx x) := by
        simpa [Nat.cast_pow] using rat_div_nat_den_dvd (((u.appr (kx x) : ℤ) * ax x) % ((p : ℤ) ^ (kx x))) (p ^ (K + kx x))
      have hreq := (Nat.prime_dvd_prime_iff_eq hr hp.out).mp (hr.dvd_of_dvd_pow (dvd_trans hdvd hden))
      exact hrP (hreq ▸ hpP)⟩
  have hg_approx : ∀ x : ZInvPSet P, ‖((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p])‖ ≤ max ((p : ℝ) ^ K) ‖α‖ := by
    intro x
    set k := kx x; set a := ax x
    set q_div : ℤ := ((u.appr k : ℤ) * a) / ((p : ℤ) ^ k)
    have hdiv_mod : (((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) : ℤ) =
        (u.appr k : ℤ) * a - ((p : ℤ) ^ k) * q_div := by
      have := Int.emod_add_mul_ediv ((u.appr k : ℤ) * a) ((p : ℤ) ^ k); linarith
    have h1 : ‖((g x).val : ℚ_[p]) - α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k)‖ ≤ (p : ℝ) ^ K := by
      have hrew : ((g x).val : ℚ_[p]) - α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
          (((u.appr k : ℚ_[p]) - (u : ℚ_[p])) * (a : ℚ_[p])) / (p : ℚ_[p]) ^ (K + k) -
          (q_div : ℚ_[p]) / (p : ℚ_[p]) ^ K := by
        have hgx : ((g x).val : ℚ_[p]) =
            ((((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ (K + k) := by
          dsimp only [g, k, a]; push_cast; rfl
        have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have huval : (u : ℚ_[p]) = (p : ℚ_[p]) ^ K * α := rfl
        rw [hgx, hdiv_mod, huval]; push_cast [pow_add]; field_simp [hpQ]; ring
      rw [hrew, sub_eq_add_neg]
      refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
      · have hspec : u - (u.appr k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := PadicInt.appr_spec k u
        have hu_norm : ‖(u.appr k : ℚ_[p]) - (u : ℚ_[p])‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
          rw [norm_sub_rev]
          have h := (PadicInt.norm_le_pow_iff_mem_span_pow (u - (u.appr k : ℤ_[p])) k).mpr hspec
          rwa [zpow_neg, zpow_natCast] at h
        rw [norm_div, norm_mul, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
        have hpos : (0 : ℝ) < (p : ℝ) ^ (K + k) := pow_pos (Nat.cast_pos.mpr hp.out.pos) (K + k)
        have ha1 : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one a
        have hm1 : ‖(u.appr k : ℚ_[p]) - (u : ℚ_[p])‖ * ‖(a : ℚ_[p])‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
          calc _ ≤ ((p : ℝ) ^ k)⁻¹ * 1 := mul_le_mul hu_norm ha1 (norm_nonneg _) (by positivity)
            _ = ((p : ℝ) ^ k)⁻¹ := mul_one _
        calc _ ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ (K + k) := mul_le_mul_of_nonneg_right hm1 (le_of_lt hpos)
          _ = (p : ℝ) ^ K := by
            rw [pow_add]; have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
            field_simp [hpk]
      · rw [norm_neg, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
        calc ‖(q_div : ℚ_[p])‖ * (p : ℝ) ^ K ≤ 1 * (p : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right (Padic.norm_int_le_one q_div) (by positivity)
          _ = (p : ℝ) ^ K := one_mul _
    have h2 : ‖α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k - (x.val : ℚ_[p]))‖ ≤ ‖α‖ := by
      rw [norm_mul, norm_sub_rev]
      calc ‖α‖ * ‖(x.val : ℚ_[p]) - (a : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ ‖α‖ * 1 :=
            mul_le_mul_of_nonneg_left (hax x) (norm_nonneg _)
        _ = ‖α‖ := mul_one _
    have hcomb : ((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p]) =
        (((g x).val : ℚ_[p]) - α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k)) +
        α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k - (x.val : ℚ_[p])) := by ring
    rw [hcomb]
    exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _)))
  -- Pick K' large enough that max(p^K, ‖α‖) ≤ p^K' so defect is ≤ p^K'
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, max ((p : ℝ) ^ K) ‖α‖ ≤ (p : ℝ) ^ K' := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max ((p : ℝ) ^ K) ‖α‖)
    refine ⟨max K M, ?_⟩
    have hpow : (M : ℝ) ≤ (p : ℝ) ^ max K M := by
      have h1 : M ≤ p ^ max K M := le_trans (le_max_right K M) (le_of_lt (Nat.lt_pow_self hp.out.one_lt))
      exact_mod_cast h1
    linarith
  refine ⟨K', g, ?_, ?_, ?_⟩
  · intro x r hr hrp hdvd
    have hden : (g x).val.den ∣ p ^ (K + kx x) := by
      simpa [g, Nat.cast_pow] using rat_div_nat_den_dvd (((u.appr (kx x) : ℤ) * ax x) % ((p : ℤ) ^ (kx x))) (p ^ (K + kx x))
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).mp (hr.dvd_of_dvd_pow (dvd_trans hdvd hden)))
  · intro x y
    have hrew : ((g (x + y) - g x - g y).val : ℚ_[p]) =
        (((g (x + y)).val : ℚ_[p]) - α * ((x + y).val : ℚ_[p])) -
        (((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p])) -
        (((g y).val : ℚ_[p]) - α * (y.val : ℚ_[p])) := by
      change (((g (x + y)).val - (g x).val - (g y).val : ℚ) : ℚ_[p]) = _
      have hxy : ((x + y).val : ℚ_[p]) = (x.val : ℚ_[p]) + (y.val : ℚ_[p]) := by
        change ((x.val + y.val : ℚ) : ℚ_[p]) = _; push_cast; rfl
      rw [hxy]; push_cast; ring
    rw [hrew, sub_eq_add_neg, sub_eq_add_neg]
    refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
    · refine le_trans (Padic.nonarchimedean _ _) (max_le (le_trans (hg_approx (x + y)) hK') ?_)
      rw [norm_neg]; exact le_trans (hg_approx x) hK'
    · rw [norm_neg]; exact le_trans (hg_approx y) hK'
  · intro x
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp.out.one_lt
    exact le_trans (hg_approx x) (le_trans hK' (le_max_left _ _))

/-- **Stage 5 Theorem A1.2 (Finite-Prime Product Reconstruction on `ℤ[P⁻¹]` — cf. Hermans / Kionke):**
    For any finite set `P` of primes and any `J ⊆ P`,
    `BQEnd (ZInvPSet P) (primeBorn P J hP) ≃+* ∀ p : {p // p ∈ P ∧ p ∉ J}, ℚ_[p.val]`
    (where the empty product `J = P` is the terminal zero ring `Subsingleton`). -/
theorem bqEnd_ZInvPSet_ringEquiv_prod (P J : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Nonempty (BQEnd (ZInvPSet P) (primeBorn P J hP).toGroupBornologyIdeal ≃+*
      ∀ q : {p // p ∈ P ∧ p ∉ J}, @Padic q.val ⟨hP q.val q.property.1⟩) := by
  have : ∀ q : {p // p ∈ P ∧ p ∉ J}, Fact q.val.Prime := fun q => ⟨hP q.val q.property.1⟩
  have hex : ∀ (f : BQMap (ZInvPSet P) (primeBorn P J hP).toGroupBornologyIdeal)
      (q : {p // p ∈ P ∧ p ∉ J}),
      ∃ (β : ℚ_[q.val]) (N : ℕ), ∀ x : ZInvPSet P,
        ‖((f.toFun x).val : ℚ_[q.val]) - β * (x.val : ℚ_[q.val])‖ ≤ (q.val : ℝ) ^ N := by
    intro f q
    rcases f.defect_bounded with ⟨D, hD, hfd⟩
    rcases hD q.val q.property.1 q.property.2 with ⟨N, hN⟩
    have hdef : ∀ x y : ZInvPSet P, ‖((f.toFun (x + y) - f.toFun x - f.toFun y).val : ℚ_[q.val])‖ ≤ (q.val : ℝ) ^ N :=
      fun x y => (zInvPSet_norm_le_iff _ N).mpr (hN _ (hfd x y))
    let invQ : ℕ → ZInvPSet P := fun n => ⟨(1 : ℚ) / (q.val : ℚ) ^ n, zInvPSet_inv_pow_mem P q.property.1 (hP q.val q.property.1) n⟩
    let b : ℕ → ℚ_[q.val] := fun n => (q.val : ℚ_[q.val]) ^ n * ((f.toFun (invQ n)).val : ℚ_[q.val])
    have hval_zsmul : ∀ (m : ℤ) (x : ZInvPSet P), (m • x).val = (m : ℚ) * x.val := by
      intro m x
      have hn : ∀ (n : ℕ) (y : ZInvPSet P), (n • y).val = (n : ℚ) * y.val := by
        intro n y; induction n with
        | zero => simp
        | succ k ih => rw [succ_nsmul]; change (k • y).val + y.val = _; rw [ih]; push_cast; ring
      cases m with
      | ofNat n => exact hn n x
      | negSucc n => rw [negSucc_zsmul]; change -(((n + 1) • x).val) = _; rw [hn]; push_cast; ring
    have hb_step : ∀ {m n : ℕ}, m ≤ n → ‖b m - b n‖ ≤ (q.val : ℝ) ^ N / (q.val : ℝ) ^ m := by
      intro m n hmn
      have hsm : ((q.val ^ (n - m) : ℕ) : ℤ) • invQ n = invQ m := by
        ext; rw [hval_zsmul]
        change (((q.val ^ (n - m) : ℕ) : ℤ) : ℚ) * ((1 : ℚ) / (q.val : ℚ) ^ n) = (1 : ℚ) / (q.val : ℚ) ^ m
        have hq0 : (q.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hP q.val q.property.1).ne_zero
        have hpow : (q.val : ℚ) ^ n = (q.val : ℚ) ^ m * (q.val : ℚ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        push_cast [hpow]; field_simp [hq0]
      have hz := zInvPSet_padic_defect_zsmul (p := q.val) f.toFun N hdef ((q.val ^ (n - m) : ℕ) : ℤ) (invQ n)
      rw [hsm] at hz
      have hrew : b m - b n = (q.val : ℚ_[q.val]) ^ m *
          ((f.toFun (invQ m) - ((q.val ^ (n - m) : ℕ) : ℤ) • f.toFun (invQ n)).val : ℚ_[q.val]) := by
        dsimp only [b]
        have hpow : (q.val : ℚ_[q.val]) ^ n = (q.val : ℚ_[q.val]) ^ m * (q.val : ℚ_[q.val]) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        rw [hpow]
        have hval : (f.toFun (invQ m) - ((q.val ^ (n - m) : ℕ) : ℤ) • f.toFun (invQ n)).val =
            (f.toFun (invQ m)).val - ((q.val : ℚ) ^ (n - m)) * (f.toFun (invQ n)).val := by
          change (f.toFun (invQ m)).val - (((q.val ^ (n - m) : ℕ) : ℤ) • f.toFun (invQ n)).val = _
          rw [hval_zsmul]; push_cast; rfl
        rw [hval]; push_cast; ring
      rw [hrew, norm_mul, norm_pow, Padic.norm_p, inv_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hb_cauchy : CauchySeq b := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have hqN : (0 : ℝ) < (q.val : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr (hP q.val q.property.1).pos) N
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hqN)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hP q.val q.property.1).one_lt : (1 : ℝ) < (q.val : ℝ)))
      refine ⟨M, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm]
      calc ‖b m - b n‖ ≤ (q.val : ℝ) ^ N / (q.val : ℝ) ^ m := hb_step hmn
        _ = ((q.val : ℝ)⁻¹) ^ m * (q.val : ℝ) ^ N := by rw [inv_pow, div_eq_inv_mul]
        _ ≤ ((q.val : ℝ)⁻¹) ^ M * (q.val : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
              (le_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hP q.val q.property.1).one_lt))) hm) (le_of_lt hqN)
        _ < ε := (lt_div_iff₀ hqN).mp hM
    obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete hb_cauchy
    refine ⟨β, N, fun x => ?_⟩
    -- Write x.val.den = q^k * m with q ∤ m ⇒ ‖m‖_q = 1!
    let k := x.val.den.factorization q.val
    rcases Nat.ordProj_dvd x.val.den q.val with ⟨m, hm⟩
    have hm_ne : m ≠ 0 := fun h0 => x.val.den_nz (by rw [hm, h0, mul_zero])
    have hnotq : ¬ (q.val ∣ m) := by
      intro hqm
      have h1 : x.val.den.factorization q.val = k + m.factorization q.val := by
        conv_lhs => rw [hm]
        rw [Nat.factorization_mul (pow_ne_zero k (hP q.val q.property.1).ne_zero) hm_ne, Finsupp.add_apply,
            (hP q.val q.property.1).factorization_pow, Finsupp.single_eq_same]
      have h2 : 1 ≤ m.factorization q.val := ((hP q.val q.property.1).dvd_iff_one_le_factorization hm_ne).mp hqm
      omega
    have hm_unit : ‖(m : ℚ_[q.val])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr ((hP q.val q.property.1).coprime_iff_not_dvd.mpr hnotq)
    -- m • x = x.val.num • (invQ k)!
    have hmx : (m : ℤ) • x = x.val.num • invQ k := by
      ext; rw [hval_zsmul, hval_zsmul]
      change (m : ℚ) * x.val = (x.val.num : ℚ) * ((1 : ℚ) / (q.val : ℚ) ^ k)
      have hxq : x.val = (x.val.num : ℚ) / ((q.val ^ k * m : ℕ) : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den x.val, hm]
      conv_lhs => rw [hxq]
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
      have hqQ : (q.val : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (hP q.val q.property.1).ne_zero)
      push_cast; field_simp [hmQ, hqQ]
    have hstep1 := zInvPSet_padic_defect_zsmul (p := q.val) f.toFun N hdef (m : ℤ) x
    have hstep2 := zInvPSet_padic_defect_zsmul (p := q.val) f.toFun N hdef x.val.num (invQ k)
    rw [hmx] at hstep1
    have hbk : ‖b k - β‖ ≤ (q.val : ℝ) ^ N / (q.val : ℝ) ^ k :=
      le_of_tendsto ((tendsto_const_nhds.sub hβ).norm) (eventually_atTop.mpr ⟨k, fun n hn => hb_step hn⟩)
    have hstep3 : ‖(x.val.num : ℚ_[q.val]) * ((f.toFun (invQ k)).val : ℚ_[q.val]) -
        β * ((x.val.num : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ k)‖ ≤ (q.val : ℝ) ^ N := by
      have hqQ : (q.val : ℚ_[q.val]) ≠ 0 := Nat.cast_ne_zero.mpr (hP q.val q.property.1).ne_zero
      have hrew : (x.val.num : ℚ_[q.val]) * ((f.toFun (invQ k)).val : ℚ_[q.val]) -
          β * ((x.val.num : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ k) =
          (x.val.num : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ k * (b k - β) := by
        dsimp only [b]; field_simp [hqQ]
      rw [hrew, norm_mul, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      have hqk : (q.val : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (hP q.val q.property.1).ne_zero)
      calc ‖(x.val.num : ℚ_[q.val])‖ * (q.val : ℝ) ^ k * ‖b k - β‖
          ≤ 1 * (q.val : ℝ) ^ k * ((q.val : ℝ) ^ N / (q.val : ℝ) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (Padic.norm_int_le_one _) (by positivity)) hbk
              (norm_nonneg _) (by positivity)
        _ = (q.val : ℝ) ^ N := by field_simp [hqk]
    -- Multiply ‖f(x) - β x‖_q by ‖m‖_q = 1!
    have hmul_eq : (m : ℚ_[q.val]) * (((f.toFun x).val : ℚ_[q.val]) - β * (x.val : ℚ_[q.val])) =
        -((f.toFun (x.val.num • invQ k) - (m : ℤ) • f.toFun x).val : ℚ_[q.val]) +
        ((f.toFun (x.val.num • invQ k) - x.val.num • f.toFun (invQ k)).val : ℚ_[q.val]) +
        ((x.val.num : ℚ_[q.val]) * ((f.toFun (invQ k)).val : ℚ_[q.val]) -
          β * ((x.val.num : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ k)) := by
      have hmx_val : (m : ℚ_[q.val]) * (x.val : ℚ_[q.val]) = (x.val.num : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ k := by
        have h1 : (((m : ℤ) • x).val : ℚ_[q.val]) = ((x.val.num • invQ k).val : ℚ_[q.val]) := by rw [hmx]
        rw [hval_zsmul, hval_zsmul] at h1
        simpa [invQ, one_div, div_eq_mul_inv] using h1
      have hv1 : ((f.toFun (x.val.num • invQ k) - (m : ℤ) • f.toFun x).val : ℚ_[q.val]) =
          ((f.toFun (x.val.num • invQ k)).val : ℚ_[q.val]) - (m : ℚ_[q.val]) * ((f.toFun x).val : ℚ_[q.val]) := by
        change (((f.toFun _).val - ((m : ℤ) • f.toFun x).val : ℚ) : ℚ_[q.val]) = _
        rw [hval_zsmul]; push_cast; ring
      have hv2 : ((f.toFun (x.val.num • invQ k) - x.val.num • f.toFun (invQ k)).val : ℚ_[q.val]) =
          ((f.toFun (x.val.num • invQ k)).val : ℚ_[q.val]) - (x.val.num : ℚ_[q.val]) * ((f.toFun (invQ k)).val : ℚ_[q.val]) := by
        change (((f.toFun _).val - (x.val.num • f.toFun (invQ k)).val : ℚ) : ℚ_[q.val]) = _
        rw [hval_zsmul]; push_cast; ring
      rw [hv1, hv2, mul_sub, ← mul_assoc, mul_comm (m : ℚ_[q.val]) β, mul_assoc, hmx_val]; ring
    have hnorm_mul : ‖(m : ℚ_[q.val]) * (((f.toFun x).val : ℚ_[q.val]) - β * (x.val : ℚ_[q.val]))‖ ≤ (q.val : ℝ) ^ N := by
      rw [hmul_eq]
      refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ hstep3)
      refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ hstep2)
      rw [norm_neg]; exact hstep1
    rwa [norm_mul, hm_unit, one_mul] at hnorm_mul
  choose pslope hpN hpbd using hex
  have hpslope_unique : ∀ (f : BQMap (ZInvPSet P) (primeBorn P J hP).toGroupBornologyIdeal)
      (q : {p // p ∈ P ∧ p ∉ J}) (γ : ℚ_[q.val]) (C : ℝ),
      (∀ x : ZInvPSet P, ‖((f.toFun x).val : ℚ_[q.val]) - γ * (x.val : ℚ_[q.val])‖ ≤ C) →
      pslope f q = γ := by
    intro f q γ C hγ
    by_contra hne
    have hpos : 0 < ‖pslope f q - γ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let Bmax : ℝ := max ((q.val : ℝ) ^ hpN f q) C
    have hBpos : 0 < Bmax + 1 := by
      have h1 : (0 : ℝ) < (q.val : ℝ) ^ hpN f q := pow_pos (Nat.cast_pos.mpr (hP q.val q.property.1).pos) _
      linarith [le_max_left ((q.val : ℝ) ^ hpN f q) C]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hBpos)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hP q.val q.property.1).one_lt : (1 : ℝ) < (q.val : ℝ)))
    let x0 : ZInvPSet P := ⟨(1 : ℚ) / (q.val : ℚ) ^ n, zInvPSet_inv_pow_mem P q.property.1 (hP q.val q.property.1) n⟩
    have h1 := hpbd f q x0; have h2 := hγ x0
    have hdiff : (pslope f q - γ) * ((1 : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ n) =
        (((f.toFun x0).val : ℚ_[q.val]) - γ * (x0.val : ℚ_[q.val])) -
        (((f.toFun x0).val : ℚ_[q.val]) - pslope f q * (x0.val : ℚ_[q.val])) := by
      have hx0 : (x0.val : ℚ_[q.val]) = (1 : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ n := by
        change (((1 : ℚ) / (q.val : ℚ) ^ n : ℚ) : ℚ_[q.val]) = _; push_cast; rfl
      rw [hx0]; ring
    have hbd : ‖(pslope f q - γ) * ((1 : ℚ_[q.val]) / (q.val : ℚ_[q.val]) ^ n)‖ ≤ Bmax := by
      rw [hdiff, sub_eq_add_neg]
      exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans h2 (le_max_right _ _))
        (by rw [norm_neg]; exact le_trans h1 (le_max_left _ _)))
    rw [norm_mul, norm_div, norm_one, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul, one_mul] at hbd
    have hlt : ((q.val : ℝ) ^ n)⁻¹ * (Bmax + 1) < ‖pslope f q - γ‖ := by
      have := (lt_div_iff₀ hBpos).mp hn; rwa [inv_pow] at this
    have hqk_pos : (0 : ℝ) < (q.val : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (hP q.val q.property.1).pos) n
    have hlt2 : Bmax + 1 < ‖pslope f q - γ‖ * (q.val : ℝ) ^ n := by
      have := mul_lt_mul_of_pos_left hlt hqk_pos
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hqk_pos), one_mul, mul_comm ((q.val : ℝ) ^ n)] at this
    linarith
  let Φ : BQEnd (ZInvPSet P) (primeBorn P J hP).toGroupBornologyIdeal →
      ∀ q : {p // p ∈ P ∧ p ∉ J}, ℚ_[q.val] :=
    Quotient.lift pslope fun f g hfg => by
      funext q
      rcases hfg with ⟨D, hD, hdiff⟩
      rcases hD q.val q.property.1 q.property.2 with ⟨L, hL⟩
      refine hpslope_unique f q (pslope g q) (max ((q.val : ℝ) ^ L) ((q.val : ℝ) ^ hpN g q)) fun x => ?_
      have h1 : ‖((f.toFun x).val : ℚ_[q.val]) - ((g.toFun x).val : ℚ_[q.val])‖ ≤ (q.val : ℝ) ^ L := by
        simpa [sub_eq_add_neg] using (zInvPSet_norm_le_iff (p := q.val) _ L).mpr (hL _ (hdiff x))
      have hrew : ((f.toFun x).val : ℚ_[q.val]) - pslope g q * (x.val : ℚ_[q.val]) =
          (((f.toFun x).val : ℚ_[q.val]) - ((g.toFun x).val : ℚ_[q.val])) +
          (((g.toFun x).val : ℚ_[q.val]) - pslope g q * (x.val : ℚ_[q.val])) := by ring
      rw [hrew]
      exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans h1 (le_max_left _ _))
        (le_trans (hpbd g q x) (le_max_right _ _)))
  let Φhom : BQEnd (ZInvPSet P) (primeBorn P J hP).toGroupBornologyIdeal →+*
      ∀ q : {p // p ∈ P ∧ p ∉ J}, ℚ_[q.val] :=
    { toFun := Φ
      map_one' := by
        funext q; change pslope (BQMap.id _) q = 1
        exact hpslope_unique (BQMap.id _) q 1 0 fun x => by simp [BQMap.id]
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun g f => by
        funext q; change pslope (BQMap.comp g f) q = pslope g q * pslope f q
        refine hpslope_unique (BQMap.comp g f) q (pslope g q * pslope f q)
          (max ((q.val : ℝ) ^ hpN g q) (‖pslope g q‖ * (q.val : ℝ) ^ hpN f q)) fun x => ?_
        have hrew : (((BQMap.comp g f).toFun x).val : ℚ_[q.val]) - pslope g q * pslope f q * (x.val : ℚ_[q.val]) =
            (((g.toFun (f.toFun x)).val : ℚ_[q.val]) - pslope g q * ((f.toFun x).val : ℚ_[q.val])) +
            pslope g q * (((f.toFun x).val : ℚ_[q.val]) - pslope f q * (x.val : ℚ_[q.val])) := by
          change ((g.toFun (f.toFun x)).val : ℚ_[q.val]) - _ = _; ring
        rw [hrew]
        refine le_trans (Padic.nonarchimedean _ _) (max_le (le_trans (hpbd g q (f.toFun x)) (le_max_left _ _)) ?_)
        rw [norm_mul]
        exact le_trans (mul_le_mul_of_nonneg_left (hpbd f q x) (norm_nonneg _)) (le_max_right _ _)
      map_zero' := by
        funext q; change pslope (BQMap.zero _) q = 0
        exact hpslope_unique (BQMap.zero _) q 0 0 fun x => by simp [BQMap.zero]
      map_add' := fun a b => Quotient.inductionOn₂ a b fun f g => by
        funext q; change pslope (BQMap.add f g) q = pslope f q + pslope g q
        refine hpslope_unique (BQMap.add f g) q (pslope f q + pslope g q)
          (max ((q.val : ℝ) ^ hpN f q) ((q.val : ℝ) ^ hpN g q)) fun x => ?_
        have hrew : (((BQMap.add f g).toFun x).val : ℚ_[q.val]) - (pslope f q + pslope g q) * (x.val : ℚ_[q.val]) =
            (((f.toFun x).val : ℚ_[q.val]) - pslope f q * (x.val : ℚ_[q.val])) +
            (((g.toFun x).val : ℚ_[q.val]) - pslope g q * (x.val : ℚ_[q.val])) := by
          change (((f.toFun x).val + (g.toFun x).val : ℚ) : ℚ_[q.val]) - _ = _; push_cast; ring
        rw [hrew]
        exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans (hpbd f q x) (le_max_left _ _))
          (le_trans (hpbd g q x) (le_max_right _ _))) }
  have hΦ_inj : Function.Injective Φhom := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun f g hfg => Quotient.sound ?_) hab
    refine ⟨Set.range (fun x => f.toFun x - g.toFun x), ?_, fun x => ⟨x, rfl⟩⟩
    intro p hpP hpJ
    have : Fact p.Prime := ⟨hP p hpP⟩
    let q : {p // p ∈ P ∧ p ∉ J} := ⟨p, hpP, hpJ⟩
    have hpeq : pslope f q = pslope g q := congrFun hfg q
    refine ⟨max (hpN f q) (hpN g q), ?_⟩
    rintro _ ⟨x, rfl⟩
    apply (zInvPSet_norm_le_iff (p := p) _ _).mp
    have h1 := hpbd f q x; rw [hpeq] at h1
    have h2 := hpbd g q x
    have hrew : ((f.toFun x - g.toFun x).val : ℚ_[p]) =
        (((f.toFun x).val : ℚ_[p]) - pslope g q * (x.val : ℚ_[p])) -
        (((g.toFun x).val : ℚ_[p]) - pslope g q * (x.val : ℚ_[p])) := by
      change (((f.toFun x).val - (g.toFun x).val : ℚ) : ℚ_[p]) = _; push_cast; ring
    rw [hrew, sub_eq_add_neg]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt (hP p hpP).one_lt
    exact le_trans (Padic.nonarchimedean _ _)
      (max_le (le_trans h1 (pow_le_pow_right₀ hp1 (le_max_left _ _)))
        (by rw [norm_neg]; exact le_trans h2 (pow_le_pow_right₀ hp1 (le_max_right _ _))))
  have hΦ_surj : Function.Surjective Φhom := by
    intro α
    classical
    have hcomp : ∀ q : {p // p ∈ P ∧ p ∉ J},
        ∃ (K : ℕ) (g : ZInvPSet P → ZInvPSet P),
          (∀ x : ZInvPSet P, ∀ r : ℕ, r.Prime → r ≠ q.val → ¬ (r ∣ (g x).val.den)) ∧
          (∀ x y : ZInvPSet P, ‖((g (x + y) - g x - g y).val : ℚ_[q.val])‖ ≤ (q.val : ℝ) ^ K) ∧
          (∀ x : ZInvPSet P, ‖((g x).val : ℚ_[q.val]) - α q * (x.val : ℚ_[q.val])‖ ≤ max ((q.val : ℝ) ^ K) ‖α q‖) :=
      fun q => zInvPSet_padic_component_map P hP q.property.1 (α q)
    choose Kq gq hgq_den hgq_def hgq_app using hcomp
    let embPJ : {x // x ∈ P \ J} ↪ {p // p ∈ P ∧ p ∉ J} :=
      ⟨fun z => ⟨z.val, (Finset.mem_sdiff.mp z.property).1, (Finset.mem_sdiff.mp z.property).2⟩,
       fun a b h => Subtype.ext (congrArg (fun u : {p // p ∈ P ∧ p ∉ J} => u.val) h)⟩
    let S_idx : Finset {p // p ∈ P ∧ p ∉ J} := (P \ J).attach.map embPJ
    have hS_univ : ∀ q : {p // p ∈ P ∧ p ∉ J}, q ∈ S_idx := by
      intro q
      refine Finset.mem_map.mpr ⟨⟨q.val, Finset.mem_sdiff.mpr q.property⟩, Finset.mem_attach _ _, rfl⟩
    let gsum : ZInvPSet P → ZInvPSet P := fun x => ∑ q ∈ S_idx, gq q x
    have hgsum_app : ∀ (q : {p // p ∈ P ∧ p ∉ J}) (x : ZInvPSet P),
        ‖((gsum x).val : ℚ_[q.val]) - α q * (x.val : ℚ_[q.val])‖ ≤ max (max ((q.val : ℝ) ^ Kq q) ‖α q‖) 1 := by
      intro q x
      have hval_sum : ∀ (T : Finset {p // p ∈ P ∧ p ∉ J}),
          ((∑ r ∈ T, gq r x).val : ℚ_[q.val]) = ∑ r ∈ T, ((gq r x).val : ℚ_[q.val]) := by
        intro T; induction T using Finset.induction_on with
        | empty => simp
        | @insert r T' hr ih =>
          rw [Finset.sum_insert hr, Finset.sum_insert hr]
          have hadd : ((gq r x + ∑ t ∈ T', gq t x).val : ℚ_[q.val]) =
              ((gq r x).val : ℚ_[q.val]) + ((∑ t ∈ T', gq t x).val : ℚ_[q.val]) := by
            change (((gq r x).val + (∑ t ∈ T', gq t x).val : ℚ) : ℚ_[q.val]) = _; push_cast; rfl
          rw [hadd, ih]
      have hother : ∀ (T : Finset {p // p ∈ P ∧ p ∉ J}), (∀ r ∈ T, r ≠ q) →
          ‖∑ r ∈ T, ((gq r x).val : ℚ_[q.val])‖ ≤ 1 := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert r T' hr ih =>
          intro hne
          rw [Finset.sum_insert hr]
          have hr_ne : q.val ≠ r.val := fun h => hne r (Finset.mem_insert_self r T') (by ext; exact h.symm)
          have hr1 : ‖((gq r x).val : ℚ_[q.val])‖ ≤ 1 := by
            have := (zInvPSet_norm_le_iff (p := q.val) (gq r x) 0).mpr (by
              simpa using hgq_den r x q.val (hP q.val q.property.1) hr_ne)
            simpa using this
          exact le_trans (Padic.nonarchimedean _ _) (max_le hr1 (ih fun t ht => hne t (Finset.mem_insert_of_mem ht)))
      have hsplit_sum : ((gsum x).val : ℚ_[q.val]) - α q * (x.val : ℚ_[q.val]) =
          (((gq q x).val : ℚ_[q.val]) - α q * (x.val : ℚ_[q.val])) +
          ∑ r ∈ S_idx.erase q, ((gq r x).val : ℚ_[q.val]) := by
        dsimp only [gsum]
        rw [hval_sum S_idx, ← Finset.add_sum_erase S_idx _ (hS_univ q)]; ring
      rw [hsplit_sum]
      exact le_trans (Padic.nonarchimedean _ _)
        (max_le (le_trans (hgq_app q x) (le_max_left _ _))
          (le_trans (hother (S_idx.erase q) fun r hr => (Finset.mem_erase.mp hr).1) (le_max_right _ _)))
    let gm : BQMap (ZInvPSet P) (primeBorn P J hP).toGroupBornologyIdeal :=
      { toFun := gsum
        bornologous := fun {S} hS p hpP hpJ => by
          have : Fact p.Prime := ⟨hP p hpP⟩
          let q : {p // p ∈ P ∧ p ∉ J} := ⟨p, hpP, hpJ⟩
          rcases hS p hpP hpJ with ⟨Ns, hNs⟩
          let C := max (max ((p : ℝ) ^ Kq q) ‖α q‖) 1
          obtain ⟨M, hM⟩ := exists_nat_gt (max C (‖α q‖ * (p : ℝ) ^ Ns))
          have hpow : max C (‖α q‖ * (p : ℝ) ^ Ns) ≤ (p : ℝ) ^ M := by
            have h1 : (M : ℝ) ≤ (p : ℝ) ^ M := by exact_mod_cast le_of_lt (Nat.lt_pow_self (hP p hpP).one_lt)
            linarith
          refine ⟨M, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          apply (zInvPSet_norm_le_iff (p := p) (gsum x) M).mp
          have hx_n : ‖(x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ Ns := (zInvPSet_norm_le_iff (p := p) x Ns).mpr (hNs x hx)
          have hrew : ((gsum x).val : ℚ_[p]) = (((gsum x).val : ℚ_[p]) - α q * (x.val : ℚ_[p])) + α q * (x.val : ℚ_[p]) := by ring
          rw [hrew]
          refine le_trans (Padic.nonarchimedean _ _) (le_trans (max_le
            (le_trans (hgsum_app q x) (le_max_left _ _))
            (le_trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hx_n (norm_nonneg _)) (le_max_right _ _))) hpow)
        defect_bounded := by
          refine ⟨Set.range (fun z : ZInvPSet P × ZInvPSet P => gsum (z.1 + z.2) - gsum z.1 - gsum z.2), ?_,
            fun x y => ⟨(x, y), rfl⟩⟩
          intro p hpP hpJ
          have : Fact p.Prime := ⟨hP p hpP⟩
          let q : {p // p ∈ P ∧ p ∉ J} := ⟨p, hpP, hpJ⟩
          let C := max (max ((p : ℝ) ^ Kq q) ‖α q‖) 1
          obtain ⟨M, hM⟩ := exists_nat_gt C
          have hpow : C ≤ (p : ℝ) ^ M := by
            have h1 : (M : ℝ) ≤ (p : ℝ) ^ M := by exact_mod_cast le_of_lt (Nat.lt_pow_self (hP p hpP).one_lt)
            linarith
          refine ⟨M, ?_⟩
          rintro _ ⟨⟨x, y⟩, rfl⟩
          apply (zInvPSet_norm_le_iff (p := p) _ M).mp
          have hrew : ((gsum (x + y) - gsum x - gsum y).val : ℚ_[p]) =
              (((gsum (x + y)).val : ℚ_[p]) - α q * ((x + y).val : ℚ_[p])) -
              (((gsum x).val : ℚ_[p]) - α q * (x.val : ℚ_[p])) -
              (((gsum y).val : ℚ_[p]) - α q * (y.val : ℚ_[p])) := by
            change (((gsum (x + y)).val - (gsum x).val - (gsum y).val : ℚ) : ℚ_[p]) = _
            have hxy : ((x + y).val : ℚ_[p]) = (x.val : ℚ_[p]) + (y.val : ℚ_[p]) := by
              change ((x.val + y.val : ℚ) : ℚ_[p]) = _; push_cast; rfl
            rw [hxy]; push_cast; ring
          rw [hrew, sub_eq_add_neg, sub_eq_add_neg]
          refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
          · refine le_trans (Padic.nonarchimedean _ _) (max_le (le_trans (hgsum_app q (x + y)) hpow) ?_)
            rw [norm_neg]; exact le_trans (hgsum_app q x) hpow
          · rw [norm_neg]; exact le_trans (hgsum_app q y) hpow }
    refine ⟨Quotient.mk _ gm, ?_⟩
    funext q
    exact hpslope_unique gm q (α q) (max (max ((q.val : ℝ) ^ Kq q) ‖α q‖) 1) (hgsum_app q)
  exact ⟨RingEquiv.ofBijective Φhom ⟨hΦ_inj, hΦ_surj⟩⟩

/-- **Stage 5 Theorem A1.3 (Rank-1 Functorial Descent Under `J₁ ⊆ J₂` on `ℤ[P⁻¹]`):**
    Contrasting sharply with rank-2 non-descent (`S4-BL-09`), on rank-1 `ZInvPSet P`, every inclusion
    `J₁ ⊆ J₂` canonically induces a ring homomorphism `BQEnd(G_P, B_{J₁}) →+* BQEnd(G_P, B_{J₂})`. -/
theorem primeBorn_inclusion_induces_ringHom (P J₁ J₂ : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hJ : J₁ ⊆ J₂) :
    Nonempty (BQEnd (ZInvPSet P) (primeBorn P J₁ hP).toGroupBornologyIdeal →+*
              BQEnd (ZInvPSet P) (primeBorn P J₂ hP).toGroupBornologyIdeal) := by
  obtain ⟨e1⟩ := bqEnd_ZInvPSet_ringEquiv_prod P J₁ hP
  obtain ⟨e2⟩ := bqEnd_ZInvPSet_ringEquiv_prod P J₂ hP
  let proj : (∀ q : {p // p ∈ P ∧ p ∉ J₁}, @Padic q.val ⟨hP q.val q.property.1⟩) →+*
             (∀ q : {p // p ∈ P ∧ p ∉ J₂}, @Padic q.val ⟨hP q.val q.property.1⟩) :=
    { toFun := fun v q => v ⟨q.val, q.property.1, fun h => q.property.2 (hJ h)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨(e2.symm.toRingHom.comp proj).comp e1.toRingHom⟩

/-- Finite-prime-support covering bornology on `ℚ`: subsets whose denominators use only finitely many primes. -/
def finSuppBornQ : CoveringGroupBornology ℚ where
  sets := {S | ∃ F : Finset ℕ, ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ x.den → p ∈ F}
  zero_mem := ⟨∅, fun x hx p hp hdvd => by
    rw [Set.mem_singleton_iff.mp hx] at hdvd; exact False.elim (hp.not_dvd_one (by simpa using hdvd))⟩
  subset_mem hAB := fun ⟨F, hF⟩ => ⟨F, fun x hx => hF x (hAB hx)⟩
  union_mem := fun ⟨F1, h1⟩ ⟨F2, h2⟩ => ⟨F1 ∪ F2, fun x hx p hp hdvd => by
    rcases hx with hx1 | hx2
    · exact Finset.mem_union_left F2 (h1 x hx1 p hp hdvd)
    · exact Finset.mem_union_right F1 (h2 x hx2 p hp hdvd)⟩
  neg_mem := fun ⟨F, hF⟩ => ⟨F, fun _ ⟨x, hx, hneg⟩ p hp hdvd => by
    rw [← hneg] at hdvd; exact hF x hx p hp (by simpa using hdvd)⟩
  add_mem := fun ⟨F1, h1⟩ ⟨F2, h2⟩ => ⟨F1 ∪ F2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ p hp hdvd => by
    rw [← hsum] at hdvd
    rcases hp.dvd_mul.mp (dvd_trans hdvd (Rat.add_den_dvd a b)) with h | h
    · exact Finset.mem_union_left F2 (h1 a ha p hp h)
    · exact Finset.mem_union_right F1 (h2 b hb p hp h)⟩
  singleton_mem x := ⟨x.den.primeFactors, fun y hy p hp hdvd => by
    rw [Set.mem_singleton_iff.mp hy] at hdvd
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, x.den_nz⟩⟩

/-- **Stage 5 Theorem A1.4 (Sharpness of Finite `P` — Infinite-Prime Counterexample on `ℚ`):**
    On `ℚ` (all primes), `finSuppBornQ` is subgroup-saturated, covering, and contains `ℤ[1/p]` for
    EVERY prime `p`, yet `finSuppBornQ ≠ topBorn ℚ` and `¬ Subsingleton (BQEnd ℚ finSuppBornQ)`. -/
theorem infinite_prime_classification_counterexample :
    subgroupClosure finSuppBornQ.toGroupBornologyIdeal = finSuppBornQ.toGroupBornologyIdeal ∧
    (∀ p : ℕ, p.Prime → ({q : ℚ | ∀ r : ℕ, r.Prime → r ∣ q.den → r = p} ∈ finSuppBornQ.sets)) ∧
    Set.univ ∉ finSuppBornQ.sets ∧
    ¬ Subsingleton (BQEnd ℚ finSuppBornQ.toGroupBornologyIdeal) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext S
    constructor
    · rintro ⟨A, ⟨F, hF⟩, hS⟩
      refine ⟨F, fun x hx => ?_⟩
      let H : AddSubgroup ℚ :=
        { carrier := {q : ℚ | ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ F}
          zero_mem' := fun p hp hdvd => False.elim (hp.not_dvd_one (by simpa using hdvd))
          add_mem' := fun ha hb p hp hdvd => by
            rcases hp.dvd_mul.mp (dvd_trans hdvd (Rat.add_den_dvd _ _)) with h | h
            · exact ha p hp h
            · exact hb p hp h
          neg_mem' := fun ha p hp hdvd => ha p hp (by simpa using hdvd) }
      exact (AddSubgroup.closure_le (K := H)).mpr hF (hS hx)
    · intro hS; exact ⟨S, hS, AddSubgroup.subset_closure⟩
  · intro p _
    exact ⟨{p}, fun x hx r hr hrd => Finset.mem_singleton.mpr (hx r hr hrd)⟩
  · rintro ⟨F, hF⟩
    let M := if h : F.Nonempty then F.max' h + 1 else 2
    obtain ⟨q, hqM, hq_pr⟩ := Nat.exists_infinite_primes M
    have hq_notin : q ∉ F := by
      intro hmem
      have hne : F.Nonempty := ⟨q, hmem⟩
      have hle : q ≤ F.max' hne := Finset.le_max' F q hmem
      have hMeq : M = F.max' hne + 1 := by simp [M, hne]
      omega
    have hden : ((1 : ℚ) / (q : ℚ)).den = q := by
      rw [one_div]; simp [hq_pr.ne_zero]
    exact hq_notin (hF ((1 : ℚ) / (q : ℚ)) trivial q hq_pr (by rw [hden]))
  · intro hsub
    have huniv : Set.univ ∈ finSuppBornQ.sets := (BQEnd.bqEnd_subsingleton_iff _).mp hsub
    rcases huniv with ⟨F, hF⟩
    let M := if h : F.Nonempty then F.max' h + 1 else 2
    obtain ⟨q, hqM, hq_pr⟩ := Nat.exists_infinite_primes M
    have hq_notin : q ∉ F := by
      intro hmem
      have hne : F.Nonempty := ⟨q, hmem⟩
      have hle : q ≤ F.max' hne := Finset.le_max' F q hmem
      have hMeq : M = F.max' hne + 1 := by simp [M, hne]
      omega
    have hden : ((1 : ℚ) / (q : ℚ)).den = q := by
      rw [one_div]; simp [hq_pr.ne_zero]
    exact hq_notin (hF ((1 : ℚ) / (q : ℚ)) trivial q hq_pr (by rw [hden]))

end FinitePrimeClassification

/-! ## Section 2 · Flagship A2: Arbitrary Characteristic `m ≥ 2` & Exact Algebraic Calkin Ring -/

section ArbitraryCharCalkin

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- For every `m ≥ 2`, `pGPlusFinBorn m` on `ℕ →₀ ℤ` is ALREADY subgroup-saturated! -/
theorem pGPlusFinBorn_saturated (m : ℕ) (hm : 2 ≤ m) :
    subgroupClosure (pGPlusFinBorn m).toGroupBornologyIdeal = (pGPlusFinBorn m).toGroupBornologyIdeal := by
  ext S
  constructor
  · rintro ⟨A, ⟨F, hF⟩, hS⟩
    classical
    let I : Finset ℕ := F.biUnion fun f => f.support
    -- Define the subgroup H_I = {x : ℕ →₀ ℤ | ∀ i ∉ I, (m : ℤ) ∣ x i}
    let H : AddSubgroup (ℕ →₀ ℤ) :=
      { carrier := {x | ∀ i ∉ I, (m : ℤ) ∣ x i}
        zero_mem' := fun i _ => dvd_zero _
        add_mem' := fun ha hb i hi => dvd_add (ha i hi) (hb i hi)
        neg_mem' := fun ha i hi => dvd_neg.mpr (ha i hi) }
    have hAH : A ⊆ (H : Set (ℕ →₀ ℤ)) := by
      intro x hx i hi
      rcases hF x hx with ⟨g, f, hf, rfl⟩
      have hfi : f i = 0 := by
        by_contra hnz
        exact hi (Finset.mem_biUnion.mpr ⟨f, hf, Finsupp.mem_support_iff.mpr hnz⟩)
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, nsmul_eq_mul, hfi, add_zero]
      exact dvd_mul_right (m : ℤ) (g i)
    -- Every x ∈ H writes as m • q + r with r supported in I and 0 ≤ r i < m (FINITE set!)
    let RFin : Set (ℕ →₀ ℤ) :=
      (fun (c : I → Fin m) => ∑ i : I, Finsupp.single i.val (c i : ℤ)) '' Set.univ
    have hRFin_finite : RFin.Finite := (Set.finite_univ).image _
    refine ⟨hRFin_finite.toFinset, fun x hx => ?_⟩
    have hxH : x ∈ H := (AddSubgroup.closure_le (K := H)).mpr hAH (hS hx)
    have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
    let q : ℕ →₀ ℤ := x.mapRange (fun z => z / (m : ℤ)) (by simp)
    let r : ℕ →₀ ℤ := x.mapRange (fun z => z % (m : ℤ)) (by simp)
    have hr_supp : ∀ i ∉ I, r i = 0 := by
      intro i hi
      change x i % (m : ℤ) = 0
      exact Int.emod_eq_zero_of_dvd (hxH i hi)
    let c : I → Fin m := fun i =>
      ⟨(x i.val % (m : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (x i.val) (ne_of_gt hm_pos)
        have h2 := Int.emod_lt_of_pos (x i.val) hm_pos
        omega⟩
    have hr_eq : r = ∑ i : I, Finsupp.single i.val (c i : ℤ) := by
      ext j
      rw [finsupp_finset_sum_apply]
      by_cases hj : j ∈ I
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : I)]
        · rw [Finsupp.single_eq_same]
          change x j % (m : ℤ) = ((x j % (m : ℤ)).toNat : ℤ)
          have h1 := Int.emod_nonneg (x j) (ne_of_gt hm_pos)
          omega
        · intro b _ hb
          rw [Finsupp.single_eq_of_ne]
          intro h; exact hb (Subtype.ext h.symm)
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [hr_supp j hj, Finset.sum_eq_zero]
        intro b _
        rw [Finsupp.single_eq_of_ne]
        intro h; exact hj (h ▸ b.property)
    refine ⟨q, r, hRFin_finite.mem_toFinset.mpr ⟨c, trivial, hr_eq.symm⟩, ?_⟩
    ext j
    have hq_j : (m • q) j = (m : ℤ) * (x j / (m : ℤ)) := by
      change (m : ℤ) * q j = _; simp [q]
    have hr_j : r j = x j % (m : ℤ) := Finsupp.mapRange_apply
    change x j = (m • q) j + r j
    rw [hq_j, hr_j]
    have := Int.emod_add_mul_ediv (x j) (m : ℤ)
    linarith
  · intro hS; exact ⟨S, hS, AddSubgroup.subset_closure⟩

/-- **Stage 5 Theorem A2.1 (Arbitrary Characteristic `m ≥ 2` on Torsion-Free `ℕ →₀ ℤ`):** -/
theorem char_m_for_all_m_ge_2 (m : ℕ) (hm : 2 ≤ m) :
    ((1 : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal) ≠ 0) ∧
    ((m : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal) = 0) ∧
    (∀ k : ℕ, 0 < k → k < m → (k : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal) ≠ 0) := by
  have hlt : ∀ k : ℕ, 0 < k → k < m →
      (k : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal) ≠ 0 := by
    intro k hk0 hkm hkzero
    rw [BQEnd.bqEnd_natCast_eq_zero_iff] at hkzero
    rcases hkzero with ⟨F, hF⟩
    let S : Finset ℕ := F.biUnion fun f => f.support
    let n : ℕ := if h : S.Nonempty then S.max' h + 1 else 0
    have hn_notin : n ∉ S := by
      intro hmem; have hne : S.Nonempty := ⟨n, hmem⟩
      have hle := Finset.le_max' S n hmem
      have heq : n = S.max' hne + 1 := by simp [n, hne]
      omega
    have hfn0 : ∀ f ∈ F, f n = 0 := fun f hf => by
      by_contra hnz; exact hn_notin (Finset.mem_biUnion.mpr ⟨f, hf, Finsupp.mem_support_iff.mpr hnz⟩)
    rcases hF _ ⟨Finsupp.single n (1 : ℤ), rfl⟩ with ⟨g, f, hf, heq⟩
    have hcoord := congrArg (fun h : ℕ →₀ ℤ => h n) heq
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, nsmul_eq_mul, mul_one, hfn0 f hf, add_zero] at hcoord
    have hdvdN : m ∣ k := Int.ofNat_dvd.mp ⟨g n, hcoord⟩
    exact absurd (Nat.le_of_dvd hk0 hdvdN) (by omega)
  refine ⟨by simpa using hlt 1 zero_lt_one (by omega), ?_, hlt⟩
  rw [BQEnd.bqEnd_natCast_eq_zero_iff]
  exact ⟨{0}, by rintro _ ⟨g, rfl⟩; exact ⟨g, 0, by simp, by simp⟩⟩

/-- Bounded-row-support (finite-rank) equivalence on `End_Ab(ℕ →₀ ZMod m)`. -/
def CalkinEquiv (m : ℕ) (S T : (ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m)) : Prop :=
  ∃ N : ℕ, ∀ (x : ℕ →₀ ZMod m) (i : ℕ), N ≤ i → S x i = T x i

def calkinSetoid (m : ℕ) : Setoid ((ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m)) where
  r := CalkinEquiv m
  iseqv :=
    ⟨fun _ => ⟨0, fun _ _ _ => rfl⟩,
     fun ⟨N, hN⟩ => ⟨N, fun x i hi => (hN x i hi).symm⟩,
     fun ⟨N1, h1⟩ ⟨N2, h2⟩ => ⟨max N1 N2, fun x i hi =>
       (h1 x i (le_trans (le_max_left _ _) hi)).trans (h2 x i (le_trans (le_max_right _ _) hi))⟩⟩

/-- The algebraic Calkin ring `End_Ab(ℕ →₀ ZMod m) / FiniteRankIdeal m` (cf. Calkin 1941). -/
def CalkinRing (m : ℕ) : Type := Quotient (calkinSetoid m)

namespace CalkinRing

theorem calkin_comp_congr {m : ℕ} [NeZero m] {S₁ S₂ T₁ T₂ : (ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m)}
    (hS : CalkinEquiv m S₁ S₂) (hT : CalkinEquiv m T₁ T₂) :
    CalkinEquiv m (S₁.comp T₁) (S₂.comp T₂) := by
  rcases hS with ⟨NS, hNS⟩
  rcases hT with ⟨NT, hNT⟩
  let suppFin : Finset ℕ := (Finset.range NT).biUnion fun j => (S₂ (Finsupp.single j 1)).support
  let N0 : ℕ := max NS (if h : suppFin.Nonempty then suppFin.max' h + 1 else 0)
  refine ⟨N0, fun x i hi => ?_⟩
  have hiS : NS ≤ i := le_trans (le_max_left _ _) hi
  have hiFin : ∀ j < NT, (S₂ (Finsupp.single j 1)) i = 0 := by
    intro j hj
    by_contra hnz
    have hmem : i ∈ suppFin := Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finsupp.mem_support_iff.mpr hnz⟩
    have hne : suppFin.Nonempty := ⟨i, hmem⟩
    have hle := Finset.le_max' suppFin i hmem
    have hge : suppFin.max' hne + 1 ≤ N0 := by
      have : (if h : suppFin.Nonempty then suppFin.max' h + 1 else 0) = suppFin.max' hne + 1 := by simp [hne]
      rw [← this]; exact le_max_right _ _
    omega
  change S₁ (T₁ x) i = S₂ (T₂ x) i
  rw [hNS (T₁ x) i hiS]
  have hdiff_zero : S₂ (T₁ x - T₂ x) i = 0 := by
    have hsupp : (T₁ x - T₂ x).support ⊆ Finset.range NT := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hge
      have heq := hNT x j (by omega)
      exact (Finsupp.mem_support_iff.mp hj) (by simp [heq])
    have hsum : T₁ x - T₂ x = ∑ j ∈ Finset.range NT, ((T₁ x - T₂ x) j).val • Finsupp.single j (1 : ZMod m) := by
      ext k
      rw [finsupp_finset_sum_apply]
      by_cases hk : k < NT
      · rw [Finset.sum_eq_single k]
        · rw [Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        · intro b _ hbk; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hbk.symm, smul_zero]
        · intro h; exact False.elim (h (Finset.mem_range.mpr hk))
      · rw [Finset.sum_eq_zero]
        · by_contra hnz
          exact hk (Finset.mem_range.mp (hsupp (Finsupp.mem_support_iff.mpr hnz)))
        · intro b hb
          have hkb : k ≠ b := by have := Finset.mem_range.mp hb; omega
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hkb, smul_zero]
    rw [hsum, map_sum, finsupp_finset_sum_apply, Finset.sum_eq_zero]
    intro j hj
    rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, hiFin j (Finset.mem_range.mp hj), smul_zero]
  have hsub : S₂ (T₁ x) i - S₂ (T₂ x) i = 0 := by
    simpa [map_sub] using hdiff_zero
  exact sub_eq_zero.mp hsub

noncomputable instance instZero (m : ℕ) : Zero (CalkinRing m) := ⟨Quotient.mk (calkinSetoid m) 0⟩
noncomputable instance instOne (m : ℕ) : One (CalkinRing m) := ⟨Quotient.mk (calkinSetoid m) (AddMonoidHom.id _)⟩
noncomputable instance instAdd (m : ℕ) : Add (CalkinRing m) :=
  ⟨Quotient.lift₂ (fun S T => Quotient.mk (calkinSetoid m) (S + T)) fun S₁ T₁ S₂ T₂ ⟨N1, h1⟩ ⟨N2, h2⟩ =>
    Quotient.sound ⟨max N1 N2, fun x i hi => by
      change S₁ x i + T₁ x i = S₂ x i + T₂ x i
      rw [h1 x i (le_trans (le_max_left _ _) hi), h2 x i (le_trans (le_max_right _ _) hi)]⟩⟩
noncomputable instance instNeg (m : ℕ) : Neg (CalkinRing m) :=
  ⟨Quotient.lift (fun S => Quotient.mk (calkinSetoid m) (-S)) fun S₁ S₂ ⟨N, hN⟩ =>
    Quotient.sound ⟨N, fun x i hi => by change -(S₁ x i) = -(S₂ x i); rw [hN x i hi]⟩⟩
noncomputable instance instMul (m : ℕ) [NeZero m] : Mul (CalkinRing m) :=
  ⟨Quotient.lift₂ (fun S T => Quotient.mk (calkinSetoid m) (S.comp T)) fun _ _ _ _ hS hT =>
    Quotient.sound (calkin_comp_congr hS hT)⟩

noncomputable instance instRing (m : ℕ) [NeZero m] : Ring (CalkinRing m) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := Quotient.inductionOn₃ a b c fun S T U => Quotient.sound ⟨0, fun x i _ => by simp [add_assoc]⟩
  zero_add a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => by simp⟩
  add_zero a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => by simp⟩
  add_comm a b := Quotient.inductionOn₂ a b fun S T => Quotient.sound ⟨0, fun x i _ => by simp [add_comm]⟩
  neg_add_cancel a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => by simp⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun S T U => Quotient.sound ⟨0, fun x i _ => rfl⟩
  one_mul a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => rfl⟩
  mul_one a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => rfl⟩
  zero_mul a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => rfl⟩
  mul_zero a := Quotient.inductionOn a fun S => Quotient.sound ⟨0, fun x i _ => by simp⟩
  left_distrib a b c := Quotient.inductionOn₃ a b c fun S T U => Quotient.sound ⟨0, fun x i _ => by simp⟩
  right_distrib a b c := Quotient.inductionOn₃ a b c fun S T U => Quotient.sound ⟨0, fun x i _ => by simp⟩

end CalkinRing

/-- **Stage 5 Theorem A2.2 (Exact Algebraic Calkin Classification of `BQEnd(ℕ →₀ ℤ, B_m)`):**
    For EVERY integer `m ≥ 2`, `BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m) ≃+* CalkinRing m`. -/
theorem bqEnd_free_Bm_ringEquiv_calkin (m : ℕ) (hm : 2 ≤ m) [NeZero m] :
    Nonempty (BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal ≃+* CalkinRing m) := by
  let redZMod : (ℕ →₀ ℤ) →+ (ℕ →₀ ZMod m) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod m))
  let liftZMod : (ℕ →₀ ZMod m) → (ℕ →₀ ℤ) :=
    Finsupp.mapRange (fun c : ZMod m => (c.val : ℤ)) (by simp)
  have hred_lift : ∀ v : ℕ →₀ ZMod m, redZMod (liftZMod v) = v := by
    intro v; ext i; simp [redZMod, liftZMod]
  have hex : ∀ f : BQMap (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal,
      ∃ (T : (ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m)) (N : ℕ),
        ∀ (x : ℕ →₀ ℤ) (i : ℕ), N ≤ i → ((f.toFun x i : ℤ) : ZMod m) = T (redZMod x) i := by
    intro f
    rcases f.defect_bounded with ⟨D, ⟨FD, hFD⟩, hfd⟩
    let SD : Finset ℕ := FD.biUnion fun v => v.support
    let N : ℕ := if h : SD.Nonempty then SD.max' h + 1 else 0
    have hadd_tail : ∀ (x y : ℕ →₀ ℤ) (i : ℕ), N ≤ i →
        ((f.toFun (x + y) i : ℤ) : ZMod m) = ((f.toFun x i : ℤ) : ZMod m) + ((f.toFun y i : ℤ) : ZMod m) := by
      intro x y i hi
      rcases hFD _ (hfd x y) with ⟨g, v, hv, heq⟩
      have hvi : v i = 0 := by
        by_contra hnz
        have hmem : i ∈ SD := Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hnz⟩
        have hne : SD.Nonempty := ⟨i, hmem⟩
        have hle := Finset.le_max' SD i hmem
        have hNeq : N = SD.max' hne + 1 := by simp [N, hne]
        omega
      have hcoord := congrArg (fun u : ℕ →₀ ℤ => ((u i : ℤ) : ZMod m)) heq
      have hL : (((f.toFun (x + y) - f.toFun x - f.toFun y) i : ℤ) : ZMod m) =
          ((f.toFun (x + y) i : ℤ) : ZMod m) - ((f.toFun x i : ℤ) : ZMod m) - ((f.toFun y i : ℤ) : ZMod m) := by
        change ((f.toFun (x + y) i - f.toFun x i - f.toFun y i : ℤ) : ZMod m) = _; push_cast; rfl
      have hR : (((m • g + v) i : ℤ) : ZMod m) = 0 := by
        change (((m : ℤ) * g i + v i : ℤ) : ZMod m) = 0
        rw [hvi, add_zero]; push_cast; simp
      rw [hL, hR] at hcoord
      linear_combination hcoord
    let tailVec : ℕ → (ℕ →₀ ZMod m) := fun j =>
      (redZMod (f.toFun (Finsupp.single j 1))).filter (fun i => N ≤ i)
    let T : (ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m) :=
      Finsupp.liftAddHom (M := ZMod m) (N := ℕ →₀ ZMod m) (α := ℕ) fun j =>
        { toFun := fun c => c.val • tailVec j
          map_zero' := by simp
          map_add' := fun a b => by
            ext i
            simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, add_mul] }
    refine ⟨T, N, fun x i hi => ?_⟩
    induction x using Finsupp.induction with
    | zero =>
      have h0 := hadd_tail 0 0 i hi
      rw [add_zero] at h0
      have hz : ((f.toFun 0 i : ℤ) : ZMod m) = 0 := by
        have := congrArg (fun z => z - ((f.toFun 0 i : ℤ) : ZMod m)) h0
        simpa using this.symm
      rw [hz]; simp
    | single_add j c y hj hc ih =>
      rw [hadd_tail (Finsupp.single j c) y i hi, ih, map_add, map_add, Finsupp.coe_add, Pi.add_apply]
      congr 1
      have hscale : ∀ (z : ℤ), ((f.toFun (Finsupp.single j z) i : ℤ) : ZMod m) =
          (z : ZMod m) * ((f.toFun (Finsupp.single j 1) i : ℤ) : ZMod m) := by
        have hnat : ∀ (k : ℕ), ((f.toFun (Finsupp.single j (k : ℤ)) i : ℤ) : ZMod m) =
            (k : ZMod m) * ((f.toFun (Finsupp.single j 1) i : ℤ) : ZMod m) := by
          intro k; induction k with
          | zero =>
            have h0 := hadd_tail 0 0 i hi; rw [add_zero] at h0
            have hz : ((f.toFun 0 i : ℤ) : ZMod m) = 0 := by
              have := congrArg (fun z => z - ((f.toFun 0 i : ℤ) : ZMod m)) h0; simpa using this.symm
            simpa using hz
          | succ k ihk =>
            have hsp : Finsupp.single j ((k + 1 : ℕ) : ℤ) = Finsupp.single j (k : ℤ) + Finsupp.single j 1 := by
              rw [← Finsupp.single_add]; push_cast; rfl
            rw [hsp, hadd_tail _ _ i hi, ihk]; push_cast; ring
        intro z; cases z with
        | ofNat k => simpa using hnat k
        | negSucc k =>
          have h0 := hadd_tail 0 0 i hi; rw [add_zero] at h0
          have hz : ((f.toFun 0 i : ℤ) : ZMod m) = 0 := by
            have := congrArg (fun z => z - ((f.toFun 0 i : ℤ) : ZMod m)) h0; simpa using this.symm
          have hneg := hadd_tail (Finsupp.single j (Int.negSucc k)) (Finsupp.single j ((k + 1 : ℕ) : ℤ)) i hi
          have hzero : Finsupp.single j (Int.negSucc k) + Finsupp.single j ((k + 1 : ℕ) : ℤ) = 0 := by
            rw [← Finsupp.single_add]; have : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
            rw [this, Finsupp.single_zero]
          rw [hzero, hz, hnat (k + 1)] at hneg
          have hcast : (Int.negSucc k : ZMod m) = -((k + 1 : ℕ) : ZMod m) := by simp
          rw [hcast]; linear_combination -hneg
      rw [hscale c]
      have hred_s : redZMod (Finsupp.single j c) = Finsupp.single j (c : ZMod m) := by
        ext k; by_cases hk : k = j <;> simp [redZMod, hk]
      rw [hred_s, Finsupp.liftAddHom_apply_single]
      change (c : ZMod m) * ((f.toFun (Finsupp.single j 1) i : ℤ) : ZMod m) =
        (((c : ZMod m).val • tailVec j) i)
      simp [Finsupp.coe_smul, nsmul_eq_mul, tailVec, Finsupp.filter_apply_pos _ _ hi, redZMod]
  choose tailOp hNop htail using hex
  have htail_equiv : ∀ (f : BQMap (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal)
      (T : (ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m)) (N : ℕ),
      (∀ (x : ℕ →₀ ℤ) (i : ℕ), N ≤ i → ((f.toFun x i : ℤ) : ZMod m) = T (redZMod x) i) →
      CalkinEquiv m (tailOp f) T := by
    intro f T N hT
    refine ⟨max (hNop f) N, fun v i hi => ?_⟩
    have h1 := htail f (liftZMod v) i (le_trans (le_max_left _ _) hi)
    have h2 := hT (liftZMod v) i (le_trans (le_max_right _ _) hi)
    rw [hred_lift] at h1 h2
    exact h1.symm.trans h2
  let Φ : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal → CalkinRing m :=
    Quotient.lift (fun f => Quotient.mk (calkinSetoid m) (tailOp f)) fun f g ⟨D, ⟨F, hF⟩, hdiff⟩ =>
      Quotient.sound <| by
        let SF : Finset ℕ := F.biUnion fun v => v.support
        let NF : ℕ := if h : SF.Nonempty then SF.max' h + 1 else 0
        refine ⟨max (max (hNop f) (hNop g)) NF, fun v i hi => ?_⟩
        have h1 := htail f (liftZMod v) i (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi)
        have h2 := htail g (liftZMod v) i (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi)
        rw [hred_lift] at h1 h2
        rcases hF _ (hdiff (liftZMod v)) with ⟨q, u, hu, heq⟩
        have hui : u i = 0 := by
          by_contra hnz
          have hmem : i ∈ SF := Finset.mem_biUnion.mpr ⟨u, hu, Finsupp.mem_support_iff.mpr hnz⟩
          have hne : SF.Nonempty := ⟨i, hmem⟩
          have hle := Finset.le_max' SF i hmem
          have hNeq : NF = SF.max' hne + 1 := by simp [NF, hne]
          have : NF ≤ i := le_trans (le_max_right _ _) hi; omega
        have hcoord := congrArg (fun w : ℕ →₀ ℤ => ((w i : ℤ) : ZMod m)) heq
        have hL : (((f.toFun (liftZMod v) - g.toFun (liftZMod v)) i : ℤ) : ZMod m) =
            ((f.toFun (liftZMod v) i : ℤ) : ZMod m) - ((g.toFun (liftZMod v) i : ℤ) : ZMod m) := by
          change ((f.toFun (liftZMod v) i - g.toFun (liftZMod v) i : ℤ) : ZMod m) = _; push_cast; rfl
        have hR : (((m • q + u) i : ℤ) : ZMod m) = 0 := by
          change (((m : ℤ) * q i + u i : ℤ) : ZMod m) = 0
          rw [hui, add_zero]; push_cast; simp
        rw [hL, hR] at hcoord
        rw [← h1, ← h2]
        exact sub_eq_zero.mp hcoord
  let Φhom : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal →+* CalkinRing m :=
    { toFun := Φ
      map_one' := Quotient.sound <| htail_equiv (BQMap.id _) (AddMonoidHom.id _) 0 fun x i _ => by
        simp [BQMap.id, redZMod]
      map_zero' := Quotient.sound <| htail_equiv (BQMap.zero _) 0 0 fun x i _ => by simp [BQMap.zero]
      map_add' := fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound <|
        htail_equiv (BQMap.add f g) (tailOp f + tailOp g) (max (hNop f) (hNop g)) fun x i hi => by
          change (((f.toFun x i + g.toFun x i : ℤ) : ZMod m)) = tailOp f (redZMod x) i + tailOp g (redZMod x) i
          push_cast
          rw [htail f x i (le_trans (le_max_left _ _) hi), htail g x i (le_trans (le_max_right _ _) hi)]
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun g f => Quotient.sound <| by
        let Nf := hNop f
        let suppG : Finset ℕ := (Finset.range Nf).biUnion fun j => (tailOp g (Finsupp.single j 1)).support
        let N0 : ℕ := max (hNop g) (if h : suppG.Nonempty then suppG.max' h + 1 else 0)
        refine htail_equiv (BQMap.comp g f) ((tailOp g).comp (tailOp f)) N0 fun x i hi => ?_
        have hig : hNop g ≤ i := le_trans (le_max_left _ _) hi
        change ((g.toFun (f.toFun x) i : ℤ) : ZMod m) = tailOp g (tailOp f (redZMod x)) i
        rw [htail g (f.toFun x) i hig]
        have hdiff_zero : tailOp g (redZMod (f.toFun x) - tailOp f (redZMod x)) i = 0 := by
          have hsupp : (redZMod (f.toFun x) - tailOp f (redZMod x)).support ⊆ Finset.range Nf := by
            intro j hj; rw [Finset.mem_range]; by_contra hge
            have heq := htail f x j (by omega)
            have h0 : (redZMod (f.toFun x) - tailOp f (redZMod x)) j = 0 := by
              change redZMod (f.toFun x) j - tailOp f (redZMod x) j = 0
              have hr : redZMod (f.toFun x) j = ((f.toFun x j : ℤ) : ZMod m) := by simp [redZMod]
              rw [hr, heq, sub_self]
            exact (Finsupp.mem_support_iff.mp hj) h0
          have hsum : redZMod (f.toFun x) - tailOp f (redZMod x) =
              ∑ j ∈ Finset.range Nf, ((redZMod (f.toFun x) - tailOp f (redZMod x)) j).val • Finsupp.single j (1 : ZMod m) := by
            ext k; rw [finsupp_finset_sum_apply]
            by_cases hk : k < Nf
            · rw [Finset.sum_eq_single k]
              · rw [Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
              · intro b _ hbk; rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hbk.symm, smul_zero]
              · intro h; exact False.elim (h (Finset.mem_range.mpr hk))
            · rw [Finset.sum_eq_zero]
              · by_contra hnz; exact hk (Finset.mem_range.mp (hsupp (Finsupp.mem_support_iff.mpr hnz)))
              · intro b hb
                have hkb : k ≠ b := by have := Finset.mem_range.mp hb; omega
                rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hkb, smul_zero]
          rw [hsum, map_sum, finsupp_finset_sum_apply, Finset.sum_eq_zero]
          intro j hj
          have hji : tailOp g (Finsupp.single j 1) i = 0 := by
            by_contra hnz
            have hmem : i ∈ suppG := Finset.mem_biUnion.mpr ⟨j, hj, Finsupp.mem_support_iff.mpr hnz⟩
            have hne : suppG.Nonempty := ⟨i, hmem⟩
            have hle := Finset.le_max' suppG i hmem
            have hge : suppG.max' hne + 1 ≤ N0 := by
              have : (if h : suppG.Nonempty then suppG.max' h + 1 else 0) = suppG.max' hne + 1 := by simp [hne]
              rw [← this]; exact le_max_right _ _
            omega
          rw [map_nsmul, Finsupp.coe_smul, Pi.smul_apply, hji, smul_zero]
        exact sub_eq_zero.mp (by simpa [map_sub] using hdiff_zero) }
  have hΦ_inj : Function.Injective Φhom := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun f g hfg => Quotient.sound ?_) hab
    rcases Quotient.exact hfg with ⟨N0, hN0⟩
    let N := max (max (hNop f) (hNop g)) N0
    let Gen : Set (ℕ →₀ ℤ) := (fun j : Fin N => Finsupp.single j.val (1 : ℤ)) '' Set.univ
    have hGen_mem : (AddSubgroup.closure ({0} ∪ Set.range (fun x : ℕ →₀ ℤ => m • x) ∪ Gen) : Set (ℕ →₀ ℤ)) ∈
        (pGPlusFinBorn m).sets := by
      rw [← pGPlusFinBorn_saturated m hm]
      refine ⟨{0} ∪ Set.range (fun x : ℕ →₀ ℤ => m • x) ∪ Gen, ?_, Set.Subset.rfl⟩
      have hmG : Set.range (fun x : ℕ →₀ ℤ => m • x) ∈ (pGPlusFinBorn m).sets :=
        ⟨{0}, by rintro _ ⟨q, rfl⟩; exact ⟨q, 0, by simp, by simp⟩⟩
      exact (pGPlusFinBorn m).union_mem ((pGPlusFinBorn m).union_mem (pGPlusFinBorn m).zero_mem hmG)
        ((pGPlusFinBorn m).finite_mem ((Set.finite_univ).image _))
    refine ⟨_, hGen_mem, fun x => ?_⟩
    have hdvd : ∀ i, N ≤ i → (m : ℤ) ∣ (f.toFun x - g.toFun x) i := by
      intro i hi
      have h1 := htail f x i (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi)
      have h2 := htail g x i (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi)
      have h3 := hN0 (redZMod x) i (le_trans (le_max_right _ _) hi)
      have h0 : (((f.toFun x - g.toFun x) i : ℤ) : ZMod m) = 0 := by
        change ((f.toFun x i - g.toFun x i : ℤ) : ZMod m) = 0
        push_cast; rw [h1, h2, h3, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp h0
    let d := f.toFun x - g.toFun x
    let q : ℕ →₀ ℤ := (d.filter (fun i => N ≤ i)).mapRange (fun z => z / (m : ℤ)) (by simp)
    have hsplit : d = m • q + ∑ j : Fin N, d j.val • Finsupp.single j.val (1 : ℤ) := by
      ext i
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul,
          finsupp_finset_sum_apply]
      by_cases hi : i < N
      · have hqi : q i = 0 := by simp [q, Finsupp.filter_apply_neg _ _ (by omega : ¬ N ≤ i)]
        rw [hqi, mul_zero, zero_add, Finset.sum_eq_single (⟨i, hi⟩ : Fin N)]
        · simp
        · intro b _ hbi
          have hne : i ≠ b.val := fun h => hbi (Fin.ext h.symm)
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · have hi' : N ≤ i := by omega
        have hsum0 : ∑ j : Fin N, (d j.val • Finsupp.single j.val (1 : ℤ)) i = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hne : i ≠ j.val := by omega
            rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
        rw [hsum0, add_zero]
        have hqi : q i = d i / (m : ℤ) := by simp [q, Finsupp.filter_apply_pos _ _ hi']
        rw [hqi]
        exact (Int.mul_ediv_cancel' (hdvd i hi')).symm
    change d ∈ AddSubgroup.closure _
    rw [hsplit]
    refine add_mem (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨q, rfl⟩))) ?_
    exact sum_mem fun j _ => zsmul_mem (AddSubgroup.subset_closure (Or.inr ⟨j, trivial, rfl⟩)) _
  have hΦ_surj : Function.Surjective Φhom := by
    intro c
    refine Quotient.inductionOn c fun T => ?_
    let fT : BQMap (ℕ →₀ ℤ) (pGPlusFinBorn m).toGroupBornologyIdeal :=
      { toFun := fun x => liftZMod (T (redZMod x))
        bornologous := fun {S} ⟨F, hF⟩ => by
          classical
          refine ⟨F.image (fun v => liftZMod (T (redZMod v))), ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          rcases hF x hx with ⟨g, v, hv, rfl⟩
          have hred : redZMod (m • g + v) = redZMod v := by
            ext i; simp [redZMod, nsmul_eq_mul]
          exact ⟨0, liftZMod (T (redZMod v)), Finset.mem_image_of_mem _ hv, by simp [hred]⟩
        defect_bounded := by
          refine ⟨Set.range (fun x : ℕ →₀ ℤ => m • x), ⟨{0}, by rintro _ ⟨g, rfl⟩; exact ⟨g, 0, by simp, by simp⟩⟩,
            fun x y => ?_⟩
          have hdiv : ∀ i : ℕ, (m : ℤ) ∣ (liftZMod (T (redZMod (x + y))) - liftZMod (T (redZMod x)) - liftZMod (T (redZMod y))) i := by
            intro i
            apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
            simp only [Finsupp.coe_sub, Pi.sub_apply, Int.cast_sub, liftZMod, Finsupp.mapRange_apply,
              Int.cast_natCast, ZMod.natCast_zmod_val, map_add, Finsupp.coe_add, Pi.add_apply]
            ring
          refine ⟨(liftZMod (T (redZMod (x + y))) - liftZMod (T (redZMod x)) - liftZMod (T (redZMod y))).mapRange
            (fun z => z / (m : ℤ)) (by simp), ?_⟩
          ext i
          simp only [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul, Finsupp.mapRange_apply]
          exact Int.mul_ediv_cancel' (hdiv i) }
    refine ⟨Quotient.mk _ fT, Quotient.sound ?_⟩
    exact htail_equiv fT T 0 fun x i _ => by simp [fT, liftZMod]
  exact ⟨RingEquiv.ofBijective Φhom ⟨hΦ_inj, hΦ_surj⟩⟩

/-- **Stage 5 Theorem A2.3 (Structural Properties of `CalkinRing m`):**
    For every `m ≥ 2`, `CalkinRing m` is NONCOMMUTATIVE and admits a NONZERO NILPOTENT (`z ≠ 0 ∧ z * z = 0`),
    hence has zero divisors and is NEVER a field. -/
theorem calkinRing_noncomm_and_nilpotent (m : ℕ) (hm : 2 ≤ m) [NeZero m] :
    (∃ a b : CalkinRing m, a * b ≠ b * a) ∧
    (∃ z : CalkinRing m, z ≠ 0 ∧ z * z = 0) := by
  have : Fact (1 < m) := ⟨by omega⟩
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h; have := congrArg ZMod.val h
    simp [ZMod.val_one] at this
  let mkOp : (ℕ → (ℕ →₀ ZMod m)) → ((ℕ →₀ ZMod m) →+ (ℕ →₀ ZMod m)) := fun v =>
    Finsupp.liftAddHom fun j =>
      { toFun := fun c => c.val • v j
        map_zero' := by simp
        map_add' := fun a b => by
          ext i
          simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, add_mul] }
  let opE := mkOp fun j => if j % 2 = 0 then Finsupp.single (j + 1) 1 else 0
  let opF := mkOp fun j => if j % 2 = 1 then Finsupp.single (j - 1) 1 else 0
  have hopE_even : ∀ k : ℕ, opE (Finsupp.single (2 * k) 1) = Finsupp.single (2 * k + 1) 1 := by
    intro k; dsimp only [opE, mkOp]; rw [Finsupp.liftAddHom_apply_single]
    have hmod : (2 * k) % 2 = 0 := by omega
    simp [hmod]
  have hopE_odd : ∀ k : ℕ, opE (Finsupp.single (2 * k + 1) 1) = 0 := by
    intro k; dsimp only [opE, mkOp]; rw [Finsupp.liftAddHom_apply_single]
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmod, ↓reduceIte, smul_zero]
  have hopF_even : ∀ k : ℕ, opF (Finsupp.single (2 * k) 1) = 0 := by
    intro k; dsimp only [opF, mkOp]; rw [Finsupp.liftAddHom_apply_single]
    have hmod : (2 * k) % 2 ≠ 1 := by omega
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, hmod, ↓reduceIte, smul_zero]
  have hopF_odd : ∀ k : ℕ, opF (Finsupp.single (2 * k + 1) 1) = Finsupp.single (2 * k) 1 := by
    intro k; dsimp only [opF, mkOp]; rw [Finsupp.liftAddHom_apply_single]
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simp [hmod]
  refine ⟨⟨Quotient.mk _ opE, Quotient.mk _ opF, ?_⟩, ⟨Quotient.mk _ opE, ?_, ?_⟩⟩
  · intro heq
    rcases Quotient.exact heq with ⟨N, hN⟩
    have h := hN (Finsupp.single (2 * N + 1) 1) (2 * N + 1) (by omega)
    change opE (opF (Finsupp.single (2 * N + 1) 1)) (2 * N + 1) =
           opF (opE (Finsupp.single (2 * N + 1) 1)) (2 * N + 1) at h
    rw [hopF_odd, hopE_even, hopE_odd, map_zero] at h
    simp [h10] at h
  · intro heq
    rcases Quotient.exact heq with ⟨N, hN⟩
    have h := hN (Finsupp.single (2 * N) 1) (2 * N + 1) (by omega)
    rw [hopE_even] at h
    simp [h10] at h
  · refine Quotient.sound ⟨0, fun x i _ => ?_⟩
    change opE (opE x) i = 0
    have hzero : opE.comp opE = 0 := by
      apply Finsupp.addHom_ext'; intro j
      apply AddMonoidHom.ext; intro c
      ext k
      have h1 : opE (opE (Finsupp.single j 1)) = 0 := by
        rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
        · rw [hopE_even, hopE_odd]
        · rw [hopE_odd, map_zero]
      have hc : Finsupp.single j c = c.val • Finsupp.single j (1 : ZMod m) := by
        ext r; by_cases hr : r = j <;> simp [hr, nsmul_eq_mul]
      change opE (opE (Finsupp.single j c)) k = 0
      rw [hc, map_nsmul, map_nsmul, h1, smul_zero]; rfl
    rw [← AddMonoidHom.comp_apply, hzero]; rfl

end ArbitraryCharCalkin

/-! ## Section 3 · Flagship B1 & B3: Joint Information, Non-Nucleus Saturation & Arbitrary-`r` Borromean Threshold -/

section JointInformationAndMultiwayThreshold

/-- Iterated symmetric Minkowski power of `U = A ∪ (-A) ∪ {0}` with finite translates:
    the **smallest** covering group bornology `covBornGen A` containing `A`. -/
def symGen (G : Type*) [AddCommGroup G] (A : Set G) : Set G :=
  A ∪ ((fun x => -x) '' A) ∪ {0}

def covBornGen {G : Type*} [AddCommGroup G] (A : Set G) : CoveringGroupBornology G where
  sets := {S | ∃ (k : ℕ) (F : Set G), F.Finite ∧
    S ⊆ (fun p : G × G => p.1 + p.2) '' (F ×ˢ minkowskiPow (symGen G A) k)}
  zero_mem := ⟨0, {0}, Set.finite_singleton 0, fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨(0, 0), ⟨rfl, rfl⟩, zero_add 0⟩⟩
  subset_mem hAB := fun ⟨k, F, hF, hS⟩ => ⟨k, F, hF, Set.Subset.trans hAB hS⟩
  union_mem := fun ⟨k1, F1, hF1, hS1⟩ ⟨k2, F2, hF2, hS2⟩ =>
    ⟨max k1 k2, F1 ∪ F2, hF1.union hF2, fun x hx => by
      have h0 : (0 : G) ∈ symGen G A := Or.inr rfl
      rcases hx with hx1 | hx2
      · rcases hS1 hx1 with ⟨⟨f, u⟩, ⟨hf, hu⟩, rfl⟩
        exact ⟨(f, u), ⟨Or.inl hf, minkowskiPow_mono h0 (le_max_left k1 k2) hu⟩, rfl⟩
      · rcases hS2 hx2 with ⟨⟨f, u⟩, ⟨hf, hu⟩, rfl⟩
        exact ⟨(f, u), ⟨Or.inr hf, minkowskiPow_mono h0 (le_max_right k1 k2) hu⟩, rfl⟩⟩
  neg_mem := fun ⟨k, F, hF, hS⟩ =>
    ⟨k, (fun x => -x) '' F, hF.image _, by
      have hsym : ∀ x ∈ symGen G A, -x ∈ symGen G A := by
        intro x hx; rcases hx with (h1 | ⟨a, ha, rfl⟩) | h0
        · exact Or.inl (Or.inr ⟨x, h1, rfl⟩)
        · exact Or.inl (Or.inl (by simpa using ha))
        · rw [Set.mem_singleton_iff.mp h0]; simp [symGen]
      rintro _ ⟨x, hx, rfl⟩
      rcases hS hx with ⟨⟨f, u⟩, ⟨hf, hu⟩, rfl⟩
      exact ⟨(-f, -u), ⟨⟨f, hf, rfl⟩, minkowskiPow_neg hsym k u hu⟩, by change -f + -u = -(f + u); exact (neg_add f u).symm⟩⟩
  add_mem := fun ⟨k1, F1, hF1, hS1⟩ ⟨k2, F2, hF2, hS2⟩ =>
    ⟨k1 + k2, (fun p : G × G => p.1 + p.2) '' (F1 ×ˢ F2), (hF1.prod hF2).image _, by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      rcases hS1 ha with ⟨⟨f1, u1⟩, ⟨hf1, hu1⟩, rfl⟩
      rcases hS2 hb with ⟨⟨f2, u2⟩, ⟨hf2, hu2⟩, rfl⟩
      have hu12 : u1 + u2 ∈ minkowskiPow (symGen G A) (k1 + k2) := by
        rw [← minkowskiPow_add]; exact ⟨(u1, u2), ⟨hu1, hu2⟩, rfl⟩
      exact ⟨(f1 + f2, u1 + u2), ⟨⟨(f1, f2), ⟨hf1, hf2⟩, rfl⟩, hu12⟩, by change (f1 + f2) + (u1 + u2) = (f1 + u1) + (f2 + u2); abel⟩⟩
  singleton_mem x := ⟨0, {x}, Set.finite_singleton x, fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]; exact ⟨(x, 0), ⟨rfl, rfl⟩, add_zero x⟩⟩

/-- Minimality of `covBornGen A`: `A ∈ covBornGen A` and every covering bornology containing `A`
    contains `covBornGen A`. -/
theorem covBornGen_minimal {G : Type*} [AddCommGroup G] (A : Set G) :
    A ∈ (covBornGen A).sets ∧
    ∀ B : CoveringGroupBornology G, A ∈ B.sets → (covBornGen A).sets ⊆ B.sets := by
  refine ⟨⟨1, {0}, Set.finite_singleton 0, fun x hx =>
    ⟨(0, x), ⟨rfl, ⟨(0, x), ⟨rfl, Or.inl (Or.inl hx)⟩, zero_add x⟩⟩, zero_add x⟩⟩, ?_⟩
  intro B hAB S ⟨k, F, hF, hS⟩
  have hU : symGen G A ∈ B.sets := B.union_mem (B.union_mem hAB (B.neg_mem hAB)) B.zero_mem
  have hpow : ∀ n : ℕ, minkowskiPow (symGen G A) n ∈ B.sets := by
    intro n; induction n with
    | zero => exact B.zero_mem
    | succ m ih => exact B.add_mem ih hU
  exact B.subset_mem hS (B.add_mem (B.finite_mem hF) (hpow k))

/-- Intersection (meet) of two covering group bornologies on `G`. -/
def interBorn {G : Type*} [AddCommGroup G] (B₁ B₂ : CoveringGroupBornology G) :
    CoveringGroupBornology G where
  sets := B₁.sets ∩ B₂.sets
  zero_mem := ⟨B₁.zero_mem, B₂.zero_mem⟩
  subset_mem hAB hB := ⟨B₁.subset_mem hAB hB.1, B₂.subset_mem hAB hB.2⟩
  union_mem hA hB := ⟨B₁.union_mem hA.1 hB.1, B₂.union_mem hA.2 hB.2⟩
  neg_mem hA := ⟨B₁.neg_mem hA.1, B₂.neg_mem hA.2⟩
  add_mem hA hB := ⟨B₁.add_mem hA.1 hB.1, B₂.add_mem hA.2 hB.2⟩
  singleton_mem x := ⟨B₁.singleton_mem x, B₂.singleton_mem x⟩

/-- Indexed intersection (meet) of a family of covering group bornologies on `G`. -/
def iInterBorn {G : Type*} [AddCommGroup G] {ι : Type*} (B : ι → CoveringGroupBornology G) :
    CoveringGroupBornology G where
  sets := {S | ∀ i : ι, S ∈ (B i).sets}
  zero_mem := fun i => (B i).zero_mem
  subset_mem hAB hB := fun i => (B i).subset_mem hAB (hB i)
  union_mem hA hB := fun i => (B i).union_mem (hA i) (hB i)
  neg_mem hA := fun i => (B i).neg_mem (hA i)
  add_mem hA hB := fun i => (B i).add_mem (hA i) (hB i)
  singleton_mem x := fun i => (B i).singleton_mem x

/-- Core Exponential Dominance Lemma: if `seq : ℕ → ℝ` satisfies `p^(t^2) < seq t ≤ p^(t^2) + 1`
    for all `t ≥ 1` (with `p ≥ 2`), and `c : ℕ →₀ ℤ` is supported on `t ≥ 1` with `∑ |c t| ≤ k`
    and `|∑ c t * seq t| ≤ M`, then `c t = 0` for EVERY `t ≥ 2 * k + M + 2`! -/
private theorem rapidGrowth_coeff_zero_of_ge (p : ℕ) (hp : 2 ≤ p) (seq : ℕ → ℝ)
    (hlo : ∀ t ≥ 1, ((p : ℝ) ^ (t ^ 2)) < seq t)
    (hhi : ∀ t ≥ 1, seq t ≤ ((p : ℝ) ^ (t ^ 2)) + 1)
    (k M : ℕ) (c : ℕ →₀ ℤ) (hc0 : c 0 = 0)
    (hl1 : (∑ t ∈ c.support, (c t).natAbs) ≤ k)
    (hbd : |∑ t ∈ c.support, (c t : ℝ) * seq t| ≤ (M : ℝ)) :
    ∀ t : ℕ, 2 * k + M + 2 ≤ t → c t = 0 := by
  intro t0 ht0
  by_contra hne0
  have hne : c.support.Nonempty := ⟨t0, Finsupp.mem_support_iff.mpr hne0⟩
  let m := c.support.max' hne
  have hm_mem : m ∈ c.support := Finset.max'_mem c.support hne
  have hm_ge_t0 : t0 ≤ m := Finset.le_max' c.support t0 (Finsupp.mem_support_iff.mpr hne0)
  have hm_ge1 : 1 ≤ m := by omega
  have hcm_ge1 : (1 : ℝ) ≤ |(c m : ℝ)| := by
    have h1 : 1 ≤ (c m).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Finsupp.mem_support_iff.mp hm_mem))
    have habs : |(c m : ℝ)| = ((c m).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [habs]; exact_mod_cast h1
  -- Bound the tail sum over c.support.erase m: each t < m has seq t ≤ 2 * p^((m-1)^2)
  have htail_le : |∑ t ∈ c.support.erase m, (c t : ℝ) * seq t| ≤ (2 * k : ℝ) * (p : ℝ) ^ ((m - 1) ^ 2) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    have hstep1 : |∑ t ∈ c.support.erase m, (c t : ℝ) * seq t| ≤
        ∑ t ∈ c.support.erase m, |(c t : ℝ)| * |seq t| := by
      calc _ ≤ ∑ t ∈ c.support.erase m, |(c t : ℝ) * seq t| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by congr 1; ext t; exact abs_mul _ _
    have hterm : ∀ t ∈ c.support.erase m, |(c t : ℝ)| * |seq t| ≤ ((c t).natAbs : ℝ) * (2 * (p : ℝ) ^ ((m - 1) ^ 2)) := by
      intro t ht
      have htm : t < m := lt_of_le_of_ne (Finset.le_max' c.support t (Finset.mem_of_mem_erase ht)) (Finset.mem_erase.mp ht).1
      have ht1 : 1 ≤ t := by
        by_contra h0; have : t = 0 := by omega
        exact (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase ht)) (this ▸ hc0)
      have hsq : t ^ 2 ≤ (m - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hpos : 0 < seq t := lt_trans (pow_pos (by exact_mod_cast (by omega : 0 < p)) _) (hlo t ht1)
      have hseq_bd : |seq t| ≤ 2 * (p : ℝ) ^ ((m - 1) ^ 2) := by
        rw [abs_of_pos hpos]
        have h1 : (p : ℝ) ^ (t ^ 2) ≤ (p : ℝ) ^ ((m - 1) ^ 2) := pow_le_pow_right₀ hp1 hsq
        have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((m - 1) ^ 2) := one_le_pow₀ hp1
        linarith [hhi t ht1]
      have habs : |(c t : ℝ)| = ((c t).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [habs]; exact mul_le_mul_of_nonneg_left hseq_bd (Nat.cast_nonneg _)
    have hsum_er : (∑ t ∈ c.support.erase m, ((c t).natAbs : ℝ)) ≤ (k : ℝ) := by
      have hsub : ∑ t ∈ c.support.erase m, (c t).natAbs ≤ ∑ t ∈ c.support, (c t).natAbs :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset m c.support)
      exact_mod_cast le_trans hsub hl1
    calc |∑ t ∈ c.support.erase m, (c t : ℝ) * seq t|
        ≤ ∑ t ∈ c.support.erase m, ((c t).natAbs : ℝ) * (2 * (p : ℝ) ^ ((m - 1) ^ 2)) :=
          le_trans hstep1 (Finset.sum_le_sum hterm)
      _ = (∑ t ∈ c.support.erase m, ((c t).natAbs : ℝ)) * (2 * (p : ℝ) ^ ((m - 1) ^ 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (k : ℝ) * (2 * (p : ℝ) ^ ((m - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hsum_er (by positivity)
      _ = (2 * k : ℝ) * (p : ℝ) ^ ((m - 1) ^ 2) := by ring
  -- Reverse triangle inequality on the m-th term!
  have hsplit : ∑ t ∈ c.support, (c t : ℝ) * seq t =
      (c m : ℝ) * seq m + ∑ t ∈ c.support.erase m, (c t : ℝ) * seq t :=
    (Finset.add_sum_erase c.support _ hm_mem).symm
  have hmain_gt : (p : ℝ) ^ (m ^ 2) < |(c m : ℝ) * seq m| := by
    have hpos : 0 < seq m := lt_trans (pow_pos (by exact_mod_cast (by omega : 0 < p)) _) (hlo m hm_ge1)
    rw [abs_mul, abs_of_pos hpos]
    calc (p : ℝ) ^ (m ^ 2) < seq m := hlo m hm_ge1
      _ = 1 * seq m := (one_mul _).symm
      _ ≤ |(c m : ℝ)| * seq m := mul_le_mul_of_nonneg_right hcm_ge1 (le_of_lt hpos)
  have hrev : |(c m : ℝ) * seq m| - |∑ t ∈ c.support.erase m, (c t : ℝ) * seq t| ≤ (M : ℝ) := by
    have h1 := abs_add_le (∑ t ∈ c.support, (c t : ℝ) * seq t) (-(∑ t ∈ c.support.erase m, (c t : ℝ) * seq t))
    rw [hsplit, add_neg_cancel_right, abs_neg] at h1
    linarith [hsplit ▸ hbd]
  -- Compare p^(m^2) = p^((m-1)^2) * p^(2m - 1) against (2k + M) * p^((m-1)^2)!
  have hexp : m ^ 2 = (m - 1) ^ 2 + (2 * m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this]; ring_nf
    omega
  have hp_gap : (2 * k + M + 1 : ℝ) < (p : ℝ) ^ (2 * m - 1) := by
    have h1 : 2 * k + M + 1 < 2 * m - 1 := by omega
    have h2 : 2 * m - 1 < p ^ (2 * m - 1) := Nat.lt_pow_self (by omega : 1 < p)
    exact_mod_cast lt_trans h1 h2
  have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ ((m - 1) ^ 2) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have hfinal : (M : ℝ) < (p : ℝ) ^ (m ^ 2) - (2 * k : ℝ) * (p : ℝ) ^ ((m - 1) ^ 2) := by
    rw [hexp, pow_add]
    have hsub : (p : ℝ) ^ ((m - 1) ^ 2) * (p : ℝ) ^ (2 * m - 1) - (2 * k : ℝ) * (p : ℝ) ^ ((m - 1) ^ 2) =
        (p : ℝ) ^ ((m - 1) ^ 2) * ((p : ℝ) ^ (2 * m - 1) - (2 * k : ℝ)) := by ring
    rw [hsub]
    have hinner : (M : ℝ) + 1 < (p : ℝ) ^ (2 * m - 1) - (2 * k : ℝ) := by linarith
    nlinarith
  linarith

/-- Helper: Any element of `minkowskiPow (symGen G (seq '' S_idx)) k` is a signed sum
    `∑ t ∈ c.support, c t • seq t` with `c.support ⊆ S_idx` and `∑ |c t| ≤ k`. -/
private theorem mem_minkowskiPow_symGen_iff {G : Type*} [AddCommGroup G] (seq : ℕ → G) (S_idx : Set ℕ)
    (k : ℕ) {u : G} (hu : u ∈ minkowskiPow (symGen G (seq '' S_idx)) k) :
    ∃ c : ℕ →₀ ℤ, (∀ t ∈ c.support, t ∈ S_idx) ∧ (∑ t ∈ c.support, (c t).natAbs) ≤ k ∧
      u = ∑ t ∈ c.support, c t • seq t := by
  induction k generalizing u with
  | zero =>
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨0, fun _ h => False.elim (by simp at h), by simp, by simp⟩
  | succ n ih =>
    rcases hu with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    rcases ih ha with ⟨c, hcs, hcl1, rfl⟩
    rcases hb with (⟨t, ht, rfl⟩ | ⟨_, ⟨t, ht, rfl⟩, rfl⟩) | h0
    · refine ⟨c + Finsupp.single t (1 : ℤ), ?_, ?_, ?_⟩
      · intro s hs
        by_cases hst : s = t
        · exact hst ▸ ht
        · exact hcs s (Finsupp.mem_support_iff.mpr (by simpa [hst] using Finsupp.mem_support_iff.mp hs))
      · have htri : ∑ s ∈ (c + Finsupp.single t (1 : ℤ)).support, ((c + Finsupp.single t (1 : ℤ)) s).natAbs ≤
            (∑ s ∈ c.support, (c s).natAbs) + 1 := by
          let U := insert t c.support
          have hsub1 : (c + Finsupp.single t (1 : ℤ)).support ⊆ U := fun s hs => by
            by_cases hst : s = t
            · exact hst ▸ Finset.mem_insert_self t c.support
            · exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr (by simpa [hst] using Finsupp.mem_support_iff.mp hs))
          have h1 : ∑ s ∈ (c + Finsupp.single t (1 : ℤ)).support, ((c + Finsupp.single t (1 : ℤ)) s).natAbs ≤
              ∑ s ∈ U, ((c s).natAbs + ((Finsupp.single t (1 : ℤ)) s).natAbs) := by
            calc _ ≤ ∑ s ∈ U, ((c + Finsupp.single t (1 : ℤ)) s).natAbs := Finset.sum_le_sum_of_subset hsub1
              _ ≤ _ := Finset.sum_le_sum fun s _ => Int.natAbs_add_le _ _
          rw [Finset.sum_add_distrib] at h1
          have hcU : ∑ s ∈ U, (c s).natAbs = ∑ s ∈ c.support, (c s).natAbs :=
            (Finset.sum_subset (Finset.subset_insert t c.support) fun s _ hns => by
              simp [Finsupp.notMem_support_iff.mp hns]).symm
          have htU : ∑ s ∈ U, ((Finsupp.single t (1 : ℤ)) s).natAbs = 1 := by
            rw [Finset.sum_eq_single t]
            · simp
            · intro s _ hst; simp [Finsupp.single_eq_of_ne hst]
            · intro h; exact False.elim (h (Finset.mem_insert_self t c.support))
          omega
        omega
      · let U := insert t c.support
        have hsub1 : (c + Finsupp.single t (1 : ℤ)).support ⊆ U := fun s hs => by
          by_cases hst : s = t
          · exact hst ▸ Finset.mem_insert_self t c.support
          · exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr (by simpa [hst] using Finsupp.mem_support_iff.mp hs))
        have h1 : ∑ s ∈ (c + Finsupp.single t (1 : ℤ)).support, (c + Finsupp.single t (1 : ℤ)) s • seq s =
            ∑ s ∈ U, (c s • seq s + (Finsupp.single t (1 : ℤ)) s • seq s) := by
          rw [Finset.sum_subset hsub1 (fun s _ hns => by
            have hz : (c + Finsupp.single t (1 : ℤ)) s = 0 := Finsupp.notMem_support_iff.mp hns
            rw [hz, zero_zsmul])]
          congr 1; ext s; rw [Finsupp.coe_add, Pi.add_apply, add_zsmul]
        rw [h1, Finset.sum_add_distrib]
        have hcU : ∑ s ∈ U, c s • seq s = ∑ s ∈ c.support, c s • seq s :=
          (Finset.sum_subset (Finset.subset_insert t c.support) fun s _ hns => by
            simp [Finsupp.notMem_support_iff.mp hns]).symm
        have htU : ∑ s ∈ U, (Finsupp.single t (1 : ℤ)) s • seq s = seq t := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hst; simp [Finsupp.single_eq_of_ne hst]
          · intro h; exact False.elim (h (Finset.mem_insert_self t c.support))
        rw [hcU, htU]
    · refine ⟨c + Finsupp.single t (-1 : ℤ), ?_, ?_, ?_⟩
      · intro s hs
        by_cases hst : s = t
        · exact hst ▸ ht
        · exact hcs s (Finsupp.mem_support_iff.mpr (by simpa [hst] using Finsupp.mem_support_iff.mp hs))
      · have htri : ∑ s ∈ (c + Finsupp.single t (-1 : ℤ)).support, ((c + Finsupp.single t (-1 : ℤ)) s).natAbs ≤
            (∑ s ∈ c.support, (c s).natAbs) + 1 := by
          let U := insert t c.support
          have hsub1 : (c + Finsupp.single t (-1 : ℤ)).support ⊆ U := fun s hs => by
            by_cases hst : s = t
            · exact hst ▸ Finset.mem_insert_self t c.support
            · exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr (by simpa [hst] using Finsupp.mem_support_iff.mp hs))
          have h1 : ∑ s ∈ (c + Finsupp.single t (-1 : ℤ)).support, ((c + Finsupp.single t (-1 : ℤ)) s).natAbs ≤
              ∑ s ∈ U, ((c s).natAbs + ((Finsupp.single t (-1 : ℤ)) s).natAbs) := by
            calc _ ≤ ∑ s ∈ U, ((c + Finsupp.single t (-1 : ℤ)) s).natAbs := Finset.sum_le_sum_of_subset hsub1
              _ ≤ _ := Finset.sum_le_sum fun s _ => Int.natAbs_add_le _ _
          rw [Finset.sum_add_distrib] at h1
          have hcU : ∑ s ∈ U, (c s).natAbs = ∑ s ∈ c.support, (c s).natAbs :=
            (Finset.sum_subset (Finset.subset_insert t c.support) fun s _ hns => by
              simp [Finsupp.notMem_support_iff.mp hns]).symm
          have htU : ∑ s ∈ U, ((Finsupp.single t (-1 : ℤ)) s).natAbs = 1 := by
            rw [Finset.sum_eq_single t]
            · simp
            · intro s _ hst; simp [Finsupp.single_eq_of_ne hst]
            · intro h; exact False.elim (h (Finset.mem_insert_self t c.support))
          omega
        omega
      · let U := insert t c.support
        have hsub1 : (c + Finsupp.single t (-1 : ℤ)).support ⊆ U := fun s hs => by
          by_cases hst : s = t
          · exact hst ▸ Finset.mem_insert_self t c.support
          · exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr (by simpa [hst] using Finsupp.mem_support_iff.mp hs))
        have h1 : ∑ s ∈ (c + Finsupp.single t (-1 : ℤ)).support, (c + Finsupp.single t (-1 : ℤ)) s • seq s =
            ∑ s ∈ U, (c s • seq s + (Finsupp.single t (-1 : ℤ)) s • seq s) := by
          rw [Finset.sum_subset hsub1 (fun s _ hns => by
            have hz : (c + Finsupp.single t (-1 : ℤ)) s = 0 := Finsupp.notMem_support_iff.mp hns
            rw [hz, zero_zsmul])]
          congr 1; ext s; rw [Finsupp.coe_add, Pi.add_apply, add_zsmul]
        rw [h1, Finset.sum_add_distrib]
        have hcU : ∑ s ∈ U, c s • seq s = ∑ s ∈ c.support, c s • seq s :=
          (Finset.sum_subset (Finset.subset_insert t c.support) fun s _ hns => by
            simp [Finsupp.notMem_support_iff.mp hns]).symm
        have htU : ∑ s ∈ U, (Finsupp.single t (-1 : ℤ)) s • seq s = -(seq t) := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hst; simp [Finsupp.single_eq_of_ne hst]
          · intro h; exact False.elim (h (Finset.mem_insert_self t c.support))
        rw [hcU, htU]
    · have hb0 : b = 0 := Set.mem_singleton_iff.mp h0
      exact ⟨c, hcs, Nat.le_succ_of_le hcl1, by simp [hb0]⟩

private theorem zInvP_sum_val_real {p : ℕ} (T : Finset ℕ) (c : ℕ → ℤ) (seq : ℕ → ZInvP p) :
    ((∑ t ∈ T, c t • seq t).val : ℝ) = ∑ t ∈ T, (c t : ℝ) * ((seq t).val : ℝ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T' ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    have hadd : ((c t • seq t + ∑ s ∈ T', c s • seq s).val : ℝ) =
        ((c t • seq t).val : ℝ) + ((∑ s ∈ T', c s • seq s).val : ℝ) := by
      change (((c t • seq t).val + (∑ s ∈ T', c s • seq s).val : ℚ) : ℝ) = _; push_cast; rfl
    rw [hadd, ih]
    congr 1
    simp

/-- The B1 rapid-growth sequence `a_n = p^(n^2) + p^(-n)` in `ZInvP p`. -/
def rapidSeqB1 (p : ℕ) (n : ℕ) : ZInvP p :=
  zInvPInt p ((p : ℤ) ^ (n ^ 2)) + zInvPMk p 1 n

/-- **Stage 5 Theorem B1 (Rapid-Growth Joint Information Preservation — `subgroupClosure` Is Not a Nucleus):**
    On `ZInvP p` (for every prime `p`), let `B₁ = archBorn p` and
    `B₂ = covBornGen {p^(n^2) + p^(-n) | n ≥ 1}`. Then:
    (1) `subgroupClosure B₁ = topBorn` and `subgroupClosure B₂ = topBorn` (both `BQEnd`s `Subsingleton`),
    (2) `B₁ ∩ B₂ = finBorn (ZInvP p)`,
    (3) `subgroupClosure (B₁ ∩ B₂) = padicBorn p` (strictly `< topBorn`),
    (4) `BQEnd (ZInvP p) (subgroupClosure (B₁ ∩ B₂)) ≃+* ℚ_[p]`. -/
theorem joint_info_rapid_growth_b1 (p : ℕ) [hp : Fact p.Prime] :
    let B₁ := archBorn p
    let B₂ := covBornGen (rapidSeqB1 p '' {n : ℕ | 1 ≤ n})
    subgroupClosure B₁.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal ∧
    subgroupClosure B₂.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal ∧
    Subsingleton (BQEnd (ZInvP p) (subgroupClosure B₁.toGroupBornologyIdeal)) ∧
    Subsingleton (BQEnd (ZInvP p) (subgroupClosure B₂.toGroupBornologyIdeal)) ∧
    (interBorn B₁ B₂).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal ∧
    subgroupClosure (interBorn B₁ B₂).toGroupBornologyIdeal = (padicBorn p).toGroupBornologyIdeal ∧
    Nonempty (BQEnd (ZInvP p) (subgroupClosure (interBorn B₁ B₂).toGroupBornologyIdeal) ≃+* ℚ_[p]) := by
  intro B₁ B₂
  have hS1 : subgroupClosure B₁.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal :=
    (subgroupClosure_ZInvP_trinity p).2.1
  have hS2 : subgroupClosure B₂.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal := by
    ext S
    simp only [topBorn, Set.mem_univ, iff_true]
    have hA_mem : (rapidSeqB1 p '' {n : ℕ | 1 ≤ n}) ∈ B₂.sets := (covBornGen_minimal _).1
    refine ⟨(rapidSeqB1 p '' {n : ℕ | 1 ≤ n}) ∪ {zInvPInt p 1}, B₂.union_mem hA_mem (B₂.singleton_mem _), fun x _ => ?_⟩
    rcases x with ⟨q, n, a, hq⟩
    by_cases hn0 : n = 0
    · subst hn0
      have heq : (⟨q, ⟨0, a, hq⟩⟩ : ZInvP p) = a • zInvPInt p 1 := by
        ext; change q = (a • zInvPInt p 1).val
        have : (a • zInvPInt p 1).val = (a : ℚ) * 1 := by simp [zInvPInt]
        rw [this, hq]; simp
      rw [heq]; exact zsmul_mem (AddSubgroup.subset_closure (Or.inr rfl)) a
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have ha_mem : rapidSeqB1 p n ∈ AddSubgroup.closure ((rapidSeqB1 p '' {n : ℕ | 1 ≤ n}) ∪ {zInvPInt p 1}) :=
        AddSubgroup.subset_closure (Or.inl ⟨n, hn1, rfl⟩)
      have h1_mem : zInvPInt p 1 ∈ AddSubgroup.closure ((rapidSeqB1 p '' {n : ℕ | 1 ≤ n}) ∪ {zInvPInt p 1}) :=
        AddSubgroup.subset_closure (Or.inr rfl)
      have hinv : zInvPMk p 1 n = rapidSeqB1 p n - ((p : ℤ) ^ (n ^ 2)) • zInvPInt p 1 := by
        ext; simp [rapidSeqB1, zInvPMk, zInvPInt]
      have hinv_mem : zInvPMk p 1 n ∈ AddSubgroup.closure ((rapidSeqB1 p '' {n : ℕ | 1 ≤ n}) ∪ {zInvPInt p 1}) := by
        rw [hinv]; exact sub_mem ha_mem (zsmul_mem h1_mem _)
      have heq : (⟨q, ⟨n, a, hq⟩⟩ : ZInvP p) = a • zInvPMk p 1 n := by
        ext; change q = (a • zInvPMk p 1 n).val
        have : (a • zInvPMk p 1 n).val = (a : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) := by simp [zInvPMk]
        rw [this, hq]; ring
      rw [heq]; exact zsmul_mem hinv_mem a
  have hinter : (interBorn B₁ B₂).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal := by
    ext S
    constructor
    · rintro ⟨⟨M, hM⟩, ⟨k, F, hF, hS2⟩⟩
      have hMF : ∃ MF : ℕ, ∀ f ∈ F, |(f.val : ℝ)| ≤ (MF : ℝ) := (archBorn p).finite_mem hF
      rcases hMF with ⟨MF, hMF⟩
      let N0 := 2 * k + (M + MF) + 2
      have hlo : ∀ t ≥ 1, ((p : ℝ) ^ (t ^ 2)) < ((rapidSeqB1 p t).val : ℝ) := by
        intro t _
        have hval : ((rapidSeqB1 p t).val : ℝ) = (p : ℝ) ^ (t ^ 2) + (1 : ℝ) / (p : ℝ) ^ t := by
          simp [rapidSeqB1, zInvPInt, zInvPMk]
        rw [hval]
        have hpos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) ^ t := div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr hp.out.pos) t)
        linarith
      have hhi : ∀ t ≥ 1, ((rapidSeqB1 p t).val : ℝ) ≤ ((p : ℝ) ^ (t ^ 2)) + 1 := by
        intro t _
        have hval : ((rapidSeqB1 p t).val : ℝ) = (p : ℝ) ^ (t ^ 2) + (1 : ℝ) / (p : ℝ) ^ t := by
          simp [rapidSeqB1, zInvPInt, zInvPMk]
        rw [hval]
        have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast le_of_lt hp.out.one_lt)
        have hle1 : (1 : ℝ) / (p : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        linarith
      let Box : Set (Fin N0 → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-(k : ℤ)) (k : ℤ))
      have hBox_fin : Box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
      let evalPair : ZInvP p × (Fin N0 → ℤ) → ZInvP p := fun q => q.1 + ∑ t : Fin N0, q.2 t • rapidSeqB1 p t.val
      refine ((hF.prod hBox_fin).image evalPair).subset fun x hx => ?_
      rcases hS2 hx with ⟨⟨f, u⟩, ⟨hf, hu⟩, rfl⟩
      rcases mem_minkowskiPow_symGen_iff (rapidSeqB1 p) {n : ℕ | 1 ≤ n} k hu with ⟨c, hcs, hcl1, rfl⟩
      have hc0 : c 0 = 0 := by
        by_contra hnz
        have h0 : 1 ≤ (0 : ℕ) := hcs 0 (Finsupp.mem_support_iff.mpr hnz)
        omega
      have hsum_bd : |∑ t ∈ c.support, (c t : ℝ) * ((rapidSeqB1 p t).val : ℝ)| ≤ ((M + MF : ℕ) : ℝ) := by
        have h1 : |((f + ∑ t ∈ c.support, c t • rapidSeqB1 p t).val : ℝ)| ≤ (M : ℝ) := hM _ hx
        have h2 : |(f.val : ℝ)| ≤ (MF : ℝ) := hMF f hf
        have h3 : ((f + ∑ t ∈ c.support, c t • rapidSeqB1 p t).val : ℝ) =
            (f.val : ℝ) + ∑ t ∈ c.support, (c t : ℝ) * ((rapidSeqB1 p t).val : ℝ) := by
          have hadd : ((f + ∑ t ∈ c.support, c t • rapidSeqB1 p t).val : ℝ) =
              (f.val : ℝ) + ((∑ t ∈ c.support, c t • rapidSeqB1 p t).val : ℝ) := by
            change ((f.val + (∑ t ∈ c.support, c t • rapidSeqB1 p t).val : ℚ) : ℝ) = _; push_cast; rfl
          rw [hadd, zInvP_sum_val_real]
        rw [h3] at h1
        have htri := abs_add_le ((f.val : ℝ) + ∑ t ∈ c.support, (c t : ℝ) * ((rapidSeqB1 p t).val : ℝ)) (-(f.val : ℝ))
        have hcancel : (f.val : ℝ) + ∑ t ∈ c.support, (c t : ℝ) * ((rapidSeqB1 p t).val : ℝ) + -(f.val : ℝ) =
            ∑ t ∈ c.support, (c t : ℝ) * ((rapidSeqB1 p t).val : ℝ) := by ring
        rw [hcancel, abs_neg] at htri
        push_cast; linarith
      have hzero_ge := rapidGrowth_coeff_zero_of_ge p hp.out.two_le (fun t => ((rapidSeqB1 p t).val : ℝ))
        hlo hhi k (M + MF) c hc0 hcl1 hsum_bd
      refine ⟨(f, fun t : Fin N0 => c t.val), ⟨hf, fun t _ => ?_⟩, ?_⟩
      · have hle : (c t.val).natAbs ≤ k := by
          by_cases hmem : t.val ∈ c.support
          · exact le_trans (Finset.single_le_sum (f := fun s => (c s).natAbs) (fun _ _ => Nat.zero_le _) hmem) hcl1
          · rw [Finsupp.notMem_support_iff.mp hmem]; simp
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · dsimp only [evalPair]
        congr 1
        have hsub : c.support ⊆ Finset.range N0 := fun t ht => by
          rw [Finset.mem_range]; by_contra hge
          exact (Finsupp.mem_support_iff.mp ht) (hzero_ge t (by omega))
        rw [Finset.sum_subset hsub (fun t _ hnt => by simp [Finsupp.notMem_support_iff.mp hnt]),
            ← Fin.sum_univ_eq_sum_range]
    · intro hfin
      exact ⟨B₁.finite_mem hfin, B₂.finite_mem hfin⟩
  have hSinter : subgroupClosure (interBorn B₁ B₂).toGroupBornologyIdeal = (padicBorn p).toGroupBornologyIdeal := by
    rw [hinter]; exact (subgroupClosure_ZInvP_trinity p).2.2
  refine ⟨hS1, hS2, ?_, ?_, hinter, hSinter, ?_⟩
  · rw [hS1]; exact (BQEnd.bqEnd_subsingleton_iff _).mpr trivial
  · rw [hS2]; exact (BQEnd.bqEnd_subsingleton_iff _).mpr trivial
  · rw [hSinter]; exact bqEnd_ZInvP_padic_ringEquiv_Qp p

/-- **Stage 5 Theorem B3 (Arbitrary-`r` Borromean Multiway Joint Information Threshold Theorem):**
    For EVERY prime `p` and EVERY integer `r ≥ 2`, there exist `r` covering group bornologies
    `B : Fin r → CoveringGroupBornology (ZInvP p)` such that:
    (1) For EVERY proper subfamily `I : Finset (Fin r)` (`I ≠ Finset.univ`),
        `subgroupClosure (iInterBorn (fun j : {j // j ∈ I} => B j.val)) = topBorn (ZInvP p)`
        (annihilating `BQEnd` to the `Subsingleton` zero ring),
    (2) Yet the full `r`-way intersection satisfies `iInterBorn B = finBorn (ZInvP p)`, hence
        `subgroupClosure (iInterBorn B) = padicBorn p` and `BQEnd (ZInvP p) (subgroupClosure (iInterBorn B)) ≃+* ℚ_[p]`. -/
theorem multiway_joint_information_threshold (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : 2 ≤ r) :
    ∃ B : Fin r → CoveringGroupBornology (ZInvP p),
      (∀ I : Finset (Fin r), I ≠ Finset.univ →
        subgroupClosure (iInterBorn (fun j : {j // j ∈ I} => B j.val)).toGroupBornologyIdeal =
          (topBorn (ZInvP p)).toGroupBornologyIdeal) ∧
      (iInterBorn B).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal ∧
      subgroupClosure (iInterBorn B).toGroupBornologyIdeal = (padicBorn p).toGroupBornologyIdeal ∧
      Nonempty (BQEnd (ZInvP p) (subgroupClosure (iInterBorn B).toGroupBornologyIdeal) ≃+* ℚ_[p]) := by
  -- Define unified rapid sequence seq(t) = p^(t^2) + p^(-(t / r)) for t ≥ r (so t/r ≥ 1!)
  let seq : ℕ → ZInvP p := fun t => zInvPInt p ((p : ℤ) ^ (t ^ 2)) + zInvPMk p 1 (t / r)
  let A_cls : Fin r → Set (ZInvP p) := fun i => seq '' {t : ℕ | r ≤ t ∧ t % r = i.val}
  let B : Fin r → CoveringGroupBornology (ZInvP p) := fun j =>
    covBornGen (seq '' {t : ℕ | r ≤ t ∧ t % r ≠ j.val})
  have hlo : ∀ t ≥ 1, ((p : ℝ) ^ (t ^ 2)) < ((seq t).val : ℝ) := by
    intro t _
    have hval : ((seq t).val : ℝ) = (p : ℝ) ^ (t ^ 2) + (1 : ℝ) / (p : ℝ) ^ (t / r) := by
      simp [seq, zInvPInt, zInvPMk]
    rw [hval]
    have hpos : (0 : ℝ) < (1 : ℝ) / (p : ℝ) ^ (t / r) := div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr hp.out.pos) _)
    linarith
  have hhi : ∀ t ≥ 1, ((seq t).val : ℝ) ≤ ((p : ℝ) ^ (t ^ 2)) + 1 := by
    intro t _
    have hval : ((seq t).val : ℝ) = (p : ℝ) ^ (t ^ 2) + (1 : ℝ) / (p : ℝ) ^ (t / r) := by
      simp [seq, zInvPInt, zInvPMk]
    rw [hval]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (t / r) := one_le_pow₀ (by exact_mod_cast le_of_lt hp.out.one_lt)
    linarith [div_le_one_of_le₀ hge1 (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (t / r))]
  have hproper : ∀ I : Finset (Fin r), I ≠ Finset.univ →
      subgroupClosure (iInterBorn (fun j : {j // j ∈ I} => B j.val)).toGroupBornologyIdeal =
        (topBorn (ZInvP p)).toGroupBornologyIdeal := by
    intro I hI
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin r, i0 ∉ I := by
      by_contra hall; push Not at hall
      exact hI (Finset.eq_univ_iff_forall.mpr hall)
    have hA_in : A_cls i0 ∈ (iInterBorn (fun j : {j // j ∈ I} => B j.val)).sets := by
      intro j
      have hne : i0 ≠ j.val := fun h => hi0 (h ▸ j.property)
      have hsub : A_cls i0 ⊆ seq '' {t : ℕ | r ≤ t ∧ t % r ≠ j.val.val} := by
        rintro _ ⟨t, ⟨htr, htm⟩, rfl⟩
        exact ⟨t, ⟨htr, fun h => hne (Fin.ext (htm.symm.trans h))⟩, rfl⟩
      exact (B j.val).subset_mem hsub (covBornGen_minimal _).1
    ext S
    simp only [topBorn, Set.mem_univ, iff_true]
    refine ⟨A_cls i0 ∪ {zInvPInt p 1},
      (iInterBorn (fun j : {j // j ∈ I} => B j.val)).union_mem hA_in ((iInterBorn _).singleton_mem _), fun x _ => ?_⟩
    rcases x with ⟨q, n, a, hq⟩
    by_cases hn0 : n = 0
    · subst hn0
      have heq : (⟨q, ⟨0, a, hq⟩⟩ : ZInvP p) = a • zInvPInt p 1 := by
        ext; change q = (a • zInvPInt p 1).val; simp [zInvPInt, hq]
      rw [heq]; exact zsmul_mem (AddSubgroup.subset_closure (Or.inr rfl)) a
    · let t := r * n + i0.val
      have htr : r ≤ t := by
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        dsimp only [t]; nlinarith
      have htm : t % r = i0.val := by
        dsimp only [t]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i0.isLt]
      have htd : t / r = n := by
        have hi0_lt : i0.val < r := i0.isLt
        have hr_pos : 0 < r := by omega
        rw [Nat.mul_add_div hr_pos, Nat.div_eq_of_lt hi0_lt, add_zero]
      have hseq_mem : seq t ∈ AddSubgroup.closure (A_cls i0 ∪ {zInvPInt p 1}) :=
        AddSubgroup.subset_closure (Or.inl ⟨t, ⟨htr, htm⟩, rfl⟩)
      have h1_mem : zInvPInt p 1 ∈ AddSubgroup.closure (A_cls i0 ∪ {zInvPInt p 1}) :=
        AddSubgroup.subset_closure (Or.inr rfl)
      have hinv : zInvPMk p 1 n = seq t - ((p : ℤ) ^ (t ^ 2)) • zInvPInt p 1 := by
        ext; simp [seq, htd, zInvPInt, zInvPMk]
      have heq : (⟨q, ⟨n, a, hq⟩⟩ : ZInvP p) = a • zInvPMk p 1 n := by
        ext; change q = (a • zInvPMk p 1 n).val; simp [zInvPMk, hq]; ring
      rw [heq, hinv]; exact zsmul_mem (sub_mem hseq_mem (zsmul_mem h1_mem _)) a
  have hfull : (iInterBorn B).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal := by
    ext S
    constructor
    · intro hS
      have hexj : ∀ j : Fin r, ∃ (k : ℕ) (F : Set (ZInvP p)), F.Finite ∧
          S ⊆ (fun q : ZInvP p × ZInvP p => q.1 + q.2) ''
            (F ×ˢ minkowskiPow (symGen (ZInvP p) (seq '' {t : ℕ | r ≤ t ∧ t % r ≠ j.val})) k) :=
        fun j => hS j
      choose kj Fj hFj_fin hSj using hexj
      have hMF : ∀ j : Fin r, ∃ M : ℕ, ∀ f ∈ Fj j, |(f.val : ℝ)| ≤ (M : ℝ) :=
        fun j => (archBorn p).finite_mem (hFj_fin j)
      choose Mj hMj using hMF
      let kMax : ℕ := (Finset.univ : Finset (Fin r)).sup kj
      let MMax : ℕ := (Finset.univ : Finset (Fin r)).sup Mj
      let N0 : ℕ := 2 * (2 * kMax) + (2 * MMax) + 2
      let j0 : Fin r := ⟨0, by omega⟩
      let Box : Set (Fin N0 → ℤ) := Set.pi Set.univ (fun _ => Set.Icc (-(kj j0 : ℤ)) (kj j0 : ℤ))
      have hBox_fin : Box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
      let evalPair : ZInvP p × (Fin N0 → ℤ) → ZInvP p := fun q => q.1 + ∑ t : Fin N0, q.2 t • seq t.val
      refine (((hFj_fin j0).prod hBox_fin).image evalPair).subset fun x hx => ?_
      rcases hSj j0 hx with ⟨⟨f0, u0⟩, ⟨hf0, hu0⟩, hx0⟩
      rcases mem_minkowskiPow_symGen_iff seq {t : ℕ | r ≤ t ∧ t % r ≠ j0.val} (kj j0) hu0 with ⟨c0, hc0s, hc0l1, rfl⟩
      have hzero_ge : ∀ t : ℕ, N0 ≤ t → c0 t = 0 := by
        intro t ht
        let jt : Fin r := ⟨t % r, Nat.mod_lt t (by omega)⟩
        rcases hSj jt hx with ⟨⟨fj, uj⟩, ⟨hfj, huj⟩, hxj⟩
        rcases mem_minkowskiPow_symGen_iff seq {s : ℕ | r ≤ s ∧ s % r ≠ jt.val} (kj jt) huj with ⟨cj, hcjs, hcjl1, rfl⟩
        have hcj_t : cj t = 0 := by
          by_contra hnz
          exact (hcjs t (Finsupp.mem_support_iff.mpr hnz)).2 rfl
        have hd_eq : ∑ s ∈ (c0 - cj).support, ((c0 - cj) s : ℝ) * ((seq s).val : ℝ) = (fj.val : ℝ) - (f0.val : ℝ) := by
          have hx0' : f0 + ∑ s ∈ c0.support, c0 s • seq s = x := hx0
          have hxj' : fj + ∑ s ∈ cj.support, cj s • seq s = x := hxj
          have hxe : ((f0 + ∑ s ∈ c0.support, c0 s • seq s).val : ℝ) =
              ((fj + ∑ s ∈ cj.support, cj s • seq s).val : ℝ) := by rw [hx0', hxj']
          have hadd0 : ((f0 + ∑ s ∈ c0.support, c0 s • seq s).val : ℝ) =
              (f0.val : ℝ) + ∑ s ∈ c0.support, (c0 s : ℝ) * ((seq s).val : ℝ) := by
            have h1 : ((f0 + ∑ s ∈ c0.support, c0 s • seq s).val : ℝ) =
                (f0.val : ℝ) + ((∑ s ∈ c0.support, c0 s • seq s).val : ℝ) := by
              change ((f0.val + (∑ s ∈ c0.support, c0 s • seq s).val : ℚ) : ℝ) = _; push_cast; rfl
            rw [h1, zInvP_sum_val_real]
          have haddj : ((fj + ∑ s ∈ cj.support, cj s • seq s).val : ℝ) =
              (fj.val : ℝ) + ∑ s ∈ cj.support, (cj s : ℝ) * ((seq s).val : ℝ) := by
            have h1 : ((fj + ∑ s ∈ cj.support, cj s • seq s).val : ℝ) =
                (fj.val : ℝ) + ((∑ s ∈ cj.support, cj s • seq s).val : ℝ) := by
              change ((fj.val + (∑ s ∈ cj.support, cj s • seq s).val : ℚ) : ℝ) = _; push_cast; rfl
            rw [h1, zInvP_sum_val_real]
          have hxe' : (f0.val : ℝ) + ∑ s ∈ c0.support, (c0 s : ℝ) * ((seq s).val : ℝ) =
              (fj.val : ℝ) + ∑ s ∈ cj.support, (cj s : ℝ) * ((seq s).val : ℝ) := by
            rwa [hadd0, haddj] at hxe
          let U := c0.support ∪ cj.support
          have hsub : (c0 - cj).support ⊆ U := fun s hs => by
            by_contra hnu
            have h1 : c0 s = 0 := Finsupp.notMem_support_iff.mp (fun h => hnu (Finset.mem_union_left _ h))
            have h2 : cj s = 0 := Finsupp.notMem_support_iff.mp (fun h => hnu (Finset.mem_union_right _ h))
            exact (Finsupp.mem_support_iff.mp hs) (by simp [h1, h2])
          rw [Finset.sum_subset hsub (fun s _ hns => by simp [Finsupp.notMem_support_iff.mp hns])]
          have hrew : ∑ s ∈ U, ((c0 - cj) s : ℝ) * ((seq s).val : ℝ) =
              (∑ s ∈ U, (c0 s : ℝ) * ((seq s).val : ℝ)) - (∑ s ∈ U, (cj s : ℝ) * ((seq s).val : ℝ)) := by
            rw [← Finset.sum_sub_distrib]; congr 1; ext s; simp [sub_mul]
          rw [hrew,
              ← Finset.sum_subset Finset.subset_union_left (fun s _ hns => by simp [Finsupp.notMem_support_iff.mp hns]),
              ← Finset.sum_subset Finset.subset_union_right (fun s _ hns => by simp [Finsupp.notMem_support_iff.mp hns])]
          linarith
        have hbd : |∑ s ∈ (c0 - cj).support, ((c0 - cj) s : ℝ) * ((seq s).val : ℝ)| ≤ ((2 * MMax : ℕ) : ℝ) := by
          rw [hd_eq]
          have h1 : |(fj.val : ℝ)| ≤ (MMax : ℝ) :=
            le_trans (hMj jt fj hfj) (by exact_mod_cast Finset.le_sup (f := Mj) (Finset.mem_univ jt))
          have h2 : |(f0.val : ℝ)| ≤ (MMax : ℝ) :=
            le_trans (hMj j0 f0 hf0) (by exact_mod_cast Finset.le_sup (f := Mj) (Finset.mem_univ j0))
          have htri := abs_sub (fj.val : ℝ) (f0.val : ℝ)
          push_cast; linarith
        have h0_zero : (c0 - cj) 0 = 0 := by
          have h1 : c0 0 = 0 := by by_contra hnz; have := (hc0s 0 (Finsupp.mem_support_iff.mpr hnz)).1; omega
          have h2 : cj 0 = 0 := by by_contra hnz; have := (hcjs 0 (Finsupp.mem_support_iff.mpr hnz)).1; omega
          simp [h1, h2]
        have hl1_diff : ∑ s ∈ (c0 - cj).support, ((c0 - cj) s).natAbs ≤ 2 * kMax := by
          let U := c0.support ∪ cj.support
          have hsub : (c0 - cj).support ⊆ U := fun s hs => by
            by_contra hnu
            have h1 : c0 s = 0 := Finsupp.notMem_support_iff.mp (fun h => hnu (Finset.mem_union_left _ h))
            have h2 : cj s = 0 := Finsupp.notMem_support_iff.mp (fun h => hnu (Finset.mem_union_right _ h))
            exact (Finsupp.mem_support_iff.mp hs) (by simp [h1, h2])
          have h1 : ∑ s ∈ (c0 - cj).support, ((c0 - cj) s).natAbs ≤
              ∑ s ∈ U, ((c0 s).natAbs + (cj s).natAbs) := by
            calc _ ≤ ∑ s ∈ U, ((c0 - cj) s).natAbs := Finset.sum_le_sum_of_subset hsub
              _ ≤ _ := Finset.sum_le_sum fun s _ => by
                simpa [sub_eq_add_neg] using Int.natAbs_add_le (c0 s) (-(cj s))
          rw [Finset.sum_add_distrib,
              ← Finset.sum_subset Finset.subset_union_left (fun s _ hns => by simp [Finsupp.notMem_support_iff.mp hns]),
              ← Finset.sum_subset Finset.subset_union_right (fun s _ hns => by simp [Finsupp.notMem_support_iff.mp hns])] at h1
          have hk0 : kj j0 ≤ kMax := Finset.le_sup (f := kj) (Finset.mem_univ j0)
          have hkj : kj jt ≤ kMax := Finset.le_sup (f := kj) (Finset.mem_univ jt)
          omega
        have hdiff0 := rapidGrowth_coeff_zero_of_ge p hp.out.two_le (fun s => ((seq s).val : ℝ))
          hlo hhi (2 * kMax) (2 * MMax) (c0 - cj) h0_zero hl1_diff hbd t ht
        simp [hcj_t] at hdiff0
        exact hdiff0
      refine ⟨(f0, fun t : Fin N0 => c0 t.val), ⟨hf0, fun t _ => ?_⟩, ?_⟩
      · have hle : (c0 t.val).natAbs ≤ kj j0 := by
          by_cases hmem : t.val ∈ c0.support
          · exact le_trans (Finset.single_le_sum (f := fun s => (c0 s).natAbs) (fun _ _ => Nat.zero_le _) hmem) hc0l1
          · rw [Finsupp.notMem_support_iff.mp hmem]; simp
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · dsimp only [evalPair]
        rw [← hx0]; congr 1
        have hsub : c0.support ⊆ Finset.range N0 := fun t ht => by
          rw [Finset.mem_range]; by_contra hge
          exact (Finsupp.mem_support_iff.mp ht) (hzero_ge t (by omega))
        rw [Finset.sum_subset hsub (fun t _ hnt => by simp [Finsupp.notMem_support_iff.mp hnt]),
            ← Fin.sum_univ_eq_sum_range]
    · intro hfin j
      exact (B j).finite_mem hfin
  have hSfull : subgroupClosure (iInterBorn B).toGroupBornologyIdeal = (padicBorn p).toGroupBornologyIdeal := by
    rw [hfull]; exact (subgroupClosure_ZInvP_trinity p).2.2
  exact ⟨B, hproper, hfull, hSfull, by rw [hSfull]; exact bqEnd_ZInvP_padic_ringEquiv_Qp p⟩

end JointInformationAndMultiwayThreshold

/-! ## Section 4 · Flagship C1–C3: Universal Global Exactification & Sharp Archimedean Obstruction -/

section GlobalExactification

/-- Canonical quotient projection `G ⧸ K₁ →+ G ⧸ K₂` for `K₁ ≤ K₂`. -/
def qmapId {G : Type*} [AddCommGroup G] {K₁ K₂ : AddSubgroup G} (h : K₁ ≤ K₂) :
    (G ⧸ K₁) →+ (G ⧸ K₂) :=
  QuotientAddGroup.map K₁ K₂ (AddMonoidHom.id G) (by simpa using h)

/-- A bornological exact quotient homomorphism `φ : G →+ G ⧸ K` with `K ∈ B` that maps every
    bounded subgroup `H ∈ B` to `0` in some larger bounded quotient `G ⧸ K'`. -/
structure IndQuotMap (G : Type*) [AddCommGroup G] (B : GroupBornologyIdeal G) where
  K : AddSubgroup G
  K_mem : (K : Set G) ∈ B.sets
  hom : G →+ (G ⧸ K)
  born_compat : ∀ (H : AddSubgroup G), (H : Set G) ∈ B.sets →
    ∃ (K' : AddSubgroup G), (K' : Set G) ∈ B.sets ∧ ∃ (hle : K ≤ K'),
      ∀ x ∈ H, qmapId hle (hom x) = 0

/-- Eventual-agreement equivalence on `IndQuotMap G B`. -/
def IndQuotEquiv {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (φ ψ : IndQuotMap G B) : Prop :=
  ∃ (K : AddSubgroup G), (K : Set G) ∈ B.sets ∧ ∃ (hφ : φ.K ≤ K) (hψ : ψ.K ≤ K),
    ∀ x : G, qmapId hφ (φ.hom x) = qmapId hψ (ψ.hom x)

theorem sup_subgroup_mem {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {H₁ H₂ : AddSubgroup G}
    (h1 : (H₁ : Set G) ∈ B.sets) (h2 : (H₂ : Set G) ∈ B.sets) :
    ((H₁ ⊔ H₂ : AddSubgroup G) : Set G) ∈ B.sets := by
  have hsum : (fun p : G × G => p.1 + p.2) '' ((H₁ : Set G) ×ˢ (H₂ : Set G)) ∈ B.sets := B.add_mem h1 h2
  have hsub : ((H₁ ⊔ H₂ : AddSubgroup G) : Set G) ⊆ (fun p : G × G => p.1 + p.2) '' ((H₁ : Set G) ×ˢ (H₂ : Set G)) := by
    intro x hx
    rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  exact B.subset_mem hsub hsum

/-- Helper: `qmapId` functoriality on `id`. -/
private theorem qmap_comp_id {G : Type*} [AddCommGroup G] {K₁ K₂ K₃ : AddSubgroup G}
    (h12 : K₁ ≤ K₂) (h23 : K₂ ≤ K₃) (u : G ⧸ K₁) :
    qmapId h23 (qmapId h12 u) = qmapId (le_trans h12 h23) u := by
  refine QuotientAddGroup.induction_on u fun x => rfl

def indQuotSetoid (G : Type*) [AddCommGroup G] (B : GroupBornologyIdeal G) : Setoid (IndQuotMap G B) where
  r := IndQuotEquiv
  iseqv :=
    ⟨fun φ => ⟨φ.K, φ.K_mem, le_rfl, le_rfl, fun _ => rfl⟩,
     fun ⟨K, hK, h1, h2, heq⟩ => ⟨K, hK, h2, h1, fun x => (heq x).symm⟩,
     fun {φ ψ χ} ⟨K1, hK1, hφ1, hψ1, heq1⟩ ⟨K2, hK2, hψ2, hχ2, heq2⟩ =>
       ⟨K1 ⊔ K2, sup_subgroup_mem hK1 hK2,
        le_trans hφ1 le_sup_left, le_trans hχ2 le_sup_right, fun x => by
          have h1 := congrArg (qmapId (le_sup_left : K1 ≤ K1 ⊔ K2)) (heq1 x)
          have h2 := congrArg (qmapId (le_sup_right : K2 ≤ K1 ⊔ K2)) (heq2 x)
          rw [qmap_comp_id hφ1 le_sup_left, qmap_comp_id hψ1 le_sup_left] at h1
          rw [qmap_comp_id hψ2 le_sup_right, qmap_comp_id hχ2 le_sup_right] at h2
          exact h1.trans h2⟩⟩

/-- The Ind-quotient endomorphism ring `IndQuotEnd G B` (representing `End_{Ind-Ab}((G/H)_{H ∈ ℋ(B)})`). -/
def IndQuotEnd (G : Type*) [AddCommGroup G] (B : GroupBornologyIdeal G) : Type _ :=
  Quotient (indQuotSetoid G B)

theorem bot_subgroup_mem {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    ((⊥ : AddSubgroup G) : Set G) ∈ B.sets := by
  have h : ((⊥ : AddSubgroup G) : Set G) = {0} := by ext x; simp
  rw [h]; exact B.zero_mem

def indQuotZero {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) : IndQuotMap G B where
  K := ⊥
  K_mem := bot_subgroup_mem B
  hom := 0
  born_compat _ _ := ⟨⊥, bot_subgroup_mem B, le_rfl, fun _ _ => by simp⟩

def indQuotId {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) : IndQuotMap G B where
  K := ⊥
  K_mem := bot_subgroup_mem B
  hom := QuotientAddGroup.mk' ⊥
  born_compat H hH := ⟨H, hH, bot_le, fun x hx => by
    change (QuotientAddGroup.mk x : G ⧸ H) = 0
    exact (QuotientAddGroup.eq_zero_iff x).mpr hx⟩

def indQuotAdd {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (φ ψ : IndQuotMap G B) : IndQuotMap G B where
  K := φ.K ⊔ ψ.K
  K_mem := sup_subgroup_mem φ.K_mem ψ.K_mem
  hom := (qmapId le_sup_left).comp φ.hom + (qmapId le_sup_right).comp ψ.hom
  born_compat H hH := by
    rcases φ.born_compat H hH with ⟨K1, hK1, hφ1, h1⟩
    rcases ψ.born_compat H hH with ⟨K2, hK2, hψ2, h2⟩
    refine ⟨K1 ⊔ K2, sup_subgroup_mem hK1 hK2, sup_le_sup hφ1 hψ2, fun x hx => ?_⟩
    rw [AddMonoidHom.add_apply, map_add, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    have ha : qmapId (sup_le_sup hφ1 hψ2) (qmapId le_sup_left (φ.hom x)) = 0 := by
      rw [qmap_comp_id le_sup_left (sup_le_sup hφ1 hψ2), ← qmap_comp_id hφ1 le_sup_left, h1 x hx, map_zero]
    have hb : qmapId (sup_le_sup hφ1 hψ2) (qmapId le_sup_right (ψ.hom x)) = 0 := by
      rw [qmap_comp_id le_sup_right (sup_le_sup hφ1 hψ2), ← qmap_comp_id hψ2 le_sup_right, h2 x hx, map_zero]
    rw [ha, hb, add_zero]

def indQuotNeg {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (φ : IndQuotMap G B) : IndQuotMap G B where
  K := φ.K
  K_mem := φ.K_mem
  hom := -φ.hom
  born_compat H hH := by
    rcases φ.born_compat H hH with ⟨K', hK', hle, hkill⟩
    exact ⟨K', hK', hle, fun x hx => by
      change qmapId hle (-(φ.hom x)) = 0
      rw [map_neg, hkill x hx, neg_zero]⟩

/-- Exact composition of Ind-quotient maps via bornological quotient descent. -/
noncomputable def indQuotComp {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (ψ φ : IndQuotMap G B) : IndQuotMap G B := by
  let K1 := (ψ.born_compat φ.K φ.K_mem).choose
  have hspec := (ψ.born_compat φ.K φ.K_mem).choose_spec
  have hle1 : ψ.K ≤ K1 := hspec.2.elim fun h _ => h
  have hkill1 : ∀ x ∈ φ.K, qmapId hle1 (ψ.hom x) = 0 := hspec.2.elim fun _ h => h
  let ψbar : (G ⧸ φ.K) →+ (G ⧸ K1) :=
    QuotientAddGroup.lift φ.K ((qmapId hle1).comp ψ.hom) hkill1
  exact
    { K := K1
      K_mem := hspec.1
      hom := ψbar.comp φ.hom
      born_compat := fun H hH => by
        rcases φ.born_compat H hH with ⟨Kf, hKf, hφKf, hφH⟩
        rcases ψ.born_compat Kf hKf with ⟨K2, hK2, hψK2, hψKf⟩
        refine ⟨K1 ⊔ K2, sup_subgroup_mem hspec.1 hK2, le_sup_left, fun x hx => ?_⟩
        obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (φ.hom x)
        have hyKf : y ∈ Kf := by
          have h0 := hφH x hx
          rw [← hy] at h0
          exact (QuotientAddGroup.eq_zero_iff y).mp h0
        change qmapId le_sup_left (ψbar (φ.hom x)) = 0
        rw [← hy]
        change qmapId le_sup_left (qmapId hle1 (ψ.hom y)) = 0
        rw [qmap_comp_id hle1 le_sup_left, ← qmap_comp_id hψK2 le_sup_right, hψKf y hyKf, map_zero] }

private theorem indQuotComp_K_ge {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (ψ φ : IndQuotMap G B) : ψ.K ≤ (indQuotComp ψ φ).K :=
  (ψ.born_compat φ.K φ.K_mem).choose_spec.2.elim fun h _ => h

private theorem indQuotComp_eval_at {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (ψ φ : IndQuotMap G B) (x y : G) (hy : φ.hom x = QuotientAddGroup.mk y)
    {K : AddSubgroup G} (hK1 : (indQuotComp ψ φ).K ≤ K) (hKψ : ψ.K ≤ K) :
    qmapId hK1 ((indQuotComp ψ φ).hom x) = qmapId hKψ (ψ.hom y) := by
  have hle : ψ.K ≤ (indQuotComp ψ φ).K := indQuotComp_K_ge ψ φ
  have hkill : ∀ z ∈ φ.K, qmapId hle (ψ.hom z) = 0 :=
    (ψ.born_compat φ.K φ.K_mem).choose_spec.2.elim fun _ h => h
  have hstep : (indQuotComp ψ φ).hom x = qmapId hle (ψ.hom y) := by
    change QuotientAddGroup.lift φ.K ((qmapId hle).comp ψ.hom) hkill (φ.hom x) = _
    rw [hy]; rfl
  rw [hstep, qmap_comp_id hle hK1]

theorem indQuotAdd_congr {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {φ₁ φ₂ ψ₁ ψ₂ : IndQuotMap G B} (hφ : IndQuotEquiv φ₁ φ₂) (hψ : IndQuotEquiv ψ₁ ψ₂) :
    IndQuotEquiv (indQuotAdd φ₁ ψ₁) (indQuotAdd φ₂ ψ₂) := by
  rcases hφ with ⟨Kφ, hKφ, hφ1, hφ2, heqφ⟩
  rcases hψ with ⟨Kψ, hKψ, hψ1, hψ2, heqψ⟩
  refine ⟨Kφ ⊔ Kψ, sup_subgroup_mem hKφ hKψ, sup_le_sup hφ1 hψ1, sup_le_sup hφ2 hψ2, fun x => ?_⟩
  change qmapId (sup_le_sup hφ1 hψ1) (qmapId le_sup_left (φ₁.hom x) + qmapId le_sup_right (ψ₁.hom x)) =
    qmapId (sup_le_sup hφ2 hψ2) (qmapId le_sup_left (φ₂.hom x) + qmapId le_sup_right (ψ₂.hom x))
  rw [map_add, map_add,
      qmap_comp_id le_sup_left (sup_le_sup hφ1 hψ1), qmap_comp_id le_sup_right (sup_le_sup hφ1 hψ1),
      qmap_comp_id le_sup_left (sup_le_sup hφ2 hψ2), qmap_comp_id le_sup_right (sup_le_sup hφ2 hψ2),
      ← qmap_comp_id hφ1 le_sup_left, ← qmap_comp_id hψ1 le_sup_right,
      ← qmap_comp_id hφ2 le_sup_left, ← qmap_comp_id hψ2 le_sup_right,
      heqφ x, heqψ x]

theorem indQuotNeg_congr {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {φ₁ φ₂ : IndQuotMap G B} (hφ : IndQuotEquiv φ₁ φ₂) :
    IndQuotEquiv (indQuotNeg φ₁) (indQuotNeg φ₂) := by
  rcases hφ with ⟨K, hK, h1, h2, heq⟩
  exact ⟨K, hK, h1, h2, fun x => by
    change qmapId h1 (-(φ₁.hom x)) = qmapId h2 (-(φ₂.hom x))
    rw [map_neg, map_neg, heq x]⟩

theorem indQuotComp_congr {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {ψ₁ ψ₂ φ₁ φ₂ : IndQuotMap G B} (hψ : IndQuotEquiv ψ₁ ψ₂) (hφ : IndQuotEquiv φ₁ φ₂) :
    IndQuotEquiv (indQuotComp ψ₁ φ₁) (indQuotComp ψ₂ φ₂) := by
  rcases hψ with ⟨Kψ, hKψ, hψ1, hψ2, heqψ⟩
  rcases hφ with ⟨Kφ, hKφ, hφ1, hφ2, heqφ⟩
  rcases ψ₁.born_compat Kφ hKφ with ⟨L1, hL1, hψL1, hkill⟩
  let K := ((indQuotComp ψ₁ φ₁).K ⊔ (indQuotComp ψ₂ φ₂).K) ⊔ (Kψ ⊔ L1)
  have hK : (K : Set G) ∈ B.sets :=
    sup_subgroup_mem (sup_subgroup_mem (indQuotComp ψ₁ φ₁).K_mem (indQuotComp ψ₂ φ₂).K_mem)
      (sup_subgroup_mem hKψ hL1)
  have hc1 : (indQuotComp ψ₁ φ₁).K ≤ K := le_trans le_sup_left le_sup_left
  have hc2 : (indQuotComp ψ₂ φ₂).K ≤ K := le_trans le_sup_right le_sup_left
  have hKψK : Kψ ≤ K := le_trans le_sup_left le_sup_right
  have hL1K : L1 ≤ K := le_trans le_sup_right le_sup_right
  refine ⟨K, hK, hc1, hc2, fun x => ?_⟩
  obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (φ₁.hom x)
  obtain ⟨y₂, hy₂⟩ := QuotientAddGroup.mk_surjective (φ₂.hom x)
  have hdiff : y₁ - y₂ ∈ Kφ := by
    have h := heqφ x
    rw [← hy₁, ← hy₂] at h
    have h0 : (QuotientAddGroup.mk (y₁ - y₂) : G ⧸ Kφ) = 0 := by
      change (QuotientAddGroup.mk y₁ : G ⧸ Kφ) - (QuotientAddGroup.mk y₂ : G ⧸ Kφ) = 0
      rw [sub_eq_zero]; exact h
    exact (QuotientAddGroup.eq_zero_iff (y₁ - y₂)).mp h0
  rw [indQuotComp_eval_at ψ₁ φ₁ x y₁ hy₁.symm hc1 (le_trans hψ1 hKψK),
      indQuotComp_eval_at ψ₂ φ₂ x y₂ hy₂.symm hc2 (le_trans hψ2 hKψK)]
  have hψeq : qmapId (le_trans hψ2 hKψK) (ψ₂.hom y₂) = qmapId (le_trans hψ1 hKψK) (ψ₁.hom y₂) := by
    rw [← qmap_comp_id hψ2 hKψK, ← qmap_comp_id hψ1 hKψK, heqψ y₂]
  rw [hψeq, ← sub_eq_zero, ← map_sub, ← map_sub, ← qmap_comp_id hψL1 hL1K, hkill (y₁ - y₂) hdiff, map_zero]

noncomputable instance instZeroIndQuotEnd {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    Zero (IndQuotEnd G B) := ⟨Quotient.mk (indQuotSetoid G B) (indQuotZero B)⟩
noncomputable instance instOneIndQuotEnd {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    One (IndQuotEnd G B) := ⟨Quotient.mk (indQuotSetoid G B) (indQuotId B)⟩
noncomputable instance instAddIndQuotEnd {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    Add (IndQuotEnd G B) :=
  ⟨Quotient.lift₂ (fun φ ψ => Quotient.mk (indQuotSetoid G B) (indQuotAdd φ ψ))
    (fun _ _ _ _ h1 h2 => Quotient.sound (indQuotAdd_congr h1 h2))⟩
noncomputable instance instNegIndQuotEnd {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    Neg (IndQuotEnd G B) :=
  ⟨Quotient.lift (fun φ => Quotient.mk (indQuotSetoid G B) (indQuotNeg φ))
    (fun _ _ h => Quotient.sound (indQuotNeg_congr h))⟩
noncomputable instance instMulIndQuotEnd {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    Mul (IndQuotEnd G B) :=
  ⟨Quotient.lift₂ (fun ψ φ => Quotient.mk (indQuotSetoid G B) (indQuotComp ψ φ))
    (fun _ _ _ _ h1 h2 => Quotient.sound (indQuotComp_congr h1 h2))⟩

noncomputable instance instRingIndQuotEnd {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    Ring (IndQuotEnd G B) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := Quotient.inductionOn₃ a b c fun φ ψ χ => Quotient.sound <| by
    let K := (φ.K ⊔ ψ.K) ⊔ χ.K
    have hK : (K : Set G) ∈ B.sets := sup_subgroup_mem (sup_subgroup_mem φ.K_mem ψ.K_mem) χ.K_mem
    have hR : φ.K ⊔ (ψ.K ⊔ χ.K) ≤ K := sup_le (le_trans le_sup_left le_sup_left)
      (sup_le (le_trans le_sup_right le_sup_left) le_sup_right)
    refine ⟨K, hK, le_rfl, hR, fun x => ?_⟩
    change qmapId le_rfl (qmapId le_sup_left (qmapId le_sup_left (φ.hom x) + qmapId le_sup_right (ψ.hom x)) +
        qmapId le_sup_right (χ.hom x)) =
      qmapId hR (qmapId le_sup_left (φ.hom x) +
        qmapId le_sup_right (qmapId le_sup_left (ψ.hom x) + qmapId le_sup_right (χ.hom x)))
    simp only [map_add, qmap_comp_id]
    abel
  zero_add a := Quotient.inductionOn a fun φ => Quotient.sound <|
    ⟨φ.K, φ.K_mem, sup_le bot_le le_rfl, le_rfl, fun x => by
      change qmapId (sup_le bot_le le_rfl) (qmapId le_sup_left (0 : G ⧸ (⊥ : AddSubgroup G)) +
        qmapId le_sup_right (φ.hom x)) = qmapId le_rfl (φ.hom x)
      rw [map_add, map_zero, map_zero, zero_add, qmap_comp_id le_sup_right (sup_le bot_le le_rfl)]⟩
  add_zero a := Quotient.inductionOn a fun φ => Quotient.sound <|
    ⟨φ.K, φ.K_mem, sup_le le_rfl bot_le, le_rfl, fun x => by
      change qmapId (sup_le le_rfl bot_le) (qmapId le_sup_left (φ.hom x) +
        qmapId le_sup_right (0 : G ⧸ (⊥ : AddSubgroup G))) = qmapId le_rfl (φ.hom x)
      rw [map_add, map_zero, map_zero, add_zero, qmap_comp_id le_sup_left (sup_le le_rfl bot_le)]⟩
  neg_add_cancel a := Quotient.inductionOn a fun φ => Quotient.sound <|
    ⟨φ.K, φ.K_mem, sup_le le_rfl le_rfl, bot_le, fun x => by
      change qmapId (sup_le le_rfl le_rfl) (qmapId le_sup_left (-(φ.hom x)) +
        qmapId le_sup_right (φ.hom x)) = qmapId bot_le (0 : G ⧸ (⊥ : AddSubgroup G))
      simp only [map_neg, map_zero, neg_add_cancel]⟩
  add_comm a b := Quotient.inductionOn₂ a b fun φ ψ => Quotient.sound <|
    ⟨φ.K ⊔ ψ.K, sup_subgroup_mem φ.K_mem ψ.K_mem, le_rfl, sup_le le_sup_right le_sup_left, fun x => by
      change qmapId le_rfl (qmapId le_sup_left (φ.hom x) + qmapId le_sup_right (ψ.hom x)) =
        qmapId (sup_le le_sup_right le_sup_left) (qmapId le_sup_left (ψ.hom x) + qmapId le_sup_right (φ.hom x))
      rw [map_add, map_add,
          qmap_comp_id le_sup_left le_rfl, qmap_comp_id le_sup_right le_rfl,
          qmap_comp_id le_sup_left (sup_le le_sup_right le_sup_left),
          qmap_comp_id le_sup_right (sup_le le_sup_right le_sup_left)]
      abel⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun χ ψ φ => Quotient.sound <| by
    let K := (indQuotComp (indQuotComp χ ψ) φ).K ⊔ (indQuotComp χ (indQuotComp ψ φ)).K
    have hK : (K : Set G) ∈ B.sets :=
      sup_subgroup_mem (indQuotComp (indQuotComp χ ψ) φ).K_mem (indQuotComp χ (indQuotComp ψ φ)).K_mem
    have hχK : χ.K ≤ K := le_trans (indQuotComp_K_ge χ (indQuotComp ψ φ)) le_sup_right
    have hχψK : (indQuotComp χ ψ).K ≤ K := le_trans (indQuotComp_K_ge (indQuotComp χ ψ) φ) le_sup_left
    refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (φ.hom x)
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (ψ.hom y)
    have hψφ : (indQuotComp ψ φ).hom x = QuotientAddGroup.mk z := by
      have hle : ψ.K ≤ (indQuotComp ψ φ).K := indQuotComp_K_ge ψ φ
      have hkill : ∀ w ∈ φ.K, qmapId hle (ψ.hom w) = 0 :=
        (ψ.born_compat φ.K φ.K_mem).choose_spec.2.elim fun _ h => h
      change QuotientAddGroup.lift φ.K ((qmapId hle).comp ψ.hom) hkill (φ.hom x) = _
      rw [← hy]
      change qmapId hle (ψ.hom y) = _
      rw [← hz]; rfl
    rw [indQuotComp_eval_at (indQuotComp χ ψ) φ x y hy.symm le_sup_left hχψK,
        indQuotComp_eval_at χ ψ y z hz.symm hχψK hχK,
        indQuotComp_eval_at χ (indQuotComp ψ φ) x z hψφ le_sup_right hχK]
  one_mul a := Quotient.inductionOn a fun φ => Quotient.sound <| by
    let K := (indQuotComp (indQuotId B) φ).K ⊔ φ.K
    have hK : (K : Set G) ∈ B.sets := sup_subgroup_mem (indQuotComp (indQuotId B) φ).K_mem φ.K_mem
    refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (φ.hom x)
    rw [indQuotComp_eval_at (indQuotId B) φ x y hy.symm le_sup_left bot_le, ← hy]
    rfl
  mul_one a := Quotient.inductionOn a fun ψ => Quotient.sound <| by
    let K := (indQuotComp ψ (indQuotId B)).K ⊔ ψ.K
    have hK : (K : Set G) ∈ B.sets := sup_subgroup_mem (indQuotComp ψ (indQuotId B)).K_mem ψ.K_mem
    refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
    exact indQuotComp_eval_at ψ (indQuotId B) x x rfl le_sup_left le_sup_right
  zero_mul a := Quotient.inductionOn a fun φ => Quotient.sound <| by
    let K := (indQuotComp (indQuotZero B) φ).K
    refine ⟨K, (indQuotComp (indQuotZero B) φ).K_mem, le_rfl, bot_le, fun x => ?_⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (φ.hom x)
    rw [indQuotComp_eval_at (indQuotZero B) φ x y hy.symm le_rfl bot_le]
    change qmapId bot_le (0 : G ⧸ (⊥ : AddSubgroup G)) = qmapId bot_le (0 : G ⧸ (⊥ : AddSubgroup G))
    rfl
  mul_zero a := Quotient.inductionOn a fun ψ => Quotient.sound <| by
    let K := (indQuotComp ψ (indQuotZero B)).K
    have hψK : ψ.K ≤ K := indQuotComp_K_ge ψ (indQuotZero B)
    refine ⟨K, (indQuotComp ψ (indQuotZero B)).K_mem, le_rfl, bot_le, fun x => ?_⟩
    rw [indQuotComp_eval_at ψ (indQuotZero B) x 0 rfl le_rfl hψK]
    change qmapId hψK (ψ.hom 0) = qmapId bot_le (0 : G ⧸ (⊥ : AddSubgroup G))
    rw [map_zero, map_zero, map_zero]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun ψ φ₁ φ₂ => Quotient.sound <| by
    let K := (indQuotComp ψ (indQuotAdd φ₁ φ₂)).K ⊔ ((indQuotComp ψ φ₁).K ⊔ (indQuotComp ψ φ₂).K)
    have hK : (K : Set G) ∈ B.sets :=
      sup_subgroup_mem (indQuotComp ψ (indQuotAdd φ₁ φ₂)).K_mem
        (sup_subgroup_mem (indQuotComp ψ φ₁).K_mem (indQuotComp ψ φ₂).K_mem)
    have hψK : ψ.K ≤ K := le_trans (indQuotComp_K_ge ψ (indQuotAdd φ₁ φ₂)) le_sup_left
    refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
    obtain ⟨y₁, hy₁⟩ := QuotientAddGroup.mk_surjective (φ₁.hom x)
    obtain ⟨y₂, hy₂⟩ := QuotientAddGroup.mk_surjective (φ₂.hom x)
    have hsum : (indQuotAdd φ₁ φ₂).hom x = QuotientAddGroup.mk (y₁ + y₂) := by
      change qmapId le_sup_left (φ₁.hom x) + qmapId le_sup_right (φ₂.hom x) = _
      rw [← hy₁, ← hy₂]; rfl
    rw [indQuotComp_eval_at ψ (indQuotAdd φ₁ φ₂) x (y₁ + y₂) hsum le_sup_left hψK, map_add, map_add]
    change _ = qmapId le_sup_right
        (qmapId le_sup_left ((indQuotComp ψ φ₁).hom x) + qmapId le_sup_right ((indQuotComp ψ φ₂).hom x))
    rw [map_add, qmap_comp_id le_sup_left le_sup_right, qmap_comp_id le_sup_right le_sup_right,
        indQuotComp_eval_at ψ φ₁ x y₁ hy₁.symm (le_trans le_sup_left le_sup_right) hψK,
        indQuotComp_eval_at ψ φ₂ x y₂ hy₂.symm (le_trans le_sup_right le_sup_right) hψK]
  right_distrib a b c := Quotient.inductionOn₃ a b c fun ψ₁ ψ₂ φ => Quotient.sound <| by
    let K := (indQuotComp (indQuotAdd ψ₁ ψ₂) φ).K ⊔ ((indQuotComp ψ₁ φ).K ⊔ (indQuotComp ψ₂ φ).K)
    have hK : (K : Set G) ∈ B.sets :=
      sup_subgroup_mem (indQuotComp (indQuotAdd ψ₁ ψ₂) φ).K_mem
        (sup_subgroup_mem (indQuotComp ψ₁ φ).K_mem (indQuotComp ψ₂ φ).K_mem)
    have h12K : ψ₁.K ⊔ ψ₂.K ≤ K := le_trans (indQuotComp_K_ge (indQuotAdd ψ₁ ψ₂) φ) le_sup_left
    refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (φ.hom x)
    rw [indQuotComp_eval_at (indQuotAdd ψ₁ ψ₂) φ x y hy.symm le_sup_left h12K]
    change qmapId h12K (qmapId le_sup_left (ψ₁.hom y) + qmapId le_sup_right (ψ₂.hom y)) =
      qmapId le_sup_right (qmapId le_sup_left ((indQuotComp ψ₁ φ).hom x) + qmapId le_sup_right ((indQuotComp ψ₂ φ).hom x))
    rw [map_add, map_add,
        qmap_comp_id le_sup_left h12K, qmap_comp_id le_sup_right h12K,
        qmap_comp_id le_sup_left le_sup_right, qmap_comp_id le_sup_right le_sup_right,
        indQuotComp_eval_at ψ₁ φ x y hy.symm (le_trans le_sup_left le_sup_right) (le_trans le_sup_left h12K),
        indQuotComp_eval_at ψ₂ φ x y hy.symm (le_trans le_sup_right le_sup_right) (le_trans le_sup_right h12K)]

theorem closure_mem_of_sat {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    (hsat : subgroupClosure B = B) {S : Set G} (hS : S ∈ B.sets) :
    ((AddSubgroup.closure S : AddSubgroup G) : Set G) ∈ B.sets := by
  have hmem : ((AddSubgroup.closure S : AddSubgroup G) : Set G) ∈ (subgroupClosure B).sets :=
    ⟨S, hS, Set.Subset.rfl⟩
  rwa [hsat] at hmem

/-- **Universal Global Exactification Theorem (Flagship C1–C2):**
    For EVERY abelian group `G` and EVERY subgroup-saturated `GroupBornologyIdeal G` `B`
    (`subgroupClosure B = B`), the bornological quasi-endomorphism ring `BQEnd G B` is
    canonically ring-isomorphic to the exact Ind-quotient endomorphism ring `IndQuotEnd G B`
    representing `End_{Ind-Ab}((G/H)_{H ∈ ℋ(B)})` — every quasi-endomorphism exactifies globally! -/
noncomputable def global_exactification_ringEquiv {G : Type*} [AddCommGroup G]
    (B : GroupBornologyIdeal G) (hsat : subgroupClosure B = B) :
    BQEnd G B ≃+* IndQuotEnd G B := by
  -- Forward map on representatives: f ↦ (K = closure(D_f), x ↦ mk(f x))
  let mkInd : BQMap G B → IndQuotMap G B := fun f =>
    let D := f.defect_bounded.choose
    let hD := f.defect_bounded.choose_spec
    let K := AddSubgroup.closure D
    { K := K
      K_mem := closure_mem_of_sat hsat hD.1
      hom :=
        { toFun := fun x => QuotientAddGroup.mk (f.toFun x)
          map_zero' := by
            have h0 : f.toFun 0 ∈ K := by
              have hdef0 := hD.2 0 0
              have hrew : f.toFun (0 + 0) - f.toFun 0 - f.toFun 0 = -(f.toFun 0) := by simp
              rw [hrew] at hdef0
              have hneg : -(f.toFun 0) ∈ K := AddSubgroup.subset_closure hdef0
              simpa using K.neg_mem hneg
            exact (QuotientAddGroup.eq_zero_iff (f.toFun 0)).mpr h0
          map_add' := fun x y => by
            have hd : f.toFun (x + y) - (f.toFun x + f.toFun y) ∈ K := by
              have hdef := hD.2 x y
              have hrew : f.toFun (x + y) - f.toFun x - f.toFun y = f.toFun (x + y) - (f.toFun x + f.toFun y) := by abel
              rw [hrew] at hdef
              exact AddSubgroup.subset_closure hdef
            have h0 : (QuotientAddGroup.mk (f.toFun (x + y) - (f.toFun x + f.toFun y)) : G ⧸ K) = 0 :=
              (QuotientAddGroup.eq_zero_iff _).mpr hd
            change (QuotientAddGroup.mk (f.toFun (x + y)) : G ⧸ K) =
              (QuotientAddGroup.mk (f.toFun x + f.toFun y) : G ⧸ K)
            rw [← sub_eq_zero]
            exact h0 }
      born_compat := fun H hH => by
        let K' := K ⊔ AddSubgroup.closure (f.toFun '' (H : Set G))
        have hK' : (K' : Set G) ∈ B.sets :=
          sup_subgroup_mem (closure_mem_of_sat hsat hD.1) (closure_mem_of_sat hsat (f.bornologous hH))
        refine ⟨K', hK', le_sup_left, fun x hx => ?_⟩
        change (QuotientAddGroup.mk (f.toFun x) : G ⧸ K') = 0
        exact (QuotientAddGroup.eq_zero_iff _).mpr
          (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨x, hx, rfl⟩)) }
  have hmkInd_congr : ∀ {f g : BQMap G B}, BQEquiv f g → IndQuotEquiv (mkInd f) (mkInd g) := by
    intro f g ⟨D, hD, hfg⟩
    let K := ((mkInd f).K ⊔ (mkInd g).K) ⊔ AddSubgroup.closure D
    have hK : (K : Set G) ∈ B.sets :=
      sup_subgroup_mem (sup_subgroup_mem (mkInd f).K_mem (mkInd g).K_mem) (closure_mem_of_sat hsat hD)
    refine ⟨K, hK, le_trans le_sup_left le_sup_left, le_trans le_sup_right le_sup_left, fun x => ?_⟩
    change (QuotientAddGroup.mk (f.toFun x) : G ⧸ K) = (QuotientAddGroup.mk (g.toFun x) : G ⧸ K)
    rw [← sub_eq_zero]
    exact (QuotientAddGroup.eq_zero_iff (f.toFun x - g.toFun x)).mpr
      (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (hfg x)))
  let toFunQ : BQEnd G B → IndQuotEnd G B :=
    Quotient.lift (fun f => Quotient.mk (indQuotSetoid G B) (mkInd f))
      (fun _ _ h => Quotient.sound (hmkInd_congr h))
  -- Inverse map on representatives: φ ↦ (x ↦ section(φ.hom x))
  let mkBQ : IndQuotMap G B → BQMap G B := fun φ =>
    { toFun := fun x => (QuotientAddGroup.mk_surjective (φ.hom x)).choose
      bornologous := fun {S} hS => by
        let H := AddSubgroup.closure S
        have hH : (H : Set G) ∈ B.sets := closure_mem_of_sat hsat hS
        rcases φ.born_compat H hH with ⟨K', hK', hle, hkill⟩
        refine B.subset_mem ?_ hK'
        rintro _ ⟨x, hx, rfl⟩
        have hsec : QuotientAddGroup.mk ((QuotientAddGroup.mk_surjective (φ.hom x)).choose) = φ.hom x :=
          (QuotientAddGroup.mk_surjective (φ.hom x)).choose_spec
        have h0 := hkill x (AddSubgroup.subset_closure hx)
        rw [← hsec] at h0
        exact (QuotientAddGroup.eq_zero_iff _).mp h0
      defect_bounded := by
        refine ⟨(φ.K : Set G), φ.K_mem, fun x y => ?_⟩
        have hxy := (QuotientAddGroup.mk_surjective (φ.hom (x + y))).choose_spec
        have hx := (QuotientAddGroup.mk_surjective (φ.hom x)).choose_spec
        have hy := (QuotientAddGroup.mk_surjective (φ.hom y)).choose_spec
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change (QuotientAddGroup.mk ((QuotientAddGroup.mk_surjective (φ.hom (x + y))).choose) : G ⧸ φ.K) -
          (QuotientAddGroup.mk ((QuotientAddGroup.mk_surjective (φ.hom x)).choose) : G ⧸ φ.K) -
          (QuotientAddGroup.mk ((QuotientAddGroup.mk_surjective (φ.hom y)).choose) : G ⧸ φ.K) = 0
        rw [hxy, hx, hy, map_add]; abel }
  have hmkBQ_congr : ∀ {φ ψ : IndQuotMap G B}, IndQuotEquiv φ ψ → BQEquiv (mkBQ φ) (mkBQ ψ) := by
    intro φ ψ ⟨K, hK, hφ, hψ, heq⟩
    refine ⟨(K : Set G), hK, fun x => ?_⟩
    apply (QuotientAddGroup.eq_zero_iff _).mp
    have h1 := congrArg (qmapId hφ) ((QuotientAddGroup.mk_surjective (φ.hom x)).choose_spec)
    have h2 := congrArg (qmapId hψ) ((QuotientAddGroup.mk_surjective (ψ.hom x)).choose_spec)
    change (QuotientAddGroup.mk ((mkBQ φ).toFun x) : G ⧸ K) -
      (QuotientAddGroup.mk ((mkBQ ψ).toFun x) : G ⧸ K) = 0
    change (QuotientAddGroup.mk ((mkBQ φ).toFun x) : G ⧸ K) = _ at h1
    change (QuotientAddGroup.mk ((mkBQ ψ).toFun x) : G ⧸ K) = _ at h2
    rw [h1, h2, heq x, sub_self]
  let invFunQ : IndQuotEnd G B → BQEnd G B :=
    Quotient.lift (fun φ => Quotient.mk (bqSetoid G B) (mkBQ φ))
      (fun _ _ h => Quotient.sound (hmkBQ_congr h))
  exact
    { toFun := toFunQ
      invFun := invFunQ
      left_inv := fun a => Quotient.inductionOn a fun f => Quotient.sound <| by
        refine ⟨((mkInd f).K : Set G), (mkInd f).K_mem, fun x => ?_⟩
        apply (QuotientAddGroup.eq_zero_iff _).mp
        have hsec := (QuotientAddGroup.mk_surjective ((mkInd f).hom x)).choose_spec
        change (QuotientAddGroup.mk ((mkBQ (mkInd f)).toFun x) : G ⧸ (mkInd f).K) -
          (QuotientAddGroup.mk (f.toFun x) : G ⧸ (mkInd f).K) = 0
        change (QuotientAddGroup.mk ((mkBQ (mkInd f)).toFun x) : G ⧸ (mkInd f).K) =
          (QuotientAddGroup.mk (f.toFun x) : G ⧸ (mkInd f).K) at hsec
        rw [hsec, sub_self]
      right_inv := fun b => Quotient.inductionOn b fun φ => Quotient.sound <| by
        let K := (mkInd (mkBQ φ)).K ⊔ φ.K
        have hK : (K : Set G) ∈ B.sets := sup_subgroup_mem (mkInd (mkBQ φ)).K_mem φ.K_mem
        refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
        exact congrArg (qmapId (le_sup_right : φ.K ≤ K))
          ((QuotientAddGroup.mk_surjective (φ.hom x)).choose_spec)
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun g f => Quotient.sound <| by
        let K := (mkInd (BQMap.comp g f)).K ⊔ (indQuotComp (mkInd g) (mkInd f)).K
        have hK : (K : Set G) ∈ B.sets :=
          sup_subgroup_mem (mkInd (BQMap.comp g f)).K_mem (indQuotComp (mkInd g) (mkInd f)).K_mem
        have hgK : (mkInd g).K ≤ K := le_trans (indQuotComp_K_ge (mkInd g) (mkInd f)) le_sup_right
        refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
        rw [indQuotComp_eval_at (mkInd g) (mkInd f) x (f.toFun x) rfl le_sup_right hgK]
        rfl
      map_add' := fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound <| by
        let K := (mkInd (BQMap.add f g)).K ⊔ ((mkInd f).K ⊔ (mkInd g).K)
        have hK : (K : Set G) ∈ B.sets :=
          sup_subgroup_mem (mkInd (BQMap.add f g)).K_mem (sup_subgroup_mem (mkInd f).K_mem (mkInd g).K_mem)
        refine ⟨K, hK, le_sup_left, le_sup_right, fun x => ?_⟩
        change (QuotientAddGroup.mk (f.toFun x + g.toFun x) : G ⧸ K) =
          qmapId le_sup_right (qmapId le_sup_left (QuotientAddGroup.mk (f.toFun x)) +
            qmapId le_sup_right (QuotientAddGroup.mk (g.toFun x)))
        rw [map_add]; rfl }

/-- Strict exactifiability of a single quasi-endomorphism `f : BQMap G B`: `f` descends directly to
    an exact additive homomorphism `G →+ G ⧸ K` for some bounded subgroup `K ∈ B`. -/
def IsStrictlyExactifiable {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) (f : BQMap G B) : Prop :=
  ∃ (K : AddSubgroup G), (K : Set G) ∈ B.sets ∧
    ∃ (φ : G →+ (G ⧸ K)), ∀ x : G, QuotientAddGroup.mk (f.toFun x) = φ x

/-- Exactifiability modulo bounded perturbation: `f` agrees up to a bounded set `D ∈ B` with an
    exact additive homomorphism `G →+ G ⧸ K` for some bounded subgroup `K ∈ B`. -/
def IsExactifiableModBounded {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) (f : BQMap G B) : Prop :=
  ∃ (K : AddSubgroup G), (K : Set G) ∈ B.sets ∧
    ∃ (φ : G →+ (G ⧸ K)) (D : Set G), D ∈ B.sets ∧
      ∀ x : G, ∃ d ∈ D, QuotientAddGroup.mk (f.toFun x - d) = φ x

/-- **Exact Characterization of Strict Exactifiability (Flagship C2):**
    A quasi-endomorphism `f : BQMap G B` is strictly exactifiable if and only if the subgroup
    generated by its pointwise additive defects `{f(x+y) - f(x) - f(y)}` is bounded in `B`. -/
theorem exactifiable_iff_defect_subgroup_bounded {G : Type*} [AddCommGroup G]
    (B : GroupBornologyIdeal G) (f : BQMap G B) :
    IsStrictlyExactifiable B f ↔
      ((AddSubgroup.closure {d : G | ∃ x y : G, d = f.toFun (x + y) - f.toFun x - f.toFun y} : AddSubgroup G) : Set G) ∈ B.sets := by
  constructor
  · rintro ⟨K, hK, φ, hφ⟩
    refine B.subset_mem ?_ hK
    have hsub : AddSubgroup.closure {d : G | ∃ x y : G, d = f.toFun (x + y) - f.toFun x - f.toFun y} ≤ K := by
      rw [AddSubgroup.closure_le]
      rintro d ⟨x, y, rfl⟩
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change (QuotientAddGroup.mk (f.toFun (x + y)) : G ⧸ K) -
        (QuotientAddGroup.mk (f.toFun x) : G ⧸ K) -
        (QuotientAddGroup.mk (f.toFun y) : G ⧸ K) = 0
      rw [hφ (x + y), hφ x, hφ y, map_add]; abel
    exact hsub
  · intro hK
    let K := AddSubgroup.closure {d : G | ∃ x y : G, d = f.toFun (x + y) - f.toFun x - f.toFun y}
    refine ⟨K, hK,
      { toFun := fun x => QuotientAddGroup.mk (f.toFun x)
        map_zero' := by
          have h0 : -(f.toFun 0) ∈ K := AddSubgroup.subset_closure ⟨0, 0, by simp⟩
          exact (QuotientAddGroup.eq_zero_iff (f.toFun 0)).mpr (by simpa using K.neg_mem h0)
        map_add' := fun x y => by
          have hd : f.toFun (x + y) - (f.toFun x + f.toFun y) ∈ K := by
            have h1 : f.toFun (x + y) - f.toFun x - f.toFun y ∈ K :=
              AddSubgroup.subset_closure ⟨x, y, rfl⟩
            have hrew : f.toFun (x + y) - f.toFun x - f.toFun y = f.toFun (x + y) - (f.toFun x + f.toFun y) := by abel
            rwa [hrew] at h1
          change (QuotientAddGroup.mk (f.toFun (x + y)) : G ⧸ K) =
            (QuotientAddGroup.mk (f.toFun x + f.toFun y) : G ⧸ K)
          rw [← sub_eq_zero]
          exact (QuotientAddGroup.eq_zero_iff _).mpr hd },
      fun _ => rfl⟩

/-- The Archimedean half-floor quasi-endomorphism `x ↦ x / 2` on `(ℤ, finBorn ℤ)` representing `1/2 ∈ ℝ`. -/
def halfFloorBQMap : BQMap ℤ (finBorn ℤ).toGroupBornologyIdeal where
  toFun x := x / 2
  bornologous {S} hS := hS.image _
  defect_bounded := by
    refine ⟨({0, 1} : Set ℤ), (Set.finite_singleton 0).union (Set.finite_singleton 1), fun x y => ?_⟩
    change (x + y) / 2 - x / 2 - y / 2 = 0 ∨ (x + y) / 2 - x / 2 - y / 2 = 1
    omega

/-- **Sharp Archimedean Exactification Obstruction (Flagship C3):**
    On `(ℤ, finBorn ℤ)`, the quasi-endomorphism `x ↦ x / 2` (representing `1/2 ∈ ℝ ≃+* BQEnd ℤ (finBorn ℤ)`)
    is NOT exactifiable — even modulo arbitrary finite/bounded perturbations!
    Because the only bounded subgroup of `(ℤ, finBorn ℤ)` is `{0}`, every exact quotient homomorphism
    is integer multiplication `x ↦ c * x`, which diverges linearly from `x / 2`. -/
theorem archimedean_half_not_exactifiable :
    ¬ IsExactifiableModBounded (finBorn ℤ).toGroupBornologyIdeal halfFloorBQMap := by
  rintro ⟨K, hKfin, φ, D, hDfin, happrox⟩
  -- Every finite subgroup of ℤ is ⊥
  have hKbot : K = ⊥ := by
    ext z; simp only [AddSubgroup.mem_bot]
    constructor
    · intro hz
      by_contra hne
      have hinj : Function.Injective (fun n : ℕ => (n : ℤ) * z) := fun m n hmn => by
        have hmul := mul_right_cancel₀ hne hmn
        exact_mod_cast hmul
      have hsub : Set.range (fun n : ℕ => (n : ℤ) * z) ⊆ (K : Set ℤ) := by
        rintro _ ⟨n, rfl⟩
        simpa [zsmul_eq_mul] using K.zsmul_mem hz (n : ℤ)
      exact Set.infinite_range_of_injective hinj (hKfin.subset hsub)
    · rintro rfl; exact K.zero_mem
  -- Pull φ(1) back to an integer c
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (φ 1)
  have hφ_eq : ∀ x : ℤ, φ x = QuotientAddGroup.mk (c * x) := fun x => by
    have h1 : φ x = x • φ 1 := by
      conv_lhs => rw [show x = x • (1 : ℤ) by simp]
      exact map_zsmul φ x 1
    rw [h1, ← hc]
    change x • (QuotientAddGroup.mk c : ℤ ⧸ K) = QuotientAddGroup.mk (c * x)
    simp [← QuotientAddGroup.mk_zsmul, mul_comm]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ d ∈ D, d.natAbs ≤ M := by
    have hfin : (Int.natAbs '' D).Finite := hDfin.image Int.natAbs
    rcases hfin.bddAbove with ⟨M, hM⟩
    exact ⟨M, fun d hd => hM ⟨d, hd, rfl⟩⟩
  let x0 : ℤ := 2 * ((M : ℤ) + 1)
  rcases happrox x0 with ⟨d, hdD, heq⟩
  rw [hφ_eq x0] at heq
  have hmemK : (halfFloorBQMap.toFun x0 - d) - c * x0 ∈ K :=
    (QuotientAddGroup.eq_zero_iff _).mp (by
      change (QuotientAddGroup.mk (halfFloorBQMap.toFun x0 - d) : ℤ ⧸ K) -
        (QuotientAddGroup.mk (c * x0) : ℤ ⧸ K) = 0
      rw [heq, sub_self])
  rw [hKbot, AddSubgroup.mem_bot] at hmemK
  have hdx : d = halfFloorBQMap.toFun x0 - c * x0 := by omega
  have hhalf : halfFloorBQMap.toFun x0 = (M : ℤ) + 1 := by
    change (2 * ((M : ℤ) + 1)) / 2 = (M : ℤ) + 1; omega
  have hd_abs := hM d hdD
  rw [hdx, hhalf] at hd_abs
  have hmul : (M : ℤ) + 1 - c * (2 * ((M : ℤ) + 1)) = (1 - 2 * c) * ((M : ℤ) + 1) := by ring
  rw [hmul, Int.natAbs_mul] at hd_abs
  have h12c : 1 ≤ (1 - 2 * c).natAbs := by omega
  have hM1 : M + 1 = ((M : ℤ) + 1).natAbs := by omega
  have hge : M + 1 ≤ (1 - 2 * c).natAbs * ((M : ℤ) + 1).natAbs := by
    calc M + 1 = 1 * ((M : ℤ) + 1).natAbs := by omega
      _ ≤ (1 - 2 * c).natAbs * ((M : ℤ) + 1).natAbs := Nat.mul_le_mul_right _ h12c
  omega

end GlobalExactification

/-! ## Section 5 · Flagship D & E: Canonical Saturation Sandwich & Inverse-Tomography Indistinguishability -/

section SaturationSandwichAndTomography

/-- The canonical subgroup interior of any `GroupBornologyIdeal G` `B`: the largest subgroup-saturated
    group-bornology ideal contained in `B`, consisting of all subsets of bounded subgroups of `B`. -/
def subgroupInterior {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    GroupBornologyIdeal G where
  sets := {S : Set G | ∃ H : AddSubgroup G, (H : Set G) ∈ B.sets ∧ S ⊆ (H : Set G)}
  zero_mem := ⟨⊥, bot_subgroup_mem B, fun x hx => by simp [Set.mem_singleton_iff.mp hx]⟩
  subset_mem hAB := fun ⟨H, hH, hBH⟩ => ⟨H, hH, Set.Subset.trans hAB hBH⟩
  union_mem := fun ⟨H₁, hH₁, h1⟩ ⟨H₂, hH₂, h2⟩ =>
    ⟨H₁ ⊔ H₂, sup_subgroup_mem hH₁ hH₂,
     Set.union_subset (Set.Subset.trans h1 (fun _ hx => AddSubgroup.mem_sup_left hx))
       (Set.Subset.trans h2 (fun _ hx => AddSubgroup.mem_sup_right hx))⟩
  neg_mem := fun ⟨H, hH, hS⟩ =>
    ⟨H, hH, by rintro _ ⟨x, hx, rfl⟩; exact H.neg_mem (hS hx)⟩
  add_mem := fun ⟨H₁, hH₁, h1⟩ ⟨H₂, hH₂, h2⟩ =>
    ⟨H₁ ⊔ H₂, sup_subgroup_mem hH₁ hH₂, by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact (H₁ ⊔ H₂).add_mem (AddSubgroup.mem_sup_left (h1 ha)) (AddSubgroup.mem_sup_right (h2 hb))⟩

/-- **Canonical Saturation Sandwich Theorem (Flagship D1):**
    Every `GroupBornologyIdeal G` `B` sits inside the canonical saturation sandwich
    `subgroupInterior B ⊆ B ⊆ subgroupClosure B`, where BOTH endpoints are subgroup-saturated
    (and `subgroupInterior B` is the largest subgroup-saturated ideal below `B`). -/
theorem subgroupInterior_le_self_le_closure {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    (subgroupInterior B).sets ⊆ B.sets ∧
    B.sets ⊆ (subgroupClosure B).sets ∧
    subgroupClosure (subgroupInterior B) = subgroupInterior B ∧
    ∀ C : GroupBornologyIdeal G, subgroupClosure C = C → C.sets ⊆ B.sets →
      C.sets ⊆ (subgroupInterior B).sets := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro S ⟨H, hH, hSH⟩; exact B.subset_mem hSH hH
  · intro S hS; exact ⟨S, hS, AddSubgroup.subset_closure⟩
  · ext S
    constructor
    · rintro ⟨T, ⟨H, hH, hTH⟩, hST⟩
      exact ⟨H, hH, Set.Subset.trans hST ((AddSubgroup.closure_le (K := H)).mpr hTH)⟩
    · intro hS; exact ⟨S, hS, AddSubgroup.subset_closure⟩
  · intro C hCsat hCB S hSC
    have hcl : ((AddSubgroup.closure S : AddSubgroup G) : Set G) ∈ C.sets :=
      closure_mem_of_sat hCsat hSC
    exact ⟨AddSubgroup.closure S, hCB hcl, AddSubgroup.subset_closure⟩

/-- **Exact Saturation Equivalence:** `B` is subgroup-saturated iff `subgroupInterior B = B`. -/
theorem subgroupInterior_eq_self_iff_saturated {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    subgroupInterior B = B ↔ subgroupClosure B = B := by
  constructor
  · intro h
    have hsat := (subgroupInterior_le_self_le_closure B).2.2.1
    rwa [h] at hsat
  · intro hsat
    ext S
    constructor
    · exact fun hS => (subgroupInterior_le_self_le_closure B).1 hS
    · intro hS
      exact ⟨AddSubgroup.closure S, closure_mem_of_sat hsat hS, AddSubgroup.subset_closure⟩

/-- Gap lemma: if `seq : ℕ → ZInvP p` satisfies `p^(t^2) < seq t ≤ p^(t^2) + 1` for all `t ≥ 1`,
    then NO nonzero subgroup `H ≤ ZInvP p` lies in `covBornGen {seq t | t ≥ 1}`. -/
private theorem no_nonzero_subgroup_in_rapidGrowth_covBornGen (p : ℕ) [hp : Fact p.Prime]
    (seq : ℕ → ZInvP p) (Sidx : Set ℕ)
    (hSpos : ∀ t ∈ Sidx, 1 ≤ t)
    (hlo : ∀ t ≥ 1, ((p : ℝ) ^ (t ^ 2)) < ((seq t).val : ℝ))
    (hhi : ∀ t ≥ 1, ((seq t).val : ℝ) ≤ ((p : ℝ) ^ (t ^ 2)) + 1)
    (H : AddSubgroup (ZInvP p))
    (hH : (H : Set (ZInvP p)) ∈ (covBornGen (seq '' Sidx)).sets) :
    H = ⊥ := by
  rcases hH with ⟨k, F, hF, hHsub⟩
  obtain ⟨MF, hMF⟩ : ∃ MF : ℕ, ∀ f ∈ F, |(f.val : ℝ)| ≤ (MF : ℝ) := by
    have hfin : (fun f : ZInvP p => |(f.val : ℝ)|) '' F |>.Finite := hF.image _
    rcases hfin.bddAbove with ⟨R, hR⟩
    obtain ⟨MF, hMF⟩ := exists_nat_ge R
    exact ⟨MF, fun f hf => le_trans (hR ⟨f, hf, rfl⟩) hMF⟩
  ext x; simp only [AddSubgroup.mem_bot]
  constructor
  · intro hxH
    by_contra hxne
    have hxval : (x.val : ℝ) ≠ 0 := by
      intro h0
      apply hxne; ext
      exact Rat.cast_eq_zero.mp h0
    set L : ℝ := |(x.val : ℝ)|
    have hLpos : 0 < L := abs_pos.mpr hxval
    obtain ⟨Lnat, hLnat⟩ := exists_nat_ge L
    let m : ℕ := 4 * k + 2 * MF + Lnat + 10
    have hm1 : 1 ≤ m := by omega
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    let Blo : ℝ := (k : ℝ) * ((p : ℝ) ^ (m ^ 2) + 1) + (MF : ℝ)
    let Bhi : ℝ := (p : ℝ) ^ ((m + 1) ^ 2) - (2 * k : ℝ) * (p : ℝ) ^ (m ^ 2) - (MF : ℝ)
    have hgap : Blo + L < Bhi := by
      have hexp : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      have hpow_split : (p : ℝ) ^ ((m + 1) ^ 2) = (p : ℝ) ^ (m ^ 2) * (p : ℝ) ^ (2 * m + 1) := by
        rw [hexp, pow_add]
      have h2m : (2 * m + 1 : ℝ) < (p : ℝ) ^ (2 * m + 1) := by
        have hlt := Nat.lt_two_pow_self (n := 2 * m + 1)
        have h2p : 2 ^ (2 * m + 1) ≤ p ^ (2 * m + 1) := Nat.pow_le_pow_left hp.out.two_le _
        have hnat : 2 * m + 1 < p ^ (2 * m + 1) := lt_of_lt_of_le hlt h2p
        exact_mod_cast hnat
      have hpm1 : (1 : ℝ) ≤ (p : ℝ) ^ (m ^ 2) := one_le_pow₀ hp1
      have hcoef : (4 * k + 2 * MF + Lnat + 3 : ℝ) ≤ (2 * m + 1 : ℝ) := by
        dsimp only [m]; push_cast; linarith
      have hpm_gt : ((4 * k : ℝ) + (2 * MF : ℝ) + (Lnat : ℝ) + 3) * (p : ℝ) ^ (m ^ 2) < (p : ℝ) ^ ((m + 1) ^ 2) := by
        rw [hpow_split, mul_comm ((p : ℝ) ^ (m ^ 2))]
        exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hcoef h2m) (pow_pos hppos _)
      have hk1 : (k : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ (m ^ 2) := le_mul_of_one_le_right (Nat.cast_nonneg k) hpm1
      have hMF1 : (2 * MF : ℝ) ≤ (2 * MF : ℝ) * (p : ℝ) ^ (m ^ 2) := le_mul_of_one_le_right (by positivity) hpm1
      have hL1 : L ≤ (Lnat : ℝ) * (p : ℝ) ^ (m ^ 2) := le_trans hLnat (le_mul_of_one_le_right (Nat.cast_nonneg Lnat) hpm1)
      dsimp only [Blo, Bhi]
      linarith
    have hBlo_nn : 0 ≤ Blo := by dsimp only [Blo]; positivity
    let n : ℕ := Nat.floor (Blo / L) + 1
    have hBlo_lt : Blo < (n : ℝ) * L := by
      have h1 : Blo / L < (n : ℝ) := by
        dsimp only [n]; push_cast; exact Nat.lt_floor_add_one (Blo / L)
      exact (div_lt_iff₀ hLpos).mp h1
    have hlt_Bhi : (n : ℝ) * L < Bhi := by
      have h1 : ((Nat.floor (Blo / L) : ℕ) : ℝ) ≤ Blo / L := Nat.floor_le (div_nonneg hBlo_nn (le_of_lt hLpos))
      have h2 : (n : ℝ) * L ≤ Blo + L := by
        dsimp only [n]; push_cast
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hLpos)
        rw [div_mul_cancel₀ _ (ne_of_gt hLpos)] at hmul
        linarith
      exact lt_of_le_of_lt h2 hgap
    have hnxH : (n : ℤ) • x ∈ H := H.zsmul_mem hxH (n : ℤ)
    have hnx_abs : |(((n : ℤ) • x).val : ℝ)| = (n : ℝ) * L := by
      have hval : (((n : ℤ) • x).val : ℝ) = (n : ℝ) * (x.val : ℝ) := by
        change (((n : ℤ) * x.val : ℚ) : ℝ) = _
        push_cast; rfl
      rw [hval, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    rcases hHsub hnxH with ⟨⟨f, u⟩, ⟨hf, hu⟩, hxu⟩
    rcases mem_minkowskiPow_symGen_iff seq Sidx k hu with ⟨c, hcs, hcl1, rfl⟩
    have hnx_eq : (((n : ℤ) • x).val : ℝ) = (f.val : ℝ) + ∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ) := by
      have hxu' : f + ∑ t ∈ c.support, c t • seq t = (n : ℤ) • x := hxu
      rw [← hxu']
      have hadd : ((f + ∑ t ∈ c.support, c t • seq t).val : ℝ) =
          (f.val : ℝ) + ((∑ t ∈ c.support, c t • seq t).val : ℝ) := by
        change ((f.val + (∑ t ∈ c.support, c t • seq t).val : ℚ) : ℝ) = _; push_cast; rfl
      rw [hadd, zInvP_sum_val_real]
    by_cases hbig : ∃ t ∈ c.support, m + 1 ≤ t
    · -- Top term forces |(n • x).val| > Bhi
      obtain ⟨t0, ht0, ht0_ge⟩ := hbig
      have hne : c.support.Nonempty := ⟨t0, ht0⟩
      let Mtop := c.support.max' hne
      have hMtop_mem : Mtop ∈ c.support := Finset.max'_mem c.support hne
      have hMtop_ge : m + 1 ≤ Mtop := le_trans ht0_ge (Finset.le_max' c.support t0 ht0)
      have hcm_ge1 : (1 : ℝ) ≤ |(c Mtop : ℝ)| := by
        have h1 : 1 ≤ (c Mtop).natAbs :=
          Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Finsupp.mem_support_iff.mp hMtop_mem))
        have habs : |(c Mtop : ℝ)| = ((c Mtop).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [habs]; exact_mod_cast h1
      have htail_le : |∑ t ∈ c.support.erase Mtop, (c t : ℝ) * ((seq t).val : ℝ)| ≤
          (2 * k : ℝ) * (p : ℝ) ^ ((Mtop - 1) ^ 2) := by
        have hstep1 : |∑ t ∈ c.support.erase Mtop, (c t : ℝ) * ((seq t).val : ℝ)| ≤
            ∑ t ∈ c.support.erase Mtop, |(c t : ℝ)| * |((seq t).val : ℝ)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (by congr 1; ext t; exact abs_mul _ _))
        have hterm : ∀ t ∈ c.support.erase Mtop,
            |(c t : ℝ)| * |((seq t).val : ℝ)| ≤ ((c t).natAbs : ℝ) * (2 * (p : ℝ) ^ ((Mtop - 1) ^ 2)) := by
          intro t ht
          have htm : t < Mtop := lt_of_le_of_ne
            (Finset.le_max' c.support t (Finset.mem_of_mem_erase ht)) (Finset.mem_erase.mp ht).1
          have ht1 : 1 ≤ t := hSpos t (hcs t (Finset.mem_of_mem_erase ht))
          have hsq : t ^ 2 ≤ (Mtop - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hpos : 0 < ((seq t).val : ℝ) := lt_trans (pow_pos hppos _) (hlo t ht1)
          have hseq_bd : |((seq t).val : ℝ)| ≤ 2 * (p : ℝ) ^ ((Mtop - 1) ^ 2) := by
            rw [abs_of_pos hpos]
            have h1 := pow_le_pow_right₀ hp1 hsq
            have h2 : (1 : ℝ) ≤ (p : ℝ) ^ ((Mtop - 1) ^ 2) := one_le_pow₀ hp1
            linarith [hhi t ht1]
          have habs : |(c t : ℝ)| = ((c t).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [habs]; exact mul_le_mul_of_nonneg_left hseq_bd (Nat.cast_nonneg _)
        have hsum_er : (∑ t ∈ c.support.erase Mtop, ((c t).natAbs : ℝ)) ≤ (k : ℝ) := by
          exact_mod_cast le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset Mtop c.support)) hcl1
        calc _ ≤ ∑ t ∈ c.support.erase Mtop, ((c t).natAbs : ℝ) * (2 * (p : ℝ) ^ ((Mtop - 1) ^ 2)) :=
              le_trans hstep1 (Finset.sum_le_sum hterm)
          _ = (∑ t ∈ c.support.erase Mtop, ((c t).natAbs : ℝ)) * (2 * (p : ℝ) ^ ((Mtop - 1) ^ 2)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (k : ℝ) * (2 * (p : ℝ) ^ ((Mtop - 1) ^ 2)) := mul_le_mul_of_nonneg_right hsum_er (by positivity)
          _ = (2 * k : ℝ) * (p : ℝ) ^ ((Mtop - 1) ^ 2) := by ring
      have hmain_gt : (p : ℝ) ^ (Mtop ^ 2) < |(c Mtop : ℝ) * ((seq Mtop).val : ℝ)| := by
        have hpos : 0 < ((seq Mtop).val : ℝ) := lt_trans (pow_pos hppos _) (hlo Mtop (by omega))
        rw [abs_mul, abs_of_pos hpos]
        calc (p : ℝ) ^ (Mtop ^ 2) = 1 * (p : ℝ) ^ (Mtop ^ 2) := (one_mul _).symm
          _ < |(c Mtop : ℝ)| * ((seq Mtop).val : ℝ) :=
            mul_lt_mul' hcm_ge1 (hlo Mtop (by omega)) (le_of_lt (pow_pos hppos _)) (by linarith)
      have hsplit : ∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ) =
          (c Mtop : ℝ) * ((seq Mtop).val : ℝ) + ∑ t ∈ c.support.erase Mtop, (c t : ℝ) * ((seq t).val : ℝ) :=
        (Finset.add_sum_erase c.support _ hMtop_mem).symm
      have hsum_gt : (p : ℝ) ^ (Mtop ^ 2) - (2 * k : ℝ) * (p : ℝ) ^ ((Mtop - 1) ^ 2) <
          |∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)| := by
        rw [hsplit]
        have htri := abs_sub_abs_le_abs_sub ((c Mtop : ℝ) * ((seq Mtop).val : ℝ))
          (-(∑ t ∈ c.support.erase Mtop, (c t : ℝ) * ((seq t).val : ℝ)))
        rw [sub_neg_eq_add, abs_neg] at htri
        linarith
      -- Show p^(Mtop^2) - 2k * p^((Mtop-1)^2) ≥ p^((m+1)^2) - 2k * p^(m^2)
      have hmono : (p : ℝ) ^ ((m + 1) ^ 2) - (2 * k : ℝ) * (p : ℝ) ^ (m ^ 2) ≤
          (p : ℝ) ^ (Mtop ^ 2) - (2 * k : ℝ) * (p : ℝ) ^ ((Mtop - 1) ^ 2) := by
        have hexp : Mtop ^ 2 = (Mtop - 1) ^ 2 + (2 * Mtop - 1) := by
          cases Mtop with
          | zero => omega
          | succ q =>
            have h1 : (q + 1) ^ 2 = q ^ 2 + (2 * q + 1) := by ring
            have h2 : 2 * (q + 1) - 1 = 2 * q + 1 := by omega
            simp only [Nat.add_sub_cancel, h1, h2]
        have hpow_m : (p : ℝ) ^ (Mtop ^ 2) = (p : ℝ) ^ ((Mtop - 1) ^ 2) * (p : ℝ) ^ (2 * Mtop - 1) := by
          rw [hexp, pow_add]
        have hpow_l : (p : ℝ) ^ ((m + 1) ^ 2) = (p : ℝ) ^ (m ^ 2) * (p : ℝ) ^ (2 * m + 1) := by
          rw [show (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) by ring, pow_add]
        have h1 : (p : ℝ) ^ (m ^ 2) ≤ (p : ℝ) ^ ((Mtop - 1) ^ 2) :=
          pow_le_pow_right₀ hp1 (Nat.pow_le_pow_left (by omega) 2)
        have h2 : (p : ℝ) ^ (2 * m + 1) ≤ (p : ℝ) ^ (2 * Mtop - 1) :=
          pow_le_pow_right₀ hp1 (by omega)
        have h2m_gt : (2 * k : ℝ) ≤ (p : ℝ) ^ (2 * m + 1) := by
          have hlt := Nat.lt_two_pow_self (n := 2 * m + 1)
          have h2p : 2 ^ (2 * m + 1) ≤ p ^ (2 * m + 1) := Nat.pow_le_pow_left hp.out.two_le _
          have hnat : 2 * k ≤ p ^ (2 * m + 1) := by omega
          exact_mod_cast hnat
        rw [hpow_m, hpow_l]
        nlinarith [pow_pos hppos (m ^ 2)]
      have htri2 := abs_sub_abs_le_abs_sub (∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)) (-(f.val : ℝ))
      rw [sub_neg_eq_add, abs_neg, add_comm] at htri2
      have hnx_gt : Bhi < |(((n : ℤ) • x).val : ℝ)| := by
        rw [hnx_eq]; dsimp only [Bhi]; linarith [hMF f hf]
      linarith [hnx_abs, hlt_Bhi]
    · -- All support indices ≤ m forces |(n • x).val| ≤ Blo
      push Not at hbig
      have hsum_le : |∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)| ≤ (k : ℝ) * ((p : ℝ) ^ (m ^ 2) + 1) := by
        have hstep1 : |∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)| ≤
            ∑ t ∈ c.support, |(c t : ℝ)| * |((seq t).val : ℝ)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq (by congr 1; ext t; exact abs_mul _ _))
        have hterm : ∀ t ∈ c.support,
            |(c t : ℝ)| * |((seq t).val : ℝ)| ≤ ((c t).natAbs : ℝ) * ((p : ℝ) ^ (m ^ 2) + 1) := by
          intro t ht
          have ht1 : 1 ≤ t := hSpos t (hcs t ht)
          have htm : t ≤ m := by have := hbig t ht; omega
          have hpos : 0 < ((seq t).val : ℝ) := lt_trans (pow_pos hppos _) (hlo t ht1)
          have hseq_bd : |((seq t).val : ℝ)| ≤ (p : ℝ) ^ (m ^ 2) + 1 := by
            rw [abs_of_pos hpos]
            have h1 : (p : ℝ) ^ (t ^ 2) ≤ (p : ℝ) ^ (m ^ 2) :=
              pow_le_pow_right₀ hp1 (Nat.pow_le_pow_left htm 2)
            linarith [hhi t ht1]
          have habs : |(c t : ℝ)| = ((c t).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [habs]; exact mul_le_mul_of_nonneg_left hseq_bd (Nat.cast_nonneg _)
        calc _ ≤ ∑ t ∈ c.support, ((c t).natAbs : ℝ) * ((p : ℝ) ^ (m ^ 2) + 1) :=
              le_trans hstep1 (Finset.sum_le_sum hterm)
          _ = (∑ t ∈ c.support, ((c t).natAbs : ℝ)) * ((p : ℝ) ^ (m ^ 2) + 1) := (Finset.sum_mul _ _ _).symm
          _ ≤ (k : ℝ) * ((p : ℝ) ^ (m ^ 2) + 1) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcl1) (by positivity)
      have hnx_le : |(((n : ℤ) • x).val : ℝ)| ≤ Blo := by
        rw [hnx_eq]; dsimp only [Blo]
        linarith [abs_add_le (f.val : ℝ) (∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)), hMF f hf]
      linarith [hnx_abs, hBlo_lt]
  · rintro rfl; exact H.zero_mem

/-- **Inverse-Tomography Indistinguishability Theorem (Flagship E2):**
    For EVERY prime `p`, there exist two STRICTLY DISTINCT covering bornologies `B₁ ≠ B₂` on
    `ℤ[1/p]` that are completely indistinguishable under BOTH endpoints of the canonical saturation
    sandwich AND under Archimedean intersection probing:
    1. `B₁ ≠ B₂`,
    2. `subgroupInterior B₁ = subgroupInterior B₂` (both equal the trivial `{0}`-ideal!),
    3. `subgroupClosure B₁ = subgroupClosure B₂ = topBorn (ZInvP p)`,
    4. `interBorn (archBorn p) B₁ = interBorn (archBorn p) B₂ = finBorn (ZInvP p)`. -/
theorem inverse_tomography_indistinguishable_distinct_bornologies (p : ℕ) [hp : Fact p.Prime] :
    ∃ B₁ B₂ : CoveringGroupBornology (ZInvP p),
      B₁.toGroupBornologyIdeal ≠ B₂.toGroupBornologyIdeal ∧
      subgroupInterior B₁.toGroupBornologyIdeal = subgroupInterior B₂.toGroupBornologyIdeal ∧
      subgroupClosure B₁.toGroupBornologyIdeal = subgroupClosure B₂.toGroupBornologyIdeal ∧
      subgroupClosure B₁.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal ∧
      (interBorn (archBorn p) B₁).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal ∧
      (interBorn (archBorn p) B₂).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal := by
  let seq : ℕ → ZInvP p := rapidSeqB1 p
  have hlo : ∀ t ≥ 1, ((p : ℝ) ^ (t ^ 2)) < ((seq t).val : ℝ) := fun t _ => by
    have hval : ((seq t).val : ℝ) = (p : ℝ) ^ (t ^ 2) + (1 : ℝ) / (p : ℝ) ^ t := by
      simp [seq, rapidSeqB1, zInvPInt, zInvPMk]
    rw [hval]
    have hpos : (0 : ℝ) < 1 / (p : ℝ) ^ t := div_pos one_pos (pow_pos (Nat.cast_pos.mpr hp.out.pos) t)
    linarith
  have hhi : ∀ t ≥ 1, ((seq t).val : ℝ) ≤ ((p : ℝ) ^ (t ^ 2)) + 1 := fun t _ => by
    have hval : ((seq t).val : ℝ) = (p : ℝ) ^ (t ^ 2) + (1 : ℝ) / (p : ℝ) ^ t := by
      simp [seq, rapidSeqB1, zInvPInt, zInvPMk]
    rw [hval]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
    have hle1 : (1 : ℝ) / (p : ℝ) ^ t ≤ 1 := by
      rw [div_le_one (pow_pos (Nat.cast_pos.mpr hp.out.pos) t)]; exact hge1
    linarith
  let Seven : Set ℕ := {t | 1 ≤ t ∧ t % 2 = 0}
  let Sodd : Set ℕ := {t | 1 ≤ t ∧ t % 2 = 1}
  let B₁ : CoveringGroupBornology (ZInvP p) := covBornGen (seq '' Seven)
  let B₂ : CoveringGroupBornology (ZInvP p) := covBornGen (seq '' Sodd)
  have harch_fin : ∀ (Sidx : Set ℕ), (∀ t ∈ Sidx, 1 ≤ t) →
      (interBorn (archBorn p) (covBornGen (seq '' Sidx))).toGroupBornologyIdeal = (finBorn (ZInvP p)).toGroupBornologyIdeal := by
    intro Sidx hSpos
    ext S; constructor
    · rintro ⟨⟨R, hR⟩, ⟨k, F, hF, hS⟩⟩
      obtain ⟨MF, hMF⟩ : ∃ MF : ℕ, ∀ f ∈ F, |(f.val : ℝ)| ≤ (MF : ℝ) := (archBorn p).finite_mem hF
      let N0 := 2 * k + (R + MF) + 2
      let evalPair : ZInvP p × (Fin N0 → ℤ) → ZInvP p := fun ⟨f, a⟩ =>
        f + ∑ t : Fin N0, a t • seq t.val
      let Box : Set (Fin N0 → ℤ) := Set.pi Set.univ (fun _ : Fin N0 => Set.Icc (-(k : ℤ)) (k : ℤ))
      have hBox_fin : Box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
      refine ((hF.prod hBox_fin).image evalPair).subset fun x hx => ?_
      rcases hS hx with ⟨⟨f, u⟩, ⟨hf, hu⟩, rfl⟩
      rcases mem_minkowskiPow_symGen_iff seq Sidx k hu with ⟨c, hcs, hcl1, rfl⟩
      have hc0 : c 0 = 0 := by
        by_contra hnz; have := hSpos 0 (hcs 0 (Finsupp.mem_support_iff.mpr hnz)); omega
      have hbd : |∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)| ≤ ((R + MF : ℕ) : ℝ) := by
        have hxR : |((f + ∑ t ∈ c.support, c t • seq t).val : ℝ)| ≤ (R : ℝ) := hR _ hx
        have hrew : ((f + ∑ t ∈ c.support, c t • seq t).val : ℝ) =
            (f.val : ℝ) + ∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ) := by
          have hadd : ((f + ∑ t ∈ c.support, c t • seq t).val : ℝ) =
              (f.val : ℝ) + ((∑ t ∈ c.support, c t • seq t).val : ℝ) := by
            change ((f.val + (∑ t ∈ c.support, c t • seq t).val : ℚ) : ℝ) = _; push_cast; rfl
          rw [hadd, zInvP_sum_val_real]
        rw [hrew] at hxR
        have htri := abs_sub_abs_le_abs_sub (∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ)) (-(f.val : ℝ))
        rw [sub_neg_eq_add, abs_neg, add_comm] at htri
        push_cast; linarith [hMF f hf]
      have hzero_ge := rapidGrowth_coeff_zero_of_ge p hp.out.two_le (fun t => ((seq t).val : ℝ))
        hlo hhi k (R + MF) c hc0 hcl1 hbd
      refine ⟨(f, fun t : Fin N0 => c t.val), ⟨hf, fun t _ => ?_⟩, ?_⟩
      · have hle : (c t.val).natAbs ≤ k := by
          by_cases hmem : t.val ∈ c.support
          · exact le_trans (Finset.single_le_sum (f := fun s => (c s).natAbs) (fun _ _ => Nat.zero_le _) hmem) hcl1
          · rw [Finsupp.notMem_support_iff.mp hmem]; simp
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · dsimp only [evalPair]; congr 1
        have hsub : c.support ⊆ Finset.range N0 := fun t ht => by
          rw [Finset.mem_range]; by_contra hge
          exact (Finsupp.mem_support_iff.mp ht) (hzero_ge t (by omega))
        rw [Finset.sum_subset hsub (fun t _ hnt => by simp [Finsupp.notMem_support_iff.mp hnt]),
            ← Fin.sum_univ_eq_sum_range]
    · intro hfin; exact ⟨(archBorn p).finite_mem hfin, (covBornGen _).finite_mem hfin⟩
  have harch1 := harch_fin Seven (fun _ h => h.1)
  have harch2 := harch_fin Sodd (fun _ h => h.1)
  -- Distinctness: if B₁ = B₂, then seq '' Seven ∈ B₁ ∩ B₂, impossible since B₁ ∩ B₂ = finBorn!
  have hne : B₁.toGroupBornologyIdeal ≠ B₂.toGroupBornologyIdeal := by
    intro heq
    have hmem2 : seq '' Seven ∈ B₂.sets := by
      have hmem1 : seq '' Seven ∈ B₁.sets := (covBornGen_minimal _).1
      have hsets : B₁.sets = B₂.sets := congrArg GroupBornologyIdeal.sets heq
      rwa [hsets] at hmem1
    -- Contradiction: seq '' Seven is unbounded in archBorn? No, use rapidGrowth directly on seq (2n) ∈ B₂!
    rcases hmem2 with ⟨k, F, hF, hsub⟩
    obtain ⟨MF, hMF⟩ : ∃ MF : ℕ, ∀ f ∈ F, |(f.val : ℝ)| ≤ (MF : ℝ) := by
      have hfin : (fun f : ZInvP p => |(f.val : ℝ)|) '' F |>.Finite := hF.image _
      rcases hfin.bddAbove with ⟨R0, hR0⟩
      obtain ⟨MF, hMF⟩ := exists_nat_ge R0
      exact ⟨MF, fun f hf => le_trans (hR0 ⟨f, hf, rfl⟩) hMF⟩
    let n0 : ℕ := 2 * (2 * (k + 1) + MF + 2)
    have hn0_mem : n0 ∈ Seven := ⟨by omega, by omega⟩
    rcases hsub ⟨n0, hn0_mem, rfl⟩ with ⟨⟨f, u⟩, ⟨hf, hu⟩, hxeq⟩
    rcases mem_minkowskiPow_symGen_iff seq Sodd k hu with ⟨c, hcs, hcl1, rfl⟩
    let d : ℕ →₀ ℤ := Finsupp.single n0 1 - c
    have hd_n0 : d n0 = 1 := by
      have hcn0 : c n0 = 0 := by
        by_contra hnz
        have hodd := (hcs n0 (Finsupp.mem_support_iff.mpr hnz)).2
        omega
      simp [d, hcn0]
    have hd0 : d 0 = 0 := by
      have hc0 : c 0 = 0 := by
        by_contra hnz; have := (hcs 0 (Finsupp.mem_support_iff.mpr hnz)).1; omega
      have hne0 : (n0 : ℕ) ≠ 0 := by omega
      simp [d, Finsupp.single_eq_of_ne hne0.symm, hc0]
    have hdl1 : ∑ t ∈ d.support, (d t).natAbs ≤ k + 1 := by
      let U := insert n0 c.support
      have hsubU : d.support ⊆ U := fun t ht => by
        by_contra hnu
        have htne : t ≠ n0 := fun h => hnu (h ▸ Finset.mem_insert_self n0 c.support)
        have hct : c t = 0 := Finsupp.notMem_support_iff.mp (fun h => hnu (Finset.mem_insert_of_mem h))
        exact (Finsupp.mem_support_iff.mp ht) (by simp [d, Finsupp.single_eq_of_ne htne, hct])
      have h1 : ∑ t ∈ d.support, (d t).natAbs ≤ ∑ t ∈ U, (((Finsupp.single n0 (1 : ℤ)) t).natAbs + (c t).natAbs) :=
        le_trans (Finset.sum_le_sum_of_subset hsubU)
          (Finset.sum_le_sum fun t _ => by
            change ((Finsupp.single n0 (1 : ℤ)) t - c t).natAbs ≤ _
            simpa [sub_eq_add_neg] using Int.natAbs_add_le ((Finsupp.single n0 (1 : ℤ)) t) (-(c t)))
      rw [Finset.sum_add_distrib] at h1
      have hs1 : ∑ t ∈ U, ((Finsupp.single n0 (1 : ℤ)) t).natAbs = 1 := by
        rw [Finset.sum_eq_single n0]
        · simp
        · intro b _ hb; rw [Finsupp.single_eq_of_ne hb]; simp
        · intro h; exact (h (Finset.mem_insert_self _ _)).elim
      have hs2 : ∑ t ∈ U, (c t).natAbs = ∑ t ∈ c.support, (c t).natAbs :=
        (Finset.sum_subset (Finset.subset_insert n0 c.support)
          (fun t _ hnt => by simp [Finsupp.notMem_support_iff.mp hnt])).symm
      omega
    have hd_val : ∑ t ∈ d.support, (d t : ℝ) * ((seq t).val : ℝ) = (f.val : ℝ) := by
      have hxeq' : f + ∑ t ∈ c.support, c t • seq t = seq n0 := hxeq
      have hxe : ((f + ∑ t ∈ c.support, c t • seq t).val : ℝ) = ((seq n0).val : ℝ) := by rw [hxeq']
      have hadd : ((f + ∑ t ∈ c.support, c t • seq t).val : ℝ) =
          (f.val : ℝ) + ∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ) := by
        have h1 : ((f + ∑ t ∈ c.support, c t • seq t).val : ℝ) =
            (f.val : ℝ) + ((∑ t ∈ c.support, c t • seq t).val : ℝ) := by
          change ((f.val + (∑ t ∈ c.support, c t • seq t).val : ℚ) : ℝ) = _; push_cast; rfl
        rw [h1, zInvP_sum_val_real]
      rw [hadd] at hxe
      let U := insert n0 c.support
      have hsubU : d.support ⊆ U := fun t ht => by
        by_contra hnu
        have htne : t ≠ n0 := fun h => hnu (h ▸ Finset.mem_insert_self n0 c.support)
        have hct : c t = 0 := Finsupp.notMem_support_iff.mp (fun h => hnu (Finset.mem_insert_of_mem h))
        exact (Finsupp.mem_support_iff.mp ht) (by simp [d, Finsupp.single_eq_of_ne htne, hct])
      rw [Finset.sum_subset hsubU (fun t _ hnt => by simp [Finsupp.notMem_support_iff.mp hnt])]
      have hrew : ∑ t ∈ U, (d t : ℝ) * ((seq t).val : ℝ) =
          (∑ t ∈ U, ((Finsupp.single n0 (1 : ℤ) t : ℤ) : ℝ) * ((seq t).val : ℝ)) -
          (∑ t ∈ U, (c t : ℝ) * ((seq t).val : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; congr 1; ext t; simp [d, sub_mul]
      rw [hrew]
      have hs1 : ∑ t ∈ U, ((Finsupp.single n0 (1 : ℤ) t : ℤ) : ℝ) * ((seq t).val : ℝ) = ((seq n0).val : ℝ) := by
        rw [Finset.sum_eq_single n0]
        · simp
        · intro b _ hb; rw [Finsupp.single_eq_of_ne hb]; simp
        · intro h; exact (h (Finset.mem_insert_self _ _)).elim
      have hs2 : ∑ t ∈ U, (c t : ℝ) * ((seq t).val : ℝ) = ∑ t ∈ c.support, (c t : ℝ) * ((seq t).val : ℝ) :=
        (Finset.sum_subset (Finset.subset_insert n0 c.support)
          (fun t _ hnt => by simp [Finsupp.notMem_support_iff.mp hnt])).symm
      rw [hs1, hs2]; linarith
    have hbd : |∑ t ∈ d.support, (d t : ℝ) * ((seq t).val : ℝ)| ≤ (MF : ℝ) := by
      rw [hd_val]; exact hMF f hf
    have hz := rapidGrowth_coeff_zero_of_ge p hp.out.two_le (fun t => ((seq t).val : ℝ))
      hlo hhi (k + 1) MF d hd0 hdl1 hbd n0 (by omega)
    rw [hd_n0] at hz; omega
  have hint : subgroupInterior B₁.toGroupBornologyIdeal = subgroupInterior B₂.toGroupBornologyIdeal := by
    ext S; constructor
    · rintro ⟨H, hH, hSH⟩
      have hbot := no_nonzero_subgroup_in_rapidGrowth_covBornGen p seq Seven (fun _ h => h.1) hlo hhi H hH
      rw [hbot] at hSH
      exact ⟨⊥, bot_subgroup_mem B₂.toGroupBornologyIdeal, hSH⟩
    · rintro ⟨H, hH, hSH⟩
      have hbot := no_nonzero_subgroup_in_rapidGrowth_covBornGen p seq Sodd (fun _ h => h.1) hlo hhi H hH
      rw [hbot] at hSH
      exact ⟨⊥, bot_subgroup_mem B₁.toGroupBornologyIdeal, hSH⟩
  have hcl_eq : ∀ (Sidx : Set ℕ) (hinf : ∀ M : ℕ, ∃ t ∈ Sidx, M ≤ t),
      subgroupClosure (covBornGen (seq '' Sidx)).toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal := by
    intro Sidx hinf
    let oneZ : ZInvP p := zInvPInt p 1
    have hTmem : ({oneZ} ∪ seq '' Sidx) ∈ (covBornGen (seq '' Sidx)).sets :=
      (covBornGen (seq '' Sidx)).union_mem ((covBornGen (seq '' Sidx)).singleton_mem oneZ)
        (covBornGen_minimal _).1
    ext S; constructor
    · intro _; trivial
    · intro _
      refine ⟨{oneZ} ∪ seq '' Sidx, hTmem, fun x _ => ?_⟩
      rcases x with ⟨q, e, a, ha⟩
      obtain ⟨t, htS, hte⟩ := hinf e
      let H := AddSubgroup.closure ({oneZ} ∪ seq '' Sidx)
      have hone : oneZ ∈ H := AddSubgroup.subset_closure (Or.inl rfl)
      have hseqt : seq t ∈ H := AddSubgroup.subset_closure (Or.inr ⟨t, htS, rfl⟩)
      have hinv_eq : zInvPMk p 1 t = seq t - ((p : ℤ) ^ (t ^ 2)) • oneZ := by
        ext; simp [seq, rapidSeqB1, oneZ, zInvPInt, zInvPMk]
      have hinvH : zInvPMk p 1 t ∈ H := by
        rw [hinv_eq]
        exact H.sub_mem hseqt (H.zsmul_mem hone _)
      have hx_eq : (⟨q, ⟨e, a, ha⟩⟩ : ZInvP p) = (a * ((p ^ (t - e) : ℕ) : ℤ)) • zInvPMk p 1 t := by
        ext
        have hval : ((a * ((p ^ (t - e) : ℕ) : ℤ)) • zInvPMk p 1 t).val =
            ((a * ((p ^ (t - e) : ℕ) : ℤ) : ℤ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ t) := by
          simp [zInvPMk]
        change q = ((a * ((p ^ (t - e) : ℕ) : ℤ)) • zInvPMk p 1 t).val
        rw [hval, ha]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpow : (p : ℚ) ^ t = (p : ℚ) ^ e * (p : ℚ) ^ (t - e) := by
          rw [← pow_add, Nat.add_sub_of_le hte]
        rw [hpow]; push_cast; field_simp [hp0]
      rw [hx_eq]
      exact H.zsmul_mem hinvH _
  have hcl1 : subgroupClosure B₁.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal :=
    hcl_eq Seven fun M => ⟨2 * (M + 1), ⟨by omega, by omega⟩, by omega⟩
  have hcl2 : subgroupClosure B₂.toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal :=
    hcl_eq Sodd fun M => ⟨2 * (M + 1) + 1, ⟨by omega, by omega⟩, by omega⟩
  exact ⟨B₁, B₂, hne, hint, hcl1.trans hcl2.symm, hcl1, harch1, harch2⟩

end SaturationSandwichAndTomography

/-! ## Section 6 · Emergence Phase XLI: Universal Open-Slab Level-2 Localized Lasserre Positivstellensatz -/

section UniversalOpenSlabLasserre

/-- **Universal Open-Slab Level-2 Localized Lasserre Positivstellensatz (Phase XLI):**
    For EVERY nonempty open interval `(L, U) ⊆ (0, 1)` (`0 < L ≤ U < 1`), the exact degree-3
    Positivstellensatz identity
    `(1 - U)⁻¹ * a^2 * (U - a) + L⁻¹ * (1 - a)^2 * (a - L) + a*(1-a)*((L⁻¹ - (1-U)⁻¹)*a - (L⁻¹ + 2)) = -1`
    holds algebraically for all `a : ℝ`.
    Unifies `Q_dom` (`L = U = 1/2`), `Q_tri3` (`L = 1/3, U = 2/3`), and arbitrary fractional bands
    at fixed Level-2 SOS degree with zero floating-point error. -/
theorem universal_open_slab_level2_positivstellensatz (L U a : ℝ) (hL : L ≠ 0) (hU : 1 - U ≠ 0) :
    (1 - U)⁻¹ * a ^ 2 * (U - a) + L⁻¹ * (1 - a) ^ 2 * (a - L) +
    a * (1 - a) * ((L⁻¹ - (1 - U)⁻¹) * a - (L⁻¹ + 2)) = -1 := by
  field_simp [hL, hU]
  ring

/-- Immediate Boolean refutation + continuous LP feasibility separation from the universal
    Level-2 Positivstellensatz: for EVERY `0 < L ≤ U < 1`, the midpoint `(L + U) / 2` satisfies
    the continuous slab `0 ≤ a ≤ 1 ∧ L ≤ a ≤ U`, while NO Boolean value `a ∈ {0, 1}` satisfies
    `L ≤ a ≤ U`. -/
theorem universal_open_slab_bool_unsat_and_lp_feasible (L U : ℝ)
    (hLpos : 0 < L) (hLU : L ≤ U) (hU1 : U < 1) :
    (∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ L ≤ a ∧ a ≤ U) ∧
    (∀ a : ℝ, a * (1 - a) = 0 → ¬ (L ≤ a ∧ a ≤ U)) := by
  refine ⟨⟨(L + U) / 2, by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  intro a hbool ⟨hLa, haU⟩
  have h1 := universal_open_slab_level2_positivstellensatz L U a (ne_of_gt hLpos) (by linarith)
  rw [hbool, zero_mul, add_zero] at h1
  have hterm1 : 0 ≤ (1 - U)⁻¹ * a ^ 2 * (U - a) := by
    have h1u : 0 < (1 - U)⁻¹ := inv_pos.mpr (by linarith)
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hua : 0 ≤ U - a := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt h1u) ha2) hua
  have hterm2 : 0 ≤ L⁻¹ * (1 - a) ^ 2 * (a - L) := by
    have hl : 0 < L⁻¹ := inv_pos.mpr hLpos
    have h1a2 : 0 ≤ (1 - a) ^ 2 := sq_nonneg (1 - a)
    have hal : 0 ≤ a - L := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt hl) h1a2) hal
  linarith

end UniversalOpenSlabLasserre

end Emergence.OmegaStage5StructuralInformation
