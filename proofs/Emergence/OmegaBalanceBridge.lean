module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Project Ω Stage 1 Bridge Theorems (`Emergence.OmegaBalanceBridge`)

Machine-checked Lean 4 formalization of the four core bridge theorems adjudicated from
Fundamental Object Discovery Captain Wave `Ω-CW1` (incorporating Adversarial Vetoes V1–V7):

1. **Section 1 — Ultrametric No-Frobenius-Gap & Archimedean Escape (Target L4):**
   - `ultrametric_spec_sub_closed` & `ultrametric_no_frobenius_gap`: For any abelian group `G`,
     witness subgroup `Λ ≤ G`, symmetric 2-into-1 closed (ultrametric) tolerance subgroup `U ≤ G`,
     and center `c : G`, the scaling spectrum `{k > 0 | ∃ u ∈ U, k • c + u ∈ Λ}` is closed under
     positive subtraction and is therefore either empty or principal `dℕ_{≥1}` (zero Tier-2
     Frobenius gaps).
   - `archimedean_escape_gen23`: Over `ℚ`, `c = 1/2`, `U = [-1/6, 1/6]`, `Λ = ℤ` achieves exact
     non-principal spectrum `⟨2, 3⟩ = {k : ℕ | 2 ≤ k}` (`1 ∉ Spec`, `∀ k ≥ 2, k ∈ Spec`).

2. **Section 2 — Dual Subtractivity Bifurcation & V6 Additive-Tract Separation (Target L2):**
   - `subtractiveClosure_isSubtractive` & `subtractiveClosure_minimal`: One-step subtractive
     closure `Ẑ = {y | ∃ x ∈ Z, x + y ∈ Z}` is the smallest subtractive submonoid containing `Z`.
   - `natSubmonoid_subtractive_iff`: A submonoid `S ≤ ℕ` is subtractive iff `S = ⊥` or `S = dℕ`.
   - `hyperfield_subtractive_implies_deterministic` & `hyperfield_nonsubtractive_zero_one_collapse`:
     For any hyperfield nullset `N_F ≤ Multiset G`, subtractivity forces deterministic addition
     (classical field), and ANY non-field hyperfield undergoes total zero-one collapse `N̂_F = univ`.
   - `v6_additiveTract_strictly_intermediate`: Explicit counterexample (Adversarial Veto V6) on
     `ℕ × ℕ` showing an additive Baker–Bowler tract can be non-subtractive with strictly
     intermediate closure `N_F ⊊ N̂_F ⊊ univ`.

3. **Section 3 — `{1,2}`-Absorption Ostrowski Theorem & `p = 2` Counterexample (Target L1):**
   - `isUltrametric_iff_abs12`: For any field `F` and multiplicative triangle-inequality map
     `v : AbsValToT F` (morphism into Viro's triangle hyperfield `𝒯`), `v` is ultrametric iff
     `v(N_F)` satisfies `{1,2}`-absorption (`InPhiNull v a n b → InPhiNull v a 1 b ∨ InPhiNull v a 2 b`).
   - `charP_implies_isUltrametric`: Positive characteristic forces ultrametricity (hence `ABS12`).
   - `zmod2_bare_abs2_counterexample`: On `ZMod 2`, `InPhiNull v 1 1 1` holds while
     `¬ InPhiNull v 1 2 1`, certifying why bare 2-absorption fails at `p = 2`.

4. **Section 4 — Repaired Symmetric Balance Monoids `Bal` (Target L3, Vetoes V2 & V4):**
   - `BalanceMonoid` with explicit `(B2')` `⊥`-invariance (`bowtie (bot ::ₘ L) R ↔ bowtie L R`),
     `BalHom` composition & kernel-free No-Go composition (`noSingleTarget_tier2_nogo`).
   - `signPlus_iso_bool`: Exact `Bal` isomorphism `𝕊_+ ≅ 𝔹`.
   - `p3_valid_nontransitive_no_negation`: Wave II's asymmetric phase `P_3 ⊂ ℙ` on `Option (ZMod 3)`
     satisfies all `BalanceMonoid` axioms including `⊥`-invariance, is non-transitive, and has no
     negation element.
   - `v4_f2_refutes_open_qtri3_k1`: Explicit `ZMod 2` refutation of strict-inequality open `Q_tri3`
     at `k = 1`, certifying Veto V4's kernel-free / char-0 boundary on Prop. 2.1. -/

@[expose] public section
namespace Emergence.OmegaBalanceBridge

open scoped BigOperators

/-! ## Section 1 · Ultrametric No-Frobenius-Gap & Archimedean Escape (Target L4) -/

section UltrametricNoGap

/-- Scaling spectrum of a center `c : G` with respect to tolerance subgroup `U ≤ G` and witness
    subgroup `Λ ≤ G`: positive integers `k` such that `k • c + U` meets `Λ`. -/
def UltrametricSpec {G : Type*} [AddCommGroup G]
    (c : G) (U Λ : AddSubgroup G) : Set ℕ :=
  {k : ℕ | 0 < k ∧ ∃ u ∈ U, (k : ℤ) • c + u ∈ Λ}

/-- If `U` and `Λ` are additive subgroups of `G` (symmetric & 2-into-1 closed), then
    `UltrametricSpec c U Λ` is closed under positive subtraction. -/
theorem ultrametric_spec_sub_closed {G : Type*} [AddCommGroup G]
    (c : G) (U Λ : AddSubgroup G) {k₁ k₂ : ℕ}
    (h1 : k₁ ∈ UltrametricSpec c U Λ) (h2 : k₂ ∈ UltrametricSpec c U Λ)
    (hlt : k₂ < k₁) : k₁ - k₂ ∈ UltrametricSpec c U Λ := by
  rcases h1 with ⟨_, u₁, hu₁, hl₁⟩
  rcases h2 with ⟨_, u₂, hu₂, hl₂⟩
  refine ⟨Nat.sub_pos_of_lt hlt, u₁ - u₂, U.sub_mem hu₁ hu₂, ?_⟩
  have hsub : ((k₁ - k₂ : ℕ) : ℤ) • c + (u₁ - u₂) =
      ((k₁ : ℤ) • c + u₁) - ((k₂ : ℤ) • c + u₂) := by
    rw [Nat.cast_sub (le_of_lt hlt), sub_smul]
    abel
  rw [hsub]
  exact Λ.sub_mem hl₁ hl₂

/-- `UltrametricSpec` is also closed under addition (hence a subsemigroup of `ℕ_{≥1}`). -/
theorem ultrametric_spec_add_closed {G : Type*} [AddCommGroup G]
    (c : G) (U Λ : AddSubgroup G) {k₁ k₂ : ℕ}
    (h1 : k₁ ∈ UltrametricSpec c U Λ) (h2 : k₂ ∈ UltrametricSpec c U Λ) :
    k₁ + k₂ ∈ UltrametricSpec c U Λ := by
  rcases h1 with ⟨hp₁, u₁, hu₁, hl₁⟩
  rcases h2 with ⟨_, u₂, hu₂, hl₂⟩
  refine ⟨by omega, u₁ + u₂, U.add_mem hu₁ hu₂, ?_⟩
  have hadd : ((k₁ + k₂ : ℕ) : ℤ) • c + (u₁ + u₂) =
      ((k₁ : ℤ) • c + u₁) + ((k₂ : ℤ) • c + u₂) := by
    rw [Nat.cast_add, add_smul]
    abel
  rw [hadd]
  exact Λ.add_mem hl₁ hl₂

/-- Positive multiples `d * m` of a member `d ∈ UltrametricSpec` remain in `UltrametricSpec`. -/
theorem ultrametric_spec_mul_closed {G : Type*} [AddCommGroup G]
    (c : G) (U Λ : AddSubgroup G) {d : ℕ}
    (hd : d ∈ UltrametricSpec c U Λ) :
    ∀ m : ℕ, 0 < m → d * m ∈ UltrametricSpec c U Λ := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hd
    | succ k =>
      have h1 : d * (k + 1) ∈ UltrametricSpec c U Λ := ih (by omega)
      have heq : d * (k + 2) = d * (k + 1) + d := by ring
      rw [heq]
      exact ultrametric_spec_add_closed c U Λ h1 hd

/-- **Ultrametric No-Frobenius-Gap Theorem:**
    Every subgroup-tolerance scaling spectrum `UltrametricSpec c U Λ` is either empty (Tier 0) or
    principal `dℕ_{≥1}` (SAT if `d = 1`, Tier 1 if `d ≥ 2`). Tier-2 Frobenius gaps are impossible. -/
theorem ultrametric_no_frobenius_gap {G : Type*} [AddCommGroup G]
    (c : G) (U Λ : AddSubgroup G) :
    UltrametricSpec c U Λ = ∅ ∨
      ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, k ∈ UltrametricSpec c U Λ ↔ 0 < k ∧ d ∣ k := by
  classical
  by_cases hne : (UltrametricSpec c U Λ).Nonempty
  · right
    have hex : ∃ k : ℕ, k ∈ UltrametricSpec c U Λ := hne
    let d := Nat.find hex
    have hd_mem : d ∈ UltrametricSpec c U Λ := Nat.find_spec hex
    have hd_pos : 0 < d := hd_mem.1
    refine ⟨d, hd_pos, ?_⟩
    intro k
    constructor
    · intro hk
      refine ⟨hk.1, ?_⟩
      by_contra hndiv
      have hdm : d * (k / d) + k % d = k := Nat.div_add_mod k d
      have hr_pos : 0 < k % d := Nat.pos_of_ne_zero (fun h => hndiv (Nat.dvd_of_mod_eq_zero h))
      have hr_lt : k % d < d := Nat.mod_lt k hd_pos
      have hq_pos : 0 < k / d := by
        by_contra hq0
        have hq : k / d = 0 := Nat.eq_zero_of_not_pos hq0
        rw [hq, mul_zero, zero_add] at hdm
        have hk_lt : k < d := by rw [← hdm]; exact hr_lt
        exact Nat.find_min hex hk_lt hk
      have hqd_mem : d * (k / d) ∈ UltrametricSpec c U Λ :=
        ultrametric_spec_mul_closed c U Λ hd_mem (k / d) hq_pos
      have hqd_lt : d * (k / d) < k := by linarith
      have hr_eq : k % d = k - d * (k / d) := Nat.eq_sub_of_add_eq' hdm
      have hr_mem : k % d ∈ UltrametricSpec c U Λ := by
        rw [hr_eq]
        exact ultrametric_spec_sub_closed c U Λ hk hqd_mem hqd_lt
      exact Nat.find_min hex hr_lt hr_mem
    · rintro ⟨hk_pos, m, rfl⟩
      have hm_pos : 0 < m := by
        rcases m with _ | m
        · simp at hk_pos
        · exact Nat.succ_pos m
      exact ultrametric_spec_mul_closed c U Λ hd_mem m hm_pos
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- Archimedean escape spectrum for `c = 1/2`, `U = [-1/6, 1/6]` over `ℚ` with witness lattice `ℤ`:
    at scale `k`, Minkowski sum `k • U = [-k/6, k/6]`, so `k/2 + k • U = [k/3, 2k/3]`. -/
def ArchimedeanEscapeSpec (k : ℕ) : Prop :=
  0 < k ∧ ∃ n : ℤ, (k : ℚ) / 3 ≤ (n : ℚ) ∧ (n : ℚ) ≤ 2 * (k : ℚ) / 3

/-- **Archimedean Escape Witness (`⟨2, 3⟩`):** Breaking 2-into-1 closure via `U = [-1/6, 1/6]`
    realizes exact non-principal spectrum `⟨2, 3⟩ = {k : ℕ | 2 ≤ k}` (`1 ∉ Spec`). -/
theorem archimedean_escape_gen23 (k : ℕ) :
    ArchimedeanEscapeSpec k ↔ 2 ≤ k := by
  constructor
  · rintro ⟨hk, n, hlo, hhi⟩
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have hlo' : (1 : ℚ) ≤ 3 * (n : ℚ) := by linarith
    have hhi' : 3 * (n : ℚ) ≤ 2 := by linarith
    have hloZ : (1 : ℤ) ≤ 3 * n := by exact_mod_cast hlo'
    have hhiZ : 3 * n ≤ (2 : ℤ) := by exact_mod_cast hhi'
    omega
  · intro hk2
    refine ⟨by omega, ((k / 2 : ℕ) : ℤ), ?_, ?_⟩
    · have h1 : k ≤ 3 * (k / 2) := by omega
      have h1q : (k : ℚ) ≤ 3 * ((k / 2 : ℕ) : ℚ) := by exact_mod_cast h1
      rw [Int.cast_natCast]
      linarith
    · have h2 : 3 * (k / 2) ≤ 2 * k := by omega
      have h2q : 3 * ((k / 2 : ℕ) : ℚ) ≤ 2 * (k : ℚ) := by exact_mod_cast h2
      rw [Int.cast_natCast]
      linarith

end UltrametricNoGap

/-! ## Section 2 · Dual Subtractivity Bifurcation & V6 Tract Separation (Target L2) -/

section SubtractivityBifurcation

/-- A submonoid `S` of a commutative additive monoid `M` is **subtractive** (unitary) iff
    `x ∈ S → x + y ∈ S → y ∈ S`. -/
def IsSubtractive {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) : Prop :=
  ∀ x y : M, x ∈ S → x + y ∈ S → y ∈ S

/-- The one-step **subtractive closure** `Ŝ = {y | ∃ x ∈ S, x + y ∈ S}`. -/
def subtractiveClosure {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) : AddSubmonoid M where
  carrier := {y : M | ∃ x ∈ S, x + y ∈ S}
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨x₁, hx₁, hxa⟩ ⟨x₂, hx₂, hxb⟩
    refine ⟨x₁ + x₂, S.add_mem hx₁ hx₂, ?_⟩
    have h : x₁ + x₂ + (a + b) = (x₁ + a) + (x₂ + b) := by abel
    rw [h]
    exact S.add_mem hxa hxb

theorem le_subtractiveClosure {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    S ≤ subtractiveClosure S := by
  intro y hy
  exact ⟨0, S.zero_mem, by simpa using hy⟩

theorem subtractiveClosure_isSubtractive {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    IsSubtractive (subtractiveClosure S) := by
  rintro a b ⟨x₁, hx₁, hxa⟩ ⟨x₂, hx₂, hxab⟩
  refine ⟨(x₁ + a) + x₂, S.add_mem hxa hx₂, ?_⟩
  have h : (x₁ + a) + x₂ + b = x₁ + (x₂ + (a + b)) := by abel
  rw [h]
  exact S.add_mem hx₁ hxab

theorem subtractiveClosure_minimal {M : Type*} [AddCommMonoid M]
    {S T : AddSubmonoid M} (hST : S ≤ T) (hT : IsSubtractive T) :
    subtractiveClosure S ≤ T := by
  rintro y ⟨x, hx, hxy⟩
  exact hT x y (hST hx) (hST hxy)

/-- **Dual Bifurcation Part A (`ℕ`-submonoids):** A submonoid `S ≤ ℕ` is subtractive iff it is
    trivial (`{0}`) or principal (`dℕ`). Thus Tier-2 Frobenius gaps exist iff `¬ IsSubtractive S`. -/
theorem natSubmonoid_subtractive_iff (S : AddSubmonoid ℕ) :
    IsSubtractive S ↔ (∀ n ∈ S, n = 0) ∨ ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, n ∈ S ↔ d ∣ n := by
  classical
  constructor
  · intro hsub
    by_cases hpos : ∃ k : ℕ, 0 < k ∧ k ∈ S
    · right
      let d := Nat.find hpos
      have hd : 0 < d ∧ d ∈ S := Nat.find_spec hpos
      refine ⟨d, hd.1, ?_⟩
      intro n
      constructor
      · intro hn
        by_contra hndiv
        have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
        have hr_pos : 0 < n % d := Nat.pos_of_ne_zero (fun h => hndiv (Nat.dvd_of_mod_eq_zero h))
        have hr_lt : n % d < d := Nat.mod_lt n hd.1
        have hqd : d * (n / d) ∈ S := by
          have h : d * (n / d) = (n / d) • d := by simp [smul_eq_mul, mul_comm]
          rw [h]
          exact S.nsmul_mem hd.2 (n / d)
        have hr_mem : n % d ∈ S := hsub (d * (n / d)) (n % d) hqd (by rwa [hdm])
        exact Nat.find_min hpos hr_lt ⟨hr_pos, hr_mem⟩
      · rintro ⟨m, rfl⟩
        have h : d * m = m • d := by simp [smul_eq_mul, mul_comm]
        rw [h]
        exact S.nsmul_mem hd.2 m
    · left
      intro n hn
      by_contra hne
      exact hpos ⟨n, Nat.pos_of_ne_zero hne, hn⟩
  · rintro (htriv | ⟨d, _, hdiv⟩)
    · intro x y hx hxy
      have h0 := htriv (x + y) hxy
      have hy0 : y = 0 := by omega
      subst hy0
      exact S.zero_mem
    · intro x y hx hxy
      rw [hdiv] at hx hxy ⊢
      exact (Nat.dvd_add_right hx).mp hxy

/-- Abstract Hyperfield packaged with its nullset submonoid `N_F ≤ Multiset G` (where `G` is the
    abelian multiplicative group of nonzero elements and `Option G` is `G ∪ {0}`). -/
structure HyperfieldNullset (G : Type*) [CommGroup G] where
  boxplus : G → G → Set (Option G)
  neg : G → G
  N : AddSubmonoid (Multiset G)
  boxplus_nonempty : ∀ a b : G, (boxplus a b).Nonempty
  zero_in_boxplus_iff : ∀ a b : G, none ∈ boxplus a b ↔ b = neg a
  pair_neg_mem : ∀ a : G, ({a, neg a} : Multiset G) ∈ N
  pair_mem_iff : ∀ a b : G, ({a, b} : Multiset G) ∈ N ↔ b = neg a
  singleton_not_mem : ∀ a : G, ({a} : Multiset G) ∉ N
  triple_of_some_mem : ∀ a b c : G, some c ∈ boxplus a b → ({a, b, neg c} : Multiset G) ∈ N
  scale_mem : ∀ (g : G) (m : Multiset G), m ∈ N → m.map (g * ·) ∈ N

private lemma mset_pair_add_sing {α : Type*} (a b c : α) :
    ({a, b} : Multiset α) + {c} = {a, b, c} := by
  change (a ::ₘ b ::ₘ 0) + (c ::ₘ 0) = a ::ₘ b ::ₘ c ::ₘ 0
  rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]

private lemma mset_swap_pair {α : Type*} (a b : α) :
    ({a, b} : Multiset α) = {b, a} := by
  change a ::ₘ b ::ₘ 0 = b ::ₘ a ::ₘ 0
  exact Multiset.cons_swap a b 0

private lemma mset_five_rearrange {α : Type*} (a b c d e : α) :
    ({a, b, c} : Multiset α) + {d, e} = {a, b, e} + {d, c} := by
  have h1 : ({a, b, c} : Multiset α) = {a} + {b} + {c} := by
    change a ::ₘ b ::ₘ c ::ₘ 0 = (a ::ₘ 0) + (b ::ₘ 0) + (c ::ₘ 0)
    simp [Multiset.cons_add]
  have h2 : ({d, e} : Multiset α) = {d} + {e} := by
    change d ::ₘ e ::ₘ 0 = (d ::ₘ 0) + (e ::ₘ 0)
    simp
  have h3 : ({a, b, e} : Multiset α) = {a} + {b} + {e} := by
    change a ::ₘ b ::ₘ e ::ₘ 0 = (a ::ₘ 0) + (b ::ₘ 0) + (e ::ₘ 0)
    simp [Multiset.cons_add]
  have h4 : ({d, c} : Multiset α) = {d} + {c} := by
    change d ::ₘ c ::ₘ 0 = (d ::ₘ 0) + (c ::ₘ 0)
    simp
  rw [h1, h2, h3, h4]
  abel

/-- **Dual Bifurcation Part B (Hyperfields — Subtractive ⇒ Deterministic / Classical Field):**
    If a hyperfield's nullset `N_F` is subtractive, then `a ⊞ b` has at most one element for every
    `a, b ∈ G` (deterministic addition). -/
theorem hyperfield_subtractive_implies_deterministic {G : Type*} [CommGroup G]
    (H : HyperfieldNullset G) (hsub : IsSubtractive H.N) (a b : G) :
    (H.boxplus a b).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  cases c₁ with
  | none =>
    cases c₂ with
    | none => rfl
    | some g₂ =>
      have hb : b = H.neg a := (H.zero_in_boxplus_iff a b).mp hc₁
      have hab : ({a, b} : Multiset G) ∈ H.N := (H.pair_mem_iff a b).mpr hb
      have h3 : ({a, b, H.neg g₂} : Multiset G) ∈ H.N := H.triple_of_some_mem a b g₂ hc₂
      have hsing : ({H.neg g₂} : Multiset G) ∈ H.N :=
        hsub _ _ hab (by rw [mset_pair_add_sing]; exact h3)
      exact False.elim (H.singleton_not_mem (H.neg g₂) hsing)
  | some g₁ =>
    cases c₂ with
    | none =>
      have hb : b = H.neg a := (H.zero_in_boxplus_iff a b).mp hc₂
      have hab : ({a, b} : Multiset G) ∈ H.N := (H.pair_mem_iff a b).mpr hb
      have h3 : ({a, b, H.neg g₁} : Multiset G) ∈ H.N := H.triple_of_some_mem a b g₁ hc₁
      have hsing : ({H.neg g₁} : Multiset G) ∈ H.N :=
        hsub _ _ hab (by rw [mset_pair_add_sing]; exact h3)
      exact False.elim (H.singleton_not_mem (H.neg g₁) hsing)
    | some g₂ =>
      have h31 : ({a, b, H.neg g₁} : Multiset G) ∈ H.N := H.triple_of_some_mem a b g₁ hc₁
      have h32 : ({a, b, H.neg g₂} : Multiset G) ∈ H.N := H.triple_of_some_mem a b g₂ hc₂
      have hpg : ({g₁, H.neg g₁} : Multiset G) ∈ H.N := H.pair_neg_mem g₁
      have hpair : ({g₁, H.neg g₂} : Multiset G) ∈ H.N :=
        hsub _ _ h31 (by rw [mset_five_rearrange]; exact H.N.add_mem h32 hpg)
      have hneg_eq : H.neg g₂ = H.neg g₁ := (H.pair_mem_iff g₁ (H.neg g₂)).mp hpair
      have hpair_sym1 : ({H.neg g₁, g₁} : Multiset G) ∈ H.N := by
        rw [mset_swap_pair]; exact H.pair_neg_mem g₁
      have hpair_sym2 : ({H.neg g₁, g₂} : Multiset G) ∈ H.N := by
        rw [← hneg_eq, mset_swap_pair]; exact H.pair_neg_mem g₂
      have h1 := (H.pair_mem_iff (H.neg g₁) g₁).mp hpair_sym1
      have h2 := (H.pair_mem_iff (H.neg g₁) g₂).mp hpair_sym2
      rw [h1, h2]

/-- **Dual Bifurcation Part C (Hyperfield Zero-One Collapse):**
    For EVERY non-field hyperfield (where `∃ a b c₁ c₂, c₁ ∈ a ⊞ b ∧ c₂ ∈ a ⊞ b ∧ c₁ ≠ c₂`),
    the subtractive closure collapses completely to `univ` (`∀ m, m ∈ subtractiveClosure H.N`). -/
theorem hyperfield_nonsubtractive_zero_one_collapse {G : Type*} [CommGroup G]
    (H : HyperfieldNullset G)
    (hnonfield : ∃ a b c₁ c₂, c₁ ∈ H.boxplus a b ∧ c₂ ∈ H.boxplus a b ∧ c₁ ≠ c₂) :
    ∀ m : Multiset G, m ∈ subtractiveClosure H.N := by
  have hsing_exists : ∃ h : G, ({h} : Multiset G) ∈ subtractiveClosure H.N := by
    rcases hnonfield with ⟨a, b, c₁, c₂, hc₁, hc₂, hne⟩
    cases c₁ with
    | none =>
      cases c₂ with
      | none => exact False.elim (hne rfl)
      | some g₂ =>
        refine ⟨H.neg g₂, {a, b}, (H.pair_mem_iff a b).mpr ((H.zero_in_boxplus_iff a b).mp hc₁), ?_⟩
        rw [mset_pair_add_sing]; exact H.triple_of_some_mem a b g₂ hc₂
    | some g₁ =>
      cases c₂ with
      | none =>
        refine ⟨H.neg g₁, {a, b}, (H.pair_mem_iff a b).mpr ((H.zero_in_boxplus_iff a b).mp hc₂), ?_⟩
        rw [mset_pair_add_sing]; exact H.triple_of_some_mem a b g₁ hc₁
      | some g₂ =>
        have h31 : ({a, b, H.neg g₁} : Multiset G) ∈ H.N := H.triple_of_some_mem a b g₁ hc₁
        have h32 : ({a, b, H.neg g₂} : Multiset G) ∈ H.N := H.triple_of_some_mem a b g₂ hc₂
        have hpg : ({g₁, H.neg g₁} : Multiset G) ∈ H.N := H.pair_neg_mem g₁
        have hpair_cl : ({g₁, H.neg g₂} : Multiset G) ∈ subtractiveClosure H.N :=
          ⟨{a, b, H.neg g₁}, h31, by rw [mset_five_rearrange]; exact H.N.add_mem h32 hpg⟩
        rcases H.boxplus_nonempty g₁ (H.neg g₂) with ⟨d, hd⟩
        cases d with
        | none =>
          have hneg_eq : H.neg g₂ = H.neg g₁ := (H.zero_in_boxplus_iff g₁ (H.neg g₂)).mp hd
          have hpair_sym1 : ({H.neg g₁, g₁} : Multiset G) ∈ H.N := by
            rw [mset_swap_pair]; exact H.pair_neg_mem g₁
          have hpair_sym2 : ({H.neg g₁, g₂} : Multiset G) ∈ H.N := by
            rw [← hneg_eq, mset_swap_pair]; exact H.pair_neg_mem g₂
          have h1 := (H.pair_mem_iff (H.neg g₁) g₁).mp hpair_sym1
          have h2 := (H.pair_mem_iff (H.neg g₁) g₂).mp hpair_sym2
          exact False.elim (hne (congrArg some (h1.trans h2.symm)))
        | some d₀ =>
          have h3d : ({g₁, H.neg g₂, H.neg d₀} : Multiset G) ∈ subtractiveClosure H.N :=
            le_subtractiveClosure H.N (H.triple_of_some_mem g₁ (H.neg g₂) d₀ hd)
          exact ⟨H.neg d₀, subtractiveClosure_isSubtractive H.N _ _ hpair_cl
            (by rw [mset_pair_add_sing]; exact h3d)⟩
  rcases hsing_exists with ⟨h, x, hx, hxh⟩
  have hall_sing : ∀ u : G, ({u} : Multiset G) ∈ subtractiveClosure H.N := by
    intro u
    refine ⟨x.map ((u * h⁻¹) * ·), H.scale_mem (u * h⁻¹) x hx, ?_⟩
    have hm : (x + {h}).map ((u * h⁻¹) * ·) = x.map ((u * h⁻¹) * ·) + {u} := by
      simp [Multiset.map_add, mul_assoc]
    rw [← hm]
    exact H.scale_mem (u * h⁻¹) (x + {h}) hxh
  intro m
  induction m using Multiset.induction_on with
  | empty => exact (subtractiveClosure H.N).zero_mem
  | cons a s ih =>
    have hcons : a ::ₘ s = {a} + s := by simp
    rw [hcons]
    exact (subtractiveClosure H.N).add_mem (hall_sing a) ih

/-- Adversarial Veto V6 additive Baker–Bowler tract on `G = {+1, -1}` encoded as pairs
    `(count +1, count -1) ∈ ℕ × ℕ`: generated by `(1,1), (3,1), (1,3)`. -/
def v6TractSubmonoid : AddSubmonoid (ℕ × ℕ) :=
  AddSubmonoid.closure {(1, 1), (3, 1), (1, 3)}

theorem v6Tract_even_sum : ∀ p ∈ v6TractSubmonoid, Even (p.1 + p.2) := by
  intro p hp
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨2, by omega⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    show x.1 + y.1 + (x.2 + y.2) = a + b + (a + b)
    omega

theorem v6Tract_swap_inv : ∀ p ∈ v6TractSubmonoid, (p.2, p.1) ∈ v6TractSubmonoid := by
  intro p hp
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
    · exact AddSubmonoid.subset_closure (by simp)
  | zero => exact v6TractSubmonoid.zero_mem
  | add x y _ _ hx hy =>
    exact v6TractSubmonoid.add_mem hx hy

theorem v6Tract_no_2_0 : ((2, 0) : ℕ × ℕ) ∉ v6TractSubmonoid := by
  have hle : ∀ p ∈ v6TractSubmonoid, p.1 ≤ 3 * p.2 := by
    intro p hp
    induction hp using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl <;> simp
    | zero => simp
    | add x y _ _ hx hy =>
      show x.1 + y.1 ≤ 3 * (x.2 + y.2)
      omega
  intro hmem
  have := hle (2, 0) hmem
  simp at this

/-- **Veto V6 Counterexample:** `v6TractSubmonoid` is non-subtractive, yet its subtractive
    closure is strictly intermediate (`(2, 0) ∈ Ẑ` while `(1, 0) ∉ Ẑ`), separating general
    additive tracts from hyperfields' zero-one collapse. -/
theorem v6_additiveTract_strictly_intermediate :
    ¬ IsSubtractive v6TractSubmonoid ∧
    ((2, 0) : ℕ × ℕ) ∈ subtractiveClosure v6TractSubmonoid ∧
    ((1, 0) : ℕ × ℕ) ∉ subtractiveClosure v6TractSubmonoid := by
  have h11 : ((1, 1) : ℕ × ℕ) ∈ v6TractSubmonoid :=
    AddSubmonoid.subset_closure (by simp)
  have h31 : ((3, 1) : ℕ × ℕ) ∈ v6TractSubmonoid :=
    AddSubmonoid.subset_closure (by simp)
  have hsum : ((1, 1) : ℕ × ℕ) + (2, 0) = (3, 1) := by ext <;> norm_num
  refine ⟨?_, ⟨(1, 1), h11, by rwa [hsum]⟩, ?_⟩
  · intro hsub
    exact v6Tract_no_2_0 (hsub (1, 1) (2, 0) h11 (by rwa [hsum]))
  · rintro ⟨x, hx, hxy⟩
    rcases v6Tract_even_sum x hx with ⟨a, ha⟩
    rcases v6Tract_even_sum (x + (1, 0)) hxy with ⟨b, hb⟩
    have hb' : x.1 + 1 + x.2 = b + b := by simpa using hb
    omega

end SubtractivityBifurcation

/-! ## Section 3 · `{1,2}`-Absorption Ostrowski Theorem & `p = 2` Counterexample (Target L1) -/

section Abs12Ostrowski

/-- A multiplicative balance morphism `F → 𝒯` (absolute value into Viro's triangle hyperfield). -/
structure AbsValToT (F : Type*) [Field F] where
  φ : F → ℝ
  map_zero : φ 0 = 0
  pos_of_ne_zero : ∀ x : F, x ≠ 0 → 0 < φ x
  map_mul : ∀ x y : F, φ (x * y) = φ x * φ y
  map_add_le : ∀ x y : F, φ (x + y) ≤ φ x + φ y

theorem AbsValToT.nonneg {F : Type*} [Field F] (v : AbsValToT F) (x : F) : 0 ≤ v.φ x := by
  by_cases hx : x = 0
  · rw [hx, v.map_zero]
  · exact le_of_lt (v.pos_of_ne_zero x hx)

theorem AbsValToT.map_one {F : Type*} [Field F] (v : AbsValToT F) : v.φ 1 = 1 := by
  have hpos : 0 < v.φ 1 := v.pos_of_ne_zero 1 one_ne_zero
  have hmul : v.φ 1 * v.φ 1 = v.φ 1 := by rw [← v.map_mul, mul_one]
  nlinarith

theorem AbsValToT.map_neg_one {F : Type*} [Field F] (v : AbsValToT F) : v.φ (-1) = 1 := by
  have hpos : 0 < v.φ (-1) := v.pos_of_ne_zero (-1) (neg_ne_zero.mpr one_ne_zero)
  have hsq : v.φ (-1) * v.φ (-1) = 1 := by
    rw [← v.map_mul]
    simpa using v.map_one
  nlinarith

theorem AbsValToT.map_neg {F : Type*} [Field F] (v : AbsValToT F) (x : F) : v.φ (-x) = v.φ x := by
  have : -x = (-1 : F) * x := by ring
  rw [this, v.map_mul, v.map_neg_one, one_mul]

theorem AbsValToT.map_pow {F : Type*} [Field F] (v : AbsValToT F) (x : F) (n : ℕ) :
    v.φ (x ^ n) = v.φ x ^ n := by
  induction n with
  | zero => simp [v.map_one]
  | succ k ih => rw [pow_succ, pow_succ, v.map_mul, ih]

theorem AbsValToT.map_finset_sum_le {F : Type*} [Field F] (v : AbsValToT F)
    {ι : Type*} (s : Finset ι) (f : ι → F) :
    v.φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v.φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (v.map_add_le _ _) (add_le_add_right ih _)

/-- Ultrametric predicate on `v : AbsValToT F`. -/
def IsUltrametric {F : Type*} [Field F] (v : AbsValToT F) : Prop :=
  ∀ x y : F, v.φ (x + y) ≤ max (v.φ x) (v.φ y)

/-- Membership of `a ⊕ n·b` in the image `φ(N_F)` of the field's nullset. -/
def InPhiNull {F : Type*} [Field F] (v : AbsValToT F) (a : ℝ) (n : ℕ) (b : ℝ) : Prop :=
  ∃ (x : F) (y : Fin n → F),
    x ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ v.φ x = a ∧ (∀ i, v.φ (y i) = b) ∧ x + ∑ i, y i = 0

/-- Wave II `{1,2}`-Absorption predicate on `φ(N_F)`. -/
def IsAbs12 {F : Type*} [Field F] (v : AbsValToT F) : Prop :=
  ∀ (a b : ℝ) (n : ℕ), 1 ≤ n → InPhiNull v a n b → InPhiNull v a 1 b ∨ InPhiNull v a 2 b

/-- Classical Ostrowski lemma: boundedness `∀ m : ℕ, v.φ (m : F) ≤ 1` implies ultrametricity. -/
theorem isUltrametric_of_nat_le_one {F : Type*} [Field F] (v : AbsValToT F)
    (hnat : ∀ m : ℕ, v.φ (m : F) ≤ 1) : IsUltrametric v := by
  intro x y
  set M := max (v.φ x) (v.φ y)
  have hM0 : 0 ≤ M := le_trans (v.nonneg x) (le_max_left _ _)
  by_contra hlt
  push Not at hlt
  have hpow : ∀ n : ℕ, v.φ (x + y) ^ n ≤ ((n : ℝ) + 1) * M ^ n := by
    intro n
    have hbin : (x + y) ^ n = ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℕ) : F) * (x ^ k * y ^ (n - k)) := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      ring
    calc v.φ (x + y) ^ n
        = v.φ ((x + y) ^ n) := (v.map_pow (x + y) n).symm
      _ ≤ ∑ k ∈ Finset.range (n + 1), v.φ (((n.choose k : ℕ) : F) * (x ^ k * y ^ (n - k))) := by
          rw [hbin]; exact v.map_finset_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range (n + 1), M ^ n := by
          apply Finset.sum_le_sum
          intro k hk
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [v.map_mul, v.map_mul, v.map_pow, v.map_pow]
          have h1 : v.φ ((n.choose k : ℕ) : F) ≤ 1 := hnat (n.choose k)
          have hxM : v.φ x ^ k ≤ M ^ k := pow_le_pow_left₀ (v.nonneg x) (le_max_left _ _) k
          have hyM : v.φ y ^ (n - k) ≤ M ^ (n - k) :=
            pow_le_pow_left₀ (v.nonneg y) (le_max_right _ _) (n - k)
          have hprod : v.φ x ^ k * v.φ y ^ (n - k) ≤ M ^ n := by
            calc v.φ x ^ k * v.φ y ^ (n - k)
                ≤ M ^ k * M ^ (n - k) := mul_le_mul hxM hyM (pow_nonneg (v.nonneg y) _) (pow_nonneg hM0 _)
              _ = M ^ (k + (n - k)) := (pow_add M k (n - k)).symm
              _ = M ^ n := by rw [Nat.add_sub_cancel' hk_le]
          calc v.φ ((n.choose k : ℕ) : F) * (v.φ x ^ k * v.φ y ^ (n - k))
              ≤ 1 * (v.φ x ^ k * v.φ y ^ (n - k)) :=
                mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (v.nonneg x) _) (pow_nonneg (v.nonneg y) _))
            _ = v.φ x ^ k * v.φ y ^ (n - k) := one_mul _
            _ ≤ M ^ n := hprod
      _ = ((n : ℝ) + 1) * M ^ n := by simp [Nat.cast_add]
  by_cases hMzero : M = 0
  · have h1 := hpow 1
    rw [hMzero] at h1
    simp at h1
    linarith
  · have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMzero)
    set r := v.φ (x + y) / M
    have hr1 : 1 < r := (one_lt_div hMp).mpr hlt
    have hr_le : ∀ n : ℕ, r ^ n ≤ (n : ℝ) + 1 := by
      intro n
      have hdiv := div_le_div_of_nonneg_right (hpow n) (pow_nonneg hM0 n)
      rw [← div_pow] at hdiv
      have hMn : M ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hMp)
      rwa [mul_div_cancel_right₀ _ hMn] at hdiv
    set ε := r - 1
    have hε : 0 < ε := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (ε * ε))
    set n := N + 2
    have hbin2 : 1 + (n : ℝ) * ε + ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ε * ε) ≤ (1 + ε) ^ n := by
      have hstep : ∀ k : ℕ, 1 + (k : ℝ) * ε + ((k : ℝ) * ((k : ℝ) - 1) / 2) * (ε * ε) ≤ (1 + ε) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          have h1 : (1 + (m : ℝ) * ε + ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε)) * (1 + ε) ≤
              (1 + ε) ^ m * (1 + ε) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
          have hdiff :
              (1 + (m : ℝ) * ε + ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε)) * (1 + ε) -
              (1 + ((m + 1 : ℕ) : ℝ) * ε + (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * (ε * ε)) =
              ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε * ε) := by
            push_cast; ring
          have hnn : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * (ε * ε * ε) := by
            rcases m with _ | m'
            · simp
            · have hm1 : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
              have : 0 ≤ (((m' + 1 : ℕ) : ℝ) * (((m' + 1 : ℕ) : ℝ) - 1) / 2) := by
                push_cast; nlinarith
              exact mul_nonneg this (mul_nonneg (mul_nonneg (le_of_lt hε) (le_of_lt hε)) (le_of_lt hε))
          linarith
      exact hstep n
    have hrn : r ^ n = (1 + ε) ^ n := by congr 1; ring
    have hle := hr_le n
    rw [hrn] at hle
    have hn_ge : (4 : ℝ) / (ε * ε) < (n : ℝ) - 1 := by
      have : (n : ℝ) - 1 = (N : ℝ) + 1 := by simp [n]; ring
      linarith
    have hquad : 2 * (n : ℝ) < ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ε * ε) := by
      have hε2 : 0 < ε * ε := mul_pos hε hε
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have h4 : 4 < ((n : ℝ) - 1) * (ε * ε) := (div_lt_iff₀ hε2).mp hn_ge
      nlinarith
    have hneps : 0 ≤ (n : ℝ) * ε := by positivity
    linarith

/-- Ultrametric isosceles principle: if `v.φ x < v.φ y` and `v` is ultrametric, then
    `v.φ (x + y) = v.φ y`. -/
theorem IsUltrametric.add_eq_right {F : Type*} [Field F] {v : AbsValToT F}
    (hu : IsUltrametric v) {x y : F} (hlt : v.φ x < v.φ y) : v.φ (x + y) = v.φ y := by
  apply le_antisymm
  · exact le_trans (hu x y) (max_le (le_of_lt hlt) le_rfl)
  · have hy : y = (x + y) + (-x) := by ring
    have h := hu (x + y) (-x)
    rw [← hy, v.map_neg] at h
    rcases le_max_iff.mp h with h1 | h2
    · exact h1
    · linarith

/-- **Wave II `{1,2}`-Absorption Ostrowski Theorem (Target L1):**
    For ANY field `F` and multiplicative triangle-inequality map `v : AbsValToT F`, `v` is
    ultrametric iff `v(N_F)` satisfies `{1,2}`-absorption. -/
theorem isUltrametric_iff_abs12 {F : Type*} [Field F] (v : AbsValToT F) :
    IsUltrametric v ↔ IsAbs12 v := by
  constructor
  · intro hu a b n hn ⟨x, y, hx0, hy0, hxa, hyb, hsum⟩
    have hsum_le : v.φ (∑ i : Fin n, y i) ≤ b := by
      have hrec : ∀ (s : Finset (Fin n)), s.Nonempty → v.φ (∑ i ∈ s, y i) ≤ b := by
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton i => simpa using le_of_eq (hyb i)
        | cons i t hit hne ih =>
          rw [Finset.sum_cons]
          exact le_trans (hu _ _) (max_le (le_of_eq (hyb i)) ih)
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact hrec Finset.univ hne
    have hab : a ≤ b := by
      have hx_eq : x = -(∑ i : Fin n, y i) := eq_neg_of_add_eq_zero_left hsum
      rw [← hxa, hx_eq, v.map_neg]
      exact hsum_le
    rcases eq_or_lt_of_le hab with rfl | hlt
    · left
      refine ⟨x, fun _ => -x, hx0, fun _ => neg_ne_zero.mpr hx0, hxa, ?_, ?_⟩
      · intro _; rw [v.map_neg, hxa]
      · simp
    · right
      let i0 : Fin n := ⟨0, by omega⟩
      let y0 : F := y i0
      have hxy_lt : v.φ x < v.φ y0 := by rwa [hxa, hyb i0]
      have hxy_val : v.φ (x + y0) = b := by
        rw [hu.add_eq_right hxy_lt, hyb i0]
      have hxy_ne : x + y0 ≠ 0 := by
        intro h0
        have hbpos : 0 < b := by rw [← hyb i0]; exact v.pos_of_ne_zero y0 (hy0 i0)
        rw [h0, v.map_zero] at hxy_val
        linarith
      let pair : Fin 2 → F := fun i => if i = 0 then y0 else -(x + y0)
      refine ⟨x, pair, hx0, ?_, hxa, ?_, ?_⟩
      · intro i; fin_cases i
        · exact hy0 i0
        · exact neg_ne_zero.mpr hxy_ne
      · intro i; fin_cases i
        · exact hyb i0
        · show v.φ (-(x + y0)) = b
          rw [v.map_neg, hxy_val]
      · rw [Fin.sum_univ_two]
        show x + (y0 + -(x + y0)) = 0
        ring
  · intro habs
    apply isUltrametric_of_nat_le_one v
    intro m
    by_contra hgt
    push Not at hgt
    have hm_pos : 0 < m := by
      rcases m with _ | m'
      · simp [v.map_zero] at hgt
        linarith
      · exact Nat.succ_pos m'
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (v.φ (m : F))⁻¹ < 1 by exact inv_lt_one_of_one_lt₀ hgt)
    have hmr_gt2 : 2 < v.φ (m : F) ^ r := by
      have hpos : 0 < v.φ (m : F) ^ r := pow_pos (by linarith) r
      rw [inv_pow] at hr
      have h2 : 2 * ((v.φ (m : F) ^ r)⁻¹ * v.φ (m : F) ^ r) < 1 * v.φ (m : F) ^ r := by nlinarith
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h2
      linarith
    set N := m ^ r
    have hN_pos : 1 ≤ N := Nat.one_le_pow r m hm_pos
    have hN_val : v.φ (N : F) = v.φ (m : F) ^ r := by
      rw [show (N : F) = (m : F) ^ r by simp [N], v.map_pow]
    have hN_ne : (N : F) ≠ 0 := by
      intro h0
      rw [h0, v.map_zero] at hN_val
      linarith
    have hnull : InPhiNull v (v.φ (N : F)) N 1 := by
      refine ⟨-(N : F), fun _ => 1, neg_ne_zero.mpr hN_ne, fun _ => one_ne_zero,
        v.map_neg _, fun _ => v.map_one, ?_⟩
      simp [N]
    rcases habs (v.φ (N : F)) 1 N hN_pos hnull with
      ⟨x, y, _, _, hxa, hy1, hsum⟩ | ⟨x, y, _, _, hxa, hy1, hsum⟩
    · have hsum1 : x + y 0 = 0 := by rwa [Fin.sum_univ_one] at hsum
      have hx : x = -(y 0) := eq_neg_of_add_eq_zero_left hsum1
      have hle : v.φ (N : F) ≤ 1 := by
        rw [← hxa, hx, v.map_neg, hy1 0]
      linarith
    · have hsum2 : x + (y 0 + y 1) = 0 := by rwa [Fin.sum_univ_two] at hsum
      have hx : x = -(y 0 + y 1) := eq_neg_of_add_eq_zero_left hsum2
      have hle : v.φ (N : F) ≤ 2 := by
        rw [← hxa, hx, v.map_neg]
        calc v.φ (y 0 + y 1) ≤ v.φ (y 0) + v.φ (y 1) := v.map_add_le _ _
          _ = 1 + 1 := by rw [hy1 0, hy1 1]
          _ = 2 := by norm_num
      linarith

/-- **Characteristic-`p` Rigidity Corollary:** Every multiplicative morphism `F → 𝒯` on a field of
    positive characteristic `p` is automatically ultrametric (hence satisfies `ABS12`). -/
theorem charP_implies_isUltrametric {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (v : AbsValToT F) : IsUltrametric v := by
  apply isUltrametric_of_nat_le_one v
  intro m
  by_cases hm : (m : F) = 0
  · rw [hm, v.map_zero]; norm_num
  · have hpow_eq : (m : F) ^ p = (m : F) := by
      have hz : ((m : ZMod p) ^ p : ZMod p) = (m : ZMod p) := ZMod.pow_card (m : ZMod p)
      have hcast := congrArg (ZMod.castHom (dvd_refl p) F) hz
      simpa only [map_pow, map_natCast] using hcast
    have hvp : v.φ (m : F) ^ p = v.φ (m : F) := by
      rw [← v.map_pow, hpow_eq]
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    by_contra hgt
    push Not at hgt
    have hlt : v.φ (m : F) < v.φ (m : F) ^ p := by
      calc v.φ (m : F) = v.φ (m : F) ^ 1 := (pow_one _).symm
        _ < v.φ (m : F) ^ p := pow_lt_pow_right₀ hgt (by omega)
    linarith

/-- Trivial absolute value on `ZMod 2`. -/
def zmod2AbsVal : AbsValToT (ZMod 2) where
  φ x := if x = 0 then 0 else 1
  map_zero := by simp
  pos_of_ne_zero := by intro x hx; simp [hx]
  map_mul := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  map_add_le := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    split_ifs <;> norm_num

/-- **Explicit `p = 2` Counterexample to Bare 2-Absorption:**
    Over `ZMod 2`, `InPhiNull zmod2AbsVal 1 1 1` holds (`1 + 1 = 0`), yet `¬ InPhiNull zmod2AbsVal 1 2 1`
    (`1 + 1 + 1 = 1 ≠ 0`), proving why `{1,2}`-absorption cannot be strengthened to bare 2-absorption. -/
theorem zmod2_bare_abs2_counterexample :
    InPhiNull zmod2AbsVal 1 1 1 ∧ ¬ InPhiNull zmod2AbsVal 1 2 1 := by
  constructor
  · refine ⟨1, fun _ => 1, one_ne_zero, fun _ => one_ne_zero, by simp [zmod2AbsVal],
      fun _ => by simp [zmod2AbsVal], ?_⟩
    rw [Fin.sum_univ_one]
    decide
  · rintro ⟨x, y, hx0, hy0, _, _, hsum⟩
    have h1 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hx1 : x = 1 := h1 x hx0
    have hy01 : y 0 = 1 := h1 (y 0) (hy0 0)
    have hy11 : y 1 = 1 := h1 (y 1) (hy0 1)
    rw [Fin.sum_univ_two, hx1, hy01, hy11] at hsum
    exact absurd hsum (by decide)

end Abs12Ostrowski

/-! ## Section 4 · Repaired Symmetric Balance Monoids `Bal` (Target L3, Vetoes V2 & V4) -/

section RepairedBal

/-- **Repaired Symmetric Balance Monoid (`OMEGA-005-BAL`, with Adversarial Veto V2 `⊥`-invariance
    and reducedness):** Drops BOTH multiplicative group invertibility (vs. Baker–Bowler tracts) AND
    transitivity of `bowtie` (vs. Lorscheid blueprints), while preserving symmetry, enforcing
    `⊥`-invariance (`b2_bot_inv`), and requiring reducedness (`b2_reduced`: only `⊥` balances `0`). -/
structure BalanceMonoid where
  M : Type
  [cm : CommMonoid M]
  bot : M
  bot_mul : ∀ m : M, bot * m = bot
  bowtie : Multiset M → Multiset M → Prop
  b1_refl : ∀ L, bowtie L L
  b1_symm : ∀ L R, bowtie L R → bowtie R L
  b2_bot : bowtie {bot} 0
  b2_nondeg : ¬ bowtie {1} 0
  b2_reduced : ∀ x : M, bowtie {x} 0 → x = bot
  b2_bot_inv : ∀ L R, bowtie (bot ::ₘ L) R ↔ bowtie L R
  b3_super : ∀ L₁ R₁ L₂ R₂, bowtie L₁ R₁ → bowtie L₂ R₂ → bowtie (L₁ + L₂) (R₁ + R₂)
  b4_scale : ∀ (m : M) L R, bowtie L R → bowtie (L.map (m * ·)) (R.map (m * ·))

attribute [instance] BalanceMonoid.cm

/-- Morphism in `Bal`: monoid homomorphism preserving `bot` and `bowtie`. -/
structure BalHom (A B : BalanceMonoid) where
  toFun : A.M → B.M
  map_one : toFun 1 = 1
  map_bot : toFun A.bot = B.bot
  map_mul : ∀ x y, toFun (x * y) = toFun x * toFun y
  map_bowtie : ∀ L R, A.bowtie L R → B.bowtie (L.map toFun) (R.map toFun)

/-- Kernel-free (strict) morphism in `Bal`: reflects `bot` (preserves strict inequalities `u ≠ ⊥`). -/
def BalHom.KernelFree {A B : BalanceMonoid} (f : BalHom A B) : Prop :=
  ∀ x : A.M, f.toFun x = B.bot → x = A.bot

/-- Composition of `BalHom` morphisms. -/
def BalHom.comp {A B C : BalanceMonoid} (g : BalHom B C) (f : BalHom A B) : BalHom A C where
  toFun := g.toFun ∘ f.toFun
  map_one := by simp [f.map_one, g.map_one]
  map_bot := by simp [f.map_bot, g.map_bot]
  map_mul := by intro x y; simp [f.map_mul, g.map_mul]
  map_bowtie := by
    intro L R h
    simpa [Multiset.map_map] using g.map_bowtie _ _ (f.map_bowtie L R h)

/-- **Abstract `BalHom` / `KernelFree` Transfer Lemma (Categorical Core of Captain 3 Prop. 2.1):**
    Any (kernel-free) realization `f : BalHom X S` composes with any (kernel-free) base-change
    morphism `g : BalHom S T` to yield a (kernel-free) realization `h : BalHom X T`. (Concrete
    target embeddings from `ℚ_{≥0}` or `ℤ` into char-0 fields/tracts/cones are external to this
    abstract compositionality lemma.) -/
theorem noSingleTarget_tier2_nogo {X S T : BalanceMonoid}
    (f : BalHom X S) (g : BalHom S T)
    (hf : f.KernelFree) (hg : g.KernelFree) :
    ∃ h : BalHom X T, h.KernelFree :=
  ⟨g.comp f, fun x hx => hf x (hg (f.toFun x) hx)⟩

/-- Scoped `CommMonoid Bool` under `&&` (`1 = true`, `⊥ = false`) to avoid global typeclass pollution. -/
local instance boolAndCommMonoid : CommMonoid Bool where
  mul := and
  one := true
  mul_assoc := Bool.and_assoc
  one_mul := Bool.true_and
  mul_one := Bool.and_true
  mul_comm := Bool.and_comm

/-- Non-negative Sign restriction `𝕊_+ = {0, +1}` inside `Bal`. -/
def signPlusBal : BalanceMonoid where
  M := Bool
  bot := false
  bot_mul := Bool.false_and
  bowtie L R := (L.count true = 0 ∧ R.count true = 0) ∨ (0 < L.count true ∧ 0 < R.count true)
  b1_refl := fun L => by
    by_cases h : L.count true = 0
    · exact Or.inl ⟨h, h⟩
    · exact Or.inr ⟨Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero h⟩
  b1_symm := fun L R h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1⟩]
  b2_bot := Or.inl ⟨by decide, by decide⟩
  b2_nondeg := by decide
  b2_reduced := fun x h => by cases x <;> [rfl; exact absurd h (by decide)]
  b2_bot_inv := fun L R => by simp
  b3_super := fun L₁ R₁ L₂ R₂ h1 h2 => by
    simp only [Multiset.count_add]
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega
  b4_scale := fun m L R h => by
    cases m
    · left
      have hz : ∀ S : Multiset Bool, (S.map (false * ·)).count true = 0 := by
        intro S; induction S using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          have : false * x = false := Bool.false_and x
          simp [this, ih]
      exact ⟨hz L, hz R⟩
    · have hid : (fun x : Bool => true * x) = id := by funext x; exact Bool.true_and x
      simpa [hid] using h

/-- Boolean semiring `𝔹 = ({false, true}, ∨, ∧)` inside `Bal`. -/
def boolBal : BalanceMonoid where
  M := Bool
  bot := false
  bot_mul := Bool.false_and
  bowtie L R := (true ∈ L ↔ true ∈ R)
  b1_refl := fun _ => Iff.rfl
  b1_symm := fun _ _ h => h.symm
  b2_bot := by simp
  b2_nondeg := by simp
  b2_reduced := fun x h => by cases x <;> [rfl; simp at h]
  b2_bot_inv := fun L R => by simp
  b3_super := fun L₁ R₁ L₂ R₂ h1 h2 => by simp [h1, h2]
  b4_scale := fun m L R h => by
    cases m
    · have : ∀ S : Multiset Bool, true ∉ S.map (false * ·) := by
        intro S hmem; rcases Multiset.mem_map.mp hmem with ⟨x, _, hx⟩
        have : false * x = false := Bool.false_and x
        rw [this] at hx; exact Bool.noConfusion hx
      simp [this L, this R]
    · have hid : (fun x : Bool => true * x) = id := by funext x; exact Bool.true_and x
      simpa [hid] using h

/-- **Sign-Positive Boolean Collapse (`𝕊_+ ≅ 𝔹`, Captain 3 Prop. 2.3):**
    The identity map on `Bool` induces an exact `Bal`-isomorphism between `signPlusBal` and `boolBal`. -/
theorem signPlus_iso_bool :
    ∃ (f : BalHom signPlusBal boolBal) (g : BalHom boolBal signPlusBal),
      (∀ x, g.toFun (f.toFun x) = x) ∧ (∀ y, f.toFun (g.toFun y) = y) := by
  have hiff : ∀ L R : Multiset Bool, signPlusBal.bowtie L R ↔ boolBal.bowtie L R := by
    intro L R
    simp only [signPlusBal, boolBal, Multiset.count_pos, Multiset.count_eq_zero]
    by_cases hL : true ∈ L <;> by_cases hR : true ∈ R <;> simp [hL, hR]
  have hmap : ∀ S : Multiset Bool, Multiset.map id S = S := Multiset.map_id
  refine ⟨
    { toFun := id, map_one := rfl, map_bot := rfl, map_mul := fun _ _ => rfl,
      map_bowtie := fun L R h => by
        dsimp only [signPlusBal, boolBal] at h ⊢
        rw [hmap L, hmap R]
        exact (hiff L R).mp h },
    { toFun := id, map_one := rfl, map_bot := rfl, map_mul := fun _ _ => rfl,
      map_bowtie := fun L R h => by
        dsimp only [signPlusBal, boolBal] at h ⊢
        rw [hmap L, hmap R]
        exact (hiff L R).mpr h },
    fun _ => rfl, fun _ => rfl⟩

/-- Carrier `P3Elem = Option (ZMod 3)` for asymmetric cyclic 3rd-roots phase `P_3 ⊂ ℙ`:
    `none` is `⊥ = 0`, `some k` is `ω^k`. -/
abbrev P3Elem := Option (ZMod 3)

def p3Mul : P3Elem → P3Elem → P3Elem
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

local instance p3ElemCommMonoid : CommMonoid P3Elem where
  mul := p3Mul
  one := some 0
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> first | rfl | (show some _ = some _; congr 1; ring)
  one_mul a := by cases a <;> first | rfl | (show some _ = some _; congr 1; ring)
  mul_one a := by cases a <;> first | rfl | (show some _ = some _; congr 1; ring)
  mul_comm a b := by cases a <;> cases b <;> first | rfl | (show some _ = some _; congr 1; ring)

/-- Nonzero support predicate on `Multiset P3Elem`: `full` iff all three phases `0, 1, 2` appear. -/
def p3Full (L : Multiset P3Elem) : Prop :=
  some (0 : ZMod 3) ∈ L ∧ some (1 : ZMod 3) ∈ L ∧ some (2 : ZMod 3) ∈ L

def p3SameSupp (L R : Multiset P3Elem) : Prop :=
  ∀ z : ZMod 3, some z ∈ L ↔ some z ∈ R

def p3Bowtie (L R : Multiset P3Elem) : Prop :=
  p3SameSupp L R ∨ p3Full L ∨ p3Full R

/-- Wave II's exact `P_3 ⊂ ℙ` embedding as a repaired `BalanceMonoid` (including `⊥`-invariance). -/
def p3Bal : BalanceMonoid where
  M := P3Elem
  bot := none
  bot_mul := fun m => by cases m <;> rfl
  bowtie := p3Bowtie
  b1_refl := fun _ => Or.inl (fun _ => Iff.rfl)
  b1_symm := fun L R h => by
    rcases h with hs | hL | hR
    · exact Or.inl (fun z => (hs z).symm)
    · exact Or.inr (Or.inr hL)
    · exact Or.inr (Or.inl hR)
  b2_bot := Or.inl (fun z => by simp)
  b2_nondeg := by
    rintro (hs | hL | hR)
    · have h0 : some (0 : ZMod 3) ∈ ({some (0 : ZMod 3)} : Multiset P3Elem) := by simp
      have := (hs 0).mp h0
      simp at this
    · have h1 : some (1 : ZMod 3) ∈ ({some (0 : ZMod 3)} : Multiset P3Elem) := hL.2.1
      simp at h1
    · exact absurd hR.1 (by simp)
  b2_reduced := fun x h => by
    cases x with
    | none => rfl
    | some z =>
      rcases h with hs | hL | hR
      · have := (hs z).mp (by simp); simp at this
      · have hz3 : z = 0 ∨ z = 1 ∨ z = 2 := (show ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 by decide) z
        rcases hz3 with rfl | rfl | rfl
        · have h1 := hL.2.1; simp at h1
        · have h0 := hL.1; simp at h0
        · have h0 := hL.1; simp at h0; exact absurd h0 (by decide)
      · exact absurd hR.1 (by simp)
  b2_bot_inv := fun L R => by
    have hs : p3SameSupp (none ::ₘ L) R ↔ p3SameSupp L R := by
      simp [p3SameSupp]
    have hf : p3Full (none ::ₘ L) ↔ p3Full L := by
      simp [p3Full]
    simp [p3Bowtie, hs, hf]
  b3_super := fun L₁ R₁ L₂ R₂ h1 h2 => by
    rcases h1 with hs1 | hL1 | hR1
    · rcases h2 with hs2 | hL2 | hR2
      · exact Or.inl (fun z => by simp [hs1 z, hs2 z])
      · exact Or.inr (Or.inl ⟨Multiset.mem_add.mpr (Or.inr hL2.1),
          Multiset.mem_add.mpr (Or.inr hL2.2.1), Multiset.mem_add.mpr (Or.inr hL2.2.2)⟩)
      · exact Or.inr (Or.inr ⟨Multiset.mem_add.mpr (Or.inr hR2.1),
          Multiset.mem_add.mpr (Or.inr hR2.2.1), Multiset.mem_add.mpr (Or.inr hR2.2.2)⟩)
    · exact Or.inr (Or.inl ⟨Multiset.mem_add.mpr (Or.inl hL1.1),
        Multiset.mem_add.mpr (Or.inl hL1.2.1), Multiset.mem_add.mpr (Or.inl hL1.2.2)⟩)
    · exact Or.inr (Or.inr ⟨Multiset.mem_add.mpr (Or.inl hR1.1),
        Multiset.mem_add.mpr (Or.inl hR1.2.1), Multiset.mem_add.mpr (Or.inl hR1.2.2)⟩)
  b4_scale := fun m L R h => by
    cases m with
    | none =>
      left; intro z
      have hnone : ∀ S : Multiset P3Elem, some z ∉ S.map ((none : P3Elem) * ·) := by
        intro S hm; rcases Multiset.mem_map.mp hm with ⟨x, _, hx⟩
        have h0 : (none : P3Elem) * x = none := by cases x <;> rfl
        rw [h0] at hx; cases hx
      exact ⟨fun h1 => False.elim (hnone L h1), fun h2 => False.elim (hnone R h2)⟩
    | some a =>
      have hmem : ∀ (S : Multiset P3Elem) (z : ZMod 3),
          some z ∈ S.map ((some a : P3Elem) * ·) ↔ some (z - a) ∈ S := by
        intro S z
        constructor
        · intro hm
          rcases Multiset.mem_map.mp hm with ⟨x, hx, hmx⟩
          cases x with
          | none =>
            have h0 : (some a : P3Elem) * none = none := rfl
            rw [h0] at hmx; cases hmx
          | some b =>
            have h0 : (some a : P3Elem) * some b = some (a + b) := rfl
            rw [h0] at hmx
            have hzb : a + b = z := Option.some.inj hmx
            have hb : b = z - a := eq_sub_of_add_eq' hzb
            rwa [← hb]
        · intro hx
          refine Multiset.mem_map.mpr ⟨some (z - a), hx, ?_⟩
          show p3Mul (some a) (some (z - a)) = some z
          simp [p3Mul]
      have hfull_map : ∀ S : Multiset P3Elem, p3Full S → p3Full (S.map ((some a : P3Elem) * ·)) := by
        intro S hS
        have hz3 : a = 0 ∨ a = 1 ∨ a = 2 := (show ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) a
        refine ⟨(hmem S 0).mpr ?_, (hmem S 1).mpr ?_, (hmem S 2).mpr ?_⟩
        · rcases hz3 with rfl | rfl | rfl
          · rw [show (0 : ZMod 3) - 0 = 0 by decide]; exact hS.1
          · rw [show (0 : ZMod 3) - 1 = 2 by decide]; exact hS.2.2
          · rw [show (0 : ZMod 3) - 2 = 1 by decide]; exact hS.2.1
        · rcases hz3 with rfl | rfl | rfl
          · rw [show (1 : ZMod 3) - 0 = 1 by decide]; exact hS.2.1
          · rw [show (1 : ZMod 3) - 1 = 0 by decide]; exact hS.1
          · rw [show (1 : ZMod 3) - 2 = 2 by decide]; exact hS.2.2
        · rcases hz3 with rfl | rfl | rfl
          · rw [show (2 : ZMod 3) - 0 = 2 by decide]; exact hS.2.2
          · rw [show (2 : ZMod 3) - 1 = 1 by decide]; exact hS.2.1
          · rw [show (2 : ZMod 3) - 2 = 0 by decide]; exact hS.1
      rcases h with hs | hL | hR
      · exact Or.inl (fun z => by rw [hmem L z, hmem R z]; exact hs (z - a))
      · exact Or.inr (Or.inl (hfull_map L hL))
      · exact Or.inr (Or.inr (hfull_map R hR))

/-- **`P_3 ⊂ ℙ` Witness:** `p3Bal` is non-transitive and admits NO additive negation element `ε`
    (`{1, ε} ⋈ ∅` fails for all `ε ≠ ⊥`). -/
theorem p3_valid_nontransitive_no_negation :
    p3Bowtie {some 0} {some 0, some 1, some 2} ∧
    p3Bowtie {some 0, some 1, some 2} {some 1} ∧
    ¬ p3Bowtie {some 0} {some 1} ∧
    ∀ ε : P3Elem, ε ≠ none → ¬ p3Bowtie {some 0, ε} 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Or.inr (Or.inr ⟨by simp, by simp, by simp⟩)
  · exact Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)
  · rintro (hs | hL | hR)
    · have h0 := (hs 0).mp (by simp)
      simp at h0
    · have h1 := hL.2.1; simp at h1
    · have h0 := hR.1; simp at h0
  · intro ε hne h
    cases ε with
    | none => exact hne rfl
    | some z =>
      rcases h with hs | hL | hR
      · have h0 := (hs 0).mp (by simp); simp at h0
      · fin_cases z
        · have h1 := hL.2.1; simp at h1; exact absurd h1 (by decide)
        · have h2 := hL.2.2; simp at h2; exact absurd h2 (by decide)
        · have h1 := hL.2.1; simp at h1; exact absurd h1 (by decide)
      · exact absurd hR.1 (by simp)

/-- **Adversarial Veto V4 Sharpness Witness:** Over `ZMod 2`, the strict-inequality open `Q_tri3`
    system (`3a = 1 + u`, `2 = 3a + v`, `u ≠ 0`, `v ≠ 0`) has NO solution at `k = 1`, whereas over
    `ℚ` it is satisfied by `(a, u, v) = (1/2, 1/2, 1/2)` — certifying why Prop. 2.1 requires char-0 /
    kernel-free targets on strict-inequality systems. -/
theorem v4_f2_refutes_open_qtri3_k1 :
    ¬ ∃ a u v : ZMod 2, u ≠ 0 ∧ v ≠ 0 ∧ 3 * a = 1 + u ∧ (2 : ZMod 2) = 3 * a + v := by
  decide

theorem v4_rat_satisfies_open_qtri3_k1 :
    ∃ a u v : ℚ, u ≠ 0 ∧ v ≠ 0 ∧ 3 * a = 1 + u ∧ (2 : ℚ) = 3 * a + v :=
  ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

end RepairedBal

end Emergence.OmegaBalanceBridge
