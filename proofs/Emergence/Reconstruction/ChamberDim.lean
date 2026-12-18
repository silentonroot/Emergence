module

public import Emergence.Reconstruction.ChamberKernel
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # T2 corollaries without `finrank` (Phase 2, Q1′)

This checkout builds only part of Mathlib (no `Submodule` or `finrank`). So the dimension
statements take an explicit form: a linear bijection from `ℝ^H` onto the kernel.

A *parameter* is legs `σ` and an edge table `μ` that is symmetric with zero diagonal
(`InP μ`). The kernel is `Ker s σ μ := InP μ ∧ ∀ X, phi s σ μ X = 0`.

* No dominant leg, `H = Hv s` (heavy pairs `i < j`):
  - `sigL`, `muL`: linear maps `(H → ℝ) →ₗ ...`;
  - `param_mem`: they land in the kernel;
  - `param_surj`: every kernel element is `(sigL c, muL c)` for `c = coords μ`;
  - `param_inj`: `coords (muL c) = c`.
  Together: the kernel is linearly isomorphic to `ℝ^H`, so its dimension is `#Hv s`.
* `muL_eq_sum`, `sigL_eq_sum`: `(sigL c, muL c) = Σ_p c p • d_p` with `d_p` the transfer
  directions of `transfer_mem`. With `param_inj` and `param_surj`, the `d_p` are linearly
  independent and span the kernel.
* Dominant leg `k`: `paramD_mem`, `paramD_surj`, `paramD_inj` give the same with `ℝ^n`.
* `card_heavy_le`: `#Hv s ≤ max (n - 1) 3`.
* `singleton_needed`, `pair_needed`: no singleton or light-pair equation is implied by the
  others, so the family of `kernel_of_family` is minimal under inclusion.

All statements are local to one chamber. -/

@[expose] public section

namespace Emergence.Reconstruction.ChamberDim
open Finset Emergence.Reconstruction.PairLight Emergence.Reconstruction.ChamberKernel

variable {n : ℕ}

/-- Symmetric edge table with zero diagonal. -/
def InP (μ : Fin n → Fin n → ℝ) : Prop := (∀ i j, μ i j = μ j i) ∧ ∀ i, μ i i = 0

/-- Kernel of the chamber map on parameters. -/
def Ker (s σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) : Prop := InP μ ∧ ∀ X, phi s σ μ X = 0

/-- Heavy pairs, as ordered pairs `i < j`. -/
noncomputable def Hv (s : Fin n → ℝ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 < p.2 ∧ ∑ k, s k < 2 * (s p.1 + s p.2)

lemma mem_Hv {s : Fin n → ℝ} {p : Fin n × Fin n} :
    p ∈ Hv s ↔ p.1 < p.2 ∧ ∑ k, s k < 2 * (s p.1 + s p.2) := by
  simp [Hv]

/-- Transfer direction of a pair: legs part and edge part (as in `transfer_mem`). -/
def tsig (p : Fin n × Fin n) : Fin n → ℝ :=
  fun i => -((if i = p.1 then 1 else 0) + (if i = p.2 then 1 else 0))

def tmu (p : Fin n × Fin n) : Fin n → Fin n → ℝ :=
  fun i j => (if i = p.1 ∧ j = p.2 then 1 else 0) + (if i = p.2 ∧ j = p.1 then 1 else 0)

/-! ## No dominant leg -/

section NoDominant

variable (s : Fin n → ℝ)

/-- Edge table from heavy-pair coordinates. -/
noncomputable def muOf (c : {p // p ∈ Hv s} → ℝ) : Fin n → Fin n → ℝ := fun i j =>
  if h : (i, j) ∈ Hv s then c ⟨_, h⟩ else if h' : (j, i) ∈ Hv s then c ⟨_, h'⟩ else 0

/-- `muOf` as a linear map. -/
noncomputable def muL : ({p // p ∈ Hv s} → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun := muOf s
  map_add' a b := by
    funext i j; simp only [muOf, Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    funext i j; simp only [muOf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Legs from heavy-pair coordinates. -/
noncomputable def sigL : ({p // p ∈ Hv s} → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun c := fun i => -(∑ j, muOf s c i j)
  map_add' a b := by
    funext i
    simp only [Pi.add_apply]
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro j _
    exact congrFun (congrFun ((muL s).map_add a b) i) j
  map_smul' c a := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
    congr 1; apply Finset.sum_congr rfl; intro j _
    exact congrFun (congrFun ((muL s).map_smul c a) i) j

/-- Coordinates of an edge table on heavy pairs. -/
def coords (μ : Fin n → Fin n → ℝ) : {p // p ∈ Hv s} → ℝ := fun p => μ p.1.1 p.1.2

lemma muOf_symm (c : {p // p ∈ Hv s} → ℝ) (i j : Fin n) : muOf s c i j = muOf s c j i := by
  unfold muOf
  by_cases h1 : (i, j) ∈ Hv s <;> by_cases h2 : (j, i) ∈ Hv s
  · exact absurd ((mem_Hv.mp h1).1.trans (mem_Hv.mp h2).1) (lt_irrefl _)
  all_goals simp [h1, h2]

lemma muOf_diag (c : {p // p ∈ Hv s} → ℝ) (i : Fin n) : muOf s c i i = 0 := by
  have : (i, i) ∉ Hv s := fun h => lt_irrefl _ (mem_Hv.mp h).1
  simp [muOf, this]

/-- The parametrization lands in the kernel. -/
theorem param_mem (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (c : {p // p ∈ Hv s} → ℝ) : Ker s (sigL s c) (muL s c) := by
  refine ⟨⟨muOf_symm s c, muOf_diag s c⟩, fun X => ?_⟩
  apply suff s hs hstrict _ _ (muOf_symm s c)
  · intro a b _ hlt
    have ha : (a, b) ∉ Hv s := fun h => by have := (mem_Hv.mp h).2; simp at this; linarith
    have hb : (b, a) ∉ Hv s := fun h => by have := (mem_Hv.mp h).2; simp at this; linarith
    simp [muOf, ha, hb]
  · intro i; simp [sigL, muOf_diag]

/-- Coordinates recover the parameter. -/
theorem param_inj (c : {p // p ∈ Hv s} → ℝ) : coords s (muL s c) = c := by
  funext p; simp [coords, muL, muOf, p.2]

/-- Every kernel element is parametrized by its heavy-pair coordinates. -/
theorem param_surj (hs : ∀ i, 0 ≤ s i)
    (hstrict : ∀ X : Finset (Fin n), 2 * ∑ i ∈ X, s i ≠ ∑ k, s k)
    (hdom : ∀ i, 2 * s i < ∑ k, s k)
    {σ : Fin n → ℝ} {μ : Fin n → Fin n → ℝ} (hv : Ker s σ μ) :
    σ = sigL s (coords s μ) ∧ μ = muL s (coords s μ) := by
  obtain ⟨⟨hsym, hdiag⟩, hker⟩ := hv
  obtain ⟨hA, hB⟩ := (kernel_iff s hs hstrict hdom σ μ hsym).mp hker
  have hmu : muL s (coords s μ) = μ := by
    funext i j
    simp only [muL, LinearMap.coe_mk, AddHom.coe_mk, muOf, coords]
    by_cases h1 : (i, j) ∈ Hv s
    · simp [h1]
    by_cases h2 : (j, i) ∈ Hv s
    · simp [h1, h2, hsym j i]
    simp only [h1, h2, dite_false]
    rcases lt_trichotomy i j with h | h | h
    · symm; apply hA i j h.ne
      have hne := hstrict {i, j}
      rw [Finset.sum_pair h.ne] at hne
      have : ¬ (∑ k, s k < 2 * (s i + s j)) := fun hh => h1 (mem_Hv.mpr ⟨h, hh⟩)
      exact lt_of_le_of_ne (not_lt.mp this) hne
    · subst h; exact (hdiag i).symm
    · symm; apply hA i j h.ne'
      have hne := hstrict {j, i}
      rw [Finset.sum_pair h.ne] at hne
      have : ¬ (∑ k, s k < 2 * (s j + s i)) := fun hh => h2 (mem_Hv.mpr ⟨h, hh⟩)
      have := lt_of_le_of_ne (not_lt.mp this) hne
      linarith
  refine ⟨?_, hmu.symm⟩
  funext i
  have : (sigL s (coords s μ)) i = -(∑ j, muL s (coords s μ) i j) := rfl
  rw [this, hmu, hB i, hdiag i]; ring

lemma sum_single (c : {p // p ∈ Hv s} → ℝ) (q : Fin n × Fin n) :
    ∑ p : {p // p ∈ Hv s}, c p * (if p.1 = q then 1 else 0) =
      if h : q ∈ Hv s then c ⟨q, h⟩ else 0 := by
  by_cases h : q ∈ Hv s
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨q, h⟩]
    · simp
    · intro p _ hp
      have : p.1 ≠ q := fun e => hp (Subtype.ext e)
      simp [this]
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro p _
    have : p.1 ≠ q := fun e => h (e ▸ p.2)
    simp [this]

/-- The parametrization is the linear combination of transfer directions (edge part). -/
theorem muL_eq_sum (c : {p // p ∈ Hv s} → ℝ) (i j : Fin n) :
    muL s c i j = ∑ p : {p // p ∈ Hv s}, c p * tmu p.1 i j := by
  have e : ∀ p : {p // p ∈ Hv s}, c p * tmu p.1 i j =
      c p * (if p.1 = (i, j) then 1 else 0) + c p * (if p.1 = (j, i) then 1 else 0) := by
    intro p
    obtain ⟨⟨a, b⟩, _⟩ := p
    simp only [tmu, Prod.mk.injEq, mul_add]
    congr 2 <;> apply if_congr _ rfl rfl <;> constructor <;> rintro ⟨h1, h2⟩ <;>
      first | exact ⟨h1.symm, h2.symm⟩ | exact ⟨h2.symm, h1.symm⟩
  rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_add_distrib, sum_single, sum_single]
  simp only [muL, LinearMap.coe_mk, AddHom.coe_mk, muOf]
  by_cases h1 : (i, j) ∈ Hv s <;> by_cases h2 : (j, i) ∈ Hv s
  · exact absurd ((mem_Hv.mp h1).1.trans (mem_Hv.mp h2).1) (lt_irrefl _)
  all_goals simp [h1, h2]

/-- The parametrization is the linear combination of transfer directions (legs part). -/
theorem sigL_eq_sum (c : {p // p ∈ Hv s} → ℝ) (i : Fin n) :
    sigL s c i = ∑ p : {p // p ∈ Hv s}, c p * tsig p.1 i := by
  have h0 : sigL s c i = -(∑ j, muL s c i j) := rfl
  have hrow : ∀ p : {p // p ∈ Hv s}, ∑ j, tmu p.1 i j = -tsig p.1 i := by
    intro p
    obtain ⟨⟨a, b⟩, hp⟩ := p
    have hab : a ≠ b := (mem_Hv.mp hp).1.ne
    simp only [tmu, tsig, neg_neg, Finset.sum_add_distrib]
    by_cases ha : i = a <;> by_cases hb : i = b
    · exact absurd (ha.symm.trans hb) hab
    all_goals simp [ha, hb, hab, Ne.symm hab]
  rw [h0, Finset.sum_congr rfl (fun j _ => muL_eq_sum s c i j), Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [← Finset.mul_sum, hrow p]; ring

end NoDominant

/-! ## Dominant leg -/

section Dominant

variable (k : Fin n)

/-- Edge table from star coordinates at `k`. -/
def muD (c : Fin n → ℝ) : Fin n → Fin n → ℝ := fun x y =>
  if x ≠ y ∧ y = k then c x else if x ≠ y ∧ x = k then c y else 0

/-- Legs from star coordinates; `c k` is the free dominant leg. -/
def sigD (c : Fin n → ℝ) : Fin n → ℝ := fun x => if x = k then c k else -c x

/-- Star coordinates of a parameter. -/
def coordsD (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun x => if x = k then σ k else μ x k

lemma muD_InP (c : Fin n → ℝ) : InP (muD k c) := by
  refine ⟨fun x y => ?_, fun x => by simp [muD]⟩
  unfold muD
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : x = k <;> by_cases hy : y = k
  · exact absurd (hx.trans hy.symm) hxy
  all_goals simp [hxy, Ne.symm hxy, hx, hy]
  all_goals intro e; simp_all

theorem paramD_mem (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (hk : ∑ j, s j < 2 * s k)
    (c : Fin n → ℝ) : Ker s (sigD k c) (muD k c) := by
  refine ⟨muD_InP k c, ?_⟩
  apply (kernel_iff_dominant s hs k hk _ _ (muD_InP k c).1).mpr
  refine ⟨fun i j hi hj hij => by simp [muD, hi, hj, hij], fun i hi => ?_⟩
  simp [sigD, muD, hi]

theorem paramD_inj (c : Fin n → ℝ) : coordsD k (sigD k c) (muD k c) = c := by
  funext x
  by_cases hx : x = k
  · subst hx; simp [coordsD, sigD]
  · simp [coordsD, muD, hx]

theorem paramD_surj (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (hk : ∑ j, s j < 2 * s k)
    {σ : Fin n → ℝ} {μ : Fin n → Fin n → ℝ} (hv : Ker s σ μ) :
    σ = sigD k (coordsD k σ μ) ∧ μ = muD k (coordsD k σ μ) := by
  obtain ⟨⟨hsym, hdiag⟩, hker⟩ := hv
  obtain ⟨hA, hB⟩ := (kernel_iff_dominant s hs k hk σ μ hsym).mp hker
  constructor
  · funext x
    by_cases hx : x = k
    · subst hx; simp [sigD, coordsD]
    · simp [sigD, coordsD, hx, hB x hx]
  · funext x y
    unfold muD coordsD
    by_cases hxy : x = y
    · subst hxy; simp [hdiag]
    by_cases hx : x = k <;> by_cases hy : y = k
    · exact absurd (hx.trans hy.symm) hxy
    · subst hx; simp [hxy, hy, hsym x y]
    · subst hy; simp [hxy]
    · simp [hxy, hx, hy, hA x y hx hy hxy]

end Dominant

/-! ## Bound on the number of heavy pairs -/

theorem card_heavy_le (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) : (Hv s).card ≤ max (n - 1) 3 := by
  rcases (Hv s).eq_empty_or_nonempty with h | ⟨⟨a, b⟩, hab⟩
  · simp [h]
  obtain ⟨hlt, hh⟩ := mem_Hv.mp hab
  have heavy : ∀ p ∈ Hv s, p.1 ≠ p.2 ∧ ∑ k, s k < 2 * (s p.1 + s p.2) :=
    fun p hp => ⟨(mem_Hv.mp hp).1.ne, (mem_Hv.mp hp).2⟩
  rcases heavy_star_or_triangle s hs hlt.ne hh with ⟨v, hv⟩ | ⟨x, y, z, hxyz⟩
  · -- star at v: the end other than v is injective into univ.erase v
    have hcard : (Hv s).card ≤ (univ.erase v).card := by
      apply Finset.card_le_card_of_injOn (fun p => if p.1 = v then p.2 else p.1)
      · intro p hp
        have hp' := mem_Hv.mp hp
        simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        split_ifs with h1
        · intro h2; exact hp'.1.ne (h1.trans h2.symm)
        · exact h1
      · intro p hp q hq hpq
        have hp' := (mem_Hv.mp hp).1; have hq' := (mem_Hv.mp hq).1
        have sp := hv p.1 p.2 (heavy p hp); have sq := hv q.1 q.2 (heavy q hq)
        simp only at hpq
        by_cases h1 : p.1 = v <;> by_cases h2 : q.1 = v
        · rw [ite_eq_left h1, ite_eq_left h2] at hpq; exact Prod.ext (h1.trans h2.symm) hpq
        · rw [ite_eq_left h1, ite_eq_right h2] at hpq
          have e : q.2 = v := sq.resolve_left h2
          have h3 : p.1 < q.2 := lt_trans hp' (hpq ▸ hq')
          rw [h1, e] at h3; exact absurd h3 (lt_irrefl _)
        · rw [ite_eq_right h1, ite_eq_left h2] at hpq
          have e : p.2 = v := sp.resolve_left h1
          have h3 : q.1 < p.2 := lt_trans hq' (hpq.symm ▸ hp')
          rw [h2, e] at h3; exact absurd h3 (lt_irrefl _)
        · rw [ite_eq_right h1, ite_eq_right h2] at hpq
          exact Prod.ext hpq ((sp.resolve_left h1).trans (sq.resolve_left h2).symm)
    rw [Finset.card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (le_max_left _ _)
  · -- inside a triangle: at most three ordered pairs i < j
    have hsub : Hv s ⊆ {(min x y, max x y), (min x z, max x z), (min y z, max y z)} := by
      intro p hp
      have hp' := mem_Hv.mp hp
      obtain ⟨h1, h2⟩ := hxyz p.1 p.2 (heavy p hp)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2 <;>
        rw [e1, e2] at hp' <;> simp only [e1, e2] <;>
        first
        | exact absurd hp'.1 (lt_irrefl _)
        | exact (by simp [hp'.1.le])
    exact (Finset.card_le_card hsub).trans (Finset.card_le_three.trans (le_max_right _ _))

/-! ## Minimality of the singleton-plus-light-pair family under inclusion -/

section Minimal

variable (s : Fin n → ℝ) (hdom : ∀ i, 2 * s i < ∑ k, s k)
include hdom

lemma light_single (i : Fin n) : light s {i} = {i} := by
  unfold light; rw [ite_eq_left_iff.mpr (fun h => absurd (by simpa using hdom i) h)]

omit hdom in
lemma light_pair {a b : Fin n} (hab : a ≠ b) (h : 2 * (s a + s b) < ∑ k, s k) :
    light s {a, b} = {a, b} := by
  unfold light; rw [ite_eq_left_iff.mpr (fun h' => absurd (by rwa [Finset.sum_pair hab]) h')]

/-- Singleton value of `phi` when the diagonal vanishes. -/
lemma phi_one (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : InP μ) (i : Fin n) :
    phi s σ μ {i} = ∑ j, μ i j + σ i := by
  rw [phi_single s σ μ i (light_single s hdom i), hμ.2 i]; ring

/-- A light-pair value splits into its singleton values and the edge. -/
lemma phi_two (σ : Fin n → ℝ) (μ : Fin n → Fin n → ℝ) (hμ : InP μ) {a b : Fin n} (hab : a ≠ b)
    (h : 2 * (s a + s b) < ∑ k, s k) :
    phi s σ μ {a, b} = phi s σ μ {a} + phi s σ μ {b} - 2 * μ a b := by
  rw [phi_pair s σ μ hab (light_pair s hab h), phi_one s hdom σ μ hμ,
    phi_one s hdom σ μ hμ, hμ.1 b a, hμ.2 a, hμ.2 b]; ring

/-- No singleton equation is implied by the other members of the family. -/
theorem singleton_needed (i : Fin n) :
    ∃ σ μ, InP μ ∧ phi s σ μ {i} ≠ 0 ∧ (∀ x, x ≠ i → phi s σ μ {x} = 0) ∧
      ∀ a b, a ≠ b → 2 * (s a + s b) < ∑ k, s k → phi s σ μ {a, b} = 0 := by
  let lp : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ 2 * (s x + s y) < ∑ k, s k
  let μ : Fin n → Fin n → ℝ := fun x y => if (x = i ∨ y = i) ∧ lp x y then 1 / 2 else 0
  let σ : Fin n → ℝ := fun x => (if x = i then 1 else 0) - ∑ j, μ x j
  have hμ : InP μ := by
    refine ⟨fun x y => ?_, fun x => by simp [μ, lp]⟩
    have : lp x y ↔ lp y x := by
      simp only [lp]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Ne.symm h1, by linarith⟩
    simp only [μ, this, or_comm]
  have h1 : ∀ x, phi s σ μ {x} = if x = i then 1 else 0 := fun x => by
    rw [phi_one s hdom σ μ hμ]; simp only [σ]; ring
  refine ⟨σ, μ, hμ, by rw [h1]; simp, fun x hx => by rw [h1]; simp [hx], fun a b hab h => ?_⟩
  rw [phi_two s hdom σ μ hμ hab h, h1, h1]
  have hl : lp a b := ⟨hab, h⟩
  by_cases ha : a = i
  · subst ha; simp [μ, hl, Ne.symm hab]
  · by_cases hb : b = i
    · subst hb; simp [μ, hl, ha]
    · simp [μ, ha, hb]

/-- No light-pair equation is implied by the other members of the family. -/
theorem pair_needed {a b : Fin n} (hab : a ≠ b) (h : 2 * (s a + s b) < ∑ k, s k) :
    ∃ σ μ, InP μ ∧ phi s σ μ {a, b} ≠ 0 ∧ (∀ x, phi s σ μ {x} = 0) ∧
      ∀ c d, c ≠ d → 2 * (s c + s d) < ∑ k, s k → ¬ (c = a ∧ d = b) → ¬ (c = b ∧ d = a) →
        phi s σ μ {c, d} = 0 := by
  let μ : Fin n → Fin n → ℝ := fun x y => if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then -1 / 2 else 0
  let σ : Fin n → ℝ := fun x => -(∑ j, μ x j)
  have hμ : InP μ := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp only [μ]; congr 1; apply propext; tauto
    · simp only [μ]
      have : ¬ ((x = a ∧ x = b) ∨ (x = b ∧ x = a)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hab (by rw [← h1, ← h2])
      simp [this]
  have h1 : ∀ x, phi s σ μ {x} = 0 := fun x => by
    rw [phi_one s hdom σ μ hμ]; simp only [σ]; ring
  refine ⟨σ, μ, hμ, ?_, h1, fun c d hcd hc hn1 hn2 => ?_⟩
  · rw [phi_two s hdom σ μ hμ hab h, h1, h1]; simp [μ]
  · rw [phi_two s hdom σ μ hμ hcd hc, h1, h1]
    simp [μ, hn1, hn2]

end Minimal

end Emergence.Reconstruction.ChamberDim
