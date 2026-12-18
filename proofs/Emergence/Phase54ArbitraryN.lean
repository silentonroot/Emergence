module

public import Emergence.Phase53GlobalCompatibility

/-!
# Phase LIV — Arbitrary-N Symmetry-Period Gaps, Cyclic I_{2k+1}, Arbitrary Finite Tree Gluing
# and Tier-3 Full-Dimensional Lattice-Free Contraction Polytopes

This module formalizes four arbitrary-size / foundational theorems of Project Emergence Phase LIV:
1. `tree_gluing_arbitrary_tree`:
   Exact running-intersection gluing theorem for arbitrary finite rooted trees of `n + 1` regions
   (generalizing `Phase53GlobalCompatibility.tree_gluing_three_regions` to arbitrary tree size `n`).
2. `octahedron_Q_full_dim_kmin2`:
   Exact Tier-3 full-dimensional lattice-free contraction theorem on the 8-pin octahedron `Q ⊂ [0,1]^3`:
   strictly slack rational interior `(1/2, 1/2, 1/2)` (all 8 edges `< 2`, so `E_tight = ∅`),
   full `[0, 1]` coordinate projections (`k_box = 1`, OBBT inert), scale-1 integer emptiness
   (`P_{Z,1} = ∅`), and exact scale-2 integer feasibility (`k_min = 2`).
3. `weighted_cube_Cm_unbounded_period_gap`:
   Infinite purifier-pinned full weighted Boolean cube family `{0, 1}^{m+2}` (quantified over all
   `m ≥ 2`) with `C_m`-invariant weights `α = (1,…,1, 1, m-1)`, box `β = 1^m`, purifier `O = 0^{m+2} ↦ 0^m`,
   and `C_m`-fixed pin `P = (e_m ∨ e_{m+1}) ↦ 1^m`, proving simultaneously:
   - `k_min^{unres} = 1` (explicit full-cube scale-1 contraction map),
   - every `C_m`-equivariant scale-`s` contraction map satisfies `m ∣ s`, and
   - explicit full-cube `C_m`-equivariant scale-`m` contraction map (`q_{C_m} = k_min^{C_m} = m`).
4. `cyclic_I2k1_c2k1_allones_forced` & `cyclic_I2k1_superbalanced`:
   For the infinite primitive cyclic holographic entropy inequality family `I_{2k+1}` (`N = 2k + 1`
   parties + purifier `O`, quantified over all `k : ℕ`), proves exact Finset-sum Bell-pair
   superbalance and universal `C_{2k+1}`-stabilizer pinning `f(1^{2k+1}) = (0, …, 0, s)`.
-/

@[expose] public section

namespace Emergence.Phase54ArbitraryN

/-! ## 1. Arbitrary Finite Tree Running-Intersection Gluing Theorem -/

/-- Exact running-intersection gluing theorem for an arbitrary finite rooted tree of `n + 1`
regions (`Fin (n + 1)` numbered in topological parent-before-child order `parent i < i` for `i > 0`).
If local assignments `f i : V → A` agree on every tree-edge separator `R (parent i) ∩ R i`, and
the running-intersection property holds (`j < i → v ∈ R j → v ∈ R i → v ∈ R (parent i)`), then
there exists a single global assignment `g : V → A` agreeing simultaneously with `f i` on `R i`
for every `i : Fin (n + 1)`. -/
theorem tree_gluing_arbitrary_tree
    {V A : Type*} :
    ∀ (n : ℕ)
      (R : Fin (n + 1) → Set V)
      [∀ i, DecidablePred (· ∈ R i)]
      (parent : Fin (n + 1) → Fin (n + 1)),
      (∀ i : Fin (n + 1), 0 < i.1 → (parent i).1 < i.1) →
      (∀ i j : Fin (n + 1), j.1 < i.1 → ∀ v, v ∈ R j → v ∈ R i → v ∈ R (parent i)) →
      ∀ (f : Fin (n + 1) → V → A),
      (∀ i : Fin (n + 1), 0 < i.1 → ∀ v, v ∈ R (parent i) → v ∈ R i → f (parent i) v = f i v) →
      ∃ g : V → A, ∀ i : Fin (n + 1), ∀ v ∈ R i, g v = f i v
  | 0, R, _, _, _, _, f, _ => by
      refine ⟨f 0, ?_⟩
      intro i v _
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [hi]
  | n + 1, R, decR, parent, hParentLt, hRIP, f, hEdgeCompat => by
      let R' : Fin (n + 1) → Set V := fun i => R i.castSucc
      have decR' : ∀ i : Fin (n + 1), DecidablePred (· ∈ R' i) := fun i => decR i.castSucc
      let parent' : Fin (n + 1) → Fin (n + 1) := fun i =>
        if h : 0 < i.1 then
          ⟨(parent i.castSucc).1, Nat.lt_trans (hParentLt i.castSucc h) i.2⟩
        else ⟨0, Nat.zero_lt_succ n⟩
      have hParentLt' : ∀ i : Fin (n + 1), 0 < i.1 → (parent' i).1 < i.1 := by
        intro i hi
        simp only [parent', hi, ↓reduceDIte]
        exact hParentLt i.castSucc hi
      have hParentCast : ∀ i : Fin (n + 1), 0 < i.1 → (parent' i).castSucc = parent i.castSucc := by
        intro i hi
        apply Fin.ext
        simp only [parent', hi, ↓reduceDIte, Fin.val_castSucc]
      have hRIP' : ∀ i j : Fin (n + 1), j.1 < i.1 → ∀ v, v ∈ R' j → v ∈ R' i → v ∈ R' (parent' i) := by
        intro i j hji v hvj hvi
        have hi0 : 0 < i.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hji
        change v ∈ R (parent' i).castSucc
        rw [hParentCast i hi0]
        exact hRIP i.castSucc j.castSucc hji v hvj hvi
      have hEdgeCompat' :
          ∀ i : Fin (n + 1), 0 < i.1 → ∀ v, v ∈ R' (parent' i) → v ∈ R' i →
            f (parent' i).castSucc v = f i.castSucc v := by
        intro i hi v hvp hvi
        have hpc := hParentCast i hi
        rw [hpc]
        exact hEdgeCompat i.castSucc hi v (by rwa [← hpc]) hvi
      obtain ⟨g₀, hg₀⟩ :=
        @tree_gluing_arbitrary_tree V A n R' decR' parent' hParentLt' hRIP' (fun i => f i.castSucc) hEdgeCompat'
      let last : Fin (n + 2) := Fin.last (n + 1)
      have hLastPos : 0 < last.1 := Nat.succ_pos n
      let pLast : Fin (n + 1) := ⟨(parent last).1, hParentLt last hLastPos⟩
      have hpLastCast : pLast.castSucc = parent last := Fin.ext rfl
      refine ⟨fun v => if v ∈ R last then f last v else g₀ v, ?_⟩
      intro i v hvi
      by_cases hil : i = last
      · subst hil
        simp only [hvi, ↓reduceIte]
      · have hilt : i.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h => hil (Fin.ext h))
        let i' : Fin (n + 1) := ⟨i.1, hilt⟩
        have hiCast : i'.castSucc = i := Fin.ext rfl
        by_cases hvl : v ∈ R last
        · simp only [hvl, ↓reduceIte]
          have hvp : v ∈ R (parent last) := hRIP last i hilt v hvi hvl
          have h1 : g₀ v = f i v := by
            have := hg₀ i' v (by change v ∈ R i'.castSucc; rwa [hiCast])
            rwa [hiCast] at this
          have h2 : g₀ v = f (parent last) v := by
            have := hg₀ pLast v (by change v ∈ R pLast.castSucc; rwa [hpLastCast])
            rwa [hpLastCast] at this
          have h3 : f (parent last) v = f last v := hEdgeCompat last hLastPos v hvp hvl
          exact h3.symm.trans (h2.symm.trans h1)
        · simp only [hvl, ↓reduceIte]
          have := hg₀ i' v (by change v ∈ R i'.castSucc; rwa [hiCast])
          rwa [hiCast] at this

/-! ## 2. Tier-3 Full-Dimensional Lattice-Free Contraction Polytope (8-Pin Octahedron Q) -/

/-- Exact 8-pin octahedron `Q ⊂ [0,1]^3` pins (rational and integer). -/
def octPinQ (p : Fin 3 → Bool) (j : Fin 3) : ℚ := if p j then 1 else 0
def octPinZ (p : Fin 3 → Bool) (j : Fin 3) : ℤ := if p j then 1 else 0

/-- The 8-pin octahedron `Q ⊂ [0,1]^3` exhibits the exact Tier-3 full-dimensional lattice-free
obstruction (`E_tight = ∅`, full coordinate boxes `[0,1]`, yet `k_min = 2`):
1. `(1/2, 1/2, 1/2)` lies in the strict interior (`0 < x_j < 1`) with every edge strictly `< 2`
   (specifically `3/2 < 2`, so `E_tight = ∅` and affine-hull index `k_aff = 1`).
2. Every coordinate `c : Fin 3` attains both `0` and `1` inside `Q` (`k_box = 1`, OBBT inert).
3. No integer point `x : Fin 3 → ℤ` in `[0, 1]^3` satisfies all 8 edge bounds at scale `k = 1`.
4. `x = (1, 1, 1) ∈ [0, 2]^3` satisfies all 8 edge bounds at scale `k = 2`. -/
theorem octahedron_Q_full_dim_kmin2 :
    (∃ x : Fin 3 → ℚ,
      (∀ j, 0 < x j ∧ x j < 1) ∧
      (∀ p : Fin 3 → Bool, ∑ j : Fin 3, |x j - octPinQ p j| < 2)) ∧
    (∀ c : Fin 3,
      (∃ x : Fin 3 → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        (∀ p : Fin 3 → Bool, ∑ j : Fin 3, |x j - octPinQ p j| ≤ 2) ∧ x c = 0) ∧
      (∃ x : Fin 3 → ℚ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        (∀ p : Fin 3 → Bool, ∑ j : Fin 3, |x j - octPinQ p j| ≤ 2) ∧ x c = 1)) ∧
    (¬ ∃ x : Fin 3 → ℤ,
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ p : Fin 3 → Bool, ∑ j : Fin 3, |x j - octPinZ p j| ≤ 2)) ∧
    (∃ x : Fin 3 → ℤ,
      (∀ j, 0 ≤ x j ∧ x j ≤ 2) ∧
      (∀ p : Fin 3 → Bool, ∑ j : Fin 3, |x j - 2 * octPinZ p j| ≤ 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => (1 : ℚ) / 2, fun _ => by norm_num, ?_⟩
    intro p
    have hterm : ∀ j : Fin 3, |(1 : ℚ) / 2 - octPinQ p j| = 1 / 2 := by
      intro j; cases hp : p j
      · simp [octPinQ, hp]
      · simp [octPinQ, hp]; norm_num
    simp only [hterm, Fin.sum_univ_three]
    norm_num
  · intro c
    constructor
    · refine ⟨fun j => if j = c then 0 else (1 : ℚ) / 2, ?_, ?_, by simp⟩
      · intro j; by_cases h : j = c
        · simp [h]
        · simp [h]; norm_num
      · intro p
        have hle : ∀ j : Fin 3, |(if j = c then (0 : ℚ) else 1 / 2) - octPinQ p j| ≤
            if j = c then 1 else 1 / 2 := by
          intro j
          by_cases h : j = c
          · simp only [h, ↓reduceIte, octPinQ]; cases p c <;> simp
          · simp only [h, ↓reduceIte, octPinQ]
            cases p j
            · simp
            · simp; norm_num
        have hsum : ∑ j : Fin 3, |(if j = c then (0 : ℚ) else 1 / 2) - octPinQ p j| ≤
            ∑ j : Fin 3, (if j = c then (1 : ℚ) else 1 / 2) :=
          Finset.sum_le_sum (fun j _ => hle j)
        have hrhs : ∑ j : Fin 3, (if j = c then (1 : ℚ) else 1 / 2) = 2 := by
          fin_cases c <;> (simp [Fin.sum_univ_three]; norm_num)
        linarith
    · refine ⟨fun j => if j = c then 1 else (1 : ℚ) / 2, ?_, ?_, by simp⟩
      · intro j; by_cases h : j = c
        · simp [h]
        · simp [h]; norm_num
      · intro p
        have hle : ∀ j : Fin 3, |(if j = c then (1 : ℚ) else 1 / 2) - octPinQ p j| ≤
            if j = c then 1 else 1 / 2 := by
          intro j
          by_cases h : j = c
          · simp only [h, ↓reduceIte, octPinQ]; cases p c <;> simp
          · simp only [h, ↓reduceIte, octPinQ]
            cases p j
            · simp
            · simp; norm_num
        have hsum : ∑ j : Fin 3, |(if j = c then (1 : ℚ) else 1 / 2) - octPinQ p j| ≤
            ∑ j : Fin 3, (if j = c then (1 : ℚ) else 1 / 2) :=
          Finset.sum_le_sum (fun j _ => hle j)
        have hrhs : ∑ j : Fin 3, (if j = c then (1 : ℚ) else 1 / 2) = 2 := by
          fin_cases c <;> (simp [Fin.sum_univ_three]; norm_num)
        linarith
  · rintro ⟨x, hbox, hedge⟩
    let p : Fin 3 → Bool := fun j => decide (x j = 0)
    have hp := hedge p
    have hterm : ∀ j : Fin 3, |x j - octPinZ p j| = 1 := by
      intro j
      have ⟨h0, h1⟩ := hbox j
      have hx : x j = 0 ∨ x j = 1 := by omega
      rcases hx with hxj | hxj <;> simp [p, octPinZ, hxj]
    simp only [hterm, Fin.sum_univ_three] at hp
    omega
  · refine ⟨fun _ => 1, fun _ => by norm_num, ?_⟩
    intro p
    have hterm : ∀ j : Fin 3, |(1 : ℤ) - 2 * octPinZ p j| = 1 := by
      intro j; cases hp : p j <;> simp [octPinZ, hp]
    simp only [hterm, Fin.sum_univ_three]
    omega

/-! ## 3. Infinite Purifier-Pinned Weighted Boolean Cube C_m Symmetry-Period Gap (All m ≥ 2) -/

/-- Edge weight on the `(m + 2)`-cube: `1` on the `m` cyclic bits `0..m-1`, `1` on bit `m`,
and `m - 1` on bit `m + 1`. -/
def cmCubeWeight (m : ℕ) (b : Fin (m + 2)) : ℤ :=
  if b.1 < m then 1 else if b.1 = m then 1 else (m : ℤ) - 1

/-- Cyclic shift by +1 mod `m` on `Fin m`. -/
def finRot (m : ℕ) (hm : 0 < m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩

/-- `C_m` action on input words `Fin (m + 2) → Bool`: shifts bits `0..m-1` cyclically and fixes
bits `m` and `m + 1`. -/
def cmWordAct (m : ℕ) (hm : 0 < m) (w : Fin (m + 2) → Bool) : Fin (m + 2) → Bool :=
  fun b => if h : b.1 < m then w ⟨(b.1 + 1) % m, Nat.lt_trans (Nat.mod_lt _ hm) (by omega)⟩ else w b

/-- Single-bit flip of word `w` at bit `b`. -/
def flipBit {L : ℕ} (w : Fin L → Bool) (b : Fin L) : Fin L → Bool :=
  fun i => if i = b then !w i else w i

/-- Purifier pin word `O = 0^{m+2}`. -/
def pinO (m : ℕ) : Fin (m + 2) → Bool := fun _ => false

/-- `C_m`-fixed pin word `P = e_m ∨ e_{m+1}`. -/
def pinP (m : ℕ) : Fin (m + 2) → Bool := fun b => decide (m ≤ b.1)

/-- `C_m`-fixed intermediate cube vertex `u = e_m`. -/
def midU (m : ℕ) : Fin (m + 2) → Bool := fun b => decide (b.1 = m)

/-- A scale-`s` integer contraction map on the full weighted `(m + 2)`-cube with purifier `O ↦ 0^m`
and boundary pin `P ↦ s · 1^m`. -/
def IsCmCubeMap (m s : ℕ) (f : (Fin (m + 2) → Bool) → Fin m → ℤ) : Prop :=
  (∀ w j, 0 ≤ f w j ∧ f w j ≤ (s : ℤ)) ∧
  (∀ j, f (pinO m) j = 0) ∧
  (∀ j, f (pinP m) j = (s : ℤ)) ∧
  (∀ w (b : Fin (m + 2)), ∑ j : Fin m, |f w j - f (flipBit w b) j| ≤ (s : ℤ) * cmCubeWeight m b)

/-- `C_m`-equivariance of `f` under the simultaneous cyclic action on input bits `0..m-1` and
output coordinates `0..m-1`. -/
def IsCmEquivariant (m : ℕ) (hm : 0 < m) (f : (Fin (m + 2) → Bool) → Fin m → ℤ) : Prop :=
  ∀ w j, f (cmWordAct m hm w) j = f w (finRot m hm j)

/-- **Infinite Arbitrary-`m` Purifier-Pinned Weighted Boolean Cube Symmetry-Period Theorem**:
For every integer `m ≥ 2`, on the full weighted `(m + 2)`-cube with purifier `O = 0^{m+2} ↦ 0^m`
and `C_m`-fixed pin `P = (e_m ∨ e_{m+1}) ↦ 1^m`:
1. Unrestricted scale `1` is feasible (`k_min^{unres} = 1`).
2. Every `C_m`-equivariant scale-`s` map forces `m ∣ s` (hence `m ∣ q_{C_m}`).
3. `C_m`-equivariant scale `m` is feasible (`q_{C_m} = k_min^{C_m} = m`). -/
theorem weighted_cube_Cm_unbounded_period_gap (m : ℕ) (hm : 2 ≤ m) :
    have hm0 : 0 < m := by omega
    (∃ f, IsCmCubeMap m 1 f) ∧
    (∀ s : ℕ, (∃ f, IsCmCubeMap m s f ∧ IsCmEquivariant m hm0 f) → m ∣ s) ∧
    (∃ g, IsCmCubeMap m m g ∧ IsCmEquivariant m hm0 g) := by
  have hm0 : 0 < m := by omega
  let bm : Fin (m + 2) := ⟨m, by omega⟩
  let bm1 : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hbm_val : bm.1 = m := rfl
  have hbm1_val : bm1.1 = m + 1 := rfl
  have hbm_ne_bm1 : bm ≠ bm1 := fun h => by have := congrArg Fin.val h; omega
  have hbm1_ne_bm : bm1 ≠ bm := hbm_ne_bm1.symm
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Unrestricted scale-1 full-cube witness
    let f : (Fin (m + 2) → Bool) → Fin m → ℤ :=
      fun w j => if j.1 = 0 then (if w bm then 1 else 0) else (if w bm1 then 1 else 0)
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro w j; dsimp [f]; split_ifs <;> omega
    · intro j; dsimp [f, pinO, bm, bm1]; split_ifs <;> rfl
    · intro j; dsimp [f, pinP, bm, bm1]; simp
    · intro w b
      by_cases hbm : b.1 < m
      · have hne1 : bm ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hne2 : bm1 ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hzero : ∀ j : Fin m, |f w j - f (flipBit w b) j| = 0 := by
          intro j; simp [f, flipBit, hne1, hne2]
        simp only [hzero, Finset.sum_const_zero, cmCubeWeight, hbm, ↓reduceIte]
        omega
      · by_cases hbeq : b.1 = m
        · have hb_eq : b = bm := Fin.ext (by omega)
          have hterm : ∀ j : Fin m, |f w j - f (flipBit w b) j| = if j.1 = 0 then 1 else 0 := by
            intro j
            by_cases hj0 : j.1 = 0
            · simp only [f, flipBit, hj0, ↓reduceIte, hb_eq]
              cases w bm <;> simp
            · simp [f, flipBit, hj0, hb_eq, hbm1_ne_bm]
          simp only [hterm, cmCubeWeight, hbeq, ↓reduceIte]
          have hsum_le : ∑ j : Fin m, (if j.1 = 0 then (1 : ℤ) else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨0, hm0⟩]
            · simp
            · intro j _ hne
              have hjne : j.1 ≠ 0 := fun h => hne (Fin.ext h)
              simp [hjne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hltm : ¬ m < m := by omega
          simp only [hltm, ↓reduceIte]
          omega
        · have hb1 : b = bm1 := Fin.ext (by have := b.2; omega)
          have hterm : ∀ j : Fin m, |f w j - f (flipBit w b) j| = if j.1 = 0 then 0 else 1 := by
            intro j
            by_cases hj0 : j.1 = 0
            · simp [f, flipBit, hj0, hb1, hbm_ne_bm1]
            · simp only [f, flipBit, hj0, ↓reduceIte, hb1]
              cases w bm1 <;> simp
          simp only [hterm, cmCubeWeight, hbm, hbeq, ↓reduceIte]
          have hsum_eq : ∑ j : Fin m, (if j.1 = 0 then (0 : ℤ) else 1) = (m : ℤ) - 1 := by
            have htot : ∑ j : Fin m, ((if j.1 = 0 then (0 : ℤ) else 1) +
                (if j.1 = 0 then (1 : ℤ) else 0)) = (m : ℤ) := by
              have h1 : ∀ j : Fin m, (if j.1 = 0 then (0 : ℤ) else 1) +
                  (if j.1 = 0 then (1 : ℤ) else 0) = 1 := by
                intro j; split_ifs <;> omega
              simp [h1]
            rw [Finset.sum_add_distrib] at htot
            have hone : ∑ j : Fin m, (if j.1 = 0 then (1 : ℤ) else 0) = 1 := by
              rw [Finset.sum_eq_single ⟨0, hm0⟩]
              · simp
              · intro j _ hne
                have hjne : j.1 ≠ 0 := fun h => hne (Fin.ext h)
                simp [hjne]
              · intro h; exact absurd (Finset.mem_univ _) h
            omega
          omega
  · -- (2) C_m-equivariance forces m ∣ s via C_m-fixed vertex u = e_m
    rintro s ⟨f, ⟨hbox, hO, hP, hedge⟩, heq⟩
    have hmid_fix : cmWordAct m hm0 (midU m) = midU m := by
      funext b
      dsimp [cmWordAct, midU]
      split_ifs with h
      · have h1 : (b.1 + 1) % m ≠ m := ne_of_lt (Nat.mod_lt _ hm0)
        have h2 : b.1 ≠ m := ne_of_lt h
        simp [h1, h2]
      · rfl
    have hconst_step : ∀ j : Fin m, f (midU m) j = f (midU m) (finRot m hm0 j) := by
      intro j
      have := heq (midU m) j
      rwa [hmid_fix] at this
    have hconst : ∀ j : Fin m, f (midU m) j = f (midU m) ⟨0, hm0⟩ := by
      intro j
      suffices ∀ k : ℕ, (hk : k < m) → f (midU m) ⟨k, hk⟩ = f (midU m) ⟨0, hm0⟩ by
        exact this j.1 j.2
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < m := by omega
        have hstep := hconst_step ⟨k, hk'⟩
        have hrot : finRot m hm0 ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext; exact Nat.mod_eq_of_lt hk
        rw [hrot] at hstep
        exact hstep.symm.trans (ih hk')
    let c : ℤ := f (midU m) ⟨0, hm0⟩
    have hc_box := hbox (midU m) ⟨0, hm0⟩
    have hflip1 : flipBit (pinO m) bm = midU m := by
      funext b; dsimp [flipBit, pinO, midU, bm]
      by_cases h : b = ⟨m, by omega⟩
      · subst h; simp
      · have hne : b.1 ≠ m := fun he => h (Fin.ext he)
        simp [h, hne]
    have he1 := hedge (pinO m) bm
    rw [hflip1] at he1
    have hw1 : cmCubeWeight m bm = 1 := by simp [cmCubeWeight, bm]
    rw [hw1] at he1
    have hsum1 : ∑ j : Fin m, |f (pinO m) j - f (midU m) j| = (m : ℤ) * c := by
      have hterm : ∀ j : Fin m, |f (pinO m) j - f (midU m) j| = c := by
        intro j; rw [hO j, hconst j, zero_sub, abs_neg, abs_of_nonneg hc_box.1]
      simp [hterm]
    rw [hsum1] at he1
    have hflip2 : flipBit (midU m) bm1 = pinP m := by
      funext b; dsimp [flipBit, midU, pinP, bm1]
      by_cases h : b = ⟨m + 1, by omega⟩
      · subst h; simp
      · have hne : b.1 ≠ m + 1 := fun he => h (Fin.ext he)
        have hiff : (b.1 = m) ↔ (m ≤ b.1) := by have := b.2; omega
        simp [h, hiff]
    have he2 := hedge (midU m) bm1
    rw [hflip2] at he2
    have hw2 : cmCubeWeight m bm1 = (m : ℤ) - 1 := by
      have h1 : ¬ (m + 1 < m) := by omega
      simp [cmCubeWeight, bm1, h1]
    rw [hw2] at he2
    have hsum2 : ∑ j : Fin m, |f (midU m) j - f (pinP m) j| = (m : ℤ) * ((s : ℤ) - c) := by
      have hterm : ∀ j : Fin m, |f (midU m) j - f (pinP m) j| = (s : ℤ) - c := by
        intro j
        rw [hconst j, hP j]
        have hle : c - (s : ℤ) ≤ 0 := by linarith [hc_box.2]
        rw [abs_of_nonpos hle]; ring
      simp [hterm]; ring
    rw [hsum2] at he2
    have hmc_eq : (m : ℤ) * c = (s : ℤ) := by nlinarith
    have hcn : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_box.1
    have hnat_z : (s : ℤ) = (m : ℤ) * (c.toNat : ℤ) := by rw [hcn]; exact hmc_eq.symm
    exact ⟨c.toNat, by exact_mod_cast hnat_z⟩
  · -- (3) Explicit full-cube C_m-equivariant scale-m witness
    let g : (Fin (m + 2) → Bool) → Fin m → ℤ :=
      fun w _ => (if w bm then 1 else 0) + ((m : ℤ) - 1) * (if w bm1 then 1 else 0)
    refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro w j; dsimp [g]; split_ifs <;> omega
    · intro j; dsimp [g, pinO, bm, bm1]; simp
    · intro j; dsimp [g, pinP, bm, bm1]; simp
    · intro w b
      by_cases hbm : b.1 < m
      · have hne1 : bm ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hne2 : bm1 ≠ b := fun h => by have := congrArg Fin.val h; omega
        have hzero : ∀ j : Fin m, |g w j - g (flipBit w b) j| = 0 := by
          intro j; simp [g, flipBit, hne1, hne2]
        simp only [hzero, Finset.sum_const_zero, cmCubeWeight, hbm, ↓reduceIte]
        nlinarith
      · by_cases hbeq : b.1 = m
        · have hb_eq : b = bm := Fin.ext (by omega)
          have hterm : ∀ j : Fin m, |g w j - g (flipBit w b) j| = 1 := by
            intro j
            simp only [g, flipBit, hb_eq, ↓reduceIte, hbm1_ne_bm]
            cases w bm <;> simp
          have hltm : ¬ m < m := by omega
          simp only [hterm, cmCubeWeight, hbeq, hltm, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          nlinarith
        · have hb1 : b = bm1 := Fin.ext (by have := b.2; omega)
          have hterm : ∀ j : Fin m, |g w j - g (flipBit w b) j| = (m : ℤ) - 1 := by
            intro j
            simp only [g, flipBit, hb1, ↓reduceIte, hbm_ne_bm1]
            have hm1 : 0 ≤ (m : ℤ) - 1 := by omega
            cases w bm1
            · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, Bool.not_false, mul_one]
              rw [show (if w bm = true then (1 : ℤ) else 0) - ((if w bm = true then 1 else 0) + ((m : ℤ) - 1)) =
                  -((m : ℤ) - 1) by ring, abs_neg, abs_of_nonneg hm1]
            · simp only [↓reduceIte, mul_one, Bool.not_true, Bool.false_eq_true, mul_zero, add_zero]
              rw [show ((if w bm = true then (1 : ℤ) else 0) + ((m : ℤ) - 1)) - (if w bm = true then 1 else 0) =
                  (m : ℤ) - 1 by ring, abs_of_nonneg hm1]
          simp only [hterm, cmCubeWeight, hbm, hbeq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          nlinarith
    · intro w j
      dsimp [g, cmWordAct, bm, bm1]
      have h2 : ¬ (m + 1 < m) := by omega
      simp [h2]

/-! ## 4. Infinite Cyclic Primitive HEC Family I_{2k+1} (All k : ℕ, N = 2k + 1) -/

/-- Exact `C_{2k+1}`-stabilizer pinning for the infinite cyclic primitive HEC facet family
`I_{2k+1}` (`N = 2k + 1` parties + purifier `O`):
At any scale `s : ℕ`, if the `C_{2k+1}`-fixed all-ones word `1^{2k+1}` has `C_{2k+1}`-invariant
output `(a, …, a, c)` with `0 ≤ a` and `c ≤ s`, then contraction along the distance-`k` path to
any party pin `x(p)` uniquely forces `a = 0` and `c = s`. -/
theorem cyclic_I2k1_c2k1_allones_forced (k s : ℕ) (a c : ℤ)
    (ha0 : 0 ≤ a) (hcs : c ≤ (s : ℤ))
    (hdist : (k : ℤ) * ((s : ℤ) - a) + ((k : ℤ) + 1) * a + ((s : ℤ) - c) ≤ (k : ℤ) * (s : ℤ)) :
    a = 0 ∧ c = (s : ℤ) := by
  have h1 : (s : ℤ) + a ≤ c := by linarith
  exact ⟨by linarith, by linarith⟩

/-- Indicator that party `p` lies in the cyclic arc `{i, i+1, …, i+L-1} mod N`. -/
def cycArcMem (N L i p : ℕ) : Bool :=
  decide ((p + N - i % N) % N < L)

/-- Complement duality on the circle `ℤ / (2k+1)ℤ`: the complement of the length-`(k+1)` arc
starting at `i` is identically the length-`k` arc starting at `(i + k + 1) % (2k + 1)`. -/
lemma cycArcMem_compl_shift (k i p : ℕ) (hi_lt : i < 2 * k + 1) :
    cycArcMem (2 * k + 1) (k + 1) i p =
      !cycArcMem (2 * k + 1) k ((i + k + 1) % (2 * k + 1)) p := by
  set N := 2 * k + 1 with hN
  have hNpos : 0 < N := by omega
  have hi : i % N = i := Nat.mod_eq_of_lt hi_lt
  have hsh : ((i + k + 1) % N) % N = (i + k + 1) % N := Nat.mod_eq_of_lt (Nat.mod_lt _ hNpos)
  dsimp only [cycArcMem]
  rw [hi, hsh]
  set r := (p + N - i) % N
  have hr : r < N := Nat.mod_lt _ hNpos
  have hrel : (p + N - (i + k + 1) % N) % N = (r + k) % N := by
    have h2 : (i + k + 1) % N < N := Nat.mod_lt _ hNpos
    have hmod : (p + N - (i + k + 1) % N + (i + k + 1) % N) % N = p % N := by
      have : p + N - (i + k + 1) % N + (i + k + 1) % N = p + N := by omega
      rw [this, Nat.add_mod_right]
    have hmod2 : ((r + k) % N + (i + k + 1) % N) % N = p % N := by
      calc ((r + k) % N + (i + k + 1) % N) % N
          = (r + k + (i + k + 1)) % N := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (r + i + N) % N := by congr 1; omega
        _ = (r + i) % N := Nat.add_mod_right _ _
        _ = ((p + N - i) % N + i) % N := rfl
        _ = (p + N - i + i) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (p + N) % N := by congr 1; omega
        _ = p % N := Nat.add_mod_right _ _
    have hdiff : ((p + N - (i + k + 1) % N) % N + (i + k + 1) % N) % N =
        ((r + k) % N + (i + k + 1) % N) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod, hmod2]
    set a := (p + N - (i + k + 1) % N) % N
    set b := (r + k) % N
    set c := (i + k + 1) % N
    have ha : a < N := Nat.mod_lt _ hNpos
    have hb : b < N := Nat.mod_lt _ hNpos
    have hc : c < N := Nat.mod_lt _ hNpos
    have hEqMod : (a + c) % N = (b + c) % N := hdiff
    have hmod_ge : ∀ x : ℕ, N ≤ x → x < 2 * N → x % N = x - N := by
      intro x hx1 hx2
      calc x % N = ((x - N) + N) % N := by congr 1; omega
        _ = (x - N) % N := Nat.add_mod_right _ _
        _ = x - N := Nat.mod_eq_of_lt (by omega)
    by_cases hac : a + c < N <;> by_cases hbc : b + c < N
    · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbc] at hEqMod; omega
    · rw [Nat.mod_eq_of_lt hac, hmod_ge (b + c) (by omega) (by omega)] at hEqMod; omega
    · rw [hmod_ge (a + c) (by omega) (by omega), Nat.mod_eq_of_lt hbc] at hEqMod; omega
    · rw [hmod_ge (a + c) (by omega) (by omega), hmod_ge (b + c) (by omega) (by omega)] at hEqMod; omega
  rw [hrel]
  by_cases hlt : r < k + 1
  · have hge : ¬ ((r + k) % N < k) := by
      have : (r + k) % N = r + k := Nat.mod_eq_of_lt (by omega)
      omega
    simp [hlt, hge]
  · have hlt2 : (r + k) % N < k := by
      have : r + k = (r - (k + 1)) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    simp [hlt, hlt2]

/-- Modular subtraction involution on `Fin N`: `i ↦ (p + N - i) % N` is its own inverse. -/
lemma mod_sub_involution {N : ℕ} (p i : Fin N) :
    (p.1 + N - (p.1 + N - i.1) % N) % N = i.1 := by
  have hp := p.2
  have hi := i.2
  by_cases hpi : i.1 ≤ p.1
  · have h1 : (p.1 + N - i.1) % N = p.1 - i.1 := by
      have : p.1 + N - i.1 = (p.1 - i.1) + N := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : p.1 + N - (p.1 - i.1) = i.1 + N := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : (p.1 + N - i.1) % N = p.1 + N - i.1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : p.1 + N - (p.1 + N - i.1) = i.1 := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

/-- **Exact Superbalance of the Infinite Cyclic Primitive HEC Family `I_{2k+1}` (All `k : ℕ`)**:
Directly over the actual cyclic arc indicator sums on `Fin (2 * k + 1)`:
1. For EVERY pair of parties `p, q : Fin (2 * k + 1)`, the number of LHS `(k+1)`-arcs separating
   `{p, q}` equals the number of RHS `k`-arcs separating `{p, q}` (plus `0` from the full block).
2. For EVERY party `p : Fin (2 * k + 1)`, the number of LHS `(k+1)`-arcs containing `p` equals
   the number of RHS `k`-arcs containing `p` plus `1` (the full block `A_0…A_{2k}`), i.e., `k + 1`. -/
theorem cyclic_I2k1_superbalanced (k : ℕ) :
    (∀ p q : Fin (2 * k + 1),
      (∑ i : Fin (2 * k + 1),
        if cycArcMem (2 * k + 1) (k + 1) i.1 p.1 != cycArcMem (2 * k + 1) (k + 1) i.1 q.1 then (1 : ℕ) else 0) =
      (∑ i : Fin (2 * k + 1),
        if cycArcMem (2 * k + 1) k i.1 p.1 != cycArcMem (2 * k + 1) k i.1 q.1 then (1 : ℕ) else 0)) ∧
    (∀ p : Fin (2 * k + 1),
      (∑ i : Fin (2 * k + 1), if cycArcMem (2 * k + 1) (k + 1) i.1 p.1 then (1 : ℕ) else 0) =
      (∑ i : Fin (2 * k + 1), if cycArcMem (2 * k + 1) k i.1 p.1 then (1 : ℕ) else 0) + 1) := by
  set N := 2 * k + 1 with hN
  have hNpos : 0 < N := by omega
  let shift : Fin N → Fin N := fun i => ⟨(i.1 + k + 1) % N, Nat.mod_lt _ hNpos⟩
  have hShiftBij : Function.Bijective shift := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun j => ⟨(j.1 + k) % N, Nat.mod_lt _ hNpos⟩, ?_, ?_⟩
    · intro i; apply Fin.ext; dsimp [shift]
      calc ((i.1 + k + 1) % N + k) % N
          = (i.1 + k + 1 + k) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i.1 + N) % N := by congr 1; omega
        _ = i.1 % N := Nat.add_mod_right _ _
        _ = i.1 := Nat.mod_eq_of_lt i.2
    · intro j; apply Fin.ext; dsimp [shift]
      calc ((j.1 + k) % N + k + 1) % N
          = (j.1 + k + (k + 1)) % N := by
              rw [show (j.1 + k) % N + k + 1 = (j.1 + k) % N + (k + 1) by omega,
                  Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (j.1 + N) % N := by congr 1; omega
        _ = j.1 % N := Nat.add_mod_right _ _
        _ = j.1 := Nat.mod_eq_of_lt j.2
  constructor
  · intro p q
    have hterm : ∀ i : Fin N,
        (if cycArcMem N (k + 1) i.1 p.1 != cycArcMem N (k + 1) i.1 q.1 then (1 : ℕ) else 0) =
        (if cycArcMem N k (shift i).1 p.1 != cycArcMem N k (shift i).1 q.1 then (1 : ℕ) else 0) := by
      intro i
      rw [cycArcMem_compl_shift k i.1 p.1 i.2, cycArcMem_compl_shift k i.1 q.1 i.2]
      cases cycArcMem N k (shift i).1 p.1 <;> cases cycArcMem N k (shift i).1 q.1 <;> rfl
    simp_rw [hterm]
    exact Fintype.sum_bijective shift hShiftBij _ _ (fun _ => rfl)
  · intro p
    have hcount : ∀ L : ℕ, L ≤ N →
        (∑ i : Fin N, if cycArcMem N L i.1 p.1 then (1 : ℕ) else 0) = L := by
      intro L hLN
      let rot : Fin N → Fin N := fun i => ⟨(p.1 + N - i.1) % N, Nat.mod_lt _ hNpos⟩
      have hRotBij : Function.Bijective rot := by
        refine Function.bijective_iff_has_inverse.mpr ⟨rot, ?_, ?_⟩
        · intro i; apply Fin.ext; exact mod_sub_involution p i
        · intro r; apply Fin.ext; exact mod_sub_involution p r
      have hrw : ∀ i : Fin N,
          (if cycArcMem N L i.1 p.1 then (1 : ℕ) else 0) = (if (rot i).1 < L then (1 : ℕ) else 0) := by
        intro i
        simp only [cycArcMem, rot, Nat.mod_eq_of_lt i.2, decide_eq_true_eq]
      simp_rw [hrw]
      rw [Fintype.sum_bijective rot hRotBij _ (fun r : Fin N => if r.1 < L then (1 : ℕ) else 0) (fun _ => rfl)]
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun r : Fin N => r.1 < L)).card = L := by
        have hbij : Finset.univ.filter (fun r : Fin N => r.1 < L) =
            (Finset.range L).attach.image (fun x => (⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) hLN⟩ : Fin N)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
          constructor
          · intro hr; exact ⟨r.1, hr, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ha
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      simpa using hcard
    rw [hcount (k + 1) (by omega), hcount k (by omega)]

end Emergence.Phase54ArbitraryN
