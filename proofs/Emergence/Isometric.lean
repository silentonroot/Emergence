module

public import Emergence.Cube
public import Emergence.Realizable

/-! # Hamming-isometric domains and realizable-domain edge sufficiency

Every realizable domain `A(Q)` (defined by R1 and R2 in Hippeläinen, Definition 2.11)
is Hamming-isometric in `{0, 1}^I` whenever the input regions `L : I → Finset (Fin p)`
are distinct (`Function.Injective L`): any two distinct words `x, y ∈ A(Q)` admit a
single-bit step from `x` toward `y` that stays in `A(Q)`.

Consequently, for any nonnegative weight vector `a` and scale `k`, contraction along
single-bit edges inside `A(Q)` implies contraction on all pairs of `A(Q)`
(`realizable_edges_suffice`). In the terminology of Hippeläinen Lemma 2.12, the
irreducible pairs of `A(Q)` are precisely the Hamming-distance-1 edges of `A(Q)`. -/

@[expose] public section
namespace Emergence.Counts
open Weighted

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- A domain `D` on the Boolean cube is Hamming-isometric if every pair of distinct
points `x, y ∈ D` admits a single-bit flip from `x` toward `y` staying inside `D`. -/
def HammingIsometric (D : (I → Bool) → Prop) : Prop :=
  ∀ x, D x → ∀ y, D y → x ≠ y →
    ∃ i, x i ≠ y i ∧ D (Function.update x i (y i))

private def hammingCount (x y : I → Bool) : Nat :=
  (Finset.univ.filter fun i => x i ≠ y i).card

private theorem hammingCount_update_lt (x y : I → Bool) {i : I} (hi : x i ≠ y i) :
    hammingCount (Function.update x i (y i)) y < hammingCount x y := by
  unfold hammingCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hji : j = i
    · subst hji; simp at hj
    · simpa [Function.update_of_ne hji] using hj
  · intro heq
    have hmem : i ∈ Finset.univ.filter (fun j => x j ≠ y j) := by
      simp [hi]
    rw [← heq] at hmem
    simp at hmem

private theorem distance_update_step (a : I → Nat) (x y : I → Bool) {i : I} (hi : x i ≠ y i) :
    distance a x y = a i + distance a (Function.update x i (y i)) y := by
  unfold distance
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [ite_eq_right hi, Function.update_self, ↓reduceIte, Nat.zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [Function.update_of_ne hji]

/-- On any Hamming-isometric domain `D`, contraction along single-bit edges inside `D`
implies contraction on every pair of points in `D`. -/
theorem isometric_edges_suffice {D : (I → Bool) → Prop} (hiso : HammingIsometric D)
    (f : (I → Bool) → J → Nat) (a : I → Nat) (k : Nat)
    (edges : ∀ x, D x → ∀ i, D (Function.update x i (!(x i))) →
      l1 (f x) (f (Function.update x i (!(x i)))) ≤ k * a i)
    (x : I → Bool) (hx : D x) (y : I → Bool) (hy : D y) :
    l1 (f x) (f y) ≤ k * distance a x y := by
  suffices ∀ n x, D x → hammingCount x y = n → l1 (f x) (f y) ≤ k * distance a x y from
    this (hammingCount x y) x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hn
    by_cases hxy : x = y
    · subst hxy; simp [l1]
    · obtain ⟨i, hi, hz⟩ := hiso x hx y hy hxy
      have hflip : y i = !(x i) := by
        cases h1 : x i <;> cases h2 : y i <;> simp_all
      have hz' : D (Function.update x i (!(x i))) := hflip ▸ hz
      have hlt : hammingCount (Function.update x i (y i)) y < n :=
        hn ▸ hammingCount_update_lt x y hi
      have hrest := ih _ hlt (Function.update x i (y i)) hz rfl
      have hstep : l1 (f x) (f (Function.update x i (y i))) ≤ k * a i := by
        simpa [hflip] using edges x hx i hz'
      rw [distance_update_step a x y hi, Nat.mul_add]
      exact (l1_triangle _ _ _).trans (Nat.add_le_add hstep hrest)

/-- Every realizable domain `A(Q)` with distinct input regions is Hamming-isometric:
if `x ≰ y`, clear a 1-bit of `x \ y` of minimum region size; otherwise set a 1-bit of
`y \ x` of maximum region size. -/
theorem realizable_isometric {p : Nat} (L : I → Finset (Fin p)) (hL : Function.Injective L) :
    HammingIsometric (realizable L) := by
  intro x hx y hy hne
  let S1 := Finset.univ.filter fun i => x i = true ∧ y i = false
  by_cases hS1 : S1.Nonempty
  · obtain ⟨i, hiS1, hmin⟩ := Finset.exists_min_image S1 (fun j => (L j).card) hS1
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hiS1
    refine ⟨i, by simp [hiS1.1, hiS1.2], ?_, ?_⟩
    · intro a b ha hb
      have hxa : x a = true := by
        by_cases hai : a = i
        · subst hai; simp [hiS1.2] at ha
        · simpa [Function.update_of_ne hai] using ha
      have hxb : x b = true := by
        by_cases hbi : b = i
        · subst hbi; simp [hiS1.2] at hb
        · simpa [Function.update_of_ne hbi] using hb
      exact hx.1 a b hxa hxb
    · intro a b ha hsub
      have hai : a ≠ i := by
        intro h; subst h; simp [hiS1.2] at ha
      have hxa : x a = true := by simpa [Function.update_of_ne hai] using ha
      have hxb : x b = true := hx.2 a b hxa hsub
      by_cases hbi : b = i
      · subst hbi
        exfalso
        have hlt : (L a).card < (L b).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hai (hL heq)⟩)
        have hya : y a = true := by
          cases hya' : y a
          · have haS1 : a ∈ S1 := by simp [S1, hxa, hya']
            exact absurd (hmin a haS1) (Nat.not_le.mpr hlt)
          · rfl
        have hyb : y b = true := hy.2 a b hya hsub
        simp [hiS1.2] at hyb
      · simpa [Function.update_of_ne hbi] using hxb
  · have hle : ∀ j, x j = true → y j = true := by
      intro j hxj
      cases hyj : y j
      · exact False.elim (hS1 ⟨j, by simp [S1, hxj, hyj]⟩)
      · rfl
    let S2 := Finset.univ.filter fun i => x i = false ∧ y i = true
    have hS2 : S2.Nonempty := by
      by_contra h
      apply hne
      funext j
      cases hxj : x j <;> cases hyj : y j
      · rfl
      · exact False.elim (h ⟨j, by simp [S2, hxj, hyj]⟩)
      · have := hle j hxj; simp [hyj] at this
      · rfl
    obtain ⟨i, hiS2, hmax⟩ := Finset.exists_max_image S2 (fun j => (L j).card) hS2
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hiS2
    refine ⟨i, by simp [hiS2.1, hiS2.2], ?_, ?_⟩
    · intro a b ha hb
      have hya : y a = true := by
        by_cases hai : a = i
        · subst hai; exact hiS2.2
        · exact hle a (by simpa [Function.update_of_ne hai] using ha)
      have hyb : y b = true := by
        by_cases hbi : b = i
        · subst hbi; exact hiS2.2
        · exact hle b (by simpa [Function.update_of_ne hbi] using hb)
      exact hy.1 a b hya hyb
    · intro a b ha hsub
      by_cases hbi : b = i
      · subst hbi; simp [hiS2.2]
      · simp only [Function.update_of_ne hbi]
        by_cases hai : a = i
        · subst hai
          have hyb : y b = true := hy.2 a b hiS2.2 hsub
          have hlt : (L a).card < (L b).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hbi (hL heq).symm⟩)
          cases hxb : x b
          · have hbS2 : b ∈ S2 := by simp [S2, hxb, hyb]
            exact absurd (hmax b hbS2) (Nat.not_le.mpr hlt)
          · rfl
        · have hxa : x a = true := by simpa [Function.update_of_ne hai] using ha
          exact hx.2 a b hxa hsub

/-- On the realizable domain `A(Q)` of any inequality with distinct input regions,
contraction along single-bit edges inside `A(Q)` implies contraction on all pairs. -/
theorem realizable_edges_suffice {p : Nat} (L : I → Finset (Fin p)) (hL : Function.Injective L)
    (f : (I → Bool) → J → Nat) (a : I → Nat) (k : Nat)
    (edges : ∀ x, realizable L x → ∀ i, realizable L (Function.update x i (!(x i))) →
      l1 (f x) (f (Function.update x i (!(x i)))) ≤ k * a i)
    (x : I → Bool) (hx : realizable L x) (y : I → Bool) (hy : realizable L y) :
    l1 (f x) (f y) ≤ k * distance a x y :=
  isometric_edges_suffice (realizable_isometric L hL) f a k edges x hx y hy

end Emergence.Counts
