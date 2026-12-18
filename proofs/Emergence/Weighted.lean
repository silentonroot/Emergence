module

public import Emergence.Contraction
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic

/-! Weighted contraction soundness, with an explicit condition for a restricted input domain. -/
@[expose] public section

namespace Emergence.Weighted

variable {I J : Type} [Fintype I] [Fintype J] {p t b : Nat}

def distance {W : Type} [AddCommMonoid W] (w : I → W) (x y : I → Bool) : W :=
  ∑ i, if x i = y i then 0 else w i

def pin (regions : I → Finset (Fin p)) (c : Fin p) : I → Bool :=
  fun i => decide (c ∈ regions i)

def word (g : RTGraph p t b) (regions : I → Finset (Fin p))
    (bulk : I → Finset (Fin b)) (v : Vertex t b) : I → Bool :=
  fun i => g.side (regions i) (bulk i) v

/-- At least one simultaneous choice of minimizing cuts uses only input words in D. -/
def Covered (g : RTGraph p t b) (regions : I → Finset (Fin p)) (D : (I → Bool) → Prop) :=
  ∃ bulk, (∀ i, g.cutWeight (regions i) (bulk i) = g.entropy (regions i)) ∧
    ∀ v, D (word g regions bulk v)

omit [Fintype I] in
theorem full_covered (g : RTGraph p t b) (regions : I → Finset (Fin p)) :
    Covered g regions (fun _ => True) := by
  choose bulk h using fun i => g.exists_min_cut (regions i)
  exact ⟨bulk, h, fun _ => trivial⟩

theorem cut_identity (g : RTGraph p t b) (regions : I → Finset (Fin p))
    (bulk : I → Finset (Fin b)) (w : I → NNReal) :
    ∑ i, w i * g.cutWeight (regions i) (bulk i) =
      (g.edges.map fun e => distance w (word g regions bulk e.left)
        (word g regions bulk e.right) * e.weight).sum := by
  unfold Graph.cutWeight
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    rw [distance, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : g.side (regions i) (bulk i) e.left = g.side (regions i) (bulk i) e.right <;>
      simp [word, h]

theorem sound_on (g : RTGraph p t b) (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (b' : J → NNReal) (D : (I → Bool) → Prop) (cover : Covered g L D)
    (f : (I → Bool) → J → Bool) (boundary : ∀ c, f (pin L c) = pin R c)
    (lip : ∀ x, D x → ∀ y, D y → distance b' (f x) (f y) ≤ distance a x y) :
    ∑ j, b' j * g.entropy (R j) ≤ ∑ i, a i * g.entropy (L i) := by
  obtain ⟨bulk, minimal, inD⟩ := cover
  let x := word g L bulk
  let mapped (j : J) := Finset.univ.filter fun v : Fin b => f (x (.inr v)) j = true
  have hm (v : Vertex t b) : word g R mapped v = f (x v) := by
    funext j
    cases v with
    | inl v => exact (congrFun (boundary (g.colour v)) j).symm
    | inr v => simp [word, Graph.side, mapped]
  calc
    _ ≤ ∑ j, b' j * g.cutWeight (R j) (mapped j) := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (g.entropy_le_cut _ _) zero_le
    _ ≤ ∑ i, a i * g.cutWeight (L i) (bulk i) := by
      rw [cut_identity, cut_identity]
      simp_rw [hm]
      induction g.edges with
      | nil => exact le_rfl
      | cons e es ih =>
        exact add_le_add (mul_le_mul_of_nonneg_right
          (lip _ (inD e.left) _ (inD e.right)) zero_le) ih
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [minimal]

theorem sound (g : RTGraph p t b) (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → NNReal) (b' : J → NNReal) (f : (I → Bool) → J → Bool)
    (pins : ∀ c, f (pin L c) = pin R c)
    (lip : ∀ x y, distance b' (f x) (f y) ≤ distance a x y) :
    ∑ j, b' j * g.entropy (R j) ≤ ∑ i, a i * g.entropy (L i) :=
  sound_on g L R a b' _ (full_covered g L) f pins (fun x _ y _ => lip x y)

theorem scale_iff (a : I → NNReal) (b' : J → NNReal) (u : I → NNReal) (v : J → NNReal)
    {k : NNReal} (hk : 0 < k) :
    (∑ j, (k * b' j) * v j ≤ ∑ i, (k * a i) * u i) ↔
      ∑ j, b' j * v j ≤ ∑ i, a i * u i := by
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_iff_right₀ hk

/-- One signed rational coefficient per entropy. Integer coefficients embed via Int.cast. -/
theorem rational_scale_iff (coeff : I → ℚ) (s : I → ℝ) {k : ℚ} (hk : 0 < k) :
    (0 ≤ ∑ i, ((k * coeff i : ℚ) : ℝ) * s i) ↔ 0 ≤ ∑ i, (coeff i : ℝ) * s i := by
  simp only [Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hk : (0 : ℝ) < k))

/-- R1 and R2 for the purified input regions in Hippeläinen, Definition 2.11. -/
def realizable (L : I → Finset (Fin p)) (x : I → Bool) : Prop :=
  (∀ i j, x i = true → x j = true → (L i ∩ L j).Nonempty) ∧
  (∀ i j, x i = true → L i ⊆ L j → x j = true)

end Emergence.Weighted
