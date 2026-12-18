module

public import Emergence.Weighted

/-! Uncross minimizing cuts to establish coverage for the explicit R1/R2 domain. -/
@[expose] public section
namespace Emergence.Weighted
variable {p t b : Nat} (g : RTGraph p t b)

private theorem side_inter (A B : Finset (Fin p)) (U V : Finset (Fin b)) (v : Vertex t b) :
    g.side (A ∩ B) (U ∩ V) v = (g.side A U v && g.side B V v) := by
  cases v <;> simp [Graph.side]

private theorem side_union (A B : Finset (Fin p)) (U V : Finset (Fin b)) (v : Vertex t b) :
    g.side (A ∪ B) (U ∪ V) v = (g.side A U v || g.side B V v) := by
  cases v <;> simp [Graph.side]

private def cross (w : NNReal) (x y : Bool) := if x = y then 0 else w

private theorem uncross_edge (w : NNReal) (a b c d : Bool) :
    cross w (a && b) (c && d) + cross w (a || b) (c || d) ≤ cross w a c + cross w b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [cross]

theorem cut_submodular (A B : Finset (Fin p)) (U V : Finset (Fin b)) :
    g.cutWeight (A ∩ B) (U ∩ V) + g.cutWeight (A ∪ B) (U ∪ V) ≤
      g.cutWeight A U + g.cutWeight B V := by
  unfold Graph.cutWeight
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, side_inter, side_union]
    simp only [side_inter, side_union] at ih
    conv_lhs => rw [add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    exact add_le_add (uncross_edge e.weight _ _ _ _) ih

private theorem least_cut (A : Finset (Fin p)) :
    ∃ U, g.cutWeight A U = g.entropy A ∧
      ∀ V, g.cutWeight A V = g.entropy A → U.card ≤ V.card := by
  classical
  let P (n : Nat) := ∃ V : Finset (Fin b), g.cutWeight A V = g.entropy A ∧ V.card = n
  obtain ⟨V,hV⟩ := g.exists_min_cut A
  have ex : ∃ n, P n := ⟨V.card,V,hV,rfl⟩
  obtain ⟨U,hU,card⟩ := Nat.find_spec ex
  exact ⟨U,hU,fun V h => card ▸ Nat.find_min' ex ⟨V,h,rfl⟩⟩

private theorem nested {A B : Finset (Fin p)} {U V : Finset (Fin b)} (sub : A ⊆ B)
    (hU : g.cutWeight A U = g.entropy A) (hV : g.cutWeight B V = g.entropy B)
    (small : ∀ W, g.cutWeight A W = g.entropy A → U.card ≤ W.card) : U ⊆ V := by
  have h := cut_submodular g A B U V
  rw [Finset.inter_eq_left.mpr sub, Finset.union_eq_right.mpr sub, hU, hV] at h
  have key : g.cutWeight A (U ∩ V) ≤ g.entropy A := by
    exact le_of_add_le_add_right ((add_le_add (le_refl (g.cutWeight A (U ∩ V))) (g.entropy_le_cut B (U ∪ V))).trans h)
  have eq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (small _ (le_antisymm key (g.entropy_le_cut _ _)))
  exact eq ▸ Finset.inter_subset_right (s₁ := U) (s₂ := V)

theorem realizable_covered {I : Type} (L : I → Finset (Fin p)) :
    Covered g L (realizable L) := by
  classical
  choose bulk hmin least using fun i => least_cut g (L i)
  refine ⟨bulk,hmin,?_⟩
  rintro (v|v)
  · constructor
    · intro i j hi hj
      exact ⟨g.colour v, Finset.mem_inter.mpr ⟨of_decide_eq_true hi, of_decide_eq_true hj⟩⟩
    · intro i j hi hsub
      exact decide_eq_true (hsub (of_decide_eq_true hi))
  · constructor
    · intro i j hi hj
      by_contra! hempty
      have sub : L i ⊆ (L j)ᶜ := by
        intro c hc
        apply Finset.mem_compl.mpr
        intro hd
        have hne : (L i ∩ L j).Nonempty := ⟨c, Finset.mem_inter.mpr ⟨hc,hd⟩⟩
        simp [hempty] at hne
      have hc : g.cutWeight (L j)ᶜ (bulk j)ᶜ = g.entropy (L j)ᶜ := by
        rw [g.cutWeight_compl, g.entropy_compl, hmin]
      have hv := nested g sub (hmin i) hc (least i) (of_decide_eq_true hi)
      exact (Finset.mem_compl.mp hv) (of_decide_eq_true hj)
    · intro i j hi hsub
      exact decide_eq_true (nested g hsub (hmin i) (hmin j) (least i) (of_decide_eq_true hi))

end Emergence.Weighted
