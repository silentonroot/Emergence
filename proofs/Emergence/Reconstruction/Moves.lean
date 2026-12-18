module

public import Emergence.Graph
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Entropy-preserving moves (Phase 2, W3.1)

Two graph models are entropy equivalent when every region of parties has the same minimum
cut entropy. The moves below are standard for terminal cuts: degree-one deletion, series,
parallel, isolated vertex deletion, and Δ→Y (Goranci–Henzinger–Peng, arXiv:1702.01136v2,
Lemmas 5.1–5.2; Hernández-Cuenca–Hubeny–Rota, arXiv:2204.00075v1, Lemma 18). They are proved
here for every `RTGraph`, every colouring (repeated colours allowed) and every region.

The Y→Δ direction under the triangle inequality is the same statement read backwards. Star
weights a, b, c obey the triangle inequality exactly when they have the form P+R, P+Q, Q+R with
P, Q, R ≥ 0.

`quartet_equiv` shows that the star/quartet tie pair F1 from the Phase 2 ledger is the case P = 0
of Δ→Y. -/
@[expose] public section

namespace Emergence.Reconstruction

open Emergence

variable {p t b : Nat}

/-- Entropy equivalence on a common set of parties. Terminal and bulk counts may differ. -/
def EntropyEquiv {t₁ b₁ t₂ b₂ : Nat} (g : RTGraph p t₁ b₁) (h : RTGraph p t₂ b₂) : Prop :=
  ∀ X : Finset (Fin p), g.entropy X = h.entropy X

theorem EntropyEquiv.refl {t b : Nat} (g : RTGraph p t b) : EntropyEquiv g g := fun _ => rfl

theorem EntropyEquiv.symm {t₁ b₁ t₂ b₂ : Nat} {g : RTGraph p t₁ b₁} {h : RTGraph p t₂ b₂}
    (e : EntropyEquiv g h) : EntropyEquiv h g := fun X => (e X).symm

theorem EntropyEquiv.trans {t₁ b₁ t₂ b₂ t₃ b₃ : Nat} {g : RTGraph p t₁ b₁}
    {h : RTGraph p t₂ b₂} {k : RTGraph p t₃ b₃} (e : EntropyEquiv g h) (f : EntropyEquiv h k) :
    EntropyEquiv g k := fun X => (e X).trans (f X)

/-- Cut simulation in both directions forces equal entropy. -/
theorem entropy_eq_of_sim {t₁ b₁ t₂ b₂ : Nat} (g : RTGraph p t₁ b₁) (h : RTGraph p t₂ b₂)
    (X : Finset (Fin p))
    (h₁ : ∀ B, ∃ B', h.cutWeight X B' ≤ g.cutWeight X B)
    (h₂ : ∀ B', ∃ B, g.cutWeight X B ≤ h.cutWeight X B') :
    g.entropy X = h.entropy X := by
  apply le_antisymm
  · obtain ⟨B', hB'⟩ := h.exists_min_cut X
    obtain ⟨B, hB⟩ := h₂ B'
    exact (g.entropy_le_cut X B).trans (hB.trans hB'.le)
  · obtain ⟨B, hB⟩ := g.exists_min_cut X
    obtain ⟨B', hB'⟩ := h₁ B
    exact (h.entropy_le_cut X B').trans (hB'.trans hB.le)

/-- One-sided simulation: if every cut of g is matched or beaten by a cut of h, then
S_h(X) ≤ S_g(X). -/
theorem entropy_le_of_sim {t₁ b₁ t₂ b₂ : Nat} (g : RTGraph p t₁ b₁) (h : RTGraph p t₂ b₂)
    (X : Finset (Fin p)) (h₁ : ∀ B, ∃ B', h.cutWeight X B' ≤ g.cutWeight X B) :
    h.entropy X ≤ g.entropy X := by
  obtain ⟨B, hB⟩ := g.exists_min_cut X
  obtain ⟨B', hB'⟩ := h₁ B
  exact (h.entropy_le_cut X B').trans (hB'.trans hB.le)

/-! ## Edge terms -/

/-- The side of a vertex depends only on the colouring. -/
def sd (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b)) : Vertex t b → Bool
  | .inl v => decide (c v ∈ X)
  | .inr v => decide (v ∈ B)

/-- Contribution of one edge to a cut. -/
def term (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (e : Edge t b NNReal) : NNReal :=
  if sd c X B e.left = sd c X B e.right then 0 else e.weight

theorem side_eq (g : RTGraph p t b) (X : Finset (Fin p)) (B : Finset (Fin b)) (v : Vertex t b) :
    g.side X B v = sd g.colour X B v := by
  cases v <;> rfl

theorem cutWeight_eq (c : Fin t → Fin p) (es : List (Edge t b NNReal)) (X : Finset (Fin p))
    (B : Finset (Fin b)) :
    (⟨c, es⟩ : RTGraph p t b).cutWeight X B = (es.map (term c X B)).sum := by
  unfold Graph.cutWeight term
  simp only [side_eq]

/-- Graphs with the same cut function for every region and bulk set are equivalent. -/
theorem equiv_of_cut_eq (c : Fin t → Fin p) (es es' : List (Edge t b NNReal))
    (h : ∀ X B, (es.map (term c X B)).sum = (es'.map (term c X B)).sum) :
    EntropyEquiv (⟨c, es⟩ : RTGraph p t b) ⟨c, es'⟩ := by
  intro X
  refine entropy_eq_of_sim _ _ X (fun B => ⟨B, ?_⟩) (fun B => ⟨B, ?_⟩) <;>
    simp [cutWeight_eq, h]

theorem term_flip (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (u v : Vertex t b) (w : NNReal) : term c X B ⟨u, v, w⟩ = term c X B ⟨v, u, w⟩ := by
  unfold term
  simp only [eq_comm]

/-- Reversing the orientation of one edge. -/
theorem flip_equiv (c : Fin t → Fin p) (u v : Vertex t b) (x : NNReal)
    (es : List (Edge t b NNReal)) :
    EntropyEquiv (⟨c, ⟨u, v, x⟩ :: es⟩ : RTGraph p t b) ⟨c, ⟨v, u, x⟩ :: es⟩ :=
  equiv_of_cut_eq c _ _ fun X B => by simp only [List.map_cons, List.sum_cons, term_flip]

/-! ## Moving one bulk vertex -/

/-- Put bulk vertex `i` on side `s`, leaving every other bulk vertex in place. -/
def setTo (B : Finset (Fin b)) (i : Fin b) (s : Bool) : Finset (Fin b) :=
  if s then insert i B else B.erase i

theorem sd_setTo_self (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (i : Fin b) (s : Bool) : sd c X (setTo B i s) (.inr i) = s := by
  cases s <;> simp [sd, setTo]

theorem sd_setTo_ne (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (i : Fin b) (s : Bool) {v : Vertex t b} (hv : v ≠ .inr i) :
    sd c X (setTo B i s) v = sd c X B v := by
  cases v with
  | inl v => rfl
  | inr j =>
    have hj : j ≠ i := fun h => hv (h ▸ rfl)
    cases s <;> simp [sd, setTo, hj]

/-- No edge of the list meets bulk vertex `i`. -/
def Avoids (i : Fin b) (es : List (Edge t b NNReal)) : Prop :=
  ∀ e ∈ es, e.left ≠ .inr i ∧ e.right ≠ .inr i

theorem sum_setTo (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b)) (i : Fin b)
    (s : Bool) {es : List (Edge t b NNReal)} (h : Avoids i es) :
    (es.map (term c X (setTo B i s))).sum = (es.map (term c X B)).sum := by
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨hl, hr⟩ := h e he
  simp only [term, sd_setTo_ne c X B i s hl, sd_setTo_ne c X B i s hr]

/-! ## The moves -/

/-- Reordering the edge list. -/
theorem perm_equiv (c : Fin t → Fin p) {es es' : List (Edge t b NNReal)} (h : es.Perm es') :
    EntropyEquiv (⟨c, es⟩ : RTGraph p t b) ⟨c, es'⟩ :=
  equiv_of_cut_eq c es es' fun _ _ => (h.map _).sum_eq

/-- Deleting an edge of weight zero. -/
theorem zero_equiv (c : Fin t → Fin p) (u v : Vertex t b) (es : List (Edge t b NNReal)) :
    EntropyEquiv (⟨c, ⟨u, v, 0⟩ :: es⟩ : RTGraph p t b) ⟨c, es⟩ :=
  equiv_of_cut_eq c _ _ fun _ _ => by simp [term]

/-- Merging two parallel edges into one edge carrying the sum of their weights. -/
theorem parallel_equiv (c : Fin t → Fin p) (u v : Vertex t b) (x y : NNReal)
    (es : List (Edge t b NNReal)) :
    EntropyEquiv (⟨c, ⟨u, v, x⟩ :: ⟨u, v, y⟩ :: es⟩ : RTGraph p t b) ⟨c, ⟨u, v, x + y⟩ :: es⟩ :=
  equiv_of_cut_eq c _ _ fun X B => by
    simp only [List.map_cons, List.sum_cons, term]
    split_ifs <;> simp [add_assoc]

/-- Deleting an edge to a bulk vertex `i` that meets no other edge. -/
theorem pendant_equiv (c : Fin t → Fin p) (u : Vertex t b) (i : Fin b) (x : NNReal)
    (es : List (Edge t b NNReal)) (hu : u ≠ .inr i) (h : Avoids i es) :
    EntropyEquiv (⟨c, ⟨u, .inr i, x⟩ :: es⟩ : RTGraph p t b) ⟨c, es⟩ := by
  intro X
  refine entropy_eq_of_sim _ _ X (fun B => ⟨B, ?_⟩) (fun B => ⟨setTo B i (sd c X B u), ?_⟩)
  · simp [cutWeight_eq]
  · simp [cutWeight_eq, term, sd_setTo_self, sd_setTo_ne c X B i _ hu, sum_setTo c X B i _ h]

theorem series_le (a x y : Bool) (α β : NNReal) :
    (if a = y then 0 else min α β) ≤
      (if a = x then 0 else α) + (if x = y then 0 else β) := by
  cases a <;> cases x <;> cases y <;> simp

theorem series_eq (a y : Bool) (α β : NNReal) :
    (if a = (if α ≤ β then y else a) then 0 else α) +
      (if (if α ≤ β then y else a) = y then 0 else β) =
      (if a = y then 0 else min α β) := by
  by_cases hαβ : α ≤ β
  · cases a <;> cases y <;> simp [hαβ]
  · have hβα := le_of_lt (not_le.mp hαβ)
    cases a <;> cases y <;> simp [hαβ, hβα]

/-- Suppressing a bulk vertex `i` of degree two, with weights α and β. The replacement edge
has weight `min α β`. The neighbours may be terminals or bulk vertices. -/
theorem series_equiv (c : Fin t → Fin p) (u v : Vertex t b) (i : Fin b) (α β : NNReal)
    (es : List (Edge t b NNReal)) (hu : u ≠ .inr i) (hv : v ≠ .inr i) (h : Avoids i es) :
    EntropyEquiv (⟨c, ⟨u, .inr i, α⟩ :: ⟨.inr i, v, β⟩ :: es⟩ : RTGraph p t b)
      ⟨c, ⟨u, v, min α β⟩ :: es⟩ := by
  intro X
  refine entropy_eq_of_sim _ _ X (fun B => ⟨B, ?_⟩)
    (fun B => ⟨setTo B i (if α ≤ β then sd c X B v else sd c X B u), ?_⟩)
  · simp only [cutWeight_eq, List.map_cons, List.sum_cons, term, ← add_assoc]
    exact add_le_add_left (series_le _ _ _ α β) _
  · simp only [cutWeight_eq, List.map_cons, List.sum_cons, term, sd_setTo_self,
      sd_setTo_ne c X B i _ hu, sd_setTo_ne c X B i _ hv, sum_setTo c X B i _ h, ← add_assoc]
    rw [series_eq]

/-- Majority of three sides. -/
def maj (a b c : Bool) : Bool := (a && b) || (b && c) || (a && c)

theorem delta_eq (a b c : Bool) (P Q R : NNReal) :
    (if a = maj a b c then 0 else P + R) + (if b = maj a b c then 0 else P + Q) +
      (if c = maj a b c then 0 else Q + R) =
    (if a = b then 0 else P) + (if b = c then 0 else Q) + (if a = c then 0 else R) := by
  cases a <;> cases b <;> cases c <;> simp [maj]

theorem delta_le (a b c x : Bool) (P Q R : NNReal) :
    (if a = b then 0 else P) + (if b = c then 0 else Q) + (if a = c then 0 else R) ≤
    (if a = x then 0 else P + R) + (if b = x then 0 else P + Q) +
      (if c = x then 0 else Q + R) := by
  rw [← NNReal.coe_le_coe]
  have := P.coe_nonneg; have := Q.coe_nonneg; have := R.coe_nonneg
  cases a <;> cases b <;> cases c <;> cases x <;> simp <;> linarith

/-- Δ→Y: a triangle on u, v, w with weights P (uv), Q (vw), R (uw) is replaced by a star at a
fresh bulk vertex `i` with weights P+R, P+Q, Q+R. No condition on P, Q, R is needed. -/
theorem delta_equiv (c : Fin t → Fin p) (u v w : Vertex t b) (i : Fin b) (P Q R : NNReal)
    (es : List (Edge t b NNReal)) (hu : u ≠ .inr i) (hv : v ≠ .inr i) (hw : w ≠ .inr i)
    (h : Avoids i es) :
    EntropyEquiv (⟨c, ⟨u, v, P⟩ :: ⟨v, w, Q⟩ :: ⟨u, w, R⟩ :: es⟩ : RTGraph p t b)
      ⟨c, ⟨u, .inr i, P + R⟩ :: ⟨v, .inr i, P + Q⟩ :: ⟨w, .inr i, Q + R⟩ :: es⟩ := by
  intro X
  refine entropy_eq_of_sim _ _ X
    (fun B => ⟨setTo B i (maj (sd c X B u) (sd c X B v) (sd c X B w)), ?_⟩)
    (fun B => ⟨B, ?_⟩)
  · simp only [cutWeight_eq, List.map_cons, List.sum_cons, term, sd_setTo_self,
      sd_setTo_ne c X B i _ hu, sd_setTo_ne c X B i _ hv, sd_setTo_ne c X B i _ hw,
      sum_setTo c X B i _ h, ← add_assoc]
    rw [delta_eq]
  · simp only [cutWeight_eq, List.map_cons, List.sum_cons, term, ← add_assoc]
    exact add_le_add_left (delta_le _ _ _ _ P Q R) _

/-! ## Isolated bulk vertices -/

def liftV : Vertex t b → Vertex t (b + 1)
  | .inl v => .inl v
  | .inr j => .inr j.castSucc

def liftE (e : Edge t b NNReal) : Edge t (b + 1) NNReal := ⟨liftV e.left, liftV e.right, e.weight⟩

/-- The same graph with one extra isolated bulk vertex. -/
def lift (g : RTGraph p t b) : RTGraph p t (b + 1) := ⟨g.colour, g.edges.map liftE⟩

theorem sd_lift_map (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (v : Vertex t b) : sd c X (B.map Fin.castSuccEmb) (liftV v) = sd c X B v := by
  cases v <;> simp [sd, liftV]

theorem sd_lift_filter (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin (b + 1)))
    (v : Vertex t b) :
    sd c X B (liftV v) = sd c X (Finset.univ.filter fun j => j.castSucc ∈ B) v := by
  cases v <;> simp [sd, liftV]

theorem term_lift_map (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin b))
    (e : Edge t b NNReal) : term c X (B.map Fin.castSuccEmb) (liftE e) = term c X B e := by
  simp only [term, liftE, sd_lift_map]

theorem term_lift_filter (c : Fin t → Fin p) (X : Finset (Fin p)) (B : Finset (Fin (b + 1)))
    (e : Edge t b NNReal) :
    term c X B (liftE e) = term c X (Finset.univ.filter fun j => j.castSucc ∈ B) e := by
  simp only [term, liftE, sd_lift_filter]

/-- Adding or deleting an isolated bulk vertex. -/
theorem lift_equiv (g : RTGraph p t b) : EntropyEquiv g (lift g) := by
  obtain ⟨c, es⟩ := g
  intro X
  refine entropy_eq_of_sim _ _ X (fun B => ⟨B.map Fin.castSuccEmb, ?_⟩)
    (fun B => ⟨Finset.univ.filter fun j => j.castSucc ∈ B, ?_⟩)
  · simp only [lift, cutWeight_eq, List.map_map, Function.comp_def, term_lift_map, le_refl]
  · simp only [lift, cutWeight_eq, List.map_map, Function.comp_def, term_lift_filter, le_refl]

/-! ## Renaming bulk vertices -/

def relabelV (σ : Fin b ≃ Fin b) : Vertex t b → Vertex t b
  | .inl v => .inl v
  | .inr j => .inr (σ j)

def relabelE (σ : Fin b ≃ Fin b) (e : Edge t b NNReal) : Edge t b NNReal :=
  ⟨relabelV σ e.left, relabelV σ e.right, e.weight⟩

/-- The same graph with bulk vertices renamed by σ. -/
def relabel (σ : Fin b ≃ Fin b) (g : RTGraph p t b) : RTGraph p t b :=
  ⟨g.colour, g.edges.map (relabelE σ)⟩

theorem term_relabel (σ : Fin b ≃ Fin b) (c : Fin t → Fin p) (X : Finset (Fin p))
    (B : Finset (Fin b)) (e : Edge t b NNReal) :
    term c X B (relabelE σ e) = term c X (B.map σ.symm.toEmbedding) e := by
  have hv (v : Vertex t b) : sd c X B (relabelV σ v) = sd c X (B.map σ.symm.toEmbedding) v := by
    cases v <;> simp [sd, relabelV]
  simp only [term, relabelE, hv]

/-- Renaming bulk vertices preserves entropy. -/
theorem relabel_equiv (σ : Fin b ≃ Fin b) (g : RTGraph p t b) : EntropyEquiv g (relabel σ g) := by
  obtain ⟨c, es⟩ := g
  intro X
  refine entropy_eq_of_sim _ _ X (fun B => ⟨B.map σ.toEmbedding, ?_⟩)
    (fun B => ⟨B.map σ.symm.toEmbedding, ?_⟩)
  · have hB : (B.map σ.toEmbedding).map σ.symm.toEmbedding = B := by ext; simp
    simp only [relabel, cutWeight_eq, List.map_map, Function.comp_def, term_relabel, hB, le_refl]
  · simp only [relabel, cutWeight_eq, List.map_map, Function.comp_def, term_relabel, le_refl]

/-! ## Instances -/

/-- A terminal triangle with no bulk vertex is equivalent to a star with one bulk vertex. -/
theorem triangle_star (c : Fin 3 → Fin p) (P Q R : NNReal) :
    EntropyEquiv (⟨c, [⟨.inl 0, .inl 1, P⟩, ⟨.inl 1, .inl 2, Q⟩, ⟨.inl 0, .inl 2, R⟩]⟩ :
        RTGraph p 3 0)
      (⟨c, [⟨.inl 0, .inr 0, P + R⟩, ⟨.inl 1, .inr 0, P + Q⟩, ⟨.inl 2, .inr 0, Q + R⟩]⟩ :
        RTGraph p 3 1) :=
  (lift_equiv _).trans
    (delta_equiv c (.inl 0) (.inl 1) (.inl 2) 0 P Q R [] (by simp) (by simp) (by simp)
      (by simp [Avoids]))

/-- Star with leaf weights a, b, c, d on the four parties A, B, C, D, which may include the
purifier. -/
def star4 (a b c d : NNReal) : RTGraph 4 4 1 :=
  ⟨id, [⟨.inl 0, .inr 0, a⟩, ⟨.inl 1, .inr 0, b⟩, ⟨.inl 2, .inr 0, c⟩, ⟨.inl 3, .inr 0, d⟩]⟩

/-- Quartet tree AB|CD: bulk vertex 1 joins A and B, bulk vertex 0 joins C and D, and the
internal edge has weight w. -/
def quartet (a b c d w : NNReal) : RTGraph 4 4 2 :=
  ⟨id, [⟨.inl 0, .inr 1, a⟩, ⟨.inl 1, .inr 1, b⟩, ⟨.inr 1, .inr 0, w⟩,
    ⟨.inl 2, .inr 0, c⟩, ⟨.inl 3, .inr 0, d⟩]⟩

/-- F1. The star and the quartet with internal weight a+b are entropy equivalent for all
nonnegative weights. The proof is Δ→Y applied to the triangle A, B, centre with P = 0.
For positive leaf weights the trees are not isomorphic: the star has one interior vertex of
degree four and the quartet has two of degree three. With zero weights they can coincide after
zero-edge deletion. This remark is not formalized. -/
theorem quartet_equiv (a b c d : NNReal) : EntropyEquiv (star4 a b c d) (quartet a b c d (a + b)) := by
  have hl : lift (star4 a b c d) =
      ⟨id, [⟨.inl 0, .inr 0, a⟩, ⟨.inl 1, .inr 0, b⟩, ⟨.inl 2, .inr 0, c⟩,
        ⟨.inl 3, .inr 0, d⟩]⟩ := rfl
  let u : Vertex 4 2 := .inl 0
  let v : Vertex 4 2 := .inl 1
  let w : Vertex 4 2 := .inr 0
  let rest : List (Edge 4 2 NNReal) := [⟨.inl 2, .inr 0, c⟩, ⟨.inl 3, .inr 0, d⟩]
  have h0 : EntropyEquiv (⟨id, ⟨u, w, a⟩ :: ⟨v, w, b⟩ :: rest⟩ : RTGraph 4 4 2)
      ⟨id, ⟨u, v, 0⟩ :: ⟨v, w, b⟩ :: ⟨u, w, a⟩ :: rest⟩ :=
    ((perm_equiv id (List.Perm.swap _ _ _)).trans (zero_equiv id u v _).symm)
  have hΔ := delta_equiv id u v w 1 0 b a rest (by simp [u]) (by simp [v]) (by simp [w])
    (by simp [Avoids, rest])
  have hfin : EntropyEquiv
      (⟨id, ⟨u, .inr 1, 0 + a⟩ :: ⟨v, .inr 1, 0 + b⟩ :: ⟨w, .inr 1, b + a⟩ :: rest⟩ :
        RTGraph 4 4 2) (quartet a b c d (a + b)) :=
    equiv_of_cut_eq id _ _ fun X B => by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, zero_add,
        term_flip id X B w (.inr 1), add_comm b a]
      rfl
  exact ((lift_equiv _).trans (hl ▸ h0)).trans (hΔ.trans hfin)

/-- The symmetric tie: internal weight c+d. -/
theorem quartet_equiv' (a b c d : NNReal) :
    EntropyEquiv (star4 a b c d) (quartet a b c d (c + d)) := by
  have hl : lift (star4 a b c d) =
      ⟨id, [⟨.inl 0, .inr 0, a⟩, ⟨.inl 1, .inr 0, b⟩, ⟨.inl 2, .inr 0, c⟩,
        ⟨.inl 3, .inr 0, d⟩]⟩ := rfl
  let u : Vertex 4 2 := .inl 2
  let v : Vertex 4 2 := .inl 3
  let w : Vertex 4 2 := .inr 0
  let rest : List (Edge 4 2 NNReal) := [⟨.inl 0, .inr 0, a⟩, ⟨.inl 1, .inr 0, b⟩]
  have h0 : EntropyEquiv (lift (star4 a b c d))
      (⟨id, ⟨u, v, 0⟩ :: ⟨v, w, d⟩ :: ⟨u, w, c⟩ :: rest⟩ : RTGraph 4 4 2) := by
    rw [hl]
    refine equiv_of_cut_eq id _ _ fun X B => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp only [u, v, w, rest, term, ite_self, add_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  have hΔ := delta_equiv id u v w 1 0 d c rest (by simp [u]) (by simp [v]) (by simp [w])
    (by simp [Avoids, rest])
  have hσ := relabel_equiv (Equiv.swap (0 : Fin 2) 1)
    (⟨id, ⟨u, .inr 1, 0 + c⟩ :: ⟨v, .inr 1, 0 + d⟩ :: ⟨w, .inr 1, d + c⟩ :: rest⟩ :
      RTGraph 4 4 2)
  have hfin : EntropyEquiv (relabel (Equiv.swap (0 : Fin 2) 1)
      (⟨id, ⟨u, .inr 1, 0 + c⟩ :: ⟨v, .inr 1, 0 + d⟩ :: ⟨w, .inr 1, d + c⟩ :: rest⟩ :
        RTGraph 4 4 2)) (quartet a b c d (c + d)) := by
    refine equiv_of_cut_eq id _ _ fun X B => ?_
    simp only [rest, u, v, w, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, relabelE, relabelV, Equiv.swap_apply_left, Equiv.swap_apply_right,
      zero_add, add_zero, add_comm d c]
    ring
  exact (lift_equiv _).trans (h0.trans (hΔ.trans (hσ.trans hfin)))

/-- F1 as stated in the Phase 2 ledger: the internal weight is the tie value
`min (a+b) (c+d)`. -/
theorem star_quartet_tie (a b c d : NNReal) :
    EntropyEquiv (star4 a b c d) (quartet a b c d (min (a + b) (c + d))) := by
  rcases le_total (a + b) (c + d) with h | h
  · rw [min_eq_left h]; exact quartet_equiv a b c d
  · rw [min_eq_right h]; exact quartet_equiv' a b c d

/-- Every quartet is bounded above by the star: put both bulk vertices on the star centre's side. -/
theorem quartet_le_star (a b c d w : NNReal) (X : Finset (Fin 4)) :
    (quartet a b c d w).entropy X ≤ (star4 a b c d).entropy X := by
  refine entropy_le_of_sim _ _ X fun B => ⟨if (0 : Fin 1) ∈ B then {0, 1} else ∅, ?_⟩
  simp only [star4, quartet, cutWeight_eq]
  by_cases h0 : (0 : Fin 1) ∈ B <;> simp [term, sd, h0]

/-- Quartet entropy is monotone in the internal weight. -/
theorem quartet_mono (a b c d : NNReal) {w w' : NNReal} (hw : w' ≤ w) (X : Finset (Fin 4)) :
    (quartet a b c d w').entropy X ≤ (quartet a b c d w).entropy X := by
  refine entropy_le_of_sim _ _ X fun B => ⟨B, ?_⟩
  simp only [quartet, cutWeight_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  gcongr
  unfold term
  split_ifs <;> simp [hw]

/-- The star's AB entropy is at least min(a+b, c+d). -/
theorem star_AB (a b c d : NNReal) : min (a + b) (c + d) ≤ (star4 a b c d).entropy {0, 1} := by
  obtain ⟨B, hB⟩ := (star4 a b c d).exists_min_cut {0, 1}
  rw [← hB]
  simp only [star4, cutWeight_eq]
  by_cases h0 : (0 : Fin 1) ∈ B <;> simp [term, sd, h0]

/-- The quartet's AB entropy is at most its internal weight. -/
theorem quartet_AB (a b c d w : NNReal) : (quartet a b c d w).entropy {0, 1} ≤ w := by
  refine ((quartet a b c d w).entropy_le_cut _ {1}).trans (le_of_eq ?_)
  simp only [quartet, cutWeight_eq]
  simp [term, sd]

/-- F1 sharpened: the quartet is entropy equivalent to the star exactly when its internal
weight is at least the tie value min(a+b, c+d), for all nonnegative weights. -/
theorem star_quartet_iff (a b c d w : NNReal) :
    EntropyEquiv (star4 a b c d) (quartet a b c d w) ↔ min (a + b) (c + d) ≤ w := by
  constructor
  · intro h
    exact (star_AB a b c d).trans ((h {0, 1}) ▸ quartet_AB a b c d w)
  · intro hw X
    apply le_antisymm
    · calc (star4 a b c d).entropy X
          = (quartet a b c d (min (a + b) (c + d))).entropy X := star_quartet_tie a b c d X
        _ ≤ (quartet a b c d w).entropy X := quartet_mono a b c d hw X
    · exact quartet_le_star a b c d w X

/-- Negative control, as an instance of `star_quartet_iff`: with unit leaves and internal
weight 1 < min(2, 2) the pair is not equivalent. -/
theorem tie_needed : ¬ EntropyEquiv (star4 1 1 1 1) (quartet 1 1 1 1 1) := by
  rw [star_quartet_iff]
  norm_num

end Emergence.Reconstruction
