module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Emergence.Reconstruction

/-!
# EI-055: soundness of the disjunctive-Farkas certificate checker (cycle 14)

Self-contained (Mathlib imports only). Namespace `EI055CheckerSound`. Abstract: no certificate data.

Mirrors `experiments/EI-052-two-vertex-obstruction/check_cert.py` (V1) and
`experiments/EI-055-symmetry/check_cert_v2.py` (V2 references).

* `farkas_leaf` : exact Farkas leaf rule (rows `sg j * (a j ⬝ θ - b j) ≥ 0`, `θ ≥ 0`).
* Problem model: `Problem` (forms `L i p`, targets `r i`, side rows `E k ⬝ θ ≥ e k`, e.g. the
  "terminal edge = 0" rows of the Python checker when `terminal_edges` is false).
  `Realization θ := side rows ∧ ∀ i, (∀ p, r i ≤ L i p ⬝ θ) ∧ ∃ p, L i p ⬝ θ = r i`.
* Node system for the fixed list `F`: all rows `(i,p)` with sign `+1`, the fixed rows `F[k]` with
  sign `-1`, the side rows with sign `+1` (exactly the Python `system(fixed)`).
* `Cert` tree: `leaf` (multipliers; `yF` indexed by position in `F` like the Python list) |
  `branch i children` (one child per placement, child fixed list `F ++ [(i,p)]`) |
  `ref F0 σ gi g τ` (V2 reference to an already-verified fixed set `F0` through a symmetry).
* `valid_sound`, `checker_sound` (V1, context `[]`), `chain_sound`, `chain_checker_sound` (V2 with
  references to earlier entries of a verification chain), `symm_transport`, `symm_infeasible`.
* Negative/positive controls on a 2-row instance.
-/

namespace EI055CheckerSound

open Finset

/-- `a ⬝ θ`. -/
def dot {n : ℕ} (a θ : Fin n → ℚ) : ℚ := ∑ q, a q * θ q

/-- The exact Farkas condition checked at a leaf. -/
def FarkasCond {ι : Type} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℚ) (b sg y : ι → ℚ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ (∀ q, ∑ j, sg j * y j * a j q ≤ 0) ∧ 0 < ∑ j, sg j * y j * b j

/-- (1) Farkas leaf lemma. -/
theorem farkas_leaf {ι : Type} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℚ) (b sg y : ι → ℚ)
    (hy : ∀ j, 0 ≤ y j) (hcomb : ∀ q, ∑ j, sg j * y j * a j q ≤ 0)
    (hrhs : 0 < ∑ j, sg j * y j * b j) :
    ¬ ∃ θ : Fin n → ℚ, (∀ q, 0 ≤ θ q) ∧ ∀ j, 0 ≤ sg j * (dot (a j) θ - b j) := by
  rintro ⟨θ, hθ, hrow⟩
  have hnn : 0 ≤ ∑ j, y j * (sg j * (dot (a j) θ - b j)) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hy j) (hrow j))
  have e1 : ∀ j, y j * (sg j * (dot (a j) θ - b j))
      = (∑ q, θ q * (sg j * y j * a j q)) - sg j * y j * b j := by
    intro j
    have h : ∑ q, θ q * (sg j * y j * a j q) = y j * (sg j * dot (a j) θ) := by
      unfold dot
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    rw [h]; ring
  have e2 : ∑ j, ∑ q, θ q * (sg j * y j * a j q) = ∑ q, θ q * ∑ j, sg j * y j * a j q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun q _ => (Finset.mul_sum _ _ _).symm)
  have e3 : ∑ q, θ q * ∑ j, sg j * y j * a j q ≤ 0 :=
    Finset.sum_nonpos (fun q _ => by nlinarith [hθ q, hcomb q])
  rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_sub_distrib, e2] at hnn
  linarith

/-- Same lemma phrased with `FarkasCond`. -/
theorem farkas_leaf' {ι : Type} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℚ) (b sg y : ι → ℚ)
    (h : FarkasCond a b sg y) :
    ¬ ∃ θ : Fin n → ℚ, (∀ q, 0 ≤ θ q) ∧ ∀ j, 0 ≤ sg j * (dot (a j) θ - b j) :=
  farkas_leaf a b sg y h.1 h.2.1 h.2.2

/-! ## (2) Disjunctive problem, node systems, certificate trees -/

/-- Forms `L i p`, targets `r i`, side rows `E k ⬝ θ ≥ e k`. -/
structure Problem (n m : ℕ) (P κ : Type) where
  L : Fin m → P → Fin n → ℚ
  r : Fin m → ℚ
  E : κ → Fin n → ℚ
  e : κ → ℚ

variable {n m : ℕ} {P κ : Type} [Fintype P] [Fintype κ]

def Realization (Pr : Problem n m P κ) (θ : Fin n → ℚ) : Prop :=
  (∀ k, Pr.e k ≤ dot (Pr.E k) θ) ∧
    ∀ i, (∀ p, Pr.r i ≤ dot (Pr.L i p) θ) ∧ ∃ p, dot (Pr.L i p) θ = Pr.r i

/-- `θ` is a nonnegative realization in which every fixed pair of `F` is tight. -/
def NodeFeasible (Pr : Problem n m P κ) (F : List (Fin m × P)) (θ : Fin n → ℚ) : Prop :=
  (∀ q, 0 ≤ θ q) ∧ Realization Pr θ ∧ ∀ x ∈ F, dot (Pr.L x.1 x.2) θ = Pr.r x.1

/-- Row index of the node system for `F`. -/
abbrev Row (m : ℕ) (P κ : Type) (F : List (Fin m × P)) := (Fin m × P) ⊕ (Fin F.length ⊕ κ)

def rowA (Pr : Problem n m P κ) (F : List (Fin m × P)) : Row m P κ F → Fin n → ℚ
  | .inl x => Pr.L x.1 x.2
  | .inr (.inl k) => Pr.L (F.get k).1 (F.get k).2
  | .inr (.inr k) => Pr.E k

def rowB (Pr : Problem n m P κ) (F : List (Fin m × P)) : Row m P κ F → ℚ
  | .inl x => Pr.r x.1
  | .inr (.inl k) => Pr.r (F.get k).1
  | .inr (.inr k) => Pr.e k

def rowS (F : List (Fin m × P)) : Row m P κ F → ℚ
  | .inl _ => 1
  | .inr (.inl _) => -1
  | .inr (.inr _) => 1

def rowY (F : List (Fin m × P)) (yA : Fin m × P → ℚ) (yF : ℕ → ℚ) (yE : κ → ℚ) :
    Row m P κ F → ℚ
  | .inl x => yA x
  | .inr (.inl k) => yF k.val
  | .inr (.inr k) => yE k

/-- Symmetry data of a V2 reference: parameter permutation `σ` (θ ↦ θ ∘ σ⁻¹), bipartition
permutation `gi`, pair permutation `g` over `gi`, side-row permutation `τ`. -/
def IsSymmetry (Pr : Problem n m P κ) (σ : Equiv.Perm (Fin n)) (gi : Equiv.Perm (Fin m))
    (g : Equiv.Perm (Fin m × P)) (τ : Equiv.Perm κ) : Prop :=
  (∀ x, (g x).1 = gi x.1) ∧ (∀ i, Pr.r (gi i) = Pr.r i) ∧
    (∀ x q, Pr.L (g x).1 (g x).2 (σ q) = Pr.L x.1 x.2 q) ∧
    (∀ k q, Pr.E (τ k) (σ q) = Pr.E k q) ∧ (∀ k, Pr.e (τ k) = Pr.e k)

inductive Cert (n m : ℕ) (P κ : Type) : Type
  | leaf (yA : Fin m × P → ℚ) (yF : ℕ → ℚ) (yE : κ → ℚ)
  | branch (i : Fin m) (children : P → Cert n m P κ)
  | ref (F0 : List (Fin m × P)) (σ : Equiv.Perm (Fin n)) (gi : Equiv.Perm (Fin m))
      (g : Equiv.Perm (Fin m × P)) (τ : Equiv.Perm κ)

/-- The checker. `V` = fixed sets already verified infeasible (V1: `V = []`, so `ref` never passes). -/
def Valid (Pr : Problem n m P κ) (V : List (List (Fin m × P))) :
    List (Fin m × P) → Cert n m P κ → Prop
  | F, .leaf yA yF yE => FarkasCond (rowA Pr F) (rowB Pr F) (rowS F) (rowY F yA yF yE)
  | F, .branch i ch => (∀ x ∈ F, x.1 ≠ i) ∧ ∀ p, Valid Pr V (F ++ [(i, p)]) (ch p)
  | F, .ref F0 σ gi g τ =>
      F0 ∈ V ∧ IsSymmetry Pr σ gi g τ ∧ ∀ x, x ∈ F ↔ x ∈ F0.map g

/-! ## (3) Symmetry rule -/

omit [Fintype P] [Fintype κ] in
theorem symm_transport (Pr : Problem n m P κ) (σ : Equiv.Perm (Fin n)) (gi : Equiv.Perm (Fin m))
    (g : Equiv.Perm (Fin m × P)) (τ : Equiv.Perm κ) (hs : IsSymmetry Pr σ gi g τ)
    (F F0 : List (Fin m × P)) (hF : ∀ x, x ∈ F ↔ x ∈ F0.map g) (θ' : Fin n → ℚ)
    (h : NodeFeasible Pr F θ') : NodeFeasible Pr F0 (fun q => θ' (σ q)) := by
  obtain ⟨hg1, hr, hL, hE, he⟩ := hs
  obtain ⟨hθ, ⟨hside, hreal⟩, hfix⟩ := h
  have hdot : ∀ x : Fin m × P,
      dot (Pr.L x.1 x.2) (fun q => θ' (σ q)) = dot (Pr.L (g x).1 (g x).2) θ' := by
    intro x; unfold dot
    rw [← Equiv.sum_comp σ (fun q => Pr.L (g x).1 (g x).2 q * θ' q)]
    exact Finset.sum_congr rfl (fun q _ => by rw [hL])
  have hdotE : ∀ k, dot (Pr.E k) (fun q => θ' (σ q)) = dot (Pr.E (τ k)) θ' := by
    intro k; unfold dot
    rw [← Equiv.sum_comp σ (fun q => Pr.E (τ k) q * θ' q)]
    exact Finset.sum_congr rfl (fun q _ => by rw [hE])
  refine ⟨fun q => hθ (σ q), ⟨fun k => ?_, fun i => ⟨fun p => ?_, ?_⟩⟩, fun x hx => ?_⟩
  · rw [hdotE, ← he k]; exact hside (τ k)
  · rw [hdot (i, p), ← hr i, ← hg1 (i, p)]; exact (hreal _).1 _
  · obtain ⟨p', hp'⟩ := (hreal (gi i)).2
    obtain ⟨⟨i0, p0⟩, hx⟩ : ∃ x, g x = (gi i, p') := ⟨g.symm _, g.apply_symm_apply _⟩
    have hi0 : i0 = i := gi.injective (by rw [← hg1 (i0, p0), hx])
    subst hi0
    refine ⟨p0, ?_⟩
    rw [hdot (i0, p0), hx]
    exact hp'.trans (hr i0)
  · have hgx : g x ∈ F := (hF (g x)).2 (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [hdot x, hfix _ hgx, hg1 x, hr]

omit [Fintype P] [Fintype κ] in
theorem symm_infeasible (Pr : Problem n m P κ) (σ : Equiv.Perm (Fin n)) (gi : Equiv.Perm (Fin m))
    (g : Equiv.Perm (Fin m × P)) (τ : Equiv.Perm κ) (hs : IsSymmetry Pr σ gi g τ)
    (F F0 : List (Fin m × P)) (hF : ∀ x, x ∈ F ↔ x ∈ F0.map g)
    (h0 : ∀ θ, ¬ NodeFeasible Pr F0 θ) : ∀ θ, ¬ NodeFeasible Pr F θ :=
  fun θ' h => h0 _ (symm_transport Pr σ gi g τ hs F F0 hF θ' h)

/-! ## Soundness -/

theorem leaf_sound (Pr : Problem n m P κ) (F : List (Fin m × P)) (yA : Fin m × P → ℚ)
    (yF : ℕ → ℚ) (yE : κ → ℚ)
    (h : FarkasCond (rowA Pr F) (rowB Pr F) (rowS F) (rowY F yA yF yE)) :
    ∀ θ, ¬ NodeFeasible Pr F θ := by
  rintro θ ⟨hθ, ⟨hside, hreal⟩, hfix⟩
  refine farkas_leaf' _ _ _ _ h ⟨θ, hθ, ?_⟩
  rintro (x | k | k)
  · have := (hreal x.1).1 x.2
    simp only [rowS, rowA, rowB]; linarith
  · have := hfix _ (List.get_mem F k)
    simp only [rowS, rowA, rowB]; linarith
  · have := hside k
    simp only [rowS, rowA, rowB]; linarith

theorem valid_sound (Pr : Problem n m P κ) (V : List (List (Fin m × P)))
    (hV : ∀ F0 ∈ V, ∀ θ, ¬ NodeFeasible Pr F0 θ) :
    ∀ (t : Cert n m P κ) (F : List (Fin m × P)), Valid Pr V F t → ∀ θ, ¬ NodeFeasible Pr F θ := by
  intro t
  induction t with
  | leaf yA yF yE => intro F h; exact leaf_sound Pr F yA yF yE h
  | branch i ch ih =>
    intro F h θ hfe
    obtain ⟨p, hp⟩ := (hfe.2.1.2 i).2
    refine ih p (F ++ [(i, p)]) (h.2 p) θ ⟨hfe.1, hfe.2.1, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hfe.2.2 x hx
    · rw [List.mem_singleton.1 hx]; exact hp
  | ref F0 σ gi g τ =>
    intro F h
    exact symm_infeasible Pr σ gi g τ h.2.1 F F0 h.2.2 (hV F0 h.1)

/-- (2) V1 soundness: a valid plain tree at the root (nothing fixed) refutes every realization. -/
theorem checker_sound (Pr : Problem n m P κ) (t : Cert n m P κ) (h : Valid Pr [] [] t) :
    ¬ ∃ θ : Fin n → ℚ, (∀ q, 0 ≤ θ q) ∧ Realization Pr θ := by
  rintro ⟨θ, hθ, hR⟩
  exact valid_sound Pr [] (by simp) t [] h θ ⟨hθ, hR, by simp⟩

/-- V2: a chain of (fixed list, tree) entries, each checked with references only to earlier entries. -/
def ChainValid (Pr : Problem n m P κ) :
    List (List (Fin m × P)) → List (List (Fin m × P) × Cert n m P κ) → Prop
  | _, [] => True
  | V, (F, t) :: rest => Valid Pr V F t ∧ ChainValid Pr (F :: V) rest

theorem chain_sound (Pr : Problem n m P κ) :
    ∀ (Ls : List (List (Fin m × P) × Cert n m P κ)) (V : List (List (Fin m × P))),
      (∀ F0 ∈ V, ∀ θ, ¬ NodeFeasible Pr F0 θ) → ChainValid Pr V Ls →
        ∀ Ft ∈ Ls, ∀ θ, ¬ NodeFeasible Pr Ft.1 θ := by
  intro Ls
  induction Ls with
  | nil => intro V _ _ Ft hFt; simp at hFt
  | cons hd rest ih =>
    obtain ⟨F, t⟩ := hd
    intro V hV h Ft hFt
    have hF : ∀ θ, ¬ NodeFeasible Pr F θ := valid_sound Pr V hV t F h.1
    have hV' : ∀ F0 ∈ F :: V, ∀ θ, ¬ NodeFeasible Pr F0 θ := by
      intro F0 hF0
      rcases List.mem_cons.1 hF0 with rfl | hF0
      · exact hF
      · exact hV F0 hF0
    rcases List.mem_cons.1 hFt with rfl | hFt
    · exact hF
    · exact ih (F :: V) hV' h.2 Ft hFt

/-- V2 soundness: if a valid chain contains a root entry (nothing fixed), no realization exists. -/
theorem chain_checker_sound (Pr : Problem n m P κ) (Ls : List (List (Fin m × P) × Cert n m P κ))
    (h : ChainValid Pr [] Ls) (t : Cert n m P κ) (ht : ([], t) ∈ Ls) :
    ¬ ∃ θ : Fin n → ℚ, (∀ q, 0 ≤ θ q) ∧ Realization Pr θ := by
  rintro ⟨θ, hθ, hR⟩
  exact chain_sound Pr Ls [] (by simp) h _ ht θ ⟨hθ, hR, by simp⟩

/-! ## (4) Controls: rows `θ₀ ≥ 1` and `-θ₀ ≥ 0` -/

def ctlA : Fin 2 → Fin 1 → ℚ := ![![1], ![-1]]
def ctlB : Fin 2 → ℚ := ![1, 0]
def ctlS : Fin 2 → ℚ := ![1, 1]

theorem control_good : FarkasCond ctlA ctlB ctlS ![1, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro q; fin_cases q; norm_num [ctlA, ctlS, Fin.sum_univ_two]
  · norm_num [ctlB, ctlS, Fin.sum_univ_two]

theorem control_good_infeasible :
    ¬ ∃ θ : Fin 1 → ℚ, (∀ q, 0 ≤ θ q) ∧ ∀ j, 0 ≤ ctlS j * (dot (ctlA j) θ - ctlB j) :=
  farkas_leaf' _ _ _ _ control_good

/-- Negative control: `y = (2, 1)` gives combined coefficient `1 > 0`. -/
theorem control_bad : ¬ FarkasCond ctlA ctlB ctlS ![2, 1] := by
  rintro ⟨_, h2, _⟩
  have := h2 0
  norm_num [ctlA, ctlS, Fin.sum_univ_two] at this

/-- Negative control: a negative multiplier is rejected. -/
theorem control_bad_neg : ¬ FarkasCond ctlA ctlB ctlS ![-1, 0] := by
  rintro ⟨h1, _, _⟩
  have := h1 0
  norm_num at this

end EI055CheckerSound

end Emergence.Reconstruction
