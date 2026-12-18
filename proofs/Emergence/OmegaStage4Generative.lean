module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.UniformField
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Project Ω Stage 4 — Generative Laws, Bornological `BQEnd`, Transformation Algebra & Phase XL

Machine-checked Lean 4.36 formalization (`Emergence.OmegaStage4Generative`) of four theorem groups
from Project Ω Stage 4 and Emergence Phase XL (strictly discharging all 8 pre-promotion audit
requirements):

1. **Section 1 — Exact Foundations of `BQEnd(G, B)` (Audit Points 3 & 4):**
   - `GroupBornologyIdeal G` vs `CoveringGroupBornology G` (`singleton_mem`).
   - `BQMap G B` (bornologous + uniformly bounded additive defect), `BQEnd G B` with full
     `Ring (BQEnd G B)` instance.
   - `bqEnd_subsingleton_iff`: `Subsingleton (BQEnd G B) ↔ Set.univ ∈ B.sets`.
   - `bqEnd_natCast_eq_zero_iff`: `(n : BQEnd G B) = 0 ↔ Set.range (fun x : G => n • x) ∈ B.sets`.
   - `torsionFree_covering_char_prime`: For every prime `p`, constructs a **covering** group
     bornology on the **torsion-free** group `ℕ →₀ ℤ` whose `BQEnd` ring is nontrivial (`1 ≠ 0`)
     and has exact prime characteristic `p` (`(p : BQEnd) = 0` and `∀ k, 0 < k → k < p → (k : BQEnd) ≠ 0`).
   - `aut_not_bornologous_breaks_congruence`: Constructive counterexample on `ℤ × ℤ` showing an
     exact group automorphism breaks left congruence when bornologicity is omitted.
   - `bqEnd_Z2_noncomm`: Explicit non-commutativity of `BQEnd (ℤ × ℤ) supBornZ2`.

2. **Section 2 — Exact Closure-Descent Iff, `Φ ∘ T_cl = T_sub ∘ Φ` & Genuine Non-Commutation (Audit Points 1, 2, 6):**
   - `pointwise_closure_descent_iff`: Exact iff characterization of pointwise closure descent
     `∀ x₁ x₂, τX* x₁ x₂ ↔ τY* (π x₁) (π x₂)` as `(ker π ⊆ τX*) ∧ (target-edge lifting to τX*)`.
   - `edge_lifting_alone_insufficient`: Explicit 4-point counterexample `Fin 4 → Fin 3`.
   - `tolBornology_closure_comm`: Exact equality `tolBornology (directedTolClosure T) =
     subgroupClosure (tolBornology T)` for EVERY directed family of translation-invariant
     tolerances on EVERY abelian group `G`.
   - `c4_reconstruct_tcl_ne_bool_reconstruct`: Genuine non-commutation `Reconstruct ∘ T_cl ≠
     Bool ∘ Reconstruct` on `C_4` (exact closed-set lattice `{∅, Set.univ}` of size `2` vs size `1`).

3. **Section 3 — Fixed-Carrier Reconstructions on `ℤ[1/p]` (`ℝ`, `ℚ_[p]`, `ℝ × ℚ_[p]`),
   Subgroup-Closure Sensitivity & Label-Free Dynamic Tomography (Audit Points 2, 5, 8):**
   - Classical Schanuel / A'Campo / Arthan: `bqEnd_Z_fin_ringEquiv_real : Nonempty (BQEnd ℤ (finBorn ℤ) ≃+* ℝ)`.
   - Classical Hermans (Leiden) / Kionke `p`-adic and S-arithmetic quasi-endomorphism reconstructions
     unified on the fixed carrier `ZInvP p` (`ℤ[1/p]`) with covering bornologies `archBorn p`,
     `padicBorn p`, and `finBorn (ZInvP p)` (`finBorn_ZInvP_eq_inter` proves
     `S ∈ (finBorn (ZInvP p)).sets ↔ S ∈ (archBorn p).sets ∧ S ∈ (padicBorn p).sets`):
     - `bqEnd_ZInvP_arch_ringEquiv_real : Nonempty (BQEnd (ZInvP p) (archBorn p) ≃+* ℝ)`
     - `bqEnd_ZInvP_padic_ringEquiv_Qp : Nonempty (BQEnd (ZInvP p) (padicBorn p) ≃+* ℚ_[p])`
     - `bqEnd_ZInvP_fin_ringEquiv_prod : Nonempty (BQEnd (ZInvP p) (finBorn (ZInvP p)) ≃+* ℝ × ℚ_[p])`
   - `subgroupClosure_ZInvP_trinity`: `subgroupClosure (padicBorn p) = padicBorn p`,
     `subgroupClosure (archBorn p) = topBorn (ZInvP p)`, `subgroupClosure (finBorn (ZInvP p)) = padicBorn p`.
   - `dynamic_tomography_bornology`: Label-free algebraic observable `(IsField, ∀ n > 0, (n : R) ≠ 0)`
     is identical on `(ZInvP p, archBorn p)` and `(ZInvP p, padicBorn p)` yet splits under
     `subgroupClosure` (`Subsingleton` vs char-0 `IsField`).

4. **Section 4 — Phase XL Exact Level-2 Localized Lasserre Contraction Refutation (`P4star`):**
   - `p4star_level2_positivstellensatz_identity`, `p4star_lp_barycenter_feasible`, and
     `p4star_k1_integer_unsat`: Exact integer-RHS 4-bit contraction parity obstruction with
     explicit Level-2 localized Positivstellensatz constant `-2`. -/

@[expose] public section
namespace Emergence.OmegaStage4Generative

open Filter Topology
open scoped BigOperators

/-! ## Section 1 · Group-Bornology Ideals, Covering Bornologies, `BQEnd` Ring & Characteristic -/

section BornologicalFoundations

/-- A weak group-bornology ideal on an abelian group `G`: nonempty ideal closed under subsets,
    finite unions, negation, and Minkowski sums (covering / singleton boundedness is NOT assumed). -/
@[ext]
structure GroupBornologyIdeal (G : Type*) [AddCommGroup G] where
  sets : Set (Set G)
  zero_mem : ({0} : Set G) ∈ sets
  subset_mem : ∀ {A B : Set G}, A ⊆ B → B ∈ sets → A ∈ sets
  union_mem : ∀ {A B : Set G}, A ∈ sets → B ∈ sets → A ∪ B ∈ sets
  neg_mem : ∀ {B : Set G}, B ∈ sets → (fun x => -x) '' B ∈ sets
  add_mem : ∀ {A B : Set G}, A ∈ sets → B ∈ sets → (fun p : G × G => p.1 + p.2) '' (A ×ˢ B) ∈ sets

/-- A classical (covering) group bornology (Hogbe-Nlend 1977): a `GroupBornologyIdeal` in which
    every singleton `{x}` is bounded (equivalently every finite subset is bounded). -/
structure CoveringGroupBornology (G : Type*) [AddCommGroup G] extends GroupBornologyIdeal G where
  singleton_mem : ∀ x : G, ({x} : Set G) ∈ sets

theorem GroupBornologyIdeal.empty_mem {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    (∅ : Set G) ∈ B.sets :=
  B.subset_mem (Set.empty_subset _) B.zero_mem

theorem GroupBornologyIdeal.sub_mem {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G)
    {A C : Set G} (hA : A ∈ B.sets) (hC : C ∈ B.sets) :
    (fun p : G × G => p.1 - p.2) '' (A ×ˢ C) ∈ B.sets := by
  have h := B.add_mem hA (B.neg_mem hC)
  refine B.subset_mem ?_ h
  rintro _ ⟨⟨a, c⟩, ⟨ha, hc⟩, rfl⟩
  exact ⟨⟨a, -c⟩, ⟨ha, ⟨c, hc, rfl⟩⟩, by simp [sub_eq_add_neg]⟩

theorem CoveringGroupBornology.finite_mem {G : Type*} [AddCommGroup G]
    (B : CoveringGroupBornology G) {S : Set G} (hS : S.Finite) : S ∈ B.sets :=
  Set.Finite.induction_on S hS B.empty_mem fun {a s} _ _ ih => by
    rw [Set.insert_eq]
    exact B.union_mem (B.singleton_mem a) ih

/-- A bornologous uniformly bounded-defect map `f : G → G` for a group-bornology ideal `B`. -/
structure BQMap (G : Type*) [AddCommGroup G] (B : GroupBornologyIdeal G) where
  toFun : G → G
  bornologous : ∀ {S : Set G}, S ∈ B.sets → toFun '' S ∈ B.sets
  defect_bounded : ∃ D ∈ B.sets, ∀ x y : G, toFun (x + y) - toFun x - toFun y ∈ D

/-- Bounded-difference equivalence relation on `BQMap G B`. -/
def BQEquiv {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} (f g : BQMap G B) : Prop :=
  ∃ D ∈ B.sets, ∀ x : G, f.toFun x - g.toFun x ∈ D

theorem BQEquiv.refl {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} (f : BQMap G B) :
    BQEquiv f f :=
  ⟨{0}, B.zero_mem, fun x => by simp⟩

theorem BQEquiv.symm {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {f g : BQMap G B} (h : BQEquiv f g) : BQEquiv g f := by
  rcases h with ⟨D, hD, hf⟩
  refine ⟨(fun x => -x) '' D, B.neg_mem hD, fun x => ?_⟩
  exact ⟨f.toFun x - g.toFun x, hf x, by abel_nf⟩

theorem BQEquiv.trans {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {f g h : BQMap G B} (h1 : BQEquiv f g) (h2 : BQEquiv g h) : BQEquiv f h := by
  rcases h1 with ⟨D1, hD1, hfg⟩
  rcases h2 with ⟨D2, hD2, hgh⟩
  refine ⟨(fun p : G × G => p.1 + p.2) '' (D1 ×ˢ D2), B.add_mem hD1 hD2, fun x => ?_⟩
  exact ⟨⟨f.toFun x - g.toFun x, g.toFun x - h.toFun x⟩, ⟨hfg x, hgh x⟩, by
    change (f.toFun x - g.toFun x) + (g.toFun x - h.toFun x) = f.toFun x - h.toFun x; abel⟩

def bqSetoid (G : Type*) [AddCommGroup G] (B : GroupBornologyIdeal G) : Setoid (BQMap G B) where
  r := BQEquiv
  iseqv := ⟨BQEquiv.refl, BQEquiv.symm, BQEquiv.trans⟩

/-- The Bornological Quasi-Endomorphism Ring `BQEnd G B := BQMap G B / ~_B`. -/
def BQEnd (G : Type*) [AddCommGroup G] (B : GroupBornologyIdeal G) : Type _ :=
  Quotient (bqSetoid G B)

namespace BQMap

def zero {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) : BQMap G B where
  toFun _ := 0
  bornologous hS := B.subset_mem (by rintro _ ⟨_, _, rfl⟩; simp) B.zero_mem
  defect_bounded := ⟨{0}, B.zero_mem, fun _ _ => by simp⟩

def id {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) : BQMap G B where
  toFun x := x
  bornologous hS := by simpa using hS
  defect_bounded := ⟨{0}, B.zero_mem, fun _ _ => by simp⟩

def add {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} (f g : BQMap G B) : BQMap G B where
  toFun x := f.toFun x + g.toFun x
  bornologous {S} hS := by
    refine B.subset_mem ?_ (B.add_mem (f.bornologous hS) (g.bornologous hS))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨f.toFun x, g.toFun x⟩, ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩, rfl⟩
  defect_bounded := by
    rcases f.defect_bounded with ⟨Df, hDf, hfd⟩
    rcases g.defect_bounded with ⟨Dg, hDg, hgd⟩
    refine ⟨(fun p : G × G => p.1 + p.2) '' (Df ×ˢ Dg), B.add_mem hDf hDg, fun x y => ?_⟩
    exact ⟨⟨f.toFun (x + y) - f.toFun x - f.toFun y, g.toFun (x + y) - g.toFun x - g.toFun y⟩,
      ⟨hfd x y, hgd x y⟩, by
        change (f.toFun (x + y) - f.toFun x - f.toFun y) + (g.toFun (x + y) - g.toFun x - g.toFun y) =
          (f.toFun (x + y) + g.toFun (x + y)) - (f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)
        abel⟩

def neg {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} (f : BQMap G B) : BQMap G B where
  toFun x := -(f.toFun x)
  bornologous {S} hS := by
    refine B.subset_mem ?_ (B.neg_mem (f.bornologous hS))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨f.toFun x, ⟨x, hx, rfl⟩, rfl⟩
  defect_bounded := by
    rcases f.defect_bounded with ⟨Df, hDf, hfd⟩
    refine ⟨(fun x => -x) '' Df, B.neg_mem hDf, fun x y => ?_⟩
    exact ⟨f.toFun (x + y) - f.toFun x - f.toFun y, hfd x y, by
      change -(f.toFun (x + y) - f.toFun x - f.toFun y) = -(f.toFun (x + y)) - -(f.toFun x) - -(f.toFun y)
      abel⟩

def comp {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} (g f : BQMap G B) : BQMap G B where
  toFun x := g.toFun (f.toFun x)
  bornologous {S} hS := by
    change (g.toFun ∘ f.toFun) '' S ∈ B.sets
    rw [Set.image_comp]
    exact g.bornologous (f.bornologous hS)
  defect_bounded := by
    rcases f.defect_bounded with ⟨Df, hDf, hfd⟩
    rcases g.defect_bounded with ⟨Dg, hDg, hgd⟩
    have h1 := B.add_mem hDg hDg
    have h2 := B.add_mem h1 (g.bornologous hDf)
    refine ⟨_, h2, fun x y => ?_⟩
    set d := f.toFun (x + y) - f.toFun x - f.toFun y
    have hxy : f.toFun (x + y) = (f.toFun x + f.toFun y) + d := by dsimp [d]; abel
    have hd : d ∈ Df := hfd x y
    have hstep1 : g.toFun ((f.toFun x + f.toFun y) + d) - g.toFun (f.toFun x + f.toFun y) - g.toFun d ∈ Dg :=
      hgd (f.toFun x + f.toFun y) d
    have hstep2 : g.toFun (f.toFun x + f.toFun y) - g.toFun (f.toFun x) - g.toFun (f.toFun y) ∈ Dg :=
      hgd (f.toFun x) (f.toFun y)
    refine ⟨⟨(g.toFun ((f.toFun x + f.toFun y) + d) - g.toFun (f.toFun x + f.toFun y) - g.toFun d) +
             (g.toFun (f.toFun x + f.toFun y) - g.toFun (f.toFun x) - g.toFun (f.toFun y)), g.toFun d⟩,
      ⟨⟨⟨_, _⟩, ⟨hstep1, hstep2⟩, rfl⟩, ⟨d, hd, rfl⟩⟩, ?_⟩
    change ((g.toFun ((f.toFun x + f.toFun y) + d) - g.toFun (f.toFun x + f.toFun y) - g.toFun d) +
            (g.toFun (f.toFun x + f.toFun y) - g.toFun (f.toFun x) - g.toFun (f.toFun y))) + g.toFun d =
            g.toFun (f.toFun (x + y)) - g.toFun (f.toFun x) - g.toFun (f.toFun y)
    rw [hxy]; abel

end BQMap

theorem bqEquiv_add {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {f₁ f₂ g₁ g₂ : BQMap G B} (hf : BQEquiv f₁ f₂) (hg : BQEquiv g₁ g₂) :
    BQEquiv (BQMap.add f₁ g₁) (BQMap.add f₂ g₂) := by
  rcases hf with ⟨Df, hDf, hfe⟩
  rcases hg with ⟨Dg, hDg, hge⟩
  refine ⟨(fun p : G × G => p.1 + p.2) '' (Df ×ˢ Dg), B.add_mem hDf hDg, fun x => ?_⟩
  exact ⟨⟨f₁.toFun x - f₂.toFun x, g₁.toFun x - g₂.toFun x⟩, ⟨hfe x, hge x⟩, by
    change (f₁.toFun x - f₂.toFun x) + (g₁.toFun x - g₂.toFun x) =
      (f₁.toFun x + g₁.toFun x) - (f₂.toFun x + g₂.toFun x); abel⟩

theorem bqEquiv_neg {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {f₁ f₂ : BQMap G B} (hf : BQEquiv f₁ f₂) :
    BQEquiv (BQMap.neg f₁) (BQMap.neg f₂) := by
  rcases hf with ⟨Df, hDf, hfe⟩
  refine ⟨(fun x => -x) '' Df, B.neg_mem hDf, fun x => ?_⟩
  exact ⟨f₁.toFun x - f₂.toFun x, hfe x, by change -(f₁.toFun x - f₂.toFun x) = -f₁.toFun x - -f₂.toFun x; abel⟩

theorem bqEquiv_comp {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G}
    {g₁ g₂ f₁ f₂ : BQMap G B} (hg : BQEquiv g₁ g₂) (hf : BQEquiv f₁ f₂) :
    BQEquiv (BQMap.comp g₁ f₁) (BQMap.comp g₂ f₂) := by
  rcases hg with ⟨Dg, hDg, hge⟩
  rcases hf with ⟨Df, hDf, hfe⟩
  rcases g₂.defect_bounded with ⟨D2, hD2, hg2d⟩
  have hB := B.add_mem hDg (B.add_mem hD2 (g₂.bornologous hDf))
  refine ⟨_, hB, fun x => ?_⟩
  set δ := f₁.toFun x - f₂.toFun x
  have hf1 : f₁.toFun x = f₂.toFun x + δ := by dsimp [δ]; abel
  refine ⟨⟨g₁.toFun (f₁.toFun x) - g₂.toFun (f₁.toFun x),
           (g₂.toFun (f₂.toFun x + δ) - g₂.toFun (f₂.toFun x) - g₂.toFun δ) + g₂.toFun δ⟩,
    ⟨hge (f₁.toFun x), ⟨⟨_, _⟩, ⟨hg2d (f₂.toFun x) δ, ⟨δ, hfe x, rfl⟩⟩, rfl⟩⟩, ?_⟩
  change (g₁.toFun (f₁.toFun x) - g₂.toFun (f₁.toFun x)) +
    ((g₂.toFun (f₂.toFun x + δ) - g₂.toFun (f₂.toFun x) - g₂.toFun δ) + g₂.toFun δ) =
    g₁.toFun (f₁.toFun x) - g₂.toFun (f₂.toFun x)
  rw [hf1]; abel

namespace BQEnd

noncomputable instance {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} : Zero (BQEnd G B) :=
  ⟨Quotient.mk (bqSetoid G B) (BQMap.zero B)⟩

noncomputable instance {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} : One (BQEnd G B) :=
  ⟨Quotient.mk (bqSetoid G B) (BQMap.id B)⟩

noncomputable instance {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} : Add (BQEnd G B) :=
  ⟨Quotient.lift₂ (fun f g => Quotient.mk (bqSetoid G B) (BQMap.add f g))
    (fun _ _ _ _ hf hg => Quotient.sound (bqEquiv_add hf hg))⟩

noncomputable instance {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} : Neg (BQEnd G B) :=
  ⟨Quotient.lift (fun f => Quotient.mk (bqSetoid G B) (BQMap.neg f))
    (fun _ _ hf => Quotient.sound (bqEquiv_neg hf))⟩

noncomputable instance {G : Type*} [AddCommGroup G] {B : GroupBornologyIdeal G} : Mul (BQEnd G B) :=
  ⟨Quotient.lift₂ (fun g f => Quotient.mk (bqSetoid G B) (BQMap.comp g f))
    (fun _ _ _ _ hg hf => Quotient.sound (bqEquiv_comp hg hf))⟩

/-- **Stage 4 Theorem 1.1 (Full Ring Structure on `BQEnd G B`):**
    For EVERY abelian group `G` and EVERY `GroupBornologyIdeal G`, `BQEnd G B` is an associative
    unital ring under pointwise addition and composition. -/
noncomputable instance instRing {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) : Ring (BQEnd G B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := Quotient.inductionOn₃ a b c fun f g h => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (f.toFun x + g.toFun x + h.toFun x) - (f.toFun x + (g.toFun x + h.toFun x)) ∈ ({0} : Set G)
    simp [add_assoc]
  zero_add a := Quotient.inductionOn a fun f => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (0 + f.toFun x) - f.toFun x ∈ ({0} : Set G); simp
  add_zero a := Quotient.inductionOn a fun f => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (f.toFun x + 0) - f.toFun x ∈ ({0} : Set G); simp
  add_comm a b := Quotient.inductionOn₂ a b fun f g => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (f.toFun x + g.toFun x) - (g.toFun x + f.toFun x) ∈ ({0} : Set G); simp [add_comm]
  neg_add_cancel a := Quotient.inductionOn a fun f => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (-f.toFun x + f.toFun x) - 0 ∈ ({0} : Set G); simp
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun f g h => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change f.toFun (g.toFun (h.toFun x)) - f.toFun (g.toFun (h.toFun x)) ∈ ({0} : Set G); simp
  one_mul a := Quotient.inductionOn a fun f => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change f.toFun x - f.toFun x ∈ ({0} : Set G); simp
  mul_one a := Quotient.inductionOn a fun f => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change f.toFun x - f.toFun x ∈ ({0} : Set G); simp
  zero_mul a := Quotient.inductionOn a fun f => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (0 : G) - 0 ∈ ({0} : Set G); simp
  mul_zero a := Quotient.inductionOn a fun f => Quotient.sound <| by
    rcases f.defect_bounded with ⟨Df, hDf, hfd⟩
    have h0 := hfd 0 0
    refine ⟨(fun x => -x) '' Df, B.neg_mem hDf, fun x => ?_⟩
    exact ⟨f.toFun (0 + 0) - f.toFun 0 - f.toFun 0, h0, by
      change -(f.toFun (0 + 0) - f.toFun 0 - f.toFun 0) = f.toFun 0 - 0
      rw [add_zero]; abel⟩
  left_distrib a b c := Quotient.inductionOn₃ a b c fun h f g => Quotient.sound <| by
    rcases h.defect_bounded with ⟨Dh, hDh, hhd⟩
    refine ⟨Dh, hDh, fun x => ?_⟩
    change h.toFun (f.toFun x + g.toFun x) - (h.toFun (f.toFun x) + h.toFun (g.toFun x)) ∈ Dh
    have := hhd (f.toFun x) (g.toFun x)
    rwa [sub_sub] at this
  right_distrib a b c := Quotient.inductionOn₃ a b c fun f g h => Quotient.sound <| by
    refine ⟨{0}, B.zero_mem, fun x => ?_⟩
    change (f.toFun (h.toFun x) + g.toFun (h.toFun x)) - (f.toFun (h.toFun x) + g.toFun (h.toFun x)) ∈ ({0} : Set G)
    simp

/-- Helper: exact representative of `(n : BQEnd G B)` is `x ↦ n • x`. -/
def nsmulMap {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) (n : ℕ) : BQMap G B where
  toFun x := n • x
  bornologous {S} hS := by
    induction n with
    | zero =>
      refine B.subset_mem ?_ B.zero_mem
      rintro _ ⟨_, _, rfl⟩; simp
    | succ k ih =>
      refine B.subset_mem ?_ (B.add_mem ih hS)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨k • x, x⟩, ⟨⟨x, hx, rfl⟩, hx⟩, by change k • x + x = (k + 1) • x; rw [succ_nsmul]⟩
  defect_bounded := ⟨{0}, B.zero_mem, fun x y => by simp [smul_add]⟩

theorem natCast_eq_mk_nsmulMap {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) (n : ℕ) :
    (n : BQEnd G B) = Quotient.mk (bqSetoid G B) (nsmulMap B n) := by
  induction n with
  | zero =>
    change (0 : BQEnd G B) = Quotient.mk (bqSetoid G B) (nsmulMap B 0)
    exact Quotient.sound ⟨{0}, B.zero_mem, fun x => by change (0 : G) - (0 : ℕ) • x ∈ _; simp⟩
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    exact Quotient.sound ⟨{0}, B.zero_mem, fun x => by
      change (k • x + x) - (k + 1) • x ∈ ({0} : Set G)
      rw [succ_nsmul]; simp⟩

/-- **Stage 4 Theorem 1.2 (Audit Point 4 — Exact Characteristic Criterion):**
    For EVERY `GroupBornologyIdeal G` and EVERY `n : ℕ`, `(n : BQEnd G B) = 0 ↔ n • G ∈ B`. -/
theorem bqEnd_natCast_eq_zero_iff {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) (n : ℕ) :
    (n : BQEnd G B) = 0 ↔ Set.range (fun x : G => n • x) ∈ B.sets := by
  rw [natCast_eq_mk_nsmulMap]
  change Quotient.mk (bqSetoid G B) (nsmulMap B n) = Quotient.mk (bqSetoid G B) (BQMap.zero B) ↔ _
  rw [Quotient.eq]
  change BQEquiv (nsmulMap B n) (BQMap.zero B) ↔ _
  constructor
  · rintro ⟨D, hD, h⟩
    refine B.subset_mem ?_ hD
    rintro _ ⟨x, rfl⟩
    simpa [nsmulMap, BQMap.zero] using h x
  · intro hR
    exact ⟨Set.range (fun x : G => n • x), hR, fun x => by change n • x - 0 ∈ _; simp⟩

/-- **Nontriviality Criterion:** `BQEnd G B` is the zero ring iff `Set.univ ∈ B.sets`. -/
theorem bqEnd_subsingleton_iff {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    Subsingleton (BQEnd G B) ↔ Set.univ ∈ B.sets := by
  constructor
  · intro hsub
    have h10 : (1 : BQEnd G B) = 0 := Subsingleton.elim 1 0
    have h1 := (bqEnd_natCast_eq_zero_iff B 1).mp (by simpa using h10)
    have huniv : Set.range (fun x : G => (1 : ℕ) • x) = Set.univ := by
      ext x; simp
    rwa [huniv] at h1
  · intro huniv
    refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
    exact ⟨Set.univ, huniv, fun _ => trivial⟩

end BQEnd

/-- **Stage 4 Theorem 1.3 (Audit Point 4 — Torsion-Free Group With Covering Bornology of Exact Prime Characteristic `p`):**
    On the torsion-free abelian group `G = ℕ →₀ ℤ`, for every prime `p`, the covering group bornology
    `B = {S | ∃ F : Finset G, S ⊆ p • G + F}` produces a nontrivial `BQEnd G B` with `(p : BQEnd) = 0`
    and `(k : BQEnd) ≠ 0` for all `0 < k < p`. -/
def pGPlusFinBorn (p : ℕ) : CoveringGroupBornology (ℕ →₀ ℤ) where
  sets := {S | ∃ F : Finset (ℕ →₀ ℤ), ∀ x ∈ S, ∃ g : ℕ →₀ ℤ, ∃ f ∈ F, x = p • g + f}
  zero_mem := ⟨{0}, fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, 0, by simp, by simp⟩⟩
  subset_mem hAB := fun ⟨F, hF⟩ => ⟨F, fun x hx => hF x (hAB hx)⟩
  union_mem := fun ⟨F1, hF1⟩ ⟨F2, hF2⟩ => by
    classical
    refine ⟨F1 ∪ F2, fun x hx => ?_⟩
    rcases hx with h1 | h2
    · rcases hF1 x h1 with ⟨g, f, hf, rfl⟩
      exact ⟨g, f, Finset.mem_union_left F2 hf, rfl⟩
    · rcases hF2 x h2 with ⟨g, f, hf, rfl⟩
      exact ⟨g, f, Finset.mem_union_right F1 hf, rfl⟩
  neg_mem := fun ⟨F, hF⟩ => by
    classical
    refine ⟨F.image (fun f => -f), fun _ ⟨x, hx, hneg⟩ => ?_⟩
    rcases hF x hx with ⟨g, f, hf, rfl⟩
    refine ⟨-g, -f, Finset.mem_image_of_mem _ hf, ?_⟩
    dsimp only at hneg
    rw [← hneg, smul_neg]; abel
  add_mem := fun ⟨F1, hF1⟩ ⟨F2, hF2⟩ => by
    classical
    refine ⟨(F1 ×ˢ F2).image (fun q => q.1 + q.2), fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ => ?_⟩
    rcases hF1 a ha with ⟨g1, f1, hf1, rfl⟩
    rcases hF2 b hb with ⟨g2, f2, hf2, rfl⟩
    refine ⟨g1 + g2, f1 + f2, Finset.mem_image.mpr ⟨(f1, f2), Finset.mem_product.mpr ⟨hf1, hf2⟩, rfl⟩, ?_⟩
    dsimp only at hsum
    rw [← hsum, smul_add]; abel
  singleton_mem x := ⟨{x}, fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]; exact ⟨0, x, by simp, by simp⟩⟩

theorem torsionFree_covering_char_prime (p : ℕ) (hp : Nat.Prime p) :
    (∀ (k : ℕ) (x : ℕ →₀ ℤ), 0 < k → k • x = 0 → x = 0) ∧
    ((1 : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn p).toGroupBornologyIdeal) ≠ 0) ∧
    ((p : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn p).toGroupBornologyIdeal) = 0) ∧
    (∀ k : ℕ, 0 < k → k < p → (k : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn p).toGroupBornologyIdeal) ≠ 0) := by
  have hlt_ne : ∀ k : ℕ, 0 < k → k < p →
      (k : BQEnd (ℕ →₀ ℤ) (pGPlusFinBorn p).toGroupBornologyIdeal) ≠ 0 := by
    intro k hk0 hkp hkzero
    rw [BQEnd.bqEnd_natCast_eq_zero_iff] at hkzero
    rcases hkzero with ⟨F, hF⟩
    -- Pick an index n larger than every coordinate in the finite supports of all f ∈ F!
    let S : Finset ℕ := F.biUnion fun f => f.support
    let n : ℕ := if h : S.Nonempty then S.max' h + 1 else 0
    have hn_notin : n ∉ S := by
      intro hmem
      have hne : S.Nonempty := ⟨n, hmem⟩
      have hle : n ≤ S.max' hne := Finset.le_max' S n hmem
      have heq : n = S.max' hne + 1 := by simp [n, hne]
      omega
    have hfn0 : ∀ f ∈ F, f n = 0 := by
      intro f hf
      by_contra hnz
      have hmem : n ∈ S := Finset.mem_biUnion.mpr ⟨f, hf, Finsupp.mem_support_iff.mpr hnz⟩
      exact hn_notin hmem
    have hkx : k • Finsupp.single n (1 : ℤ) ∈ Set.range (fun x : ℕ →₀ ℤ => k • x) := ⟨Finsupp.single n 1, rfl⟩
    rcases hF _ hkx with ⟨g, f, hf, heq⟩
    have hcoord := congrArg (fun h : ℕ →₀ ℤ => h n) heq
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, nsmul_eq_mul, mul_one, hfn0 f hf, add_zero] at hcoord
    have hdvd : (p : ℤ) ∣ (k : ℤ) := ⟨g n, hcoord⟩
    have hdvdN : p ∣ k := Int.ofNat_dvd.mp hdvd
    exact absurd (Nat.le_of_dvd hk0 hdvdN) (by omega)
  refine ⟨?_, by simpa using hlt_ne 1 zero_lt_one hp.one_lt, ?_, hlt_ne⟩
  · intro k x hk hkx
    ext i
    have hi := congrArg (fun f : ℕ →₀ ℤ => f i) hkx
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul] at hi
    have hkZ : (k : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp hi).resolve_left hkZ
  · rw [BQEnd.bqEnd_natCast_eq_zero_iff]
    refine ⟨{0}, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨g, 0, by simp, by simp⟩

/-- Covering anisotropic bornology on `ℤ × ℤ`: bounded in coordinate 2, arbitrary in coordinate 1. -/
def anisoBornZ2 : CoveringGroupBornology (ℤ × ℤ) where
  sets := {S | ∃ M : ℕ, ∀ x ∈ S, Int.natAbs x.2 ≤ M}
  zero_mem := ⟨0, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; simp⟩
  subset_mem hAB := fun ⟨M, hM⟩ => ⟨M, fun x hx => hM x (hAB hx)⟩
  union_mem := fun ⟨M1, h1⟩ ⟨M2, h2⟩ => ⟨max M1 M2, fun x hx => by
    rcases hx with hx1 | hx2
    · exact le_trans (h1 x hx1) (le_max_left _ _)
    · exact le_trans (h2 x hx2) (le_max_right _ _)⟩
  neg_mem := fun ⟨M, hM⟩ => ⟨M, fun _ ⟨x, hx, hneg⟩ => by rw [← hneg]; simpa using hM x hx⟩
  add_mem := fun ⟨M1, h1⟩ ⟨M2, h2⟩ => ⟨M1 + M2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ => by
    rw [← hsum]
    exact le_trans (Int.natAbs_add_le a.2 b.2) (Nat.add_le_add (h1 a ha) (h2 b hb))⟩
  singleton_mem x := ⟨Int.natAbs x.2, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩

/-- **Stage 4 Necessity Counterexample (Audit Section 4.1):**
    Even an exact group automorphism `g(a, b) = (b, a)` (`D_g ≡ 0`) on `ℤ × ℤ` breaks left
    congruence modulo the covering bornology `anisoBornZ2` when bornologicity is omitted! -/
theorem aut_not_bornologous_breaks_congruence :
    let g : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, p.1)
    let f₁ : ℤ × ℤ → ℤ × ℤ := fun _ => (0, 0)
    let f₂ : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, 0)
    (∀ u v, g (u + v) - g u - g v = 0) ∧
    (∃ D ∈ anisoBornZ2.sets, ∀ x, f₁ x - f₂ x ∈ D) ∧
    ¬ (∃ D ∈ anisoBornZ2.sets, ∀ x, g (f₁ x) - g (f₂ x) ∈ D) := by
  refine ⟨fun u v => by ext <;> simp, ?_, ?_⟩
  · refine ⟨{p : ℤ × ℤ | p.2 = 0}, ⟨0, fun p hp => by change p.2 = 0 at hp; simp [hp]⟩, fun x => ?_⟩
    change (0 - x.1, (0 : ℤ) - 0).2 = 0; simp
  · rintro ⟨D, ⟨M, hM⟩, hgf⟩
    have h := hM _ (hgf ((((M + 1 : ℕ) : ℤ), (0 : ℤ))))
    change Int.natAbs (0 - ((M + 1 : ℕ) : ℤ)) ≤ M at h
    omega

/-- Covering sup-norm bornology on `ℤ × ℤ`. -/
def supBornZ2 : CoveringGroupBornology (ℤ × ℤ) where
  sets := {S | ∃ M : ℕ, ∀ x ∈ S, Int.natAbs x.1 ≤ M ∧ Int.natAbs x.2 ≤ M}
  zero_mem := ⟨0, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; simp⟩
  subset_mem hAB := fun ⟨M, hM⟩ => ⟨M, fun x hx => hM x (hAB hx)⟩
  union_mem := fun ⟨M1, h1⟩ ⟨M2, h2⟩ => ⟨max M1 M2, fun x hx => by
    rcases hx with hx1 | hx2
    · exact ⟨le_trans (h1 x hx1).1 (le_max_left _ _), le_trans (h1 x hx1).2 (le_max_left _ _)⟩
    · exact ⟨le_trans (h2 x hx2).1 (le_max_right _ _), le_trans (h2 x hx2).2 (le_max_right _ _)⟩⟩
  neg_mem := fun ⟨M, hM⟩ => ⟨M, fun _ ⟨x, hx, hneg⟩ => by rw [← hneg]; simpa using hM x hx⟩
  add_mem := fun ⟨M1, h1⟩ ⟨M2, h2⟩ => ⟨M1 + M2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ => by
    rw [← hsum]
    exact ⟨le_trans (Int.natAbs_add_le a.1 b.1) (Nat.add_le_add (h1 a ha).1 (h2 b hb).1),
           le_trans (Int.natAbs_add_le a.2 b.2) (Nat.add_le_add (h1 a ha).2 (h2 b hb).2)⟩⟩
  singleton_mem x := ⟨max (Int.natAbs x.1) (Int.natAbs x.2), fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]; exact ⟨le_max_left _ _, le_max_right _ _⟩⟩

/-- **Non-Commutativity of `BQEnd (ℤ × ℤ) supBornZ2`:**
    Shear automorphisms `A(a, b) = (a + b, b)` and `B(a, b) = (a, a + b)` fail to commute in `BQEnd`. -/
theorem bqEnd_Z2_noncomm :
    ∃ a b : BQEnd (ℤ × ℤ) supBornZ2.toGroupBornologyIdeal, a * b ≠ b * a := by
  let fA : BQMap (ℤ × ℤ) supBornZ2.toGroupBornologyIdeal :=
    { toFun := fun p => (p.1 + p.2, p.2)
      bornologous := fun ⟨M, hM⟩ => ⟨M + M, fun _ ⟨x, hx, h⟩ => by
        rw [← h]
        exact ⟨le_trans (Int.natAbs_add_le x.1 x.2) (Nat.add_le_add (hM x hx).1 (hM x hx).2),
               le_trans (hM x hx).2 (Nat.le_add_left M M)⟩⟩
      defect_bounded := ⟨{0}, supBornZ2.zero_mem, fun u v => by
        change (u.1 + v.1 + (u.2 + v.2) - (u.1 + u.2) - (v.1 + v.2),
                u.2 + v.2 - u.2 - v.2) ∈ ({0} : Set (ℤ × ℤ))
        have h1 : u.1 + v.1 + (u.2 + v.2) - (u.1 + u.2) - (v.1 + v.2) = 0 := by ring
        have h2 : u.2 + v.2 - u.2 - v.2 = 0 := by ring
        rw [h1, h2]; rfl⟩ }
  let fB : BQMap (ℤ × ℤ) supBornZ2.toGroupBornologyIdeal :=
    { toFun := fun p => (p.1, p.1 + p.2)
      bornologous := fun ⟨M, hM⟩ => ⟨M + M, fun _ ⟨x, hx, h⟩ => by
        rw [← h]
        exact ⟨le_trans (hM x hx).1 (Nat.le_add_left M M),
               le_trans (Int.natAbs_add_le x.1 x.2) (Nat.add_le_add (hM x hx).1 (hM x hx).2)⟩⟩
      defect_bounded := ⟨{0}, supBornZ2.zero_mem, fun u v => by
        change (u.1 + v.1 - u.1 - v.1,
                u.1 + v.1 + (u.2 + v.2) - (u.1 + u.2) - (v.1 + v.2)) ∈ ({0} : Set (ℤ × ℤ))
        have h1 : u.1 + v.1 - u.1 - v.1 = 0 := by ring
        have h2 : u.1 + v.1 + (u.2 + v.2) - (u.1 + u.2) - (v.1 + v.2) = 0 := by ring
        rw [h1, h2]; rfl⟩ }
  refine ⟨Quotient.mk _ fA, Quotient.mk _ fB, ?_⟩
  intro heq
  have hrel : BQEquiv (BQMap.comp fA fB) (BQMap.comp fB fA) := Quotient.exact heq
  rcases hrel with ⟨D, ⟨M, hM⟩, hdiff⟩
  have h := (hM _ (hdiff ((((M + 1 : ℕ) : ℤ), (0 : ℤ))))).1
  have hcalc : (BQMap.comp fA fB).toFun ((((M + 1 : ℕ) : ℤ), (0 : ℤ))) -
      (BQMap.comp fB fA).toFun ((((M + 1 : ℕ) : ℤ), (0 : ℤ))) =
      (((M + 1 : ℕ) : ℤ), (0 : ℤ)) := by
    ext <;> (dsimp [BQMap.comp, fA, fB]; ring)
  rw [hcalc] at h
  dsimp at h
  omega

end BornologicalFoundations

/-! ## Section 2 · Exact Closure-Descent Iff, `Φ ∘ T_cl = T_sub ∘ Φ` & Genuine `C_4` Non-Commutation -/

section ClosureAndDescent

/-- **Stage 4 Theorem 2.1 (Audit Point 1 — Exact Necessary-and-Sufficient Pointwise Closure Descent):**
    For a surjective tolerance-preserving map `π : (X, τX) → (Y, τY)`, pointwise descent
    `∀ x₁ x₂, τX* x₁ x₂ ↔ τY* (π x₁) (π x₂)` holds IF AND ONLY IF both:
    (1) `ker π ⊆ τX*` (every fiber is `τX*`-connected), AND
    (2) every `τY`-edge lifts to a `τX*`-connected pair. -/
theorem pointwise_closure_descent_iff {X Y : Type*}
    (τX : X → X → Prop) (τY : Y → Y → Prop) (π : X → Y)
    (hsurj : Function.Surjective π)
    (hpres : ∀ x₁ x₂, τX x₁ x₂ → τY (π x₁) (π x₂)) :
    (∀ x₁ x₂, Relation.ReflTransGen τX x₁ x₂ ↔ Relation.ReflTransGen τY (π x₁) (π x₂)) ↔
    ((∀ x₁ x₂, π x₁ = π x₂ → Relation.ReflTransGen τX x₁ x₂) ∧
     (∀ y₁ y₂, τY y₁ y₂ → ∃ u v, π u = y₁ ∧ π v = y₂ ∧ Relation.ReflTransGen τX u v)) := by
  constructor
  · intro hiff
    refine ⟨fun x₁ x₂ hpi => (hiff x₁ x₂).mpr (by rw [hpi]), fun y₁ y₂ hy => ?_⟩
    obtain ⟨u, rfl⟩ := hsurj y₁
    obtain ⟨v, rfl⟩ := hsurj y₂
    exact ⟨u, v, rfl, rfl, (hiff u v).mpr (Relation.ReflTransGen.single hy)⟩
  · rintro ⟨hker, hlift⟩ x₁ x₂
    constructor
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hpres _ _ hstep)
    · intro hy
      have hgen : ∀ y₁ y₂, Relation.ReflTransGen τY y₁ y₂ →
          ∀ a b, π a = y₁ → π b = y₂ → Relation.ReflTransGen τX a b := by
        intro y₁ y₂ hpath
        induction hpath with
        | refl => intro a b ha hb; exact hker a b (ha.trans hb.symm)
        | @tail y₂ y₃ _ hstep ih =>
          intro a b ha hb
          rcases hlift y₂ y₃ hstep with ⟨u, v, hu, hv, huv⟩
          exact Relation.ReflTransGen.trans (ih a u ha hu)
            (Relation.ReflTransGen.trans huv (hker v b (hv.trans hb.symm)))
      exact hgen (π x₁) (π x₂) hy x₁ x₂ rfl rfl

/-- **Audit Point 1 Counterexample:** Individual target-edge lifting alone is strictly insufficient
    for closure descent: `X = Fin 4`, `Y = Fin 3`, `τX = {(0,1),(2,3)}^{rs}`, `π = [0,1,1,2]`,
    `τY = {(0,1),(1,2)}^{rs}` lifts every `τY`-edge directly to `τX`, yet `τY* 0 2` while `¬ τX* 0 3`. -/
theorem edge_lifting_alone_insufficient :
    let τX : Fin 4 → Fin 4 → Prop := fun a b =>
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
    let τY : Fin 3 → Fin 3 → Prop := fun a b =>
      a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    let π : Fin 4 → Fin 3 := fun x =>
      if x = 0 then 0 else if x = 3 then 2 else 1
    Function.Surjective π ∧
    (∀ x₁ x₂, τX x₁ x₂ → τY (π x₁) (π x₂)) ∧
    (∀ y₁ y₂, τY y₁ y₂ → ∃ u v, π u = y₁ ∧ π v = y₂ ∧ τX u v) ∧
    Relation.ReflTransGen τY (π 0) (π 3) ∧
    ¬ Relation.ReflTransGen τX 0 3 := by
  intro τX τY π
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y; fin_cases y
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  · intro x₁ x₂ h; fin_cases x₁ <;> fin_cases x₂ <;> simp_all [τX, τY, π]
  · intro y₁ y₂ h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · fin_cases y₁
      · exact ⟨0, 0, rfl, rfl, Or.inl rfl⟩
      · exact ⟨1, 1, rfl, rfl, Or.inl rfl⟩
      · exact ⟨3, 3, rfl, rfl, Or.inl rfl⟩
    · exact ⟨0, 1, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨1, 0, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨2, 3, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact ⟨3, 2, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  · exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single (b := (1 : Fin 3)) (by simp [τY, π]))
      (Relation.ReflTransGen.single (by simp [τY, π]))
  · intro h
    have hinv : ∀ a b, Relation.ReflTransGen τX a b → (a.val < 2 ↔ b.val < 2) := by
      intro a b hp
      induction hp with
      | refl => exact Iff.rfl
      | @tail c d _ hcd ih =>
        have hstep : c.val < 2 ↔ d.val < 2 := by
          fin_cases c <;> fin_cases d <;> simp_all [τX]
        exact ih.trans hstep
    have := (hinv 0 3 h).mp (by decide)
    exact absurd this (by decide)

/-- Iterated Minkowski power `U^{+n}` of a subset `U ⊆ G` (`U^{+0} = {0}`). -/
def minkowskiPow {G : Type*} [AddCommGroup G] (U : Set G) : ℕ → Set G
  | 0 => {0}
  | n + 1 => (fun p : G × G => p.1 + p.2) '' (minkowskiPow U n ×ˢ U)

theorem minkowskiPow_mono {G : Type*} [AddCommGroup G] {U : Set G} (h0 : (0 : G) ∈ U) :
    ∀ {m n : ℕ}, m ≤ n → minkowskiPow U m ⊆ minkowskiPow U n := by
  intro m n hle
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    intro x hx
    exact ⟨⟨x, 0⟩, ⟨ih hx, h0⟩, add_zero x⟩

theorem minkowskiPow_add {G : Type*} [AddCommGroup G] (U : Set G) (m n : ℕ) :
    (fun p : G × G => p.1 + p.2) '' (minkowskiPow U m ×ˢ minkowskiPow U n) =
      minkowskiPow U (m + n) := by
  induction n with
  | zero =>
    ext x; simp [minkowskiPow]
  | succ k ih =>
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, ⟨⟨b1, u⟩, ⟨hb1, hu⟩, rfl⟩⟩, rfl⟩
      have hab1 : a + b1 ∈ minkowskiPow U (m + k) := by
        rw [← ih]; exact ⟨⟨a, b1⟩, ⟨ha, hb1⟩, rfl⟩
      exact ⟨⟨a + b1, u⟩, ⟨hab1, hu⟩, by change (a + b1) + u = a + (b1 + u); exact add_assoc a b1 u⟩
    · rintro ⟨⟨c, u⟩, ⟨hc, hu⟩, rfl⟩
      change c ∈ minkowskiPow U (m + k) at hc
      rw [← ih] at hc
      rcases hc with ⟨⟨a, b1⟩, ⟨ha, hb1⟩, rfl⟩
      exact ⟨⟨a, b1 + u⟩, ⟨ha, ⟨⟨b1, u⟩, ⟨hb1, hu⟩, rfl⟩⟩, by change a + (b1 + u) = (a + b1) + u; exact (add_assoc a b1 u).symm⟩

theorem minkowskiPow_neg {G : Type*} [AddCommGroup G] {U : Set G}
    (hsym : ∀ x ∈ U, -x ∈ U) (n : ℕ) :
    ∀ x ∈ minkowskiPow U n, -x ∈ minkowskiPow U n := by
  induction n with
  | zero =>
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; simp [minkowskiPow]
  | succ k ih =>
    rintro _ ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
    exact ⟨⟨-a, -u⟩, ⟨ih a ha, hsym u hu⟩, by change (-a) + (-u) = -(a + u); exact (neg_add a u).symm⟩

theorem mem_closure_iff_exists_minkowskiPow {G : Type*} [AddCommGroup G] {U : Set G}
    (_h0 : (0 : G) ∈ U) (hsym : ∀ x ∈ U, -x ∈ U) (x : G) :
    x ∈ AddSubgroup.closure U ↔ ∃ n : ℕ, x ∈ minkowskiPow U n := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem u hu => exact ⟨1, ⟨⟨0, u⟩, ⟨rfl, hu⟩, zero_add u⟩⟩
    | zero => exact ⟨0, rfl⟩
    | add a b _ _ iha ihb =>
      rcases iha with ⟨m, hm⟩
      rcases ihb with ⟨n, hn⟩
      refine ⟨m + n, ?_⟩
      rw [← minkowskiPow_add]
      exact ⟨⟨a, b⟩, ⟨hm, hn⟩, rfl⟩
    | neg a _ iha =>
      rcases iha with ⟨m, hm⟩
      exact ⟨m, minkowskiPow_neg hsym m a hm⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero => rw [Set.mem_singleton_iff.mp hn]; exact zero_mem _
    | succ k ih =>
      rcases hn with ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
      exact add_mem (ih a ha) (AddSubgroup.subset_closure hu)

/-- A directed family of translation-invariant reflexive symmetric tolerances on an abelian group `G`. -/
structure DirectedTransTol (G : Type*) [AddCommGroup G] where
  ι : Type
  nonempty_ι : Nonempty ι
  τ : ι → G → G → Prop
  τ_refl : ∀ i x, τ i x x
  τ_symm : ∀ i x y, τ i x y → τ i y x
  τ_trans_inv : ∀ i x y z, τ i x y → τ i (x + z) (y + z)
  directed : ∀ i j, ∃ k, ∀ x y, (τ i x y ∨ τ j x y) → τ k x y

/-- Pointwise transitive closure `T_cl` on a `DirectedTransTol G`. -/
def directedTolClosure {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) :
    DirectedTransTol G where
  ι := T.ι
  nonempty_ι := T.nonempty_ι
  τ i := Relation.ReflTransGen (T.τ i)
  τ_refl _ _ := Relation.ReflTransGen.refl
  τ_symm i x y h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (T.τ_symm i _ _ hstep) ih
  τ_trans_inv i x y z h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (T.τ_trans_inv i _ _ z hstep)
  directed i j := by
    rcases T.directed i j with ⟨k, hk⟩
    refine ⟨k, fun x y h => ?_⟩
    rcases h with hi | hj
    · induction hi with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hk _ _ (Or.inl hstep))
    · induction hj with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hk _ _ (Or.inr hstep))

/-- Neighborhood `U_i = {g | τ i 0 g}` of a translation-invariant tolerance. -/
def tolNbhd {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) (i : T.ι) : Set G :=
  {g : G | T.τ i 0 g}

private theorem tolNbhd_zero {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) (i : T.ι) :
    (0 : G) ∈ tolNbhd T i := T.τ_refl i 0

private theorem tolNbhd_symm {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) (i : T.ι) :
    ∀ x ∈ tolNbhd T i, -x ∈ tolNbhd T i := by
  intro x hx
  have h1 := T.τ_trans_inv i 0 x (-x) hx
  simp only [zero_add, add_neg_cancel] at h1
  exact T.τ_symm i (-x) 0 h1

private theorem tolNbhd_closure_eq {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) (i : T.ι) :
    tolNbhd (directedTolClosure T) i = (AddSubgroup.closure (tolNbhd T i) : Set G) := by
  ext x
  rw [SetLike.mem_coe, mem_closure_iff_exists_minkowskiPow (tolNbhd_zero T i) (tolNbhd_symm T i)]
  constructor
  · intro h
    change Relation.ReflTransGen (T.τ i) 0 x at h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, hn⟩
      have hdiff : c - b ∈ tolNbhd T i := by
        have h1 := T.τ_trans_inv i b c (-b) hbc
        simp only [add_neg_cancel] at h1
        change T.τ i 0 (c - b)
        rw [sub_eq_add_neg]
        exact h1
      exact ⟨n + 1, ⟨⟨b, c - b⟩, ⟨hn, hdiff⟩, by change b + (c - b) = c; abel⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      rw [Set.mem_singleton_iff.mp hn]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      rcases hn with ⟨⟨a, u⟩, ⟨ha, hu⟩, rfl⟩
      have hstep : T.τ i a (a + u) := by
        have h1 := T.τ_trans_inv i 0 u a hu
        simpa [zero_add, add_comm] using h1
      exact Relation.ReflTransGen.tail (ih a ha) hstep

/-- Correspondence map `Φ : DirectedTransTol G → GroupBornologyIdeal G` sending a directed
    family of translation-invariant tolerances to the generated group-bornology ideal. -/
def tolBornology {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) :
    GroupBornologyIdeal G where
  sets := {S | ∃ i : T.ι, ∃ n : ℕ, S ⊆ minkowskiPow (tolNbhd T i) n}
  zero_mem := by
    obtain ⟨i₀⟩ := T.nonempty_ι
    exact ⟨i₀, 0, Set.Subset.rfl⟩
  subset_mem hAB := fun ⟨i, n, hB⟩ => ⟨i, n, hAB.trans hB⟩
  union_mem := fun ⟨i, m, hA⟩ ⟨j, n, hB⟩ => by
    rcases T.directed i j with ⟨k, hk⟩
    have hUi : tolNbhd T i ⊆ tolNbhd T k := fun x hx => hk 0 x (Or.inl hx)
    have hUj : tolNbhd T j ⊆ tolNbhd T k := fun x hx => hk 0 x (Or.inr hx)
    have hpow_mono : ∀ {U V : Set G}, U ⊆ V → ∀ r, minkowskiPow U r ⊆ minkowskiPow V r := by
      intro U V hUV r
      induction r with
      | zero => exact Set.Subset.rfl
      | succ t ih =>
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, b⟩, ⟨ih ha, hUV hb⟩, rfl⟩
    refine ⟨k, max m n, Set.union_subset ?_ ?_⟩
    · exact hA.trans ((hpow_mono hUi m).trans (minkowskiPow_mono (tolNbhd_zero T k) (le_max_left m n)))
    · exact hB.trans ((hpow_mono hUj n).trans (minkowskiPow_mono (tolNbhd_zero T k) (le_max_right m n)))
  neg_mem := fun ⟨i, n, hB⟩ => ⟨i, n, fun _ ⟨x, hx, hneg⟩ => by
    rw [← hneg]
    exact minkowskiPow_neg (tolNbhd_symm T i) n x (hB hx)⟩
  add_mem := fun ⟨i, m, hA⟩ ⟨j, n, hB⟩ => by
    rcases T.directed i j with ⟨k, hk⟩
    have hUi : tolNbhd T i ⊆ tolNbhd T k := fun x hx => hk 0 x (Or.inl hx)
    have hUj : tolNbhd T j ⊆ tolNbhd T k := fun x hx => hk 0 x (Or.inr hx)
    have hpow_mono : ∀ {U V : Set G}, U ⊆ V → ∀ r, minkowskiPow U r ⊆ minkowskiPow V r := by
      intro U V hUV r
      induction r with
      | zero => exact Set.Subset.rfl
      | succ t ih =>
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, b⟩, ⟨ih ha, hUV hb⟩, rfl⟩
    refine ⟨k, m + n, ?_⟩
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    rw [← minkowskiPow_add]
    exact ⟨⟨a, b⟩, ⟨hpow_mono hUi m (hA ha), hpow_mono hUj n (hB hb)⟩, rfl⟩

/-- Idempotent subgroup-closure operator `T_sub` on `GroupBornologyIdeal G`:
    `S ∈ T_sub(B) ↔ ∃ A ∈ B, S ⊆ AddSubgroup.closure A`. -/
def subgroupClosure {G : Type*} [AddCommGroup G] (B : GroupBornologyIdeal G) :
    GroupBornologyIdeal G where
  sets := {S | ∃ A ∈ B.sets, S ⊆ (AddSubgroup.closure A : Set G)}
  zero_mem := ⟨{0}, B.zero_mem, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact zero_mem _⟩
  subset_mem hXY := fun ⟨A, hA, hY⟩ => ⟨A, hA, hXY.trans hY⟩
  union_mem := fun ⟨A1, h1, hS1⟩ ⟨A2, h2, hS2⟩ =>
    ⟨A1 ∪ A2, B.union_mem h1 h2, Set.union_subset
      (hS1.trans (AddSubgroup.closure_mono Set.subset_union_left))
      (hS2.trans (AddSubgroup.closure_mono Set.subset_union_right))⟩
  neg_mem := fun ⟨A, hA, hS⟩ => ⟨A, hA, fun _ ⟨x, hx, hneg⟩ => by
    rw [← hneg]; exact neg_mem (hS hx)⟩
  add_mem := fun ⟨A1, h1, hS1⟩ ⟨A2, h2, hS2⟩ =>
    ⟨A1 ∪ A2, B.union_mem h1 h2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ => by
      rw [← hsum]
      exact add_mem (AddSubgroup.closure_mono Set.subset_union_left (hS1 ha))
        (AddSubgroup.closure_mono Set.subset_union_right (hS2 hb))⟩

/-- **Stage 4 Theorem 2.2 (Audit Point 6 — Exact Correspondence `Φ ∘ T_cl = T_sub ∘ Φ`):**
    For EVERY directed family `T` of translation-invariant tolerances on EVERY abelian group `G`,
    `tolBornology (directedTolClosure T) = subgroupClosure (tolBornology T)`. -/
theorem tolBornology_closure_comm {G : Type*} [AddCommGroup G] (T : DirectedTransTol G) :
    tolBornology (directedTolClosure T) = subgroupClosure (tolBornology T) := by
  ext S
  change (∃ i : T.ι, ∃ n : ℕ, S ⊆ minkowskiPow (tolNbhd (directedTolClosure T) i) n) ↔
         (∃ A, (∃ i : T.ι, ∃ n : ℕ, A ⊆ minkowskiPow (tolNbhd T i) n) ∧ S ⊆ (AddSubgroup.closure A : Set G))
  constructor
  · rintro ⟨i, n, hS⟩
    refine ⟨tolNbhd T i, ⟨i, 1, fun x hx => ⟨⟨0, x⟩, ⟨rfl, hx⟩, zero_add x⟩⟩, ?_⟩
    intro x hx
    have hxn := hS hx
    rw [tolNbhd_closure_eq T i] at hxn
    have hsub : ∀ k, minkowskiPow (AddSubgroup.closure (tolNbhd T i) : Set G) k ⊆
        (AddSubgroup.closure (tolNbhd T i) : Set G) := by
      intro k
      induction k with
      | zero => intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact zero_mem _
      | succ m ih =>
        rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        exact add_mem (ih ha) hb
    exact hsub n hxn
  · rintro ⟨A, ⟨i, n, hA⟩, hS⟩
    refine ⟨i, 1, fun x hx => ?_⟩
    have hA_sub : A ⊆ (AddSubgroup.closure (tolNbhd T i) : Set G) := fun y hy =>
      (mem_closure_iff_exists_minkowskiPow (tolNbhd_zero T i) (tolNbhd_symm T i) y).mpr ⟨n, hA hy⟩
    have hx_cl : x ∈ (AddSubgroup.closure (tolNbhd T i) : Set G) :=
      (AddSubgroup.closure_le (K := AddSubgroup.closure (tolNbhd T i))).mpr hA_sub (hS hx)
    rw [← tolNbhd_closure_eq T i] at hx_cl
    exact ⟨⟨0, x⟩, ⟨rfl, hx_cl⟩, zero_add x⟩

/-- **Stage 4 Theorem 2.3 (Audit Point 2 — Genuine Non-Commutation on `C_4`):**
    On the 4-cycle tolerance graph `C_4`, both compositions `Reconstruct ∘ T_cl` (ortholattice of
    `T_cl(C_4)`) and `Bool ∘ Reconstruct` (universal distributive quotient of `L(C_4) = MO_2`) are
    explicitly defined: `|L(T_cl(C_4))| = 2` (nontrivial Boolean algebra `B_1`), whereas EVERY
    distributive lattice homomorphism out of `L(C_4) = MO_2` identifies `⊥ = ⊤` (collapsing to size `1`). -/
theorem c4_reconstruct_tcl_ne_bool_reconstruct :
    let τC4 : Fin 4 → Fin 4 → Prop := fun a b =>
      a = b ∨ (a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val
    let perpC4 : Fin 4 → Fin 4 → Prop := fun a b => ¬ τC4 a b
    let perpCl : Fin 4 → Fin 4 → Prop := fun a b => ¬ Relation.ReflTransGen τC4 a b
    let ortho (p : Fin 4 → Fin 4 → Prop) (A : Set (Fin 4)) : Set (Fin 4) := {y | ∀ a ∈ A, p a y}
    let isClosed (p : Fin 4 → Fin 4 → Prop) (A : Set (Fin 4)) : Prop := ortho p (ortho p A) = A
    -- (1) Reconstruct(T_cl(C_4)) has EXACTLY 2 distinct closed sets: {∅, Set.univ}
    (isClosed perpCl ∅ ∧ isClosed perpCl Set.univ ∧ (∅ : Set (Fin 4)) ≠ Set.univ ∧
     ∀ A : Set (Fin 4), isClosed perpCl A → A = ∅ ∨ A = Set.univ) ∧
    -- (2) In Reconstruct(C_4) = MO_2, singletons {0},{1},{2} are closed with {0} ⊔ {1} = univ,
    --     {2} ∩ {0} = ∅, {2} ∩ {1} = ∅, so ANY distributive quotient forces {2} = ∅ and hence univ = ∅!
    (isClosed perpC4 {0} ∧ isClosed perpC4 {1} ∧ isClosed perpC4 {2} ∧
     ortho perpC4 (ortho perpC4 ({0} ∪ {1})) = Set.univ ∧
     (({2} : Set (Fin 4)) ∩ {0} = ∅) ∧ (({2} : Set (Fin 4)) ∩ {1} = ∅) ∧
     ∀ {D : Type*} [DistribLattice D] (q : Set (Fin 4) → D),
       (∀ A B, isClosed perpC4 A → isClosed perpC4 B → q (A ∩ B) = q A ⊓ q B) →
       (∀ A B, isClosed perpC4 A → isClosed perpC4 B →
         q (ortho perpC4 (ortho perpC4 (A ∪ B))) = q A ⊔ q B) →
       q Set.univ = q ∅) := by
  intro τC4 perpC4 perpCl ortho isClosed
  have hcl_all : ∀ a b : Fin 4, Relation.ReflTransGen τC4 a b := by
    intro a b
    have h0 : ∀ x : Fin 4, Relation.ReflTransGen τC4 0 x := by
      intro x; fin_cases x
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (b := 1) (by decide))
          (Relation.ReflTransGen.single (by decide))
      · exact Relation.ReflTransGen.single (by decide)
    have hsym : ∀ x y, Relation.ReflTransGen τC4 x y → Relation.ReflTransGen τC4 y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hs ih =>
        have hs' : τC4 c b := by
          rcases hs with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h1)
          · exact Or.inr (Or.inl h2)
        exact Relation.ReflTransGen.head hs' ih
    exact Relation.ReflTransGen.trans (hsym 0 a (h0 a)) (h0 b)
  have hcl_empty : isClosed perpCl ∅ := by
    ext x; simp only [ortho, perpCl, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; exact h x (fun a ha => False.elim ha) (hcl_all x x)
  have hcl_univ : isClosed perpCl Set.univ := by
    ext x; simp only [ortho, perpCl, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro a ha; exact False.elim (ha x (Set.mem_univ x) (hcl_all x a))
  have hc0 : isClosed perpC4 {0} := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hc1 : isClosed perpC4 {1} := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hc2 : isClosed perpC4 {2} := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hc3 : isClosed perpC4 {3} := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hc_empty : isClosed perpC4 ∅ := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h; exact h x (fun a ha => False.elim ha) (Or.inl rfl)
  have hc_univ : isClosed perpC4 Set.univ := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro a ha; exact False.elim (ha a (Set.mem_univ a) (Or.inl rfl))
  have hjoin01 : ortho perpC4 (ortho perpC4 ({0} ∪ {1})) = Set.univ := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_univ, iff_true]
    intro a ha
    have h0 := ha 0 (Or.inl rfl)
    have h1 := ha 1 (Or.inr rfl)
    fin_cases a <;> simp_all
  have hjoin23 : ortho perpC4 (ortho perpC4 ({2} ∪ {3})) = Set.univ := by
    ext x; simp only [ortho, perpC4, τC4, Set.mem_univ, iff_true]
    intro a ha
    have h2 := ha 2 (Or.inl rfl)
    have h3 := ha 3 (Or.inr rfl)
    fin_cases a <;> simp_all
  have h20 : ({2} : Set (Fin 4)) ∩ {0} = ∅ := by ext x; fin_cases x <;> simp
  have h21 : ({2} : Set (Fin 4)) ∩ {1} = ∅ := by ext x; fin_cases x <;> simp
  have h30 : ({3} : Set (Fin 4)) ∩ {0} = ∅ := by ext x; fin_cases x <;> simp
  have h31 : ({3} : Set (Fin 4)) ∩ {1} = ∅ := by ext x; fin_cases x <;> simp
  have hcl_only : ∀ A : Set (Fin 4), isClosed perpCl A → A = ∅ ∨ A = Set.univ := by
    intro A hA
    by_cases hne : A.Nonempty
    · right
      rcases hne with ⟨a0, ha0⟩
      rw [← hA]
      ext x
      simp only [ortho, perpCl, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro y hy
      exact False.elim (hy a0 ha0 (hcl_all a0 y))
    · left; exact Set.not_nonempty_iff_eq_empty.mp hne
  refine ⟨⟨hcl_empty, hcl_univ, Set.empty_ne_univ, hcl_only⟩, hc0, hc1, hc2, hjoin01, h20, h21, ?_⟩
  intro D _ q hmeet hjoin
  have hq2 : q {2} = q ∅ := by
    have h1 : q {2} = q ({2} ∩ Set.univ) := by simp
    rw [h1, hmeet _ _ hc2 hc_univ, ← hjoin01, hjoin _ _ hc0 hc1, inf_sup_left,
        ← hmeet _ _ hc2 hc0, ← hmeet _ _ hc2 hc1, h20, h21, sup_idem]
  have hq3 : q {3} = q ∅ := by
    have h1 : q {3} = q ({3} ∩ Set.univ) := by simp
    rw [h1, hmeet _ _ hc3 hc_univ, ← hjoin01, hjoin _ _ hc0 hc1, inf_sup_left,
        ← hmeet _ _ hc3 hc0, ← hmeet _ _ hc3 hc1, h30, h31, sup_idem]
  calc q Set.univ = q (ortho perpC4 (ortho perpC4 ({2} ∪ {3}))) := by rw [hjoin23]
    _ = q {2} ⊔ q {3} := hjoin _ _ hc2 hc3
    _ = q ∅ ⊔ q ∅ := by rw [hq2, hq3]
    _ = q ∅ := sup_idem _

end ClosureAndDescent

/-! ## Section 3 · Fixed-Carrier Bornological Reconstructions on `ℤ[1/p]` (`ℝ`, `ℚ_[p]`, `ℝ × ℚ_[p]`) -/

section FixedCarrierReconstructions

/-- The additive localization `ℤ[1/p] ≤ ℚ` for a natural number `p` (used for prime `p`). -/
def ZInvP (p : ℕ) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ k : ℕ, ∃ a : ℤ, q = (a : ℚ) / (p : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨k1, a1, rfl⟩ ⟨k2, a2, rfl⟩
    by_cases hp0 : p = 0
    · subst hp0
      cases k1 <;> cases k2
      · exact ⟨0, a1 + a2, by simp⟩
      · exact ⟨0, a1, by simp⟩
      · exact ⟨0, a2, by simp⟩
      · exact ⟨0, 0, by simp⟩
    · have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
      refine ⟨k1 + k2, a1 * (p : ℤ) ^ k2 + a2 * (p : ℤ) ^ k1, ?_⟩
      push_cast
      field_simp [hpq]
      rw [pow_add]; ring
  neg_mem' := by
    rintro x ⟨k, a, rfl⟩
    exact ⟨k, -a, by push_cast; ring⟩

/-- Canonical `p`-adic fraction `a / p^k` inside `ZInvP p`. -/
def zInvPMk (p : ℕ) (a : ℤ) (k : ℕ) : ZInvP p :=
  ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩

/-- Canonical embedding `ℤ →+ ZInvP p`. -/
def zInvPInt (p : ℕ) (a : ℤ) : ZInvP p :=
  ⟨(a : ℚ), ⟨0, a, by simp⟩⟩

private theorem zInvP_val_nsmul (p : ℕ) (n : ℕ) (x : ZInvP p) :
    (n • x).val = (n : ℚ) * x.val := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    change (k • x).val + x.val = _
    rw [ih]; push_cast; ring

private theorem zInvP_val_zsmul (p : ℕ) (m : ℤ) (x : ZInvP p) :
    (m • x).val = (m : ℚ) * x.val := by
  cases m with
  | ofNat n => exact zInvP_val_nsmul p n x
  | negSucc n =>
    rw [negSucc_zsmul]
    change -(((n + 1) • x).val) = _
    rw [zInvP_val_nsmul]; push_cast; ring

/-- Covering Archimedean bornology on `ZInvP p`: subsets bounded in `|·|_∞`. -/
def archBorn (p : ℕ) : CoveringGroupBornology (ZInvP p) where
  sets := {S | ∃ M : ℕ, ∀ x ∈ S, |(x.val : ℝ)| ≤ M}
  zero_mem := ⟨0, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; simp⟩
  subset_mem hAB := fun ⟨M, hM⟩ => ⟨M, fun x hx => hM x (hAB hx)⟩
  union_mem := fun ⟨M1, h1⟩ ⟨M2, h2⟩ => ⟨max M1 M2, fun x hx => by
    rcases hx with hx1 | hx2
    · exact le_trans (h1 x hx1) (by exact_mod_cast le_max_left M1 M2)
    · exact le_trans (h2 x hx2) (by exact_mod_cast le_max_right M1 M2)⟩
  neg_mem := fun ⟨M, hM⟩ => ⟨M, fun _ ⟨x, hx, hneg⟩ => by rw [← hneg]; simpa using hM x hx⟩
  add_mem := fun ⟨M1, h1⟩ ⟨M2, h2⟩ => ⟨M1 + M2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ => by
    rw [← hsum]
    change |((a.val + b.val : ℚ) : ℝ)| ≤ ((M1 + M2 : ℕ) : ℝ)
    push_cast
    exact le_trans (abs_add_le _ _) (add_le_add (h1 a ha) (h2 b hb))⟩
  singleton_mem x := ⟨Nat.ceil |(x.val : ℝ)|, fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]; exact Nat.le_ceil _⟩

/-- Covering `p`-adic bornology on `ZInvP p` (for `p` prime): subsets contained in some `p^{-N} ℤ`. -/
def padicBorn (p : ℕ) [hp : Fact p.Prime] : CoveringGroupBornology (ZInvP p) where
  sets := {S | ∃ N : ℕ, ∀ x ∈ S, ∃ a : ℤ, x.val = (a : ℚ) / (p : ℚ) ^ N}
  zero_mem := ⟨0, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact ⟨0, by simp⟩⟩
  subset_mem hAB := fun ⟨N, hN⟩ => ⟨N, fun x hx => hN x (hAB hx)⟩
  union_mem := fun ⟨N1, h1⟩ ⟨N2, h2⟩ => ⟨max N1 N2, fun x hx => by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rcases hx with hx1 | hx2
    · rcases h1 x hx1 with ⟨a, ha⟩
      refine ⟨a * (p : ℤ) ^ (max N1 N2 - N1), ?_⟩
      rw [ha]; push_cast
      have hpow : (p : ℚ) ^ max N1 N2 = (p : ℚ) ^ N1 * (p : ℚ) ^ (max N1 N2 - N1) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_left N1 N2)]
      rw [hpow]; field_simp [hpq]
    · rcases h2 x hx2 with ⟨a, ha⟩
      refine ⟨a * (p : ℤ) ^ (max N1 N2 - N2), ?_⟩
      rw [ha]; push_cast
      have hpow : (p : ℚ) ^ max N1 N2 = (p : ℚ) ^ N2 * (p : ℚ) ^ (max N1 N2 - N2) := by
        rw [← pow_add, Nat.add_sub_of_le (le_max_right N1 N2)]
      rw [hpow]; field_simp [hpq]⟩
  neg_mem := fun ⟨N, hN⟩ => ⟨N, fun _ ⟨x, hx, hneg⟩ => by
    rcases hN x hx with ⟨a, ha⟩
    exact ⟨-a, by rw [← hneg]; change -x.val = _; rw [ha]; push_cast; ring⟩⟩
  add_mem := fun ⟨N1, h1⟩ ⟨N2, h2⟩ => ⟨N1 + N2, fun _ ⟨⟨a, b⟩, ⟨ha, hb⟩, hsum⟩ => by
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rcases h1 a ha with ⟨a1, ha1⟩
    rcases h2 b hb with ⟨a2, ha2⟩
    refine ⟨a1 * (p : ℤ) ^ N2 + a2 * (p : ℤ) ^ N1, ?_⟩
    rw [← hsum]; change a.val + b.val = _
    rw [ha1, ha2]; push_cast; field_simp [hpq]; rw [pow_add]; ring⟩
  singleton_mem x := by
    rcases x.property with ⟨k, a, ha⟩
    exact ⟨k, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact ⟨a, ha⟩⟩

/-- Covering finite-subset bornology `B_fin` on any abelian group `G`. -/
def finBorn (G : Type*) [AddCommGroup G] : CoveringGroupBornology G where
  sets := {S | S.Finite}
  zero_mem := Set.finite_singleton 0
  subset_mem hAB hB := hB.subset hAB
  union_mem hA hB := hA.union hB
  neg_mem hB := hB.image _
  add_mem hA hB := (hA.prod hB).image _
  singleton_mem x := Set.finite_singleton x

/-- Top (total) bornology `B_top` on any abelian group `G` (`Set.univ ∈ B_top`). -/
def topBorn (G : Type*) [AddCommGroup G] : CoveringGroupBornology G where
  sets := Set.univ
  zero_mem := trivial
  subset_mem _ _ := trivial
  union_mem _ _ := trivial
  neg_mem _ := trivial
  add_mem _ _ := trivial
  singleton_mem _ := trivial

/-- **Exact Intersection Identity on `ZInvP p`:** `S` is finite iff `S ∈ archBorn p ∧ S ∈ padicBorn p`. -/
theorem finBorn_ZInvP_eq_inter (p : ℕ) [hp : Fact p.Prime] (S : Set (ZInvP p)) :
    S ∈ (finBorn (ZInvP p)).sets ↔ S ∈ (archBorn p).sets ∧ S ∈ (padicBorn p).sets := by
  constructor
  · intro hfin
    exact ⟨(archBorn p).finite_mem hfin, (padicBorn p).finite_mem hfin⟩
  · rintro ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
    have hppos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hp.out.pos) N
    have hpq : (p : ℚ) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    let K : ℤ := (M : ℤ) * (p : ℤ) ^ N
    have hsub : S ⊆ (fun a : ℤ => zInvPMk p a N) '' Set.Icc (-K) K := by
      intro x hx
      rcases hN x hx with ⟨a, ha⟩
      refine ⟨a, ?_, ?_⟩
      · have hle : |(x.val : ℝ)| ≤ (M : ℝ) := hM x hx
        have haR : |(a : ℝ)| ≤ (K : ℝ) := by
          have hax : (x.val : ℝ) = (a : ℝ) / (p : ℝ) ^ N := by exact_mod_cast ha
          rw [hax, abs_div, abs_of_pos hppos, div_le_iff₀ hppos] at hle
          dsimp only [K]; push_cast; linarith
        have ha1 : (-K : ℝ) ≤ (a : ℝ) := by linarith [(abs_le.mp haR).1]
        have ha2 : (a : ℝ) ≤ (K : ℝ) := (abs_le.mp haR).2
        exact ⟨by exact_mod_cast ha1, by exact_mod_cast ha2⟩
      · ext; exact ha.symm
    exact ((Set.finite_Icc (-K) K).image _).subset hsub

/-! ### 3.1 Archimedean Hyers–Ulam Slope Reconstruction (`BQEnd ℤ B_fin ≃+* ℝ` and `BQEnd (ZInvP p) archBorn ≃+* ℝ`) -/

private theorem hyers_ulam_dyadic {G : Type*} [AddCommGroup G] (φ : G → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hdef : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ C) :
    ∀ (x : G) (n : ℕ), |φ ((2 ^ n : ℕ) • x) - (2 ^ n : ℝ) * φ x| ≤ ((2 ^ n : ℝ) - 1) * C := by
  intro x n
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : (2 ^ (k + 1) : ℕ) • x = (2 ^ k : ℕ) • x + (2 ^ k : ℕ) • x := by
      rw [pow_succ, mul_two, add_nsmul]
    rw [h2]
    have hstep := hdef ((2 ^ k : ℕ) • x) ((2 ^ k : ℕ) • x)
    have hsplit : φ ((2 ^ k : ℕ) • x + (2 ^ k : ℕ) • x) - (2 ^ (k + 1) : ℝ) * φ x =
        (φ ((2 ^ k : ℕ) • x + (2 ^ k : ℕ) • x) - φ ((2 ^ k : ℕ) • x) - φ ((2 ^ k : ℕ) • x)) +
        2 * (φ ((2 ^ k : ℕ) • x) - (2 ^ k : ℝ) * φ x) := by push_cast [pow_succ]; ring
    rw [hsplit]
    calc |(_ : ℝ) + _| ≤ |φ ((2 ^ k : ℕ) • x + (2 ^ k : ℕ) • x) - φ ((2 ^ k : ℕ) • x) - φ ((2 ^ k : ℕ) • x)| +
            |2 * (φ ((2 ^ k : ℕ) • x) - (2 ^ k : ℝ) * φ x)| := abs_add_le _ _
      _ ≤ C + 2 * (((2 ^ k : ℝ) - 1) * C) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact add_le_add hstep (mul_le_mul_of_nonneg_left ih (by norm_num))
      _ = ((2 ^ (k + 1) : ℝ) - 1) * C := by push_cast [pow_succ]; ring

private theorem hyers_ulam_cauchy {G : Type*} [AddCommGroup G] (φ : G → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdef : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ C) (x : G) :
    CauchySeq (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < C + 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨N, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  have hdiff : ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x) - ((2 : ℝ) ^ m)⁻¹ * φ ((2 ^ m : ℕ) • x) =
      ((2 : ℝ) ^ n)⁻¹ * (φ ((2 ^ (n - m) : ℕ) • ((2 ^ m : ℕ) • x)) - (2 ^ (n - m) : ℝ) * φ ((2 ^ m : ℕ) • x)) := by
    have hsm : (2 ^ (n - m) : ℕ) • ((2 ^ m : ℕ) • x) = (2 ^ n : ℕ) • x := by
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel hmn]
    rw [hsm, mul_sub]
    congr 1
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hpow, mul_inv]; field_simp
  rw [Real.dist_eq, abs_sub_comm, hdiff, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (by norm_num) n))]
  have hbd := hyers_ulam_dyadic φ C hC hdef ((2 ^ m : ℕ) • x) (n - m)
  have h1 : ((2 : ℝ) ^ n)⁻¹ * (((2 ^ (n - m) : ℝ) - 1) * C) ≤ ((2 : ℝ)⁻¹) ^ m * C := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hpos_nm : (0 : ℝ) < (2 : ℝ) ^ (n - m) := pow_pos (by norm_num) (n - m)
    rw [hpow, inv_pow, mul_inv]
    have : (2 : ℝ) ^ (n - m) - 1 ≤ (2 : ℝ) ^ (n - m) := by linarith
    calc ((2 : ℝ) ^ (n - m))⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ (n - m) - 1) * C)
        ≤ ((2 : ℝ) ^ (n - m))⁻¹ * ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ (n - m) * C) := by
          gcongr
      _ = ((2 : ℝ) ^ m)⁻¹ * C := by field_simp
  have h2 : ((2 : ℝ)⁻¹) ^ m ≤ ((2 : ℝ)⁻¹) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h3 : ((2 : ℝ)⁻¹) ^ N * C < ε := by
    have hC1 : C < C + 1 := by linarith
    have hlt : ((2 : ℝ)⁻¹) ^ N * (C + 1) < ε := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hN
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) N]
  exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left hbd (by positivity)) h1)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 hC) h3)

private theorem hyers_ulam_exists {G : Type*} [AddCommGroup G] (φ : G → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdef : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ C) :
    ∃ L : G →+ ℝ, (∀ x : G, |φ x - L x| ≤ C) ∧
      ∀ x : G, Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x)) atTop (nhds (L x)) := by
  have hlim : ∀ x : G, ∃ y : ℝ, Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x)) atTop (nhds y) :=
    fun x => cauchySeq_tendsto_of_complete (hyers_ulam_cauchy φ C hC hdef x)
  choose L hL using hlim
  have hdist : ∀ x : G, |φ x - L x| ≤ C := by
    intro x
    have hseq : ∀ n : ℕ, |φ x - ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x)| ≤ C := by
      intro n
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      have heq : φ x - ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x) =
          -((2 : ℝ) ^ n)⁻¹ * (φ ((2 ^ n : ℕ) • x) - (2 ^ n : ℝ) * φ x) := by field_simp; ring
      rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hpos)]
      have hbd := hyers_ulam_dyadic φ C hC hdef x n
      calc ((2 : ℝ) ^ n)⁻¹ * |φ ((2 ^ n : ℕ) • x) - (2 ^ n : ℝ) * φ x|
          ≤ ((2 : ℝ) ^ n)⁻¹ * (((2 ^ n : ℝ) - 1) * C) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 ^ n : ℝ) * C) := by gcongr; linarith
        _ = C := by field_simp
    have ht : Tendsto (fun n : ℕ => |φ x - ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x)|) atTop (nhds |φ x - L x|) :=
      ((tendsto_const_nhds.sub (hL x)).abs)
    exact le_of_tendsto ht (Eventually.of_forall hseq)
  have hadd : ∀ x y : G, L (x + y) = L x + L y := by
    intro x y
    have hdiff : Tendsto (fun n : ℕ =>
        ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • (x + y)) -
        (((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x) + ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • y)))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < C + 1))
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, smul_add]
      have hfac : ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) -
          (((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • x) + ((2 : ℝ) ^ n)⁻¹ * φ ((2 ^ n : ℕ) • y)) =
          ((2 : ℝ) ^ n)⁻¹ * (φ ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) - φ ((2 ^ n : ℕ) • x) - φ ((2 ^ n : ℕ) • y)) := by
        ring
      rw [hfac, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (by norm_num) n))]
      have hstep := hdef ((2 ^ n : ℕ) • x) ((2 ^ n : ℕ) • y)
      have hpow : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ N := by
        rw [← inv_pow]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hlt : ((2 : ℝ)⁻¹) ^ N * (C + 1) < ε := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp hN
      calc ((2 : ℝ) ^ n)⁻¹ * |φ ((2 ^ n : ℕ) • x + (2 ^ n : ℕ) • y) - φ ((2 ^ n : ℕ) • x) - φ ((2 ^ n : ℕ) • y)|
          ≤ ((2 : ℝ) ^ n)⁻¹ * C := mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((2 : ℝ)⁻¹) ^ N * C := mul_le_mul_of_nonneg_right hpow hC
        _ < ε := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) N]
    have ht1 := (hL (x + y)).sub ((hL x).add (hL y))
    have h0 := tendsto_nhds_unique ht1 hdiff
    linarith
  have hzero : L 0 = 0 := by
    have h := hadd 0 0; rw [add_zero] at h; linarith
  refine ⟨{ toFun := L, map_zero' := hzero, map_add' := hadd }, hdist, hL⟩

private theorem addMonoidHom_ZInvP_eq_mul (p : ℕ) [hp : Fact p.Prime] (L : ZInvP p →+ ℝ) (x : ZInvP p) :
    L x = L (zInvPInt p 1) * (x.val : ℝ) := by
  rcases x with ⟨q, k, a, hq⟩
  have hpR : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hmul : (p ^ k : ℕ) • (⟨q, ⟨k, a, hq⟩⟩ : ZInvP p) = a • zInvPInt p 1 := by
    ext
    change ((p ^ k : ℕ) : ℚ) * q = (a : ℚ) * 1
    rw [hq, mul_one]
    have hpq : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    push_cast; field_simp [hpq]
  have hL := congrArg L hmul
  rw [map_nsmul, map_zsmul] at hL
  simp only [nsmul_eq_mul, zsmul_eq_mul] at hL
  have hqR : (q : ℝ) = (a : ℝ) / (p : ℝ) ^ k := by exact_mod_cast hq
  change L ⟨q, ⟨k, a, hq⟩⟩ = L (zInvPInt p 1) * (q : ℝ)
  rw [hqR]
  have hL' : ((p : ℝ) ^ k) * L ⟨q, ⟨k, a, hq⟩⟩ = (a : ℝ) * L (zInvPInt p 1) := by
    simpa [Nat.cast_pow] using hL
  field_simp [hpR]
  linarith

private theorem bqEnd_arch_slope_unique {G : Type*} [AddCommGroup G] (φ : G → ℝ) (L₁ L₂ : G →+ ℝ)
    (C₁ C₂ : ℝ) (h1 : ∀ x, |φ x - L₁ x| ≤ C₁) (h2 : ∀ x, |φ x - L₂ x| ≤ C₂) :
    L₁ = L₂ := by
  ext x
  by_contra hne
  have hpos : 0 < |L₁ x - L₂ x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C₁ + C₂) / |L₁ x - L₂ x|)
  have hbound : |(N : ℝ) * (L₁ x - L₂ x)| ≤ C₁ + C₂ := by
    have hL : (N : ℝ) * (L₁ x - L₂ x) = (L₁ (N • x) - φ (N • x)) + (φ (N • x) - L₂ (N • x)) := by
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [hL]
    calc |(L₁ (N • x) - φ (N • x)) + (φ (N • x) - L₂ (N • x))|
        ≤ |L₁ (N • x) - φ (N • x)| + |φ (N • x) - L₂ (N • x)| := abs_add_le _ _
      _ = |φ (N • x) - L₁ (N • x)| + |φ (N • x) - L₂ (N • x)| := by rw [abs_sub_comm]
      _ ≤ C₁ + C₂ := add_le_add (h1 (N • x)) (h2 (N • x))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at hbound
  have hlt : C₁ + C₂ < (N : ℝ) * |L₁ x - L₂ x| := (div_lt_iff₀ hpos).mp hN
  linarith

/-- Helper: floor-slope map `x ↦ ⌊lam * x⌋` as a `BQMap (ZInvP p) (archBorn p)`. -/
noncomputable def floorSlopeZInvP (p : ℕ) (lam : ℝ) : BQMap (ZInvP p) (archBorn p).toGroupBornologyIdeal where
  toFun x := zInvPInt p (Int.floor (lam * (x.val : ℝ)))
  bornologous {S} hS := by
    rcases hS with ⟨M, hM⟩
    refine ⟨Nat.ceil (|lam| * (M : ℝ) + 1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change |(Int.floor (lam * (x.val : ℝ)) : ℝ)| ≤ _
    have h1 : |(Int.floor (lam * (x.val : ℝ)) : ℝ) - lam * (x.val : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [Int.lt_floor_add_one (lam * (x.val : ℝ))]
      · linarith [Int.floor_le (lam * (x.val : ℝ))]
    have h2 : |(Int.floor (lam * (x.val : ℝ)) : ℝ)| ≤ |lam * (x.val : ℝ)| + 1 := by
      have := abs_add_le ((Int.floor (lam * (x.val : ℝ)) : ℝ) - lam * (x.val : ℝ)) (lam * (x.val : ℝ))
      simp only [sub_add_cancel] at this
      linarith
    have h3 : |lam * (x.val : ℝ)| ≤ |lam| * (M : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg lam)
    exact le_trans h2 (le_trans (add_le_add h3 le_rfl) (Nat.le_ceil _))
  defect_bounded := by
    refine ⟨{y : ZInvP p | |(y.val : ℝ)| ≤ (1 : ℕ)}, ⟨1, fun y hy => hy⟩, fun x y => ?_⟩
    change |((zInvPInt p (Int.floor (lam * ((x + y).val : ℝ))) -
              zInvPInt p (Int.floor (lam * (x.val : ℝ))) -
              zInvPInt p (Int.floor (lam * (y.val : ℝ)))).val : ℝ)| ≤ ((1 : ℕ) : ℝ)
    change |(((Int.floor (lam * ((x.val + y.val : ℚ) : ℝ)) : ℚ) -
              (Int.floor (lam * (x.val : ℝ)) : ℚ) - (Int.floor (lam * (y.val : ℝ)) : ℚ) : ℚ) : ℝ)| ≤ ((1 : ℕ) : ℝ)
    push_cast
    have hadd : lam * ((x.val : ℝ) + (y.val : ℝ)) = lam * (x.val : ℝ) + lam * (y.val : ℝ) := by ring
    rw [hadd, abs_le]
    have hx1 := Int.floor_le (lam * (x.val : ℝ))
    have hx2 := Int.lt_floor_add_one (lam * (x.val : ℝ))
    have hy1 := Int.floor_le (lam * (y.val : ℝ))
    have hy2 := Int.lt_floor_add_one (lam * (y.val : ℝ))
    have hxy1 := Int.floor_le (lam * (x.val : ℝ) + lam * (y.val : ℝ))
    have hxy2 := Int.lt_floor_add_one (lam * (x.val : ℝ) + lam * (y.val : ℝ))
    have hlo : (Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) : ℤ) ≤
        Int.floor (lam * (x.val : ℝ) + lam * (y.val : ℝ)) := by
      exact Int.le_floor.mpr (by push_cast; linarith)
    have hhi : Int.floor (lam * (x.val : ℝ) + lam * (y.val : ℝ)) ≤
        Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) + 1 := by
      have : (Int.floor (lam * (x.val : ℝ) + lam * (y.val : ℝ)) : ℝ) <
          ((Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      have hi : Int.floor (lam * (x.val : ℝ) + lam * (y.val : ℝ)) <
          Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) + 2 := by exact_mod_cast this
      omega
    have hloR : ((Int.floor (lam * (x.val : ℝ)) : ℝ) + (Int.floor (lam * (y.val : ℝ)) : ℝ)) ≤
        (Int.floor (lam * (x.val : ℝ) + lam * (y.val : ℝ)) : ℝ) := by exact_mod_cast hlo
    have hhiR : (Int.floor (lam * (x.val : ℝ) + lam * (y.val : ℝ)) : ℝ) ≤
        ((Int.floor (lam * (x.val : ℝ)) : ℝ) + (Int.floor (lam * (y.val : ℝ)) : ℝ) + 1) := by exact_mod_cast hhi
    constructor <;> linarith

/-- **Stage 4 Theorem 3.1 (Fixed-Carrier Archimedean Reconstruction):**
    For every prime `p`, `BQEnd (ZInvP p) (archBorn p) ≃+* ℝ`. -/
theorem bqEnd_ZInvP_arch_ringEquiv_real (p : ℕ) [hp : Fact p.Prime] :
    Nonempty (BQEnd (ZInvP p) (archBorn p).toGroupBornologyIdeal ≃+* ℝ) := by
  have hex : ∀ f : BQMap (ZInvP p) (archBorn p).toGroupBornologyIdeal,
      ∃ (lam : ℝ) (C : ℝ), 0 ≤ C ∧ ∀ x : ZInvP p, |((f.toFun x).val : ℝ) - lam * (x.val : ℝ)| ≤ C := by
    intro f
    rcases f.defect_bounded with ⟨D, ⟨M, hM⟩, hfd⟩
    have hdef : ∀ x y : ZInvP p, |((f.toFun (x + y)).val : ℝ) - ((f.toFun x).val : ℝ) - ((f.toFun y).val : ℝ)| ≤ (M : ℝ) := by
      intro x y
      have h := hM _ (hfd x y)
      simpa [sub_eq_add_neg] using h
    obtain ⟨L, hL, _⟩ := hyers_ulam_exists (fun x : ZInvP p => ((f.toFun x).val : ℝ)) (M : ℝ) (Nat.cast_nonneg M) hdef
    refine ⟨L (zInvPInt p 1), (M : ℝ), Nat.cast_nonneg M, fun x => ?_⟩
    have := hL x
    rwa [addMonoidHom_ZInvP_eq_mul p L x] at this
  choose slope hslope_C hslope_nn hslope_bd using hex
  have hslope_eq_of_bd : ∀ (f : BQMap (ZInvP p) (archBorn p).toGroupBornologyIdeal) (μ C : ℝ),
      (∀ x : ZInvP p, |((f.toFun x).val : ℝ) - μ * (x.val : ℝ)| ≤ C) → slope f = μ := by
    intro f μ C hμ
    let L1 : ZInvP p →+ ℝ :=
      { toFun := fun x => slope f * (x.val : ℝ)
        map_zero' := by simp
        map_add' := fun x y => by change slope f * ((x.val + y.val : ℚ) : ℝ) = _; push_cast; ring }
    let L2 : ZInvP p →+ ℝ :=
      { toFun := fun x => μ * (x.val : ℝ)
        map_zero' := by simp
        map_add' := fun x y => by change μ * ((x.val + y.val : ℚ) : ℝ) = _; push_cast; ring }
    have heq := bqEnd_arch_slope_unique (fun x : ZInvP p => ((f.toFun x).val : ℝ)) L1 L2
      (hslope_C f) C (hslope_bd f) hμ
    have h1 := congrArg (fun L : ZInvP p →+ ℝ => L (zInvPInt p 1)) heq
    simpa [L1, L2, zInvPInt] using h1
  let Φ : BQEnd (ZInvP p) (archBorn p).toGroupBornologyIdeal → ℝ :=
    Quotient.lift slope fun f g hfg => by
      rcases hfg with ⟨D, ⟨M, hM⟩, hdiff⟩
      refine hslope_eq_of_bd f (slope g) ((M : ℝ) + hslope_C g) fun x => ?_
      have h1 : |((f.toFun x).val : ℝ) - ((g.toFun x).val : ℝ)| ≤ (M : ℝ) := by
        simpa [sub_eq_add_neg] using hM _ (hdiff x)
      have h2 := hslope_bd g x
      calc |((f.toFun x).val : ℝ) - slope g * (x.val : ℝ)|
          = |(((f.toFun x).val : ℝ) - ((g.toFun x).val : ℝ)) + (((g.toFun x).val : ℝ) - slope g * (x.val : ℝ))| := by ring_nf
        _ ≤ |((f.toFun x).val : ℝ) - ((g.toFun x).val : ℝ)| + |((g.toFun x).val : ℝ) - slope g * (x.val : ℝ)| := abs_add_le _ _
        _ ≤ (M : ℝ) + hslope_C g := add_le_add h1 h2
  have hΦ_one : Φ 1 = 1 := by
    change slope (BQMap.id _) = 1
    exact hslope_eq_of_bd (BQMap.id _) 1 0 fun x => by simp [BQMap.id]
  have hΦ_add : ∀ a b, Φ (a + b) = Φ a + Φ b := fun a b => Quotient.inductionOn₂ a b fun f g => by
    change slope (BQMap.add f g) = slope f + slope g
    refine hslope_eq_of_bd (BQMap.add f g) (slope f + slope g) (hslope_C f + hslope_C g) fun x => ?_
    change |((f.toFun x).val + (g.toFun x).val : ℚ) - (slope f + slope g) * (x.val : ℝ)| ≤ _
    push_cast
    calc |((f.toFun x).val : ℝ) + ((g.toFun x).val : ℝ) - (slope f + slope g) * (x.val : ℝ)|
        = |(((f.toFun x).val : ℝ) - slope f * (x.val : ℝ)) + (((g.toFun x).val : ℝ) - slope g * (x.val : ℝ))| := by ring_nf
      _ ≤ |((f.toFun x).val : ℝ) - slope f * (x.val : ℝ)| + |((g.toFun x).val : ℝ) - slope g * (x.val : ℝ)| := abs_add_le _ _
      _ ≤ hslope_C f + hslope_C g := add_le_add (hslope_bd f x) (hslope_bd g x)
  have hΦ_mul : ∀ a b, Φ (a * b) = Φ a * Φ b := fun a b => Quotient.inductionOn₂ a b fun g f => by
    change slope (BQMap.comp g f) = slope g * slope f
    refine hslope_eq_of_bd (BQMap.comp g f) (slope g * slope f)
      (hslope_C g + |slope g| * hslope_C f) fun x => ?_
    change |((g.toFun (f.toFun x)).val : ℝ) - slope g * slope f * (x.val : ℝ)| ≤ _
    have h1 := hslope_bd g (f.toFun x)
    have h2 := hslope_bd f x
    calc |((g.toFun (f.toFun x)).val : ℝ) - slope g * slope f * (x.val : ℝ)|
        = |(((g.toFun (f.toFun x)).val : ℝ) - slope g * ((f.toFun x).val : ℝ)) +
           slope g * (((f.toFun x).val : ℝ) - slope f * (x.val : ℝ))| := by ring_nf
      _ ≤ |((g.toFun (f.toFun x)).val : ℝ) - slope g * ((f.toFun x).val : ℝ)| +
          |slope g * (((f.toFun x).val : ℝ) - slope f * (x.val : ℝ))| := abs_add_le _ _
      _ = |((g.toFun (f.toFun x)).val : ℝ) - slope g * ((f.toFun x).val : ℝ)| +
          |slope g| * |((f.toFun x).val : ℝ) - slope f * (x.val : ℝ)| := by rw [abs_mul]
      _ ≤ hslope_C g + |slope g| * hslope_C f :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun f g hfg => Quotient.sound ?_) hab
    change slope f = slope g at hfg
    refine ⟨{y : ZInvP p | |(y.val : ℝ)| ≤ (Nat.ceil (hslope_C f + hslope_C g) : ℕ)},
      ⟨Nat.ceil (hslope_C f + hslope_C g), fun y hy => hy⟩, fun x => ?_⟩
    change |(((f.toFun x).val - (g.toFun x).val : ℚ) : ℝ)| ≤ _
    push_cast
    have h1 := hslope_bd f x
    have h2 := hslope_bd g x
    rw [hfg] at h1
    have hsum : |((f.toFun x).val : ℝ) - ((g.toFun x).val : ℝ)| ≤ hslope_C f + hslope_C g := by
      have h2' : |slope g * (x.val : ℝ) - ((g.toFun x).val : ℝ)| ≤ hslope_C g := by
        rwa [abs_sub_comm]
      calc |((f.toFun x).val : ℝ) - ((g.toFun x).val : ℝ)|
          = |(((f.toFun x).val : ℝ) - slope g * (x.val : ℝ)) + (slope g * (x.val : ℝ) - ((g.toFun x).val : ℝ))| := by ring_nf
        _ ≤ |((f.toFun x).val : ℝ) - slope g * (x.val : ℝ)| + |slope g * (x.val : ℝ) - ((g.toFun x).val : ℝ)| := abs_add_le _ _
        _ ≤ hslope_C f + hslope_C g := add_le_add h1 h2'
    exact le_trans hsum (Nat.le_ceil _)
  have hΦ_surj : Function.Surjective Φ := by
    intro lam
    refine ⟨Quotient.mk _ (floorSlopeZInvP p lam), ?_⟩
    change slope (floorSlopeZInvP p lam) = lam
    refine hslope_eq_of_bd (floorSlopeZInvP p lam) lam 1 fun x => ?_
    change |(Int.floor (lam * (x.val : ℝ)) : ℝ) - lam * (x.val : ℝ)| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (lam * (x.val : ℝ))], by linarith [Int.floor_le (lam * (x.val : ℝ))]⟩
  let Φhom : BQEnd (ZInvP p) (archBorn p).toGroupBornologyIdeal →+* ℝ :=
    { toFun := Φ
      map_one' := hΦ_one
      map_mul' := hΦ_mul
      map_zero' := by
        have h := hΦ_add 0 0; rw [add_zero] at h; linarith
      map_add' := hΦ_add }
  exact ⟨RingEquiv.ofBijective Φhom ⟨hΦ_inj, hΦ_surj⟩⟩

/-- **Classical Schanuel / A'Campo / Arthan Theorem:** `BQEnd ℤ (finBorn ℤ) ≃+* ℝ`. -/
theorem bqEnd_Z_fin_ringEquiv_real :
    Nonempty (BQEnd ℤ (finBorn ℤ).toGroupBornologyIdeal ≃+* ℝ) := by
  have hfin_iff : ∀ S : Set ℤ, S ∈ (finBorn ℤ).sets ↔ ∃ M : ℕ, ∀ x ∈ S, |(x : ℝ)| ≤ (M : ℝ) := by
    intro S
    constructor
    · intro hfin
      by_cases hne : S.Nonempty
      · let F := hfin.toFinset
        have hFne : (F.image Int.natAbs).Nonempty := by
          rcases hne with ⟨x, hx⟩
          exact ⟨Int.natAbs x, Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)⟩
        refine ⟨(F.image Int.natAbs).max' hFne, fun x hx => ?_⟩
        have hmem : Int.natAbs x ∈ F.image Int.natAbs := Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hx)
        have hle := Finset.le_max' (F.image Int.natAbs) _ hmem
        have hR : (Int.natAbs x : ℝ) ≤ (((F.image Int.natAbs).max' hFne : ℕ) : ℝ) := by exact_mod_cast hle
        have habs : |(x : ℝ)| = (Int.natAbs x : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rwa [habs]
      · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨0, fun _ h => False.elim h⟩
    · rintro ⟨M, hM⟩
      have hsub : S ⊆ Set.Icc (-(M : ℤ)) (M : ℤ) := fun x hx => by
        have h := abs_le.mp (hM x hx)
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      exact (Set.finite_Icc _ _).subset hsub
  have hex : ∀ f : BQMap ℤ (finBorn ℤ).toGroupBornologyIdeal,
      ∃ (lam : ℝ) (C : ℝ), 0 ≤ C ∧ ∀ x : ℤ, |(f.toFun x : ℝ) - lam * (x : ℝ)| ≤ C := by
    intro f
    rcases f.defect_bounded with ⟨D, hD, hfd⟩
    rcases (hfin_iff D).mp hD with ⟨M, hM⟩
    have hdef : ∀ x y : ℤ, |(f.toFun (x + y) : ℝ) - (f.toFun x : ℝ) - (f.toFun y : ℝ)| ≤ (M : ℝ) := by
      intro x y
      have := hM _ (hfd x y)
      push_cast at this
      exact this
    obtain ⟨L, hL, _⟩ := hyers_ulam_exists (fun x : ℤ => (f.toFun x : ℝ)) (M : ℝ) (Nat.cast_nonneg M) hdef
    refine ⟨L 1, (M : ℝ), Nat.cast_nonneg M, fun x => ?_⟩
    have hLx : L x = L 1 * (x : ℝ) := by
      have : x = x • (1 : ℤ) := by simp
      conv_lhs => rw [this]
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
    simpa [hLx] using hL x
  choose slope hslope_C hslope_nn hslope_bd using hex
  have hslope_eq_of_bd : ∀ (f : BQMap ℤ (finBorn ℤ).toGroupBornologyIdeal) (μ C : ℝ),
      (∀ x : ℤ, |(f.toFun x : ℝ) - μ * (x : ℝ)| ≤ C) → slope f = μ := by
    intro f μ C hμ
    let L1 : ℤ →+ ℝ :=
      { toFun := fun x => slope f * (x : ℝ), map_zero' := by simp, map_add' := fun x y => by push_cast; ring }
    let L2 : ℤ →+ ℝ :=
      { toFun := fun x => μ * (x : ℝ), map_zero' := by simp, map_add' := fun x y => by push_cast; ring }
    have heq := bqEnd_arch_slope_unique (fun x : ℤ => (f.toFun x : ℝ)) L1 L2
      (hslope_C f) C (hslope_bd f) hμ
    have h1 := congrArg (fun L : ℤ →+ ℝ => L 1) heq
    simpa [L1, L2] using h1
  let Φ : BQEnd ℤ (finBorn ℤ).toGroupBornologyIdeal → ℝ :=
    Quotient.lift slope fun f g hfg => by
      rcases hfg with ⟨D, hD, hdiff⟩
      rcases (hfin_iff D).mp hD with ⟨M, hM⟩
      refine hslope_eq_of_bd f (slope g) ((M : ℝ) + hslope_C g) fun x => ?_
      have h1 : |(f.toFun x : ℝ) - (g.toFun x : ℝ)| ≤ (M : ℝ) := by
        have := hM _ (hdiff x); push_cast at this; exact this
      have h2 := hslope_bd g x
      calc |(f.toFun x : ℝ) - slope g * (x : ℝ)|
          = |((f.toFun x : ℝ) - (g.toFun x : ℝ)) + ((g.toFun x : ℝ) - slope g * (x : ℝ))| := by ring_nf
        _ ≤ |(f.toFun x : ℝ) - (g.toFun x : ℝ)| + |(g.toFun x : ℝ) - slope g * (x : ℝ)| := abs_add_le _ _
        _ ≤ (M : ℝ) + hslope_C g := add_le_add h1 h2
  have hΦ_one : Φ 1 = 1 := by
    change slope (BQMap.id _) = 1
    exact hslope_eq_of_bd (BQMap.id _) 1 0 fun x => by simp [BQMap.id]
  have hΦ_add : ∀ a b, Φ (a + b) = Φ a + Φ b := fun a b => Quotient.inductionOn₂ a b fun f g => by
    change slope (BQMap.add f g) = slope f + slope g
    refine hslope_eq_of_bd (BQMap.add f g) (slope f + slope g) (hslope_C f + hslope_C g) fun x => ?_
    change |((f.toFun x + g.toFun x : ℤ) : ℝ) - (slope f + slope g) * (x : ℝ)| ≤ _
    push_cast
    calc |(f.toFun x : ℝ) + (g.toFun x : ℝ) - (slope f + slope g) * (x : ℝ)|
        = |((f.toFun x : ℝ) - slope f * (x : ℝ)) + ((g.toFun x : ℝ) - slope g * (x : ℝ))| := by ring_nf
      _ ≤ |(f.toFun x : ℝ) - slope f * (x : ℝ)| + |(g.toFun x : ℝ) - slope g * (x : ℝ)| := abs_add_le _ _
      _ ≤ hslope_C f + hslope_C g := add_le_add (hslope_bd f x) (hslope_bd g x)
  have hΦ_mul : ∀ a b, Φ (a * b) = Φ a * Φ b := fun a b => Quotient.inductionOn₂ a b fun g f => by
    change slope (BQMap.comp g f) = slope g * slope f
    refine hslope_eq_of_bd (BQMap.comp g f) (slope g * slope f)
      (hslope_C g + |slope g| * hslope_C f) fun x => ?_
    change |(g.toFun (f.toFun x) : ℝ) - slope g * slope f * (x : ℝ)| ≤ _
    have h1 := hslope_bd g (f.toFun x)
    have h2 := hslope_bd f x
    calc |(g.toFun (f.toFun x) : ℝ) - slope g * slope f * (x : ℝ)|
        = |((g.toFun (f.toFun x) : ℝ) - slope g * (f.toFun x : ℝ)) +
           slope g * ((f.toFun x : ℝ) - slope f * (x : ℝ))| := by ring_nf
      _ ≤ |(g.toFun (f.toFun x) : ℝ) - slope g * (f.toFun x : ℝ)| +
          |slope g * ((f.toFun x : ℝ) - slope f * (x : ℝ))| := abs_add_le _ _
      _ = |(g.toFun (f.toFun x) : ℝ) - slope g * (f.toFun x : ℝ)| +
          |slope g| * |(f.toFun x : ℝ) - slope f * (x : ℝ)| := by rw [abs_mul]
      _ ≤ hslope_C g + |slope g| * hslope_C f :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun f g hfg => Quotient.sound ?_) hab
    change slope f = slope g at hfg
    refine ⟨{y : ℤ | |(y : ℝ)| ≤ (Nat.ceil (hslope_C f + hslope_C g) : ℕ)},
      (hfin_iff _).mpr ⟨Nat.ceil (hslope_C f + hslope_C g), fun y hy => hy⟩, fun x => ?_⟩
    change |((f.toFun x - g.toFun x : ℤ) : ℝ)| ≤ _
    push_cast
    have h1 := hslope_bd f x; rw [hfg] at h1
    have h2 : |slope g * (x : ℝ) - (g.toFun x : ℝ)| ≤ hslope_C g := by
      rw [abs_sub_comm]; exact hslope_bd g x
    calc |(f.toFun x : ℝ) - (g.toFun x : ℝ)|
        = |((f.toFun x : ℝ) - slope g * (x : ℝ)) + (slope g * (x : ℝ) - (g.toFun x : ℝ))| := by ring_nf
      _ ≤ |(f.toFun x : ℝ) - slope g * (x : ℝ)| + |slope g * (x : ℝ) - (g.toFun x : ℝ)| := abs_add_le _ _
      _ ≤ hslope_C f + hslope_C g := add_le_add h1 h2
      _ ≤ (Nat.ceil (hslope_C f + hslope_C g) : ℕ) := Nat.le_ceil _
  have hΦ_surj : Function.Surjective Φ := by
    intro lam
    let fLam : BQMap ℤ (finBorn ℤ).toGroupBornologyIdeal :=
      { toFun := fun n => Int.floor (lam * (n : ℝ))
        bornologous := fun hS => hS.image _
        defect_bounded := by
          refine ⟨{0, 1}, (Set.finite_singleton 0).union (Set.finite_singleton 1), fun x y => ?_⟩
          have hx1 := Int.floor_le (lam * (x : ℝ))
          have hx2 := Int.lt_floor_add_one (lam * (x : ℝ))
          have hy1 := Int.floor_le (lam * (y : ℝ))
          have hy2 := Int.lt_floor_add_one (lam * (y : ℝ))
          have hxy1 := Int.floor_le (lam * ((x + y : ℤ) : ℝ))
          have hxy2 := Int.lt_floor_add_one (lam * ((x + y : ℤ) : ℝ))
          have hlo : Int.floor (lam * (x : ℝ)) + Int.floor (lam * (y : ℝ)) ≤
              Int.floor (lam * ((x + y : ℤ) : ℝ)) := Int.le_floor.mpr (by push_cast; linarith)
          have hhi : Int.floor (lam * ((x + y : ℤ) : ℝ)) <
              Int.floor (lam * (x : ℝ)) + Int.floor (lam * (y : ℝ)) + 2 := by
            have : (Int.floor (lam * ((x + y : ℤ) : ℝ)) : ℝ) <
                ((Int.floor (lam * (x : ℝ)) + Int.floor (lam * (y : ℝ)) + 2 : ℤ) : ℝ) := by
              push_cast at hxy1 ⊢; linarith
            exact_mod_cast this
          have hcases : Int.floor (lam * ((x + y : ℤ) : ℝ)) - Int.floor (lam * (x : ℝ)) - Int.floor (lam * (y : ℝ)) = 0 ∨
              Int.floor (lam * ((x + y : ℤ) : ℝ)) - Int.floor (lam * (x : ℝ)) - Int.floor (lam * (y : ℝ)) = 1 := by omega
          simpa using hcases }
    refine ⟨Quotient.mk _ fLam, ?_⟩
    change slope fLam = lam
    refine hslope_eq_of_bd fLam lam 1 fun x => ?_
    change |(Int.floor (lam * (x : ℝ)) : ℝ) - lam * (x : ℝ)| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [Int.lt_floor_add_one (lam * (x : ℝ))], by linarith [Int.floor_le (lam * (x : ℝ))]⟩
  let Φhom : BQEnd ℤ (finBorn ℤ).toGroupBornologyIdeal →+* ℝ :=
    { toFun := Φ
      map_one' := hΦ_one
      map_mul' := hΦ_mul
      map_zero' := by have h := hΦ_add 0 0; rw [add_zero] at h; linarith
      map_add' := hΦ_add }
  exact ⟨RingEquiv.ofBijective Φhom ⟨hΦ_inj, hΦ_surj⟩⟩

/-! ### 3.2 `p`-Adic Reconstruction (`BQEnd (ZInvP p) (padicBorn p) ≃+* ℚ_[p]`) & Mixed-Place `ℝ × ℚ_[p]` -/

private theorem zInvP_norm_le_pow (p : ℕ) [hp : Fact p.Prime] {x : ZInvP p} {N : ℕ}
    (hx : ∃ a : ℤ, x.val = (a : ℚ) / (p : ℚ) ^ N) :
    ‖(x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
  rcases hx with ⟨a, ha⟩
  rw [ha]
  push_cast
  rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  have ha1 : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one a
  calc ‖(a : ℚ_[p])‖ * (p : ℝ) ^ N ≤ 1 * (p : ℝ) ^ N :=
        mul_le_mul_of_nonneg_right ha1 (by positivity)
    _ = (p : ℝ) ^ N := one_mul _

private theorem zInvP_mem_padic_of_norm_le (p : ℕ) [hp : Fact p.Prime] {x : ZInvP p} {N : ℕ}
    (hnorm : ‖(x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ N) :
    ∃ a : ℤ, x.val = (a : ℚ) / (p : ℚ) ^ N := by
  rcases x with ⟨q, k, a, rfl⟩
  by_cases hk : k ≤ N
  · refine ⟨a * (p : ℤ) ^ (N - k), ?_⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    push_cast
    have hpow : (p : ℚ) ^ N = (p : ℚ) ^ k * (p : ℚ) ^ (N - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow]; field_simp [hpq]
  · have hNk : N ≤ k := by omega
    have hnorm_mul : ‖(((a : ℚ) / (p : ℚ) ^ (k - N) : ℚ) : ℚ_[p])‖ ≤ 1 := by
      have hpR : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hp.out.pos) N
      have hrewrite : (((a : ℚ) / (p : ℚ) ^ (k - N) : ℚ) : ℚ_[p]) =
          ((p : ℚ_[p]) ^ N) * ((((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p])) := by
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpow : (p : ℚ) ^ k = (p : ℚ) ^ N * (p : ℚ) ^ (k - N) := by
          rw [← pow_add, Nat.add_sub_of_le hNk]
        push_cast [hpow]
        have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        field_simp [hpQ]
      rw [hrewrite, norm_mul, norm_pow, Padic.norm_p, inv_pow]
      calc ((p : ℝ) ^ N)⁻¹ * ‖(((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p])‖
          ≤ ((p : ℝ) ^ N)⁻¹ * (p : ℝ) ^ N := mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpR)
    -- Since ‖a / p^{k-N}‖_p ≤ 1, p^{k-N} divides a!
    have hdvd : ((p : ℤ) ^ (k - N)) ∣ a := by
      have hnorm_a : ‖(a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((k - N : ℕ) : ℤ)) := by
        push_cast at hnorm_mul
        rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul] at hnorm_mul
        have hpos : (0 : ℝ) < (p : ℝ) ^ (k - N) := pow_pos (Nat.cast_pos.mpr hp.out.pos) (k - N)
        rw [zpow_neg, zpow_natCast, ← one_div, le_div_iff₀ hpos]
        exact hnorm_mul
      exact (Padic.norm_int_le_pow_iff_dvd a (k - N)).mp hnorm_a
    rcases hdvd with ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpow : (p : ℚ) ^ k = (p : ℚ) ^ N * (p : ℚ) ^ (k - N) := by
      rw [← pow_add, Nat.add_sub_of_le hNk]
    push_cast [hpow]; field_simp [hpq]

private theorem padic_defect_zsmul (p : ℕ) [hp : Fact p.Prime] (f : ZInvP p → ZInvP p) (N : ℕ)
    (hdef : ∀ x y : ZInvP p, ‖((f (x + y) - f x - f y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N) :
    ∀ (m : ℤ) (x : ZInvP p), ‖((f (m • x) - m • f x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
  have hnat : ∀ (n : ℕ) (x : ZInvP p), ‖((f (n • x) - n • f x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
    intro n x
    induction n with
    | zero =>
      have h0 := hdef 0 0
      simp only [zero_add, zero_smul, sub_zero] at h0 ⊢
      have heq : (f 0 - f 0 - f 0).val = -(f 0).val := by
        change (f 0).val - (f 0).val - (f 0).val = -(f 0).val; ring
      rw [heq] at h0; simpa using h0
    | succ k ih =>
      have hstep := hdef (k • x) x
      have hrew : ((f ((k + 1) • x) - (k + 1) • f x).val : ℚ_[p]) =
          ((f (k • x + x) - f (k • x) - f x).val : ℚ_[p]) +
          ((f (k • x) - k • f x).val : ℚ_[p]) := by
        have h1 : (k + 1) • x = k • x + x := succ_nsmul x k
        have h2 : (k + 1) • f x = k • f x + f x := succ_nsmul (f x) k
        rw [h1, h2]
        have hval : (f (k • x + x) - (k • f x + f x)).val =
            (f (k • x + x) - f (k • x) - f x).val + (f (k • x) - k • f x).val := by
          change (f (k • x + x)).val - ((k • f x).val + (f x).val) =
            ((f (k • x + x)).val - (f (k • x)).val - (f x).val) + ((f (k • x)).val - (k • f x).val)
          ring
        rw [hval]; push_cast; rfl
      rw [hrew]
      exact le_trans (Padic.nonarchimedean _ _) (max_le hstep ih)
  intro m x
  cases m with
  | ofNat n => simpa using hnat n x
  | negSucc n =>
    have h0 := hdef 0 0
    have hf0 : ‖((f 0).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
      simp only [zero_add] at h0
      have heq : (f 0 - f 0 - f 0).val = -(f 0).val := by
        change (f 0).val - (f 0).val - (f 0).val = -(f 0).val; ring
      rw [heq] at h0; simpa using h0
    have hneg : ∀ y : ZInvP p, ‖((f (-y) + f y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
      intro y
      have hd := hdef (-y) y
      rw [neg_add_cancel] at hd
      have hrew : ((f (-y) + f y).val : ℚ_[p]) =
          ((f 0).val : ℚ_[p]) - ((f 0 - f (-y) - f y).val : ℚ_[p]) := by
        have hval : (f (-y) + f y).val = (f 0).val - (f 0 - f (-y) - f y).val := by
          change (f (-y)).val + (f y).val = (f 0).val - ((f 0).val - (f (-y)).val - (f y).val); ring
        rw [hval]; push_cast; rfl
      rw [hrew, sub_eq_add_neg]
      exact le_trans (Padic.nonarchimedean _ _) (max_le hf0 (by rw [norm_neg]; exact hd))
    have h1 := hnat (n + 1) (-x)
    have h2 := hneg x
    have hrew : ((f (Int.negSucc n • x) - Int.negSucc n • f x).val : ℚ_[p]) =
        ((f ((n + 1) • (-x)) - (n + 1) • f (-x)).val : ℚ_[p]) +
        ((n + 1 : ℕ) : ℚ_[p]) * ((f (-x) + f x).val : ℚ_[p]) := by
      have hs1 : Int.negSucc n • x = (n + 1) • (-x) := by rw [negSucc_zsmul, smul_neg]
      have hs2 : Int.negSucc n • f x = -((n + 1) • f x) := negSucc_zsmul (f x) n
      rw [hs1, hs2]
      have hval : (f ((n + 1) • (-x)) - -((n + 1) • f x)).val =
          (f ((n + 1) • (-x)) - (n + 1) • f (-x)).val + ((n + 1 : ℕ) : ℚ) * (f (-x) + f x).val := by
        change (f ((n + 1) • (-x))).val - -(((n + 1) • f x).val) =
          ((f ((n + 1) • (-x))).val - ((n + 1) • f (-x)).val) + ((n + 1 : ℕ) : ℚ) * ((f (-x)).val + (f x).val)
        rw [zInvP_val_nsmul, zInvP_val_nsmul]; ring
      rw [hval]; push_cast; rfl
    rw [hrew]
    refine le_trans (Padic.nonarchimedean _ _) (max_le h1 ?_)
    rw [norm_mul]
    have hn1 : ‖((n + 1 : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa using Padic.norm_int_le_one (n + 1 : ℤ)
    calc ‖((n + 1 : ℕ) : ℚ_[p])‖ * ‖((f (-x) + f x).val : ℚ_[p])‖
        ≤ 1 * (p : ℝ) ^ N := mul_le_mul hn1 h2 (norm_nonneg _) zero_le_one
      _ = (p : ℝ) ^ N := one_mul _

/-- Helper: `p`-adic fractional-part quasi-endomorphism `g_α` on `ZInvP p` for any `α : ℚ_[p]`,
    simultaneously bounded in `[0, 1 / p^K)` (`archBorn p`) AND bornologous for `padicBorn p`! -/
private theorem padicFracMap (p : ℕ) [hp : Fact p.Prime] (α : ℚ_[p]) :
    ∃ (K : ℕ) (g : ZInvP p → ZInvP p),
      (∀ x : ZInvP p, 0 ≤ (g x).val ∧ (g x).val < 1 / (p : ℚ) ^ K) ∧
      (∀ x y : ZInvP p, (g (x + y) - g x - g y).val = 0 ∨ (g (x + y) - g x - g y).val = -(1 / (p : ℚ) ^ K)) ∧
      (∀ {S : Set (ZInvP p)}, S ∈ (padicBorn p).sets → g '' S ∈ (padicBorn p).sets) ∧
      (∀ x : ZInvP p, ‖((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ K) := by
  -- Pick K : ℕ such that ‖p^K * α‖ ≤ 1, so u := ⟨p^K * α, ...⟩ : ℤ_[p]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖(p : ℚ_[p]) ^ K * α‖ ≤ 1 := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one (by linarith [norm_nonneg α] : 0 < ‖α‖ + 1))
      (by
        have h2 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
        exact inv_lt_one_of_one_lt₀ h2)
    refine ⟨K, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    have hlt : ((p : ℝ) ^ K)⁻¹ * (‖α‖ + 1) < 1 := by
      have := (lt_div_iff₀ (by linarith [norm_nonneg α])).mp hK
      rwa [inv_pow] at this
    have hnn : 0 ≤ ((p : ℝ) ^ K)⁻¹ := by positivity
    nlinarith
  let u : ℤ_[p] := ⟨(p : ℚ_[p]) ^ K * α, hK⟩
  -- For any x ∈ ZInvP p, choose canonical denominator via Classical.choose and take
  -- g(x) = (((u.appr k : ℤ) * a) % (p^k : ℤ)) / p^(K + k)!
  have hppos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.out.pos
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  -- Key invariance: the fractional value depends ONLY on x.val, NOT on the representation (k, a)!
  let valOf : ℕ → ℤ → ℚ := fun k a =>
    ((((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) : ℤ) : ℚ) / (p : ℚ) ^ (K + k)
  have hval_inv : ∀ (k₁ k₂ : ℕ) (a₁ a₂ : ℤ),
      (a₁ : ℚ) / (p : ℚ) ^ k₁ = (a₂ : ℚ) / (p : ℚ) ^ k₂ → valOf k₁ a₁ = valOf k₂ a₂ := by
    intro k₁ k₂ a₁ a₂ hq
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ a₁ a₂
    · exact (this k₂ k₁ a₂ a₁ hq.symm (le_of_not_ge hle)).symm
    have ha2 : a₂ = a₁ * (p : ℤ) ^ (k₂ - k₁) := by
      have hpow : (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hq' : (a₂ : ℚ) = (a₁ : ℚ) * (p : ℚ) ^ (k₂ - k₁) := by
        rw [hpow] at hq
        have hp1 : (p : ℚ) ^ k₁ ≠ 0 := pow_ne_zero k₁ hpq
        have hp2 : (p : ℚ) ^ (k₂ - k₁) ≠ 0 := pow_ne_zero (k₂ - k₁) hpq
        field_simp [hp1, hp2] at hq
        linarith
      exact_mod_cast hq'
    subst ha2
    have hdvd : p ^ k₁ ∣ u.appr k₂ - u.appr k₁ := PadicInt.dvd_appr_sub_appr u k₁ k₂ hle
    have hmono : u.appr k₁ ≤ u.appr k₂ := PadicInt.appr_mono u hle
    have hmod_eq : ((u.appr k₂ : ℤ) * (a₁ * (p : ℤ) ^ (k₂ - k₁))) % ((p : ℤ) ^ k₂) =
        (((u.appr k₁ : ℤ) * a₁) % ((p : ℤ) ^ k₁)) * (p : ℤ) ^ (k₂ - k₁) := by
      have hpowZ : (p : ℤ) ^ k₂ = (p : ℤ) ^ (k₂ - k₁) * (p : ℤ) ^ k₁ := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have hlhs : (u.appr k₂ : ℤ) * (a₁ * (p : ℤ) ^ (k₂ - k₁)) =
          (p : ℤ) ^ (k₂ - k₁) * ((u.appr k₂ : ℤ) * a₁) := by ring
      rw [hpowZ, hlhs, Int.mul_emod_mul_of_pos _ _ (pow_pos hppos (k₂ - k₁)), mul_comm ((p : ℤ) ^ (k₂ - k₁))]
      congr 1
      rcases hdvd with ⟨t, ht⟩
      have hu2 : (u.appr k₂ : ℤ) = (u.appr k₁ : ℤ) + (p : ℤ) ^ k₁ * (t : ℤ) := by
        have : u.appr k₂ = u.appr k₁ + p ^ k₁ * t := by omega
        exact_mod_cast this
      rw [hu2, add_mul, mul_assoc, Int.add_mul_emod_self_left]
    dsimp only [valOf]
    rw [hmod_eq]
    have hpowQ : (p : ℚ) ^ (K + k₂) = (p : ℚ) ^ (K + k₁) * (p : ℚ) ^ (k₂ - k₁) := by
      rw [← pow_add]; congr 1; omega
    push_cast [hpowQ]
    have hpn : (p : ℚ) ^ (k₂ - k₁) ≠ 0 := pow_ne_zero _ hpq
    field_simp [hpn]
  let g : ZInvP p → ZInvP p := fun x =>
    let k := x.property.choose
    let a := x.property.choose_spec.choose
    zInvPMk p (((u.appr k : ℤ) * a) % ((p : ℤ) ^ k)) (K + k)
  have hg_eval : ∀ (x : ZInvP p) (k : ℕ) (a : ℤ), x.val = (a : ℚ) / (p : ℚ) ^ k →
      (g x).val = valOf k a := by
    intro x k a hx
    dsimp only [g, zInvPMk]
    exact hval_inv x.property.choose k x.property.choose_spec.choose a (x.property.choose_spec.choose_spec.symm.trans hx)
  have hrange : ∀ x : ZInvP p, 0 ≤ (g x).val ∧ (g x).val < 1 / (p : ℚ) ^ K := by
    intro x
    rcases x.property with ⟨k, a, hx⟩
    rw [hg_eval x k a hx]
    dsimp only [valOf]
    have hpk_pos : (0 : ℤ) < (p : ℤ) ^ k := pow_pos hppos k
    have hmod_nn : 0 ≤ ((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) := Int.emod_nonneg _ (ne_of_gt hpk_pos)
    have hmod_lt : ((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) < (p : ℤ) ^ k := Int.emod_lt_of_pos _ hpk_pos
    have hpkQ_pos : (0 : ℚ) < (p : ℚ) ^ (K + k) := pow_pos (Nat.cast_pos.mpr hp.out.pos) (K + k)
    constructor
    · exact div_nonneg (by exact_mod_cast hmod_nn) (le_of_lt hpkQ_pos)
    · rw [div_lt_div_iff₀ hpkQ_pos (pow_pos (Nat.cast_pos.mpr hp.out.pos) K), one_mul, pow_add]
      have h1 : ((((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) : ℤ) : ℚ) < (p : ℚ) ^ k := by exact_mod_cast hmod_lt
      have hposK : (0 : ℚ) < (p : ℚ) ^ K := pow_pos (Nat.cast_pos.mpr hp.out.pos) K
      nlinarith
  have hdef : ∀ x y : ZInvP p, (g (x + y) - g x - g y).val = 0 ∨ (g (x + y) - g x - g y).val = -(1 / (p : ℚ) ^ K) := by
    intro x y
    rcases x.property with ⟨k1, a1, hx⟩
    rcases y.property with ⟨k2, a2, hy⟩
    let k := k1 + k2
    let b1 : ℤ := a1 * (p : ℤ) ^ k2
    let b2 : ℤ := a2 * (p : ℤ) ^ k1
    have hx' : x.val = (b1 : ℚ) / (p : ℚ) ^ k := by
      rw [hx]; dsimp only [b1, k]; push_cast; rw [pow_add]; field_simp [hpq]
    have hy' : y.val = (b2 : ℚ) / (p : ℚ) ^ k := by
      rw [hy]; dsimp only [b2, k]; push_cast; rw [pow_add]; field_simp [hpq]
    have hxy' : (x + y).val = ((b1 + b2 : ℤ) : ℚ) / (p : ℚ) ^ k := by
      change x.val + y.val = _; rw [hx', hy']; push_cast; ring
    change (g (x + y)).val - (g x).val - (g y).val = 0 ∨ (g (x + y)).val - (g x).val - (g y).val = _
    rw [hg_eval (x + y) k (b1 + b2) hxy', hg_eval x k b1 hx', hg_eval y k b2 hy']
    dsimp only [valOf]
    set M : ℤ := (p : ℤ) ^ k
    have hMpos : 0 < M := pow_pos hppos k
    set r1 : ℤ := ((u.appr k : ℤ) * b1) % M
    set r2 : ℤ := ((u.appr k : ℤ) * b2) % M
    have hr1_nn : 0 ≤ r1 := Int.emod_nonneg _ (ne_of_gt hMpos)
    have hr1_lt : r1 < M := Int.emod_lt_of_pos _ hMpos
    have hr2_nn : 0 ≤ r2 := Int.emod_nonneg _ (ne_of_gt hMpos)
    have hr2_lt : r2 < M := Int.emod_lt_of_pos _ hMpos
    have hsum_mod : ((u.appr k : ℤ) * (b1 + b2)) % M = (r1 + r2) % M := by
      rw [mul_add, Int.add_emod]
    rw [hsum_mod]
    by_cases hlt : r1 + r2 < M
    · left
      rw [Int.emod_eq_of_lt (by omega) hlt]; push_cast; ring
    · right
      have hge : M ≤ r1 + r2 := by omega
      have hlt2 : r1 + r2 - M < M := by omega
      have hmod2 : (r1 + r2) % M = r1 + r2 - M := by
        have hsumM : r1 + r2 = (r1 + r2 - M) + M * 1 := by ring
        conv_lhs => rw [hsumM]
        rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod,
            Int.emod_eq_of_lt (by omega) hlt2]
      rw [hmod2]
      have hpowQ : (p : ℚ) ^ (K + k) = (p : ℚ) ^ K * (M : ℚ) := by
        dsimp only [M]; push_cast; rw [pow_add]
      rw [hpowQ]; push_cast
      have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hMpos
      have hKQ : (p : ℚ) ^ K ≠ 0 := pow_ne_zero K hpq
      field_simp [hMQ, hKQ]; ring
  have hborn : ∀ {S : Set (ZInvP p)}, S ∈ (padicBorn p).sets → g '' S ∈ (padicBorn p).sets := by
    rintro S ⟨N, hN⟩
    refine ⟨K + N, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rcases hN x hx with ⟨a, ha⟩
    refine ⟨((u.appr N : ℤ) * a) % ((p : ℤ) ^ N), ?_⟩
    exact hg_eval x N a ha
  have happrox : ∀ x : ZInvP p, ‖((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ K := by
    intro x
    rcases x.property with ⟨k, a, hx⟩
    rw [hg_eval x k a hx]
    dsimp only [valOf]
    have hdiv_mod : (((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) : ℤ) =
        (u.appr k : ℤ) * a - ((p : ℤ) ^ k) * (((u.appr k : ℤ) * a) / ((p : ℤ) ^ k)) := by
      have := Int.emod_add_mul_ediv ((u.appr k : ℤ) * a) ((p : ℤ) ^ k)
      linarith
    set q_div : ℤ := ((u.appr k : ℤ) * a) / ((p : ℤ) ^ k)
    have hrew : ((((u.appr k : ℤ) * a) % ((p : ℤ) ^ k) : ℤ) : ℚ_[p]) / (p : ℚ_[p]) ^ (K + k) -
        α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
        (((u.appr k : ℚ_[p]) - (u : ℚ_[p])) * (a : ℚ_[p])) / (p : ℚ_[p]) ^ (K + k) -
        (q_div : ℚ_[p]) / (p : ℚ_[p]) ^ K := by
      have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have huval : (u : ℚ_[p]) = (p : ℚ_[p]) ^ K * α := rfl
      rw [hdiv_mod, huval]
      push_cast [pow_add]
      field_simp [hpQ]
      ring
    rw [hx]
    push_cast
    rw [hrew, sub_eq_add_neg]
    refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
    · -- First term: ‖(u.appr k - u) * a / p^(K+k)‖ ≤ p^(-k) * 1 * p^(K+k) = p^K!
      have hspec : u - (u.appr k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := PadicInt.appr_spec k u
      have hu_norm : ‖(u.appr k : ℚ_[p]) - (u : ℚ_[p])‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
        rw [norm_sub_rev]
        have h := (PadicInt.norm_le_pow_iff_mem_span_pow (u - (u.appr k : ℤ_[p])) k).mpr hspec
        rw [zpow_neg, zpow_natCast] at h
        exact h
      rw [norm_div, norm_mul, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      have ha1 : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one a
      have hpos : (0 : ℝ) < (p : ℝ) ^ (K + k) := pow_pos (Nat.cast_pos.mpr hp.out.pos) (K + k)
      have h1 : ‖(u.appr k : ℚ_[p]) - (u : ℚ_[p])‖ * ‖(a : ℚ_[p])‖ ≤ ((p : ℝ) ^ k)⁻¹ := by
        calc ‖(u.appr k : ℚ_[p]) - (u : ℚ_[p])‖ * ‖(a : ℚ_[p])‖
            ≤ ((p : ℝ) ^ k)⁻¹ * 1 := mul_le_mul hu_norm ha1 (norm_nonneg _) (by positivity)
          _ = ((p : ℝ) ^ k)⁻¹ := mul_one _
      calc ‖(u.appr k : ℚ_[p]) - (u : ℚ_[p])‖ * ‖(a : ℚ_[p])‖ * (p : ℝ) ^ (K + k)
          ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ (K + k) := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
        _ = (p : ℝ) ^ K := by
          rw [pow_add]
          have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          field_simp [hpk]
    · -- Second term: ‖-q_div / p^K‖ ≤ p^K!
      rw [norm_neg, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      have hq1 : ‖(q_div : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one q_div
      calc ‖(q_div : ℚ_[p])‖ * (p : ℝ) ^ K ≤ 1 * (p : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right hq1 (by positivity)
        _ = (p : ℝ) ^ K := one_mul _
  exact ⟨K, g, hrange, hdef, hborn, happrox⟩

/-- **Stage 4 Theorem 3.2 (Fixed-Carrier `p`-Adic Reconstruction — Audit Point 8; cf. Hermans / Kionke):**
    For every prime `p`, `BQEnd (ZInvP p) (padicBorn p) ≃+* ℚ_[p]`, machine-verifying the
    `p`-adic quasi-endomorphism construction (following T. D. J. Hermans and S. Kionke) on the
    exact same fixed additive carrier `ZInvP p` as `bqEnd_ZInvP_arch_ringEquiv_real`. -/
theorem bqEnd_ZInvP_padic_ringEquiv_Qp (p : ℕ) [hp : Fact p.Prime] :
    Nonempty (BQEnd (ZInvP p) (padicBorn p).toGroupBornologyIdeal ≃+* ℚ_[p]) := by
  have hex : ∀ f : BQMap (ZInvP p) (padicBorn p).toGroupBornologyIdeal,
      ∃ (β : ℚ_[p]) (N : ℕ), ∀ x : ZInvP p, ‖((f.toFun x).val : ℚ_[p]) - β * (x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ N := by
    intro f
    rcases f.defect_bounded with ⟨D, ⟨N, hN⟩, hfd⟩
    have hdef : ∀ x y : ZInvP p, ‖((f.toFun (x + y) - f.toFun x - f.toFun y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N :=
      fun x y => zInvP_norm_le_pow p (hN _ (hfd x y))
    let b : ℕ → ℚ_[p] := fun n => (p : ℚ_[p]) ^ n * ((f.toFun (zInvPMk p 1 n)).val : ℚ_[p])
    have hb_step : ∀ {m n : ℕ}, m ≤ n → ‖b m - b n‖ ≤ (p : ℝ) ^ N / (p : ℝ) ^ m := by
      intro m n hmn
      have hsm : ((p ^ (n - m) : ℕ) : ℤ) • zInvPMk p 1 n = zInvPMk p 1 m := by
        ext
        change (((p ^ (n - m) : ℕ) : ℤ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = (1 : ℚ) / (p : ℚ) ^ m
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpow : (p : ℚ) ^ n = (p : ℚ) ^ m * (p : ℚ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        push_cast [hpow]; field_simp [hpq]
      have hz := padic_defect_zsmul p f.toFun N hdef ((p ^ (n - m) : ℕ) : ℤ) (zInvPMk p 1 n)
      rw [hsm] at hz
      have hrew : b m - b n = (p : ℚ_[p]) ^ m *
          ((f.toFun (zInvPMk p 1 m) - ((p ^ (n - m) : ℕ) : ℤ) • f.toFun (zInvPMk p 1 n)).val : ℚ_[p]) := by
        dsimp only [b]
        have hpow : (p : ℚ_[p]) ^ n = (p : ℚ_[p]) ^ m * (p : ℚ_[p]) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        rw [hpow]
        have hval : (f.toFun (zInvPMk p 1 m) - ((p ^ (n - m) : ℕ) : ℤ) • f.toFun (zInvPMk p 1 n)).val =
            (f.toFun (zInvPMk p 1 m)).val - ((p : ℚ) ^ (n - m)) * (f.toFun (zInvPMk p 1 n)).val := by
          change (f.toFun (zInvPMk p 1 m)).val - (((p ^ (n - m) : ℕ) : ℤ) • f.toFun (zInvPMk p 1 n)).val = _
          rw [zInvP_val_zsmul]; push_cast; rfl
        rw [hval]; push_cast; ring
      rw [hrew, norm_mul, norm_pow, Padic.norm_p, inv_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hb_cauchy : CauchySeq b := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpN_pos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hp.out.pos) N
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hpN_pos)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < (p : ℝ)))
      refine ⟨M, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm]
      calc ‖b m - b n‖ ≤ (p : ℝ) ^ N / (p : ℝ) ^ m := hb_step hmn
        _ = ((p : ℝ)⁻¹) ^ m * (p : ℝ) ^ N := by rw [inv_pow, div_eq_inv_mul]
        _ ≤ ((p : ℝ)⁻¹) ^ M * (p : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
              (le_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))) hm) (le_of_lt hpN_pos)
        _ < ε := (lt_div_iff₀ hpN_pos).mp hM
    obtain ⟨β, hβ⟩ := cauchySeq_tendsto_of_complete hb_cauchy
    refine ⟨β, N, fun x => ?_⟩
    rcases x with ⟨q, k, a, rfl⟩
    -- Step 1: ‖b k - β‖ ≤ p^N / p^k
    have hbk : ‖b k - β‖ ≤ (p : ℝ) ^ N / (p : ℝ) ^ k := by
      have ht : Tendsto (fun n : ℕ => ‖b k - b n‖) atTop (nhds ‖b k - β‖) :=
        (tendsto_const_nhds.sub hβ).norm
      exact le_of_tendsto ht (eventually_atTop.mpr ⟨k, fun n hn => hb_step hn⟩)
    -- Step 2: ‖f(a/p^k) - a * f(1/p^k)‖ ≤ p^N
    have hax : a • zInvPMk p 1 k = ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩ := by
      ext; rw [zInvP_val_zsmul]; dsimp [zInvPMk]; ring
    have hstep1 := padic_defect_zsmul p f.toFun N hdef a (zInvPMk p 1 k)
    rw [hax] at hstep1
    -- Step 3: ‖a * f(1/p^k) - β * (a / p^k)‖ ≤ p^N
    have hstep2 : ‖(a : ℚ_[p]) * ((f.toFun (zInvPMk p 1 k)).val : ℚ_[p]) -
        β * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k)‖ ≤ (p : ℝ) ^ N := by
      have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hrew : (a : ℚ_[p]) * ((f.toFun (zInvPMk p 1 k)).val : ℚ_[p]) -
          β * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k) =
          (a : ℚ_[p]) / (p : ℚ_[p]) ^ k * (b k - β) := by
        dsimp only [b]; field_simp [hpQ]
      rw [hrew, norm_mul, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
      have ha1 : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one a
      have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      calc ‖(a : ℚ_[p])‖ * (p : ℝ) ^ k * ‖b k - β‖
          ≤ 1 * (p : ℝ) ^ k * ((p : ℝ) ^ N / (p : ℝ) ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) hbk (norm_nonneg _) (by positivity)
        _ = (p : ℝ) ^ N := by field_simp [hpk]
    -- Combine by ultrametric triangle inequality!
    have hcomb : ((((f.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩).val : ℚ) : ℚ_[p]) -
        β * (((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p])) =
        ((f.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩ - a • f.toFun (zInvPMk p 1 k)).val : ℚ_[p]) +
        ((a : ℚ_[p]) * ((f.toFun (zInvPMk p 1 k)).val : ℚ_[p]) - β * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k)) := by
      have hval : (f.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩ - a • f.toFun (zInvPMk p 1 k)).val =
          (f.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩).val - (a : ℚ) * (f.toFun (zInvPMk p 1 k)).val := by
        change (f.toFun _).val - (a • f.toFun (zInvPMk p 1 k)).val = _
        rw [zInvP_val_zsmul]
      rw [hval]; push_cast; ring
    rw [hcomb]
    exact le_trans (Padic.nonarchimedean _ _) (max_le hstep1 hstep2)
  choose pslope hpN hpbd using hex
  have hpslope_unique : ∀ (f : BQMap (ZInvP p) (padicBorn p).toGroupBornologyIdeal) (γ : ℚ_[p]) (C : ℝ),
      (∀ x : ZInvP p, ‖((f.toFun x).val : ℚ_[p]) - γ * (x.val : ℚ_[p])‖ ≤ C) → pslope f = γ := by
    intro f γ C hγ
    by_contra hne
    have hpos : 0 < ‖pslope f - γ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let Bmax : ℝ := max ((p : ℝ) ^ hpN f) C
    have hBpos : 0 < Bmax + 1 := by
      have h1 : (0 : ℝ) < (p : ℝ) ^ hpN f := pow_pos (Nat.cast_pos.mpr hp.out.pos) (hpN f)
      have h2 : (p : ℝ) ^ hpN f ≤ Bmax := le_max_left _ _
      linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hBpos)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < (p : ℝ)))
    have h1 := hpbd f (zInvPMk p 1 n)
    have h2 := hγ (zInvPMk p 1 n)
    have hdiff : (pslope f - γ) * ((1 : ℚ_[p]) / (p : ℚ_[p]) ^ n) =
        (((f.toFun (zInvPMk p 1 n)).val : ℚ_[p]) - γ * (((1 : ℚ) / (p : ℚ) ^ n : ℚ) : ℚ_[p])) -
        (((f.toFun (zInvPMk p 1 n)).val : ℚ_[p]) - pslope f * (((1 : ℚ) / (p : ℚ) ^ n : ℚ) : ℚ_[p])) := by
      push_cast; ring
    have hbd : ‖(pslope f - γ) * ((1 : ℚ_[p]) / (p : ℚ_[p]) ^ n)‖ ≤ Bmax := by
      rw [hdiff, sub_eq_add_neg]
      exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans h2 (le_max_right _ _))
        (by rw [norm_neg]; exact le_trans h1 (le_max_left _ _)))
    rw [norm_mul, norm_div, norm_one, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul, one_mul] at hbd
    have hlt : ((p : ℝ)⁻¹) ^ n * (Bmax + 1) < ‖pslope f - γ‖ := (lt_div_iff₀ hBpos).mp hn
    have hpk_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hp.out.pos) n
    rw [inv_pow] at hlt
    have hlt2 : Bmax + 1 < ‖pslope f - γ‖ * (p : ℝ) ^ n := by
      have := mul_lt_mul_of_pos_left hlt hpk_pos
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpk_pos), one_mul, mul_comm ((p : ℝ) ^ n)] at this
    linarith
  let Ψ : BQEnd (ZInvP p) (padicBorn p).toGroupBornologyIdeal → ℚ_[p] :=
    Quotient.lift pslope fun f g hfg => by
      rcases hfg with ⟨D, ⟨L, hL⟩, hdiff⟩
      refine hpslope_unique f (pslope g) (max ((p : ℝ) ^ L) ((p : ℝ) ^ hpN g)) fun x => ?_
      have h1 : ‖((f.toFun x).val : ℚ_[p]) - ((g.toFun x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ L := by
        simpa [sub_eq_add_neg] using zInvP_norm_le_pow p (hL _ (hdiff x))
      have h2 := hpbd g x
      have hrew : ((f.toFun x).val : ℚ_[p]) - pslope g * (x.val : ℚ_[p]) =
          (((f.toFun x).val : ℚ_[p]) - ((g.toFun x).val : ℚ_[p])) +
          (((g.toFun x).val : ℚ_[p]) - pslope g * (x.val : ℚ_[p])) := by ring
      rw [hrew]
      exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans h1 (le_max_left _ _))
        (le_trans h2 (le_max_right _ _)))
  have hΨ_one : Ψ 1 = 1 := by
    change pslope (BQMap.id _) = 1
    exact hpslope_unique (BQMap.id _) 1 0 fun x => by simp [BQMap.id]
  have hΨ_add : ∀ a b, Ψ (a + b) = Ψ a + Ψ b := fun a b => Quotient.inductionOn₂ a b fun f g => by
    change pslope (BQMap.add f g) = pslope f + pslope g
    refine hpslope_unique (BQMap.add f g) (pslope f + pslope g)
      (max ((p : ℝ) ^ hpN f) ((p : ℝ) ^ hpN g)) fun x => ?_
    change ‖((f.toFun x).val + (g.toFun x).val : ℚ) - (pslope f + pslope g) * (x.val : ℚ_[p])‖ ≤ _
    push_cast
    have hrew : ((f.toFun x).val : ℚ_[p]) + ((g.toFun x).val : ℚ_[p]) - (pslope f + pslope g) * (x.val : ℚ_[p]) =
        (((f.toFun x).val : ℚ_[p]) - pslope f * (x.val : ℚ_[p])) +
        (((g.toFun x).val : ℚ_[p]) - pslope g * (x.val : ℚ_[p])) := by ring
    rw [hrew]
    exact le_trans (Padic.nonarchimedean _ _) (max_le (le_trans (hpbd f x) (le_max_left _ _))
      (le_trans (hpbd g x) (le_max_right _ _)))
  have hΨ_mul : ∀ a b, Ψ (a * b) = Ψ a * Ψ b := fun a b => Quotient.inductionOn₂ a b fun g f => by
    change pslope (BQMap.comp g f) = pslope g * pslope f
    refine hpslope_unique (BQMap.comp g f) (pslope g * pslope f)
      (max ((p : ℝ) ^ hpN g) (‖pslope g‖ * (p : ℝ) ^ hpN f)) fun x => ?_
    change ‖((g.toFun (f.toFun x)).val : ℚ_[p]) - pslope g * pslope f * (x.val : ℚ_[p])‖ ≤ _
    have hrew : ((g.toFun (f.toFun x)).val : ℚ_[p]) - pslope g * pslope f * (x.val : ℚ_[p]) =
        (((g.toFun (f.toFun x)).val : ℚ_[p]) - pslope g * ((f.toFun x).val : ℚ_[p])) +
        pslope g * (((f.toFun x).val : ℚ_[p]) - pslope f * (x.val : ℚ_[p])) := by ring
    rw [hrew]
    refine le_trans (Padic.nonarchimedean _ _) (max_le (le_trans (hpbd g (f.toFun x)) (le_max_left _ _)) ?_)
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (hpbd f x) (norm_nonneg _)) (le_max_right _ _)
  have hΨ_inj : Function.Injective Ψ := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun f g hfg => Quotient.sound ?_) hab
    change pslope f = pslope g at hfg
    let M := max (hpN f) (hpN g)
    refine ⟨{y : ZInvP p | ∃ a : ℤ, y.val = (a : ℚ) / (p : ℚ) ^ M}, ⟨M, fun _ hy => hy⟩, fun x => ?_⟩
    apply zInvP_mem_padic_of_norm_le p
    have h1 := hpbd f x; rw [hfg] at h1
    have h2 := hpbd g x
    have hrew : ((f.toFun x - g.toFun x).val : ℚ_[p]) =
        (((f.toFun x).val : ℚ_[p]) - pslope g * (x.val : ℚ_[p])) -
        (((g.toFun x).val : ℚ_[p]) - pslope g * (x.val : ℚ_[p])) := by
      change (((f.toFun x).val - (g.toFun x).val : ℚ) : ℚ_[p]) = _; push_cast; ring
    rw [hrew, sub_eq_add_neg]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp.out.one_lt
    exact le_trans (Padic.nonarchimedean _ _)
      (max_le (le_trans h1 (pow_le_pow_right₀ hp1 (le_max_left _ _)))
        (by rw [norm_neg]; exact le_trans h2 (pow_le_pow_right₀ hp1 (le_max_right _ _))))
  have hΨ_surj : Function.Surjective Ψ := by
    intro α
    obtain ⟨K, g, _, hdef, hborn, happrox⟩ := padicFracMap p α
    let gm : BQMap (ZInvP p) (padicBorn p).toGroupBornologyIdeal :=
      { toFun := g
        bornologous := hborn
        defect_bounded := ⟨{y : ZInvP p | ∃ a : ℤ, y.val = (a : ℚ) / (p : ℚ) ^ K},
          ⟨K, fun _ hy => hy⟩, fun x y => by
            rcases hdef x y with h0 | h1
            · exact ⟨0, by rw [h0]; simp⟩
            · exact ⟨-1, by rw [h1]; push_cast; ring⟩⟩ }
    refine ⟨Quotient.mk _ gm, ?_⟩
    change pslope gm = α
    exact hpslope_unique gm α ((p : ℝ) ^ K) happrox
  let Ψhom : BQEnd (ZInvP p) (padicBorn p).toGroupBornologyIdeal →+* ℚ_[p] :=
    { toFun := Ψ
      map_one' := hΨ_one
      map_mul' := hΨ_mul
      map_zero' := by
        have h := hΨ_add 0 0
        rw [add_zero] at h
        have h2 := congrArg (fun z => z - Ψ 0) h
        simpa using h2.symm
      map_add' := hΨ_add }
  exact ⟨RingEquiv.ofBijective Ψhom ⟨hΨ_inj, hΨ_surj⟩⟩

/-- **Stage 4 Theorem 3.3 (Fixed-Carrier Mixed-Place S-Arithmetic Reconstruction — Audit Point 8; cf. Hermans / Kionke):**
    On the EXACT SAME additive group `ZInvP p`, equipping it with `finBorn (ZInvP p)` (whose bounded
    sets are `(archBorn p).sets ∩ (padicBorn p).sets` by `finBorn_ZInvP_eq_inter`) reconstructs the
    S-arithmetic adelic product `BQEnd (ZInvP p) (finBorn (ZInvP p)) ≃+* ℝ × ℚ_[p]` (extending
    Schanuel/A'Campo/Arthan and Hermans/Kionke to a fixed-carrier bornology lattice). -/
theorem bqEnd_ZInvP_fin_ringEquiv_prod (p : ℕ) [hp : Fact p.Prime] :
    Nonempty (BQEnd (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal ≃+* ℝ × ℚ_[p]) := by
  -- Every finite-defect map on ZInvP p is automatically BOTH arch-bornologous AND padic-bornologous!
  let htoArch : BQMap (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal →
      BQMap (ZInvP p) (archBorn p).toGroupBornologyIdeal := fun f =>
    { toFun := f.toFun
      bornologous := fun {S} hS => by
        rcases f.defect_bounded with ⟨D, hD, hfd⟩
        rcases (finBorn_ZInvP_eq_inter p D).mp hD with ⟨⟨C, hC⟩, _⟩
        have hdef : ∀ x y : ZInvP p, |((f.toFun (x + y)).val : ℝ) - ((f.toFun x).val : ℝ) - ((f.toFun y).val : ℝ)| ≤ (C : ℝ) :=
          fun x y => by simpa [sub_eq_add_neg] using hC _ (hfd x y)
        obtain ⟨L, hL, _⟩ := hyers_ulam_exists (fun x : ZInvP p => ((f.toFun x).val : ℝ)) (C : ℝ) (Nat.cast_nonneg C) hdef
        rcases hS with ⟨M, hM⟩
        refine ⟨Nat.ceil (|L (zInvPInt p 1)| * (M : ℝ) + (C : ℝ)), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h1 := hL x
        rw [addMonoidHom_ZInvP_eq_mul p L x] at h1
        have h2 : |((f.toFun x).val : ℝ)| ≤ |L (zInvPInt p 1) * (x.val : ℝ)| + (C : ℝ) := by
          have := abs_add_le (((f.toFun x).val : ℝ) - L (zInvPInt p 1) * (x.val : ℝ)) (L (zInvPInt p 1) * (x.val : ℝ))
          simp only [sub_add_cancel] at this; linarith
        rw [abs_mul] at h2
        exact le_trans h2 (le_trans (add_le_add (mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)) le_rfl)
          (Nat.le_ceil _))
      defect_bounded := by
        rcases f.defect_bounded with ⟨D, hD, hfd⟩
        exact ⟨D, ((finBorn_ZInvP_eq_inter p D).mp hD).1, hfd⟩ }
  let htoPadic : BQMap (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal →
      BQMap (ZInvP p) (padicBorn p).toGroupBornologyIdeal := fun f =>
    { toFun := f.toFun
      bornologous := fun {S} hS => by
        rcases f.defect_bounded with ⟨D, hD, hfd⟩
        rcases (finBorn_ZInvP_eq_inter p D).mp hD with ⟨_, ⟨N, hN⟩⟩
        have hdef : ∀ x y : ZInvP p, ‖((f.toFun (x + y) - f.toFun x - f.toFun y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ N :=
          fun x y => zInvP_norm_le_pow p (hN _ (hfd x y))
        rcases (f.toFun (zInvPInt p 1)).property with ⟨K1, a1, ha1⟩
        let K := max N K1
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp.out.one_lt
        have hf1 : ‖((f.toFun (zInvPInt p 1)).val : ℚ_[p])‖ ≤ (p : ℝ) ^ K :=
          le_trans (zInvP_norm_le_pow p ⟨a1, ha1⟩) (pow_le_pow_right₀ hp1 (le_max_right N K1))
        rcases hS with ⟨J, hJ⟩
        refine ⟨J + K, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rcases hJ x hx with ⟨a, ha⟩
        apply zInvP_mem_padic_of_norm_le p
        have hsm : ((p ^ J : ℕ) : ℤ) • x = a • zInvPInt p 1 := by
          ext
          rw [zInvP_val_zsmul, zInvP_val_zsmul]
          change (((p ^ J : ℕ) : ℤ) : ℚ) * x.val = (a : ℚ) * 1
          rw [ha, mul_one]
          have hpq : (p : ℚ) ^ J ≠ 0 := pow_ne_zero J (Nat.cast_ne_zero.mpr hp.out.ne_zero)
          push_cast; field_simp [hpq]
        have h1 := padic_defect_zsmul p f.toFun N hdef ((p ^ J : ℕ) : ℤ) x
        rw [hsm] at h1
        have h2 := padic_defect_zsmul p f.toFun N hdef a (zInvPInt p 1)
        have h3 : ‖((((p ^ J : ℕ) : ℤ) • f.toFun x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ K := by
          have hrew : ((((p ^ J : ℕ) : ℤ) • f.toFun x).val : ℚ_[p]) =
              ((a • f.toFun (zInvPInt p 1)).val : ℚ_[p]) +
              ((f.toFun (a • zInvPInt p 1) - a • f.toFun (zInvPInt p 1)).val : ℚ_[p]) -
              ((f.toFun (a • zInvPInt p 1) - ((p ^ J : ℕ) : ℤ) • f.toFun x).val : ℚ_[p]) := by
            change (((((p ^ J : ℕ) : ℤ) • f.toFun x).val : ℚ) : ℚ_[p]) =
              ((a • f.toFun (zInvPInt p 1)).val : ℚ_[p]) +
              (((f.toFun (a • zInvPInt p 1)).val - (a • f.toFun (zInvPInt p 1)).val : ℚ) : ℚ_[p]) -
              (((f.toFun (a • zInvPInt p 1)).val - (((p ^ J : ℕ) : ℤ) • f.toFun x).val : ℚ) : ℚ_[p])
            push_cast; ring
          rw [hrew, sub_eq_add_neg]
          have ha1_le : ‖((a • f.toFun (zInvPInt p 1)).val : ℚ_[p])‖ ≤ (p : ℝ) ^ K := by
            rw [zInvP_val_zsmul]
            push_cast
            rw [norm_mul]
            calc ‖(a : ℚ_[p])‖ * ‖((f.toFun (zInvPInt p 1)).val : ℚ_[p])‖
                ≤ 1 * (p : ℝ) ^ K := mul_le_mul (Padic.norm_int_le_one a) hf1 (norm_nonneg _) zero_le_one
              _ = (p : ℝ) ^ K := one_mul _
          have hNK : (p : ℝ) ^ N ≤ (p : ℝ) ^ K := pow_le_pow_right₀ hp1 (le_max_left N K1)
          refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
          · exact le_trans (Padic.nonarchimedean _ _) (max_le ha1_le (le_trans h2 hNK))
          · rw [norm_neg]; exact le_trans h1 hNK
        have hmul_norm : ‖((p : ℚ_[p]) ^ J) * ((f.toFun x).val : ℚ_[p])‖ ≤ (p : ℝ) ^ K := by
          rw [zInvP_val_zsmul] at h3
          simpa using h3
        rw [norm_mul, norm_pow, Padic.norm_p, inv_pow] at hmul_norm
        have hpJ_pos : (0 : ℝ) < (p : ℝ) ^ J := pow_pos (Nat.cast_pos.mpr hp.out.pos) J
        rw [pow_add]
        have := mul_le_mul_of_nonneg_left hmul_norm (le_of_lt hpJ_pos)
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpJ_pos), one_mul] at this
      defect_bounded := by
        rcases f.defect_bounded with ⟨D, hD, hfd⟩
        exact ⟨D, ((finBorn_ZInvP_eq_inter p D).mp hD).2, hfd⟩ }
  obtain ⟨eR⟩ := bqEnd_ZInvP_arch_ringEquiv_real p
  obtain ⟨eP⟩ := bqEnd_ZInvP_padic_ringEquiv_Qp p
  let πArch : BQEnd (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal →+*
      BQEnd (ZInvP p) (archBorn p).toGroupBornologyIdeal :=
    { toFun := Quotient.lift (fun f => Quotient.mk _ (htoArch f)) fun f g hfg => Quotient.sound <| by
        rcases hfg with ⟨D, hD, hd⟩
        exact ⟨D, (finBorn_ZInvP_eq_inter p D).mp hD |>.1, hd⟩
      map_one' := Quotient.sound (BQEquiv.refl _)
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun g f => Quotient.sound (BQEquiv.refl _)
      map_zero' := Quotient.sound (BQEquiv.refl _)
      map_add' := fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound (BQEquiv.refl _) }
  let πPadic : BQEnd (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal →+*
      BQEnd (ZInvP p) (padicBorn p).toGroupBornologyIdeal :=
    { toFun := Quotient.lift (fun f => Quotient.mk _ (htoPadic f)) fun f g hfg => Quotient.sound <| by
        rcases hfg with ⟨D, hD, hd⟩
        exact ⟨D, (finBorn_ZInvP_eq_inter p D).mp hD |>.2, hd⟩
      map_one' := Quotient.sound (BQEquiv.refl _)
      map_mul' := fun a b => Quotient.inductionOn₂ a b fun g f => Quotient.sound (BQEquiv.refl _)
      map_zero' := Quotient.sound (BQEquiv.refl _)
      map_add' := fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound (BQEquiv.refl _) }
  let Φ : BQEnd (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal →+* ℝ × ℚ_[p] :=
    RingHom.prod (eR.toRingHom.comp πArch) (eP.toRingHom.comp πPadic)
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    have hR : πArch a = πArch b := eR.injective (congrArg Prod.fst hab)
    have hP : πPadic a = πPadic b := eP.injective (congrArg Prod.snd hab)
    revert hR hP
    refine Quotient.inductionOn₂ a b fun f g hR hP => Quotient.sound ?_
    have h1 : BQEquiv (htoArch f) (htoArch g) := Quotient.exact hR
    have h2 : BQEquiv (htoPadic f) (htoPadic g) := Quotient.exact hP
    rcases h1 with ⟨D1, hD1, hd1⟩
    rcases h2 with ⟨D2, hD2, hd2⟩
    refine ⟨D1 ∩ D2, (finBorn_ZInvP_eq_inter p (D1 ∩ D2)).mpr
      ⟨(archBorn p).subset_mem Set.inter_subset_left hD1,
       (padicBorn p).subset_mem Set.inter_subset_right hD2⟩, fun x => ⟨hd1 x, hd2 x⟩⟩
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨r, q⟩
    -- Lift eR.symm r to an arch-equivalent finite-defect floor map fλ that vanishes under πPadic
    obtain ⟨f_a, hf_a⟩ := Quotient.exists_rep (eR.symm r)
    rcases f_a.defect_bounded with ⟨Da, ⟨Ma, hMa⟩, hfa_d⟩
    have hdef_a : ∀ x y : ZInvP p, |((f_a.toFun (x + y)).val : ℝ) - ((f_a.toFun x).val : ℝ) - ((f_a.toFun y).val : ℝ)| ≤ (Ma : ℝ) :=
      fun x y => by simpa [sub_eq_add_neg] using hMa _ (hfa_d x y)
    obtain ⟨La, hLa, _⟩ := hyers_ulam_exists (fun x : ZInvP p => ((f_a.toFun x).val : ℝ)) (Ma : ℝ) (Nat.cast_nonneg Ma) hdef_a
    let lam : ℝ := La (zInvPInt p 1)
    let fLam : BQMap (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal :=
      { toFun := fun x => zInvPInt p (Int.floor (lam * (x.val : ℝ)))
        bornologous := fun hS => hS.image _
        defect_bounded := by
          refine ⟨{zInvPInt p 0, zInvPInt p 1}, (Set.finite_singleton _).union (Set.finite_singleton _), fun x y => ?_⟩
          have hx1 := Int.floor_le (lam * (x.val : ℝ))
          have hx2 := Int.lt_floor_add_one (lam * (x.val : ℝ))
          have hy1 := Int.floor_le (lam * (y.val : ℝ))
          have hy2 := Int.lt_floor_add_one (lam * (y.val : ℝ))
          have hxy : lam * ((x + y).val : ℝ) = lam * (x.val : ℝ) + lam * (y.val : ℝ) := by
            change lam * ((x.val + y.val : ℚ) : ℝ) = _; push_cast; ring
          have hlo : Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) ≤
              Int.floor (lam * ((x + y).val : ℝ)) := Int.le_floor.mpr (by rw [hxy]; push_cast; linarith)
          have hhi : Int.floor (lam * ((x + y).val : ℝ)) <
              Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) + 2 := by
            have : (Int.floor (lam * ((x + y).val : ℝ)) : ℝ) <
                ((Int.floor (lam * (x.val : ℝ)) + Int.floor (lam * (y.val : ℝ)) + 2 : ℤ) : ℝ) := by
              rw [hxy]
              have := Int.floor_le (lam * (x.val : ℝ) + lam * (y.val : ℝ))
              push_cast; linarith
            exact_mod_cast this
          have hcases : Int.floor (lam * ((x + y).val : ℝ)) - Int.floor (lam * (x.val : ℝ)) - Int.floor (lam * (y.val : ℝ)) = 0 ∨
              Int.floor (lam * ((x + y).val : ℝ)) - Int.floor (lam * (x.val : ℝ)) - Int.floor (lam * (y.val : ℝ)) = 1 := by omega
          rcases hcases with h0 | h1
          · left; ext
            change (Int.floor (lam * ((x + y).val : ℝ)) : ℚ) - (Int.floor (lam * (x.val : ℝ)) : ℚ) -
              (Int.floor (lam * (y.val : ℝ)) : ℚ) = (0 : ℚ)
            exact_mod_cast h0
          · right; ext
            change (Int.floor (lam * ((x + y).val : ℝ)) : ℚ) - (Int.floor (lam * (x.val : ℝ)) : ℚ) -
              (Int.floor (lam * (y.val : ℝ)) : ℚ) = (1 : ℚ)
            exact_mod_cast h1 }
    have hfLam_arch : πArch (Quotient.mk _ fLam) = eR.symm r := by
      rw [← hf_a]
      refine Quotient.sound ⟨{y : ZInvP p | |(y.val : ℝ)| ≤ (Ma + 1 : ℕ)}, ⟨Ma + 1, fun _ hy => hy⟩, fun x => ?_⟩
      change |(((Int.floor (lam * (x.val : ℝ)) : ℚ) - (f_a.toFun x).val : ℚ) : ℝ)| ≤ ((Ma + 1 : ℕ) : ℝ)
      push_cast
      have h1 : |(Int.floor (lam * (x.val : ℝ)) : ℝ) - lam * (x.val : ℝ)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [Int.lt_floor_add_one (lam * (x.val : ℝ))], by linarith [Int.floor_le (lam * (x.val : ℝ))]⟩
      have h2 := hLa x
      rw [addMonoidHom_ZInvP_eq_mul p La x] at h2
      have h2' : |lam * (x.val : ℝ) - ((f_a.toFun x).val : ℝ)| ≤ (Ma : ℝ) := by
        rw [abs_sub_comm]; exact h2
      calc |(Int.floor (lam * (x.val : ℝ)) : ℝ) - ((f_a.toFun x).val : ℝ)|
          = |((Int.floor (lam * (x.val : ℝ)) : ℝ) - lam * (x.val : ℝ)) + (lam * (x.val : ℝ) - ((f_a.toFun x).val : ℝ))| := by ring_nf
        _ ≤ |(Int.floor (lam * (x.val : ℝ)) : ℝ) - lam * (x.val : ℝ)| + |lam * (x.val : ℝ) - ((f_a.toFun x).val : ℝ)| := abs_add_le _ _
        _ ≤ 1 + (Ma : ℝ) := add_le_add h1 h2'
        _ = (Ma : ℝ) + 1 := add_comm _ _
    have hfLam_padic : πPadic (Quotient.mk _ fLam) = 0 := by
      refine Quotient.sound ⟨{y : ZInvP p | ∃ a : ℤ, y.val = (a : ℚ) / (p : ℚ) ^ 0},
        ⟨0, fun _ hy => hy⟩, fun x => ⟨Int.floor (lam * (x.val : ℝ)), by
          change (Int.floor (lam * (x.val : ℝ)) : ℚ) - 0 = _; simp⟩⟩
    -- Lift eP.symm q to a padic-equivalent finite-defect fractional map gα that vanishes under πArch
    obtain ⟨g_b, hg_b⟩ := Quotient.exists_rep (eP.symm q)
    rcases g_b.defect_bounded with ⟨Db, ⟨Nb, hNb⟩, hgb_d⟩
    have hdef_b : ∀ x y : ZInvP p, ‖((g_b.toFun (x + y) - g_b.toFun x - g_b.toFun y).val : ℚ_[p])‖ ≤ (p : ℝ) ^ Nb :=
      fun x y => zInvP_norm_le_pow p (hNb _ (hgb_d x y))
    -- Extract p-adic limit α of g_b using the exact same Cauchy sequence b n = p^n * g_b(1/p^n)
    let bseq : ℕ → ℚ_[p] := fun n => (p : ℚ_[p]) ^ n * ((g_b.toFun (zInvPMk p 1 n)).val : ℚ_[p])
    have hb_step : ∀ {m n : ℕ}, m ≤ n → ‖bseq m - bseq n‖ ≤ (p : ℝ) ^ Nb / (p : ℝ) ^ m := by
      intro m n hmn
      have hsm : ((p ^ (n - m) : ℕ) : ℤ) • zInvPMk p 1 n = zInvPMk p 1 m := by
        ext
        change (((p ^ (n - m) : ℕ) : ℤ) : ℚ) * ((1 : ℚ) / (p : ℚ) ^ n) = (1 : ℚ) / (p : ℚ) ^ m
        have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hpow : (p : ℚ) ^ n = (p : ℚ) ^ m * (p : ℚ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        push_cast [hpow]; field_simp [hpq]
      have hz := padic_defect_zsmul p g_b.toFun Nb hdef_b ((p ^ (n - m) : ℕ) : ℤ) (zInvPMk p 1 n)
      rw [hsm] at hz
      have hrew : bseq m - bseq n = (p : ℚ_[p]) ^ m *
          ((g_b.toFun (zInvPMk p 1 m) - ((p ^ (n - m) : ℕ) : ℤ) • g_b.toFun (zInvPMk p 1 n)).val : ℚ_[p]) := by
        dsimp only [bseq]
        have hpow : (p : ℚ_[p]) ^ n = (p : ℚ_[p]) ^ m * (p : ℚ_[p]) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        rw [hpow]
        have hval : (g_b.toFun (zInvPMk p 1 m) - ((p ^ (n - m) : ℕ) : ℤ) • g_b.toFun (zInvPMk p 1 n)).val =
            (g_b.toFun (zInvPMk p 1 m)).val - ((p : ℚ) ^ (n - m)) * (g_b.toFun (zInvPMk p 1 n)).val := by
          change (g_b.toFun _).val - (((p ^ (n - m) : ℕ) : ℤ) • g_b.toFun _).val = _
          rw [zInvP_val_zsmul]; push_cast; rfl
        rw [hval]; push_cast; ring
      rw [hrew, norm_mul, norm_pow, Padic.norm_p, inv_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have hb_cauchy : CauchySeq bseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpNb_pos : (0 : ℝ) < (p : ℝ) ^ Nb := pow_pos (Nat.cast_pos.mpr hp.out.pos) Nb
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hpNb_pos)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < (p : ℝ)))
      refine ⟨M, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm]
      calc ‖bseq m - bseq n‖ ≤ (p : ℝ) ^ Nb / (p : ℝ) ^ m := hb_step hmn
        _ = ((p : ℝ)⁻¹) ^ m * (p : ℝ) ^ Nb := by rw [inv_pow, div_eq_inv_mul]
        _ ≤ ((p : ℝ)⁻¹) ^ M * (p : ℝ) ^ Nb :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity)
              (le_of_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))) hm) (le_of_lt hpNb_pos)
        _ < ε := (lt_div_iff₀ hpNb_pos).mp hM
    obtain ⟨α, hα⟩ := cauchySeq_tendsto_of_complete hb_cauchy
    have hgb_approx : ∀ x : ZInvP p, ‖((g_b.toFun x).val : ℚ_[p]) - α * (x.val : ℚ_[p])‖ ≤ (p : ℝ) ^ Nb := by
      intro x
      rcases x with ⟨qx, k, a, rfl⟩
      have hbk : ‖bseq k - α‖ ≤ (p : ℝ) ^ Nb / (p : ℝ) ^ k :=
        le_of_tendsto ((tendsto_const_nhds.sub hα).norm) (eventually_atTop.mpr ⟨k, fun n hn => hb_step hn⟩)
      have hax : a • zInvPMk p 1 k = ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩ := by
        ext; rw [zInvP_val_zsmul]; dsimp [zInvPMk]; ring
      have hstep1 := padic_defect_zsmul p g_b.toFun Nb hdef_b a (zInvPMk p 1 k)
      rw [hax] at hstep1
      have hstep2 : ‖(a : ℚ_[p]) * ((g_b.toFun (zInvPMk p 1 k)).val : ℚ_[p]) -
          α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k)‖ ≤ (p : ℝ) ^ Nb := by
        have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hrew : (a : ℚ_[p]) * ((g_b.toFun (zInvPMk p 1 k)).val : ℚ_[p]) -
            α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k) = (a : ℚ_[p]) / (p : ℚ_[p]) ^ k * (bseq k - α) := by
          dsimp only [bseq]; field_simp [hpQ]
        rw [hrew, norm_mul, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
        have ha1 : ‖(a : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one a
        have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        calc ‖(a : ℚ_[p])‖ * (p : ℝ) ^ k * ‖bseq k - α‖
            ≤ 1 * (p : ℝ) ^ k * ((p : ℝ) ^ Nb / (p : ℝ) ^ k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) hbk (norm_nonneg _) (by positivity)
          _ = (p : ℝ) ^ Nb := by field_simp [hpk]
      have hcomb : ((((g_b.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩).val : ℚ) : ℚ_[p]) -
          α * (((a : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p])) =
          ((g_b.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩ - a • g_b.toFun (zInvPMk p 1 k)).val : ℚ_[p]) +
          ((a : ℚ_[p]) * ((g_b.toFun (zInvPMk p 1 k)).val : ℚ_[p]) - α * ((a : ℚ_[p]) / (p : ℚ_[p]) ^ k)) := by
        have hval : (g_b.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩ - a • g_b.toFun (zInvPMk p 1 k)).val =
            (g_b.toFun ⟨(a : ℚ) / (p : ℚ) ^ k, ⟨k, a, rfl⟩⟩).val - (a : ℚ) * (g_b.toFun (zInvPMk p 1 k)).val := by
          change (g_b.toFun _).val - (a • g_b.toFun _).val = _; rw [zInvP_val_zsmul]
        rw [hval]; push_cast; ring
      rw [hcomb]
      exact le_trans (Padic.nonarchimedean _ _) (max_le hstep1 hstep2)
    obtain ⟨Kg, g, hgrange, hgdef, _, hgapprox⟩ := padicFracMap p α
    let gα : BQMap (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal :=
      { toFun := g
        bornologous := fun hS => hS.image _
        defect_bounded := by
          refine ⟨{0, zInvPMk p (-1) Kg}, (Set.finite_singleton _).union (Set.finite_singleton _), fun x y => ?_⟩
          rcases hgdef x y with h0 | h1
          · left; ext; exact h0
          · right; ext; rw [h1]; change -(1 / (p : ℚ) ^ Kg) = ((-1 : ℤ) : ℚ) / (p : ℚ) ^ Kg; push_cast; ring }
    have hgα_arch : πArch (Quotient.mk _ gα) = 0 := by
      refine Quotient.sound ⟨{y : ZInvP p | |(y.val : ℝ)| ≤ (1 : ℕ)}, ⟨1, fun _ hy => hy⟩, fun x => ?_⟩
      change |(((g x).val - 0 : ℚ) : ℝ)| ≤ (1 : ℕ)
      rw [sub_zero]
      have hr := hgrange x
      have hge1 : (1 : ℚ) ≤ (p : ℚ) ^ Kg := one_le_pow₀ (by exact_mod_cast le_of_lt hp.out.one_lt)
      have hlt1 : (g x).val ≤ 1 := le_trans (le_of_lt hr.2) (div_le_one_of_le₀ hge1 (by positivity))
      have hnnR : (0 : ℝ) ≤ ((g x).val : ℝ) := by exact_mod_cast hr.1
      have hleR : ((g x).val : ℝ) ≤ 1 := by exact_mod_cast hlt1
      rw [abs_of_nonneg hnnR]; simpa using hleR
    have hgα_padic : πPadic (Quotient.mk _ gα) = eP.symm q := by
      rw [← hg_b]
      let M := max Kg Nb
      refine Quotient.sound ⟨{y : ZInvP p | ∃ a : ℤ, y.val = (a : ℚ) / (p : ℚ) ^ M}, ⟨M, fun _ hy => hy⟩, fun x => ?_⟩
      apply zInvP_mem_padic_of_norm_le p
      have hrew : ((g x - g_b.toFun x).val : ℚ_[p]) =
          (((g x).val : ℚ_[p]) - α * (x.val : ℚ_[p])) - (((g_b.toFun x).val : ℚ_[p]) - α * (x.val : ℚ_[p])) := by
        change (((g x).val - (g_b.toFun x).val : ℚ) : ℚ_[p]) = _; push_cast; ring
      rw [hrew, sub_eq_add_neg]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hp.out.one_lt
      exact le_trans (Padic.nonarchimedean _ _)
        (max_le (le_trans (hgapprox x) (pow_le_pow_right₀ hp1 (le_max_left _ _)))
          (by rw [norm_neg]; exact le_trans (hgb_approx x) (pow_le_pow_right₀ hp1 (le_max_right _ _))))
    let qLam : BQEnd (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal := Quotient.mk _ fLam
    let qAlpha : BQEnd (ZInvP p) (finBorn (ZInvP p)).toGroupBornologyIdeal := Quotient.mk _ gα
    refine ⟨qLam + qAlpha, ?_⟩
    ext
    · change eR (πArch (qLam + qAlpha)) = r
      rw [map_add, hfLam_arch, hgα_arch, add_zero, RingEquiv.apply_symm_apply]
    · change eP (πPadic (qLam + qAlpha)) = q
      rw [map_add, hfLam_padic, hgα_padic, zero_add, RingEquiv.apply_symm_apply]
  exact ⟨RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

/-- **Stage 4 Theorem 3.4 (Fixed-Carrier Subgroup-Closure Transformation Sensitivity — Audit Point 2):**
    On the fixed additive group `ZInvP p` (for any prime `p`):
    (1) `subgroupClosure (padicBorn p) = padicBorn p` (fixed point: `ℚ_[p]` survives intact),
    (2) `subgroupClosure (archBorn p) = topBorn (ZInvP p)` (collapses: `ℝ` annihilated to zero ring `Subsingleton`),
    (3) `subgroupClosure (finBorn (ZInvP p)) = padicBorn p` (`ℝ × ℚ_[p]` drops to `ℚ_[p]`, selectively erasing `ℝ`). -/
theorem subgroupClosure_ZInvP_trinity (p : ℕ) [hp : Fact p.Prime] :
    subgroupClosure (padicBorn p).toGroupBornologyIdeal = (padicBorn p).toGroupBornologyIdeal ∧
    subgroupClosure (archBorn p).toGroupBornologyIdeal = (topBorn (ZInvP p)).toGroupBornologyIdeal ∧
    subgroupClosure (finBorn (ZInvP p)).toGroupBornologyIdeal = (padicBorn p).toGroupBornologyIdeal := by
  refine ⟨?_, ?_, ?_⟩
  · ext S
    constructor
    · rintro ⟨A, ⟨N, hN⟩, hS⟩
      refine ⟨N, fun x hx => ?_⟩
      let H : AddSubgroup (ZInvP p) :=
        { carrier := {y : ZInvP p | ∃ a : ℤ, y.val = (a : ℚ) / (p : ℚ) ^ N}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := by
            rintro u v ⟨a, ha⟩ ⟨b, hb⟩
            exact ⟨a + b, by change u.val + v.val = _; rw [ha, hb]; push_cast; ring⟩
          neg_mem' := by
            rintro u ⟨a, ha⟩
            exact ⟨-a, by change -u.val = _; rw [ha]; push_cast; ring⟩ }
      exact (AddSubgroup.closure_le (K := H)).mpr hN (hS hx)
    · intro hS
      exact ⟨S, hS, AddSubgroup.subset_closure⟩
  · ext S
    simp only [topBorn, Set.mem_univ, iff_true]
    refine ⟨{y : ZInvP p | |(y.val : ℝ)| ≤ (1 : ℕ)}, ⟨1, fun _ hy => hy⟩, fun x _ => ?_⟩
    rcases x with ⟨q, k, a, hq⟩
    have hunit : zInvPMk p 1 k ∈ {y : ZInvP p | |(y.val : ℝ)| ≤ (1 : ℕ)} := by
      change |((zInvPMk p 1 k).val : ℝ)| ≤ ((1 : ℕ) : ℝ)
      dsimp only [zInvPMk]
      push_cast
      have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast le_of_lt hp.out.one_lt)
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp.out.pos) k
      rw [abs_of_pos (div_pos zero_lt_one hpk_pos)]
      exact div_le_one_of_le₀ hge1 (le_of_lt hpk_pos)
    have hsm : a • zInvPMk p 1 k = ⟨q, ⟨k, a, hq⟩⟩ := by
      ext; rw [zInvP_val_zsmul]; dsimp [zInvPMk]; rw [hq]; ring
    rw [← hsm]
    exact zsmul_mem (AddSubgroup.subset_closure hunit) a
  · ext S
    constructor
    · rintro ⟨A, hAfin, hS⟩
      rcases (padicBorn p).finite_mem hAfin with ⟨N, hN⟩
      refine ⟨N, fun x hx => ?_⟩
      let H : AddSubgroup (ZInvP p) :=
        { carrier := {y : ZInvP p | ∃ a : ℤ, y.val = (a : ℚ) / (p : ℚ) ^ N}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := by
            rintro u v ⟨a, ha⟩ ⟨b, hb⟩
            exact ⟨a + b, by change u.val + v.val = _; rw [ha, hb]; push_cast; ring⟩
          neg_mem' := by
            rintro u ⟨a, ha⟩
            exact ⟨-a, by change -u.val = _; rw [ha]; push_cast; ring⟩ }
      exact (AddSubgroup.closure_le (K := H)).mpr hN (hS hx)
    · rintro ⟨N, hN⟩
      refine ⟨{zInvPMk p 1 N}, Set.finite_singleton _, fun x hx => ?_⟩
      rcases hN x hx with ⟨a, ha⟩
      have hsm : a • zInvPMk p 1 N = x := by
        ext; rw [zInvP_val_zsmul]; dsimp [zInvPMk]; rw [ha]; ring
      rw [← hsm]
      exact zsmul_mem (AddSubgroup.subset_closure rfl) a

/-- Label-free algebraic observable `IsCharZeroField R := IsField R ∧ ∀ n > 0, (n : R) ≠ 0`. -/
def IsCharZeroField (R : Type*) [Ring R] : Prop :=
  IsField R ∧ ∀ n : ℕ, 0 < n → (n : R) ≠ 0

private theorem isCharZeroField_of_ringEquiv {R F : Type*} [Ring R] [Field F] [CharZero F]
    (e : R ≃+* F) : IsCharZeroField R := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨0, 1, fun h => (zero_ne_one (α := F)) (by simpa using congrArg e h)⟩,
      fun a b => e.injective (by simp [mul_comm]),
      fun {a} ha => ?_⟩
    have hea : e a ≠ 0 := fun h => ha (e.injective (by simpa using h))
    refine ⟨e.symm (e a)⁻¹, e.injective ?_⟩
    simp [hea]
  · intro n hn h0
    have := congrArg e h0
    simp only [map_natCast, map_zero] at this
    exact (Nat.cast_ne_zero.mpr (ne_of_gt hn)) this

/-- **Stage 4 Theorem 3.5 (Audit Point 5 — Label-Free Dynamic Tomography):**
    On the fixed additive group `ZInvP p`, BOTH `BQEnd (ZInvP p) (archBorn p)` and
    `BQEnd (ZInvP p) (padicBorn p)` satisfy `IsCharZeroField` statically, YET after applying
    `subgroupClosure`, the first collapses to `Subsingleton` (`¬ IsCharZeroField`) while the
    second remains `IsCharZeroField`! -/
theorem dynamic_tomography_bornology (p : ℕ) [hp : Fact p.Prime] :
    IsCharZeroField (BQEnd (ZInvP p) (archBorn p).toGroupBornologyIdeal) ∧
    IsCharZeroField (BQEnd (ZInvP p) (padicBorn p).toGroupBornologyIdeal) ∧
    ¬ IsCharZeroField (BQEnd (ZInvP p) (subgroupClosure (archBorn p).toGroupBornologyIdeal)) ∧
    IsCharZeroField (BQEnd (ZInvP p) (subgroupClosure (padicBorn p).toGroupBornologyIdeal)) := by
  obtain ⟨eR⟩ := bqEnd_ZInvP_arch_ringEquiv_real p
  obtain ⟨eP⟩ := bqEnd_ZInvP_padic_ringEquiv_Qp p
  rcases subgroupClosure_ZInvP_trinity p with ⟨hP, hA, _⟩
  refine ⟨isCharZeroField_of_ringEquiv eR, isCharZeroField_of_ringEquiv eP, ?_, ?_⟩
  · intro hcf
    rw [hA] at hcf
    have hsub : Subsingleton (BQEnd (ZInvP p) (topBorn (ZInvP p)).toGroupBornologyIdeal) :=
      (BQEnd.bqEnd_subsingleton_iff _).mpr trivial
    rcases hcf.1.exists_pair_ne with ⟨x, y, hxy⟩
    exact hxy (Subsingleton.elim x y)
  · rw [hP]; exact isCharZeroField_of_ringEquiv eP

end FixedCarrierReconstructions

/-! ## Section 4 · Emergence Phase XL: Exact Level-2 Localized Lasserre Contraction Refutation (`P4star`) -/

section PhaseXLLocalizedLasserre

/-- The 5 integer-RHS contraction slack polynomials on `[0, 1]^4` defining `P4star`. -/
def p4starG0 (x : Fin 4 → ℚ) : ℚ := 2 - (x 0 + x 1 + x 2 + x 3)
def p4starG1 (x : Fin 4 → ℚ) : ℚ := x 0 + x 1 + x 2 - x 3 - 1
def p4starG2 (x : Fin 4 → ℚ) : ℚ := x 0 + x 1 - x 2 + x 3 - 1
def p4starG3 (x : Fin 4 → ℚ) : ℚ := x 0 - x 1 + x 2 + x 3 - 1
def p4starG4 (x : Fin 4 → ℚ) : ℚ := -x 0 + x 1 + x 2 + x 3 - 1

/-- **Phase XL Theorem 4.1 (Exact Level-2 Localized Lasserre Positivstellensatz Identity):**
    Modulo `x_i^2 = x_i`, the non-negative localized combination evaluates identically to `-2`! -/
theorem p4star_level2_positivstellensatz_identity (x : Fin 4 → ℚ)
    (hb : ∀ i : Fin 4, x i ^ 2 = x i) :
    x 3 ^ 2 * p4starG1 x + x 2 ^ 2 * p4starG2 x + x 1 ^ 2 * p4starG3 x + x 0 ^ 2 * p4starG4 x +
    (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * p4starG0 x +
    (1 / 2 : ℚ) * (p4starG1 x + p4starG2 x + p4starG3 x + p4starG4 x) = -2 := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  dsimp only [p4starG0, p4starG1, p4starG2, p4starG3, p4starG4]
  linear_combination
    (x 0 + x 1 + x 2 - x 3 - 1 + (2 - (x 0 + x 1 + x 2 + x 3)) + 2 * x 3 - 2) * h3 +
    (x 0 + x 1 - x 2 + x 3 - 1 + (2 - (x 0 + x 1 + x 2 + x 3)) + 2 * x 2 - 2) * h2 +
    (x 0 - x 1 + x 2 + x 3 - 1 + (2 - (x 0 + x 1 + x 2 + x 3)) + 2 * x 1 - 2) * h1 +
    (-x 0 + x 1 + x 2 + x 3 - 1 + (2 - (x 0 + x 1 + x 2 + x 3)) + 2 * x 0 - 2) * h0 +
    (-2 * x 0) * h0 + (-2 * x 1) * h1 + (-2 * x 2) * h2 + (-2 * x 3) * h3

/-- Continuous LP feasibility of `P4star` at `x* = (1/2, 1/2, 1/2, 1/2)`. -/
theorem p4star_lp_barycenter_feasible :
    let x : Fin 4 → ℚ := fun _ => 1 / 2
    0 ≤ p4starG0 x ∧ 0 ≤ p4starG1 x ∧ 0 ≤ p4starG2 x ∧ 0 ≤ p4starG3 x ∧ 0 ≤ p4starG4 x := by
  dsimp only [p4starG0, p4starG1, p4starG2, p4starG3, p4starG4]
  norm_num

/-- **Phase XL Theorem 4.2 (`P4star` Scale-1 Integer UNSAT via Level-2 Localized Lasserre Certificate):** -/
theorem p4star_k1_integer_unsat :
    ¬ ∃ x : Fin 4 → ℚ, (∀ i, x i = 0 ∨ x i = 1) ∧
      0 ≤ p4starG0 x ∧ 0 ≤ p4starG1 x ∧ 0 ≤ p4starG2 x ∧ 0 ≤ p4starG3 x ∧ 0 ≤ p4starG4 x := by
  rintro ⟨x, hbool, hg0, hg1, hg2, hg3, hg4⟩
  have hb : ∀ i : Fin 4, x i ^ 2 = x i := fun i => by
    rcases hbool i with h | h <;> simp [h]
  have hid := p4star_level2_positivstellensatz_identity x hb
  have hnn : 0 ≤ x 3 ^ 2 * p4starG1 x + x 2 ^ 2 * p4starG2 x + x 1 ^ 2 * p4starG3 x +
      x 0 ^ 2 * p4starG4 x + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * p4starG0 x +
      (1 / 2 : ℚ) * (p4starG1 x + p4starG2 x + p4starG3 x + p4starG4 x) := by
    have s0 : 0 ≤ x 0 ^ 2 := sq_nonneg _
    have s1 : 0 ≤ x 1 ^ 2 := sq_nonneg _
    have s2 : 0 ≤ x 2 ^ 2 := sq_nonneg _
    have s3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
    nlinarith
  linarith

end PhaseXLLocalizedLasserre

end Emergence.OmegaStage4Generative

