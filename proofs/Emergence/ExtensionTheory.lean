module

public import Emergence.Isometric
public import Emergence.F7
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # General extension, retraction, and lattice obstruction theory for arbitrary `p` parties

Establishes arbitrary-party (`p : Nat`), arbitrary-dimension (`I, J : Type`) structural theorems
for pinned contraction problems:

1. `realizable_median_closed` (P2-L1): For any `L : I → Finset (Fin p)`, the realizable domain
   `realizable L` is closed under coordinatewise majority (`median`).
2. `realizable_hamming_retract` & `uniform_weight_full_cube_iff_realizable` (P2-E1u):
   Explicit 2-SAT folding proof that for any injective `L : I → Finset (Fin p)`, there exists
   a Hamming-nonexpansive retraction `ρ : (I → Bool) → (I → Bool)` onto `realizable L`.
   Consequently, for **every** uniform-LHS-weight holographic inequality with distinct
   (injective) LHS regions `L` on arbitrary `p` parties and arbitrary RHS `(R, b')`, full-cube
   scale-`k` integer count-map realizability (`Counts.Cert`) is equivalent to realizable-domain
   scale-`k` integer count-map realizability.
3. `certPullback` (P2-E1): Any pin-fixing `a`-nonexpansive map into `D` transfers every
   `Cert L R a b' D k` to the full cube, independently of the RHS.
4. `superterm_lemma` (P2-E6) & `f7_no_realizable_retraction`: Necessary superterm weight-matching
   condition for any pin-fixing `a`-nonexpansive map into `realizable L`, closing the
   RHS-free retraction route onto `A(F7)` unconditionally for `Emergence.F7`.
5. `affine_lattice_obstruction` (P2-T1) & `parity_unique_sign_blind_modulus` (P2-U1):
   General rational Farkas/integrality divisibility obstruction and uniqueness of modulus 2
   as the orientation-blind shadow. -/

@[expose] public section
namespace Emergence.ExtensionTheory

open Weighted Counts
open scoped BigOperators

section MedianAndTransfer

/-- Coordinatewise majority (median) of three Boolean words. -/
def median {I : Type} (x y z : I → Bool) (i : I) : Bool :=
  (x i && y i) || (x i && z i) || (y i && z i)

private theorem median_eq_true_iff {I : Type} (x y z : I → Bool) (i : I) :
    median x y z i = true ↔
      (x i = true ∧ y i = true) ∨ (x i = true ∧ z i = true) ∨ (y i = true ∧ z i = true) := by
  unfold median
  cases x i <;> cases y i <;> cases z i <;> simp

/-- Every party pin belongs to `realizable L`. -/
theorem pin_mem_realizable {I : Type} {p : Nat} (L : I → Finset (Fin p)) (c : Fin p) :
    realizable L (pin L c) := by
  constructor
  · intro i j hi hj
    exact ⟨c, Finset.mem_inter.mpr ⟨of_decide_eq_true hi, of_decide_eq_true hj⟩⟩
  · intro i j hi hsub
    exact decide_eq_true (hsub (of_decide_eq_true hi))

/-- P2-L1: `realizable L` is closed under coordinatewise median for arbitrary `p` and `I`. -/
theorem realizable_median_closed {I : Type} {p : Nat} (L : I → Finset (Fin p)) {x y z : I → Bool}
    (hx : realizable L x) (hy : realizable L y) (hz : realizable L z) :
    realizable L (median x y z) := by
  constructor
  · intro i j hi hj
    rw [median_eq_true_iff] at hi hj
    rcases hi with ⟨hxi, hyi⟩ | ⟨hxi, hzi⟩ | ⟨hyi, hzi⟩
    · rcases hj with ⟨hxj, _⟩ | ⟨hxj, _⟩ | ⟨hyj, _⟩
      · exact hx.1 i j hxi hxj
      · exact hx.1 i j hxi hxj
      · exact hy.1 i j hyi hyj
    · rcases hj with ⟨hxj, _⟩ | ⟨hxj, _⟩ | ⟨_, hzj⟩
      · exact hx.1 i j hxi hxj
      · exact hx.1 i j hxi hxj
      · exact hz.1 i j hzi hzj
    · rcases hj with ⟨_, hyj⟩ | ⟨_, hzj⟩ | ⟨hyj, _⟩
      · exact hy.1 i j hyi hyj
      · exact hz.1 i j hzi hzj
      · exact hy.1 i j hyi hyj
  · intro i j hi hsub
    rw [median_eq_true_iff] at hi ⊢
    rcases hi with ⟨hxi, hyi⟩ | ⟨hxi, hzi⟩ | ⟨hyi, hzi⟩
    · exact Or.inl ⟨hx.2 i j hxi hsub, hy.2 i j hyi hsub⟩
    · exact Or.inr (Or.inl ⟨hx.2 i j hxi hsub, hz.2 i j hzi hsub⟩)
    · exact Or.inr (Or.inr ⟨hy.2 i j hyi hsub, hz.2 i j hzi hsub⟩)

/-- P2-E1 (RHS-free transfer): Any pin-fixing `a`-nonexpansive map into `D` pulls back
every certificate on `D` to the full cube, independently of the RHS `(R, b')` and scale `k`. -/
def certPullback {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop} {k : Nat}
    (C : Cert L R a b' D k) (ρ : (I → Bool) → (I → Bool))
    (hmem : ∀ x, D (ρ x))
    (hpins : ∀ c, ρ (pin L c) = pin L c)
    (hlip : ∀ x y, distance a (ρ x) (ρ y) ≤ distance a x y) :
    Cert L R a b' (fun _ => True) k where
  value x := C.value (ρ x)
  pin_mem _ := trivial
  bound x _ j := C.bound (ρ x) (hmem x) j
  boundary c j := by rw [hpins c]; exact C.boundary c j
  contracts x _ y _ := (C.contracts (ρ x) (hmem x) (ρ y) (hmem y)).trans
    (Nat.mul_le_mul_left k (hlip x y))

end MedianAndTransfer

section UniformRetraction

/-- Elementary 1-Lipschitz 2-SAT folding moves corresponding to the defining clauses of `realizable L`. -/
inductive RClause (I : Type)
  | empty (i : I)
  | r1 (i j : I)
  | r2 (i j : I)

/-- Apply one elementary folding move:
- `empty i`: sets `x i := false`
- `r1 i j`: flips `(true, true)` to `(false, false)`
- `r2 i j`: swaps `(true, false)` to `(false, true)` -/
def applyClause {I : Type} [DecidableEq I] (c : RClause I) (x : I → Bool) : I → Bool :=
  match c with
  | .empty i => Function.update x i false
  | .r1 i j => if x i && x j then Function.update (Function.update x i false) j false else x
  | .r2 i j => if x i && !x j then Function.update (Function.update x i false) j true else x

/-- Clause validity relative to `L : I → Finset (Fin p)`. -/
def ValidClause {I : Type} {p : Nat} (L : I → Finset (Fin p)) : RClause I → Prop
  | .empty i => L i = ∅
  | .r1 i j => i ≠ j ∧ L i ∩ L j = ∅
  | .r2 i j => i ≠ j ∧ L i ⊆ L j

private def hamming {I : Type} [Fintype I] (x y : I → Bool) : Nat :=
  distance (fun _ : I => (1 : Nat)) x y

private theorem hamming_triangle {I : Type} [Fintype I] (x y z : I → Bool) :
    hamming x z ≤ hamming x y + hamming y z := by
  unfold hamming distance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases x i <;> cases y i <;> cases z i <;> simp

private theorem hamming_le_of_eq_outside_one {I : Type} [Fintype I] [DecidableEq I]
    (u v : I → Bool) (k : I) (h : ∀ m, m ≠ k → u m = v m) : hamming u v ≤ 1 := by
  unfold hamming distance
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hzero : ∑ m ∈ Finset.univ.erase k, (if u m = v m then 0 else (1 : Nat)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    simp [h m (Finset.ne_of_mem_erase hm)]
  rw [hzero, Nat.add_zero]
  dsimp only
  split_ifs <;> omega

private theorem hamming_eq_two_sites {I : Type} [Fintype I] [DecidableEq I]
    (u v : I → Bool) {i j : I} (hij : i ≠ j)
    (h : ∀ m, m ≠ i → m ≠ j → u m = v m) :
    hamming u v = (if u i = v i then 0 else 1) + (if u j = v j then 0 else 1) := by
  unfold hamming distance
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hjmem]
  have hzero : ∑ m ∈ (Finset.univ.erase i).erase j, (if u m = v m then 0 else (1 : Nat)) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hmj : m ≠ j := Finset.ne_of_mem_erase hm
    have hmi : m ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp [h m hmi hmj]
  rw [hzero, Nat.add_zero]

private theorem applyClause_edge_lip {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) {c : RClause I} (hc : ValidClause L c)
    (x : I → Bool) (k : I) :
    hamming (applyClause c x) (applyClause c (Function.update x k (!(x k)))) ≤ 1 := by
  set y := Function.update x k (!(x k))
  cases c with
  | empty i =>
    apply hamming_le_of_eq_outside_one _ _ k
    intro m hmk
    by_cases hmi : m = i
    · subst hmi; simp [applyClause]
    · simp [applyClause, y, Function.update_of_ne hmi, Function.update_of_ne hmk]
  | r1 i j =>
    obtain ⟨hij, _⟩ := hc
    by_cases hki : k = i
    · subst hki
      rw [hamming_eq_two_sites _ _ hij]
      · have hyk : y k = !(x k) := Function.update_self k (!(x k)) x
        have hyj : y j = x j := Function.update_of_ne hij.symm (!(x k)) x
        cases hxk : x k <;> cases hxj : x j <;>
          simp [applyClause, hyk, hyj, hxk, hxj, Function.update_of_ne hij]
      · intro m hmk hmj
        have hym : y m = x m := Function.update_of_ne hmk (!(x k)) x
        simp only [applyClause]
        split_ifs <;>
          simp [hym, Function.update_of_ne hmk, Function.update_of_ne hmj]
    · by_cases hkj : k = j
      · subst hkj
        rw [hamming_eq_two_sites _ _ hij]
        · have hyi : y i = x i := Function.update_of_ne hij (!(x k)) x
          have hyk : y k = !(x k) := Function.update_self k (!(x k)) x
          cases hxi : x i <;> cases hxk : x k <;>
            simp [applyClause, hyi, hyk, hxi, hxk, Function.update_of_ne hij]
        · intro m hmi hmk
          have hym : y m = x m := Function.update_of_ne hmk (!(x k)) x
          simp only [applyClause]
          split_ifs <;>
            simp [hym, Function.update_of_ne hmi, Function.update_of_ne hmk]
      · apply hamming_le_of_eq_outside_one _ _ k
        intro m hmk
        have hyi : y i = x i := Function.update_of_ne (Ne.symm hki) _ _
        have hyj : y j = x j := Function.update_of_ne (Ne.symm hkj) _ _
        have hym : y m = x m := Function.update_of_ne hmk _ _
        simp only [applyClause, hyi, hyj]
        split_ifs
        · by_cases hmj : m = j
          · subst hmj; simp
          · by_cases hmi : m = i
            · subst hmi; simp [Function.update_of_ne hij]
            · simp [hym, Function.update_of_ne hmj, Function.update_of_ne hmi]
        · exact hym.symm
  | r2 i j =>
    obtain ⟨hij, _⟩ := hc
    by_cases hki : k = i
    · subst hki
      rw [hamming_eq_two_sites _ _ hij]
      · have hyk : y k = !(x k) := Function.update_self k (!(x k)) x
        have hyj : y j = x j := Function.update_of_ne hij.symm (!(x k)) x
        cases hxk : x k <;> cases hxj : x j <;>
          simp [applyClause, hyk, hyj, hxk, hxj, Function.update_of_ne hij]
      · intro m hmk hmj
        have hym : y m = x m := Function.update_of_ne hmk (!(x k)) x
        simp only [applyClause]
        split_ifs <;>
          simp [hym, Function.update_of_ne hmk, Function.update_of_ne hmj]
    · by_cases hkj : k = j
      · subst hkj
        rw [hamming_eq_two_sites _ _ hij]
        · have hyi : y i = x i := Function.update_of_ne hij (!(x k)) x
          have hyk : y k = !(x k) := Function.update_self k (!(x k)) x
          cases hxi : x i <;> cases hxk : x k <;>
            simp [applyClause, hyi, hyk, hxi, hxk, Function.update_of_ne hij]
        · intro m hmi hmk
          have hym : y m = x m := Function.update_of_ne hmk (!(x k)) x
          simp only [applyClause]
          split_ifs <;>
            simp [hym, Function.update_of_ne hmi, Function.update_of_ne hmk]
      · apply hamming_le_of_eq_outside_one _ _ k
        intro m hmk
        have hyi : y i = x i := Function.update_of_ne (Ne.symm hki) _ _
        have hyj : y j = x j := Function.update_of_ne (Ne.symm hkj) _ _
        have hym : y m = x m := Function.update_of_ne hmk _ _
        simp only [applyClause, hyi, hyj]
        split_ifs
        · by_cases hmj : m = j
          · subst hmj; simp
          · by_cases hmi : m = i
            · subst hmi; simp [Function.update_of_ne hij]
            · simp [hym, Function.update_of_ne hmj, Function.update_of_ne hmi]
        · exact hym.symm

private theorem hamming_lip_of_edges {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → (I → Bool))
    (hedges : ∀ x k, hamming (f x) (f (Function.update x k (!(x k)))) ≤ 1)
    (x y : I → Bool) : hamming (f x) (f y) ≤ hamming x y := by
  let mix (s : Finset I) (i : I) := if i ∈ s then y i else x i
  have path (s : Finset I) : hamming (f x) (f (mix s)) ≤
      ∑ i ∈ s, (if x i = y i then 0 else (1 : Nat)) := by
    induction s using Finset.induction_on with
    | empty => simp [mix, hamming, distance]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      by_cases he : x i = y i
      · have same : mix (insert i s) = mix s := by
          funext j; by_cases hj : j = i <;> simp_all [mix]
        simpa [same, he] using ih
      · have diff : y i = !(x i) := by cases h1 : x i <;> cases h2 : y i <;> simp_all
        have step : mix (insert i s) = Function.update (mix s) i (!(mix s i)) := by
          funext j; by_cases hj : j = i <;> simp_all [mix, Function.update]
        rw [ite_eq_right he, Nat.add_comm, step]
        exact (hamming_triangle _ _ _).trans (Nat.add_le_add ih (hedges (mix s) i))
  simpa [mix, hamming, distance] using path Finset.univ

private theorem applyClause_lip {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) {c : RClause I} (hc : ValidClause L c)
    (x y : I → Bool) : hamming (applyClause c x) (applyClause c y) ≤ hamming x y :=
  hamming_lip_of_edges (applyClause c) (applyClause_edge_lip L hc) x y

private theorem applyClause_fix {I : Type} [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) {c : RClause I} (hc : ValidClause L c)
    {x : I → Bool} (hx : realizable L x) : applyClause c x = x := by
  cases c with
  | empty i =>
    have hxi : x i = false := by
      by_contra h
      have ht : x i = true := by cases h1 : x i <;> simp_all
      have hne := hx.1 i i ht ht
      change L i = ∅ at hc
      simp [hc] at hne
    funext m
    by_cases hm : m = i
    · subst hm; simp [applyClause, hxi]
    · simp [applyClause, Function.update_of_ne hm]
  | r1 i j =>
    obtain ⟨_, hinter⟩ := hc
    have hfalse : (x i && x j) = false := by
      by_contra h
      have h' : x i = true ∧ x j = true := by
        cases h1 : x i <;> cases h2 : x j <;> simp_all
      have hne := hx.1 i j h'.1 h'.2
      simp [hinter] at hne
    simp [applyClause, hfalse]
  | r2 i j =>
    obtain ⟨_, hsub⟩ := hc
    have hfalse : (x i && !x j) = false := by
      by_contra h
      have h' : x i = true ∧ x j = false := by
        cases h1 : x i <;> cases h2 : x j <;> simp_all
      have hxj := hx.2 i j h'.1 hsub
      simp [h'.2] at hxj
    simp [applyClause, hfalse]

/-- Strictly decreasing potential for 2-SAT folding under injective `L`. -/
private def phi {I : Type} [Fintype I] {p : Nat} (L : I → Finset (Fin p)) (x : I → Bool) : Nat :=
  ∑ i, if x i then (p + 1 - (L i).card) else 0

private theorem phi_le_bound {I : Type} [Fintype I] {p : Nat}
    (L : I → Finset (Fin p)) (x : I → Bool) :
    phi L x ≤ Fintype.card I * (p + 1) := by
  unfold phi
  calc
    ∑ i : I, (if x i then p + 1 - (L i).card else 0)
        ≤ ∑ _i : I, (p + 1) := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs <;> omega
    _ = Fintype.card I * (p + 1) := by simp

private theorem card_le_p {p : Nat} (s : Finset (Fin p)) : s.card ≤ p := by
  simpa using s.card_le_univ

private theorem phi_applyClause_le_or_lt {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (hL : Function.Injective L)
    {c : RClause I} (hc : ValidClause L c) (x : I → Bool) :
    (applyClause c x = x ∧ phi L (applyClause c x) = phi L x) ∨
      phi L (applyClause c x) < phi L x := by
  cases c with
  | empty i =>
    cases hxi : x i
    · left
      have heq : applyClause (.empty i) x = x := by
        funext m; by_cases hm : m = i
        · subst hm; simp [applyClause, hxi]
        · simp [applyClause, Function.update_of_ne hm]
      exact ⟨heq, by rw [heq]⟩
    · right
      change phi L (Function.update x i false) < phi L x
      unfold phi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hsame : ∑ m ∈ Finset.univ.erase i, (if Function.update x i false m then p + 1 - (L m).card else 0) =
          ∑ m ∈ Finset.univ.erase i, (if x m then p + 1 - (L m).card else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
      rw [hsame, Function.update_self, hxi]
      have hcard := card_le_p (L i)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
  | r1 i j =>
    obtain ⟨hij, _⟩ := hc
    by_cases hcond : x i = true ∧ x j = true
    · right
      unfold phi
      have hact : applyClause (.r1 i j) x = Function.update (Function.update x i false) j false := by
        simp [applyClause, hcond.1, hcond.2]
      rw [hact]
      set y := Function.update (Function.update x i false) j false
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjmem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjmem]
      have hsame : ∑ m ∈ (Finset.univ.erase i).erase j, (if y m then p + 1 - (L m).card else 0) =
          ∑ m ∈ (Finset.univ.erase i).erase j, (if x m then p + 1 - (L m).card else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmj := Finset.ne_of_mem_erase hm
        have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [y, Function.update_of_ne hmj, Function.update_of_ne hmi]
      have hyi : y i = false := by simp [y, Function.update_of_ne hij]
      have hyj : y j = false := by simp [y]
      rw [hsame, hyi, hyj, hcond.1, hcond.2]
      have hci := card_le_p (L i)
      have hcj := card_le_p (L j)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    · left
      have hbf : (x i && x j) = false := by
        cases h1 : x i <;> cases h2 : x j <;> simp_all
      have heq : applyClause (.r1 i j) x = x := by simp [applyClause, hbf]
      exact ⟨heq, by rw [heq]⟩
  | r2 i j =>
    obtain ⟨hij, hsub⟩ := hc
    by_cases hcond : x i = true ∧ x j = false
    · right
      unfold phi
      have hact : applyClause (.r2 i j) x = Function.update (Function.update x i false) j true := by
        simp [applyClause, hcond.1, hcond.2]
      rw [hact]
      set y := Function.update (Function.update x i false) j true
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjmem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hjmem]
      have hsame : ∑ m ∈ (Finset.univ.erase i).erase j, (if y m then p + 1 - (L m).card else 0) =
          ∑ m ∈ (Finset.univ.erase i).erase j, (if x m then p + 1 - (L m).card else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmj := Finset.ne_of_mem_erase hm
        have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        simp [y, Function.update_of_ne hmj, Function.update_of_ne hmi]
      have hyi : y i = false := by simp [y, Function.update_of_ne hij]
      have hyj : y j = true := by simp [y]
      rw [hsame, hyi, hyj, hcond.1, hcond.2]
      have hneL : L i ≠ L j := fun h => hij (hL h)
      have hssub : L i ⊂ L j := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneL⟩
      have hlt : (L i).card < (L j).card := Finset.card_lt_card hssub
      have hcj := card_le_p (L j)
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    · left
      have hbf : (x i && !x j) = false := by
        cases h1 : x i <;> cases h2 : x j <;> simp_all
      have heq : applyClause (.r2 i j) x = x := by simp [applyClause, hbf]
      exact ⟨heq, by rw [heq]⟩

private theorem phi_applyClause_le {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (hL : Function.Injective L)
    {c : RClause I} (hc : ValidClause L c) (x : I → Bool) :
    phi L (applyClause c x) ≤ phi L x := by
  rcases phi_applyClause_le_or_lt L hL hc x with ⟨_, he⟩ | hlt
  · omega
  · omega

private theorem foldl_lip {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (cs : List (RClause I))
    (hcs : ∀ c ∈ cs, ValidClause L c) (x y : I → Bool) :
    hamming (cs.foldl (fun w c => applyClause c w) x)
            (cs.foldl (fun w c => applyClause c w) y) ≤ hamming x y := by
  induction cs generalizing x y with
  | nil => exact le_refl _
  | cons c cs ih =>
    have hc : ValidClause L c := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, ValidClause L c' := fun c' hm => hcs c' (List.mem_cons_of_mem _ hm)
    exact (ih hcs' (applyClause c x) (applyClause c y)).trans (applyClause_lip L hc x y)

private theorem foldl_fix {I : Type} [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (cs : List (RClause I))
    (hcs : ∀ c ∈ cs, ValidClause L c) {x : I → Bool} (hx : realizable L x) :
    cs.foldl (fun w c => applyClause c w) x = x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : ValidClause L c := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, ValidClause L c' := fun c' hm => hcs c' (List.mem_cons_of_mem _ hm)
    simp only [List.foldl_cons, applyClause_fix L hc hx]
    exact ih hcs'

private theorem foldl_phi_le {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (hL : Function.Injective L)
    (cs : List (RClause I)) (hcs : ∀ c ∈ cs, ValidClause L c) (x : I → Bool) :
    phi L (cs.foldl (fun w c => applyClause c w) x) ≤ phi L x := by
  induction cs generalizing x with
  | nil => exact le_refl _
  | cons c cs ih =>
    have hc : ValidClause L c := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, ValidClause L c' := fun c' hm => hcs c' (List.mem_cons_of_mem _ hm)
    exact (ih hcs' (applyClause c x)).trans (phi_applyClause_le L hL hc x)

private theorem foldl_phi_lt_or_all_fix {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (hL : Function.Injective L)
    (cs : List (RClause I)) (hcs : ∀ c ∈ cs, ValidClause L c) (x : I → Bool) :
    phi L (cs.foldl (fun w c => applyClause c w) x) < phi L x ∨
      ∀ c ∈ cs, applyClause c x = x := by
  induction cs with
  | nil => right; intro _ hm; cases hm
  | cons c cs ih =>
    have hc : ValidClause L c := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, ValidClause L c' := fun c' hm => hcs c' (List.mem_cons_of_mem _ hm)
    rcases phi_applyClause_le_or_lt L hL hc x with ⟨hfix, _⟩ | hlt
    · simp only [List.foldl_cons, hfix]
      rcases ih hcs' with hlt' | hall
      · left; exact hlt'
      · right
        intro c' hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hfix
        · exact hall c' hm'
    · left
      simp only [List.foldl_cons]
      exact Nat.lt_of_le_of_lt (foldl_phi_le L hL cs hcs' (applyClause c x)) hlt

/-- Fixed list of all R1, R2, and empty-region folding clauses for `L`. -/
noncomputable def allClauses {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) : List (RClause I) :=
  let elems := (Finset.univ : Finset I).toList
  let empties := (elems.filter fun i => decide (L i = ∅)).map RClause.empty
  let pairs := elems.flatMap fun i => elems.map fun j => (i, j)
  let r1s := (pairs.filter fun ij => decide (ij.1 ≠ ij.2 ∧ L ij.1 ∩ L ij.2 = ∅)).map fun ij => RClause.r1 ij.1 ij.2
  let r2s := (pairs.filter fun ij => decide (ij.1 ≠ ij.2 ∧ L ij.1 ⊆ L ij.2)).map fun ij => RClause.r2 ij.1 ij.2
  empties ++ r1s ++ r2s

private theorem allClauses_valid {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) :
    ∀ c ∈ allClauses L, ValidClause L c := by
  intro c hm
  unfold allClauses at hm
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq] at hm
  rcases hm with (⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, ⟨_, hij⟩, rfl⟩) | ⟨⟨i, j⟩, ⟨_, hij⟩, rfl⟩
  · exact hi
  · exact hij
  · exact hij

private theorem realizable_of_allClauses_fix {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) {x : I → Bool}
    (hfix : ∀ c ∈ allClauses L, applyClause c x = x) : realizable L x := by
  constructor
  · intro i j hxi hxj
    by_contra hempty
    have hinter : L i ∩ L j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    by_cases hij : i = j
    · subst hij
      have hem : L i = ∅ := by simpa using hinter
      have hmem : RClause.empty i ∈ allClauses L := by
        unfold allClauses
        simp [hem]
      have hf := congrArg (fun f => f i) (hfix _ hmem)
      simp [applyClause, hxi] at hf
    · have hmem : RClause.r1 i j ∈ allClauses L := by
        unfold allClauses
        simp [hij, hinter]
      have hf := congrArg (fun f => f i) (hfix _ hmem)
      simp [applyClause, hxi, hxj, Function.update_of_ne hij] at hf
  · intro i j hxi hsub
    by_cases hij : i = j
    · subst hij; exact hxi
    · by_contra hxj
      have hxjf : x j = false := by cases h : x j <;> simp_all
      have hmem : RClause.r2 i j ∈ allClauses L := by
        unfold allClauses
        simp [hij, hsub]
      have hf := congrArg (fun f => f i) (hfix _ hmem)
      simp [applyClause, hxi, hxjf, Function.update_of_ne hij] at hf

/-- One full pass of all 2-SAT folding moves for `L`. -/
noncomputable def foldPass {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (x : I → Bool) : I → Bool :=
  (allClauses L).foldl (fun w c => applyClause c w) x

/-- Explicit Hamming retraction onto `realizable L` via iterated 2-SAT folding. -/
noncomputable def realizableRetract {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (x : I → Bool) : I → Bool :=
  (foldPass L)^[Fintype.card I * (p + 1) + 1] x

private theorem iterate_lip {I : Type} [Fintype I] (f : (I → Bool) → (I → Bool))
    (hlip : ∀ x y, hamming (f x) (f y) ≤ hamming x y) :
    ∀ n x y, hamming (f^[n] x) (f^[n] y) ≤ hamming x y
  | 0, _, _ => le_refl _
  | n + 1, x, y => by
    simp only [Function.iterate_succ_apply']
    exact (hlip _ _).trans (iterate_lip f hlip n x y)

private theorem iterate_fix {I : Type} (f : (I → Bool) → (I → Bool)) {x : I → Bool} (h : f x = x) :
    ∀ n, f^[n] x = x
  | 0 => rfl
  | n + 1 => by simp only [Function.iterate_succ_apply', iterate_fix f h n, h]

private theorem iterate_phi_drop {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (hL : Function.Injective L) :
    ∀ n x, ¬ realizable L ((foldPass L)^[n] x) →
      phi L ((foldPass L)^[n] x) + n ≤ phi L x
  | 0, _, _ => by simp
  | n + 1, x, hnot => by
    have hnot_n : ¬ realizable L ((foldPass L)^[n] x) := by
      intro hreal
      apply hnot
      rw [Function.iterate_succ_apply', foldPass, foldl_fix L _ (allClauses_valid L) hreal]
      exact hreal
    have ihn := iterate_phi_drop L hL n x hnot_n
    have hstep : phi L (foldPass L ((foldPass L)^[n] x)) < phi L ((foldPass L)^[n] x) := by
      rcases foldl_phi_lt_or_all_fix L hL (allClauses L) (allClauses_valid L) ((foldPass L)^[n] x) with hlt | hall
      · exact hlt
      · exact False.elim (hnot_n (realizable_of_allClauses_fix L hall))
    rw [Function.iterate_succ_apply']
    omega

/-- **P2-E1u (Arbitrary-`p` Uniform-Weight Retraction Theorem):**
For any `p : Nat`, any finite `I`, and any injective `L : I → Finset (Fin p)`,
`realizableRetract L` is a Hamming-nonexpansive retraction onto `realizable L`. -/
theorem realizable_hamming_retract {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (hL : Function.Injective L) :
    (∀ x, realizable L (realizableRetract L x)) ∧
    (∀ x, realizable L x → realizableRetract L x = x) ∧
    (∀ x y, distance (fun _ : I => (1 : Nat)) (realizableRetract L x) (realizableRetract L y) ≤
      distance (fun _ : I => (1 : Nat)) x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_contra hnot
    have hdrop := iterate_phi_drop L hL (Fintype.card I * (p + 1) + 1) x hnot
    have hbd := phi_le_bound L x
    omega
  · intro x hx
    exact iterate_fix (foldPass L) (foldl_fix L _ (allClauses_valid L) hx) _
  · intro x y
    exact iterate_lip (foldPass L) (foldl_lip L _ (allClauses_valid L)) _ x y

private theorem distance_const {I : Type} [Fintype I] (c : Nat) (x y : I → Bool) :
    distance (fun _ : I => c) x y = c * distance (fun _ : I => (1 : Nat)) x y := by
  unfold distance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- **Arbitrary-`p` Uniform-Weight Spectrum Equivalence (`Spec = Spec^A`):**
For any `p` parties, any injective LHS regions `L : I → Finset (Fin p)` with uniform weight `c`,
any RHS `(R, b')`, and any scale `k`, a full-cube integer contraction map exists iff a
realizable-domain integer contraction map exists. -/
theorem uniform_weight_full_cube_iff_realizable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {p : Nat} (L : I → Finset (Fin p)) (hL : Function.Injective L)
    (R : J → Finset (Fin p)) (c : Nat) (b' : J → Nat) (k : Nat) :
    Nonempty (Cert L R (fun _ => c) b' (fun _ => True) k) ↔
      Nonempty (Cert L R (fun _ => c) b' (realizable L) k) := by
  constructor
  · rintro ⟨C⟩
    exact ⟨{
      value := C.value
      pin_mem := pin_mem_realizable L
      bound := fun x _ j => C.bound x trivial j
      boundary := C.boundary
      contracts := fun x _ y _ => C.contracts x trivial y trivial
    }⟩
  · rintro ⟨C⟩
    obtain ⟨hmem, hfix, hlip⟩ := realizable_hamming_retract L hL
    refine ⟨certPullback C (realizableRetract L) hmem ?_ ?_⟩
    · intro q
      exact hfix (pin L q) (pin_mem_realizable L q)
    · intro x y
      rw [distance_const c (realizableRetract L x) (realizableRetract L y), distance_const c x y]
      exact Nat.mul_le_mul_left c (hlip x y)

end UniformRetraction

section SupertermObstruction

/-- Weighted Hamming weight of a Boolean word. -/
def wordWeight {I : Type} [Fintype I] (a : I → Nat) (x : I → Bool) : Nat :=
  ∑ i, if x i then a i else 0

private theorem distance_zero_eq_weight {I : Type} [Fintype I] (a : I → Nat) (x : I → Bool) :
    distance a x (fun _ => false) = wordWeight a x := by
  unfold distance wordWeight
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> simp

private theorem distance_inter_identity {I : Type} [Fintype I] (a : I → Nat) (x y : I → Bool) :
    distance a x y + 2 * (∑ i, if x i && y i then a i else 0) =
      wordWeight a x + wordWeight a y := by
  unfold distance wordWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp [Nat.two_mul]

private theorem inter_weight_le {I : Type} [Fintype I] (a : I → Nat) (x y : I → Bool) :
    (∑ i, if x i && y i then a i else 0) ≤ wordWeight a x := by
  unfold wordWeight
  apply Finset.sum_le_sum
  intro i _
  cases x i <;> cases y i <;> simp

/-- **P2-E6 (Superterm Lemma, arbitrary `p` and `I`):**
Suppose `L : I → Finset (Fin p)` has a purifier `o : Fin p` absent from every `L i` and
positive weights `a : I → Nat`. If `ρ : (I → Bool) → (I → Bool)` maps into `realizable L`,
fixes all pins, and is `a`-nonexpansive, then for every nonempty term `i`, the image `y = ρ(e_i)`
has total weight exactly `a i`, is `realizable L`, and selects only superterms `L j ⊇ L i`. -/
theorem superterm_lemma {I : Type} [Fintype I] [DecidableEq I] {p : Nat}
    (L : I → Finset (Fin p)) (a : I → Nat) (ha : ∀ i, 0 < a i)
    (o : Fin p) (ho : ∀ i, o ∉ L i)
    (ρ : (I → Bool) → (I → Bool))
    (hmem : ∀ x, realizable L (ρ x))
    (hpins : ∀ c, ρ (pin L c) = pin L c)
    (hlip : ∀ x y, distance a (ρ x) (ρ y) ≤ distance a x y)
    (i : I) (hne : (L i).Nonempty) :
    let y := ρ (Function.update (fun _ => false) i true)
    realizable L y ∧ wordWeight a y = a i ∧ ∀ j, y j = true → L i ⊆ L j := by
  intro y
  have hpinO : pin L o = fun _ => false := by
    funext j; simp [pin, ho j]
  have hwt_ei : wordWeight a (Function.update (fun _ => false) i true) = a i := by
    unfold wordWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hz : ∑ j ∈ Finset.univ.erase i,
        (if Function.update (fun _ => false) i true j then a j else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hz, Function.update_self]; simp
  have hwt_le : wordWeight a y ≤ a i := by
    have h0 := hlip (Function.update (fun _ => false) i true) (pin L o)
    change distance a y (ρ (pin L o)) ≤ distance a (Function.update (fun _ => false) i true) (pin L o) at h0
    rw [hpins o, hpinO, distance_zero_eq_weight, distance_zero_eq_weight, hwt_ei] at h0
    exact h0
  have hsub : ∀ q ∈ L i, wordWeight a y = a i ∧ ∀ j, y j = true → q ∈ L j := by
    intro q hq
    have hdist_ei : distance a (Function.update (fun _ => false) i true) (pin L q) + a i =
        wordWeight a (pin L q) := by
      have hid := distance_inter_identity a (Function.update (fun _ => false) i true) (pin L q)
      have hinter : (∑ j, if Function.update (fun _ => false) i true j && pin L q j then a j else 0) = a i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hz : ∑ j ∈ Finset.univ.erase i,
            (if Function.update (fun _ => false) i true j && pin L q j then a j else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hz, Function.update_self]
        simp [pin, hq]
      rw [hinter, hwt_ei] at hid
      omega
    have hlip_q : distance a y (pin L q) ≤ distance a (Function.update (fun _ => false) i true) (pin L q) := by
      have h := hlip (Function.update (fun _ => false) i true) (pin L q)
      rw [hpins q] at h
      exact h
    have hid_y := distance_inter_identity a y (pin L q)
    have hle_y := inter_weight_le a y (pin L q)
    have hwt_eq : wordWeight a y = a i := by omega
    have hinter_eq : (∑ j, if y j && pin L q j then a j else 0) = wordWeight a y := by omega
    refine ⟨hwt_eq, ?_⟩
    intro j hyj
    by_contra hnq
    have hlt_j : (if y j && pin L q j then a j else 0) < (if y j then a j else 0) := by
      simp [hyj, pin, hnq, ha j]
    have hlt_sum : (∑ k, if y k && pin L q k then a k else 0) < wordWeight a y := by
      unfold wordWeight
      apply Finset.sum_lt_sum
      · intro k _; cases y k <;> cases pin L q k <;> simp
      · exact ⟨j, Finset.mem_univ j, hlt_j⟩
    omega
  obtain ⟨q0, hq0⟩ := hne
  refine ⟨hmem _, (hsub q0 hq0).1, ?_⟩
  intro j hyj q hq
  exact (hsub q hq).2 j hyj

private theorem f7_alpha_pos : ∀ i : Fin 20, 0 < F7.alpha i := by decide
private theorem f7_purifier_absent : ∀ i : Fin 20, (7 : Fin 8) ∉ F7.L i := by decide
private theorem f7_term3_nonempty : (F7.L 3).Nonempty := by decide
private theorem f7_term3_superterm_weight (j : Fin 20) (h : F7.L 3 ⊆ F7.L j) :
    j = 3 ∨ F7.alpha j = 2 := by
  revert j h; decide
private theorem f7_term3_sub_term10 : F7.L 3 ⊆ F7.L 10 := by decide

private theorem le_wordWeight {I : Type} [Fintype I] (a : I → Nat) (y : I → Bool)
    {j : I} (hj : y j = true) : a j ≤ wordWeight a y := by
  unfold wordWeight
  calc a j
      = (if y j then a j else 0) := by simp [hj]
    _ ≤ ∑ k : I, (if y k then a k else 0) :=
        Finset.single_le_sum (f := fun k => if y k then a k else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- **F7 Corollary of P2-E6:** No pin-fixing `F7.alpha`-nonexpansive map
`ρ : (Fin 20 → Bool) → (Fin 20 → Bool)` can map the full F7 cube into `realizable F7.L`.
This unconditionally closes the RHS-free retraction route onto `A(F7)`. -/
theorem f7_no_realizable_retraction (ρ : F7.X → F7.X)
    (hmem : ∀ x, realizable F7.L (ρ x))
    (hpins : ∀ c : Fin 8, ρ (pin F7.L c) = pin F7.L c)
    (hlip : ∀ x y, distance F7.alpha (ρ x) (ρ y) ≤ distance F7.alpha x y) : False := by
  obtain ⟨hreal, hwt, hsup⟩ := superterm_lemma F7.L F7.alpha f7_alpha_pos 7 f7_purifier_absent
    ρ hmem hpins hlip 3 f7_term3_nonempty
  generalize ρ (Function.update (fun _ => false) 3 true) = y at hreal hwt hsup
  have halpha3 : F7.alpha 3 = 1 := by decide
  have halpha10 : F7.alpha 10 = 2 := by decide
  have hwt1 : wordWeight F7.alpha y = 1 := halpha3 ▸ hwt
  have hne_all_false : ∃ j : Fin 20, y j = true := by
    by_contra hall
    have hz : wordWeight F7.alpha y = 0 := by
      unfold wordWeight
      apply Finset.sum_eq_zero
      intro j _
      have hj : y j = false := by
        cases h : y j
        · rfl
        · exact False.elim (hall ⟨j, h⟩)
      simp [hj]
    exact absurd (hz.symm.trans hwt1) (by decide)
  obtain ⟨j, hyj⟩ := hne_all_false
  rcases f7_term3_superterm_weight j (hsup j hyj) with rfl | haj
  · have hy10 : y 10 = true := hreal.2 3 10 hyj f7_term3_sub_term10
    have hge : F7.alpha 10 ≤ wordWeight F7.alpha y := le_wordWeight F7.alpha y hy10
    rw [halpha10, hwt1] at hge
    exact absurd hge (by decide)
  · have hge : F7.alpha j ≤ wordWeight F7.alpha y := le_wordWeight F7.alpha y hyj
    rw [haj, hwt1] at hge
    exact absurd hge (by decide)

end SupertermObstruction

section LatticeAndParity

open scoped BigOperators

/-- **P2-T1 (Affine Lattice Obstruction Theorem, arbitrary dimension):**
If an integer vector `x : Fin n → ℤ` satisfies the scaled affine system `M x = k b` over `ℚ`,
and `y : Fin m → ℚ` is any rational dual multiplier with `yᵀ M ∈ ℤⁿ`, then `k * (yᵀ b) ∈ ℤ`.
In particular, the denominator of `yᵀ b` must divide every feasible scale `k`. -/
theorem affine_lattice_obstruction {m n : Nat}
    (M : Fin m → Fin n → ℤ) (b : Fin m → ℚ) (k : ℤ)
    (x : Fin n → ℤ) (hx : ∀ i, ∑ j, (M i j : ℚ) * (x j : ℚ) = (k : ℚ) * b i)
    (y : Fin m → ℚ) (hyM : ∀ j, ∃ z : ℤ, ∑ i, y i * (M i j : ℚ) = (z : ℚ)) :
    ∃ z : ℤ, (k : ℚ) * (∑ i, y i * b i) = (z : ℚ) := by
  choose c hc using hyM
  refine ⟨∑ j, c j * x j, ?_⟩
  have h1 : (k : ℚ) * (∑ i, y i * b i) = ∑ i, y i * ((k : ℚ) * b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h1]
  have h2 : ∑ i, y i * ((k : ℚ) * b i) = ∑ i, ∑ j, y i * ((M i j : ℚ) * (x j : ℚ)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← hx i, Finset.mul_sum]
  rw [h2, Finset.sum_comm]
  have h3 : ∑ j, ∑ i, y i * ((M i j : ℚ) * (x j : ℚ)) = ∑ j, ((c j : ℚ) * (x j : ℚ)) := by
    apply Finset.sum_congr rfl
    intro j _
    calc
      ∑ i, y i * ((M i j : ℚ) * (x j : ℚ))
          = (∑ i, y i * (M i j : ℚ)) * (x j : ℚ) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _; ring
      _ = (c j : ℚ) * (x j : ℚ) := by rw [hc j]
  rw [h3]
  push_cast
  rfl

/-- **P2-U1 (Uniqueness of Modulus 2 as the Sign-Blind Shadow):**
Among moduli `q ≥ 2`, `q = 2` is the unique modulus such that `s * y ≡ y (mod q)` for
every sign `s ∈ {1, -1}` and every integer `y`. -/
theorem parity_unique_sign_blind_modulus (q : Nat) (hq : 2 ≤ q) :
    (∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ y : ℤ, s * y ≡ y [ZMOD (q : ℤ)]) ↔ q = 2 := by
  constructor
  · intro h
    have hneg := h (-1) (Or.inr rfl) 1
    rw [Int.modEq_iff_dvd] at hneg
    have h2 : (q : ℤ) ∣ 2 := by
      have : (1 : ℤ) - (-1) * 1 = 2 := by norm_num
      rwa [this] at hneg
    have hle : q ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h2)
    omega
  · rintro rfl s (rfl | rfl) y
    · simp
    · rw [Int.modEq_iff_dvd]
      refine ⟨y, ?_⟩
      ring

end LatticeAndParity

end Emergence.ExtensionTheory
