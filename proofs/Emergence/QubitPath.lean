module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Emergence.QubitPath

inductive Site | a | m | b
inductive Gate | am | mb

abbrev Word := Bool × Bool × Bool
abbrev Ket := Word → ℂ
abbrev Kernel := Word → Word → ℂ

def bit (s : Site) (x : Word) : Bool :=
  match s with
  | .a => x.1
  | .m => x.2.1
  | .b => x.2.2

def swap (g : Gate) (x : Word) : Word :=
  match g with
  | .am => (x.2.1, x.1, x.2.2)
  | .mb => (x.1, x.2.2, x.2.1)

theorem swap_twice (g : Gate) (x : Word) : swap g (swap g x) = x := by
  cases g <;> rfl

/-- The action on amplitudes is a complex-linear bijection. -/
def evolve (g : Gate) : Ket ≃ₗ[ℂ] Ket where
  toFun ψ x := ψ (swap g x)
  invFun ψ x := ψ (swap g x)
  left_inv ψ := funext fun x => congrArg ψ (swap_twice g x)
  right_inv ψ := funext fun x => congrArg ψ (swap_twice g x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hermitian (ψ φ : Ket) : ℂ := ∑ x, star (ψ x) * φ x

theorem evolve_unitary (g : Gate) (ψ φ : Ket) :
    hermitian (evolve g ψ) (evolve g φ) = hermitian ψ φ := by
  let e : Word ≃ Word := ⟨swap g, swap g, swap_twice g, swap_twice g⟩
  exact e.sum_comp (fun x => star (ψ x) * φ x)

def excitation (x : Word) : ℕ := x.1.toNat + x.2.1.toNat + x.2.2.toNat

def energy (ψ : Ket) (x : Word) : ℂ := excitation x * ψ x

theorem evolve_commutes_energy (g : Gate) (ψ : Ket) :
    energy (evolve g ψ) = evolve g (energy ψ) := by
  funext x
  change (excitation x : ℂ) * ψ (swap g x) = (excitation (swap g x) : ℂ) * ψ (swap g x)
  cases g <;> simp [excitation, swap, Nat.add_comm, Nat.add_left_comm]

theorem energy_expectation (g : Gate) (ψ : Ket) :
    hermitian (evolve g ψ) (energy (evolve g ψ)) = hermitian ψ (energy ψ) := by
  rw [evolve_commutes_energy, evolve_unitary]

/-- The joint computational-basis measurement uses the same word for both labels. -/
def disagreement (w : Word → ℝ) (s t : Site) : ℝ :=
  ∑ x, if bit s x = bit t x then 0 else w x

theorem disagreement_pseudometric (w : Word → ℝ) (hw : ∀ x, 0 ≤ w x) (s t u : Site) :
    0 ≤ disagreement w s t ∧ disagreement w s s = 0 ∧
    disagreement w s t = disagreement w t s ∧
    disagreement w s u ≤ disagreement w s t + disagreement w t u := by
  unfold disagreement
  refine ⟨Finset.sum_nonneg (fun x _ => ?_), by simp, ?_, ?_⟩
  · split <;> simp [hw]
  · apply Finset.sum_congr rfl
    intro x _
    cases bit s x <;> cases bit t x <;> rfl
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    cases bit s x <;> cases bit t x <;> cases bit u x <;> simp [hw]

def born (ψ : Ket) (x : Word) : ℝ := Complex.normSq (ψ x)

/-- A Bell pair on AM, with B in |0⟩. The common phase allows rational coordinates. -/
noncomputable def bell (x : Word) : ℂ :=
  if x = (false, false, false) ∨ x = (true, true, false) then ⟨1/2, 1/2⟩ else 0

theorem bell_distance :
    (∑ x, born bell x) = 1 ∧ disagreement (born bell) .a .b = 1/2 ∧
    disagreement (born (evolve .mb bell)) .a .b = 0 := by
  norm_num [disagreement, born, bit, evolve, bell, swap, Fintype.sum_prod_type,
    Fintype.sum_bool, Complex.normSq_apply]

/-- Matrix kernel of U ρ U† in the AMB computational basis. -/
def step (g : Gate) (ρ : Kernel) (x y : Word) : ℂ := ρ (swap g x) (swap g y)

def pureKernel (ψ : Ket) (x y : Word) : ℂ := ψ x * star (ψ y)

theorem step_pure (g : Gate) (ψ : Ket) :
    step g (pureKernel ψ) = pureKernel (evolve g ψ) := rfl

/-- Insert the active bit at its site, leaving the spectators in AMB order. -/
def insertBit (s : Site) (i u v : Bool) : Word :=
  match s with
  | .a => (i, u, v)
  | .m => (u, i, v)
  | .b => (u, v, i)

def marginal (ρ : Kernel) (s : Site) (i j : Bool) : ℂ :=
  ∑ u, ∑ v, ρ (insertBit s i u v) (insertBit s j u v)

def origin (g : Gate) (s : Site) : Site :=
  match g, s with
  | .am, .a => .m
  | .am, .m => .a
  | .mb, .m => .b
  | .mb, .b => .m
  | _, s => s

/-- Each reduced density matrix comes from the same site or its coupled neighbour. -/
theorem marginal_step (g : Gate) (ρ : Kernel) (s : Site) :
    marginal (step g ρ) s = marginal ρ (origin g s) := by
  funext i j
  cases g <;> cases s <;> simp only [marginal, step, origin, swap, insertBit, Fintype.sum_bool]
    <;> ac_rfl

theorem one_tick_indistinguishable (g : Gate) (ρ σ : Kernel)
    (hm : marginal ρ .m = marginal σ .m) (hb : marginal ρ .b = marginal σ .b) :
    marginal (step g ρ) .b = marginal (step g σ) .b := by
  rw [marginal_step, marginal_step]
  cases g
  · exact hb
  · exact hm

theorem two_tick_transfer (ρ : Kernel) :
    marginal (step .mb (step .am ρ)) .b = marginal ρ .a := by
  rw [marginal_step, marginal_step]
  rfl

/-- F a b i j is entry (a,b) of the image of matrix unit |i⟩⟨j|. -/
abbrev LocalMap := Bool → Bool → Bool → Bool → ℂ

def TracePreserving (F : LocalMap) : Prop :=
  ∀ i j, (∑ a, F a a i j) = if i = j then 1 else 0

def encodeAtA (F : LocalMap) (ρ : Kernel) (x y : Word) : ℂ :=
  ∑ i, ∑ j, F x.1 y.1 i j * ρ (i, x.2) (j, y.2)

def traceA (ρ : Kernel) (p q : Bool × Bool) : ℂ := ∑ a, ρ (a, p) (a, q)

theorem traceA_local (F : LocalMap) (h : TracePreserving F) (ρ : Kernel) :
    traceA (encodeAtA F ρ) = traceA ρ := by
  funext p q
  change (∑ a, ∑ i, ∑ j, F a a i j * ρ (i, p) (j, q)) = ∑ a, ρ (a, p) (a, q)
  calc
    _ = ∑ i, ∑ j, ∑ a, F a a i j * ρ (i, p) (j, q) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      unfold TracePreserving at h
      simp_rw [← Finset.sum_mul, h]
      simp [ite_mul]

theorem no_signal_one_tick (F : LocalMap) (h : TracePreserving F) (g : Gate) (ρ : Kernel) :
    marginal (step g (encodeAtA F ρ)) .b = marginal (step g ρ) .b := by
  have same (p q : Bool → Bool × Bool) :
      (∑ a, ∑ v, encodeAtA F ρ (a, p v) (a, q v)) = ∑ a, ∑ v, ρ (a, p v) (a, q v) := by
    calc
      _ = ∑ v, traceA (encodeAtA F ρ) (p v) (q v) := Finset.sum_comm
      _ = _ := by
        rw [traceA_local F h]
        exact Finset.sum_comm
  apply one_tick_indistinguishable <;> funext i j
  · exact same (fun v => (i, v)) (fun v => (j, v))
  · exact same (fun v => (v, i)) (fun v => (v, j))

end Emergence.QubitPath
