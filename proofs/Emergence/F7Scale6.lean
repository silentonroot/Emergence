module

public import Emergence.F7Scale6.Check0
public import Emergence.F7Scale6.Check1
public import Emergence.F7Scale6.Check2
public import Emergence.F7Scale6.Check3
public import Emergence.F7Scale6.Check4
public import Emergence.F7Scale6.Check5
public import Emergence.F7Scale6.Check6
public import Emergence.F7Scale6.Check7

/-! # Complete Lean classification of `Stab(F7)`-equivariant scales on `A(F7)`

Combines:
- `Emergence.F7.six_dvd_of_equivariant` (necessity: `6 ∣ k`, from `F7Equivariant.lean`)
- `Emergence.F7.scale6_equivariant` (existence at `k = 6`, checked via `realizable_edges_suffice`
  on the 11,046-word orbit-sum map split across 8 independently kernel-checked subtrees)
- `Counts.Cert.scale` (existence at every multiple `6 * m`)

to prove `Emergence.F7.equivariant_scale_iff`: for all `k : Nat`, a `Stab(F7)`-equivariant
integer count certificate for `k · F7` on `A(F7)` exists **if and only if** `6 ∣ k`. -/

@[expose] public section
namespace Emergence.F7
open Weighted Counts Scale6

theorem check_root :
    checkSub rootCert 0 (Word20.ofFn fun _ => false) rootCert = true := by
  change checkSub rootCert 0 (Word20.ofFn fun _ => false)
    (.node (.node (.node sub0 sub1) (.node sub2 sub3))
           (.node (.node sub4 sub5) (.node sub6 sub7))) = true
  simp only [checkSub, show (0 : Nat) < 20 by decide, show (1 : Nat) < 20 by decide,
    show (2 : Nat) < 20 by decide, ↓reduceDIte, Bool.and_eq_true]
  exact ⟨⟨⟨check_sub0, check_sub1⟩, ⟨check_sub2, check_sub3⟩⟩,
         ⟨⟨check_sub4, check_sub5⟩, ⟨check_sub6, check_sub7⟩⟩⟩

theorem check_pins (c : Fin 8) :
    rootCert.lookup (Word20.ofFn (pin F7.L c)) =
      some ⟨if pin F7.R c ⟨0, by decide⟩ then 6 * F7.beta ⟨0, by decide⟩ else 0, if pin F7.R c ⟨1, by decide⟩ then 6 * F7.beta ⟨1, by decide⟩ else 0, if pin F7.R c ⟨2, by decide⟩ then 6 * F7.beta ⟨2, by decide⟩ else 0, if pin F7.R c ⟨3, by decide⟩ then 6 * F7.beta ⟨3, by decide⟩ else 0, if pin F7.R c ⟨4, by decide⟩ then 6 * F7.beta ⟨4, by decide⟩ else 0, if pin F7.R c ⟨5, by decide⟩ then 6 * F7.beta ⟨5, by decide⟩ else 0, if pin F7.R c ⟨6, by decide⟩ then 6 * F7.beta ⟨6, by decide⟩ else 0, if pin F7.R c ⟨7, by decide⟩ then 6 * F7.beta ⟨7, by decide⟩ else 0, if pin F7.R c ⟨8, by decide⟩ then 6 * F7.beta ⟨8, by decide⟩ else 0, if pin F7.R c ⟨9, by decide⟩ then 6 * F7.beta ⟨9, by decide⟩ else 0, if pin F7.R c ⟨10, by decide⟩ then 6 * F7.beta ⟨10, by decide⟩ else 0, if pin F7.R c ⟨11, by decide⟩ then 6 * F7.beta ⟨11, by decide⟩ else 0, if pin F7.R c ⟨12, by decide⟩ then 6 * F7.beta ⟨12, by decide⟩ else 0, if pin F7.R c ⟨13, by decide⟩ then 6 * F7.beta ⟨13, by decide⟩ else 0, if pin F7.R c ⟨14, by decide⟩ then 6 * F7.beta ⟨14, by decide⟩ else 0, if pin F7.R c ⟨15, by decide⟩ then 6 * F7.beta ⟨15, by decide⟩ else 0, if pin F7.R c ⟨16, by decide⟩ then 6 * F7.beta ⟨16, by decide⟩ else 0, if pin F7.R c ⟨17, by decide⟩ then 6 * F7.beta ⟨17, by decide⟩ else 0, if pin F7.R c ⟨18, by decide⟩ then 6 * F7.beta ⟨18, by decide⟩ else 0, if pin F7.R c ⟨19, by decide⟩ then 6 * F7.beta ⟨19, by decide⟩ else 0, if pin F7.R c ⟨20, by decide⟩ then 6 * F7.beta ⟨20, by decide⟩ else 0, if pin F7.R c ⟨21, by decide⟩ then 6 * F7.beta ⟨21, by decide⟩ else 0, if pin F7.R c ⟨22, by decide⟩ then 6 * F7.beta ⟨22, by decide⟩ else 0, if pin F7.R c ⟨23, by decide⟩ then 6 * F7.beta ⟨23, by decide⟩ else 0⟩ := by
  revert c; decide

/-- Explicit `Stab(F7)`-equivariant integer count certificate for `6 · F7` on `A(F7)`. -/
def scale6_equivariant :
    { C : Cert L R alpha beta (realizable L) 6 //
       C.Equivariant rot rho ∧ C.Equivariant rotT rhoTau ∧ C.Equivariant rotS rhoS } :=
  certOfCheck rootCert check_root check_pins

theorem ustar_realizable : realizable L ustar := by
  constructor <;> intro i j <;> revert i j <;> decide

theorem w0_realizable : realizable L w0 := by
  constructor <;> intro i j <;> revert i j <;> decide

theorem w1_realizable : realizable L w1 := by
  constructor <;> intro i j <;> revert i j <;> decide

theorem w2_realizable : realizable L w2 := by
  constructor <;> intro i j <;> revert i j <;> decide

/-- **Complete classification of `Stab(F7)`-equivariant scales on `A(F7)`.**
An equivariant integer count map at scale `k` on `A(F7)` exists iff `6 ∣ k`.
In particular, the least positive equivariant scale on `A(F7)` is `6`. -/
theorem equivariant_scale_iff (k : Nat) :
    (∃ C : Cert L R alpha beta (realizable L) k,
      C.Equivariant rot rho ∧ C.Equivariant rotT rhoTau ∧ C.Equivariant rotS rhoS) ↔ 6 ∣ k := by
  constructor
  · rintro ⟨C, hR, hT, hS⟩
    exact six_dvd_of_equivariant C ustar_realizable w0_realizable w1_realizable w2_realizable hR hT hS
  · rintro ⟨m, rfl⟩
    obtain ⟨C6, hR, hT, hS⟩ := scale6_equivariant
    have hmul : 6 * m = m * 6 := Nat.mul_comm 6 m
    rw [hmul]
    refine ⟨C6.scale m, ?_, ?_, ?_⟩
    · intro x hx j; show m * C6.value (rot x) (rho j) = m * C6.value x j; rw [hR x hx j]
    · intro x hx j; show m * C6.value (rotT x) (rhoTau j) = m * C6.value x j; rw [hT x hx j]
    · intro x hx j; show m * C6.value (rotS x) (rhoS j) = m * C6.value x j; rw [hS x hx j]

end Emergence.F7
