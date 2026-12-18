module

public import Emergence.B7
public import Emergence.Presentation
public import Emergence.Realizable

@[expose] public section
namespace Emergence.B7
open Weighted Counts

/-- The spectrum is independent of all other inputs once the eight pins and z are present. -/
theorem domain_spectrum (D : X → Prop) (hz : D z) (hp : ∀ c, D (pin L c)) (k : Nat) :
    Nonempty (Cert L R alpha beta D k) ↔ 2 ∣ k := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C.value z 0, (forced_half C hz).symm⟩
  · intro hk
    obtain ⟨C⟩ := (full_spectrum k).mpr hk
    exact ⟨C.restrict D (fun _ _ => trivial) hp⟩

theorem realizable_spectrum (k : Nat) :
    Nonempty (Cert L R alpha beta (realizable L) k) ↔ 2 ∣ k :=
  domain_spectrum _ z_realizable (by unfold realizable; decide) k

/-- At scale one this includes arbitrary off-diagonal input words on all 21 unit slots. -/
theorem no_fully_expanded :
    ¬ ∃ f : (Slots alpha → Bool) → Slots beta → Bool,
      (∀ c, f (fun s => pin L c s.1) = fun s => pin R c s.1) ∧
      ∀ x y, distance (fun _ => (1 : Nat)) (f x) (f y) ≤ distance (fun _ => (1 : Nat)) x y := by
  rintro ⟨f, hp, hl⟩
  exact no_unscaled (D := Full) trivial ⟨of_expanded L R alpha beta f hp hl⟩

/-- Partitioning any coefficient into integer pieces cannot remove the odd-scale obstruction. -/
theorem presentation_even (k : Nat) (m : Fin 8 → Nat) (n : Fin 7 → Nat)
    (w : Slots m → Nat) (v : Slots n → Nat)
    (ha : ∀ i, ∑ s : Fin (m i), w ⟨i,s⟩ = k * alpha i)
    (hb : ∀ j, ∑ s : Fin (n j), v ⟨j,s⟩ = k * beta j)
    (f : (Slots m → Bool) → Slots n → Bool)
    (hp : ∀ c, f (fun s => pin L c s.1) = fun s => pin R c s.1)
    (hl : ∀ x y, distance v (f x) (f y) ≤ distance w x y) : 2 ∣ k :=
  (full_spectrum k).mp ⟨of_presentation L R alpha beta k m n w v ha hb f hp hl⟩

/-- The eight balls use their actual weighted input radii, including the purifier. -/
def FitsPin (u : Fin 7 → Nat) (c : Fin 8) :=
  l1 u (target 1 c) ≤ distance alpha z (pin L c)

theorem seven_infeasible :
    ¬ ∃ u : Fin 7 → Nat, (∀ j, u j ≤ beta j) ∧ ∀ c : Fin 7, FitsPin u c.castSucc := by
  rintro ⟨u,hb,hp⟩
  have radii : ∀ c : Fin 7, distance alpha z (pin L c.castSucc) = 3 := by decide
  have h := local_half 1 u (by simpa using hb) (fun c => by simpa [FitsPin, radii] using hp c)
  omega

private def deletion : Fin 7 → Fin 7 → Nat :=
  ![![0, 0, 0, 0, 0, 0, 13],
    ![0, 0, 1, 0, 1, 1, 14],
    ![0, 1, 0, 0, 1, 1, 14],
    ![1, 0, 0, 0, 1, 1, 14],
    ![0, 1, 1, 0, 0, 1, 14],
    ![0, 1, 1, 0, 1, 0, 14],
    ![0, 1, 1, 1, 0, 0, 14]]

/-- Deleting any named pin admits a bounded value at z even if the purifier is kept.
Together with seven_infeasible this proves uniqueness and minimality among the eight local balls. -/
theorem each_deletion_feasible (missing : Fin 7) :
    ∃ u : Fin 7 → Nat, (∀ j, u j ≤ beta j) ∧ ∀ c, c ≠ missing.castSucc → FitsPin u c := by
  have checked : ∀ m : Fin 7, (∀ j, deletion m j ≤ beta j) ∧
      ∀ c, c ≠ m.castSucc → FitsPin (deletion m) c := by unfold FitsPin; decide
  exact ⟨_, checked missing⟩

end Emergence.B7
