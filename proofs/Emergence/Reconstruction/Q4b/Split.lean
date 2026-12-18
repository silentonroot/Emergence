module

public import Emergence.Reconstruction.Q4b.Checker

/-! # Q4b: checking a search tree in separately checked pieces

A single `decide +kernel` run of `checkNode` over a whole tree of about 1,600 nodes needs about
20 GB of memory (ray 8, measured November 27, 2026, `logs/jobs.tsv`). This file lets a tree be
checked in pieces:

* each listed subtree `(id, F)` in `done` is checked by its own theorem
  `checkNode k S nodes pts fuel id F = true`, a separate kernel run;
* `checkTop` checks the branch nodes above those subtrees and treats every node listed in `done`
  as already checked.

`checkTop_sound` gives the same conclusion as `checkNode_sound`, so `unique_of_top` and
`infeasible_of_top` state exactly the results of `unique_of_check` and `infeasible_of_check`.
Nothing about the certificate format changes. -/

@[expose] public section

namespace Emergence.Reconstruction.Q4b

/-- Check the branch nodes above the subtrees listed in `done`. A node `(id, F)` in `done` is
accepted here; the hypothesis of `checkTop_sound` requires it to be checked separately. Any
other non-branch node is checked by `checkNode` itself. -/
def checkTop (k : ℕ) (S : List ℕ) (nodes : List Node) (pts : List (List ℤ × ℕ))
    (done : List (ℕ × List (ℕ × ℕ))) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | fuel + 1, id, F =>
    if (id, F) ∈ done then true else
    match nodes.getD id default with
    | .branch i kids =>
      decide (i < 31) && (List.range (2 ^ k)).all (fun B => kids.any (·.1 == B)) &&
        kids.all fun c => checkTop k S nodes pts done fuel c.2 ((i, c.1) :: F)
    | _ => checkNode k S nodes pts (fuel + 1) id F

/-- Soundness of the split check: if the top part checks and every listed subtree checks, every
realization satisfying `F` agrees with a listed point on every edge. -/
theorem checkTop_sound {k : ℕ} {S : List ℕ} {nodes : List Node} {pts : List (List ℤ × ℕ)}
    {done : List (ℕ × List (ℕ × ℕ))} (hnd : (pairs k).Nodup)
    (hdone : ∀ e ∈ done, ∃ f, checkNode k S nodes pts f e.1 e.2 = true) :
    ∀ fuel id F, checkTop k S nodes pts done fuel id F = true → ∀ w, Realizes k S w →
      SatEq k S F w → ∃ j < pts.length, ∀ p ∈ pairs k, w p.1 p.2 = ptw k (pts.getD j ([], 1)) p.1 p.2
  | 0, _, _, h, _, _, _ => by simp [checkTop] at h
  | fuel + 1, id, F, h, w, hw, hF => by
    unfold checkTop at h
    by_cases hm : (id, F) ∈ done
    · obtain ⟨f, hf⟩ := hdone _ hm
      exact checkNode_sound hnd f id F hf w hw hF
    simp only [hm, ↓reduceIte] at h
    split at h
    · rename_i i kids _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_range, beq_iff_eq] at h
      obtain ⟨⟨hi, hcov⟩, hkids⟩ := h
      obtain ⟨B, hB, hcut⟩ := (hw.2 i hi).2
      obtain ⟨c, hc, hcB⟩ := hcov B hB
      refine checkTop_sound hnd hdone fuel c.2 ((i, c.1) :: F) (hkids c hc) w hw ?_
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · simpa [hcB] using hcut
      · exact hF q hq
    · exact checkNode_sound hnd (fuel + 1) id F h w hw hF

/-- **Uniqueness from a tree checked in pieces.** Same conclusion as `unique_of_check`. -/
theorem unique_of_top {k : ℕ} {S : List ℕ} {nodes : List Node} {pts : List (List ℤ × ℕ)}
    {done : List (ℕ × List (ℕ × ℕ))} {x : List ℤ × ℕ} {fuel : ℕ} (hnd : (pairs k).Nodup)
    (htop : checkTop k S nodes pts done fuel 0 [] = true)
    (hdone : ∀ e ∈ done, ∃ f, checkNode k S nodes pts f e.1 e.2 = true)
    (hx : realizesOk k S x = true)
    (hrel : ∀ j < pts.length, ∃ π : Equiv.Perm (Fin k), relabelOk k π (pts.getD j ([], 1)) x = true) :
    Realizes k S (ptw k x) ∧
      ∀ w, Realizes k S w → ∃ π : Equiv.Perm (Fin k),
        ∀ p ∈ pairs k, w p.1 p.2 = ptw k x (liftV π p.1) (liftV π p.2) := by
  refine ⟨realizesOk_sound hx, fun w hw => ?_⟩
  obtain ⟨j, hj, hpt⟩ :=
    checkTop_sound hnd hdone fuel 0 [] htop w hw (fun q hq => by simp at hq)
  obtain ⟨π, hπ⟩ := hrel j hj
  exact ⟨π, fun p hp => (hpt p hp).trans (relabelOk_sound hπ p hp)⟩

/-- **Infeasibility from a tree checked in pieces.** Same conclusion as `infeasible_of_check`. -/
theorem infeasible_of_top {k : ℕ} {S : List ℕ} {nodes : List Node}
    {done : List (ℕ × List (ℕ × ℕ))} {fuel : ℕ} (hnd : (pairs k).Nodup)
    (htop : checkTop k S nodes [] done fuel 0 [] = true)
    (hdone : ∀ e ∈ done, ∃ f, checkNode k S nodes [] f e.1 e.2 = true) :
    ∀ w, ¬ Realizes k S w := by
  intro w hw
  obtain ⟨j, hj, -⟩ :=
    checkTop_sound hnd hdone fuel 0 [] htop w hw (fun q hq => by simp at hq)
  simp at hj

end Emergence.Reconstruction.Q4b
