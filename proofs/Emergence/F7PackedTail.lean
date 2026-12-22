module
public import Emergence.F7Equivariant
import Mathlib.Tactic.FinCases

/-! Exact consequences of the three proposed scales. No external table is assumed
to be valid except through the explicit certificate arguments. -/
@[expose] public section
namespace Emergence.F7Packed
open Counts F7

abbrev FullAt (k : ℕ) := Cert L R alpha beta Full k
def oddHeight : ℕ := 24702016539880407531
def evenHeight : ℕ := 1216788165109134
def threshold : ℕ := 24703233328045516662

theorem threshold_eq : threshold = oddHeight + evenHeight - 3 := rfl

/-- The successor of the proposed odd height is a specified multiple of four. -/
theorem common_divisor (u : FullAt 4) (v : FullAt oddHeight) (d : ℕ)
    (hd : ∀ k : ℕ, 0 < k → Nonempty (FullAt k) → d ∣ k) : d = 1 := by
  have four := hd 4 (by decide) ⟨u⟩
  have odd := hd oddHeight (by decide) ⟨v⟩
  have next : d ∣ oddHeight + 1 :=
    dvd_trans four (show 4 ∣ oddHeight + 1 from ⟨6175504134970101883, rfl⟩)
  exact Nat.eq_one_of_dvd_one (show d ∣ 1 from Nat.dvd_sub next odd)

/-- Explicit witnesses for every residue in the first complete window. -/
theorem window (u : FullAt 4) (v : FullAt oddHeight) (e : FullAt evenHeight)
    (r : Fin 4) : Nonempty (FullAt (threshold + r.val)) := by
  fin_cases r
  · exact ⟨e.add (u.scale 6175504134970101882)⟩
  · exact ⟨v.add (u.scale 304197041277283)⟩
  · exact ⟨u.scale 6175808332011379166⟩
  · exact ⟨v.add e⟩

theorem tail (u : FullAt 4) (v : FullAt oddHeight) (e : FullAt evenHeight)
    (n : ℕ) (hn : threshold ≤ n) : Nonempty (FullAt n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨w⟩ := window u v e ⟨t % 4, Nat.mod_lt _ (by decide)⟩
  have eq : threshold + t = (threshold + t % 4) + t / 4 * 4 := by
    rw [Nat.add_assoc, Nat.mul_comm (t / 4), Nat.mod_add_div]
  rw [eq]
  exact ⟨w.add (u.scale (t / 4))⟩

/-! The same consequences for two smaller scales. The maps are hypotheses here. -/

def oddHeightCompact : ℕ := 1376118149403459
def evenHeightCompact : ℕ := 785455564734
def thresholdCompact : ℕ := 1376903604968190

theorem thresholdCompact_eq : thresholdCompact = oddHeightCompact + evenHeightCompact - 3 := rfl

theorem common_divisor_compact (u : FullAt 4) (v : FullAt oddHeightCompact) (d : ℕ)
    (hd : ∀ k : ℕ, 0 < k → Nonempty (FullAt k) → d ∣ k) : d = 1 := by
  have four := hd 4 (by decide) ⟨u⟩
  have odd := hd oddHeightCompact (by decide) ⟨v⟩
  have next : d ∣ oddHeightCompact + 1 :=
    dvd_trans four (show 4 ∣ oddHeightCompact + 1 from ⟨344029537350865, rfl⟩)
  exact Nat.eq_one_of_dvd_one (show d ∣ 1 from Nat.dvd_sub next odd)

theorem window_compact (u : FullAt 4) (v : FullAt oddHeightCompact) (e : FullAt evenHeightCompact)
    (r : Fin 4) : Nonempty (FullAt (thresholdCompact + r.val)) := by
  fin_cases r
  · exact ⟨e.add (u.scale 344029537350864)⟩
  · exact ⟨v.add (u.scale 196363891183)⟩
  · exact ⟨u.scale 344225901242048⟩
  · exact ⟨v.add e⟩

theorem tail_compact (u : FullAt 4) (v : FullAt oddHeightCompact) (e : FullAt evenHeightCompact)
    (n : ℕ) (hn : thresholdCompact ≤ n) : Nonempty (FullAt n) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨w⟩ := window_compact u v e ⟨t % 4, Nat.mod_lt _ (by decide)⟩
  have eq : thresholdCompact + t = (thresholdCompact + t % 4) + t / 4 * 4 := by
    rw [Nat.add_assoc, Nat.mul_comm (t / 4), Nat.mod_add_div]
  rw [eq]
  exact ⟨w.add (u.scale (t / 4))⟩

end Emergence.F7Packed
