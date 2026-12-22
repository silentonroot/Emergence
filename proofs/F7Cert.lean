module
public import Emergence.MonotoneRounding
public import F7Cert.Scale4
public import F7Cert.Scale894
public import F7Cert.Scale966117

/-! Full-cube contraction maps for the seven-party inequality F7, without hypotheses.

`FullAt k` is the type of integer contraction maps for F7 at scale `k` on the whole cube
`{0,1}^20`. The three imported modules are generated from the data in `f7-certificates/maps/`.
Run `f7-certificates/verify.sh` to generate, build and audit them. -/

@[expose] public section
namespace F7Cert
open Emergence.F7Packed Emergence.MonotoneRounding

theorem scale_4 : Nonempty (FullAt 4) := ⟨Scale4.cert⟩
theorem scale_894 : Nonempty (FullAt 894) := ⟨Scale894.cert⟩
theorem scale_966117 : Nonempty (FullAt 966117) := ⟨Scale966117.cert⟩

/-- Every integer scale from 967,008 on has a full-cube contraction map. -/
theorem all_scales_from_967008 (n : Nat) (hn : 967008 ≤ n) : Nonempty (FullAt n) :=
  f7_submillion_conductor Scale4.cert Scale894.cert Scale966117.cert n hn

/-- The scales with a full-cube contraction map have no common divisor above 1. -/
theorem common_divisor_eq_one (d : Nat) (hd : ∀ n, Nonempty (FullAt n) → d ∣ n) : d = 1 := by
  have h := hd 967009 (all_scales_from_967008 967009 (by decide))
  rw [show 967009 = 967008 + 1 from rfl,
    Nat.dvd_add_right (hd 967008 (all_scales_from_967008 967008 le_rfl))] at h
  exact Nat.dvd_one.mp h

end F7Cert
