module
public import Emergence.F7Spectrum
public import F7Cert.Scale1

/-! A full-cube contraction map for the seven-party inequality F7 with its printed coefficients.

`FullAt k` is the type of integer contraction maps for F7 at scale `k` on the whole cube `{0,1}^20`.
The module `F7Cert.Scale1` is generated from `f7-certificates/maps/scale1.xz`. Run
`f7-certificates/verify.sh` to generate, build and audit it. -/

@[expose] public section
namespace F7Cert
open Emergence.Counts Emergence.Weighted Emergence.F7 Emergence.F7Packed Emergence.Phase49Backlog
  Emergence.Phase50CoupledRigidity Emergence.F7Spectrum

/-- F7 has a full-cube contraction map at scale one. -/
theorem scale_1 : Nonempty (FullAt 1) := ⟨Scale1.cert⟩

/-- Hence at every scale. -/
theorem every_scale (n : Nat) : Nonempty (FullAt n) := by
  obtain ⟨c⟩ := scale_1
  simpa only [Nat.mul_one] using (⟨c.scale n⟩ : Nonempty (FullAt (n * 1)))

/-- The least positive scale with a full-cube map is one. -/
theorem least_positive_scale : IsLeast {k : Nat | 0 < k ∧ Nonempty (FullAt k)} 1 :=
  ⟨⟨Nat.one_pos, scale_1⟩, fun _ h => h.1⟩

/-- The same map restricts to every domain that contains the eight pins, in particular to the realizable words. -/
theorem scale_1_on (D : X → Prop) (hD : ∀ c, D (pin L c)) : Nonempty (Cert L R alpha beta D 1) := by
  obtain ⟨c⟩ := scale_1
  exact ⟨⟨c.value, hD, fun x _ => c.bound x trivial, c.boundary, fun x _ y _ => c.contracts x trivial y trivial⟩⟩

/-- Maps with a symmetry of order two, of order three, or with both exist exactly at the multiples of two, three and six. -/
theorem equivariant_spectra (k : Nat) : (C2 k ↔ 2 ∣ k) ∧ (C3 k ↔ 3 ∣ k) ∧ (S3 k ↔ 6 ∣ k) := by
  have r : ∀ x, Full x → Full (rot x) := fun _ _ => trivial
  have t : ∀ x, Full x → Full (rotT x) := fun _ _ => trivial
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha⟩
    exact f7_two_dvd_of_z2_equivariant r a trivial trivial trivial trivial ha
  · rintro ⟨m, rfl⟩
    obtain ⟨a⟩ := every_scale m
    rw [two_mul]
    exact ⟨_, c2AverageCert_equivariant t a⟩
  · rintro ⟨a, ha⟩
    exact three_dvd_of_equivariant a trivial ha
  · rintro ⟨m, rfl⟩
    obtain ⟨a⟩ := every_scale m
    rw [show 3 * m = m + m + m by rw [show 3 = 2 + 1 from rfl, add_mul, two_mul, one_mul]]
    exact ⟨_, c3CosetSumCert_equivariant_rot r a⟩
  · rintro ⟨a, hr, ht⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2 3 by decide)
      (f7_two_dvd_of_z2_equivariant r a trivial trivial trivial trivial ht)
      (three_dvd_of_equivariant a trivial hr)
  · rintro ⟨m, rfl⟩
    obtain ⟨a⟩ := every_scale m
    rw [show 6 * m = (m + m) + (m + m) + (m + m) by
      rw [show 6 = 2 + 2 + 2 from rfl, add_mul, add_mul, two_mul]]
    exact ⟨_, f7_full_orbit_sum_s3_equivariant r t a⟩

end F7Cert
