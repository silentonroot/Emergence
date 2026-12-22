module
public import Emergence.Phase50CoupledRigidity
public import Emergence.F7PackedTail
import Mathlib.Tactic.FinCases

/-! Full-cube arithmetic. The explicit data arguments are instantiated separately
from the large generated proof modules. Zero is included in the spectrum. -/
@[expose] public section
namespace Emergence.F7Spectrum
open Counts F7 F7Packed Phase49Backlog Phase50CoupledRigidity

abbrev F (n : ℕ) := Nonempty (FullAt n)
def C2 (k : ℕ) := ∃ A : FullAt k, A.Equivariant rotT rhoTau
def C3 (k : ℕ) := ∃ B : FullAt k, B.Equivariant rot rho
def S3 (k : ℕ) := ∃ W : FullAt k, W.Equivariant rot rho ∧ W.Equivariant rotT rhoTau
def Period (P : ℕ → Prop) (m : ℕ) :=
  (∀ k, P k → m ∣ k) ∧ ∀ d : ℕ, (∀ k, P k → d ∣ k) → d ∣ m

private theorem transfer (u : FullAt 4) (v : FullAt oddHeightCompact)
    (P : ℕ → Prop) (m : ℕ) (lo : ∀ k, P k → m ∣ k)
    (up : ∀ k, FullAt k → P (m * k)) : Period P m := by
  refine ⟨lo, fun d hd => ?_⟩
  have left := hd _ (up _ u)
  have right := hd _ (up _ v)
  have nxt : d ∣ m * (oddHeightCompact + 1) :=
    dvd_trans left ⟨344029537350865, by rw [Nat.mul_assoc]; rfl⟩
  rw [Nat.mul_add, Nat.mul_one] at nxt
  exact (Nat.dvd_add_right right).mp nxt

private theorem lifts :
    (∀ k, FullAt k → C2 (2*k)) ∧ (∀ k, FullAt k → C3 (3*k)) ∧
    (∀ k, FullAt k → S3 (6*k)) := by
  have r : ∀ x, Full x → Full (rot x) := fun _ _ => trivial
  have t : ∀ x, Full x → Full (rotT x) := fun _ _ => trivial
  refine ⟨?_,?_,?_⟩
  · intro k a
    rw [two_mul]
    exact ⟨_, c2AverageCert_equivariant t a⟩
  · intro k a
    rw [show 3*k = k+k+k by rw [show 3 = 2 + 1 from rfl, add_mul, two_mul, one_mul]]
    exact ⟨_, c3CosetSumCert_equivariant_rot r a⟩
  · intro k a
    rw [show 6*k = (k+k)+(k+k)+(k+k) by
      rw [show 6 = 2+2+2 from rfl, add_mul, add_mul, two_mul]]
    exact ⟨_, f7_full_orbit_sum_s3_equivariant r t a⟩

theorem periods (u : FullAt 4) (v : FullAt oddHeightCompact) :
    Period C2 2 ∧ Period C3 3 ∧ Period S3 6 := by
  have r : ∀ x, Full x → Full (rot x) := fun _ _ => trivial
  obtain ⟨a2,a3,a6⟩ := lifts
  refine ⟨transfer u v C2 2 ?_ a2, transfer u v C3 3 ?_ a3, transfer u v S3 6 ?_ a6⟩
  · rintro k ⟨a, ha⟩
    exact f7_two_dvd_of_z2_equivariant r a trivial trivial trivial trivial ha
  · rintro k ⟨a, ha⟩
    exact three_dvd_of_equivariant a trivial ha
  · rintro k ⟨a, hr, ht⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 2 3 by decide)
      (f7_two_dvd_of_z2_equivariant r a trivial trivial trivial trivial ht)
      (three_dvd_of_equivariant a trivial hr)

def Coupled := ∃ (A : FullAt 2) (B : FullAt 3),
  A.Equivariant rotT rhoTau ∧ B.Equivariant rot rho ∧ ∀ x j,
    (c3CosetSumCert (fun _ _ => trivial) A).value x j =
    (c2AverageCert (fun _ _ => trivial) B).value x j

theorem coupled_of_one (h : F 1) : Coupled := by
  obtain ⟨c⟩ := h
  have r : ∀ x, Full x → Full (rot x) := fun _ _ => trivial
  have t : ∀ x, Full x → Full (rotT x) := fun _ _ => trivial
  exact ⟨_, _, c2AverageCert_equivariant t c, c3CosetSumCert_equivariant_rot r c,
    f7_coupled_orbit_sum_compat r t c⟩

theorem no_one (h : ¬Coupled) : ¬ F 1 := fun f => h (coupled_of_one f)

private theorem extend_window {k b : ℕ} (step : FullAt k) (pos : 0 < k)
    (base : ∀ i : Fin k, F (b + i.val)) (n : ℕ) (hn : b ≤ n) : F n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨w⟩ := base ⟨d % k, Nat.mod_lt _ pos⟩
  rw [show b + d = b + d % k + d / k * k by
    rw [Nat.add_assoc, Nat.mul_comm (d / k), Nat.mod_add_div]]
  exact ⟨w.add (step.scale (d / k))⟩

theorem from_two (a : FullAt 2) (b : FullAt 3) (n : ℕ) (hn : 2 ≤ n) : F n := by
  refine extend_window a (by decide) ?_ n hn
  intro i
  fin_cases i
  · exact ⟨a⟩
  · exact ⟨b⟩

theorem tail_of_coupled (h : Coupled) (n : ℕ) (hn : 2 ≤ n) : F n := by
  obtain ⟨a,b,_⟩ := h
  exact from_two a b n hn

theorem from_six (b : FullAt 3) (u : FullAt 4) (n : ℕ) (hn : 6 ≤ n) : F n := by
  refine extend_window b (by decide) ?_ n hn
  intro i
  fin_cases i
  · exact ⟨b.add b⟩
  · exact ⟨b.add u⟩
  · exact ⟨u.add u⟩

theorem from_three (b : FullAt 3) (u : FullAt 4) (w : FullAt 5)
    (n : ℕ) (hn : 3 ≤ n) : F n := by
  refine extend_window b (by decide) ?_ n hn
  intro i
  fin_cases i
  · exact ⟨b⟩
  · exact ⟨u⟩
  · exact ⟨w⟩

structure Apery where
  a : Fin 4 → ℕ
  valid : ∀ r, F (a r)
  residue : ∀ r, a r % 4 = r.val
  least : ∀ r n, F n → n % 4 = r.val → a r ≤ n

noncomputable def apery (u : FullAt 4) (v : FullAt oddHeightCompact)
    (e : FullAt evenHeightCompact) : Apery := by
  classical
  have ex : ∀ r : Fin 4, ∃ n, F n ∧ n % 4 = r.val := by
    intro r
    fin_cases r
    · exact ⟨0, ⟨u.scale 0⟩, rfl⟩
    · exact ⟨_, ⟨v.add e⟩, rfl⟩
    · exact ⟨_, ⟨e⟩, rfl⟩
    · exact ⟨_, ⟨v⟩, rfl⟩
  exact ⟨fun r => Nat.find (ex r), fun r => (Nat.find_spec (ex r)).1,
    fun r => (Nat.find_spec (ex r)).2,
    fun r _ hn hr => Nat.find_min' (ex r) ⟨hn,hr⟩⟩

def res (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

theorem bounds (A : Apery) (u : FullAt 4) (v : FullAt oddHeightCompact)
    (e : FullAt evenHeightCompact) :
    A.a 0 = 0 ∧ A.a 1 ≤ oddHeightCompact + evenHeightCompact ∧
    A.a 2 ≤ evenHeightCompact ∧ A.a 3 ≤ oddHeightCompact :=
  ⟨Nat.eq_zero_of_le_zero (A.least 0 0 ⟨u.scale 0⟩ rfl),
    A.least 1 _ ⟨v.add e⟩ rfl, A.least 2 _ ⟨e⟩ rfl, A.least 3 _ ⟨v⟩ rfl⟩

theorem progression (A : Apery) (u : FullAt 4) (n : ℕ) :
    F n ↔ ∃ t : ℕ, n = A.a (res n) + t * 4 := by
  constructor
  · intro hn
    have le := A.least (res n) n hn rfl
    have eq : A.a (res n) % 4 = n % 4 := A.residue _
    exact ⟨n / 4 - A.a (res n) / 4, by omega⟩
  · rintro ⟨t,ht⟩
    obtain ⟨c⟩ := A.valid (res n)
    exact (congrArg F ht).mpr ⟨c.add (u.scale t)⟩

theorem membership (A : Apery) (u : FullAt 4) (n : ℕ) : F n ↔ A.a (res n) ≤ n := by
  refine ⟨fun hn => A.least (res n) n hn rfl, fun le => ?_⟩
  have eq : A.a (res n) % 4 = n % 4 := A.residue _
  exact (progression A u n).mpr ⟨n / 4 - A.a (res n) / 4, by omega⟩

def conductor (A : Apery) := max (A.a 1) (max (A.a 2) (A.a 3)) - 3

theorem conductor_iff (A : Apery) (u : FullAt 4) (c : ℕ) :
    (∀ n, c ≤ n → F n) ↔ conductor A ≤ c := by
  unfold conductor
  rw [Nat.sub_le_iff_le_add, max_le_iff, max_le_iff]
  constructor
  · intro h
    have aux (r : Fin 4) : A.a r ≤ c + 3 := by
      by_contra! bad
      have hr := A.residue r
      have gap := A.least r (A.a r - 4) (h _ (by omega)) (by omega)
      omega
    exact ⟨aux 1,aux 2,aux 3⟩
  · rintro ⟨h1,h2,h3⟩ n hn
    have aux (r : Fin 4) : A.a r ≤ c + 3 := by
      fin_cases r
      · exact (A.least 0 0 ⟨u.scale 0⟩ rfl).trans (Nat.zero_le _)
      · exact h1
      · exact h2
      · exact h3
    have l := aux (res n)
    have hr : A.a (res n) % 4 = n % 4 := A.residue _
    exact (membership A u n).mpr (by omega)

def minimum (A : Apery) := min 4 (min (A.a 1) (min (A.a 2) (A.a 3)))

theorem minimum_spec (A : Apery) (u : FullAt 4) :
    0 < minimum A ∧ F (minimum A) ∧ ∀ k, 0 < k → F k → minimum A ≤ k := by
  have h1 : A.a 1 % 4 = 1 := A.residue 1
  have h2 : A.a 2 % 4 = 2 := A.residue 2
  have h3 : A.a 3 % 4 = 3 := A.residue 3
  have combine {x y : ℕ} (hx : F x) (hy : F y) : F (min x y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h]; exact hx
    · rw [min_eq_right h]; exact hy
  unfold minimum
  refine ⟨by omega, combine ⟨u⟩ (combine (A.valid 1) (combine (A.valid 2) (A.valid 3))), ?_⟩
  intro k hk hf
  by_cases big : 4 ≤ k
  · exact le_trans (min_le_left _ _) big
  have aux := A.least
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (aux 1 _ hf rfl))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_left _ _) (aux 2 _ hf rfl)))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (aux 3 _ hf rfl)))

def Eventual (P : ℕ → Prop) (m : ℕ) :=
  ∀ n, m * thresholdCompact ≤ n → (P n ↔ m ∣ n)

theorem eventual_subgroups (u : FullAt 4) (v : FullAt oddHeightCompact)
    (e : FullAt evenHeightCompact) : Eventual C2 2 ∧ Eventual C3 3 ∧ Eventual S3 6 := by
  have aux {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (p : Period P m)
      (lift : ∀ k, FullAt k → P (m*k)) : Eventual P m := by
    intro n hn
    refine ⟨p.1 n, ?_⟩
    rintro ⟨k, rfl⟩
    obtain ⟨c⟩ := tail_compact u v e k (Nat.le_of_mul_le_mul_left hn hm)
    exact lift k c
  obtain ⟨p,q,s⟩ := periods u v
  obtain ⟨a2,a3,a6⟩ := lifts
  exact ⟨aux (by decide) p a2,aux (by decide) q a3,aux (by decide) s a6⟩

end Emergence.F7Spectrum
