module
public import Emergence.NativeMinor
import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace Emergence.Active
open Slack OmegaBalanceBridge
variable {G I : Type} [AddCommGroup G] (s : I → G →+ ℤ)
def dir (u z : G) := ∀ i, s i u = 0 → 0 ≤ s i z

theorem shift (u z : G) (n : ℕ) :
    feasible s (n • u + z) ↔ dir s u z ∧ ∀ i, s i u ≠ 0 → -s i z ≤ (n:ℤ) * s i u := by
  constructor
  · intro h
    have p (i) := h i
    simp only [map_add,map_nsmul,nsmul_eq_mul] at p
    exact ⟨fun i hi => by simpa [hi] using p i,fun i _ => neg_le_iff_add_nonneg.mpr (p i)⟩
  · rintro ⟨d,h⟩ i
    rw [map_add,map_nsmul,nsmul_eq_mul]
    by_cases e : s i u = 0
    · simpa [e] using d i e
    · exact neg_le_iff_add_nonneg.mp (h i e)

theorem times (u) (hu : feasible s u) (n : ℕ) : feasible s (n • u) := by
  intro i
  rw [map_nsmul,nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) (hu i)

theorem retreat (u v : G) (hv : feasible s v) (n : ℕ) : dir s u (v-n • u) := by
  intro i hi
  simpa [map_sub,map_nsmul,hi] using hv i

variable [Fintype I]
theorem repair (u : G) (hu : feasible s u) (z : G) :
    dir s u z ↔ ∃ n : ℕ, feasible s (n • u + z) := by
  constructor
  · intro hd
    let n := Finset.univ.sup fun i => (s i z).natAbs
    refine ⟨n,(shift _ _ _ _).mpr ⟨hd,?_⟩⟩
    intro i hi
    have k : (s i z).natAbs ≤ n := Finset.le_sup (f := fun i => (s i z).natAbs) (Finset.mem_univ i)
    have p : (1:ℤ) ≤ s i u := (hu i).lt_of_ne (Ne.symm hi)
    calc
      _ ≤ |s i z| := neg_le_abs _
      _ ≤ (n:ℤ) := by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr k
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left p (Int.natCast_nonneg n)
  · rintro ⟨n,h⟩
    exact ((shift _ _ _ _).mp h).1

theorem differences (u) (hu : feasible s u) (z) :
    (∃ x, dir s u x ∧ dir s u (x+z)) ↔ flat s z := by
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨m,hm⟩ := (repair _ _ hu _).mp hx
    obtain ⟨n,hn⟩ := (repair _ _ hu _).mp hy
    refine (difference s z).mpr ⟨n • u + (m • u + x),Slack.add (times _ _ hu n) hm,?_⟩
    rw [add_assoc,add_assoc,add_left_comm]
    exact Slack.add (times _ _ hu m) hn
  · intro hz
    obtain ⟨x,hx,hy⟩ := (difference s z).mp hz
    exact ⟨x,fun i _ => hx i,fun i _ => hy i⟩

theorem exact_set (u) (hu : feasible s u) :
    (∀ z, dir s u z ↔ flat s z) ↔
      ∀ i, s i u = 0 → ∀ x, feasible s x → s i x = 0 := by
  constructor
  · intro e i hi x hx
    have f := (difference s (-x)).mpr ⟨x,hx,by rw [add_neg_cancel]; exact fun j => (map_zero _).ge⟩
    have k := (e _).mpr f i hi
    rw [map_neg,neg_nonneg] at k
    exact le_antisymm k (hx i)
  · intro h z
    constructor
    · intro d
      exact (differences _ _ hu _).mp ⟨0,fun i _ => (map_zero _).ge,by rwa [zero_add]⟩
    · exact fun f i hi => (f i (h i hi)).ge

theorem height (h : G →+ ℤ) (nn : ∀ x, feasible s x → 0 ≤ h x)
    (u) (hu : feasible s u) (hp : 0 < h u) :
    ∃ q : ℕ, 0 < q ∧ (q:ℤ) ∣ h u ∧
      (∀ n : ℕ, (∃ z, flat s z ∧ h z = n) ↔ q ∣ n) ∧
      (∀ r : ℤ, (∃ z, dir s u z ∧ h z = r) ↔ (q:ℤ) ∣ r) := by
  let m := (h u).toNat
  have em : (m:ℤ) = h u := Int.toNat_of_nonneg hp.le
  have mem : m ∈ levels s h := ⟨u,hu,em.symm⟩
  obtain ⟨q,N,hq,e,t⟩ := conductor _ ⟨m,mem,(show 0 < m by exact_mod_cast (show (0:ℤ) < m by rwa [em]))⟩
  have dvd (x) (hx : feasible s x) : (q:ℤ) ∣ h x := by
    have he := Int.toNat_of_nonneg (nn x hx)
    have d := (e (h x).toNat).mp (le_subtractiveClosure _ ⟨x,hx,he.symm⟩)
    exact he ▸ (Int.natCast_dvd_natCast.mpr d)
  refine ⟨q,hq,dvd u hu,fun n => (kernel _ _ nn n).symm.trans (e n),fun r => ?_⟩
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨n,hn⟩ := (repair _ _ hu _).mp hz
    have k := dvd _ hn
    rw [map_add] at k
    exact (dvd_add_right (dvd _ (times _ _ hu n))).mp k
  · intro div
    let n := N + r.natAbs
    let b := h (n • u) + r
    have large : (N:ℤ) ≤ b := by
      have g : (n:ℤ) ≤ h (n • u) := by
        rw [map_nsmul,nsmul_eq_mul]
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ h u from hp) (Int.natCast_nonneg n)
      apply le_trans _ (add_le_add_left g r)
      rw [show n = N+r.natAbs from rfl,Nat.cast_add,Int.natCast_natAbs,add_assoc]
      exact le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp (neg_le_abs r))
    have eb := Int.toNat_of_nonneg ((Int.natCast_nonneg N).trans large)
    have db : (q:ℤ) ∣ b := dvd_add (dvd _ (times _ _ hu n)) div
    rw [← eb] at large db
    obtain ⟨v,hv,ev⟩ := (t _ (Int.ofNat_le.mp large)).mpr (Int.natCast_dvd_natCast.mp db)
    exact ⟨_,retreat s u v hv n,by rw [map_sub,ev,eb]; exact add_sub_cancel_left _ _⟩


end Emergence.Active

namespace Emergence.NativeActive
open NativeTail NativeMinor Weighted Counts Slack
open scoped Classical
variable {I : Type} [Fintype I] {p d : ℕ}
variable (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p)) (a : I → ℕ) (b : Fin d → ℕ)

def criterion (u : Lift I d) (q : ℕ) :=
    0 < q ∧ (q:ℤ) ∣ height u ∧
    (∀ n, formalLevel L R a b (fun _ => True) n ↔ q ∣ n) ∧
    (∀ r : ℤ, (∃ z, Active.dir (sys L R a b) u z ∧ height z = r) ↔ (q:ℤ) ∣ r) ∧
    ∃ N, ∀ n ≥ N, Nonempty (Cert L R a b (fun _ => True) n) ↔ q ∣ n

theorem classify (u : Lift I d) (hu : feasible (sys L R a b) u) (hp : 0 < height u) :
    ∃ q, criterion L R a b u q := by
  obtain ⟨q,hq,dv,e,r⟩ := Active.height _ _ (nn L R a b (fun _ => True)) u hu hp
  have he := Int.toNat_of_nonneg hp.le
  obtain ⟨t,N,_,f,g⟩ := classification L R a b (fun _ => True) (fun _ => trivial)
    ⟨(height u).toNat,by exact_mod_cast (show (0:ℤ) < (height u).toNat by rwa [he]),
    (decode _ _ _ _ _ (fun _ => trivial) _).mp ⟨u,hu,he.symm⟩⟩
  exact ⟨q,hq,dv,e,r,N,fun n hn => (g n hn).trans ((f n).symm.trans (e n))⟩

theorem four (ref : Nonempty (Cert L R a b (fun _ => True) 4)) :
    ∃ u q, feasible (sys L R a b) u ∧ height u = 4 ∧ criterion L R a b u q ∧
      (q = 1 ∨ q = 2 ∨ q = 4) := by
  obtain ⟨u,h,e⟩ := (decode L R a b _ (fun _ => trivial) 4).mpr ref
  obtain ⟨q,k⟩ := classify L R a b u h (by rw [e]; norm_num)
  have dv := k.2.1
  rw [e] at dv
  have hq := Int.natCast_dvd_natCast.mp dv
  have le := Nat.le_of_dvd (by decide : 0 < 4) hq
  refine ⟨u,q,h,e,k,?_⟩
  have fin : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by decide
  exact fin ⟨q,Nat.lt_succ_of_le le⟩ hq

end Emergence.NativeActive
