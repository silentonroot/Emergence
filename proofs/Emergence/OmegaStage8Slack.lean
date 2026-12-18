module
public import Emergence.OmegaBalanceBridge
public import Emergence.DirectFarkasCompleteness
@[expose] public section
namespace Emergence.Slack
open OmegaBalanceBridge DirectFarkasCompleteness
variable {G I : Type*} [AddCommGroup G]
def feasible (s : I → G →+ ℤ) (x : G) := ∀ i, 0 ≤ s i x
def flat (s : I → G →+ ℤ) (z : G) :=
  ∀ i, (∀ x, feasible s x → s i x = 0) → s i z = 0

theorem add {s : I → G →+ ℤ} {x y : G} (hx : feasible s x) (hy : feasible s y) :
    feasible s (x+y) := fun i => by rw [map_add]; exact add_nonneg (hx i) (hy i)

theorem move (s : I → G →+ ℤ) (z : G) (h : flat s z) (T : Finset I) :
    ∃ x, feasible s x ∧ ∀ i ∈ T, 0 ≤ s i (x+z) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,fun i => (map_zero (s i)).ge,fun i hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert j T _ ih =>
    obtain ⟨x,hx,ok⟩ := ih
    by_cases hj : 0 ≤ s j (x+z)
    · exact ⟨x,hx,fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e.symm ▸ hj) (ok i)⟩
    have ht : ¬ ∀ y, feasible s y → s j y = 0 := by
      intro e
      rw [map_add,e x hx,h j e,zero_add] at hj
      exact hj le_rfl
    obtain ⟨y,hy⟩ := not_forall.mp ht
    obtain ⟨fy,ny⟩ := Classical.not_imp.mp hy
    let n := (-(s j (x+z))).toNat
    have fy' : feasible s (n • y) := by
      intro i
      rw [map_nsmul,nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg n) (fy i)
    refine ⟨n • y + x,add fy' hx,fun i hi => ?_⟩
    rw [add_assoc,map_add]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · have one : 1 ≤ s i y := lt_of_le_of_ne (fy i) (Ne.symm ny)
      rw [map_nsmul,nsmul_eq_mul]
      have a := le_mul_of_one_le_right (Nat.cast_nonneg n : (0 : ℤ) ≤ n) one
      have t : -(s i (x+z)) ≤ (n : ℤ) := by unfold n; omega
      exact (neg_le_iff_add_nonneg).mp (t.trans a)
    · exact add_nonneg (fy' i) (ok i hi)

theorem difference [Fintype I] (s : I → G →+ ℤ) (z : G) :
    flat s z ↔ ∃ x, feasible s x ∧ feasible s (x+z) := by
  constructor
  · intro h
    obtain ⟨x,hx,t⟩ := move s z h Finset.univ
    exact ⟨x,hx,fun i => t i (Finset.mem_univ i)⟩
  · rintro ⟨x,hx,hz⟩ i e
    have u := e _ hz
    rwa [map_add,e _ hx,zero_add] at u

def levels (s : I → G →+ ℤ) (h : G →+ ℤ) : AddSubmonoid ℕ where
  carrier := {n | ∃ x, feasible s x ∧ h x = n}
  zero_mem' := ⟨0,fun i => (map_zero (s i)).ge,by rw [map_zero,Nat.cast_zero]⟩
  add_mem' := by
    rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,add hx hy,by rw [map_add,ex,ey,Nat.cast_add]⟩

theorem kernel [Fintype I] (s : I → G →+ ℤ) (h : G →+ ℤ)
    (nn : ∀ x, feasible s x → 0 ≤ h x) (n : ℕ) :
    n ∈ subtractiveClosure (levels s h) ↔ ∃ z, flat s z ∧ h z = n := by
  constructor
  · rintro ⟨m,⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    refine ⟨y-x,(difference _ _).mpr ⟨x,hx,by rwa [add_sub_cancel]⟩,?_⟩
    rw [map_sub,ey,ex,Nat.cast_add,add_sub_cancel_left]
  · rintro ⟨z,hz,ez⟩
    obtain ⟨x,hx,hy⟩ := (difference _ _).mp hz
    exact ⟨(h x).toNat,⟨x,hx,(Int.toNat_of_nonneg (nn _ hx)).symm⟩,
      ⟨x+z,hy,by rw [map_add,ez,Nat.cast_add,Int.toNat_of_nonneg (nn _ hx)]⟩⟩

theorem conductor (S : AddSubmonoid ℕ) (pos : ∃ k ∈ S, 0 < k) :
    ∃ d N : ℕ, 0 < d ∧ (∀ n, n ∈ subtractiveClosure S ↔ d ∣ n) ∧
      ∀ n ≥ N, n ∈ S ↔ d ∣ n := by
  have hc := (natSubmonoid_subtractive_iff _).mp (subtractiveClosure_isSubtractive S)
  obtain ⟨k,hk,hpos⟩ := pos
  rcases hc with trivial|⟨d,hd,he⟩
  · exact (hpos.ne' (trivial k (le_subtractiveClosure S hk))).elim
  obtain ⟨a,ha,hb⟩ := (he d).mpr (dvd_refl _)
  by_cases h0 : a = 0
  · rw [h0,zero_add] at hb
    refine ⟨d,0,hd,he,fun n _ => ⟨fun h => (he n).mp (le_subtractiveClosure S h),?_⟩⟩
    rintro ⟨m,rfl⟩
    rw [mul_comm,← smul_eq_mul]
    exact S.nsmul_mem hb _
  have da := (he a).mp (le_subtractiveClosure S ha)
  have gcd : Nat.gcd a (a+d) = d := by
    rw [Nat.gcd_self_add_right,Nat.gcd_eq_right da]
  let t := (a / d) * ((a+d) / d)
  refine ⟨d,t*d,hd,he,fun n hn => ⟨fun h => (he n).mp (le_subtractiveClosure S h),?_⟩⟩
  rintro ⟨m,rfl⟩
  rw [mul_comm d] at hn ⊢
  have e := add_closed_cofinite_of_pair (S := S) (fun _ h _ g => S.add_mem h g)
    ha hb (Nat.pos_of_ne_zero h0) (Nat.add_pos_right a hd)
  rw [gcd] at e
  exact e m (Nat.le_of_mul_le_mul_right hn hd)

theorem tail [Fintype I] (s : I → G →+ ℤ) (h : G →+ ℤ)
    (nn : ∀ x, feasible s x → 0 ≤ h x) (pos : ∃ k ∈ levels s h, 0 < k) :
    ∃ d N : ℕ, 0 < d ∧ (∀ n : ℕ, (∃ z, flat s z ∧ h z = n) ↔ d ∣ n) ∧
      ∀ n ≥ N, n ∈ levels s h ↔ d ∣ n := by
  obtain ⟨d,N,hd,e,t⟩ := conductor _ pos
  exact ⟨d,N,hd,fun n => (kernel s h nn n).symm.trans (e n),t⟩

def fan (i : ℤ) : (ℤ × ℤ) →+ ℤ where
  toFun p := p.1 + i*p.2
  map_zero' := by simp
  map_add' := by intro x y; simp only [Prod.fst_add,Prod.snd_add,mul_add]; abel

theorem infinite_failure : flat fan (0,1) ∧ ¬ ∃ x, feasible fan x ∧ feasible fan (x+(0,1)) := by
  have unit : feasible fan (1,0) := by intro i; simp [fan]
  constructor
  · intro i hi
    have e := hi _ unit
    simp [fan] at e
  · rintro ⟨⟨a,b⟩,h,k⟩
    let n := 2*a+1
    have t := add_nonneg (h n) (k (-n))
    change 0 ≤ a+n*b + (a+0 + -n*(b+1)) at t
    rw [mul_add,neg_mul, mul_one,add_zero] at t
    unfold n at t
    omega
end Emergence.Slack
