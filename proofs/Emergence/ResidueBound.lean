module
public import Emergence.OmegaStage8Slack
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
@[expose] public section
namespace Emergence.Residue
open Slack Finset
variable {G I : Type} [AddCommGroup G] (s : I → G →+ ℤ) (h : G →+ ℤ)

def smallFaces (H : ℕ) := ∀ x, feasible s x → 0 < h x →
  ∃ y, feasible s y ∧ 0 < h y ∧ h y ≤ (H:ℤ) ∧ ∀ i, s i x = 0 → s i y = 0

theorem saturated (x z : G) (n : ℕ) (hn : 0 < n) (hx : feasible s x)
    (hy : feasible s (x+n • z)) : feasible s (x+z) := by
  intro i
  have k := hy i
  rw [map_add,map_nsmul,nsmul_eq_mul] at k
  rw [map_add]
  rcases le_total 0 (s i z) with q|q
  · exact add_nonneg (hx i) q
  · exact k.trans (add_le_add le_rfl (by
      simpa using mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ n by exact_mod_cast hn) q))

theorem uniform (w z : G) (hw : feasible s w) (hz : flat s z)
    (hw' : ∀ i, s i w = 0 → ∀ x, feasible s x → s i x = 0)
    (n : ℕ) (hn : ∀ i, -s i z ≤ n) : feasible s (n • w + z) := by
  intro i
  rw [map_add,map_nsmul,nsmul_eq_mul]
  rcases (hw i).eq_or_lt with eq|pos
  · rw [← eq,hz i (hw' i eq.symm),mul_zero,add_zero]
  · exact neg_le_iff_add_nonneg.mp ((hn i).trans (by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ s i w from pos) (Int.natCast_nonneg n)))

variable [Fintype I]
theorem reduction {H : ℕ} (face : smallFaces s h H) (index : ∃ i, s i = h)
    (x : G) (hx : feasible s x) (a : ℤ) (ha : 0 < a)
    (minimal : ∀ y, feasible s y → 0 < h y → ¬ feasible s (x - a • y)) :
    h x ≤ (Fintype.card I : ℤ) * a * H := by
  classical
  let supp := fun x => univ.filter (fun i => 0 < s i x)
  have mem (z i) : i ∈ supp z ↔ 0 < s i z := by simp [supp]
  suffices ∀ n : ℕ, ∀ z, (supp z).card ≤ n → feasible s z → ∀ c : ℤ, 0 < c →
      (∀ y, feasible s y → 0 < h y → ¬ feasible s (z - c • y)) →
      h z ≤ (n:ℤ) * c * H from this _ _ (card_le_univ _) hx a ha minimal
  obtain ⟨t,ht⟩ := index
  intro n
  induction n with
  | zero =>
    intro z hn _ c _ _
    rw [Nat.cast_zero,zero_mul,zero_mul,← ht]
    exact le_of_not_gt (fun h => (card_pos.mpr ⟨t,(mem z t).mpr h⟩).not_ge hn)
  | succ n ih =>
    intro z hn hz c hc stop
    by_cases hp : 0 < h z
    · obtain ⟨y,hy,py,by',inc⟩ := face z hz hp
      obtain ⟨i,hi,hm⟩ := (supp y).exists_min_image (fun j => (s j z : ℚ) / s j y)
        ⟨t,(mem y t).mpr (ht.symm ▸ py)⟩
      let b := s i y
      let d := s i z
      have hb : 0 < b := (mem _ _).mp hi
      have hd : 0 ≤ d := hz i
      have ge (j) : d * s j y ≤ b * s j z := by
        rcases (hy j).eq_or_lt with eq|pos
        · rw [← eq,mul_zero]
          exact mul_nonneg hb.le (hz j)
        · have k := (div_le_div_iff₀ (show (0:ℚ) < s i y by exact_mod_cast hb)
            (show (0:ℚ) < s j y by exact_mod_cast pos)).mp (hm j ((mem y j).mpr pos))
          rw [mul_comm (s j z : ℚ)] at k
          exact_mod_cast k
      have lt : d < b*c := by
        by_contra! no
        apply stop y hy py
        intro j
        rw [map_sub,map_zsmul,zsmul_eq_mul,sub_nonneg]
        apply (mul_le_mul_iff_right₀ hb).mp
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right no (hy j)).trans (ge j)
      let w := b • z - d • y
      have eq (f : G →+ ℤ) : f w = b*f z - d*f y := by
        simp only [w,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id]
      have hw : feasible s w := fun j => by rw [eq]; exact sub_nonneg.mpr (ge j)
      have sub : supp w ⊂ supp z := by
        constructor
        · intro j hj
          rw [mem] at hj ⊢
          by_contra! h0
          have e := le_antisymm h0 (hz j)
          rw [eq,e,inc j e,mul_zero,mul_zero,sub_zero] at hj
          exact lt_irrefl _ hj
        · intro bad
          have zi := (mem z i).mpr ((hz i).lt_of_ne (fun h => hb.ne' (inc i h.symm)))
          have k := (mem w i).mp (bad zi)
          rw [eq,show s i z = d from rfl,show s i y = b from rfl,mul_comm,sub_self] at k
          exact lt_irrefl _ k
      have low := ih w (Nat.le_of_lt_succ ((card_lt_card sub).trans_le hn)) hw (b*c)
        (mul_pos hb hc) (by
          intro u hu pu hh
          apply stop u hu pu
          intro j
          have k := hh j
          rw [map_sub,eq,map_zsmul,zsmul_eq_mul,Int.cast_id,sub_nonneg,mul_assoc] at k
          rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,sub_nonneg]
          exact (mul_le_mul_iff_right₀ hb).mp (k.trans (sub_le_self _ (mul_nonneg hd (hy j)))))
      rw [eq] at low
      apply (mul_le_mul_iff_right₀ hb).mp
      rw [Nat.cast_succ]
      have up := mul_le_mul lt.le by' py.le (mul_pos hb hc).le
      linear_combination low + up
    · exact (not_lt.mp hp).trans (by positivity)


theorem residue {H : ℕ} (face : smallFaces s h H) (index : ∃ i, s i = h)
    (a : ℕ) (ha : 0 < a) (n : ℕ) (rep : ∃ m ∈ levels s h, Nat.ModEq a m n) :
    ∃ m ∈ levels s h, Nat.ModEq a m n ∧ m ≤ Fintype.card I * a * H := by
  classical
  let m := Nat.find rep
  obtain ⟨hm,hn⟩ := Nat.find_spec rep
  refine ⟨m,hm,hn,?_⟩
  obtain ⟨x,hx,he⟩ := hm
  have stop (y) (hy : feasible s y) (py : 0 < h y) : ¬ feasible s (x - (a:ℤ) • y) := by
    intro hxy
    obtain ⟨i,hi⟩ := index
    have k := hxy i
    rw [hi] at k
    let j := (h (x - (a:ℤ) • y)).toNat
    have hj : h (x - (a:ℤ) • y) = (j:ℤ) := (Int.toNat_of_nonneg k).symm
    have eq : (m:ℤ) - a * h y = j := by
      rw [map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,he] at hj
      exact hj
    have mod : Nat.ModEq a j m := Nat.modEq_iff_dvd.mpr ⟨h y,by rw [← eq,sub_sub_cancel]⟩
    have lt : j < m := by
      apply Int.ofNat_lt.mp
      rw [← eq]
      exact sub_lt_self _ (mul_pos (by exact_mod_cast ha) py)
    exact lt.not_ge (Nat.find_min' rep ⟨⟨_,hxy,hj⟩,mod.trans hn⟩)
  have k := reduction s h face index x hx a (by exact_mod_cast ha) stop
  rw [he] at k
  exact_mod_cast k

theorem quantitative {H : ℕ} (face : smallFaces s h H) (index : ∃ i, s i = h)
    (a : ℕ) (ha : 0 < a) (mem : a ∈ levels s h) :
    ∃ q : ℕ, 0 < q ∧ q ∣ a ∧
      (∀ n : ℕ, (∃ z, flat s z ∧ h z = n) ↔ q ∣ n) ∧
      ∀ n ≥ Fintype.card I * a * H, n ∈ levels s h ↔ q ∣ n := by
  have nn (x) (hx : feasible s x) : 0 ≤ h x := by
    obtain ⟨i,rfl⟩ := index
    exact hx i
  obtain ⟨q,N,hq,e,t⟩ := conductor _ ⟨a,mem,ha⟩
  have qa := (e a).mp (OmegaBalanceBridge.le_subtractiveClosure _ mem)
  refine ⟨q,hq,qa,fun n => (kernel _ _ nn n).symm.trans (e n),fun n hn =>
    ⟨fun h => (e _).mp (OmegaBalanceBridge.le_subtractiveClosure _ h),?_⟩⟩
  intro div
  have big : N ≤ n + a*N := (Nat.le_mul_of_pos_left N ha).trans (Nat.le_add_left _ _)
  have top := (t _ big).mpr (dvd_add div (dvd_mul_of_dvd_left qa N))
  obtain ⟨m,hm,eq,b⟩ := residue s h face index a ha n
    ⟨_,top,by rw [Nat.ModEq,Nat.add_mul_mod_self_left]⟩
  obtain ⟨k,hk⟩ := eq.dvd'
  have add := (levels s h).add_mem hm ((levels s h).nsmul_mem mem k)
  rwa [smul_eq_mul,mul_comm k,← hk,Nat.add_sub_of_le (b.trans hn)] at add

end Emergence.Residue
