module
public import Emergence.ResidueBound
public import Emergence.NativeMinor
@[expose] public section
namespace Emergence.SpectrumBound
open NativeTail NativeMinor Weighted Counts Slack Residue DirectFarkasCompleteness
open scoped Classical

def result {I : Type} [Fintype I] {p d : ℕ}
    (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p))
    (a : I → ℕ) (b : Fin d → ℕ) : Prop :=
    ∃ q m : ℕ, 0 < q ∧ q ∣ m ∧ 0 < m ∧ m ≤ limit I d ∧
      Nonempty (Cert L R a b (fun _ => True) m) ∧
      (∀ n, formalLevel L R a b (fun _ => True) n ↔ q ∣ n) ∧
      ∀ n ≥ Fintype.card (Facet I p d) * m * limit I d,
        Nonempty (Cert L R a b (fun _ => True) n) ↔ q ∣ n

theorem bounded {I : Type} [Fintype I] {p d : ℕ}
    (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p))
    (a : I → ℕ) (b : Fin d → ℕ)
    (pos : ∃ k, 0 < k ∧ Nonempty (Cert L R a b (fun _ => True) k)) : result L R a b := by
  have dec := decode L R a b (fun _ => True) (fun _ => trivial)
  obtain ⟨k,hk,c⟩ := pos
  obtain ⟨x,hx,e⟩ := (dec k).mpr c
  obtain ⟨y,hy,py,hb,_⟩ := shrink L R a b x hx (by rw [e]; exact_mod_cast hk)
  let m := (height y).toNat
  have em : height y = (m : ℤ) := (Int.toNat_of_nonneg py.le).symm
  have hm : m ∈ levels (sys L R a b) height := ⟨y,hy,em⟩
  rw [em] at py hb
  have pm : 0 < m := by exact_mod_cast py
  obtain ⟨q,hq,dv,h,t⟩ := quantitative (sys L R a b) height (shrink L R a b)
    ⟨.inl (),rfl⟩ m pm hm
  exact ⟨q,m,hq,dv,pm,Int.ofNat_le.mp hb,(dec m).mp hm,h,fun n hn =>
    (dec n).symm.trans (t _ hn)⟩

open F7 in
theorem f7_bound : result L R alpha beta := by
  obtain ⟨c⟩ := F7.fullCubeReal
  obtain ⟨r⟩ := ratCert_of_realCert (a := F7.alpha) (b' := F7.beta) c
  exact bounded _ _ _ _ (countsCert_of_ratCert r)

end Emergence.SpectrumBound
