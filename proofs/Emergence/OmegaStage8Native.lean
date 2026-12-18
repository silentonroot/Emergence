module
public import Emergence.OmegaStage8Slack
public import Emergence.OmegaStage7Profile
public import Emergence.F7Real
@[expose] public section
namespace Emergence.NativeTail
open Weighted Counts Slack Profile DirectFarkasCompleteness
variable {I : Type} [Fintype I] {p d : ℕ}
abbrev Word (I : Type) := I → Bool
abbrev Lift (I : Type) (d : ℕ) := ℤ × (Word I → Fin d → ℤ)
abbrev Row (D : Word I → Prop) (p d : ℕ) :=
  Unit ⊕ ((Subtype D × Fin d × Bool) ⊕ ((Fin p × Fin d × Bool) ⊕
    (Subtype D × Subtype D × (Fin d → Bool))))

def height : Lift I d →+ ℤ := AddMonoidHom.fst _ _
def axis (x : Word I) (j : Fin d) : Lift I d →+ ℤ where
  toFun u := u.2 x j
  map_zero' := rfl
  map_add' _ _ := rfl

def dir (x : Word I) (s : Fin d → Bool) : Lift I d →+ ℤ :=
  ∑ j, if s j then axis x j else -(axis x j)

omit [Fintype I] in
theorem projection (x : Word I) (s : Fin d → Bool) (u : Lift I d)
    (z : Fin d → ℕ) (h : ∀ j, u.2 x j = (z j : ℤ)) : dir x s u = signed s z := by
  unfold dir signed
  rw [AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact h j
  · exact congrArg Neg.neg (h j)

variable (L : I → Finset (Fin p)) (R : Fin d → Finset (Fin p))
    (a : I → ℕ) (b : Fin d → ℕ) (D : Word I → Prop)

def rows : Row D p d → Lift I d →+ ℤ
  | .inl _ => height
  | .inr (.inl (x,j,false)) => axis x.val j
  | .inr (.inl (x,j,true)) => b j • height - axis x.val j
  | .inr (.inr (.inl (c,j,t))) =>
    let v := axis (pin L c) j - (if pin R c j then b j else 0) • height
    if t then v else -v
  | .inr (.inr (.inr (x,y,s))) =>
    distance a x.val y.val • height + dir y.val s - dir x.val s

theorem nn (u : Lift I d) (h : feasible (rows L R a b D) u) : 0 ≤ height u :=
  h (.inl ())

omit [Fintype I] in
private theorem amount (k r : ℕ) (u : Lift I d) (h : height u = k) :
    (r • (height : Lift I d →+ ℤ)) u = ↑(k*r) := by
  rw [AddMonoidHom.smul_apply,h,nsmul_eq_mul,mul_comm,Nat.cast_mul]

theorem decode (pins : ∀ c, D (pin L c)) (k : ℕ) :
    k ∈ levels (rows L R a b D) height ↔ Nonempty (Cert L R a b D k) := by
  constructor
  · rintro ⟨u,h,e⟩
    let f : Word I → Fin d → ℕ := fun x j => (u.2 x j).toNat
    have val (x) (hx : D x) (j) : u.2 x j = (f x j : ℤ) :=
      (Int.toNat_of_nonneg (h (.inr (.inl (⟨x,hx⟩,j,false))))).symm
    refine ⟨⟨f,pins,?_,?_,?_⟩⟩
    · intro x hx j
      have z := sub_nonneg.mp (show 0 ≤ (b j • (height : Lift I d →+ ℤ)) u - u.2 x j
        from h (.inr (.inl (⟨x,hx⟩,j,true))))
      rw [amount k _ u e,val x hx j] at z
      exact Int.ofNat_le.mp z
    · intro c j
      let v := ((if pin R c j then b j else 0) • (height : Lift I d →+ ℤ)) u
      have upper : 0 ≤ -(u.2 (pin L c) j - v) := h (.inr (.inr (.inl (c,j,false))))
      have lower : 0 ≤ u.2 (pin L c) j - v := h (.inr (.inr (.inl (c,j,true))))
      have eq := sub_eq_zero.mp (le_antisymm (neg_nonneg.mp upper) lower)
      unfold v at eq
      rw [amount k _ u e,val _ (pins c)] at eq
      split <;> rename_i he
      · rw [ite_eq_left he] at eq; exact Int.ofNat_inj.mp eq
      · rw [ite_eq_right he,mul_zero] at eq; exact Int.ofNat_inj.mp eq
    · intro x hx y hy
      apply (signs _ _ _).mpr
      intro s
      have q : 0 ≤ (distance a x y • (height : Lift I d →+ ℤ)) u + dir y s u - dir x s u :=
        h (.inr (.inr (.inr (⟨x,hx⟩,⟨y,hy⟩,s))))
      rw [amount k _ u e,projection _ _ _ _ (val y hy),projection _ _ _ _ (val x hx)] at q
      exact sub_nonneg.mp q
  · rintro ⟨C⟩
    let u : Lift I d := (k,fun x j => C.value x j)
    have he : height u = k := rfl
    refine ⟨u,?_,he⟩
    rintro (_|⟨x,j,_|_⟩|⟨c,j,t⟩|⟨x,y,s⟩)
    · exact Nat.cast_nonneg k
    · exact Nat.cast_nonneg (C.value x j)
    · change 0 ≤ (b j • (height : Lift I d →+ ℤ)) u - (C.value x j : ℤ)
      rw [amount k _ u he]
      exact sub_nonneg.mpr (Int.ofNat_le.mpr (C.bound _ x.property j))
    · have eq : (C.value (pin L c) j : ℤ) =
          ((if pin R c j then b j else 0) • (height : Lift I d →+ ℤ)) u := by
        rw [C.boundary,amount k _ u he]
        split <;> simp only [mul_zero]
      cases t
      · exact neg_nonneg.mpr (sub_nonpos.mpr eq.le)
      · exact sub_nonneg.mpr eq.ge
    · change 0 ≤ (distance a x y • (height : Lift I d →+ ℤ)) u + dir y s u - dir x s u
      rw [amount k _ u he,projection _ _ _ (C.value y) (fun _ => rfl),
        projection _ _ _ (C.value x) (fun _ => rfl)]
      exact sub_nonneg.mpr ((signs _ _ _).mp (C.contracts _ x.property _ y.property) s)

def formalLevel (n : ℕ) := ∃ u, flat (rows L R a b D) u ∧ height u = (n : ℤ)

theorem shifted (pins : ∀ c, D (pin L c)) (n : ℕ) :
    formalLevel L R a b D n ↔ ∃ k, Nonempty (Cert L R a b D k) ∧
      Nonempty (Cert L R a b D (k+n)) := by
  classical
  rw [formalLevel,← kernel _ _ (nn L R a b D)]
  exact exists_congr fun k => and_congr (decode _ _ _ _ _ pins k) (decode _ _ _ _ _ pins _)

theorem classification (pins : ∀ c, D (pin L c))
    (pos : ∃ k, 0 < k ∧ Nonempty (Cert L R a b D k)) :
    ∃ q N : ℕ, 0 < q ∧ (∀ n, formalLevel L R a b D n ↔ q ∣ n) ∧
      ∀ n ≥ N, Nonempty (Cert L R a b D n) ↔ q ∣ n := by
  classical
  obtain ⟨k,hk,h⟩ := pos
  obtain ⟨q,N,hq,e,t⟩ := tail _ _ (nn L R a b D)
    ⟨k,(decode _ _ _ _ _ pins _).mpr h,hk⟩
  exact ⟨q,N,hq,e,fun n hn => (decode _ _ _ _ _ pins _).symm.trans (t _ hn)⟩

theorem f7 :
    ∃ q N : ℕ, 0 < q ∧
      (∀ n, formalLevel F7.L F7.R F7.alpha F7.beta (fun _ => True) n ↔ q ∣ n) ∧
      ∀ n ≥ N, Nonempty (Cert F7.L F7.R F7.alpha F7.beta (fun _ => True) n) ↔ q ∣ n := by
  obtain ⟨c⟩ := F7.fullCubeReal
  obtain ⟨r⟩ := ratCert_of_realCert (a := F7.alpha) (b' := F7.beta) c
  exact classification _ _ _ _ _ (fun _ => trivial) (countsCert_of_ratCert r)

end Emergence.NativeTail
