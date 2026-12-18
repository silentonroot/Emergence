module

public import Emergence.F7Equivariant
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Non-reflecting symmetry actions, orbit-sum certificates, and the Orbit-Sum Denominator Theorem

Given a weighted entropy inequality `(L, R, a, b')` on `p` terminal colours (purifier included)
and a domain `D : (I → Bool) → Prop`:

* `Symmetry L R a b' D`: a non-reflecting symmetry of the inequality preserving `a`, `b'`, `D`,
  and the input/output pin occurrence words (`pin L` and `pin R`, with no bit-complement
  reflection—which holds automatically whenever the colour permutation fixes the purifier `O`).
* `SymAction G L R a b' D`: an action of a finite group `G` by non-reflecting symmetries.
* `Cert.transport`: transports any scale-`k` integer certificate by a single symmetry without
  changing the scale `k`.
* `Cert.orbitSum` and `Cert.orbitSum_equivariant` (**SYM1(b)**): summing `C.transport g` over
  `g : G` turns any unrestricted scale-`k` integer certificate into a `G`-equivariant integer
  certificate at scale `|G| * k`.
* `Cert.card_mul_orbitUniqueSum`: at every `(x, j)`, `|G|` times the unique-orbit sum equals
  `|G · (x, j)|` times the orbit sum `(C.orbitSum A).value x j`.
* `orbit_sum_den_dvd` (**Orbit-Sum Denominator Theorem**): if an unrestricted scale-`k` integer
  certificate `C` has orbit-average value `(k : ℚ) * q` at `(x, j)` (for instance because the
  `G`-equivariant scale-1 LP uniquely forces `q` at `(x, j)`), then `q.den ∣ m * k`, and hence
  `(q.den / Nat.gcd q.den m) ∣ k`, where `m = |G · (x, j)|` is the orbit cardinality.
* `orbit_sum_linear_den_dvd` (**Multi-coordinate / HNF corollary**): any integer linear
  combination of orbit-sum variables `w_t = m_t * v_t` forced to equal `(k : ℚ) * r` forces
  `r.den ∣ k` for every unrestricted scale-`k` integer certificate.

*Novelty note:* Reynolds averaging and orbit-sum integrality are standard tools in symmetric
integer linear programming (Bödi–Herr–Joswig 2013; Margot 2010; Schrijver 1986). Here they are
stated and formalized against `Emergence.Counts.Cert` with explicit non-reflection hypotheses. -/

@[expose] public section

namespace Emergence.Counts
open Weighted

variable {I J : Type} [Fintype I] [Fintype J] {p : Nat}
    {L : I → Finset (Fin p)} {R : J → Finset (Fin p)}
    {a : I → Nat} {b' : J → Nat} {D : (I → Bool) → Prop}

/-- A non-reflecting symmetry of the count-presentation data `(L, R, a, b', D)`.
The pin condition `pin_R : ∀ c j, pin R (col c) (ρ j) = pin R c j` explicitly rules out
output-bit reflections (`v ↦ k * b' j - v`), which occur only when a symmetry moves the
purifier and complements regions. -/
structure Symmetry (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) (D : (I → Bool) → Prop) where
  col : Equiv.Perm (Fin p)
  π : Equiv.Perm I
  ρ : Equiv.Perm J
  alpha_eq : ∀ i, a (π i) = a i
  beta_eq : ∀ j, b' (ρ j) = b' j
  dom_inv : ∀ x, D x → D (fun i => x (π.symm i))
  pin_L : ∀ c i, pin L (col c) (π i) = pin L c i
  pin_R : ∀ c j, pin R (col c) (ρ j) = pin R c j

/-- Word action induced by a symmetry: `(g.word x) (g.π i) = x i`. -/
def Symmetry.word (g : Symmetry L R a b' D) (x : I → Bool) : I → Bool :=
  fun i => x (g.π.symm i)

omit [Fintype I] [Fintype J] in
theorem Symmetry.word_pin (g : Symmetry L R a b' D) (c : Fin p) :
    g.word (pin L c) = pin L (g.col c) := by
  funext i
  have h := g.pin_L c (g.π.symm i)
  simpa [Symmetry.word] using h.symm

omit [Fintype J] in
theorem Symmetry.distance_word (g : Symmetry L R a b' D) (x y : I → Bool) :
    distance a (g.word x) (g.word y) = distance a x y := by
  unfold distance Symmetry.word
  refine Fintype.sum_equiv g.π.symm _ _ fun i => ?_
  have ha : a (g.π (g.π.symm i)) = a (g.π.symm i) := g.alpha_eq (g.π.symm i)
  simp only [Equiv.apply_symm_apply] at ha
  rw [ha]

theorem l1_comp_equiv (ρ : Equiv.Perm J) (u v : J → Nat) :
    l1 (fun j => u (ρ j)) (fun j => v (ρ j)) = l1 u v := by
  unfold l1
  exact Fintype.sum_equiv ρ _ _ fun _ => rfl

/-- Transport a scale-`k` certificate by a non-reflecting symmetry `g`:
`(C.transport g).value x j = C.value (g.word x) (g.ρ j)`. -/
def Cert.transport {k : Nat} (C : Cert L R a b' D k) (g : Symmetry L R a b' D) :
    Cert L R a b' D k where
  value x j := C.value (g.word x) (g.ρ j)
  pin_mem := C.pin_mem
  bound x hx j := by
    have h := C.bound (g.word x) (g.dom_inv x hx) (g.ρ j)
    rwa [g.beta_eq] at h
  boundary c j := by
    rw [g.word_pin, C.boundary, g.pin_R, g.beta_eq]
  contracts x hx y hy := by
    rw [l1_comp_equiv g.ρ, ← g.distance_word x y]
    exact C.contracts (g.word x) (g.dom_inv x hx) (g.word y) (g.dom_inv y hy)

/-- A finite group `G` acting by non-reflecting symmetries on `(L, R, a, b', D)`. -/
structure SymAction (G : Type) [Group G] [Fintype G]
    (L : I → Finset (Fin p)) (R : J → Finset (Fin p))
    (a : I → Nat) (b' : J → Nat) (D : (I → Bool) → Prop) where
  act : G → Symmetry L R a b' D
  word_mul : ∀ g h x, (act (g * h)).word x = (act g).word ((act h).word x)
  rho_mul : ∀ g h j, (act (g * h)).ρ j = (act g).ρ ((act h).ρ j)

theorem l1_sum_le {α : Type} (s : Finset α) (u v : α → J → Nat) :
    l1 (fun j => s.sum fun g => u g j) (fun j => s.sum fun g => v g j) ≤
      s.sum fun g => l1 (u g) (v g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    have h1 := l1_add_le (u a) (fun j => s.sum fun g => u g j)
                         (v a) (fun j => s.sum fun g => v g j)
    have h2 : (fun j => (insert a s).sum fun g => u g j) =
              (fun j => u a j + s.sum fun g => u g j) := by
      funext j; exact Finset.sum_insert ha
    have h3 : (fun j => (insert a s).sum fun g => v g j) =
              (fun j => v a j + s.sum fun g => v g j) := by
      funext j; exact Finset.sum_insert ha
    rw [h2, h3, Finset.sum_insert ha]
    exact le_trans h1 (Nat.add_le_add_left ih _)

/-- **Orbit-sum certificate (SYM1(b)).** Summing `C.transport (A.act g)` over all `g : G`
yields a scale-`|G| * k` integer certificate on the same domain `D`. -/
def Cert.orbitSum {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) {k : Nat} (C : Cert L R a b' D k) :
    Cert L R a b' D (Fintype.card G * k) where
  value x j := Finset.univ.sum fun g : G => (C.transport (A.act g)).value x j
  pin_mem := C.pin_mem
  bound x hx j := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset G))
      fun g _ => (C.transport (A.act g)).bound x hx j
    simpa [Finset.sum_const, Nat.mul_assoc] using h
  boundary c j := by
    have h : ∀ g : G, (C.transport (A.act g)).value (pin L c) j =
        if pin R c j then k * b' j else 0 :=
      fun g => (C.transport (A.act g)).boundary c j
    simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    split <;> simp [Nat.mul_assoc]
  contracts x hx y hy := by
    have h1 := l1_sum_le (Finset.univ : Finset G)
      (fun g => (C.transport (A.act g)).value x)
      (fun g => (C.transport (A.act g)).value y)
    have h2 : (Finset.univ.sum fun g : G =>
        l1 ((C.transport (A.act g)).value x) ((C.transport (A.act g)).value y)) ≤
        Finset.univ.sum fun _ : G => k * distance a x y :=
      Finset.sum_le_sum fun g _ => (C.transport (A.act g)).contracts x hx y hy
    simpa [Finset.sum_const, Nat.mul_assoc] using le_trans h1 h2

/-- The orbit-sum certificate is `G`-equivariant under every `h : G`. -/
theorem Cert.orbitSum_equivariant {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) {k : Nat} (C : Cert L R a b' D k) (h : G) :
    (C.orbitSum A).Equivariant (A.act h).word (A.act h).ρ := by
  intro x _ j
  show (Finset.univ.sum fun g : G => C.value ((A.act g).word ((A.act h).word x)) ((A.act g).ρ ((A.act h).ρ j))) =
       (Finset.univ.sum fun g : G => C.value ((A.act g).word x) ((A.act g).ρ j))
  have hmul : ∀ g : G,
      C.value ((A.act g).word ((A.act h).word x)) ((A.act g).ρ ((A.act h).ρ j)) =
      C.value ((A.act (g * h)).word x) ((A.act (g * h)).ρ j) := by
    intro g; rw [A.word_mul, A.rho_mul]
  simp_rw [hmul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ => rfl

/-! ### Orbit-stabilizer factoring and the Orbit-Sum Denominator Theorem -/

/-- General finite-group orbit-sum factoring: if `f : G → β` has left-invariant fibres
(`f g₁ = f g₂ → f (h * g₁) = f (h * g₂)`), then every fibre has equal cardinality `s`,
`|G| = m * s`, and `∑ g, val (f g) = s * ∑ y ∈ image f, val y`. -/
theorem group_orbit_sum_factor {G β : Type} [Group G] [Fintype G] [DecidableEq β]
    (f : G → β)
    (hshift : ∀ g₁ g₂ : G, f g₁ = f g₂ → ∀ h : G, f (h * g₁) = f (h * g₂))
    (val : β → Nat) :
    let orb := Finset.univ.image f
    let stab := Finset.univ.filter fun g : G => f g = f 1
    Fintype.card G = orb.card * stab.card ∧
    Finset.univ.sum (fun g : G => val (f g)) = stab.card * orb.sum val := by
  intro orb stab
  have hfibre : ∀ y ∈ orb, (Finset.univ.filter fun g : G => f g = y).card = stab.card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨g₀, _, rfl⟩
    refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have h := hshift g g₀ hg g₀⁻¹
      simpa using h
    · intro g₁ _ g₂ _ heq
      exact mul_left_cancel heq
    · intro s hs
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨g₀ * s, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hshift s 1 hs g₀
      simpa using h
  constructor
  · have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G)) (t := orb)
      (f := f) (fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g))
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl hfibre, Finset.sum_const, smul_eq_mul]
  · have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G)) (t := orb)
      (g := f) (f := fun g => val (f g)) (fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g))
    rw [← hsum]
    have hinner : ∀ y ∈ orb,
        (Finset.univ.filter fun g : G => f g = y).sum (fun g => val (f g)) = stab.card * val y := by
      intro y hy
      calc (Finset.univ.filter fun g : G => f g = y).sum (fun g => val (f g))
          = (Finset.univ.filter fun g : G => f g = y).sum (fun _ => val y) := by
              refine Finset.sum_congr rfl fun g hg => ?_
              simp only [Finset.mem_filter] at hg
              rw [hg.2]
        _ = (Finset.univ.filter fun g : G => f g = y).card * val y := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = stab.card * val y := by rw [hfibre y hy]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- Orbit cardinality `|G · (x, j)|` under a non-reflecting group action `A`. -/
noncomputable def SymAction.orbitCard {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) (x : I → Bool) (j : J) : Nat := by
  classical
  exact (Finset.univ.image fun g : G => ((A.act g).word x, (A.act g).ρ j)).card

/-- Integer orbit sum `∑_{(x', j') ∈ G · (x, j)} C.value x' j'` (without stabilizer multiplicity). -/
noncomputable def Cert.orbitUniqueSum {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) {k : Nat} (C : Cert L R a b' D k) (x : I → Bool) (j : J) : Nat := by
  classical
  exact (Finset.univ.image fun g : G => ((A.act g).word x, (A.act g).ρ j)).sum fun p => C.value p.1 p.2

/-- Exact orbit-stabilizer identity for `Cert.orbitSum`:
`|G| * C.orbitUniqueSum A x j = A.orbitCard x j * (C.orbitSum A).value x j`.
Equivalently, the orbit-average value `v(x, j) = (orbitSum C).value x j / |G|` satisfies
`m * v(x, j) = C.orbitUniqueSum A x j ∈ ℕ` where `m = |G · (x, j)|`. -/
theorem Cert.card_mul_orbitUniqueSum {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) {k : Nat} (C : Cert L R a b' D k) (x : I → Bool) (j : J) :
    Fintype.card G * C.orbitUniqueSum A x j = A.orbitCard x j * (C.orbitSum A).value x j := by
  classical
  let f : G → (I → Bool) × J := fun g => ((A.act g).word x, (A.act g).ρ j)
  have hshift : ∀ g₁ g₂ : G, f g₁ = f g₂ → ∀ h : G, f (h * g₁) = f (h * g₂) := by
    intro g₁ g₂ heq h
    have hw : (A.act g₁).word x = (A.act g₂).word x := congrArg Prod.fst heq
    have hr : (A.act g₁).ρ j = (A.act g₂).ρ j := congrArg Prod.snd heq
    exact Prod.ext (by dsimp only [f]; rw [A.word_mul, A.word_mul, hw])
                   (by dsimp only [f]; rw [A.rho_mul, A.rho_mul, hr])
  have ⟨hcard, hsum⟩ := group_orbit_sum_factor f hshift (fun p => C.value p.1 p.2)
  change Fintype.card G * (Finset.univ.image f).sum (fun p => C.value p.1 p.2) =
         (Finset.univ.image f).card * Finset.univ.sum (fun g : G => C.value ((A.act g).word x) ((A.act g).ρ j))
  rw [hcard, hsum]
  ring

/-- **Orbit-Sum Denominator Theorem (single coordinate).**
Suppose `C` is any unrestricted scale-`k` integer certificate on `D`, `A` is a finite non-reflecting
symmetry action of `G` on `(L, R, a, b', D)`, and at `(x, j)` the orbit average
`((C.orbitSum A).value x j : ℚ) / |G|` equals `(k : ℚ) * q` (for example, because every
`G`-equivariant rational solution of the scale-1 LP has coordinate `q` at `(x, j)`).
Then with `m = A.orbitCard x j`:
1. `q.den ∣ m * k`, and
2. `(q.den / Nat.gcd q.den m) ∣ k`. -/
theorem orbit_sum_den_dvd {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) {k : Nat} (C : Cert L R a b' D k)
    (x : I → Bool) (j : J) (q : ℚ)
    (havg : ((C.orbitSum A).value x j : ℚ) = (Fintype.card G : ℚ) * ((k : ℚ) * q)) :
    q.den ∣ A.orbitCard x j * k ∧ (q.den / Nat.gcd q.den (A.orbitCard x j)) ∣ k := by
  have hG : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  have hnat : Fintype.card G * C.orbitUniqueSum A x j =
      A.orbitCard x j * (C.orbitSum A).value x j :=
    C.card_mul_orbitUniqueSum A x j
  have hq : (Fintype.card G : ℚ) * (C.orbitUniqueSum A x j : ℚ) =
      (Fintype.card G : ℚ) * (((A.orbitCard x j * k : Nat) : ℚ) * q) := by
    have hnatQ : (Fintype.card G : ℚ) * (C.orbitUniqueSum A x j : ℚ) =
        (A.orbitCard x j : ℚ) * ((C.orbitSum A).value x j : ℚ) := by
      exact_mod_cast hnat
    rw [hnatQ, havg]
    push_cast
    ring
  have hmul : (((A.orbitCard x j * k : Nat) : ℚ) * q) = ((C.orbitUniqueSum A x j : ℤ) : ℚ) := by
    have hcancel := mul_left_cancel₀ hG hq
    simpa using hcancel.symm
  have hdvd : q.den ∣ A.orbitCard x j * k := den_dvd_of_mul_eq_int hmul
  refine ⟨hdvd, ?_⟩
  let g := Nat.gcd q.den (A.orbitCard x j)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ q.den_pos
  have hq_eq : q.den = g * (q.den / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hm_eq : A.orbitCard x j = g * (A.orbitCard x j / g) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hdvd' : q.den / g ∣ (A.orbitCard x j / g) * k := by
    have h1 : g * (q.den / g) ∣ g * ((A.orbitCard x j / g) * k) := by
      rw [← hq_eq, ← Nat.mul_assoc, ← hm_eq]
      exact hdvd
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
  have hcop : Nat.Coprime (q.den / g) (A.orbitCard x j / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  exact hcop.dvd_of_dvd_mul_left hdvd'

/-- **Orbit-Sum Denominator Theorem (multi-coordinate / HNF linear-combination corollary).**
If an integer linear combination of orbit-sum variables `m_t * v_t` (for any finite family of
orbit representatives `(x_t, j_t)`) is forced to equal `(k : ℚ) * r`, then `r.den ∣ k` for every
unrestricted scale-`k` integer certificate `C`. -/
theorem orbit_sum_linear_den_dvd {G : Type} [Group G] [Fintype G]
    (A : SymAction G L R a b' D) {k : Nat} (C : Cert L R a b' D k)
    {ι : Type} [Fintype ι] (pts : ι → (I → Bool) × J) (coeff : ι → ℤ) (r : ℚ)
    (hlin : (Finset.univ.sum fun t : ι =>
        (coeff t : ℚ) * (A.orbitCard (pts t).1 (pts t).2 : ℚ) *
          (((C.orbitSum A).value (pts t).1 (pts t).2 : ℚ) / (Fintype.card G : ℚ))) =
        (k : ℚ) * r) :
    r.den ∣ k := by
  have hG : (Fintype.card G : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := G)
  have hterm : ∀ t : ι,
      (A.orbitCard (pts t).1 (pts t).2 : ℚ) *
        (((C.orbitSum A).value (pts t).1 (pts t).2 : ℚ) / (Fintype.card G : ℚ)) =
      ((C.orbitUniqueSum A (pts t).1 (pts t).2 : ℤ) : ℚ) := by
    intro t
    have hnatQ : (Fintype.card G : ℚ) * (C.orbitUniqueSum A (pts t).1 (pts t).2 : ℚ) =
        (A.orbitCard (pts t).1 (pts t).2 : ℚ) * ((C.orbitSum A).value (pts t).1 (pts t).2 : ℚ) := by
      exact_mod_cast C.card_mul_orbitUniqueSum A (pts t).1 (pts t).2
    rw [mul_div_assoc', div_eq_iff hG]
    simpa [mul_comm] using hnatQ.symm
  have hint : (k : ℚ) * r =
      ((Finset.univ.sum fun t : ι => coeff t * (C.orbitUniqueSum A (pts t).1 (pts t).2 : ℤ) : ℤ) : ℚ) := by
    rw [← hlin]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc, hterm t]
    push_cast
    rfl
  exact den_dvd_of_mul_eq_int hint

end Emergence.Counts
