module

public import Emergence.Phase52IntegralLifting
public import Emergence.ActiveEdges
public import Emergence.Graph

/-! # Consolidation 01: Formal Closure of Phase LII Reviewer Gaps (`REV-N1`, `REV-M1`, `REV-M2`)

Preserves all prior `Emergence.Phase52IntegralLifting` declarations untouched while closing all
three formalization gaps flagged in the Phase LII Wave 7 adversarial review:

1. **Section 1 (`REV-N1` — Single-Bit Native Edge Correspondence for `F7` `C_3` `Active.dir`):**
   - `c3_active_dir_iff_single_bit_edges`: Proves that for any feasible `C_3`-equivariant
     reference `R : C3Lift`, `Active.dir sC3 R z` (quantified over all `2^20 × 2^20 × 2^24`
     all-pairs sign rows) holds if and only if `z` satisfies the explicit single-bit native cube
     edge tie-aware slope inequalities, active box constraints, pin equalities, and height guard.
   - `f7_c3_single_bit_active_height_end_to_end`: Wires this directly into
     `f7_c3_active_height_end_to_end`, leaving `h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4)`
     as the sole external computational premise.

2. **Section 2 (`REV-M1` — Complete `S_3` Group Laws, Strict Metric Positivity & Zero Size-2 Orbits for `FH-01`):**
   - `fh01_torsion_free_s3_global_obstruction_complete`: Compatible strengthened theorem adding
     strict positivity, explicit `S_3` group laws (`ρ³ = id`, `τ² = id`, `τ ∘ ρ ∘ τ = ρ²`) and
     faithfulness on both `Fin 8` and `Fin 6`, pin-set/pin-value equivariance, and explicit
     absence of size-2 orbits on vertices, coordinates, and vertex-coordinate pairs.

3. **Section 3 (`REV-M2` — Exact 8-Vertex `G_{R5}` RT Min-Cut, Ray 9 Match, `HEC ⊆ SAC`, and Full `SAC_7`/`HEC_7` Extremality):**
   - `graph_entropy_satisfies_purified_sa`: Proves every `Graph p t b ℕ` entropy vector satisfies
     `SatisfiesPurifiedSA` (embedding `HEC_m ⊆ SAC_m`).
   - `r5Graph5` & `r5Graph7`: The exact 8-vertex, 2-bulk-vertex RT graph `G_{R5}` in 5-party and
     zero-padded 7-party form (`D = 3`, `F = 5` decoupled).
   - `r5Graph5_entropy_eq_r5Vec` & `r5_matches_hc2019_ray9`: Exact kernel verification of all 31
     min-cuts and permutation match with Hernández-Cuenca (2019) Ray 9 (`AHC (5,3,3)`).
   - `r5_extreme_in_sac7` & `r5_extreme_in_rt_graphs7`: Full 7-party extremality of `r5Graph7`'s
     entropy ray in `SAC_7` (hence in `QEC_7` and `HEC_7`).
-/

@[expose] public section

namespace Emergence.Consolidation01Closures

open Emergence.Counts Emergence.Weighted Emergence.NativeTail Emergence.NativeMinor
open Emergence.Slack Emergence.Active Emergence.ActiveEdges
open Emergence.Phase52IntegralLifting

/-! ## Section 1 (`REV-N1`): Single-Bit Native Edge Correspondence for `F7` `C_3` `Active.dir` -/

section SingleBitC3ActiveDir

/-- Flip bit `i` of a 20-bit word. -/
def flipBit (x : Word (Fin 20)) (i : Fin 20) : Word (Fin 20) :=
  fun k => if k = i then !x k else x k

lemma flipBit_involutive (x : Word (Fin 20)) (i : Fin 20) :
    flipBit (flipBit x i) i = x := by
  funext k
  by_cases h : k = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

lemma flipBit_near (x : Word (Fin 20)) (i : Fin 20) :
    ActiveEdges.near (flipBit x i) x :=
  ⟨i, fun k hk => by simp [flipBit, hk]⟩

lemma near_iff_eq_or_flipBit (y x : Word (Fin 20)) :
    ActiveEdges.near y x ↔ y = x ∨ ∃ i : Fin 20, y = flipBit x i := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : y i = x i
    · left
      funext k
      by_cases hk : k = i
      · subst hk; exact h
      · exact hi k hk
    · right
      refine ⟨i, ?_⟩
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [flipBit, ite_true]
        cases hy : y k <;> cases hx : x k <;> simp_all
      · simp [flipBit, hk, hi k hk]
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, fun _ _ => rfl⟩
    · exact flipBit_near x i

lemma distance_flipBit (x : Word (Fin 20)) (i : Fin 20) :
    Weighted.distance F7.alpha (flipBit x i) x = F7.alpha i := by
  unfold Weighted.distance
  rw [Finset.sum_eq_single i]
  · cases hx : x i <;> simp [flipBit, hx]
  · intro j _ hj; simp [flipBit, hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Explicit single-bit native active-direction system for `F7` on `C3Lift` at reference `R`:
height guard, active lower/upper box inequalities, pin equalities, and tie-aware single-bit
tight-edge slope inequalities across all `2^20 × 20` directed cube edges. -/
def IsSingleBitC3ActiveDir (R z : C3Lift) : Prop :=
  (R.val.1 = 0 → 0 ≤ z.val.1) ∧
  (∀ (x : Word (Fin 20)) (j : Fin 24), R.val.2 x j = 0 → 0 ≤ z.val.2 x j) ∧
  (∀ (x : Word (Fin 20)) (j : Fin 24),
    R.val.2 x j = (F7.beta j : ℤ) * R.val.1 → z.val.2 x j ≤ (F7.beta j : ℤ) * z.val.1) ∧
  (∀ (c : Fin 8) (j : Fin 24),
    z.val.2 (pin F7.L c) j = ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * z.val.1) ∧
  (∀ (x : Word (Fin 20)) (i : Fin 20),
    (∑ j : Fin 24, |R.val.2 (flipBit x i) j - R.val.2 x j|) = (F7.alpha i : ℤ) * R.val.1 →
    (∑ j : Fin 24,
      ActiveEdges.slope (R.val.2 (flipBit x i) j - R.val.2 x j)
        (z.val.2 (flipBit x i) j - z.val.2 x j)) ≤ (F7.alpha i : ℤ) * z.val.1)

/-- **Theorem (`REV-N1` — Exact All-Pairs ↔ Single-Bit Native Edge Correspondence on `C3Lift`):**
For any feasible `C_3`-equivariant `F7` reference `R : C3Lift` and any integer direction `z : C3Lift`,
the full all-pairs sign-row condition `Active.dir sC3 R z` holds if and only if the explicit
single-bit native edge, pin, box, and height system `IsSingleBitC3ActiveDir R z` holds. -/
theorem c3_active_dir_iff_single_bit_edges (R z : C3Lift) (hR : feasible sC3 R) :
    Active.dir sC3 R z ↔ IsSingleBitC3ActiveDir R z := by
  have hR_raw : feasible (NativeMinor.sys F7.L F7.R F7.alpha F7.beta) R.val := hR
  change Active.dir (NativeMinor.sys F7.L F7.R F7.alpha F7.beta) R.val z.val ↔ _
  rw [← ActiveEdges.edge_equiv F7.L F7.R F7.alpha F7.beta R.val z.val hR_raw]
  constructor
  · intro hdir
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      exact hdir ⟨.inl (), trivial⟩ h0
    · intro x j h0
      exact hdir ⟨.inr (.inl (⟨x, trivial⟩, j, false)), trivial⟩ h0
    · intro x j hhi
      have hact : ActiveEdges.test F7.L F7.R F7.alpha F7.beta
          ⟨.inr (.inl (⟨x, trivial⟩, j, true)), trivial⟩ R.val = 0 := by
        change (F7.beta j : ℤ) * R.val.1 - R.val.2 x j = 0
        linarith
      have hres := hdir ⟨.inr (.inl (⟨x, trivial⟩, j, true)), trivial⟩ hact
      change 0 ≤ (F7.beta j : ℤ) * z.val.1 - z.val.2 x j at hres
      linarith
    · intro c j
      have hpin_eval : ∀ (u : Lift (Fin 20) 24),
          NativeMinor.sys F7.L F7.R F7.alpha F7.beta (.inr (.inr (.inl (c, j, true)))) u =
            u.2 (pin F7.L c) j - ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * u.1 ∧
          NativeMinor.sys F7.L F7.R F7.alpha F7.beta (.inr (.inr (.inl (c, j, false)))) u =
            -(u.2 (pin F7.L c) j - ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * u.1) := by
        intro u
        cases hpr : pin F7.R c j <;>
          simp [NativeMinor.sys, NativeTail.rows, NativeTail.height, NativeTail.axis,
            AddMonoidHom.smul_apply, hpr]
      have hr_lo : 0 ≤ R.val.2 (pin F7.L c) j -
          ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * R.val.1 := by
        rw [← (hpin_eval R.val).1]; exact hR_raw (.inr (.inr (.inl (c, j, true))))
      have hr_hi : 0 ≤ -(R.val.2 (pin F7.L c) j -
          ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * R.val.1) := by
        rw [← (hpin_eval R.val).2]; exact hR_raw (.inr (.inr (.inl (c, j, false))))
      have hr_eq : R.val.2 (pin F7.L c) j -
          ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * R.val.1 = 0 := by linarith
      have hz_lo : 0 ≤ z.val.2 (pin F7.L c) j -
          ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * z.val.1 := by
        rw [← (hpin_eval z.val).1]
        have hact : ActiveEdges.test F7.L F7.R F7.alpha F7.beta
            ⟨.inr (.inr (.inl (c, j, true))), trivial⟩ R.val = 0 := by
          unfold ActiveEdges.test; rw [(hpin_eval R.val).1]; exact hr_eq
        exact hdir ⟨.inr (.inr (.inl (c, j, true))), trivial⟩ hact
      have hz_hi : 0 ≤ -(z.val.2 (pin F7.L c) j -
          ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * z.val.1) := by
        rw [← (hpin_eval z.val).2]
        have hact : ActiveEdges.test F7.L F7.R F7.alpha F7.beta
            ⟨.inr (.inr (.inl (c, j, false))), trivial⟩ R.val = 0 := by
          unfold ActiveEdges.test; rw [(hpin_eval R.val).2]; linarith
        exact hdir ⟨.inr (.inr (.inl (c, j, false))), trivial⟩ hact
      linarith
    · intro x i htight
      have hpair := (ActiveEdges.pair F7.L F7.R F7.alpha F7.beta x (flipBit x i) R.val z.val hR_raw).mp
        (fun t ht => hdir ⟨.inr (.inr (.inr (⟨flipBit x i, trivial⟩, ⟨x, trivial⟩, t))), flipBit_near x i⟩ ht)
      rw [distance_flipBit x i] at hpair
      exact hpair htight
  · rintro ⟨hh, hlo, hhi, hpin, hedge⟩ ⟨facet, hsel⟩ hact
    rcases facet with _ | ⟨x, j, b⟩ | ⟨c, j, b⟩ | ⟨y, x, t⟩
    · exact hh hact
    · cases b
      · exact hlo x.val j hact
      · change (F7.beta j : ℤ) * R.val.1 - R.val.2 x.val j = 0 at hact
        change 0 ≤ (F7.beta j : ℤ) * z.val.1 - z.val.2 x.val j
        linarith [hhi x.val j (by linarith)]
    · cases b
      · have hp := hpin c j
        have hev : ActiveEdges.test F7.L F7.R F7.alpha F7.beta
            ⟨.inr (.inr (.inl (c, j, false))), trivial⟩ z.val =
            -(z.val.2 (pin F7.L c) j - ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * z.val.1) := by
          cases hpr : pin F7.R c j <;>
            simp [ActiveEdges.test, NativeMinor.sys, NativeTail.rows, NativeTail.height,
              NativeTail.axis, AddMonoidHom.smul_apply, hpr]
        rw [hev]; linarith
      · have hp := hpin c j
        have hev : ActiveEdges.test F7.L F7.R F7.alpha F7.beta
            ⟨.inr (.inr (.inl (c, j, true))), trivial⟩ z.val =
            z.val.2 (pin F7.L c) j - ((if pin F7.R c j then F7.beta j else 0 : ℕ) : ℤ) * z.val.1 := by
          cases hpr : pin F7.R c j <;>
            simp [ActiveEdges.test, NativeMinor.sys, NativeTail.rows, NativeTail.height,
              NativeTail.axis, AddMonoidHom.smul_apply, hpr]
        rw [hev]; linarith
    · change ActiveEdges.near y.val x.val at hsel
      rcases (near_iff_eq_or_flipBit y.val x.val).mp hsel with hyx | ⟨i, hyx⟩
      · have hyeq : y = x := Subtype.ext hyx
        subst hyeq
        refine (ActiveEdges.pair F7.L F7.R F7.alpha F7.beta y.val y.val R.val z.val hR_raw).mpr ?_ t hact
        intro _
        have hd0 : Weighted.distance F7.alpha y.val y.val = 0 := by simp [Weighted.distance]
        simp [ActiveEdges.delta, ActiveEdges.slope, hd0]
      · have hyeq : y = ⟨flipBit x.val i, trivial⟩ := Subtype.ext hyx
        subst hyeq
        refine (ActiveEdges.pair F7.L F7.R F7.alpha F7.beta x.val (flipBit x.val i) R.val z.val hR_raw).mpr ?_ t hact
        rw [distance_flipBit x.val i]
        exact hedge x.val i

/-- **End-to-End Single-Bit Concrete `F7` `C_3` Active-Height Decision Theorem (`REV-N1` Closed):**
Reduces the unrestricted full-cube `F7` period `q ∈ {1, 2, 4}` and minimum scale `k_min = 4`
criterion directly to the explicit single-bit native edge system `IsSingleBitC3ActiveDir R z`
for ANY positive-height feasible `C_3`-equivariant reference `R : C3Lift`.
Sole external computational premise: `h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4)` (`U.u8.gz`). -/
theorem f7_c3_single_bit_active_height_end_to_end
    (h4 : Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full 4))
    (R : C3Lift) (hR : feasible sC3 R) (hR_pos : 0 < hC3 R) :
    ∃ q qC3 : ℕ,
      qC3 = 3 * q ∧ (q = 1 ∨ q = 2 ∨ q = 4) ∧ (qC3 = 3 ∨ qC3 = 6 ∨ qC3 = 12) ∧
      (∀ k, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → q ∣ k) ∧
      (∃ N, ∀ n ≥ N, Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full n) ↔ q ∣ n) ∧
      ((∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 3) ↔ q = 1) ∧
      (((¬ ∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 3) ∧
        (∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 6)) ↔ q = 2) ∧
      ((¬ ∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 6) ↔ q = 4) ∧
      ((¬ ∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 6) →
        ∀ k, 0 < k → Nonempty (Cert F7.L F7.R F7.alpha F7.beta F7.Full k) → 4 ≤ k) := by
  obtain ⟨q, qC3, hrel, hq_cases, hqC3_cases, hq_dvd, htail, _, hdec3, hdec2, hdec4, hk4⟩ :=
    f7_c3_active_height_end_to_end h4 R hR hR_pos
  have heq3 : (∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 3) ↔
      (∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 3) :=
    exists_congr fun z => and_congr_left' (c3_active_dir_iff_single_bit_edges R z hR).symm
  have heq6 : (∃ z : C3Lift, IsSingleBitC3ActiveDir R z ∧ hC3 z = 6) ↔
      (∃ z : C3Lift, Active.dir sC3 R z ∧ hC3 z = 6) :=
    exists_congr fun z => and_congr_left' (c3_active_dir_iff_single_bit_edges R z hR).symm
  refine ⟨q, qC3, hrel, hq_cases, hqC3_cases, hq_dvd, htail,
    heq3.trans hdec3, (and_congr (not_congr heq3) heq6).trans hdec2,
    (not_congr heq6).trans hdec4, fun hno6 => hk4 ((not_congr heq6).mp hno6)⟩

end SingleBitC3ActiveDir

/-! ## Section 2 (`REV-M1`): Complete `S_3` Group Laws, Metric Positivity & Zero Size-2 Orbits for `FH-01` -/

section FH01Complete

/-- Explicit 6-element `S_3` orbit of a vertex `v : Fin 8` under `(fh01RhoV, fh01TauV)`. -/
def fh01VOrbit (v : Fin 8) : Finset (Fin 8) :=
  {v, fh01RhoV v, fh01RhoV (fh01RhoV v),
   fh01TauV v, fh01TauV (fh01RhoV v), fh01TauV (fh01RhoV (fh01RhoV v))}

/-- Explicit 6-element `S_3` orbit of a coordinate `j : Fin 6` under `(fh01RhoC, fh01TauC)`. -/
def fh01COrbit (j : Fin 6) : Finset (Fin 6) :=
  {j, fh01RhoC j, fh01RhoC (fh01RhoC j),
   fh01TauC j, fh01TauC (fh01RhoC j), fh01TauC (fh01RhoC (fh01RhoC j))}

/-- Explicit 6-element `S_3` orbit of a vertex-coordinate pair `(v, j) : Fin 8 × Fin 6`. -/
def fh01PairOrbit (p : Fin 8 × Fin 6) : Finset (Fin 8 × Fin 6) :=
  {p,
   (fh01RhoV p.1, fh01RhoC p.2),
   (fh01RhoV (fh01RhoV p.1), fh01RhoC (fh01RhoC p.2)),
   (fh01TauV p.1, fh01TauC p.2),
   (fh01TauV (fh01RhoV p.1), fh01TauC (fh01RhoC p.2)),
   (fh01TauV (fh01RhoV (fh01RhoV p.1)), fh01TauC (fh01RhoC (fh01RhoC p.2)))}

/-- **Theorem (`REV-M1` Closed — Complete `FH-01` Torsion-Free `S_3` Global Obstruction):**
Strengthens `fh01_torsion_free_s3_global_obstruction` with explicit formal conjuncts for:
1. Genuine metric space (zero diagonal, strict positivity `a ≠ b → 0 < fh01Dist a b`, symmetry, triangle inequality),
2. Exact faithful `S_3` group actions (`ρ³ = id`, `τ² = id`, `τ ∘ ρ ∘ τ = ρ²`, non-abelian `ρ ∘ τ ≠ τ ∘ ρ`) on both `Fin 8` and `Fin 6`,
3. Distance isometry and pin-set / pin-value `S_3`-equivariance,
4. Zero size-2 orbits on vertices `Fin 8`, coordinates `Fin 6`, AND vertex-coordinate pairs `Fin 8 × Fin 6`,
5. Nonempty coupled pair `(fh01A, fh01B) ∈ C_{2,3}` AND `X_1 = ∅` across all unrestricted scale-1 maps. -/
theorem fh01_torsion_free_s3_global_obstruction_complete :
    -- 1. Strict finite metric space
    (∀ a b c : Fin 8,
      fh01Dist a a = 0 ∧
      (a ≠ b → 0 < fh01Dist a b) ∧
      fh01Dist a b = fh01Dist b a ∧
      fh01Dist a c ≤ fh01Dist a b + fh01Dist b c) ∧
    -- 2. Explicit S_3 group presentation and faithfulness on Fin 8 and Fin 6
    (∀ v : Fin 8,
      fh01RhoV (fh01RhoV (fh01RhoV v)) = v ∧
      fh01TauV (fh01TauV v) = v ∧
      fh01TauV (fh01RhoV (fh01TauV v)) = fh01RhoV (fh01RhoV v)) ∧
    (∀ j : Fin 6,
      fh01RhoC (fh01RhoC (fh01RhoC j)) = j ∧
      fh01TauC (fh01TauC j) = j ∧
      fh01TauC (fh01RhoC (fh01TauC j)) = fh01RhoC (fh01RhoC j)) ∧
    (∃ v : Fin 8, fh01RhoV (fh01TauV v) ≠ fh01TauV (fh01RhoV v)) ∧
    (∃ j : Fin 6, fh01RhoC (fh01TauC j) ≠ fh01TauC (fh01RhoC j)) ∧
    -- 3. Distance isometry + pin-set & pin-value S_3 equivariance
    (∀ a b : Fin 8,
      fh01Dist (fh01RhoV a) (fh01RhoV b) = fh01Dist a b ∧
      fh01Dist (fh01TauV a) (fh01TauV b) = fh01Dist a b) ∧
    (fh01RhoV 7 = 7 ∧ fh01TauV 7 = 7) ∧
    (∀ v : Fin 8, ∀ j : Fin 6,
      fh01PinVal (fh01RhoV v) (fh01RhoC j) = fh01PinVal v j ∧
      fh01PinVal (fh01TauV v) (fh01TauC j) = fh01PinVal v j) ∧
    -- 4. Zero size-2 orbits on vertices, coordinates, and (vertex, coord) pairs
    (∀ v : Fin 8, (fh01VOrbit v).card ≠ 2) ∧
    (∀ j : Fin 6, (fh01COrbit j).card ≠ 2) ∧
    (∀ p : Fin 8 × Fin 6, (fh01PairOrbit p).card ≠ 2) ∧
    -- 5. Coupled witness (fh01A, fh01B) ∈ C_{2,3} and unrestricted X_1 = ∅
    IsFH01Contraction 2 fh01A ∧
    (∀ v j, fh01A (fh01TauV v) (fh01TauC j) = fh01A v j) ∧
    IsFH01Contraction 3 fh01B ∧
    (∀ v j, fh01B (fh01RhoV v) (fh01RhoC j) = fh01B v j) ∧
    (∀ v j, fh01A v j + fh01A (fh01RhoV v) (fh01RhoC j) +
        fh01A (fh01RhoV (fh01RhoV v)) (fh01RhoC (fh01RhoC j)) =
      fh01B v j + fh01B (fh01TauV v) (fh01TauC j)) ∧
    ¬ ∃ f, IsFH01Contraction 1 f := by
  have hbase := fh01_torsion_free_s3_global_obstruction
  refine ⟨by decide, by decide, by decide, ⟨1, by decide⟩, ⟨0, by decide⟩,
    hbase.2.1, by decide, by decide, by decide, by decide, by decide,
    hbase.2.2.2.2.1, hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1,
    hbase.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2⟩

end FH01Complete

/-! ## Section 3 (`REV-M2`): 8-Vertex `G_{R5}` RT Min-Cut, Ray 9 Match, `HEC ⊆ SAC`, and Full `SAC_7`/`HEC_7` Extremality -/

section R5GraphAndHEC7

/-- Side-of-union identity for `Graph.side`: a vertex lies on the `true` side of `(X ∪ Y, B1 ∪ B2)`
iff it lies on the `true` side of `(X, B1)` OR `(Y, B2)`. -/
private lemma side_union {p t b : ℕ} {W : Type} (g : Graph p t b W)
    (X Y : Finset (Fin p)) (B1 B2 : Finset (Fin b)) (v : Vertex t b) :
    g.side (X ∪ Y) (B1 ∪ B2) v = (g.side X B1 v || g.side Y B2 v) := by
  cases v with
  | inl u => simp [Graph.side, Finset.mem_union, Bool.decide_or]
  | inr u => simp [Graph.side, Finset.mem_union, Bool.decide_or]

/-- Subadditivity of `Graph.cutWeight` for `ℕ`-weighted graphs. -/
private lemma cutWeight_union_le {p t b : ℕ} (g : Graph p t b ℕ)
    (X Y : Finset (Fin p)) (B1 B2 : Finset (Fin b)) :
    g.cutWeight (X ∪ Y) (B1 ∪ B2) ≤ g.cutWeight X B1 + g.cutWeight Y B2 := by
  unfold Graph.cutWeight
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hedge :
        (if g.side (X ∪ Y) (B1 ∪ B2) e.left = g.side (X ∪ Y) (B1 ∪ B2) e.right then 0 else e.weight) ≤
        (if g.side X B1 e.left = g.side X B1 e.right then 0 else e.weight) +
        (if g.side Y B2 e.left = g.side Y B2 e.right then 0 else e.weight) := by
      rw [side_union, side_union]
      cases g.side X B1 e.left <;> cases g.side X B1 e.right <;>
        cases g.side Y B2 e.left <;> cases g.side Y B2 e.right <;> simp
    omega

/-- **General Inclusion `HEC_m ⊆ SAC_m` (for all `ℕ`-weighted RT graphs):**
The min-cut entropy vector of ANY `Graph p t b ℕ` satisfies `SatisfiesPurifiedSA`. -/
theorem graph_entropy_satisfies_purified_sa {p t b : ℕ} (g : Graph p t b ℕ) :
    SatisfiesPurifiedSA (fun X : Finset (Fin p) => (g.entropy X : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hcut0 : g.cutWeight ∅ ∅ = 0 := by
      unfold Graph.cutWeight
      induction g.edges with
      | nil => simp
      | cons e es ih =>
        have hs : ∀ v, g.side ∅ ∅ v = false := by
          intro v; cases v <;> simp [Graph.side]
        simp [hs]
    have hle : g.entropy ∅ ≤ 0 := by
      simpa [hcut0] using g.entropy_le_cut ∅ ∅
    have h0 : g.entropy ∅ = 0 := Nat.eq_zero_of_le_zero hle
    exact_mod_cast h0
  · intro X; exact Nat.cast_nonneg _
  · intro X
    dsimp only
    have hcompl : Finset.univ \ X = Xᶜ := by
      ext a; simp
    rw [hcompl, g.entropy_compl]
  · intro X Y _
    dsimp only
    obtain ⟨B1, hB1⟩ := g.exists_min_cut X
    obtain ⟨B2, hB2⟩ := g.exists_min_cut Y
    have hnat : g.entropy (X ∪ Y) ≤ g.entropy X + g.entropy Y := by
      calc g.entropy (X ∪ Y)
          ≤ g.cutWeight (X ∪ Y) (B1 ∪ B2) := g.entropy_le_cut (X ∪ Y) (B1 ∪ B2)
        _ ≤ g.cutWeight X B1 + g.cutWeight Y B2 := cutWeight_union_le g X Y B1 B2
        _ = g.entropy X + g.entropy Y := by rw [hB1, hB2]
    exact_mod_cast hnat

/-- Exact 8-vertex, 2-bulk-vertex 5-party RT graph `G_{R5}`:
terminals `0=A, 1=C, 2=E, 3=G, 4=B, 5=O`; bulk `0=h1, 1=h2`;
edges `(h1,O):1, (h1,A):1, (h1,B):2, (h1,C):1, (h1,h2):1, (h2,O):1, (h2,E):1, (h2,G):1`. -/
def r5Graph5 : Graph 6 6 2 ℕ where
  colour := id
  edges :=
    [ ⟨.inr 0, .inl 5, 1⟩, ⟨.inr 0, .inl 0, 1⟩, ⟨.inr 0, .inl 4, 2⟩,
      ⟨.inr 0, .inl 1, 1⟩, ⟨.inr 0, .inr 1, 1⟩,
      ⟨.inr 1, .inl 5, 1⟩, ⟨.inr 1, .inl 2, 1⟩, ⟨.inr 1, .inl 3, 1⟩ ]

/-- Exact 7-party embedding `G_{R5}^{(7)}` on 8 terminals (`0=A, 1=B, 2=C, 3=D, 4=E, 5=F, 6=G, 7=O`)
and 2 bulk vertices (`0=h1, 1=h2`), with parties `D = 3` and `F = 5` isolated (zero-entropy). -/
def r5Graph7 : Graph 8 8 2 ℕ where
  colour := id
  edges :=
    [ ⟨.inr 0, .inl 7, 1⟩, ⟨.inr 0, .inl 0, 1⟩, ⟨.inr 0, .inl 1, 2⟩,
      ⟨.inr 0, .inl 2, 1⟩, ⟨.inr 0, .inr 1, 1⟩,
      ⟨.inr 1, .inl 7, 1⟩, ⟨.inr 1, .inl 4, 1⟩, ⟨.inr 1, .inl 6, 1⟩ ]

/-- `NNReal`-weighted `RTGraph` lift of `r5Graph7` (the static holographic cone model of `Graph.lean`). -/
def r5RTGraph7 : RTGraph 8 8 2 where
  colour := r5Graph7.colour
  edges := r5Graph7.edges.map fun e => ⟨e.left, e.right, (e.weight : NNReal)⟩

/-- Embedding of the 6 active terminals `(A,C,E,G,B,O)` (`Fin 6`) into the 8 terminals `(A..G,O)` (`Fin 8`). -/
def embed5to7 : Fin 6 → Fin 8 := ![0, 2, 4, 6, 1, 7]

/-- Projection of a 7-party region `X ⊆ Fin 8` onto its active 5-party + purifier indices `Fin 6`. -/
def proj7to5 (X : Finset (Fin 8)) : Finset (Fin 6) :=
  Finset.univ.filter fun p => embed5to7 p ∈ X

/-- Hernández-Cuenca (2019, `arXiv:1903.09148`) Ray 9 (`AHC (5,3,3)`) entropy vector in `r5Splits` order. -/
def hc2019Ray9Z : Array ℤ :=
  #[1,1,1,1,2, 2,2,2,3,2,2,3,2,3,3, 3,3,4,3,4,4,3,4,4,2, 4,3,3,3,3, 2]

/-- Permutation `[0, 1, 2, 3, 5, 4]` swapping party `4` (`B`) and purifier `5` (`O`). -/
def ray9Perm : Fin 6 → Fin 6 := ![0, 1, 2, 3, 5, 4]

/-- **Exact Min-Cut Realization of `r5Vec` by `r5Graph5` (All 31 Regions):** -/
theorem r5Graph5_entropy_eq_r5Vec (i : Fin 31) :
    (r5Graph5.entropy (r5Splits i) : ℚ) = r5Vec i := by
  have hZ : ∀ k : Fin 31, (r5Graph5.entropy (r5Splits k) : ℤ) = r5VecZ.getD k.val 0 := by decide
  simp only [r5Vec]
  exact_mod_cast hZ i

/-- **Exact Identification of `r5Graph5` with Hernández-Cuenca (2019) Ray 9 (`AHC (5,3,3)`):**
Applying permutation `[0, 1, 2, 3, 5, 4]` to `r5Graph5`'s min-cut entropy yields Ray 9 identically
on all 31 nonempty subsets of `{0,1,2,3,4}`. -/
theorem r5_matches_hc2019_ray9 (i : Fin 31) :
    (r5Graph5.entropy ((r5Splits i).image ray9Perm) : ℤ) = hc2019Ray9Z.getD i.val 0 := by
  revert i; decide

/-- Cut-weight invariance between `r5Graph7` and `r5Graph5` under `proj7to5`. -/
private lemma r5Graph7_cutWeight_eq_proj (X : Finset (Fin 8)) (B : Finset (Fin 2)) :
    r5Graph7.cutWeight X B = r5Graph5.cutWeight (proj7to5 X) B := by
  have hmem : ∀ p : Fin 6, (p ∈ proj7to5 X) ↔ (embed5to7 p ∈ X) := fun p => by
    simp [proj7to5]
  have h0 : ((0 : Fin 6) ∈ proj7to5 X) ↔ ((0 : Fin 8) ∈ X) := hmem 0
  have h1 : ((1 : Fin 6) ∈ proj7to5 X) ↔ ((2 : Fin 8) ∈ X) := hmem 1
  have h2 : ((2 : Fin 6) ∈ proj7to5 X) ↔ ((4 : Fin 8) ∈ X) := hmem 2
  have h3 : ((3 : Fin 6) ∈ proj7to5 X) ↔ ((6 : Fin 8) ∈ X) := hmem 3
  have h4 : ((4 : Fin 6) ∈ proj7to5 X) ↔ ((1 : Fin 8) ∈ X) := hmem 4
  have h5 : ((5 : Fin 6) ∈ proj7to5 X) ↔ ((7 : Fin 8) ∈ X) := hmem 5
  simp only [r5Graph7, r5Graph5, Graph.cutWeight, Graph.side, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, id_eq, h0, h1, h2, h3, h4, h5]
  rfl

/-- Exact 7-party min-cut correspondence: for every region `X ⊆ Fin 8`,
`r5Graph7.entropy X = r5Graph5.entropy (proj7to5 X)` (and `D = 3`, `F = 5` have entropy 0). -/
theorem r5Graph7_entropy_eq_proj (X : Finset (Fin 8)) :
    r5Graph7.entropy X = r5Graph5.entropy (proj7to5 X) := by
  have hcosts : r5Graph7.costs X = r5Graph5.costs (proj7to5 X) := by
    unfold Graph.costs
    ext w
    simp [r5Graph7_cutWeight_eq_proj]
  unfold Graph.entropy
  congr 1

theorem r5Graph7_zero_parties :
    r5Graph7.entropy {3} = 0 ∧ r5Graph7.entropy {5} = 0 := by
  decide

/-- Lift a 6-terminal subset `Y ⊆ Fin 6` into `Fin 8` via `embed5to7`. -/
def lift5to7 (Y : Finset (Fin 6)) : Finset (Fin 8) :=
  Y.image embed5to7

private lemma embed5to7_injective : Function.Injective embed5to7 := by
  intro a b h; revert a b h; decide

private lemma mem_lift5to7_iff (Y : Finset (Fin 6)) (p : Fin 6) :
    embed5to7 p ∈ lift5to7 Y ↔ p ∈ Y := by
  simp only [lift5to7, Finset.mem_image]
  exact ⟨fun ⟨q, hq, hEq⟩ => embed5to7_injective hEq ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩

private lemma not_mem_lift5to7_three (Y : Finset (Fin 6)) : (3 : Fin 8) ∉ lift5to7 Y := by
  have hne : ∀ a : Fin 6, embed5to7 a ≠ 3 := by decide
  simp only [lift5to7, Finset.mem_image, not_exists, not_and]
  exact fun a _ => hne a

private lemma not_mem_lift5to7_five (Y : Finset (Fin 6)) : (5 : Fin 8) ∉ lift5to7 Y := by
  have hne : ∀ a : Fin 6, embed5to7 a ≠ 5 := by decide
  simp only [lift5to7, Finset.mem_image, not_exists, not_and]
  exact fun a _ => hne a

private lemma proj7to5_lift5to7 (Y : Finset (Fin 6)) :
    proj7to5 (lift5to7 Y) = Y := by
  ext p
  simp [proj7to5, mem_lift5to7_iff]

private lemma lift5to7_compl_eq (Y : Finset (Fin 6)) :
    Finset.univ \ lift5to7 Y = lift5to7 (Finset.univ \ Y) ∪ ({3, 5} : Finset (Fin 8)) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases x
  · change (embed5to7 0 ∉ lift5to7 Y) ↔ (embed5to7 0 ∈ lift5to7 (Finset.univ \ Y) ∨ _); simp [mem_lift5to7_iff]
  · change (embed5to7 4 ∉ lift5to7 Y) ↔ (embed5to7 4 ∈ lift5to7 (Finset.univ \ Y) ∨ _); simp [mem_lift5to7_iff]
  · change (embed5to7 1 ∉ lift5to7 Y) ↔ (embed5to7 1 ∈ lift5to7 (Finset.univ \ Y) ∨ _); simp [mem_lift5to7_iff]
  · simp [not_mem_lift5to7_three]
  · change (embed5to7 2 ∉ lift5to7 Y) ↔ (embed5to7 2 ∈ lift5to7 (Finset.univ \ Y) ∨ _); simp [mem_lift5to7_iff]
  · simp [not_mem_lift5to7_five]
  · change (embed5to7 3 ∉ lift5to7 Y) ↔ (embed5to7 3 ∈ lift5to7 (Finset.univ \ Y) ∨ _); simp [mem_lift5to7_iff]
  · change (embed5to7 5 ∉ lift5to7 Y) ↔ (embed5to7 5 ∈ lift5to7 (Finset.univ \ Y) ∨ _); simp [mem_lift5to7_iff]

private lemma r5Splits_covers_all_fin6 (Y : Finset (Fin 6)) :
    Y = ∅ ∨ Y = Finset.univ ∨ ∃ i : Fin 31, Y = r5Splits i ∨ Finset.univ \ Y = r5Splits i := by
  revert Y; decide

private lemma restrict_satisfies_purified_sa (S : Finset (Fin 8) → ℚ)
    (hS : SatisfiesPurifiedSA S) (h3 : S {3} = 0) (h5 : S {5} = 0) :
    SatisfiesPurifiedSA (fun Y : Finset (Fin 6) => S (lift5to7 Y)) := by
  have hdec3 := purified_sa_zero_party_decouples S hS 3 h3
  have hdec5 := purified_sa_zero_party_decouples S hS 5 h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lift5to7, hS.1]
  · intro Y; exact hS.2.1 _
  · intro Y
    dsimp only
    have hcompl := lift5to7_compl_eq Y
    have h1 : S (Finset.univ \ lift5to7 Y) = S (lift5to7 Y) := hS.2.2.1 (lift5to7 Y)
    rw [hcompl] at h1
    have h2 : lift5to7 (Finset.univ \ Y) ∪ ({3, 5} : Finset (Fin 8)) =
        insert 3 (insert 5 (lift5to7 (Finset.univ \ Y))) := by
      ext x; simp [Finset.mem_insert]
    rw [h2, hdec3, hdec5] at h1
    exact h1
  · intro Y1 Y2 hdisj
    dsimp only
    have hdisj' : Disjoint (lift5to7 Y1) (lift5to7 Y2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [lift5to7, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨a, ha, rfl⟩
      rcases hx2 with ⟨b, hb, hab⟩
      have heq := embed5to7_injective hab
      subst heq
      exact Finset.disjoint_left.mp hdisj ha hb
    have hunion : lift5to7 (Y1 ∪ Y2) = lift5to7 Y1 ∪ lift5to7 Y2 := by
      simp [lift5to7, Finset.image_union]
    rw [hunion]
    exact hS.2.2.2 _ _ hdisj'

private lemma eval_eq_lift_proj (S : Finset (Fin 8) → ℚ)
    (hS : SatisfiesPurifiedSA S) (h3 : S {3} = 0) (h5 : S {5} = 0) (X : Finset (Fin 8)) :
    S X = S (lift5to7 (proj7to5 X)) := by
  have hdec3 := purified_sa_zero_party_decouples S hS 3 h3
  have hdec5 := purified_sa_zero_party_decouples S hS 5 h5
  have hset : insert 3 (insert 5 X) = insert 3 (insert 5 (lift5to7 (proj7to5 X))) := by
    ext x
    simp only [Finset.mem_insert]
    fin_cases x
    · change (_ ∨ _ ∨ embed5to7 0 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 0 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · change (_ ∨ _ ∨ embed5to7 4 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 4 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · change (_ ∨ _ ∨ embed5to7 1 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 1 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · simp
    · change (_ ∨ _ ∨ embed5to7 2 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 2 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · simp
    · change (_ ∨ _ ∨ embed5to7 3 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 3 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · change (_ ∨ _ ∨ embed5to7 5 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 5 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
  calc S X = S (insert 3 (insert 5 X)) := by rw [hdec3, hdec5]
    _ = S (insert 3 (insert 5 (lift5to7 (proj7to5 X)))) := by rw [hset]
    _ = S (lift5to7 (proj7to5 X)) := by rw [hdec3, hdec5]

/-- **Theorem (`REV-M2` Closed — Full 7-Party Extremality of `G_{R5}` in `SAC_7 ⊇ QEC_7 ⊇ HEC_7`):**
Connects the concrete 8-vertex RT graph `r5Graph7` (`G_{R5}^{(7)}`) directly to full 7-party
extremality:
1. `(fun X => (r5Graph7.entropy X : ℚ))` belongs to `SAC_7` (via `graph_entropy_satisfies_purified_sa`)
   and its active 5-party restriction equals `r5Vec` (matching HC2019 Ray 9 under `[0,1,2,3,5,4]`),
2. Any decomposition `S1 + S2 = r5Graph7.entropy` in `SAC_7` (hence in `QEC_7` or `HEC_7`)
   is strictly proportional across ALL `2^8 = 256` subsets `X ⊆ Fin 8`:
   `S1 X = S1 {0} * r5Graph7.entropy X` and `S2 X = S2 {0} * r5Graph7.entropy X`. -/
theorem r5_extreme_in_sac7 (S1 S2 : Finset (Fin 8) → ℚ)
    (h1 : SatisfiesPurifiedSA S1) (h2 : SatisfiesPurifiedSA S2)
    (hsum : ∀ X : Finset (Fin 8), S1 X + S2 X = (r5Graph7.entropy X : ℚ)) :
    (∀ X : Finset (Fin 8), S1 X = S1 {0} * (r5Graph7.entropy X : ℚ)) ∧
    (∀ X : Finset (Fin 8), S2 X = S2 {0} * (r5Graph7.entropy X : ℚ)) := by
  have hzero := r5Graph7_zero_parties
  have h1_3 : S1 {3} = 0 := by
    have hs := hsum {3}; rw [hzero.1] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {3}, h2.2.1 {3}]
  have h2_3 : S2 {3} = 0 := by
    have hs := hsum {3}; rw [hzero.1] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {3}, h2.2.1 {3}]
  have h1_5 : S1 {5} = 0 := by
    have hs := hsum {5}; rw [hzero.2] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {5}, h2.2.1 {5}]
  have h2_5 : S2 {5} = 0 := by
    have hs := hsum {5}; rw [hzero.2] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {5}, h2.2.1 {5}]
  let T1 : Finset (Fin 6) → ℚ := fun Y => S1 (lift5to7 Y)
  let T2 : Finset (Fin 6) → ℚ := fun Y => S2 (lift5to7 Y)
  have hT1 : SatisfiesPurifiedSA T1 := restrict_satisfies_purified_sa S1 h1 h1_3 h1_5
  have hT2 : SatisfiesPurifiedSA T2 := restrict_satisfies_purified_sa S2 h2 h2_3 h2_5
  have hTsum : ∀ i : Fin 31, T1 (r5Splits i) + T2 (r5Splits i) = r5Vec i := by
    intro i
    dsimp [T1, T2]
    rw [hsum (lift5to7 (r5Splits i)), r5Graph7_entropy_eq_proj, proj7to5_lift5to7,
      r5Graph5_entropy_eq_r5Vec]
  obtain ⟨hT1_prop, hT2_prop⟩ := r5_extreme_in_sac5 T1 T2 hT1 hT2 hTsum
  have hT1_0 : T1 (r5Splits 0) = S1 {0} := by
    have : lift5to7 (r5Splits 0) = ({0} : Finset (Fin 8)) := by decide
    simp [T1, this]
  have hT2_0 : T2 (r5Splits 0) = S2 {0} := by
    have : lift5to7 (r5Splits 0) = ({0} : Finset (Fin 8)) := by decide
    simp [T2, this]
  let g5 : Finset (Fin 6) → ℚ := fun Y => (r5Graph5.entropy Y : ℚ)
  have hG5 : SatisfiesPurifiedSA g5 := graph_entropy_satisfies_purified_sa r5Graph5
  have hT1_all : ∀ Y : Finset (Fin 6), T1 Y = S1 {0} * g5 Y := by
    intro Y
    rcases r5Splits_covers_all_fin6 Y with rfl | rfl | ⟨i, rfl | hc⟩
    · rw [hT1.1, hG5.1, mul_zero]
    · have hu : (Finset.univ : Finset (Fin 6)) = Finset.univ \ ∅ := by simp
      rw [hu, hT1.2.2.1, hG5.2.2.1, hT1.1, hG5.1, mul_zero]
    · rw [hT1_prop i, hT1_0]; dsimp [g5]; rw [r5Graph5_entropy_eq_r5Vec]
    · rw [← hT1.2.2.1 Y, ← hG5.2.2.1 Y, hc, hT1_prop i, hT1_0]; dsimp [g5]; rw [r5Graph5_entropy_eq_r5Vec]
  have hT2_all : ∀ Y : Finset (Fin 6), T2 Y = S2 {0} * g5 Y := by
    intro Y
    rcases r5Splits_covers_all_fin6 Y with rfl | rfl | ⟨i, rfl | hc⟩
    · rw [hT2.1, hG5.1, mul_zero]
    · have hu : (Finset.univ : Finset (Fin 6)) = Finset.univ \ ∅ := by simp
      rw [hu, hT2.2.2.1, hG5.2.2.1, hT2.1, hG5.1, mul_zero]
    · rw [hT2_prop i, hT2_0]; dsimp [g5]; rw [r5Graph5_entropy_eq_r5Vec]
    · rw [← hT2.2.2.1 Y, ← hG5.2.2.1 Y, hc, hT2_prop i, hT2_0]; dsimp [g5]; rw [r5Graph5_entropy_eq_r5Vec]
  constructor
  · intro X
    rw [eval_eq_lift_proj S1 h1 h1_3 h1_5 X, r5Graph7_entropy_eq_proj]
    exact hT1_all (proj7to5 X)
  · intro X
    rw [eval_eq_lift_proj S2 h2 h2_3 h2_5 X, r5Graph7_entropy_eq_proj]
    exact hT2_all (proj7to5 X)

/-- **Direct Holographic Cone Corollary (`HEC_7` Extremality for `ℕ`-weighted RT Graphs):**
If the sum of min-cut entropy vectors of two 7-party holographic graphs `g1, g2` equals
`r5Graph7.entropy`, then each graph's entropy vector is a nonnegative rational multiple of
`r5Graph7.entropy`. -/
theorem r5_extreme_in_rt_graphs7 {t1 b1 t2 b2 : ℕ}
    (g1 : Graph 8 t1 b1 ℕ) (g2 : Graph 8 t2 b2 ℕ)
    (hsum : ∀ X : Finset (Fin 8), g1.entropy X + g2.entropy X = r5Graph7.entropy X) :
    (∀ X : Finset (Fin 8), (g1.entropy X : ℚ) = (g1.entropy {0} : ℚ) * (r5Graph7.entropy X : ℚ)) ∧
    (∀ X : Finset (Fin 8), (g2.entropy X : ℚ) = (g2.entropy {0} : ℚ) * (r5Graph7.entropy X : ℚ)) := by
  refine r5_extreme_in_sac7 (fun X => (g1.entropy X : ℚ)) (fun X => (g2.entropy X : ℚ))
    (graph_entropy_satisfies_purified_sa g1) (graph_entropy_satisfies_purified_sa g2) ?_
  intro X
  exact_mod_cast hsum X

/-- **Exact Saturation of `F_7` by `r5Graph7` (`{F_7 = 0}`, `LHS = RHS = 102`, closes `REV-M1` abstract gap):**
Kernel-verified proof that the 8-vertex, 2-bulk-vertex RT graph `r5Graph7` saturates the 7-party
superbalanced facet `F_7` identically (`∑ α_i S(L_i) = ∑ β_j S(R_j) = 102`). -/
theorem r5Graph7_saturates_f7 :
    (∑ i : Fin 20, F7.alpha i * r5Graph7.entropy (F7.L i)) =
      (∑ j : Fin 24, F7.beta j * r5Graph7.entropy (F7.R j)) ∧
    (∑ i : Fin 20, F7.alpha i * r5Graph7.entropy (F7.L i)) = 102 := by
  decide

/-! ### Continuous `ℝ` / `NNReal` Extension (`SAC_7(ℝ)` & `RTGraph` `HEC_7` Extremality — closes `REV-M2` completely) -/

/-- Purified subadditivity cone `SAC_m(ℝ)` over `ℝ` (containing continuous `QEC_m` and `HEC_m`). -/
def SatisfiesPurifiedSAReal {m : ℕ} (S : Finset (Fin m) → ℝ) : Prop :=
  S ∅ = 0 ∧ (∀ X, 0 ≤ S X) ∧ (∀ X, S (Finset.univ \ X) = S X) ∧
  (∀ X Y, Disjoint X Y → S (X ∪ Y) ≤ S X + S Y)

private lemma cutWeight_union_le_nnreal {p t b : ℕ} (g : RTGraph p t b)
    (X Y : Finset (Fin p)) (B1 B2 : Finset (Fin b)) :
    g.cutWeight (X ∪ Y) (B1 ∪ B2) ≤ g.cutWeight X B1 + g.cutWeight Y B2 := by
  unfold Graph.cutWeight
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hedge :
        (if g.side (X ∪ Y) (B1 ∪ B2) e.left = g.side (X ∪ Y) (B1 ∪ B2) e.right then (0 : NNReal) else e.weight) ≤
        (if g.side X B1 e.left = g.side X B1 e.right then (0 : NNReal) else e.weight) +
        (if g.side Y B2 e.left = g.side Y B2 e.right then (0 : NNReal) else e.weight) := by
      rw [side_union, side_union]
      cases g.side X B1 e.left <;> cases g.side X B1 e.right <;>
        cases g.side Y B2 e.left <;> cases g.side Y B2 e.right <;> simp
    calc
      (if g.side (X ∪ Y) (B1 ∪ B2) e.left = g.side (X ∪ Y) (B1 ∪ B2) e.right then (0 : NNReal) else e.weight) +
        (es.map fun e => if g.side (X ∪ Y) (B1 ∪ B2) e.left = g.side (X ∪ Y) (B1 ∪ B2) e.right then (0 : NNReal) else e.weight).sum
        ≤ ((if g.side X B1 e.left = g.side X B1 e.right then (0 : NNReal) else e.weight) +
           (if g.side Y B2 e.left = g.side Y B2 e.right then (0 : NNReal) else e.weight)) +
          ((es.map fun e => if g.side X B1 e.left = g.side X B1 e.right then (0 : NNReal) else e.weight).sum +
           (es.map fun e => if g.side Y B2 e.left = g.side Y B2 e.right then (0 : NNReal) else e.weight).sum) :=
          add_le_add hedge ih
      _ = ((if g.side X B1 e.left = g.side X B1 e.right then (0 : NNReal) else e.weight) +
           (es.map fun e => if g.side X B1 e.left = g.side X B1 e.right then (0 : NNReal) else e.weight).sum) +
          ((if g.side Y B2 e.left = g.side Y B2 e.right then (0 : NNReal) else e.weight) +
           (es.map fun e => if g.side Y B2 e.left = g.side Y B2 e.right then (0 : NNReal) else e.weight).sum) :=
          add_add_add_comm _ _ _ _

/-- **General Continuous Inclusion `HEC_m ⊆ SAC_m(ℝ)`:**
The min-cut entropy vector of ANY continuous `NNReal`-weighted `RTGraph p t b` lies in `SAC_m(ℝ)`. -/
theorem rtGraph_entropy_satisfies_purified_sa {p t b : ℕ} (g : RTGraph p t b) :
    SatisfiesPurifiedSAReal (fun X : Finset (Fin p) => (g.entropy X : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hcut0 : g.cutWeight ∅ ∅ = 0 := by
      unfold Graph.cutWeight
      induction g.edges with
      | nil => simp
      | cons e es ih =>
        have hs : ∀ v, g.side ∅ ∅ v = false := by
          intro v; cases v <;> simp [Graph.side]
        simp [hs]
    have hle : g.entropy ∅ ≤ 0 := by simpa [hcut0] using g.entropy_le_cut ∅ ∅
    have h0 : g.entropy ∅ = 0 := le_antisymm hle (NNReal.coe_le_coe.mp (NNReal.coe_nonneg _))
    simp [h0]
  · intro X; exact NNReal.coe_nonneg _
  · intro X
    dsimp only
    have hcompl : Finset.univ \ X = Xᶜ := by ext a; simp
    rw [hcompl, g.entropy_compl]
  · intro X Y _
    dsimp only
    obtain ⟨B1, hB1⟩ := g.exists_min_cut X
    obtain ⟨B2, hB2⟩ := g.exists_min_cut Y
    have hnn : g.entropy (X ∪ Y) ≤ g.entropy X + g.entropy Y := by
      calc g.entropy (X ∪ Y)
          ≤ g.cutWeight (X ∪ Y) (B1 ∪ B2) := g.entropy_le_cut (X ∪ Y) (B1 ∪ B2)
        _ ≤ g.cutWeight X B1 + g.cutWeight Y B2 := cutWeight_union_le_nnreal g X Y B1 B2
        _ = g.entropy X + g.entropy Y := by rw [hB1, hB2]
    exact_mod_cast hnn

private lemma r5RTGraph7_cutWeight_eq (X : Finset (Fin 8)) (B : Finset (Fin 2)) :
    r5RTGraph7.cutWeight X B = (r5Graph7.cutWeight X B : NNReal) := by
  have hs : ∀ v, r5RTGraph7.side X B v = r5Graph7.side X B v := fun v => by cases v <;> rfl
  unfold Graph.cutWeight
  have hmap : ∀ es : List (Edge 8 2 ℕ),
      ((es.map fun e => (⟨e.left, e.right, (e.weight : NNReal)⟩ : Edge 8 2 NNReal)).map fun e =>
        if r5RTGraph7.side X B e.left = r5RTGraph7.side X B e.right then (0 : NNReal) else e.weight).sum =
      (((es.map fun e =>
        if r5Graph7.side X B e.left = r5Graph7.side X B e.right then (0 : ℕ) else e.weight).sum : ℕ) : NNReal) := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [ih, hs, hs]
      congr 1
      split_ifs <;> simp
  exact hmap r5Graph7.edges

/-- Exact min-cut equality between `r5RTGraph7 : RTGraph 8 8 2` and `r5Graph7 : Graph 8 8 2 ℕ`. -/
theorem r5RTGraph7_entropy_eq (X : Finset (Fin 8)) :
    r5RTGraph7.entropy X = (r5Graph7.entropy X : NNReal) := by
  apply le_antisymm
  · obtain ⟨B, hB⟩ := r5Graph7.exists_min_cut X
    calc r5RTGraph7.entropy X ≤ r5RTGraph7.cutWeight X B := r5RTGraph7.entropy_le_cut X B
      _ = (r5Graph7.cutWeight X B : NNReal) := r5RTGraph7_cutWeight_eq X B
      _ = (r5Graph7.entropy X : NNReal) := by rw [hB]
  · obtain ⟨B, hB⟩ := r5RTGraph7.exists_min_cut X
    rw [← hB, r5RTGraph7_cutWeight_eq X B]
    exact_mod_cast r5Graph7.entropy_le_cut X B

private lemma purified_sa_real_zero_party_decouples {m : ℕ} (S : Finset (Fin m) → ℝ)
    (hS : SatisfiesPurifiedSAReal S) (p : Fin m) (hp0 : S {p} = 0) (X : Finset (Fin m)) :
    S (insert p X) = S X := by
  by_cases hmem : p ∈ X
  · rw [Finset.insert_eq_of_mem hmem]
  · have hdisj1 : Disjoint X {p} := by simp [hmem]
    have hle1 : S (insert p X) ≤ S X := by
      have h1 := hS.2.2.2 X {p} hdisj1
      rw [Finset.union_singleton, hp0, add_zero] at h1
      exact h1
    have hdisj2 : Disjoint (Finset.univ \ insert p X) {p} := by
      rw [Finset.disjoint_singleton_right]; simp
    have hunion : (Finset.univ \ insert p X) ∪ {p} = Finset.univ \ X := by
      ext y
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or]
      by_cases hyp : y = p
      · subst hyp; simp [hmem]
      · simp [hyp]
    have hle2 : S X ≤ S (insert p X) := by
      have h2 := hS.2.2.2 (Finset.univ \ insert p X) {p} hdisj2
      rw [hunion, hS.2.2.1 X, hS.2.2.1 (insert p X), hp0, add_zero] at h2
      exact h2
    linarith

private lemma r5_NM_eq_twoI_c01 (i k : Fin 30) :
    (∑ r : Fin 30, r5MatN i r * r5MatM r k) = if i = k then 2 else 0 := by
  revert i k; decide

private lemma r5_vecZ_tight_c01 (r : Fin 30) :
    r5VecZ.getD (r5SAIdx r).1.val 0 + r5VecZ.getD (r5SAIdx r).2.1.val 0 =
      r5VecZ.getD (r5SAIdx r).2.2.val 0 := by
  revert r; decide

private lemma r5_pairs_disjoint_c01 (r : Fin 30) :
    Disjoint (r5SAPairs r).1 (r5SAPairs r).2 := by
  revert r; decide

private lemma r5_pairs_match_idx_c01 (r : Fin 30) :
    ((r5SAPairs r).1 = r5Splits (r5SAIdx r).1 ∨ Finset.univ \ (r5SAPairs r).1 = r5Splits (r5SAIdx r).1) ∧
    ((r5SAPairs r).2 = r5Splits (r5SAIdx r).2.1 ∨ Finset.univ \ (r5SAPairs r).2 = r5Splits (r5SAIdx r).2.1) ∧
    (((r5SAPairs r).1 ∪ (r5SAPairs r).2) = r5Splits (r5SAIdx r).2.2 ∨
      Finset.univ \ ((r5SAPairs r).1 ∪ (r5SAPairs r).2) = r5Splits (r5SAIdx r).2.2) := by
  revert r; decide

private lemma sa_real_eval_norm {S : Finset (Fin 6) → ℝ} (hS : SatisfiesPurifiedSAReal S)
    {X Y : Finset (Fin 6)} (h : X = Y ∨ Finset.univ \ X = Y) : S X = S Y := by
  rcases h with rfl | hcomp
  · rfl
  · rw [← hS.2.2.1 X, hcomp]

private lemma r5_extreme_in_sac5_real (S1 S2 : Finset (Fin 6) → ℝ)
    (h1 : SatisfiesPurifiedSAReal S1) (h2 : SatisfiesPurifiedSAReal S2)
    (hsum : ∀ i : Fin 31, S1 (r5Splits i) + S2 (r5Splits i) = (r5Vec i : ℝ)) :
    (∀ i : Fin 31, S1 (r5Splits i) = S1 (r5Splits 0) * (r5Vec i : ℝ)) ∧
    (∀ i : Fin 31, S2 (r5Splits i) = S2 (r5Splits 0) * (r5Vec i : ℝ)) := by
  have hvec_tight : ∀ r : Fin 30,
      (r5Vec (r5SAIdx r).1 : ℝ) + (r5Vec (r5SAIdx r).2.1 : ℝ) = (r5Vec (r5SAIdx r).2.2 : ℝ) := by
    intro r; simp only [r5Vec]; exact_mod_cast r5_vecZ_tight_c01 r
  have hv0 : (r5Vec 0 : ℝ) = 1 := by
    have hq : r5Vec 0 = 1 := by decide
    exact_mod_cast hq
  have heq1 : ∀ r : Fin 30, S1 (r5Splits (r5SAIdx r).1) + S1 (r5Splits (r5SAIdx r).2.1) =
      S1 (r5Splits (r5SAIdx r).2.2) := by
    intro r
    have hm := r5_pairs_match_idx_c01 r
    have hdisj := r5_pairs_disjoint_c01 r
    have hle1 : S1 (r5Splits (r5SAIdx r).2.2) ≤ S1 (r5Splits (r5SAIdx r).1) + S1 (r5Splits (r5SAIdx r).2.1) := by
      rw [← sa_real_eval_norm h1 hm.1, ← sa_real_eval_norm h1 hm.2.1, ← sa_real_eval_norm h1 hm.2.2]
      exact h1.2.2.2 _ _ hdisj
    have hle2 : S2 (r5Splits (r5SAIdx r).2.2) ≤ S2 (r5Splits (r5SAIdx r).1) + S2 (r5Splits (r5SAIdx r).2.1) := by
      rw [← sa_real_eval_norm h2 hm.1, ← sa_real_eval_norm h2 hm.2.1, ← sa_real_eval_norm h2 hm.2.2]
      exact h2.2.2.2 _ _ hdisj
    have ht := hvec_tight r
    have hs1 := hsum (r5SAIdx r).1
    have hs2 := hsum (r5SAIdx r).2.1
    have hs3 := hsum (r5SAIdx r).2.2
    linarith
  let d : Fin 30 → ℝ := fun k => S1 (r5Splits k.succ) - S1 (r5Splits 0) * (r5Vec k.succ : ℝ)
  have hd_row : ∀ r : Fin 30, (∑ k : Fin 30, (r5MatM r k : ℝ) * d k) = 0 := by
    intro r
    have hpick : ∀ (j : Fin 31),
        (∑ k : Fin 30, (if j = k.succ then (1 : ℝ) else 0) * d k) =
          S1 (r5Splits j) - S1 (r5Splits 0) * (r5Vec j : ℝ) := by
      intro j
      refine Fin.cases ?_ ?_ j
      · simp [(Fin.succ_ne_zero _).symm, hv0]
      · intro k0
        simp only [Fin.succ_inj]
        rw [Finset.sum_eq_single k0]
        · simp [d]
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
    have hsum_eq : (∑ k : Fin 30, (r5MatM r k : ℝ) * d k) =
        (∑ k : Fin 30, (if (r5SAIdx r).1 = k.succ then (1 : ℝ) else 0) * d k) +
        (∑ k : Fin 30, (if (r5SAIdx r).2.1 = k.succ then (1 : ℝ) else 0) * d k) -
        (∑ k : Fin 30, (if (r5SAIdx r).2.2 = k.succ then (1 : ℝ) else 0) * d k) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [r5MatM, Int.cast_sub, Int.cast_add]
      split_ifs <;> ring
    rw [hsum_eq, hpick, hpick, hpick]
    have ht := hvec_tight r
    have he := heq1 r
    have htmul : S1 (r5Splits 0) * (r5Vec (r5SAIdx r).1 : ℝ) + S1 (r5Splits 0) * (r5Vec (r5SAIdx r).2.1 : ℝ) =
        S1 (r5Splits 0) * (r5Vec (r5SAIdx r).2.2 : ℝ) := by rw [← mul_add, ht]
    linarith
  have hS1 : ∀ i : Fin 31, S1 (r5Splits i) = S1 (r5Splits 0) * (r5Vec i : ℝ) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [hv0, mul_one]
    · intro k0
      have hzero : (2 : ℝ) * d k0 = 0 := by
        calc (2 : ℝ) * d k0
            = ∑ k : Fin 30, ((if k0 = k then (2 : ℤ) else 0 : ℤ) : ℝ) * d k := by
              rw [Finset.sum_eq_single k0]
              · simp
              · intro b _ hb; simp [hb.symm]
              · intro hmem; exact (hmem (Finset.mem_univ k0)).elim
          _ = ∑ k : Fin 30, (∑ r : Fin 30, (r5MatN k0 r : ℝ) * (r5MatM r k : ℝ)) * d k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              have hnm := r5_NM_eq_twoI_c01 k0 k
              exact_mod_cast hnm.symm
          _ = ∑ r : Fin 30, (r5MatN k0 r : ℝ) * (∑ k : Fin 30, (r5MatM r k : ℝ) * d k) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = 0 := by
              refine Finset.sum_eq_zero fun r _ => ?_
              rw [hd_row r, mul_zero]
      have hdk : d k0 = 0 := by linarith
      dsimp [d] at hdk
      linarith
  refine ⟨hS1, fun i => ?_⟩
  have hs := hsum i
  have h1i := hS1 i
  have hs0 := hsum 0
  rw [hv0] at hs0
  have hmul : (S1 (r5Splits 0) + S2 (r5Splits 0)) * (r5Vec i : ℝ) = (r5Vec i : ℝ) := by rw [hs0, one_mul]
  rw [add_mul] at hmul
  linarith

private lemma restrict_satisfies_purified_sa_real (S : Finset (Fin 8) → ℝ)
    (hS : SatisfiesPurifiedSAReal S) (h3 : S {3} = 0) (h5 : S {5} = 0) :
    SatisfiesPurifiedSAReal (fun Y : Finset (Fin 6) => S (lift5to7 Y)) := by
  have hdec3 := purified_sa_real_zero_party_decouples S hS 3 h3
  have hdec5 := purified_sa_real_zero_party_decouples S hS 5 h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lift5to7, hS.1]
  · intro Y; exact hS.2.1 _
  · intro Y
    dsimp only
    have hcompl := lift5to7_compl_eq Y
    have h1 : S (Finset.univ \ lift5to7 Y) = S (lift5to7 Y) := hS.2.2.1 (lift5to7 Y)
    rw [hcompl] at h1
    have h2 : lift5to7 (Finset.univ \ Y) ∪ ({3, 5} : Finset (Fin 8)) =
        insert 3 (insert 5 (lift5to7 (Finset.univ \ Y))) := by
      ext x; simp [Finset.mem_insert]
    rw [h2, hdec3, hdec5] at h1
    exact h1
  · intro Y1 Y2 hdisj
    dsimp only
    have hdisj' : Disjoint (lift5to7 Y1) (lift5to7 Y2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [lift5to7, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨a, ha, rfl⟩
      rcases hx2 with ⟨b, hb, hab⟩
      have heq := embed5to7_injective hab
      subst heq
      exact Finset.disjoint_left.mp hdisj ha hb
    have hunion : lift5to7 (Y1 ∪ Y2) = lift5to7 Y1 ∪ lift5to7 Y2 := by
      simp [lift5to7, Finset.image_union]
    rw [hunion]
    exact hS.2.2.2 _ _ hdisj'

private lemma eval_eq_lift_proj_real (S : Finset (Fin 8) → ℝ)
    (hS : SatisfiesPurifiedSAReal S) (h3 : S {3} = 0) (h5 : S {5} = 0) (X : Finset (Fin 8)) :
    S X = S (lift5to7 (proj7to5 X)) := by
  have hdec3 := purified_sa_real_zero_party_decouples S hS 3 h3
  have hdec5 := purified_sa_real_zero_party_decouples S hS 5 h5
  have hset : insert 3 (insert 5 X) = insert 3 (insert 5 (lift5to7 (proj7to5 X))) := by
    ext x
    simp only [Finset.mem_insert]
    fin_cases x
    · change (_ ∨ _ ∨ embed5to7 0 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 0 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · change (_ ∨ _ ∨ embed5to7 4 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 4 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · change (_ ∨ _ ∨ embed5to7 1 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 1 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · simp
    · change (_ ∨ _ ∨ embed5to7 2 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 2 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · simp
    · change (_ ∨ _ ∨ embed5to7 3 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 3 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
    · change (_ ∨ _ ∨ embed5to7 5 ∈ X) ↔ (_ ∨ _ ∨ embed5to7 5 ∈ lift5to7 (proj7to5 X)); simp [mem_lift5to7_iff, proj7to5]
  calc S X = S (insert 3 (insert 5 X)) := by rw [hdec3, hdec5]
    _ = S (insert 3 (insert 5 (lift5to7 (proj7to5 X)))) := by rw [hset]
    _ = S (lift5to7 (proj7to5 X)) := by rw [hdec3, hdec5]

/-- **Continuous Real Cone Extremality (`SAC_7(ℝ) ⊇ QEC_7(ℝ) ⊇ HEC_7(ℝ)` — closes `REV-M2` over `ℝ`):**
Any continuous real decomposition `S1 + S2 = r5RTGraph7.entropy` in `SAC_7(ℝ)` is strictly
proportional across all `2^8 = 256` subsets of `Fin 8`. -/
theorem r5_extreme_in_sac7_real (S1 S2 : Finset (Fin 8) → ℝ)
    (h1 : SatisfiesPurifiedSAReal S1) (h2 : SatisfiesPurifiedSAReal S2)
    (hsum : ∀ X : Finset (Fin 8), S1 X + S2 X = (r5RTGraph7.entropy X : ℝ)) :
    (∀ X : Finset (Fin 8), S1 X = S1 {0} * (r5RTGraph7.entropy X : ℝ)) ∧
    (∀ X : Finset (Fin 8), S2 X = S2 {0} * (r5RTGraph7.entropy X : ℝ)) := by
  have hsum_nat : ∀ X : Finset (Fin 8), S1 X + S2 X = (r5Graph7.entropy X : ℝ) := by
    intro X; rw [hsum X, r5RTGraph7_entropy_eq X, NNReal.coe_natCast]
  have hzero := r5Graph7_zero_parties
  have h1_3 : S1 {3} = 0 := by
    have hs := hsum_nat {3}; rw [hzero.1] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {3}, h2.2.1 {3}]
  have h2_3 : S2 {3} = 0 := by
    have hs := hsum_nat {3}; rw [hzero.1] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {3}, h2.2.1 {3}]
  have h1_5 : S1 {5} = 0 := by
    have hs := hsum_nat {5}; rw [hzero.2] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {5}, h2.2.1 {5}]
  have h2_5 : S2 {5} = 0 := by
    have hs := hsum_nat {5}; rw [hzero.2] at hs; simp only [Nat.cast_zero] at hs
    linarith [h1.2.1 {5}, h2.2.1 {5}]
  let T1 : Finset (Fin 6) → ℝ := fun Y => S1 (lift5to7 Y)
  let T2 : Finset (Fin 6) → ℝ := fun Y => S2 (lift5to7 Y)
  have hT1 : SatisfiesPurifiedSAReal T1 := restrict_satisfies_purified_sa_real S1 h1 h1_3 h1_5
  have hT2 : SatisfiesPurifiedSAReal T2 := restrict_satisfies_purified_sa_real S2 h2 h2_3 h2_5
  have hTsum : ∀ i : Fin 31, T1 (r5Splits i) + T2 (r5Splits i) = (r5Vec i : ℝ) := by
    intro i
    dsimp [T1, T2]
    rw [hsum_nat (lift5to7 (r5Splits i)), r5Graph7_entropy_eq_proj, proj7to5_lift5to7]
    have hq := r5Graph5_entropy_eq_r5Vec i
    exact_mod_cast hq
  obtain ⟨hT1_prop, hT2_prop⟩ := r5_extreme_in_sac5_real T1 T2 hT1 hT2 hTsum
  have hT1_0 : T1 (r5Splits 0) = S1 {0} := by
    have : lift5to7 (r5Splits 0) = ({0} : Finset (Fin 8)) := by decide
    simp [T1, this]
  have hT2_0 : T2 (r5Splits 0) = S2 {0} := by
    have : lift5to7 (r5Splits 0) = ({0} : Finset (Fin 8)) := by decide
    simp [T2, this]
  let g5 : Finset (Fin 6) → ℝ := fun Y => (r5Graph5.entropy Y : ℝ)
  have hG5 : SatisfiesPurifiedSAReal g5 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [g5]
      have h0 : r5Graph5.entropy ∅ = 0 := by decide
      rw [h0]; simp
    · intro Y; exact Nat.cast_nonneg _
    · intro Y
      dsimp [g5]
      have hcompl : Finset.univ \ Y = Yᶜ := by ext a; simp
      rw [hcompl, r5Graph5.entropy_compl]
    · intro Y1 Y2 _
      dsimp [g5]
      obtain ⟨B1, hB1⟩ := r5Graph5.exists_min_cut Y1
      obtain ⟨B2, hB2⟩ := r5Graph5.exists_min_cut Y2
      have hnat : r5Graph5.entropy (Y1 ∪ Y2) ≤ r5Graph5.entropy Y1 + r5Graph5.entropy Y2 := by
        calc r5Graph5.entropy (Y1 ∪ Y2)
            ≤ r5Graph5.cutWeight (Y1 ∪ Y2) (B1 ∪ B2) := r5Graph5.entropy_le_cut (Y1 ∪ Y2) (B1 ∪ B2)
          _ ≤ r5Graph5.cutWeight Y1 B1 + r5Graph5.cutWeight Y2 B2 := cutWeight_union_le r5Graph5 Y1 Y2 B1 B2
          _ = r5Graph5.entropy Y1 + r5Graph5.entropy Y2 := by rw [hB1, hB2]
      exact_mod_cast hnat
  have hg5_vec : ∀ i : Fin 31, g5 (r5Splits i) = (r5Vec i : ℝ) := by
    intro i; dsimp [g5]; exact_mod_cast r5Graph5_entropy_eq_r5Vec i
  have hT1_all : ∀ Y : Finset (Fin 6), T1 Y = S1 {0} * g5 Y := by
    intro Y
    rcases r5Splits_covers_all_fin6 Y with rfl | rfl | ⟨i, rfl | hc⟩
    · rw [hT1.1, hG5.1, mul_zero]
    · have hu : (Finset.univ : Finset (Fin 6)) = Finset.univ \ ∅ := by simp
      rw [hu, hT1.2.2.1, hG5.2.2.1, hT1.1, hG5.1, mul_zero]
    · rw [hT1_prop i, hT1_0, hg5_vec]
    · rw [← hT1.2.2.1 Y, ← hG5.2.2.1 Y, hc, hT1_prop i, hT1_0, hg5_vec]
  have hT2_all : ∀ Y : Finset (Fin 6), T2 Y = S2 {0} * g5 Y := by
    intro Y
    rcases r5Splits_covers_all_fin6 Y with rfl | rfl | ⟨i, rfl | hc⟩
    · rw [hT2.1, hG5.1, mul_zero]
    · have hu : (Finset.univ : Finset (Fin 6)) = Finset.univ \ ∅ := by simp
      rw [hu, hT2.2.2.1, hG5.2.2.1, hT2.1, hG5.1, mul_zero]
    · rw [hT2_prop i, hT2_0, hg5_vec]
    · rw [← hT2.2.2.1 Y, ← hG5.2.2.1 Y, hc, hT2_prop i, hT2_0, hg5_vec]
  constructor
  · intro X
    rw [eval_eq_lift_proj_real S1 h1 h1_3 h1_5 X, r5RTGraph7_entropy_eq X, NNReal.coe_natCast,
      r5Graph7_entropy_eq_proj]
    exact hT1_all (proj7to5 X)
  · intro X
    rw [eval_eq_lift_proj_real S2 h2 h2_3 h2_5 X, r5RTGraph7_entropy_eq X, NNReal.coe_natCast,
      r5Graph7_entropy_eq_proj]
    exact hT2_all (proj7to5 X)

/-- **Full Continuous Holographic Cone Extremality (`HEC_7` over `NNReal` `RTGraph`):**
For ANY two continuous `NNReal`-weighted 7-party holographic RT graphs `g1, g2`, if
`g1.entropy X + g2.entropy X = r5RTGraph7.entropy X` for all `X ⊆ Fin 8`, then each graph's
entropy vector is a nonnegative real multiple of `r5RTGraph7.entropy`. -/
theorem r5_extreme_in_rt_graphs7_nnreal {t1 b1 t2 b2 : ℕ}
    (g1 : RTGraph 8 t1 b1) (g2 : RTGraph 8 t2 b2)
    (hsum : ∀ X : Finset (Fin 8), g1.entropy X + g2.entropy X = r5RTGraph7.entropy X) :
    (∀ X : Finset (Fin 8), g1.entropy X = g1.entropy {0} * r5RTGraph7.entropy X) ∧
    (∀ X : Finset (Fin 8), g2.entropy X = g2.entropy {0} * r5RTGraph7.entropy X) := by
  have hreal := r5_extreme_in_sac7_real
    (fun X => (g1.entropy X : ℝ)) (fun X => (g2.entropy X : ℝ))
    (rtGraph_entropy_satisfies_purified_sa g1)
    (rtGraph_entropy_satisfies_purified_sa g2)
    (fun X => by exact_mod_cast hsum X)
  exact ⟨fun X => NNReal.coe_injective (by simpa using hreal.1 X),
         fun X => NNReal.coe_injective (by simpa using hreal.2 X)⟩

end R5GraphAndHEC7

end Emergence.Consolidation01Closures
