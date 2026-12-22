module
public import Emergence.F7
public import Emergence.Cube
import Mathlib.Data.Nat.Bitwise

/-! Lane-width parameterized SWAR packed checks for F7 count tables, plus an algebraic
hypercube block-layout theorem for any block size 2^B (B ≤ 20).

For any payload bit-width `bits : ℕ`:
- `limit bits    = 2^bits`        (every count decoded mod 2^bits)
- `guardBit bits = 2^(bits + 6)`  (since 24 * (2^bits + 2^bits) = 48 * 2^bits < 64 * 2^bits)
- `radix bits    = 2^(bits + 7)`  (full lane stride in bits)

Specializations:
- `bits = 4`  (11-bit lanes): covers U at height 4 (max entry 8 < 16).
- `bits = 52` (59-bit lanes): covers H' = 1,376,118,149,403,459 and E' (max entry 2*H' < 2^52).
- `bits = 67` (74-bit lanes): matches Emergence.F7Packed for H = 24,702,016,539,880,407,531.
-/
@[expose] public section
namespace Emergence.F7PackedGen
open Counts

def limit (bits : ℕ) : ℕ := 2 ^ bits
def guardBit (bits : ℕ) : ℕ := 2 ^ (bits + 6)
def radix (bits : ℕ) : ℕ := 2 ^ (bits + 7)

theorem limit_lt_guardBit (bits : ℕ) : limit bits < guardBit bits :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem guardBit_lt_radix (bits : ℕ) : guardBit bits < radix bits :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem limit_lt_radix (bits : ℕ) : limit bits < radix bits :=
  (limit_lt_guardBit bits).trans (guardBit_lt_radix bits)

theorem two_le_radix (bits : ℕ) : 2 ≤ radix bits := by
  unfold radix
  have h : 2 ^ 1 ≤ 2 ^ (bits + 7) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using h

theorem one_le_radix_sub_one (bits : ℕ) : 1 ≤ radix bits - 1 := by
  have := two_le_radix bits; omega

def pack (bits n : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i, f i * radix bits ^ i.val
def lane (bits x i : ℕ) : ℕ := x / radix bits ^ i % radix bits
def readCount (bits x i : ℕ) : ℕ := lane bits x i % limit bits

def repeatOne (bits n : ℕ) : ℕ := ((1 <<< ((bits + 7) * n)) - 1) / (radix bits - 1)
def guards (bits n : ℕ) : ℕ := repeatOne bits n * guardBit bits
def clean (bits n x : ℕ) : ℕ := x &&& (repeatOne bits n * (limit bits - 1))

def posPart (bits g x y : ℕ) : ℕ :=
  let d := g + x - y
  let t := d &&& g
  d &&& (t - (t >>> (bits + 6)))

def absDiff (bits n x y : ℕ) : ℕ :=
  let a := clean bits n x
  let b := clean bits n y
  let g := guards bits n
  posPart bits g a b + posPart bits g b a

def total : (d : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d + 1, f => f 0 + total d (fun i => f i.succ)

abbrev Block := Fin 24 → ℕ
def decode (bits : ℕ) (x : Block) (i : ℕ) : Fin 24 → ℕ := fun j => readCount bits (x j) i
def cost (bits n : ℕ) (x y : Block) : ℕ :=
  total 24 fun j => absDiff bits n (x j) (y j)
def flags (bits n b : ℕ) (x y : Block) : ℕ :=
  (guards bits n + repeatOne bits n * b - cost bits n x y) &&& guards bits n
def passes (bits n b : ℕ) (x y : Block) : Bool :=
  Nat.beq (flags bits n b x y) (guards bits n)
def selected (bits n b mask : ℕ) (x y : Block) : Bool :=
  Nat.beq (flags bits n b x y &&& mask) mask
def shift (bits : ℕ) (x : Block) (s : ℕ) : Block :=
  fun j => x j >>> ((bits + 7) * s)
def boxOK (bits n cap z : ℕ) : Bool :=
  Nat.beq ((guards bits n + repeatOne bits n * cap - clean bits n z) &&& guards bits n) (guards bits n)

private theorem pack_succ {bits n : ℕ} (f : Fin (n + 1) → ℕ) :
    pack bits (n + 1) f = f 0 + radix bits * pack bits n (fun i => f i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (Nat.mul_assoc _ _ _).symm.trans (Nat.mul_comm _ _)

private theorem pack_add {bits n : ℕ} (f g : Fin n → ℕ) :
    pack bits n (f + g) = pack bits n f + pack bits n g := by
  simp only [pack, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

private theorem pack_sub {bits n : ℕ} {f g : Fin n → ℕ} (h : ∀ i, g i ≤ f i) :
    pack bits n f - pack bits n g = pack bits n (f - g) := by
  have eq : (f - g) + g = f := funext fun i => Nat.sub_add_cancel (h i)
  exact Nat.sub_eq_of_eq_add ((congrArg (pack bits n) eq.symm).trans (pack_add _ _))

private theorem pack_mul {bits n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    pack bits n f * a = pack bits n (fun i => f i * a) := by
  simp only [pack, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _

private theorem repeat_eq (bits n : ℕ) : repeatOne bits n = pack bits n (fun _ => 1) := by
  have h1 : 1 ≤ radix bits := (two_le_radix bits).trans' (by decide)
  have h : radix bits ^ n = pack bits n (fun _ => 1) * (radix bits - 1) + 1 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_succ, pow_succ, ih]
      change (_ * (radix bits - 1) + 1) * radix bits =
        (1 + radix bits * pack bits n (fun _ => 1)) * (radix bits - 1) + 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul 1, Nat.one_mul,
        Nat.add_right_comm (radix bits - 1), Nat.sub_add_cancel h1, Nat.add_comm (radix bits),
        Nat.mul_assoc (radix bits), Nat.mul_comm (radix bits)]
  unfold repeatOne
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, ← show radix bits = 2 ^ (bits + 7) from rfl, h,
    Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (one_le_radix_sub_one bits)

private theorem rep_mul (bits n a : ℕ) :
    repeatOne bits n * a = pack bits n (fun _ => a) := by
  rw [repeat_eq, pack_mul]
  simp only [one_mul]

private theorem low {bits n : ℕ} {f : Fin (n + 1) → ℕ} (hf : f 0 < radix bits) :
    pack bits (n + 1) f % radix bits = f 0 ∧
    pack bits (n + 1) f / radix bits = pack bits n (fun i => f i.succ) := by
  have hpos : 0 < radix bits := Nat.two_pow_pos _
  rw [pack_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf,
    Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hf, zero_add]
  exact ⟨rfl, rfl⟩

theorem lane_pack {bits n : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i < radix bits) (i : Fin n) :
    lane bits (pack bits n f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [lane, Fin.val_zero, pow_zero, Nat.div_one] using (low (hf 0)).1
    · rw [lane, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, (low (hf 0)).2]
      exact ih (fun k => hf k.succ) j

private theorem pack_and {bits n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < radix bits) (hg : ∀ i, g i < radix bits) :
    pack bits n f &&& pack bits n g = pack bits n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [← Nat.mod_add_div (pack bits _ f &&& pack bits _ g) (radix bits),
      show radix bits = 2 ^ (bits + 7) from rfl, Nat.and_mod_two_pow, Nat.and_div_two_pow,
      ← show radix bits = 2 ^ (bits + 7) from rfl,
      (low (hf 0)).1, (low (hg 0)).1, (low (hf 0)).2, (low (hg 0)).2,
      ih (fun i => hf i.succ) (fun i => hg i.succ), pack_succ]

private theorem and_mask (bits x n : ℕ) :
    x &&& pack bits n (fun _ => limit bits - 1) = pack bits n (fun i => readCount bits x i.val) := by
  induction n generalizing x with
  | zero => simp [pack]
  | succ n ih =>
    have h : (fun _ : Fin (n + 1) => limit bits - 1) 0 < radix bits :=
      (Nat.sub_le _ _).trans_lt (limit_lt_radix bits)
    rw [← Nat.mod_add_div (x &&& pack bits _ _) (radix bits),
      show radix bits = 2 ^ (bits + 7) from rfl, Nat.and_mod_two_pow, Nat.and_div_two_pow,
      ← show radix bits = 2 ^ (bits + 7) from rfl,
      (low h).1, (low h).2, ih, pack_succ]
    congr 1
    · rw [show limit bits = 2 ^ bits from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [readCount, lane, limit, Fin.val_zero, pow_zero, Nat.div_one]
    · congr 2
      funext j
      rw [readCount, readCount, lane, lane, Fin.val_succ, pow_succ' (radix bits) j.val,
        Nat.div_div_eq_div_mul]

theorem clean_eq (bits n x : ℕ) :
    clean bits n x = pack bits n (fun i => readCount bits x i.val) := by
  rw [clean, rep_mul, and_mask]

private theorem mark {bits x : ℕ} (h : x < radix bits) :
    x &&& guardBit bits = if guardBit bits ≤ x then guardBit bits else 0 := by
  rw [guardBit, Nat.and_two_pow]
  by_cases e : 2 ^ (bits + 6) ≤ x
  · have hlt : x < 2 ^ (bits + 6 + 1) := by simpa [radix, Nat.add_assoc] using h
    rw [ite_eq_left e, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt e hlt]
    exact one_mul _
  · rw [ite_eq_right e, Nat.testBit_lt_two_pow (Nat.lt_of_not_ge e)]
    exact zero_mul _

private theorem delta {bits n : ℕ} {f g : Fin n → ℕ}
    (_hf : ∀ i, f i < guardBit bits) (hg : ∀ i, g i < guardBit bits) :
    guards bits n + pack bits n f - pack bits n g =
      pack bits n (fun i => guardBit bits + f i - g i) := by
  rw [guards, rep_mul, ← pack_add]
  exact pack_sub (f := (fun _ => guardBit bits) + f)
    (fun i => (hg i).le.trans (Nat.le_add_right _ (f i)))

private theorem delta_lt {bits a : ℕ} (ha : a < guardBit bits) (b : ℕ) :
    guardBit bits + a - b < radix bits := by
  have h2 : guardBit bits + guardBit bits = radix bits := by
    simp only [guardBit, radix, ← Nat.two_mul, ← pow_succ']
  exact (Nat.sub_le _ _).trans_lt (by omega)

private theorem delta_mark {bits n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < guardBit bits) (hg : ∀ i, g i < guardBit bits) :
    (guards bits n + pack bits n f - pack bits n g) &&& guards bits n =
      pack bits n (fun i => if g i ≤ f i then guardBit bits else 0) := by
  rw [delta hf hg, guards, rep_mul, pack_and (fun i => delta_lt (hf i) (g i))
    (fun _ => guardBit_lt_radix bits)]
  apply congrArg (pack bits n)
  funext i
  simp only [mark (delta_lt (hf i) (g i)),
    Nat.le_sub_iff_add_le (show g i ≤ guardBit bits + f i from
      (hg i).le.trans (Nat.le_add_right _ _)),
    Nat.add_le_add_iff_left]

private theorem pos_eq {bits n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < guardBit bits) (hg : ∀ i, g i < guardBit bits) :
    posPart bits (guards bits n) (pack bits n f) (pack bits n g) =
      pack bits n (fun i => f i - g i) := by
  let s : Fin n → ℕ := fun i => if g i ≤ f i then 1 else 0
  have scale (a : ℕ) : pack bits n s * a = pack bits n (fun i => if g i ≤ f i then a else 0) := by
    rw [pack_mul]
    simp only [s, ite_mul, one_mul, zero_mul]
  have cut : (pack bits n s * guardBit bits - ((pack bits n s * guardBit bits) >>> (bits + 6))) =
      pack bits n (fun i => if g i ≤ f i then guardBit bits - 1 else 0) := by
    rw [Nat.shiftRight_eq_div_pow, ← show guardBit bits = 2 ^ (bits + 6) from rfl,
      Nat.mul_div_cancel _ (show 0 < guardBit bits from Nat.two_pow_pos _), ← scale (guardBit bits - 1),
      Nat.mul_sub, Nat.mul_one]
  unfold posPart
  dsimp only
  rw [delta_mark hf hg, ← scale, cut, delta hf hg]
  have lt (i : Fin n) : (if g i ≤ f i then guardBit bits - 1 else 0) < radix bits := by
    split
    · exact (Nat.sub_le _ _).trans_lt (guardBit_lt_radix bits)
    · exact Nat.two_pow_pos _
  rw [pack_and (fun i => delta_lt (hf i) (g i)) lt]
  apply congrArg (pack bits n)
  funext i
  by_cases hi : g i ≤ f i
  · rw [ite_eq_left hi, guardBit, Nat.and_two_pow_sub_one_eq_mod, Nat.add_sub_assoc hi,
        Nat.add_mod_left, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (show f i < 2 ^ (bits + 6) from hf i))]
  · rw [ite_eq_right hi, Nat.and_zero, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hi)]

theorem absDiff_eq (bits n x y : ℕ) : absDiff bits n x y =
    pack bits n (fun i => Nat.dist (readCount bits x i.val) (readCount bits y i.val)) := by
  have lt (z : ℕ) (i : Fin n) : readCount bits z i.val < guardBit bits :=
    (Nat.mod_lt _ (Nat.two_pow_pos bits)).trans (limit_lt_guardBit bits)
  unfold absDiff
  dsimp only
  rw [clean_eq, clean_eq, pos_eq (lt x) (lt y), pos_eq (lt y) (lt x), ← pack_add]
  rfl

private theorem total_eq (d : ℕ) (f : Fin d → ℕ) : total d f = ∑ j, f j := by
  induction d with
  | zero => simp [total]
  | succ d ih => rw [total, Fin.sum_univ_succ, ih]

def distances (bits n : ℕ) (x y : Block) (i : Fin n) : ℕ :=
  l1 (decode bits x i.val) (decode bits y i.val)

theorem cost_eq (bits n : ℕ) (x y : Block) :
    cost bits n x y = pack bits n (distances bits n x y) := by
  simp only [cost, total_eq, absDiff_eq, pack, distances, l1, decode, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dist_lt (bits n : ℕ) (x y : Block) (i : Fin n) :
    distances bits n x y i < guardBit bits := by
  have lt (z : Block) (j : Fin 24) : decode bits z i.val j ≤ limit bits :=
    (Nat.mod_lt _ (Nat.two_pow_pos bits)).le
  have hsum : distances bits n x y i ≤ 24 * (limit bits + limit bits) := by
    unfold distances l1
    calc
      ∑ j : Fin 24, Nat.dist (decode bits x i.val j) (decode bits y i.val j)
          ≤ ∑ _ : Fin 24, (limit bits + limit bits) :=
            Finset.sum_le_sum fun j _ => by
              unfold Nat.dist
              exact Nat.add_le_add ((Nat.sub_le _ _).trans (lt x j)) ((Nat.sub_le _ _).trans (lt y j))
      _ = 24 * (limit bits + limit bits) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h48 : 24 * (limit bits + limit bits) < guardBit bits := by
    have hgb : guardBit bits = 64 * limit bits := by
      unfold guardBit limit
      rw [pow_add, Nat.mul_comm]
      rfl
    have hpos : 0 < limit bits := Nat.two_pow_pos bits
    omega
  exact hsum.trans_lt h48

theorem flags_eq {bits n b : ℕ} (hb : b < guardBit bits) (x y : Block) :
    flags bits n b x y = pack bits n (fun i => if distances bits n x y i ≤ b then guardBit bits else 0) := by
  rw [flags, rep_mul, cost_eq]
  exact delta_mark (fun _ => hb) (dist_lt bits n x y)

theorem passes_sound {bits n b : ℕ} {x y : Block} (hb : b < guardBit bits)
    (h : passes bits n b x y = true) (i : Fin n) :
    l1 (decode bits x i.val) (decode bits y i.val) ≤ b := by
  rw [passes, Nat.beq_eq, flags_eq hb, guards, rep_mul] at h
  have hl (j : Fin n) : (if distances bits n x y j ≤ b then guardBit bits else 0) < radix bits := by
    split
    · exact guardBit_lt_radix bits
    · exact Nat.two_pow_pos _
  have e := congrArg (fun z => lane bits z i.val) h
  rw [lane_pack hl, lane_pack (fun _ => guardBit_lt_radix bits)] at e
  by_contra bad
  rw [ite_eq_right (show ¬ distances bits n x y i ≤ b from bad)] at e
  exact (Nat.two_pow_pos (bits + 6)).ne e

theorem selected_sound {bits n b mask : ℕ} {x y : Block} (hb : b < guardBit bits)
    (h : selected bits n b mask x y = true) (i : Fin n) (hi : lane bits mask i.val = guardBit bits) :
    l1 (decode bits x i.val) (decode bits y i.val) ≤ b := by
  rw [selected, Nat.beq_eq, flags_eq hb] at h
  have hl (j : Fin n) : (if distances bits n x y j ≤ b then guardBit bits else 0) < radix bits := by
    split
    · exact guardBit_lt_radix bits
    · exact Nat.two_pow_pos _
  have e := congrArg (fun z => lane bits z i.val) h
  have slot_and (u v t : ℕ) : lane bits (u &&& v) t = lane bits u t &&& lane bits v t := by
    unfold lane radix
    rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rw [slot_and, lane_pack hl, hi] at e
  by_contra bad
  rw [ite_eq_right (show ¬ distances bits n x y i ≤ b from bad), Nat.zero_and] at e
  exact (Nat.two_pow_pos (bits + 6)).ne e

theorem shift_decode (bits : ℕ) (x : Block) (s i : ℕ) :
    decode bits (shift bits x s) i = decode bits x (s + i) := by
  funext j
  simp only [decode, shift, readCount, lane, Nat.shiftRight_eq_div_pow, pow_mul 2 (bits + 7) s,
    Nat.div_div_eq_div_mul, radix]
  rw [← pow_add]

theorem box_sound {bits n cap z : ℕ} (hc : cap < guardBit bits) (h : boxOK bits n cap z = true)
    (i : Fin n) : readCount bits z i.val ≤ cap := by
  have hz (j : Fin n) : readCount bits z j.val < guardBit bits :=
    (Nat.mod_lt _ (Nat.two_pow_pos bits)).trans (limit_lt_guardBit bits)
  rw [boxOK, Nat.beq_eq, rep_mul, clean_eq, delta_mark (fun _ => hc) hz, guards, rep_mul] at h
  have hl (j : Fin n) : (if readCount bits z j.val ≤ cap then guardBit bits else 0) < radix bits := by
    split
    · exact guardBit_lt_radix bits
    · exact Nat.two_pow_pos _
  have e := congrArg (fun w => lane bits w i.val) h
  rw [lane_pack hl, lane_pack (fun _ => guardBit_lt_radix bits)] at e
  by_contra bad
  rw [ite_eq_right bad] at e
  exact (Nat.two_pow_pos (bits + 6)).ne e

/-! Algebraic hypercube block layout for any block size 2^B (B ≤ 20).
Eliminates per-word wiring checks: every incidence condition is proved once symbolically. -/

open F7 Weighted

def toggle (x : X) (i : Fin 20) : X := Function.update x i (!(x i))

def wordNat (x : X) : ℕ := ∑ i : Fin 20, if x i then 2 ^ i.val else 0

private theorem sum_pow_two_lt (m : ℕ) (f : Fin m → Bool) :
    (∑ i : Fin m, if f i then 2 ^ i.val else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih (fun i => f i.castSucc)
    cases f (Fin.last m) <;> simp <;> omega

theorem wordNat_lt (x : X) : wordNat x < 2 ^ 20 := sum_pow_two_lt 20 x

private theorem sum_pow_two_testBit (m : ℕ) (f : Fin m → Bool) (k : Fin m) :
    (∑ i : Fin m, if f i then 2 ^ i.val else 0).testBit k.val = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlow := sum_pow_two_lt m (fun i => f i.castSucc)
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.val_last]
      cases hfl : f (Fin.last m)
      · simp only [Bool.false_eq_true, ite_false, add_zero, Fin.val_castSucc]
        exact Nat.testBit_lt_two_pow hlow
      · simp only [ite_true, Fin.val_castSucc]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlow]
        rfl
    · simp only [Fin.val_castSucc]
      cases hfl : f (Fin.last m)
      · simp only [Bool.false_eq_true, ite_false, add_zero]
        exact ih (fun i => f i.castSucc) j
      · simp only [ite_true, Fin.val_last]
        have hlt : j.val < m := j.isLt
        have hpow_eq : 2 ^ m = 2 ^ j.val * 2 ^ (m - j.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hpow_eq,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos j.val)]
        have h2 : 2 ^ (m - j.val) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
        rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.add_mod, h2, add_zero, Nat.mod_mod]
        have := ih (fun i => f i.castSucc) j
        simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod] using this

theorem wordNat_testBit (x : X) (i : Fin 20) : (wordNat x).testBit i.val = x i :=
  sum_pow_two_testBit 20 x i

theorem wordNat_toggle_of_false (x : X) (i : Fin 20) (h : x i = false) :
    wordNat (toggle x i) = wordNat x + 2 ^ i.val := by
  unfold wordNat toggle
  have h1 := (Finset.add_sum_erase Finset.univ
    (fun j : Fin 20 => if Function.update x i (!x i) j then 2 ^ j.val else 0) (Finset.mem_univ i)).symm
  have h2 := (Finset.add_sum_erase Finset.univ
    (fun j : Fin 20 => if x j then 2 ^ j.val else 0) (Finset.mem_univ i)).symm
  rw [h1, h2]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if Function.update x i (!x i) j then 2 ^ j.val else 0) =
      ∑ j ∈ Finset.univ.erase i, (if x j then 2 ^ j.val else 0) :=
    Finset.sum_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self, h]
  simp [Nat.add_comm]

/-- Fixed source mask for internal axis `i < B` inside a block of `2^B` words:
has `guardBit bits` at every slot `s < 2^B` whose bit `i` is clear. -/
def internalMask (bits B i : ℕ) : ℕ :=
  pack bits (2 ^ B) (fun s : Fin (2 ^ B) => if s.val.testBit i = false then guardBit bits else 0)

theorem lane_internalMask (bits B i : ℕ) (s : Fin (2 ^ B)) (hs : s.val.testBit i = false) :
    lane bits (internalMask bits B i) s.val = guardBit bits := by
  have hl (t : Fin (2 ^ B)) : (if t.val.testBit i = false then guardBit bits else 0) < radix bits := by
    split
    · exact guardBit_lt_radix bits
    · exact Nat.two_pow_pos _
  rw [internalMask, lane_pack hl s, ite_eq_left hs]

/-- Closed-form O(1)-GMP source mask for internal axis `i < B` inside a `2^B`-word block:
repeats `2^i` consecutive guardBits every `2^(i+1)` slots across `2^B` slots. -/
def internalMaskFast (bits B i : ℕ) : ℕ :=
  guards bits (2 ^ i) *
    (((1 <<< ((bits + 7) * 2 ^ B)) - 1) / ((1 <<< ((bits + 7) * 2 ^ (i + 1))) - 1))

private theorem geom_sum_div (r k : ℕ) (hr : 2 ≤ r) :
    (r ^ k - 1) / (r - 1) = ∑ t : Fin k, r ^ t.val := by
  have h : r ^ k = (∑ t : Fin k, r ^ t.val) * (r - 1) + 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Nat.add_mul]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : 1 ≤ r := by omega
      have hpos : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
      have hs : (∑ t : Fin k, r ^ t.val) * (r - 1) = r ^ k - 1 := by omega
      rw [hs, pow_succ]
      zify [h1, hpos]
      ring
  rw [h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by omega)

theorem internalMaskFast_eq (bits B i : ℕ) (hi : i < B) :
    internalMaskFast bits B i = internalMask bits B i := by
  unfold internalMaskFast internalMask
  set R := radix bits
  have hR : 2 ≤ R := two_le_radix bits
  set stride := R ^ (2 ^ (i + 1))
  have hstride : 2 ≤ stride := by
    have hp : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by decide)
    calc 2 ≤ R := hR
      _ = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ (2 ^ (i + 1)) := Nat.pow_le_pow_right (by omega) hp
  set m := 2 ^ (B - (i + 1))
  have hBsplit : 2 ^ B = 2 ^ (i + 1) * m := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  have h1 : (1 <<< ((bits + 7) * 2 ^ B)) = stride ^ m := by
    rw [Nat.shiftLeft_eq, one_mul, hBsplit, ← mul_assoc, pow_mul, pow_mul]
    rfl
  have h2 : (1 <<< ((bits + 7) * 2 ^ (i + 1))) = stride := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]
    rfl
  rw [h1, h2, geom_sum_div stride m hstride, guards, rep_mul]
  -- Expand LHS: (∑ a < 2^i, guardBit * R^a) * (∑ t < m, (R^(2^(i+1)))^t)
  rw [pack, Finset.sum_mul]
  have hdist : ∀ a : Fin (2 ^ i),
      (guardBit bits * radix bits ^ a.val) * (∑ t : Fin m, stride ^ t.val) =
        ∑ t : Fin m, guardBit bits * radix bits ^ (t.val * 2 ^ (i + 1) + a.val) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [stride, R, ← pow_mul, pow_add]
    ring
  simp_rw [hdist]
  rw [Finset.sum_comm, ← Finset.sum_product']
  -- Biject (t, a) ∈ Fin m × Fin (2^i) with s ∈ Fin (2^B) having s.testBit i = false
  unfold pack
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun s : Fin (2 ^ B) => s.val.testBit i = false)]
  refine Finset.sum_bij (fun (p : Fin m × Fin (2 ^ i)) _ =>
      ⟨p.1.val * 2 ^ (i + 1) + p.2.val, by
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        have hlt2 : 2 ^ i < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        have hle : p.1.val * 2 ^ (i + 1) + p.2.val < (p.1.val + 1) * 2 ^ (i + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        calc p.1.val * 2 ^ (i + 1) + p.2.val
            < (p.1.val + 1) * 2 ^ (i + 1) := hle
          _ ≤ m * 2 ^ (i + 1) := Nat.mul_le_mul_right _ hp1
          _ = 2 ^ B := by rw [Nat.mul_comm, hBsplit]⟩) ?_ ?_ ?_ ?_
  · intro ⟨t, a⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsplit : t.val * 2 ^ (i + 1) + a.val = a.val + 2 ^ i * (t.val * 2) := by
      rw [pow_succ]; ring
    rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt a.isLt, zero_add,
      Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_mod_left]
    rfl
  · intro ⟨t1, a1⟩ _ ⟨t2, a2⟩ _ heq
    have hv : t1.val * 2 ^ (i + 1) + a1.val = t2.val * 2 ^ (i + 1) + a2.val :=
      congrArg Fin.val heq
    have ha1 : a1.val < 2 ^ (i + 1) := a1.isLt.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have ha2 : a2.val < 2 ^ (i + 1) := a2.isLt.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    have ht : t1.val = t2.val := by
      have h1' := congrArg (· / 2 ^ (i + 1)) hv
      rw [Nat.mul_comm t1.val, Nat.mul_comm t2.val, Nat.mul_add_div (Nat.two_pow_pos (i + 1)),
        Nat.mul_add_div (Nat.two_pow_pos (i + 1)), Nat.div_eq_of_lt ha1,
        Nat.div_eq_of_lt ha2, add_zero, add_zero] at h1'
      exact h1'
    have ha : a1.val = a2.val := by rw [ht] at hv; omega
    exact Prod.ext (Fin.ext ht) (Fin.ext ha)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have ht_lt : s.val / 2 ^ (i + 1) < m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (i + 1)), Nat.mul_comm, ← hBsplit]
      exact s.isLt
    have ha_lt : s.val % 2 ^ (i + 1) < 2 ^ i := by
      have hrm := Nat.mod_lt s.val (Nat.two_pow_pos (i + 1))
      have htb : (s.val % 2 ^ (i + 1)).testBit i = false := by
        rw [Nat.testBit_mod_two_pow]; simp [hs]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod] at htb
      have hdiv0 : (s.val % 2 ^ (i + 1)) / 2 ^ i = 0 := by
        have hlt2 : (s.val % 2 ^ (i + 1)) / 2 ^ i < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i), ← pow_succ']; exact hrm
        have hmod0 : ((s.val % 2 ^ (i + 1)) / 2 ^ i) % 2 = 0 := by
          simpa [bne_eq_false_iff_eq] using htb
        rw [Nat.mod_eq_of_lt hlt2] at hmod0
        exact hmod0
      have hdecomp := Nat.mod_add_div (s.val % 2 ^ (i + 1)) (2 ^ i)
      rw [hdiv0, mul_zero, add_zero] at hdecomp
      rw [← hdecomp]
      exact Nat.mod_lt _ (Nat.two_pow_pos i)
    refine ⟨(⟨s.val / 2 ^ (i + 1), ht_lt⟩, ⟨s.val % 2 ^ (i + 1), ha_lt⟩), Finset.mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  · intro ⟨t, a⟩ _
    rfl

theorem lane_internalMaskFast (bits B i : ℕ) (hi : i < B) (s : Fin (2 ^ B))
    (hs : s.val.testBit i = false) :
    lane bits (internalMaskFast bits B i) s.val = guardBit bits := by
  rw [internalMaskFast_eq bits B i hi]
  exact lane_internalMask bits B i s hs

theorem testBit_mod_pow {w B i : ℕ} (hi : i < B) :
    (w % 2 ^ B).testBit i = w.testBit i := by
  rw [Nat.testBit_mod_two_pow]
  simp [hi]

theorem testBit_div_pow {w B i : ℕ} (hi : B ≤ i) :
    (w / 2 ^ B).testBit (i - B) = w.testBit i := by
  rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi]

theorem add_two_pow_div_mod_lt {w B i : ℕ} (hi : i < B) (hbit : w.testBit i = false) :
    (w + 2 ^ i) / 2 ^ B = w / 2 ^ B ∧ (w + 2 ^ i) % 2 ^ B = 2 ^ i + w % 2 ^ B := by
  have hmod_bit : (w % 2 ^ B).testBit i = false := by rw [testBit_mod_pow hi, hbit]
  have hlt : w % 2 ^ B + 2 ^ i < 2 ^ B := by
    have hr := Nat.mod_lt w (Nat.two_pow_pos B)
    have hsplit : w % 2 ^ B = (w % 2 ^ B) % 2 ^ i + 2 ^ i * ((w % 2 ^ B) / 2 ^ i) :=
      (Nat.mod_add_div _ _).symm
    have heven : ((w % 2 ^ B) / 2 ^ i) % 2 = 0 := by
      rw [Nat.testBit] at hmod_bit
      have : ((w % 2 ^ B) >>> i) % 2 = 0 := by
        simpa [Nat.and_one_is_mod, bne_eq_false_iff_eq] using hmod_bit
      simpa [Nat.shiftRight_eq_div_pow] using this
    have hdiv_lt : (w % 2 ^ B) / 2 ^ i < 2 ^ (B - i) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i), ← pow_add, Nat.sub_add_cancel hi.le]
      exact hr
    have hpow_even : 2 ^ (B - i) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    have hdiv_add : (w % 2 ^ B) / 2 ^ i + 1 < 2 ^ (B - i) := by omega
    have hlow : (w % 2 ^ B) % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have hmul : 2 ^ i * ((w % 2 ^ B) / 2 ^ i) + 2 ^ i ≤ 2 ^ B - 2 ^ i := by
      have h1 : (w % 2 ^ B) / 2 ^ i + 1 ≤ 2 ^ (B - i) - 1 := by omega
      have h2 := Nat.mul_le_mul_left (2 ^ i) h1
      rw [Nat.mul_add, mul_one, Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hi.le] at h2
      exact h2
    have hle : 2 ^ i ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hi.le
    omega
  have hdecomp : w + 2 ^ i = (w % 2 ^ B + 2 ^ i) + 2 ^ B * (w / 2 ^ B) := by
    have := Nat.mod_add_div w (2 ^ B); omega
  constructor
  · rw [hdecomp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos B), Nat.div_eq_of_lt hlt, zero_add]
  · rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_comm]

theorem add_two_pow_div_mod_ge {w B i : ℕ} (hi : B ≤ i) :
    (w + 2 ^ i) / 2 ^ B = w / 2 ^ B + 2 ^ (i - B) ∧ (w + 2 ^ i) % 2 ^ B = w % 2 ^ B := by
  have hpow : 2 ^ i = 2 ^ B * 2 ^ (i - B) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  constructor
  · rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos B)]
  · rw [hpow, Nat.add_mul_mod_self_left]

/-- Construct a full-cube `Cert L R alpha beta Full k` from a table of `2^(20 - B)` blocks of
`2^B` words packed with `bits`-bit payloads, checking bounds, internal axes, crossing axes
(only for clear high-bit blocks), and the 8 pins. -/
def cubeCert (bits B : ℕ) (hB : B ≤ 20) (T : Fin (2 ^ (20 - B)) → Block) (k : ℕ)
    (ha : ∀ i, k * alpha i < guardBit bits)
    (hb : ∀ j, k * beta j < guardBit bits)
    (bounds : ∀ q j, boxOK bits (2 ^ B) (k * beta j) (T q j) = true)
    (pins : ∀ c j,
      decode bits (T ⟨wordNat (pin L c) / 2 ^ B,
        by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B), ← pow_add, Nat.sub_add_cancel hB]
          exact wordNat_lt _⟩)
        (wordNat (pin L c) % 2 ^ B) j = if pin R c j then k * beta j else 0)
    (internal : ∀ (q : Fin (2 ^ (20 - B))) (i : Fin 20), i.val < B →
      selected bits (2 ^ B) (k * alpha i) (internalMaskFast bits B i.val)
        (T q) (shift bits (T q) (2 ^ i.val)) = true)
    (crossing : ∀ (q : Fin (2 ^ (20 - B))) (i : Fin 20), B ≤ i.val →
      q.val.testBit (i.val - B) = false →
      (hlt : q.val + 2 ^ (i.val - B) < 2 ^ (20 - B)) →
      passes bits (2 ^ B) (k * alpha i) (T q) (T ⟨q.val + 2 ^ (i.val - B), hlt⟩) = true) :
    Cert L R alpha beta Full k :=
  let blockOf (x : X) : Fin (2 ^ (20 - B)) :=
    ⟨wordNat x / 2 ^ B, by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos B), ← pow_add, Nat.sub_add_cancel hB]
      exact wordNat_lt x⟩
  let slotOf (x : X) : Fin (2 ^ B) :=
    ⟨wordNat x % 2 ^ B, Nat.mod_lt _ (Nat.two_pow_pos B)⟩
  let val (x : X) : Fin 24 → ℕ := decode bits (T (blockOf x)) (slotOf x).val
  { value := val
    pin_mem := fun _ => trivial
    bound := fun x _ j => box_sound (hb j) (bounds (blockOf x) j) (slotOf x)
    boundary := pins
    contracts := by
      have clear (u : X) (i : Fin 20) (hu : u i = false) :
          l1 (val u) (val (toggle u i)) ≤ k * alpha i := by
        have hbit : (wordNat u).testBit i.val = false := by rw [wordNat_testBit, hu]
        have htog : wordNat (toggle u i) = wordNat u + 2 ^ i.val :=
          wordNat_toggle_of_false u i hu
        by_cases hi : i.val < B
        · have ⟨hdiv, hmod⟩ := add_two_pow_div_mod_lt hi hbit
          have hsb : (slotOf u).val.testBit i.val = false := by
            simp only [slotOf, testBit_mod_pow hi, hbit]
          have hsel := selected_sound (ha i) (internal (blockOf u) i hi) (slotOf u)
            (lane_internalMaskFast bits B i.val hi (slotOf u) hsb)
          rw [shift_decode] at hsel
          have hblk : blockOf (toggle u i) = blockOf u := Fin.ext (by simp [blockOf, htog, hdiv])
          have hslt : (slotOf (toggle u i)).val = 2 ^ i.val + (slotOf u).val := by
            simp [slotOf, htog, hmod]
          simpa [val, hblk, hslt] using hsel
        · have hge : B ≤ i.val := Nat.le_of_not_lt hi
          have ⟨hdiv, hmod⟩ := add_two_pow_div_mod_ge hge (w := wordNat u)
          have hqb : (blockOf u).val.testBit (i.val - B) = false := by
            simp only [blockOf, testBit_div_pow hge, hbit]
          have hlt : (blockOf u).val + 2 ^ (i.val - B) < 2 ^ (20 - B) := by
            have := (blockOf (toggle u i)).isLt
            simpa [blockOf, htog, hdiv] using this
          have hpass := passes_sound (ha i) (crossing (blockOf u) i hge hqb hlt) (slotOf u)
          have hblk : blockOf (toggle u i) = ⟨(blockOf u).val + 2 ^ (i.val - B), hlt⟩ :=
            Fin.ext (by simp [blockOf, htog, hdiv])
          have hslt : (slotOf (toggle u i)).val = (slotOf u).val := by
            simp [slotOf, htog, hmod]
          simpa [val, hblk, hslt] using hpass
      intro x _ y _
      refine edges_suffice val alpha k ?_ x y
      intro u i
      change l1 (val u) (val (toggle u i)) ≤ _
      cases e : u i with
      | false => exact clear u i e
      | true =>
        have z := clear (toggle u i) i (by simp only [toggle, Function.update_self, e, Bool.not_true])
        have back : toggle (toggle u i) i = u := by
          simp only [toggle, Function.update_self, Bool.not_not, Function.update_idem,
            Function.update_eq_self]
        rw [back] at z
        apply le_trans _ z
        exact le_of_eq (Finset.sum_congr rfl (fun j _ => Nat.dist_comm (val u j) (val (toggle u i) j))) }

end Emergence.F7PackedGen
