module
public import Emergence.F7
public import Emergence.Cube
import Mathlib.Data.Nat.Bitwise

/-! Fixed-width parallel checks for F7 count tables. Inputs are naturals,
with the first count at the least significant end. -/
@[expose] public section
namespace Emergence.F7Packed
open Counts

abbrev radix : ℕ := 2^74
abbrev guardBit : ℕ := 2^73
abbrev limit : ℕ := 2^67

def pack (n : ℕ) (f : Fin n → ℕ) := ∑ i, f i * radix ^ i.val
def lane (x i : ℕ) := x / radix ^ i % radix
def readCount (x i : ℕ) := lane x i % limit

def repeatOne (n : ℕ) := ((1 <<< (74 * n)) - 1) / (radix - 1)
def guards (n : ℕ) := repeatOne n * guardBit
def clean (n x : ℕ) := x &&& (repeatOne n * (limit - 1))

def posPart (g x y : ℕ) :=
  let d := g + x - y
  let t := d &&& g
  d &&& (t - (t >>> 73))

def absDiff (n x y : ℕ) :=
  let a := clean n x
  let b := clean n y
  let g := guards n
  posPart g a b + posPart g b a

def total : (d : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d+1, f => f 0 + total d (fun i => f i.succ)

abbrev Block := Fin 24 → ℕ
def decode (x : Block) (i : ℕ) : Fin 24 → ℕ := fun j => readCount (x j) i
def cost (n : ℕ) (x y : Block) :=
  total 24 fun j => absDiff n (x j) (y j)
def flags (n b : ℕ) (x y : Block) :=
  (guards n + repeatOne n * b - cost n x y) &&& guards n
def passes (n b : ℕ) (x y : Block) := Nat.beq (flags n b x y) (guards n)

private theorem pack_succ {n : ℕ} (f : Fin (n+1) → ℕ) :
    pack (n+1) f = f 0 + radix * pack n (fun i => f i.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (Nat.mul_assoc _ _ _).symm.trans (Nat.mul_comm _ _)
private theorem pack_add {n : ℕ} (f g : Fin n → ℕ) :
    pack n (f + g) = pack n f + pack n g := by
  simp only [pack, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

private theorem pack_sub {n : ℕ} {f g : Fin n → ℕ} (h : ∀ i, g i ≤ f i) :
    pack n f - pack n g = pack n (f - g) := by
  have eq : (f - g) + g = f := funext fun i => Nat.sub_add_cancel (h i)
  exact Nat.sub_eq_of_eq_add ((congrArg (pack n) eq.symm).trans (pack_add _ _))

private theorem pack_mul {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    pack n f * a = pack n (fun i => f i * a) := by
  simp only [pack, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_right_comm _ _ _

private theorem repeat_eq (n : ℕ) : repeatOne n = pack n (fun _ => 1) := by
  have h : radix ^ n = pack n (fun _ => 1) * (radix - 1) + 1 := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack_succ, pow_succ, ih]
      change (_ * (radix - 1) + 1) * radix = (1 + radix * pack n (fun _ => 1)) * (radix - 1) + 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul 1, Nat.one_mul, Nat.add_right_comm (radix - 1),
        Nat.sub_add_cancel (show 1 ≤ radix from by decide), Nat.add_comm radix,
        Nat.mul_assoc radix, Nat.mul_comm radix]
  unfold repeatOne
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (show 1 ≤ radix - 1 from by decide)

private theorem rep_mul (n a : ℕ) :
    repeatOne n * a = pack n (fun _ => a) := by
  rw [repeat_eq, pack_mul]
  simp only [one_mul]

private theorem low {n : ℕ} {f : Fin (n+1) → ℕ} (hf : f 0 < radix) :
    pack (n+1) f % radix = f 0 ∧
    pack (n+1) f / radix = pack n (fun i => f i.succ) := by
  rw [pack_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hf, zero_add]
  exact ⟨rfl,rfl⟩

theorem lane_pack {n : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i < radix) (i : Fin n) :
    lane (pack n f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [lane, Fin.val_zero, pow_zero, Nat.div_one] using (low (hf 0)).1
    · rw [lane, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, (low (hf 0)).2]
      exact ih (fun k => hf k.succ) j

private theorem pack_and {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < radix) (hg : ∀ i, g i < radix) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [← Nat.mod_add_div (pack _ f &&& pack _ g) radix, Nat.and_mod_two_pow,
      Nat.and_div_two_pow, (low (hf 0)).1, (low (hg 0)).1, (low (hf 0)).2, (low (hg 0)).2,
      ih (fun i => hf i.succ) (fun i => hg i.succ), pack_succ]

private theorem and_mask (x n : ℕ) :
    x &&& pack n (fun _ => limit - 1) = pack n (fun i => readCount x i.val) := by
  induction n generalizing x with
  | zero => simp [pack]
  | succ n ih =>
    have h : (fun _ : Fin (n+1) => limit - 1) 0 < radix := show limit - 1 < radix by decide
    rw [← Nat.mod_add_div (x &&& pack _ _) radix, Nat.and_mod_two_pow,
      Nat.and_div_two_pow, (low h).1, (low h).2, ih, pack_succ]
    congr 1
    · rw [Nat.and_two_pow_sub_one_eq_mod]
      simp only [readCount, lane, Fin.val_zero, pow_zero, Nat.div_one]
    · congr 2
      funext j
      rw [readCount, readCount, lane, lane, Fin.val_succ, pow_succ' radix j.val, Nat.div_div_eq_div_mul]

theorem clean_eq (n x : ℕ) : clean n x = pack n (fun i => readCount x i.val) := by
  rw [clean, rep_mul, and_mask]

private theorem mark {x : ℕ} (h : x < radix) :
    x &&& guardBit = if guardBit ≤ x then guardBit else 0 := by
  rw [Nat.and_two_pow]
  by_cases e : guardBit ≤ x
  · rw [ite_eq_left e, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt e h]
    exact one_mul _
  · rw [ite_eq_right e, Nat.testBit_lt_two_pow (Nat.lt_of_not_ge e)]
    exact zero_mul _

private theorem delta {n : ℕ} {f g : Fin n → ℕ}
    (_hf : ∀ i, f i < guardBit) (hg : ∀ i, g i < guardBit) :
    guards n + pack n f - pack n g = pack n (fun i => guardBit + f i - g i) := by
  rw [guards, rep_mul, ← pack_add]
  exact pack_sub (f := (fun _ => guardBit) + f) (fun i => (hg i).le.trans (Nat.le_add_right _ (f i)))

private theorem delta_lt {a : ℕ} (ha : a < guardBit) (b : ℕ) :
    guardBit + a - b < radix :=
  (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_left ha guardBit)

private theorem delta_mark {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < guardBit) (hg : ∀ i, g i < guardBit) :
    (guards n + pack n f - pack n g) &&& guards n =
      pack n (fun i => if g i ≤ f i then guardBit else 0) := by
  rw [delta hf hg, guards, rep_mul, pack_and (fun i => delta_lt (hf i) (g i))
    (fun _ => show guardBit < radix by decide)]
  apply congrArg (pack n)
  funext i
  simp only [mark (delta_lt (hf i) (g i)), Nat.le_sub_iff_add_le (show g i ≤ guardBit + f i from
    (hg i).le.trans (Nat.le_add_right _ _)), Nat.add_le_add_iff_left]

private theorem pos_eq {n : ℕ} {f g : Fin n → ℕ}
    (hf : ∀ i, f i < guardBit) (hg : ∀ i, g i < guardBit) :
    posPart (guards n) (pack n f) (pack n g) = pack n (fun i => f i - g i) := by
  let s : Fin n → ℕ := fun i => if g i ≤ f i then 1 else 0
  have scale (a : ℕ) : pack n s * a = pack n (fun i => if g i ≤ f i then a else 0) := by
    rw [pack_mul]
    simp only [s, ite_mul, one_mul, zero_mul]
  have cut : (pack n s * guardBit - ((pack n s * guardBit) >>> 73)) =
      pack n (fun i => if g i ≤ f i then guardBit - 1 else 0) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos 73), ← scale (guardBit - 1),
      Nat.mul_sub, Nat.mul_one]
  unfold posPart
  dsimp only
  rw [delta_mark hf hg, ← scale, cut, delta hf hg]
  have lt (i : Fin n) : (if g i ≤ f i then guardBit - 1 else 0) < radix := by
    split
    · exact show guardBit - 1 < radix by decide
    · exact Nat.two_pow_pos _
  rw [pack_and (fun i => delta_lt (hf i) (g i)) lt]
  apply congrArg (pack n)
  funext i
  by_cases hi : g i ≤ f i
  · rw [ite_eq_left hi, Nat.and_two_pow_sub_one_eq_mod, Nat.add_sub_assoc hi,
        Nat.add_mod_left, Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt (hf i))]
  · rw [ite_eq_right hi, Nat.and_zero, Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hi)]

theorem absDiff_eq (n x y : ℕ) : absDiff n x y =
    pack n (fun i => Nat.dist (readCount x i.val) (readCount y i.val)) := by
  have lt (z : ℕ) (i : Fin n) : readCount z i.val < guardBit :=
    (Nat.mod_lt _ (Nat.two_pow_pos 67)).trans (show limit < guardBit by decide)
  unfold absDiff
  dsimp only
  rw [clean_eq, clean_eq, pos_eq (lt x) (lt y), pos_eq (lt y) (lt x), ← pack_add]
  rfl

private theorem total_eq (d : ℕ) (f : Fin d → ℕ) : total d f = ∑ j, f j := by
  induction d with
  | zero => simp [total]
  | succ d ih => rw [total, Fin.sum_univ_succ, ih]

def distances (n : ℕ) (x y : Block) (i : Fin n) := l1 (decode x i.val) (decode y i.val)

theorem cost_eq (n : ℕ) (x y : Block) : cost n x y = pack n (distances n x y) := by
  simp only [cost, total_eq, absDiff_eq, pack, distances, l1, decode, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dist_lt (n : ℕ) (x y : Block) (i : Fin n) :
    distances n x y i < guardBit := by
  have lt (z : Block) (j : Fin 24) : decode z i.val j ≤ limit :=
    (Nat.mod_lt _ (Nat.two_pow_pos 67)).le
  calc
    _ ≤ ∑ _ : Fin 24, (limit + limit) := Finset.sum_le_sum fun j _ =>
      Nat.add_le_add ((Nat.sub_le _ _).trans (lt x j)) ((Nat.sub_le _ _).trans (lt y j))
    _ = 24 * (limit + limit) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ < guardBit := by decide

theorem flags_eq {n b : ℕ} (hb : b < guardBit) (x y : Block) :
    flags n b x y = pack n (fun i => if distances n x y i ≤ b then guardBit else 0) := by
  rw [flags, rep_mul, cost_eq]
  exact delta_mark (fun _ => hb) (dist_lt n x y)

theorem passes_sound {n b : ℕ} {x y : Block} (hb : b < guardBit)
    (h : passes n b x y = true) (i : Fin n) :
    l1 (decode x i.val) (decode y i.val) ≤ b := by
  rw [passes, Nat.beq_eq, flags_eq hb, guards, rep_mul] at h
  have hl (j : Fin n) : (if distances n x y j ≤ b then guardBit else 0) < radix := by
    split
    · exact show guardBit < radix by decide
    · exact Nat.two_pow_pos _
  have e := congrArg (fun z => lane z i.val) h
  rw [lane_pack hl, lane_pack (fun _ => show guardBit < radix by decide)] at e
  by_contra bad
  rw [ite_eq_right (show ¬ distances n x y i ≤ b from bad)] at e
  exact (Nat.two_pow_pos 73).ne e


/-- A mask chooses which sources in a block have the input bit clear. -/
def selected (n b mask : ℕ) (x y : Block) :=
  Nat.beq (flags n b x y &&& mask) mask

theorem selected_sound {n b mask : ℕ} {x y : Block} (hb : b < guardBit)
    (h : selected n b mask x y = true) (i : Fin n) (hi : lane mask i.val = guardBit) :
    l1 (decode x i.val) (decode y i.val) ≤ b := by
  rw [selected, Nat.beq_eq, flags_eq hb] at h
  have hl (j : Fin n) : (if distances n x y j ≤ b then guardBit else 0) < radix := by
    split
    · exact show guardBit < radix by decide
    · exact Nat.two_pow_pos _
  have e := congrArg (fun z => lane z i.val) h
  have slot_and (u v t : ℕ) : lane (u &&& v) t = lane u t &&& lane v t := by
    unfold lane radix
    rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rw [slot_and, lane_pack hl, hi] at e
  by_contra bad
  rw [ite_eq_right (show ¬ distances n x y i ≤ b from bad), Nat.zero_and] at e
  exact (Nat.two_pow_pos 73).ne e

def shift (x : Block) (s : ℕ) : Block := fun j => x j >>> (74 * s)

theorem shift_decode (x : Block) (s i : ℕ) :
    decode (shift x s) i = decode x (s + i) := by
  funext j
  simp only [decode, shift, readCount, lane, Nat.shiftRight_eq_div_pow, pow_mul 2 74 s,
    Nat.div_div_eq_div_mul, pow_add radix s i]

def boxOK (n cap z : ℕ) := Nat.beq
  ((guards n + repeatOne n * cap - clean n z) &&& guards n) (guards n)

theorem box_sound {n cap z : ℕ} (hc : cap < guardBit) (h : boxOK n cap z = true)
    (i : Fin n) : readCount z i.val ≤ cap := by
  have hz (j : Fin n) : readCount z j.val < guardBit :=
    (Nat.mod_lt _ (Nat.two_pow_pos 67)).trans (show limit < guardBit by decide)
  rw [boxOK, Nat.beq_eq, rep_mul, clean_eq, delta_mark (fun _ => hc) hz, guards, rep_mul] at h
  have hl (j : Fin n) : (if readCount z j.val ≤ cap then guardBit else 0) < radix := by
    split
    · exact show guardBit < radix by decide
    · exact Nat.two_pow_pos _
  have e := congrArg (fun w => lane w i.val) h
  rw [lane_pack hl, lane_pack (fun _ => show guardBit < radix by decide)] at e
  by_contra bad
  rw [ite_eq_right bad] at e
  exact (Nat.two_pow_pos 73).ne e

open F7 Weighted
def toggle (x : X) (i : Fin 20) : X := Function.update x i (!(x i))

/-- All incidence conditions are independent of the table entries.
Every clear-bit source must be selected and the destination must be
the correct slot in the named block. No injectivity assumption is needed. -/
structure Layout (κ : Type) (n : ℕ) where
  row : X → κ
  slot : X → Fin n
  next : κ → Fin 20 → κ
  offset : κ → Fin 20 → ℕ
  mask : κ → Fin 20 → ℕ
  target : ∀ (x : X) (i : Fin 20), x i = false → row (toggle x i) = next (row x) i
  position : ∀ (x : X) (i : Fin 20), x i = false →
    (slot (toggle x i)).val = offset (row x) i + (slot x).val
  covers : ∀ (x : X) (i : Fin 20), x i = false → lane (mask (row x) i) (slot x).val = guardBit

variable {κ : Type} {n : ℕ}

def Layout.value (D : Layout κ n) (T : κ → Block) (x : X) :=
  decode (T (D.row x)) (D.slot x).val

def Layout.check (D : Layout κ n) (T : κ → Block) (k : ℕ) (q : κ) (i : Fin 20) :=
  selected n (k * alpha i) (D.mask q i) (T q) (shift (T (D.next q i)) (D.offset q i))

/-- Build the original all-pairs certificate from one table, its packed
checks and its eight pin vectors. -/
def Layout.cert (D : Layout κ n) (T : κ → Block) (k : ℕ)
    (ha : ∀ i, k * alpha i < guardBit) (hb : ∀ j, k * beta j < guardBit)
    (bounds : ∀ q j, boxOK n (k * beta j) (T q j) = true)
    (pins : ∀ c j, D.value T (pin L c) j = if pin R c j then k * beta j else 0)
    (edges : ∀ q i, D.check T k q i = true) :
    Cert L R alpha beta Full k where
  value := D.value T
  pin_mem := fun _ => trivial
  bound x _ j := box_sound (hb j) (bounds (D.row x) j) (D.slot x)
  boundary := pins
  contracts x _ y _ := by
    have clear (u : X) (i : Fin 20) (hu : u i = false) :
        l1 (D.value T u) (D.value T (toggle u i)) ≤ k * alpha i := by
      have e := @selected_sound n (k * alpha i) (D.mask (D.row u) i) (T (D.row u))
        (shift (T (D.next (D.row u) i)) (D.offset (D.row u) i)) (ha i)
        (edges (D.row u) i) (D.slot u) (D.covers u i hu)
      rw [shift_decode, ← D.position u i hu, ← D.target u i hu] at e
      exact e
    refine edges_suffice (D.value T) alpha k ?_ x y
    intro u i
    change l1 (D.value T u) (D.value T (toggle u i)) ≤ _
    cases e : u i with
    | false => exact clear u i e
    | true =>
      have z := clear (toggle u i) i (by simp only [toggle, Function.update_self, e, Bool.not_true])
      have back : toggle (toggle u i) i = u := by
        simp only [toggle, Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self]
      rw [back] at z
      apply le_trans _ z
      exact le_of_eq (Finset.sum_congr rfl (fun j _ => Nat.dist_comm (D.value T u j) (D.value T (toggle u i) j)))

end Emergence.F7Packed
