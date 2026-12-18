module

public import Emergence.Isometric
public import Emergence.F7Equivariant
import Mathlib.Tactic.FinCases

/-! Core data structures and soundness lemmas for the Lean-checked scale-6
`Stab(F7)`-equivariant certificate on `A(F7) = Weighted.realizable F7.L`. -/

@[expose] public section
namespace Emergence.F7.Scale6
open Weighted Counts

structure Word20 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  b15 : Bool
  b16 : Bool
  b17 : Bool
  b18 : Bool
  b19 : Bool
  deriving DecidableEq

structure Val24 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  v16 : Nat
  v17 : Nat
  v18 : Nat
  v19 : Nat
  v20 : Nat
  v21 : Nat
  v22 : Nat
  v23 : Nat
  deriving DecidableEq

def Word20.get (w : Word20) (i : Fin 20) : Bool :=
  match i.val with
  | 0 => w.b0
  | 1 => w.b1
  | 2 => w.b2
  | 3 => w.b3
  | 4 => w.b4
  | 5 => w.b5
  | 6 => w.b6
  | 7 => w.b7
  | 8 => w.b8
  | 9 => w.b9
  | 10 => w.b10
  | 11 => w.b11
  | 12 => w.b12
  | 13 => w.b13
  | 14 => w.b14
  | 15 => w.b15
  | 16 => w.b16
  | 17 => w.b17
  | 18 => w.b18
  | _ => w.b19

def Word20.ofFn (x : Fin 20 → Bool) : Word20 :=
  ⟨x ⟨0, by decide⟩, x ⟨1, by decide⟩, x ⟨2, by decide⟩, x ⟨3, by decide⟩, x ⟨4, by decide⟩, x ⟨5, by decide⟩, x ⟨6, by decide⟩, x ⟨7, by decide⟩, x ⟨8, by decide⟩, x ⟨9, by decide⟩, x ⟨10, by decide⟩, x ⟨11, by decide⟩, x ⟨12, by decide⟩, x ⟨13, by decide⟩, x ⟨14, by decide⟩, x ⟨15, by decide⟩, x ⟨16, by decide⟩, x ⟨17, by decide⟩, x ⟨18, by decide⟩, x ⟨19, by decide⟩⟩

theorem Word20.get_ofFn (x : Fin 20 → Bool) : (Word20.ofFn x).get = x := by
  funext i; fin_cases i <;> rfl

theorem Word20.ofFn_get (w : Word20) : Word20.ofFn w.get = w := by
  cases w; rfl

def Val24.get (v : Val24) (j : Fin 24) : Nat :=
  match j.val with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | 8 => v.v8
  | 9 => v.v9
  | 10 => v.v10
  | 11 => v.v11
  | 12 => v.v12
  | 13 => v.v13
  | 14 => v.v14
  | 15 => v.v15
  | 16 => v.v16
  | 17 => v.v17
  | 18 => v.v18
  | 19 => v.v19
  | 20 => v.v20
  | 21 => v.v21
  | 22 => v.v22
  | _ => v.v23

def Val24.zero : Val24 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Word20.rotW (w : Word20) : Word20 := ⟨w.b2, w.b0, w.b1, w.b3, w.b5, w.b7, w.b9, w.b4, w.b6, w.b8, w.b10, w.b13, w.b11, w.b12, w.b15, w.b16, w.b14, w.b18, w.b19, w.b17⟩
def Word20.tauW (w : Word20) : Word20 := ⟨w.b1, w.b0, w.b2, w.b3, w.b4, w.b7, w.b8, w.b5, w.b6, w.b9, w.b10, w.b12, w.b11, w.b13, w.b14, w.b16, w.b15, w.b17, w.b19, w.b18⟩
def Word20.sW (w : Word20) : Word20 := ⟨w.b2, w.b1, w.b0, w.b3, w.b7, w.b5, w.b9, w.b4, w.b8, w.b6, w.b10, w.b13, w.b12, w.b11, w.b16, w.b15, w.b14, w.b19, w.b18, w.b17⟩

def Val24.rotV (v : Val24) : Val24 := ⟨v.v4, v.v5, v.v0, v.v1, v.v2, v.v3, v.v8, v.v6, v.v7, v.v12, v.v14, v.v10, v.v13, v.v9, v.v11, v.v16, v.v17, v.v15, v.v18, v.v20, v.v21, v.v19, v.v22, v.v23⟩
def Val24.tauV (v : Val24) : Val24 := ⟨v.v2, v.v3, v.v0, v.v1, v.v4, v.v5, v.v7, v.v6, v.v8, v.v11, v.v13, v.v9, v.v14, v.v10, v.v12, v.v15, v.v17, v.v16, v.v18, v.v19, v.v21, v.v20, v.v22, v.v23⟩
def Val24.sV (v : Val24) : Val24 := ⟨v.v4, v.v5, v.v2, v.v3, v.v0, v.v1, v.v8, v.v7, v.v6, v.v14, v.v12, v.v13, v.v10, v.v11, v.v9, v.v17, v.v16, v.v15, v.v18, v.v21, v.v20, v.v19, v.v22, v.v23⟩

def Word20.flip0 (w : Word20) : Word20 := ⟨!w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip1 (w : Word20) : Word20 := ⟨w.b0, !w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip2 (w : Word20) : Word20 := ⟨w.b0, w.b1, !w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip3 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, !w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip4 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, !w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip5 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, !w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip6 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, !w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip7 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, !w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip8 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, !w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip9 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, !w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip10 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, !w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip11 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, !w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip12 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, !w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip13 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, !w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip14 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, !w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip15 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, !w.b15, w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip16 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, !w.b16, w.b17, w.b18, w.b19⟩
def Word20.flip17 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, !w.b17, w.b18, w.b19⟩
def Word20.flip18 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, !w.b18, w.b19⟩
def Word20.flip19 (w : Word20) : Word20 := ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, !w.b19⟩

def Word20.flip (w : Word20) (l : Fin 20) : Word20 :=
  match l.val with
  | 0 => w.flip0
  | 1 => w.flip1
  | 2 => w.flip2
  | 3 => w.flip3
  | 4 => w.flip4
  | 5 => w.flip5
  | 6 => w.flip6
  | 7 => w.flip7
  | 8 => w.flip8
  | 9 => w.flip9
  | 10 => w.flip10
  | 11 => w.flip11
  | 12 => w.flip12
  | 13 => w.flip13
  | 14 => w.flip14
  | 15 => w.flip15
  | 16 => w.flip16
  | 17 => w.flip17
  | 18 => w.flip18
  | _ => w.flip19

def Word20.set (w : Word20) (val : Bool) (l : Fin 20) : Word20 :=
  match l.val with
  | 0 => ⟨val, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 1 => ⟨w.b0, val, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 2 => ⟨w.b0, w.b1, val, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 3 => ⟨w.b0, w.b1, w.b2, val, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 4 => ⟨w.b0, w.b1, w.b2, w.b3, val, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 5 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, val, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 6 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, val, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 7 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, val, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 8 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, val, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 9 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, val, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 10 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, val, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 11 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, val, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 12 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, val, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 13 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, val, w.b14, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 14 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, val, w.b15, w.b16, w.b17, w.b18, w.b19⟩
  | 15 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, val, w.b16, w.b17, w.b18, w.b19⟩
  | 16 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, val, w.b17, w.b18, w.b19⟩
  | 17 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, val, w.b18, w.b19⟩
  | 18 => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, val, w.b19⟩
  | _ => ⟨w.b0, w.b1, w.b2, w.b3, w.b4, w.b5, w.b6, w.b7, w.b8, w.b9, w.b10, w.b11, w.b12, w.b13, w.b14, w.b15, w.b16, w.b17, w.b18, val⟩

theorem Word20.get_rotW (w : Word20) : w.rotW.get = F7.rot w.get := by
  funext i; fin_cases i <;> rfl

theorem Word20.get_tauW (w : Word20) : w.tauW.get = F7.rotT w.get := by
  funext i; fin_cases i <;> rfl

theorem Word20.get_sW (w : Word20) : w.sW.get = F7.rotS w.get := by
  funext i; fin_cases i <;> rfl

theorem Word20.get_flip (w : Word20) (l : Fin 20) :
    (w.flip l).get = Function.update w.get l (!(w.get l)) := by
  funext i; fin_cases l <;> fin_cases i <;> rfl

theorem Val24.get_rotV (v : Val24) (j : Fin 24) : v.rotV.get (F7.rho j) = v.get j := by
  fin_cases j <;> rfl

theorem Val24.get_tauV (v : Val24) (j : Fin 24) : v.tauV.get (F7.rhoTau j) = v.get j := by
  fin_cases j <;> rfl

theorem Val24.get_sV (v : Val24) (j : Fin 24) : v.sV.get (F7.rhoS j) = v.get j := by
  fin_cases j <;> rfl

def Val24.eqb (a b : Val24) : Bool := Nat.beq a.v0 b.v0 && Nat.beq a.v1 b.v1 && Nat.beq a.v2 b.v2 && Nat.beq a.v3 b.v3 && Nat.beq a.v4 b.v4 && Nat.beq a.v5 b.v5 && Nat.beq a.v6 b.v6 && Nat.beq a.v7 b.v7 && Nat.beq a.v8 b.v8 && Nat.beq a.v9 b.v9 && Nat.beq a.v10 b.v10 && Nat.beq a.v11 b.v11 && Nat.beq a.v12 b.v12 && Nat.beq a.v13 b.v13 && Nat.beq a.v14 b.v14 && Nat.beq a.v15 b.v15 && Nat.beq a.v16 b.v16 && Nat.beq a.v17 b.v17 && Nat.beq a.v18 b.v18 && Nat.beq a.v19 b.v19 && Nat.beq a.v20 b.v20 && Nat.beq a.v21 b.v21 && Nat.beq a.v22 b.v22 && Nat.beq a.v23 b.v23

theorem Val24.eq_of_eqb {a b : Val24} (h : a.eqb b = true) : a = b := by
  cases a; cases b
  simp only [Val24.eqb, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩
  subst_vars; rfl

def Val24.bounded6 (v : Val24) : Bool := Nat.ble v.v0 18 && Nat.ble v.v1 12 && Nat.ble v.v2 18 && Nat.ble v.v3 12 && Nat.ble v.v4 18 && Nat.ble v.v5 12 && Nat.ble v.v6 12 && Nat.ble v.v7 12 && Nat.ble v.v8 12 && Nat.ble v.v9 18 && Nat.ble v.v10 18 && Nat.ble v.v11 18 && Nat.ble v.v12 18 && Nat.ble v.v13 18 && Nat.ble v.v14 18 && Nat.ble v.v15 6 && Nat.ble v.v16 6 && Nat.ble v.v17 6 && Nat.ble v.v18 18 && Nat.ble v.v19 6 && Nat.ble v.v20 6 && Nat.ble v.v21 6 && Nat.ble v.v22 24 && Nat.ble v.v23 12

theorem Val24.bounded6_sound {v : Val24} (h : v.bounded6 = true) (j : Fin 24) :
    v.get j ≤ 6 * F7.beta j := by
  simp only [Val24.bounded6, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩,h16⟩,h17⟩,h18⟩,h19⟩,h20⟩,h21⟩,h22⟩,h23⟩
  fin_cases j <;> simpa [Val24.get, F7.beta]

def Val24.l1 (a b : Val24) : Nat := ((a.v0 - b.v0) + (b.v0 - a.v0)) + ((a.v1 - b.v1) + (b.v1 - a.v1)) + ((a.v2 - b.v2) + (b.v2 - a.v2)) + ((a.v3 - b.v3) + (b.v3 - a.v3)) + ((a.v4 - b.v4) + (b.v4 - a.v4)) + ((a.v5 - b.v5) + (b.v5 - a.v5)) + ((a.v6 - b.v6) + (b.v6 - a.v6)) + ((a.v7 - b.v7) + (b.v7 - a.v7)) + ((a.v8 - b.v8) + (b.v8 - a.v8)) + ((a.v9 - b.v9) + (b.v9 - a.v9)) + ((a.v10 - b.v10) + (b.v10 - a.v10)) + ((a.v11 - b.v11) + (b.v11 - a.v11)) + ((a.v12 - b.v12) + (b.v12 - a.v12)) + ((a.v13 - b.v13) + (b.v13 - a.v13)) + ((a.v14 - b.v14) + (b.v14 - a.v14)) + ((a.v15 - b.v15) + (b.v15 - a.v15)) + ((a.v16 - b.v16) + (b.v16 - a.v16)) + ((a.v17 - b.v17) + (b.v17 - a.v17)) + ((a.v18 - b.v18) + (b.v18 - a.v18)) + ((a.v19 - b.v19) + (b.v19 - a.v19)) + ((a.v20 - b.v20) + (b.v20 - a.v20)) + ((a.v21 - b.v21) + (b.v21 - a.v21)) + ((a.v22 - b.v22) + (b.v22 - a.v22)) + ((a.v23 - b.v23) + (b.v23 - a.v23))

theorem Val24.l1_eq (a b : Val24) : Counts.l1 a.get b.get = a.l1 b := by
  simp [Counts.l1, Val24.l1, Val24.get, Nat.dist, Fin.sum_univ_succ, Nat.add_assoc]

/-- A binary decision trie over `Word20` attaching an explicit R1 or R2 refutation
pair `(i, j)` to every pruned empty branch. -/
inductive CertTrie where
  | r1 (i j : Fin 20)
  | r2 (i j : Fin 20)
  | leaf (v : Val24)
  | node (l r : CertTrie)

def CertTrie.lookup20 : CertTrie → Word20 → Option Val24
  | .leaf v, _ => some v
  | _, _ => none
def CertTrie.lookup19 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b19 then CertTrie.lookup20 r w else CertTrie.lookup20 l w
  | _, _ => none
def CertTrie.lookup18 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b18 then CertTrie.lookup19 r w else CertTrie.lookup19 l w
  | _, _ => none
def CertTrie.lookup17 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b17 then CertTrie.lookup18 r w else CertTrie.lookup18 l w
  | _, _ => none
def CertTrie.lookup16 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b16 then CertTrie.lookup17 r w else CertTrie.lookup17 l w
  | _, _ => none
def CertTrie.lookup15 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b15 then CertTrie.lookup16 r w else CertTrie.lookup16 l w
  | _, _ => none
def CertTrie.lookup14 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b14 then CertTrie.lookup15 r w else CertTrie.lookup15 l w
  | _, _ => none
def CertTrie.lookup13 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b13 then CertTrie.lookup14 r w else CertTrie.lookup14 l w
  | _, _ => none
def CertTrie.lookup12 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b12 then CertTrie.lookup13 r w else CertTrie.lookup13 l w
  | _, _ => none
def CertTrie.lookup11 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b11 then CertTrie.lookup12 r w else CertTrie.lookup12 l w
  | _, _ => none
def CertTrie.lookup10 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b10 then CertTrie.lookup11 r w else CertTrie.lookup11 l w
  | _, _ => none
def CertTrie.lookup9 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b9 then CertTrie.lookup10 r w else CertTrie.lookup10 l w
  | _, _ => none
def CertTrie.lookup8 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b8 then CertTrie.lookup9 r w else CertTrie.lookup9 l w
  | _, _ => none
def CertTrie.lookup7 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b7 then CertTrie.lookup8 r w else CertTrie.lookup8 l w
  | _, _ => none
def CertTrie.lookup6 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b6 then CertTrie.lookup7 r w else CertTrie.lookup7 l w
  | _, _ => none
def CertTrie.lookup5 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b5 then CertTrie.lookup6 r w else CertTrie.lookup6 l w
  | _, _ => none
def CertTrie.lookup4 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b4 then CertTrie.lookup5 r w else CertTrie.lookup5 l w
  | _, _ => none
def CertTrie.lookup3 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b3 then CertTrie.lookup4 r w else CertTrie.lookup4 l w
  | _, _ => none
def CertTrie.lookup2 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b2 then CertTrie.lookup3 r w else CertTrie.lookup3 l w
  | _, _ => none
def CertTrie.lookup1 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b1 then CertTrie.lookup2 r w else CertTrie.lookup2 l w
  | _, _ => none
def CertTrie.lookup0 : CertTrie → Word20 → Option Val24
  | .node l r, w => if w.b0 then CertTrie.lookup1 r w else CertTrie.lookup1 l w
  | _, _ => none

def CertTrie.lookup (t : CertTrie) (w : Word20) : Option Val24 := CertTrie.lookup0 t w

def isDisj (i j : Fin 20) : Bool :=
  match i.val with
  | 0 => match j.val with | 16 => true | _ => false
  | 1 => match j.val with | 15 => true | _ => false
  | 2 => match j.val with | 14 => true | _ => false
  | 3 => false
  | 4 => match j.val with | 9 | 13 => true | _ => false
  | 5 => match j.val with | 8 | 12 => true | _ => false
  | 6 => match j.val with | 7 => true | _ => false
  | 7 => match j.val with | 6 | 11 => true | _ => false
  | 8 => match j.val with | 5 => true | _ => false
  | 9 => match j.val with | 4 => true | _ => false
  | 10 => false
  | 11 => match j.val with | 7 => true | _ => false
  | 12 => match j.val with | 5 => true | _ => false
  | 13 => match j.val with | 4 => true | _ => false
  | 14 => match j.val with | 2 => true | _ => false
  | 15 => match j.val with | 1 => true | _ => false
  | 16 => match j.val with | 0 => true | _ => false
  | 17 => false
  | 18 => false
  | 19 => false
  | _ => false

def isSub (i j : Fin 20) : Bool :=
  match i.val with
  | 0 => match j.val with | 0 => true | _ => false
  | 1 => match j.val with | 1 => true | _ => false
  | 2 => match j.val with | 2 => true | _ => false
  | 3 => match j.val with | 3 | 10 => true | _ => false
  | 4 => match j.val with | 4 | 17 => true | _ => false
  | 5 => match j.val with | 5 | 18 => true | _ => false
  | 6 => match j.val with | 6 | 11 | 17 | 18 => true | _ => false
  | 7 => match j.val with | 7 | 19 => true | _ => false
  | 8 => match j.val with | 8 | 12 | 17 | 19 => true | _ => false
  | 9 => match j.val with | 9 | 13 | 18 | 19 => true | _ => false
  | 10 => match j.val with | 10 => true | _ => false
  | 11 => match j.val with | 11 => true | _ => false
  | 12 => match j.val with | 12 => true | _ => false
  | 13 => match j.val with | 13 => true | _ => false
  | 14 => match j.val with | 14 | 17 => true | _ => false
  | 15 => match j.val with | 15 | 18 => true | _ => false
  | 16 => match j.val with | 16 | 19 => true | _ => false
  | 17 => match j.val with | 17 => true | _ => false
  | 18 => match j.val with | 18 => true | _ => false
  | 19 => match j.val with | 19 => true | _ => false
  | _ => false

theorem isDisj_sound : ∀ i j : Fin 20, isDisj i j = true → F7.L i ∩ F7.L j = ∅ := by
  decide

theorem isSub_sound : ∀ i j : Fin 20, isSub i j = true → F7.L i ⊆ F7.L j := by
  decide

theorem not_realizable_of_r1 {x : F7.X} {i j : Fin 20}
    (hi : x i = true) (hj : x j = true) (hd : isDisj i j = true) : ¬ realizable F7.L x := by
  intro hx
  have hne := hx.1 i j hi hj
  rw [isDisj_sound i j hd] at hne
  exact Finset.not_nonempty_empty hne

theorem not_realizable_of_r2 {x : F7.X} {i j : Fin 20}
    (hi : x i = true) (hj : x j = false) (hs : isSub i j = true) : ¬ realizable F7.L x := by
  intro hx
  have hxj := hx.2 i j hi (isSub_sound i j hs)
  rw [hj] at hxj
  exact Bool.false_ne_true hxj

def checkEdges (root : CertTrie) (w : Word20) (v : Val24) : Bool :=
  (w.b0 || match root.lookup w.flip0 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b1 || match root.lookup w.flip1 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b2 || match root.lookup w.flip2 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b3 || match root.lookup w.flip3 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b4 || match root.lookup w.flip4 with | some v' => Nat.ble (v.l1 v') 24 | none => true) &&
  (w.b5 || match root.lookup w.flip5 with | some v' => Nat.ble (v.l1 v') 24 | none => true) &&
  (w.b6 || match root.lookup w.flip6 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b7 || match root.lookup w.flip7 with | some v' => Nat.ble (v.l1 v') 24 | none => true) &&
  (w.b8 || match root.lookup w.flip8 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b9 || match root.lookup w.flip9 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b10 || match root.lookup w.flip10 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b11 || match root.lookup w.flip11 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b12 || match root.lookup w.flip12 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b13 || match root.lookup w.flip13 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b14 || match root.lookup w.flip14 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b15 || match root.lookup w.flip15 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b16 || match root.lookup w.flip16 with | some v' => Nat.ble (v.l1 v') 6 | none => true) &&
  (w.b17 || match root.lookup w.flip17 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b18 || match root.lookup w.flip18 with | some v' => Nat.ble (v.l1 v') 12 | none => true) &&
  (w.b19 || match root.lookup w.flip19 with | some v' => Nat.ble (v.l1 v') 12 | none => true)

theorem checkEdges_sound (root : CertTrie) (w : Word20) (v : Val24)
    (h : checkEdges root w v = true) (i : Fin 20) (h0 : w.get i = false)
    (v' : Val24) (hv' : root.lookup (w.flip i) = some v') :
    v.l1 v' ≤ 6 * F7.alpha i := by
  simp only [checkEdges, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,e8⟩,e9⟩,e10⟩,e11⟩,e12⟩,e13⟩,e14⟩,e15⟩,e16⟩,e17⟩,e18⟩,e19⟩
  fin_cases i
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e0
    exact Nat.le_of_ble_eq_true e0
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e1
    exact Nat.le_of_ble_eq_true e1
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e2
    exact Nat.le_of_ble_eq_true e2
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e3
    exact Nat.le_of_ble_eq_true e3
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e4
    exact Nat.le_of_ble_eq_true e4
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e5
    exact Nat.le_of_ble_eq_true e5
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e6
    exact Nat.le_of_ble_eq_true e6
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e7
    exact Nat.le_of_ble_eq_true e7
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e8
    exact Nat.le_of_ble_eq_true e8
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e9
    exact Nat.le_of_ble_eq_true e9
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e10
    exact Nat.le_of_ble_eq_true e10
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e11
    exact Nat.le_of_ble_eq_true e11
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e12
    exact Nat.le_of_ble_eq_true e12
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e13
    exact Nat.le_of_ble_eq_true e13
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e14
    exact Nat.le_of_ble_eq_true e14
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e15
    exact Nat.le_of_ble_eq_true e15
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e16
    exact Nat.le_of_ble_eq_true e16
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e17
    exact Nat.le_of_ble_eq_true e17
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e18
    exact Nat.le_of_ble_eq_true e18
  · simp only [Word20.get] at h0
    simp only [Word20.flip] at hv'
    rw [h0, Bool.false_or, hv'] at e19
    exact Nat.le_of_ble_eq_true e19

def checkLeaf (root : CertTrie) (w : Word20) (v : Val24) : Bool :=
  v.bounded6 &&
  (match root.lookup w.rotW with | some v' => v'.eqb v.rotV | none => false) &&
  (match root.lookup w.tauW with | some v' => v'.eqb v.tauV | none => false) &&
  (match root.lookup w.sW   with | some v' => v'.eqb v.sV   | none => false) &&
  checkEdges root w v

def checkSub (root : CertTrie) : (d : Nat) → Word20 → CertTrie → Bool
  | d, w, .r1 i j => Nat.blt i.val d && Nat.blt j.val d && w.get i && w.get j && isDisj i j
  | d, w, .r2 i j => Nat.blt i.val d && Nat.blt j.val d && w.get i && (!w.get j) && isSub i j
  | 20, w, .leaf v => checkLeaf root w v
  | _, _, .leaf _ => false
  | d, w, .node l r =>
      if h : d < 20 then
        checkSub root (d + 1) (w.set false ⟨d, h⟩) l &&
        checkSub root (d + 1) (w.set true ⟨d, h⟩) r
      else false

/-- Helper: `lookup` parameterized by depth `d ≤ 20`. -/
def CertTrie.lookupAt : Nat → CertTrie → Word20 → Option Val24
  | 0, t, w => CertTrie.lookup0 t w
  | 1, t, w => CertTrie.lookup1 t w
  | 2, t, w => CertTrie.lookup2 t w
  | 3, t, w => CertTrie.lookup3 t w
  | 4, t, w => CertTrie.lookup4 t w
  | 5, t, w => CertTrie.lookup5 t w
  | 6, t, w => CertTrie.lookup6 t w
  | 7, t, w => CertTrie.lookup7 t w
  | 8, t, w => CertTrie.lookup8 t w
  | 9, t, w => CertTrie.lookup9 t w
  | 10, t, w => CertTrie.lookup10 t w
  | 11, t, w => CertTrie.lookup11 t w
  | 12, t, w => CertTrie.lookup12 t w
  | 13, t, w => CertTrie.lookup13 t w
  | 14, t, w => CertTrie.lookup14 t w
  | 15, t, w => CertTrie.lookup15 t w
  | 16, t, w => CertTrie.lookup16 t w
  | 17, t, w => CertTrie.lookup17 t w
  | 18, t, w => CertTrie.lookup18 t w
  | 19, t, w => CertTrie.lookup19 t w
  | 20, t, w => CertTrie.lookup20 t w
  | _, _, _ => none

theorem lookupAt_node (d : Nat) (h : d < 20) (l r : CertTrie) (w : Word20) :
    CertTrie.lookupAt d (.node l r) w =
      if w.get ⟨d, h⟩ then CertTrie.lookupAt (d + 1) r w else CertTrie.lookupAt (d + 1) l w := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | n + 20 => exact absurd h (by omega)

theorem Word20.get_set_same (w : Word20) (val : Bool) (k : Fin 20) :
    (w.set val k).get k = val := by
  fin_cases k <;> rfl

theorem Word20.get_set_ne (w : Word20) (val : Bool) (k j : Fin 20) (h : j ≠ k) :
    (w.set val k).get j = w.get j := by
  fin_cases k <;> fin_cases j <;> first | rfl | exact absurd rfl h

theorem Word20.eq_of_get_eq {a b : Word20} (h : ∀ i : Fin 20, a.get i = b.get i) : a = b := by
  rw [← Word20.ofFn_get a, ← Word20.ofFn_get b]
  congr 1; funext i; exact h i

/-- Soundness of `checkSub`: if `checkSub root d pref ct = true`, then for EVERY realizable
`w : Word20` agreeing with `pref` on coordinates `< d`, `lookupAt d ct w = some v`
with `checkLeaf root w v = true`. -/
theorem checkSub_sound (root : CertTrie) (d : Nat) (pref : Word20) (ct : CertTrie)
    (hchk : checkSub root d pref ct = true)
    (w : Word20) (hreal : realizable F7.L w.get)
    (hagree : ∀ k : Fin 20, k.val < d → w.get k = pref.get k) :
    ∃ v, CertTrie.lookupAt d ct w = some v ∧ checkLeaf root w v = true := by
  induction ct generalizing d pref with
  | r1 i j =>
    simp only [checkSub, Bool.and_eq_true, Nat.blt_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hi, hj⟩, hpi⟩, hpj⟩, hdisj⟩
    exact False.elim (not_realizable_of_r1 ((hagree i hi).trans hpi) ((hagree j hj).trans hpj) hdisj hreal)
  | r2 i j =>
    simp only [checkSub, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨hi, hj⟩, hpi⟩, hpj⟩, hsub⟩
    exact False.elim (not_realizable_of_r2 ((hagree i hi).trans hpi) ((hagree j hj).trans hpj) hsub hreal)
  | leaf v =>
    match d with
    | 20 =>
      have hw : w = pref := Word20.eq_of_get_eq fun k => hagree k k.isLt
      subst hw
      exact ⟨v, rfl, hchk⟩
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
    | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | n + 21 =>
      simp [checkSub] at hchk
  | node l r ihl ihr =>
    simp only [checkSub] at hchk
    split at hchk
    · rename_i hd
      simp only [Bool.and_eq_true] at hchk
      rw [lookupAt_node d hd]
      cases hwd : w.get ⟨d, hd⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ihl (d + 1) (pref.set false ⟨d, hd⟩) hchk.1 ?_
        intro k hk
        by_cases hkd : k.val = d
        · have hkeq : k = ⟨d, hd⟩ := Fin.ext hkd
          subst hkeq; rw [Word20.get_set_same, hwd]
        · have hlt : k.val < d := by omega
          have hne : k ≠ ⟨d, hd⟩ := fun heq => hkd (congrArg Fin.val heq)
          rw [Word20.get_set_ne _ _ _ _ hne, hagree k hlt]
      · simp only [↓reduceIte]
        refine ihr (d + 1) (pref.set true ⟨d, hd⟩) hchk.2 ?_
        intro k hk
        by_cases hkd : k.val = d
        · have hkeq : k = ⟨d, hd⟩ := Fin.ext hkd
          subst hkeq; rw [Word20.get_set_same, hwd]
        · have hlt : k.val < d := by omega
          have hne : k ≠ ⟨d, hd⟩ := fun heq => hkd (congrArg Fin.val heq)
          rw [Word20.get_set_ne _ _ _ _ hne, hagree k hlt]
    · simp at hchk

theorem L_injective : Function.Injective F7.L := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

theorem l1_symm {m : Nat} (u v : Fin m → Nat) : Counts.l1 u v = Counts.l1 v u := by
  unfold Counts.l1
  exact Finset.sum_congr rfl fun j _ => Nat.dist_comm (u j) (v j)

/-- Assemble a `Cert L R alpha beta (realizable L) 6` + all three Stab(F7) equivariances
from a single root `CertTrie` check + 8 pin checks. -/
def certOfCheck (ct : CertTrie)
    (hchk : checkSub ct 0 (Word20.ofFn fun _ => false) ct = true)
    (hpins : ∀ c : Fin 8,
      ct.lookup (Word20.ofFn (pin F7.L c)) =
        some ⟨if pin F7.R c ⟨0, by decide⟩ then 6 * F7.beta ⟨0, by decide⟩ else 0, if pin F7.R c ⟨1, by decide⟩ then 6 * F7.beta ⟨1, by decide⟩ else 0, if pin F7.R c ⟨2, by decide⟩ then 6 * F7.beta ⟨2, by decide⟩ else 0, if pin F7.R c ⟨3, by decide⟩ then 6 * F7.beta ⟨3, by decide⟩ else 0, if pin F7.R c ⟨4, by decide⟩ then 6 * F7.beta ⟨4, by decide⟩ else 0, if pin F7.R c ⟨5, by decide⟩ then 6 * F7.beta ⟨5, by decide⟩ else 0, if pin F7.R c ⟨6, by decide⟩ then 6 * F7.beta ⟨6, by decide⟩ else 0, if pin F7.R c ⟨7, by decide⟩ then 6 * F7.beta ⟨7, by decide⟩ else 0, if pin F7.R c ⟨8, by decide⟩ then 6 * F7.beta ⟨8, by decide⟩ else 0, if pin F7.R c ⟨9, by decide⟩ then 6 * F7.beta ⟨9, by decide⟩ else 0, if pin F7.R c ⟨10, by decide⟩ then 6 * F7.beta ⟨10, by decide⟩ else 0, if pin F7.R c ⟨11, by decide⟩ then 6 * F7.beta ⟨11, by decide⟩ else 0, if pin F7.R c ⟨12, by decide⟩ then 6 * F7.beta ⟨12, by decide⟩ else 0, if pin F7.R c ⟨13, by decide⟩ then 6 * F7.beta ⟨13, by decide⟩ else 0, if pin F7.R c ⟨14, by decide⟩ then 6 * F7.beta ⟨14, by decide⟩ else 0, if pin F7.R c ⟨15, by decide⟩ then 6 * F7.beta ⟨15, by decide⟩ else 0, if pin F7.R c ⟨16, by decide⟩ then 6 * F7.beta ⟨16, by decide⟩ else 0, if pin F7.R c ⟨17, by decide⟩ then 6 * F7.beta ⟨17, by decide⟩ else 0, if pin F7.R c ⟨18, by decide⟩ then 6 * F7.beta ⟨18, by decide⟩ else 0, if pin F7.R c ⟨19, by decide⟩ then 6 * F7.beta ⟨19, by decide⟩ else 0, if pin F7.R c ⟨20, by decide⟩ then 6 * F7.beta ⟨20, by decide⟩ else 0, if pin F7.R c ⟨21, by decide⟩ then 6 * F7.beta ⟨21, by decide⟩ else 0, if pin F7.R c ⟨22, by decide⟩ then 6 * F7.beta ⟨22, by decide⟩ else 0, if pin F7.R c ⟨23, by decide⟩ then 6 * F7.beta ⟨23, by decide⟩ else 0⟩) :
    { C : Cert F7.L F7.R F7.alpha F7.beta (realizable F7.L) 6 //
       C.Equivariant F7.rot F7.rho ∧ C.Equivariant F7.rotT F7.rhoTau ∧ C.Equivariant F7.rotS F7.rhoS } := by
  let f : F7.X → Fin 24 → Nat := fun x =>
    match ct.lookup (Word20.ofFn x) with
    | some v => v.get
    | none => Val24.zero.get
  have hleaf : ∀ x, realizable F7.L x →
      ∃ v, ct.lookup (Word20.ofFn x) = some v ∧ checkLeaf ct (Word20.ofFn x) v = true := by
    intro x hx
    exact checkSub_sound ct 0 (Word20.ofFn fun _ => false) ct hchk (Word20.ofFn x)
      (by simpa [Word20.get_ofFn] using hx) (fun k hk => absurd hk (Nat.not_lt_zero _))
  have hpin_mem : ∀ c : Fin 8, realizable F7.L (pin F7.L c) := by
    intro c
    constructor
    · intro i j hi hj
      exact ⟨c, Finset.mem_inter.mpr ⟨of_decide_eq_true hi, of_decide_eq_true hj⟩⟩
    · intro i j hi hsub
      exact decide_eq_true (hsub (of_decide_eq_true hi))
  have hbound : ∀ x, realizable F7.L x → ∀ j, f x j ≤ 6 * F7.beta j := by
    intro x hx j
    obtain ⟨v, hv, hcl⟩ := hleaf x hx
    simp only [f, hv]
    simp only [checkLeaf, Bool.and_eq_true] at hcl
    exact Val24.bounded6_sound hcl.1.1.1.1 j
  have hboundary : ∀ c j, f (pin F7.L c) j = if pin F7.R c j then 6 * F7.beta j else 0 := by
    intro c j
    dsimp only [f]
    rw [hpins c]
    fin_cases j <;> rfl
  have hedges_false : ∀ x, realizable F7.L x → ∀ i, x i = false →
      realizable F7.L (Function.update x i (!(x i))) →
      Counts.l1 (f x) (f (Function.update x i (!(x i)))) ≤ 6 * F7.alpha i := by
    intro x hx i hxi0 hxi
    obtain ⟨v, hv, hcl⟩ := hleaf x hx
    obtain ⟨v', hv', _⟩ := hleaf (Function.update x i (!(x i))) hxi
    have hflip_eq : (Word20.ofFn x).flip i = Word20.ofFn (Function.update x i (!(x i))) := by
      apply Word20.eq_of_get_eq
      intro k
      rw [Word20.get_flip, Word20.get_ofFn, Word20.get_ofFn]
    simp only [f, hv, hv']
    simp only [checkLeaf, Bool.and_eq_true] at hcl
    rw [Val24.l1_eq]
    exact checkEdges_sound ct (Word20.ofFn x) v hcl.2 i (by rw [Word20.get_ofFn]; exact hxi0)
      v' (by rw [hflip_eq]; exact hv')
  have hedges : ∀ x, realizable F7.L x → ∀ i, realizable F7.L (Function.update x i (!(x i))) →
      Counts.l1 (f x) (f (Function.update x i (!(x i)))) ≤ 6 * F7.alpha i := by
    intro x hx i hxi
    by_cases hbit : x i = false
    · exact hedges_false x hx i hbit hxi
    · have hbit1 : x i = true := by cases h : x i <;> simp_all
      let x' := Function.update x i (!(x i))
      have hx'i : x' i = false := by simp [x', hbit1]
      have hback : Function.update x' i (!(x' i)) = x := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [x', hbit1]
        · simp [x', hk]
      have hle := hedges_false x' hxi i hx'i (by rw [hback]; exact hx)
      rw [hback, l1_symm] at hle
      exact hle
  have hcontracts : ∀ x, realizable F7.L x → ∀ y, realizable F7.L y →
      Counts.l1 (f x) (f y) ≤ 6 * distance F7.alpha x y :=
    realizable_edges_suffice F7.L L_injective f F7.alpha 6 hedges
  let C : Cert F7.L F7.R F7.alpha F7.beta (realizable F7.L) 6 :=
    ⟨f, hpin_mem, hbound, hboundary, hcontracts⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x hx j
    obtain ⟨v, hv, hcl⟩ := hleaf x hx
    simp only [checkLeaf, Bool.and_eq_true] at hcl
    have hrot_eq : (Word20.ofFn x).rotW = Word20.ofFn (F7.rot x) := by
      apply Word20.eq_of_get_eq; intro k; rw [Word20.get_rotW, Word20.get_ofFn, Word20.get_ofFn]
    have h1 := hcl.1.1.1.2
    rw [hrot_eq] at h1
    cases hl : ct.lookup (Word20.ofFn (F7.rot x)) with
    | none => simp [hl] at h1
    | some v' =>
      simp only [hl] at h1
      have hveq : v' = v.rotV := Val24.eq_of_eqb h1
      simp only [C, f, hl, hv, hveq, Val24.get_rotV]
  · intro x hx j
    obtain ⟨v, hv, hcl⟩ := hleaf x hx
    simp only [checkLeaf, Bool.and_eq_true] at hcl
    have htau_eq : (Word20.ofFn x).tauW = Word20.ofFn (F7.rotT x) := by
      apply Word20.eq_of_get_eq; intro k; rw [Word20.get_tauW, Word20.get_ofFn, Word20.get_ofFn]
    have h1 := hcl.1.1.2
    rw [htau_eq] at h1
    cases hl : ct.lookup (Word20.ofFn (F7.rotT x)) with
    | none => simp [hl] at h1
    | some v' =>
      simp only [hl] at h1
      have hveq : v' = v.tauV := Val24.eq_of_eqb h1
      simp only [C, f, hl, hv, hveq, Val24.get_tauV]
  · intro x hx j
    obtain ⟨v, hv, hcl⟩ := hleaf x hx
    simp only [checkLeaf, Bool.and_eq_true] at hcl
    have hs_eq : (Word20.ofFn x).sW = Word20.ofFn (F7.rotS x) := by
      apply Word20.eq_of_get_eq; intro k; rw [Word20.get_sW, Word20.get_ofFn, Word20.get_ofFn]
    have h1 := hcl.1.2
    rw [hs_eq] at h1
    cases hl : ct.lookup (Word20.ofFn (F7.rotS x)) with
    | none => simp [hl] at h1
    | some v' =>
      simp only [hl] at h1
      have hveq : v' = v.sV := Val24.eq_of_eqb h1
      simp only [C, f, hl, hv, hveq, Val24.get_sV]

end Emergence.F7.Scale6
