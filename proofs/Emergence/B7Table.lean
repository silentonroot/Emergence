module

public import Emergence.Cube

/-! Generated from the pinned Hippeläinen TSV by experiments/b7star.py. -/
@[expose] public section
namespace Emergence.B7

def block0 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 0]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 2]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 6]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 8]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 6]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 8]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 14]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 6]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 8]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 12]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 14]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | true, true, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 20]

def block1 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 6]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 8]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 26]

def block2 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 6]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 8]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 26]

def block3 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, true, false => ![0, 0, 0, 0, 1, 1, 28]
  | true, true, true, true => ![0, 0, 0, 0, 2, 2, 28]

def block4 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 6]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 8]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 26]

def block5 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, true, false => ![0, 0, 0, 1, 0, 1, 28]
  | true, true, true, true => ![0, 0, 0, 2, 0, 2, 28]

def block6 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 14]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, true, false => ![0, 0, 0, 2, 1, 0, 27]
  | true, true, true, true => ![0, 0, 0, 2, 2, 0, 28]

def block7 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 24]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 24]
  | false, true, false, true => ![0, 1, 0, 0, 0, 0, 25]
  | false, true, true, false => ![0, 1, 1, 0, 0, 0, 28]
  | false, true, true, true => ![0, 2, 2, 0, 0, 0, 28]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 24]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, false, true, false => ![1, 0, 1, 0, 0, 0, 28]
  | true, false, true, true => ![2, 0, 2, 0, 0, 0, 28]
  | true, true, false, false => ![1, 1, 0, 0, 0, 0, 28]
  | true, true, false, true => ![2, 2, 0, 0, 0, 0, 28]
  | true, true, true, false => ![1, 2, 1, 2, 1, 1, 28]
  | true, true, true, true => ![1, 1, 1, 1, 1, 1, 28]

def block8 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 4]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 6]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 10]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 12]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 10]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 12]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, true, true, true => ![0, 0, 0, 0, 0, 2, 16]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 10]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 12]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 16]
  | true, false, true, true => ![0, 1, 0, 0, 0, 0, 17]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | true, true, true, false => ![0, 0, 1, 0, 0, 0, 21]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 20]

def block9 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 10]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, true, false, true => ![1, 0, 0, 0, 0, 0, 16]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, true, false => ![0, 0, 1, 1, 0, 0, 26]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 26]

def block10 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 10]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 22]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, true, false => ![0, 0, 1, 0, 0, 1, 26]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 26]

def block11 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 24]
  | false, true, false, false => ![2, 0, 0, 0, 0, 0, 20]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, true, false => ![2, 0, 0, 0, 0, 0, 26]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 24]
  | true, false, true, false => ![2, 0, 1, 0, 0, 1, 24]
  | true, false, true, true => ![1, 0, 0, 0, 0, 1, 24]
  | true, true, false, false => ![2, 0, 0, 0, 0, 1, 25]
  | true, true, false, true => ![1, 0, 0, 0, 0, 0, 25]
  | true, true, true, false => ![2, 0, 1, 1, 1, 1, 28]
  | true, true, true, true => ![1, 0, 0, 1, 1, 1, 28]

def block12 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 10]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 12]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, false, true, true => ![0, 0, 0, 2, 0, 0, 16]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, true, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | true, false, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | true, true, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, true, false, true => ![0, 0, 0, 0, 0, 0, 24]
  | true, true, true, false => ![0, 0, 1, 1, 0, 0, 26]
  | true, true, true, true => ![0, 0, 0, 0, 0, 0, 26]

def block13 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, true, false => ![0, 0, 1, 0, 0, 1, 26]
  | false, true, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 24]
  | true, false, true, false => ![2, 0, 0, 0, 0, 0, 26]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, false, false => ![2, 0, 2, 0, 0, 0, 24]
  | true, true, false, true => ![1, 0, 1, 0, 0, 0, 24]
  | true, true, true, false => ![2, 0, 2, 1, 0, 1, 28]
  | true, true, true, true => ![1, 0, 1, 1, 0, 1, 28]

def block14 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 16]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 18]
  | false, false, true, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 20]
  | false, true, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, true, false, true => ![0, 0, 0, 0, 0, 0, 24]
  | false, true, true, false => ![1, 0, 1, 0, 1, 1, 24]
  | false, true, true, true => ![0, 0, 1, 0, 1, 0, 24]
  | true, false, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, false, true => ![0, 0, 0, 0, 0, 0, 22]
  | true, false, true, false => ![0, 1, 1, 0, 0, 0, 26]
  | true, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | true, true, false, false => ![1, 1, 1, 0, 0, 0, 25]
  | true, true, false, true => ![0, 0, 1, 0, 0, 0, 25]
  | true, true, true, false => ![1, 1, 1, 2, 1, 1, 27]
  | true, true, true, true => ![0, 0, 1, 2, 1, 1, 27]

def block15 (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 4, x 5, x 6, x 7 with
  | false, false, false, false => ![0, 0, 0, 0, 0, 0, 22]
  | false, false, false, true => ![0, 0, 0, 0, 0, 0, 24]
  | false, false, true, false => ![0, 1, 0, 0, 0, 1, 26]
  | false, false, true, true => ![0, 0, 0, 0, 0, 0, 26]
  | false, true, false, false => ![2, 1, 0, 0, 0, 1, 24]
  | false, true, false, true => ![1, 1, 0, 0, 0, 0, 24]
  | false, true, true, false => ![2, 1, 1, 0, 1, 1, 28]
  | false, true, true, true => ![1, 1, 1, 0, 1, 0, 28]
  | true, false, false, false => ![1, 0, 1, 0, 0, 1, 25]
  | true, false, false, true => ![1, 0, 0, 0, 0, 1, 25]
  | true, false, true, false => ![2, 1, 1, 0, 1, 1, 28]
  | true, false, true, true => ![2, 1, 0, 0, 0, 1, 28]
  | true, true, false, false => ![2, 1, 2, 0, 0, 1, 28]
  | true, true, false, true => ![1, 1, 1, 0, 0, 1, 28]
  | true, true, true, false => ![2, 2, 2, 2, 2, 2, 28]
  | true, true, true, true => ![2, 1, 1, 2, 2, 2, 28]

def table (x : Fin 8 → Bool) : Fin 7 → Nat :=
  match x 0, x 1, x 2, x 3 with
  | false, false, false, false => block0 x
  | false, false, false, true => block1 x
  | false, false, true, false => block2 x
  | false, false, true, true => block3 x
  | false, true, false, false => block4 x
  | false, true, false, true => block5 x
  | false, true, true, false => block6 x
  | false, true, true, true => block7 x
  | true, false, false, false => block8 x
  | true, false, false, true => block9 x
  | true, false, true, false => block10 x
  | true, false, true, true => block11 x
  | true, true, false, false => block12 x
  | true, true, false, true => block13 x
  | true, true, true, false => block14 x
  | true, true, true, true => block15 x

end Emergence.B7
