module
public import Emergence.F7Native872.Columns
public import Emergence.F7Native872.Data

@[expose] public section
namespace Emergence.F7.Native872

def disagree (s c : Nat) : Nat := if c.testBit s then (2^872 - 1) ^^^ c else c

def inputList : List Nat := (List.ofFn fun i => List.replicate (alpha i) (inputCol i)).flatten

def outputList : List Nat := (List.ofFn outputCols).flatten

def rowMask (s : Nat) : Nat :=
  greaterCols (sumColumns (outputList.map (disagree s))) (sumColumns (inputList.map (disagree s))) 0

private abbrev within (start count : Nat) : Prop :=
  ∀ i : Fin count, rowMask (start + i.val) = 0

private theorem join {start m n : Nat} (l : within start m) (r : within (start + m) n) :
    within start (m + n) := by
  intro i
  by_cases hi : i.val < m
  · exact l ⟨i.val, hi⟩
  · have hi' := i.isLt
    have h := r ⟨i.val - m, by omega⟩
    simpa only [Fin.val_mk, show start + m + (i.val - m) = start + i.val by omega] using h

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

private theorem batch0 : within 0 32 := by decide +kernel
private theorem batch32 : within 32 32 := by decide +kernel
private theorem batch64 : within 64 32 := by decide +kernel
private theorem batch96 : within 96 32 := by decide +kernel
private theorem batch128 : within 128 32 := by decide +kernel
private theorem batch160 : within 160 32 := by decide +kernel
private theorem batch192 : within 192 32 := by decide +kernel
private theorem batch224 : within 224 32 := by decide +kernel
private theorem batch256 : within 256 32 := by decide +kernel
private theorem batch288 : within 288 32 := by decide +kernel
private theorem batch320 : within 320 32 := by decide +kernel
private theorem batch352 : within 352 32 := by decide +kernel
private theorem batch384 : within 384 32 := by decide +kernel
private theorem batch416 : within 416 32 := by decide +kernel
private theorem batch448 : within 448 32 := by decide +kernel
private theorem batch480 : within 480 32 := by decide +kernel
private theorem batch512 : within 512 32 := by decide +kernel
private theorem batch544 : within 544 32 := by decide +kernel
private theorem batch576 : within 576 32 := by decide +kernel
private theorem batch608 : within 608 32 := by decide +kernel
private theorem batch640 : within 640 32 := by decide +kernel
private theorem batch672 : within 672 32 := by decide +kernel
private theorem batch704 : within 704 32 := by decide +kernel
private theorem batch736 : within 736 32 := by decide +kernel
private theorem batch768 : within 768 32 := by decide +kernel
private theorem batch800 : within 800 32 := by decide +kernel
private theorem batch832 : within 832 32 := by decide +kernel
private theorem batch864 : within 864 8 := by decide +kernel
end

private theorem allRows : within 0 872 :=
  join (join (join (join batch0
          (join batch32
            batch64))
        (join (join batch96
            batch128)
          (join batch160
            batch192)))
      (join (join batch224
          (join batch256
            batch288))
        (join (join batch320
            batch352)
          (join batch384
            batch416))))
    (join (join (join batch448
          (join batch480
            batch512))
        (join (join batch544
            batch576)
          (join batch608
            batch640)))
      (join (join batch672
          (join batch704
            batch736))
        (join (join batch768
            batch800)
          (join batch832
            batch864))))

theorem row_bound (s : Fin 872) :
    greaterCols (sumColumns (outputList.map (disagree s.val)))
      (sumColumns (inputList.map (disagree s.val))) 0 = 0 := by
  simpa only [Nat.zero_add, rowMask] using allRows s

end Emergence.F7.Native872
