module
public import Emergence.F7Collar.Block0
public import Emergence.F7Collar.Block1
public import Emergence.F7Collar.Block2
public import Emergence.F7Collar.Block3
public import Emergence.F7Collar.Block4
public import Emergence.F7Collar.Block5
public import Emergence.F7Collar.Block6
public import Emergence.F7Collar.Block7

@[expose] public section
namespace Emergence.F7.Collar

private theorem allRows : InRange 0 19417 :=
  (combine (combine (combine block0
      block1)
    (combine block2
      block3))
  (combine (combine block4
      block5)
    (combine block6
      block7)))

theorem rows (s : Fin 19417) : table.rowMask s.val = 0 := by
  simpa only [Nat.zero_add] using allRows s

end Emergence.F7.Collar
