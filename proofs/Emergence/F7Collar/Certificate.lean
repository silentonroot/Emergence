module
public import Emergence.F7TableOrder
public import Emergence.F7Collar.Rows

/-! Native integer certificate on the 19,417 distinct encoded collar words. -/
@[expose] public section
namespace Emergence.F7.Collar
open Weighted Counts

set_option exponentiation.threshold 32768
set_option maxRecDepth 65536

theorem checked : table.Checked where
  rows := rows
  widths := by decide +kernel
  pinWords c := by
    funext i
    revert c i
    decide +kernel
  pinLabels := by decide +kernel

theorem distinctWords : Function.Injective table.word :=
  table.injective_of_orderMask (by decide +kernel)

/-- Native pins, capacity bounds and every pair bound on the literal domain. -/
noncomputable def certificate : Cert L R alpha beta table.domain 1 := table.certificate checked

theorem certificate_labels (s : Fin 19417) : certificate.value (table.word s) = table.label s :=
  table.certificate_labels checked s

end Emergence.F7.Collar
