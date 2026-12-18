module
public import Emergence.F7Native872.Data
import Mathlib.Order.Fin.Basic

@[expose] public section
namespace Emergence.F7.Native872

/-- Interpret the first native input coordinate as the least significant bit. -/
private def wordMask (x : X) : Nat :=
  (List.ofFn x).foldr (fun b rest => b.toNat + 2 * rest) 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
/-- The rows represent 872 different cube words. The TSV is strictly ordered by mask. -/
theorem distinctWords :
    Function.Injective (fun (s : Fin 872) (i : Fin 20) => (inputCol i).testBit s.val) := by
  let word := fun (s : Fin 872) (i : Fin 20) => (inputCol i).testBit s.val
  have ordered : StrictMono (wordMask ∘ word) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    decide +kernel
  exact fun _ _ h => ordered.injective (congrArg wordMask h)

end Emergence.F7.Native872
