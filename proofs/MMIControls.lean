module

import Emergence.MMI

namespace MMIControls

open Emergence.Contraction Emergence.MMI

-- Erase the A output bit at A's terminal word (101).
private def wrongBoundary (x : Word 3) : Word 4 :=
  if x = ![true, false, true] then ![false, false, false, true] else table x

theorem boundary_error_detected :
    (∀ x y, hammingDist (wrongBoundary x) (wrongBoundary y) ≤ hammingDist x y) ∧
    ¬ BoundaryCorrect wrongBoundary := by
  unfold BoundaryCorrect
  decide

-- The nonterminal row 111 now sends the unit edge from 011 to an edge of length two.
private def expandsEdge (x : Word 3) : Word 4 :=
  if x = ![true, true, true] then ![true, true, true, true] else table x

theorem distance_error_detected :
    BoundaryCorrect expandsEdge ∧
    ¬ (∀ x y, hammingDist (expandsEdge x) (expandsEdge y) ≤ hammingDist x y) := by
  unfold BoundaryCorrect
  decide

#print axioms boundary_error_detected
#print axioms distance_error_detected

end MMIControls
