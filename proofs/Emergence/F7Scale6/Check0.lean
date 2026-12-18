module

public import Emergence.F7Scale6.Root

@[expose] public section
namespace Emergence.F7.Scale6

set_option maxHeartbeats 3000000 in
private theorem check_sub0_0_0 : checkSub rootCert 5 ⟨false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ sub0_0_0 = true := by decide

set_option maxHeartbeats 3000000 in
private theorem check_sub0_0_1 : checkSub rootCert 5 ⟨false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ sub0_0_1 = true := by decide

set_option maxHeartbeats 3000000 in
private theorem check_sub0_1 : checkSub rootCert 4 ⟨false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ sub0_1 = true := by decide

theorem check_sub0 : checkSub rootCert 3 ⟨false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ sub0 = true := by
  change checkSub rootCert 3 ⟨false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ (.node (.node sub0_0_0 sub0_0_1) sub0_1) = true
  simp only [checkSub, show (3 : Nat) < 20 by decide, show (4 : Nat) < 20 by decide,
    ↓reduceDIte, Bool.and_eq_true]
  exact ⟨⟨check_sub0_0_0, check_sub0_0_1⟩, check_sub0_1⟩

end Emergence.F7.Scale6
