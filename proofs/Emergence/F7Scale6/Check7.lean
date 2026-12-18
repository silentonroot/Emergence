module

public import Emergence.F7Scale6.Root

@[expose] public section
namespace Emergence.F7.Scale6

set_option maxHeartbeats 800000 in
theorem check_sub7 : checkSub rootCert 3 ⟨true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ sub7 = true := by decide

end Emergence.F7.Scale6
