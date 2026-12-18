module

public import Emergence.F7Scale6.Root

@[expose] public section
namespace Emergence.F7.Scale6

set_option maxHeartbeats 3000000 in
theorem check_sub4 : checkSub rootCert 3 ⟨true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩ sub4 = true := by decide

end Emergence.F7.Scale6
