module

public import Emergence.FractionalContraction
public import Emergence.F7Scale6
public import Emergence.Realizable

@[expose] public section
namespace Emergence.F7

/-- The verified scale-six restricted integer certificate entails an unscaled real
count contraction on every one of the 20-bit input words. -/
theorem fullCubeReal : Nonempty (Fractional.RealCert L R (fun i => (alpha i : NNReal))
    (fun j => (beta j : NNReal))) := by
  apply Fractional.graph_valid_real
  intro t b g
  exact scale6_equivariant.val.sound (by decide) g (Weighted.realizable_covered g L)

end Emergence.F7
