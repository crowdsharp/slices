import ChevalleyWarningDag.Specs
import ChevalleyWarningDag.ZModLowExponentPowerSumZeroWitness
import ChevalleyWarningDag.LowDegreeMvPolyGridSumZeroWitness
import ChevalleyWarningDag.FermatIndicatorZeroCountModPWitness
import ChevalleyWarningDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (p n r : ℕ) [Fact (Nat.Prime p)] (f : Fin r → MvPolynomial (Fin n) (ZMod p)),
    1 ≤ n →
    (∑ j : Fin r, (f j).totalDegree) < n →
    (((Finset.univ.filter (fun x : Fin n → ZMod p =>
      ∀ j : Fin r, MvPolynomial.eval x (f j) = 0)).card : ℕ) % p = 0)

example : target_conjecture = ChevalleyWarningDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ChevalleyWarningDag.ReductionGate.reduction_gate_ok
    ChevalleyWarningDag.ZModLowExponentPowerSumZeroWitness.zmod_pow_sum_zero_ok
    ChevalleyWarningDag.LowDegreeMvPolyGridSumZeroWitness.low_deg_grid_sum_zero_ok
    ChevalleyWarningDag.FermatIndicatorZeroCountModPWitness.fermat_ind_chevalley_ok

end SharpBounds
