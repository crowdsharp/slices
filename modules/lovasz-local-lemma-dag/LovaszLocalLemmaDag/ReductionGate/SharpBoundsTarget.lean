import LovaszLocalLemmaDag.Specs

open scoped Classical

namespace LovaszLocalLemmaDag.ReductionGate


theorem reduction_gate_ok : LovaszLocalLemmaDag.Specs.ReductionGateSpec := by
  intro inductionBound N m P A dep x hP htotal hx hind hprob
  simpa only [Finset.mem_univ, true_implies] using inductionBound N m P A dep x hP htotal hx hind hprob Finset.univ

end LovaszLocalLemmaDag.ReductionGate
