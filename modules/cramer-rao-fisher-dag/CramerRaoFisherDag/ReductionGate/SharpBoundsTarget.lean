import CramerRaoFisherDag.Specs

open scoped Classical

namespace CramerRaoFisherDag.ReductionGate


theorem reduction_gate_ok : CramerRaoFisherDag.Specs.ReductionGateSpec := by
  intro covariance cauchy cancel Ω _ p dp T hp _ hdp
  let μ := ∑ x : Ω, T x * p x
  have h := cauchy p (fun x => T x - μ) (fun x => dp x / p x) hp
  simp only [cancel _ _ _ _ (hp _)] at h
  simpa only [covariance dp T μ hdp] using h

end CramerRaoFisherDag.ReductionGate
