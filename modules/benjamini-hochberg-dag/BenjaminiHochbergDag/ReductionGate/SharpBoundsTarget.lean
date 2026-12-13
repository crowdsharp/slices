import BenjaminiHochbergDag.Specs

open scoped Classical

namespace BenjaminiHochbergDag.ReductionGate


theorem reduction_gate_ok : BenjaminiHochbergDag.Specs.ReductionGateSpec := by
  intro dom attain preserve m hm α hα _ P i
  let P₀ := Function.update P i 0
  let k₀ := Specs.bhRejectCount α P₀
  obtain ⟨hfloor, hupper, hdom⟩ := dom m hm α hα P i
  change 1 ≤ k₀ at hfloor
  change k₀ ≤ m at hupper
  change Specs.bhRejectCount α P ≤ k₀ at hdom
  refine ⟨hfloor, ?_⟩
  constructor
  · intro h
    have heq : Specs.bhRejectCount α P = k₀ :=
      le_antisymm hdom (preserve m hm α hα P i hfloor hupper (attain m hm α P₀ hfloor) h)
    exact ⟨heq, by rwa [heq]⟩
  · rintro ⟨heq, h⟩
    simpa only [heq] using h

end BenjaminiHochbergDag.ReductionGate
