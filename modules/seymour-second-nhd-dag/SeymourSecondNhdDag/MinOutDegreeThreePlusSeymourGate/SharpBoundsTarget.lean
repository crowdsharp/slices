import SeymourSecondNhdDag.Specs

open scoped Classical

namespace SeymourSecondNhdDag.MinOutDegreeThreePlusSeymourGate


theorem outdeg3_plus_seymour_gate_ok : SeymourSecondNhdDag.Specs.MinOutDegreeThreePlusSeymourGateSpec := by
  intro low small two tail n hn A hlo hasym
  by_cases hnsmall : n ≤ 6
  · exact small n hn hnsmall A hlo hasym
  by_cases hlow : ∃ v, (Specs.firstOut A v).card ≤ 1
  · exact low n hn A hlo hasym hlow
  have hmin : ∀ v, 2 ≤ (Specs.firstOut A v).card := by
    intro v
    by_contra! hbad
    exact hlow ⟨v, by omega⟩
  by_cases htwo : ∃ v, (Specs.firstOut A v).card = 2
  · exact two n hn A hlo hasym hmin htwo
  apply tail n (by omega) A hlo hasym
  intro v
  have hv := hmin v
  by_contra! hbad
  exact htwo ⟨v, by omega⟩

end SeymourSecondNhdDag.MinOutDegreeThreePlusSeymourGate
