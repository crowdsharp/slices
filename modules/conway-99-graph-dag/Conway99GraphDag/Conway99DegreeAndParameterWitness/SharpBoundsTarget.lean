import Conway99GraphDag.Specs

open scoped Classical

namespace Conway99GraphDag.Conway99DegreeAndParameterWitness


theorem conway99_degree_param_ok : Conway99GraphDag.Specs.Conway99DegreeAndParameterWitnessSpec := by
  refine ⟨by decide, ?_⟩
  intro adj h
  simp [h.2.2.1]

end Conway99GraphDag.Conway99DegreeAndParameterWitness
