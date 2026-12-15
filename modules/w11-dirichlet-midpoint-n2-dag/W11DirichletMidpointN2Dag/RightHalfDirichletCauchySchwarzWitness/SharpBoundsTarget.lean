import W11DirichletMidpointN2Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN2Dag.RightHalfDirichletCauchySchwarzWitness


theorem right_dirichlet_cs_ok : W11DirichletMidpointN2Dag.Specs.RightHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  simp [hzero]

end W11DirichletMidpointN2Dag.RightHalfDirichletCauchySchwarzWitness
