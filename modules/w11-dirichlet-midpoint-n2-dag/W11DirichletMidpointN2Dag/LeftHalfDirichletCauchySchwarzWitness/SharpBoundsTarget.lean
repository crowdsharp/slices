import W11DirichletMidpointN2Dag.Specs

open scoped Classical

namespace W11DirichletMidpointN2Dag.LeftHalfDirichletCauchySchwarzWitness


theorem left_dirichlet_cs_ok : W11DirichletMidpointN2Dag.Specs.LeftHalfDirichletCauchySchwarzWitnessSpec := by
  intro u hzero
  simp [hzero]

end W11DirichletMidpointN2Dag.LeftHalfDirichletCauchySchwarzWitness
