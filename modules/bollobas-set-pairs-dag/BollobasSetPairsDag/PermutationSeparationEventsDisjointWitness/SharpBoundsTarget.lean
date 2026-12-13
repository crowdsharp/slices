import BollobasSetPairsDag.Specs

open scoped Classical

namespace BollobasSetPairsDag.PermutationSeparationEventsDisjointWitness


theorem perm_sep_disjoint_ok : BollobasSetPairsDag.Specs.PermutationSeparationEventsDisjointWitnessSpec := by
  intro N m A B π i j _ cross first second
  by_contra h
  obtain ⟨a, ha⟩ := cross i j h
  obtain ⟨b, hb⟩ := cross j i (fun hj => h hj.symm)
  obtain ⟨haA, haB⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbA, hbB⟩ := Finset.mem_inter.mp hb
  exact (not_lt_of_ge (second b hbA a haB).le) (first a haA b hbB)

end BollobasSetPairsDag.PermutationSeparationEventsDisjointWitness
