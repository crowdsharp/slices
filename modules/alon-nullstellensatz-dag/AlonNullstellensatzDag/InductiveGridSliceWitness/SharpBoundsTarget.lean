import AlonNullstellensatzDag.Specs
import Mathlib.Combinatorics.Nullstellensatz

open scoped Classical

namespace AlonNullstellensatzDag.InductiveGridSliceWitness


theorem inductive_grid_slice_ok : AlonNullstellensatzDag.Specs.InductiveGridSliceWitnessSpec := by
  intro n _ _ t P S hd hc hS
  let u := Finsupp.equivFunOnFinite.symm t
  have hu (i : Fin (n + 1)) : u i = t i := rfl
  have hs : u.degree = ∑ i, t i := by
    change (u.sum fun _ (b : ℕ) => b) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [hu]
  have ht : P.totalDegree = u.degree := by
    apply le_antisymm
    · rw [hs]
      exact hd
    · exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero P u hc ht S
    (fun i => by rw [hu]; exact hS i)

end AlonNullstellensatzDag.InductiveGridSliceWitness
