import ReservoirSamplingDag.Specs

open ReservoirSamplingDag.Specs

namespace ReservoirSamplingDag.RetainedReservoirCaseAdapter

theorem retained_reservoir_case_ok : RetainedReservoirCaseAdapterSpec := by
  classical
  intro t k _ _ Snext hcard hlast
  rw [Finset.sum_eq_single Snext]
  · simp [reservoirTransitionProb, hlast]
  · intro Sprev _ hne
    simp [reservoirTransitionProb, hlast, hne]
  · intro h
    exact (h (by simp [hcard, hlast])).elim

#print axioms retained_reservoir_case_ok

end ReservoirSamplingDag.RetainedReservoirCaseAdapter
