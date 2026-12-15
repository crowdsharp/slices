import ReservoirSamplingDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ReservoirSamplingDag.ReductionGate
open ReservoirSamplingDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro retain predecessors absorb t k hk ht S hS
  by_cases hlast : Fin.last t ∈ S
  · let old := Finset.univ.filter (fun T : Finset (Fin (t + 1)) =>
        T.card = k ∧ Fin.last t ∉ T)
    let good := old.filter (fun T => (T ∩ S).card = k - 1)
    let prob : ℝ := (1 / (Nat.choose t k : ℝ)) *
      (((k : ℝ) / ((t + 1 : ℕ) : ℝ)) * (1 / (k : ℝ)))
    have hgood : good.card = t + 1 - k := by
      simpa only [good, old, Finset.filter_filter, and_assoc] using predecessors t k hk ht S hS hlast
    calc
      _ = ∑ T ∈ good, prob := by
        conv_rhs =>
          rw [show good = old.filter (fun T => (T ∩ S).card = k - 1) from rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro T hT
        have hnot : Fin.last t ∉ T := (Finset.mem_filter.mp hT).2.2
        by_cases hcard : (T ∩ S).card = k - 1 <;>
          simp [reservoirTransitionProb, hlast, hcard, hnot, prob]
      _ = ((t + 1 - k : ℕ) : ℝ) * prob := by simp [nsmul_eq_mul, hgood]
      _ = _ := (absorb t k hk ht).2
  · exact (retain t k hk ht S hS hlast).trans (absorb t k hk ht).1
#print axioms reduction_gate_ok
end ReservoirSamplingDag.ReductionGate
