import GronwallLyapunovDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

open scoped Classical

namespace GronwallLyapunovDag.DiscreteGronwallEnvelopeWitness


theorem discrete_gronwall_env_ok : GronwallLyapunovDag.Specs.DiscreteGronwallEnvelopeWitnessSpec := by
  intro u a hu h n
  induction n with
  | zero => simp
  | succ n ih =>
    have hcoef : 0 ≤ 1 + a n := add_nonneg zero_le_one (h n).2.1
    calc
      u (n+1) ≤ (1 + a n) * u n := (h n).2.2
      _ ≤ (1 + a n) * (u 0 * Real.exp (∑ k ∈ Finset.range n, a k)) :=
        mul_le_mul_of_nonneg_left ih hcoef
      _ ≤ Real.exp (a n) * (u 0 * Real.exp (∑ k ∈ Finset.range n, a k)) :=
        mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (a n))
          (mul_nonneg hu (Real.exp_nonneg _))
      _ = _ := by rw [Finset.sum_range_succ, Real.exp_add]; ring

end GronwallLyapunovDag.DiscreteGronwallEnvelopeWitness
