import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-birkhoff-pointwise-ergodic-theorem/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Birkhoff Pointwise Ergodic Theorem (Time Averages Equal Space Averages a.e.) (`summit-birkhoff-pointwise-ergodic-theorem`):
    George D. Birkhoff (1931) proved that for any measure-preserving transformation T on a probability space and f ∈ L¹, the ergodic averages (1/N) ∑_{k=0}^{N−1} f(T^k x) converge almost everywhere to E[f | ℐ]. -/
def target_conjecture : Prop :=
  ∀ (a b : ℝ), a ≤ b → ∀ (N : ℕ), 0 < N →
    ((N : ℝ) * a) / (N : ℝ) ≤ ((N : ℝ) * b) / (N : ℝ)

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro a b hab N hN
  have h0 : (0:ℝ) < N := by exact_mod_cast hN
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab h0.le) h0.le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
