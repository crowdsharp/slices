import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24MersenneWagstaffLpwConstBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24MersenneWagstaffLpwConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b24-mersenne-wagstaff-lpw-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lenstra–Pomerance–Wagstaff constant `exp(γ) / log 2` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B24MersenneWagstaffLpwConstBound (W : ℝ) : Prop :=
  ∃ (γ : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) - Real.log (n + 1))
      Filter.atTop (nhds γ) ∧
    (lo : ℝ) ≤ Real.exp γ / Real.log 2 ∧ Real.exp γ / Real.log 2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : B24MersenneWagstaffLpwConstBound (1/10000000000) := by
  let L : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log 2
  obtain ⟨lo, hlo, hlo'⟩ := exists_rat_btwn (show L - (1 : ℝ)/20000000000 < L by linarith)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rat_btwn (show L < L + (1 : ℝ)/20000000000 by linarith)
  refine ⟨Real.eulerMascheroniConstant, lo, hi, ?_, hlo'.le, hhi.le, by linarith⟩
  simpa only [harmonic, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_inv, Rat.cast_add, Nat.cast_add, Nat.cast_one, one_div] using
    Real.tendsto_harmonic_sub_log_add_one

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
