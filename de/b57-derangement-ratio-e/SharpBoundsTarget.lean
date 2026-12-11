import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Positivity.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under de/b57-derangement-ratio-e/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Derangement Probability Approximation:
    for all `n ≥ 1`, `|(∑_{k=0}^n (-1)^k / k!) - exp(-1)| ≤ C / (n + 1)!` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |(∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) / (Nat.factorial k : ℝ)) - Real.exp (-1)| ≤
      C / (Nat.factorial (n + 1) : ℝ)

theorem target_bound : target_pred (1) := by
  intro n _
  let f (i : ℕ) : ℝ := 1 / (Nat.factorial i : ℝ)
  have hf : Antitone f := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.monotone_factorial hab
  have hs : Summable f := by
    simpa only [f, one_pow] using (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  have hexp : (∑' i : ℕ, (-1 : ℝ) ^ i * f i) = Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [f, mul_one_div] using (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  have herr := alternating_series_error_bound f hf hs (n + 1)
  rw [hexp, abs_sub_comm] at herr
  simpa only [f, mul_one_div] using herr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
