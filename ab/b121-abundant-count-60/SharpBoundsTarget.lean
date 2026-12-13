/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ab/b121-abundant-count-60/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum

namespace CrowdSharpAbundance

def count (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter fun m => 2 * m < ∑ d ∈ Nat.divisors m, d).card

end CrowdSharpAbundance

namespace SharpBounds

/-- Abundant Integer Count A(60) ≥ C (Exact 12) (Abundant density checkpoint A(60)/60 ≈ 0.2000). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun m => 2 * m < ∑ d ∈ Nat.divisors m, d) (Finset.Icc 1 60)).card : ℝ)

theorem target_bound : target_pred 12 := by
  change (12 : ℝ) ≤ (CrowdSharpAbundance.count 60 : ℝ)
  have h : CrowdSharpAbundance.count 60 = 12 := by decide +kernel
  norm_num [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
