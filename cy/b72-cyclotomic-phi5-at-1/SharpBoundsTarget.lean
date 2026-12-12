import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cy/b72-cyclotomic-phi5-at-1/ (exclude .lake/) -/


namespace SharpBounds

/-- Prime cyclotomic evaluation `∑_{k<5} 1^k ≥ C` (`C = 5`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Polynomial.eval 1 (Polynomial.cyclotomic 5 ℤ) : ℤ) : ℝ)

theorem target_bound : target_pred (5) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  change (5 : ℝ) ≤ ((Polynomial.eval 1 (Polynomial.cyclotomic 5 ℤ) : ℤ) : ℝ)
  rw [Polynomial.eval_one_cyclotomic_prime]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
