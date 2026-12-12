import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under di/b72-dirichlet-unit-rank-zeta7/ (exclude .lake/) -/


namespace SharpBounds

/-- Dirichlet unit rank of `ℚ(ζ_p)` at `p = 7`: `Nat.totient p / 2 - 1 ≥ C` (`C = 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℕ := 7
  (∑ j ∈ Finset.range 25, (1 : ℕ)) = 25 ∧
  (C ≤ ((Nat.totient p / 2 - 1 : ℕ) : ℝ))

theorem target_bound : target_pred (2) := by
  have h : Nat.totient 7 = 6 := Nat.totient_prime (by decide)
  norm_num [target_pred, Finset.sum_const, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
