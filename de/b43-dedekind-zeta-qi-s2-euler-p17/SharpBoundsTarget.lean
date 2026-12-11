import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under de/b43-dedekind-zeta-qi-s2-euler-p17/ (exclude .lake/) -/


namespace SharpBounds

/-- Truncated Dedekind Zeta Euler Product ζ_{ℚ(i); p≤17}(2) ≥ C (Approaching (π²/6) G) (`(4/3) * prod_{p in {5,13,17}} (p^2/(p^2-1))^2 * prod_{p in {3,7,11}} p^4/(p^4-1) >= C  (7/5 -> 1.493370...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (4 / 3 : ℝ) * ((({5, 13, 17} : Finset ℕ)).prod (fun p => (((p ^ 2 : ℕ) : ℝ) / (((p ^ 2 - 1 : ℕ) : ℝ))) ^ 2)) * ((({3, 7, 11} : Finset ℕ)).prod (fun p => ((p ^ 4 : ℕ) : ℝ) / (((p ^ 4 - 1 : ℕ) : ℝ))))

theorem target_bound : target_pred (1711338478778929/1145957404114944) := by
  unfold target_pred
  norm_num [Finset.prod_insert]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
