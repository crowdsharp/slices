import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under so/b34-sophie-germain-mod30-admissible-classes/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of Admissible Residue Classes Modulo 30 for Sophie Germain Primes p > 5 (`#{0 <= r < 30 : gcd(r, 30) = 1 and gcd(2r + 1, 30) = 1} = C = 3  ({11, 23, 29})`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.range 30).filter (fun r => Nat.Coprime r 30 ∧ Nat.Coprime (2 * r + 1) 30)).card : ℝ) = C

theorem target_bound : target_pred (3) := by
  have h : ((Finset.range 30).filter (fun r => Nat.Coprime r 30 ∧ Nat.Coprime (2 * r + 1) 30)).card = 3 := by decide
  exact congrArg (fun n : ℕ => (n : ℝ)) h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
