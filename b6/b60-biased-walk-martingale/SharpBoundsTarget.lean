module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b60-biased-walk-martingale/ (exclude .lake/) -/


namespace SharpBounds

/-- De Moivre's biased random walk martingale identity: `p*(q/p)^(k+1) + q*(q/p)^(k-1) ≥ C * (q/p)^k` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p q : ℝ) (k : ℕ), 0 < p → 0 < q → p + q = 1 → 1 ≤ k →
    C * (q / p) ^ k ≤ p * (q / p) ^ (k + 1) + q * (q / p) ^ (k - 1)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro p q k hp _ hpq hk
  have hm : p * (q / p) = q := by field_simp [ne_of_gt hp]
  cases k with
  | zero => omega
  | succ k =>
    change 1 * (q / p) ^ (k + 1) ≤ p * (q / p) ^ (k + 1 + 1) + q * (q / p) ^ k
    have h₁ : p * (q / p) ^ (k + 1 + 1) = q * (q / p) ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, hm]
    have h₂ : q * (q / p) ^ k = p * (q / p) ^ (k + 1) := by
      rw [pow_succ', ← mul_assoc, hm]
    rw [one_mul, h₁, h₂, ← add_mul, add_comm q p, hpq, one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
