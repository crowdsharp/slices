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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b73-matroid-dual-rank-sum/ (exclude .lake/) -/


namespace SharpBounds

/-- Matroid dual rank sum `k + (n - k) ≥ C * n` for `k ≤ n` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n → C * (n : ℝ) ≤ ((k + (n - k) : ℕ) : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n k hk
  simp only [one_mul]
  exact_mod_cast (show n ≤ k+(n-k) by omega)

end SharpBounds

#print axioms SharpBounds.target_bound
