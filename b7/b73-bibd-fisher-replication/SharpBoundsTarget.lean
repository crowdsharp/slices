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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b73-bibd-fisher-replication/ (exclude .lake/) -/


namespace SharpBounds

/-- BIBD incidence double-counting ratio: `v*r = b*k ∧ v*r > 0 → C ≤ (b*k)/(v*r)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ v r b k : ℝ, 0 < v * r → v * r = b * k → C ≤ (b * k) / (v * r)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro v r b k hpos h
  rw [← h, div_self (ne_of_gt hpos)]

end SharpBounds

#print axioms SharpBounds.target_bound
