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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b67-fresnel-energy-conservation/ (exclude .lake/) -/


namespace SharpBounds

/-- Fresnel normal-incidence energy conservation `((n1 - n2)/(n1 + n2))^2 + 4*n1*n2/(n1 + n2)^2 ≥ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n1 n2 : ℝ, 0 < n1 → 0 < n2 →
    C ≤ ((n1 - n2) / (n1 + n2)) ^ 2 + (4 * n1 * n2) / (n1 + n2) ^ 2

theorem target_bound : target_pred (1) := by
  intro a b ha hb
  have h : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [h] <;> ring_nf <;> exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
