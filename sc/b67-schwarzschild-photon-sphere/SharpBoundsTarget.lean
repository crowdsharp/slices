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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b67-schwarzschild-photon-sphere/ (exclude .lake/) -/


namespace SharpBounds

/-- Schwarzschild photon sphere ratio `(3*M) / (2*M) ≥ C` for all `M > 0` (`3/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → C ≤ (3 * M) / (2 * M)

theorem target_bound : target_pred (3 / 2) := by
  intro m hm
  apply (le_div_iff₀ (by positivity)).mpr
  ring_nf
  exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
