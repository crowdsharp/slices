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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b67-stefan-boltzmann-t4-scaling/ (exclude .lake/) -/


namespace SharpBounds

/-- Stefan–Boltzmann `T⁴` doubling law `(2*T)^4 / T^4 ≥ C` for all `T > 0` (`C = 16`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → C ≤ (2 * T) ^ 4 / T ^ 4

theorem target_bound : target_pred (16) := by
  intro t ht
  field_simp [ht.ne'] <;> ring_nf <;> exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
