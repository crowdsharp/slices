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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cr/b62-crank-nicolson-astability/ (exclude .lake/) -/


namespace SharpBounds

/-- Crank–Nicolson A-stability on `z ≤ 0`: `|(1 + z/2) / (1 - z/2)| ≤ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ z : ℝ, z ≤ 0 → |(1 + z / 2) / (1 - z / 2)| ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro z hz
  have h : 0 < 1 - z / 2 := by linarith only [hz]
  rw [abs_div, abs_of_pos h]
  apply (div_le_iff₀ h).mpr
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [hz], by linarith only [hz]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
