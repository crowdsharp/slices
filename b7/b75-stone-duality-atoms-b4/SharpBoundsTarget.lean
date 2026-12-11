module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b75-stone-duality-atoms-b4/ (exclude .lake/) -/


namespace SharpBounds

/-- Finite Stone duality: `2 ^ k = 16 → k = 4 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ k : ℕ, 2 ^ k = 16 → C ≤ (k : ℝ)

theorem target_bound : target_pred (4) := by
  unfold target_pred
  intro k hk
  have hpow : (2 : ℕ) ^ k = 2 ^ 4 := hk.trans (by norm_num)
  have heq : k = 4 := Nat.pow_right_injective (by norm_num : (2 : ℕ) ≤ 2) hpow
  norm_num [heq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
