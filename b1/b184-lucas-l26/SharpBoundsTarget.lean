module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b184-lucas-l26/ (exclude .lake/) -/


namespace SharpBounds

/-- Lucas Number L_26 = F_{25} + F_{27} (n = 26). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.fib (26 - 1) + Nat.fib (26 + 1) : ℕ) : ℝ)

theorem target_bound : target_pred (271443) := by
  dsimp only [target_pred] <;> (
    have hf25 : Nat.fib 25 = 75025 := by rfl
    have hf27 : Nat.fib 27 = 196418 := by rfl
    norm_num [hf25, hf27,Finset.sum_const,Finset.card_range,nsmul_eq_mul])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
