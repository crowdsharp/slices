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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b184-lucas-l21/ (exclude .lake/) -/


namespace SharpBounds

/-- Lucas Number L_21 = F_{20} + F_{22} (n = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.fib (21 - 1) + Nat.fib (21 + 1) : ℕ) : ℝ)

theorem target_bound : target_pred (24476) := by
  dsimp only [target_pred] <;> (
    have hf20 : Nat.fib 20 = 6765 := by rfl
    have hf22 : Nat.fib 22 = 17711 := by rfl
    norm_num [hf20, hf22,Finset.sum_const,Finset.card_range,nsmul_eq_mul])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
