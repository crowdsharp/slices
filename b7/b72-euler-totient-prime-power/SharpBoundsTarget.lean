module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eu/b72-euler-totient-prime-power/ (exclude .lake/) -/


namespace SharpBounds

/-- Prime-power totient `Nat.totient (3^4) ≥ C` (`C = 54`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℕ := 4
  (∑ j ∈ Finset.range 3, (1 : ℕ)) = 3 ∧
  (C ≤ (Nat.totient (3 ^ k) : ℝ))

theorem target_bound : target_pred (54) := by
  dsimp only [target_pred]
  rw [Nat.totient_prime_pow_succ (show Nat.Prime 3 by norm_num)]
  norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
