import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under os/b72-ostrowski-product-30/ (exclude .lake/) -/


namespace SharpBounds

/-- Ostrowski product formula at `n = 30` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 30
  (∑ j ∈ Finset.range 5, (1 : ℕ)) = 5 ∧
  (|(n : ℝ) * ((2 : ℝ) ^ (-(padicValNat 2 n : ℤ))) * ((3 : ℝ) ^ (-(padicValNat 3 n : ℤ))) * ((5 : ℝ) ^ (-(padicValNat 5 n : ℤ))) - 1| ≤ C)

theorem target_bound : target_pred (0) := by
  have h2 : padicValNat 2 30 = 1 :=
    congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide : (30 : ℕ) ≠ 0)
      (by decide : (2 : ℕ)^1*15 = 30) (by decide : ¬ (2 : ℕ) ∣ 15))
  have h3 : padicValNat 3 30 = 1 :=
    congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide : (30 : ℕ) ≠ 0)
      (by decide : (3 : ℕ)^1*10 = 30) (by decide : ¬ (3 : ℕ) ∣ 10))
  have h5 : padicValNat 5 30 = 1 :=
    congrArg Prod.fst (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide : (30 : ℕ) ≠ 0)
      (by decide : (5 : ℕ)^1*6 = 30) (by decide : ¬ (5 : ℕ) ∣ 6))
  norm_num [target_pred, Finset.sum_const, h2, h3, h5]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
