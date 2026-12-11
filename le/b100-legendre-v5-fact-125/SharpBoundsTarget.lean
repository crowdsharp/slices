module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Order.Interval.Finset.Nat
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b100-legendre-v5-fact-125/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre Valuation v_{5}(125!) ≥ C (Exact 31) (Exact 5-adic valuation of 125!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 125 / (5 ^ j) : ℕ) : ℝ) ∧
  (5 ^ 31 ∣ Nat.factorial 125)

theorem target_bound : target_pred (30) := by
  unfold target_pred
  have hsum : (∑ j ∈ Finset.Icc 1 8, 125 / (5 ^ j) : ℕ) = 31 := by rfl
  constructor
  · norm_num [hsum]
  · have hp : Nat.Prime 5 := by norm_num
    have hlog : Nat.log 5 125 < 9 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).mpr (by norm_num)
    have hI : Finset.Ico 1 9 = (Finset.Icc 1 8 : Finset ℕ) := by rfl
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero 125)).mpr
    rw [Nat.factorization_factorial hp hlog, hI, hsum] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
