module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b55-basel-zeta2-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `ζ(2) = ∑' n : ℕ, 1 / (n + 1)^2 ≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ C

theorem target_bound : target_pred (328987 / 200000) := by
  unfold target_pred
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add 1
  have he : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := by
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), div_zero,
      zero_add, Nat.cast_add, Nat.cast_one, hasSum_zeta_two.tsum_eq] using h
  rw [he]
  have hp := pow_le_pow_left₀ (Real.pi_pos.le) Real.pi_lt_d20.le 2
  linarith only [hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
