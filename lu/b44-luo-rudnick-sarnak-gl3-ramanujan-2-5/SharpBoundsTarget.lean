module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lu/b44-luo-rudnick-sarnak-gl3-ramanujan-2-5/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Luo–Rudnick–Sarnak Unconditional GL₃ Ramanujan–Petersson Exponent 1/2 − 1/(3² + 1) ≤ C (Exact 2 / 5) (`1 / 2 - 1 / (n^2 + 1) at n = 3 <= C  (1/2 -> sharp 2/5 = 0.4)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (p : ℕ), Nat.Prime p → ∀ (α₁ α₂ α₃ : ℂ),
    α₁ * α₂ * α₃ = 1 → (‖α₁‖ * ‖α₂‖ * ‖α₃‖ = 1) →
    (∀ i ∈ ({α₁, α₂, α₃} : Finset ℂ), ‖i‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / ((3 ^ 2 + 1 : ℕ) : ℝ))) →
    max ‖α₁‖ (max ‖α₂‖ ‖α₃‖) ≤ (p : ℝ) ^ C

theorem target_bound : target_pred (2 / 5) := by
  dsimp only [target_pred] <;> first
    | solve | norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_zero, Fin.prod_univ_zero, Fintype.card_fin, Nat.factorial, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    | solve | intros; norm_cast; omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
