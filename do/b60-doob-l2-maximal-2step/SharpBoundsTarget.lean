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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b60-doob-l2-maximal-2step/ (exclude .lake/) -/


namespace SharpBounds

/-- Doob's L² maximal inequality on a 2-state branching step: `x1 ≥ 0`, `x1 ≤ (a+b)/2`, `a,b ≥ 0` implies
    `(max x1 a)^2 + (max x1 b)^2 ≤ C * (a^2 + b^2)` (`C = 4`, sharp universal Doob constant). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x1 a b : ℝ, 0 ≤ x1 → 0 ≤ a → 0 ≤ b → x1 ≤ (a + b) / 2 →
    (max x1 a) ^ 2 + (max x1 b) ^ 2 ≤ C * (a ^ 2 + b ^ 2)

theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro x a b hx ha hb hmean
  have hmax (y : ℝ) : (max x y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg x]
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg y]
  have hs := pow_le_pow_left₀ hx hmean 2
  nlinarith only [hmax a, hmax b, hs, sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
