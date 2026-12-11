module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b37-lagrange-spectrum-second-constant-sqrt8-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Second Lagrange–Markov Spectrum Constant L₂ = √(9 − 4 / 2²) = √8 ≤ C (`sqrt(9 - 4 / 2^2) = sqrt(8) <= C  (2 * sqrt(2) = 2.82842712...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b m : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ m ∧ 2 ≤ m ∧ a ^ 2 + b ^ 2 + m ^ 2 = 3 * a * b * m ∧ Real.sqrt (9 - 4 / ((m : ℝ) ^ 2)) ≤ C ∧ ∀ m' : ℕ, 2 ≤ m' → Real.sqrt (9 - 4 / ((m : ℝ) ^ 2)) ≤ Real.sqrt (9 - 4 / ((m' : ℝ) ^ 2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (57 / 20) := by
  unfold target_pred
  refine ⟨1,1,2,by decide,by decide,by decide,by decide,by norm_num,?_,?_⟩
  · apply (Real.sqrt_le_iff).2
    norm_num
  · intro n hn
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
    apply Real.sqrt_le_sqrt
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
      (by norm_num : (0:ℝ) < (2:ℝ)^2) hs
    norm_num at hh ⊢
    linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
