module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b55-stirling-e-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Universal Stirling Upper Constant:
    for all `n ≥ 1`, `n! ≤ C · √n · (n / e)^n` (exact `C = e`, tight at `n = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (Nat.factorial n : ℝ) ≤ C * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n

theorem target_bound : target_pred (1359141 / 500000) := by
  unfold target_pred
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  change Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq 1 at h
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq] at h
  have hd : (0:ℝ) < Real.sqrt (2 * ((k+1:ℕ):ℝ))*(((k+1:ℕ):ℝ) / Real.exp 1)^(k+1) := by positivity
  have H := (div_le_iff₀ hd).mp h
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at H
  have he : Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt ((k+1:ℕ):ℝ) *
       (((k+1:ℕ):ℝ) / Real.exp 1)^(k+1)) =
       Real.exp 1 * Real.sqrt ((k+1:ℕ):ℝ) * (((k+1:ℕ):ℝ) / Real.exp 1)^(k+1) := by
    field_simp <;> ring
  rw [he] at H
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [Real.exp_one_lt_d9]) (Real.sqrt_nonneg _)) (by positivity))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
