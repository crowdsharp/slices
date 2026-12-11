import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Fejér kernel peak upper bound: `(1/N) * (sin(N*x) / sin x)^2 ≤ C * N` for `N ≥ 1`, `sin x ≠ 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (N : ℕ) (x : ℝ), 1 ≤ N → Real.sin x ≠ 0 →
    (1 / (N : ℝ)) * (Real.sin ((N : ℝ) * x) / Real.sin x) ^ 2 ≤ C * (N : ℝ)

end SharpBounds

namespace SharpBounds
private theorem sin_nat_mul_bound (n : ℕ) (x : ℝ) :
    |Real.sin ((n:ℝ)*x)| ≤ (n:ℝ)*|Real.sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _ ≤ |Real.sin ((n:ℝ)*x)*Real.cos x| +
          |Real.cos ((n:ℝ)*x)*Real.sin x| := abs_add_le _ _
      _ ≤ |Real.sin ((n:ℝ)*x)|+|Real.sin x| := by
        rw [abs_mul,abs_mul]
        exact add_le_add
          (by simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg (Real.sin ((n:ℝ)*x))))
          (by simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((n:ℝ)*x)) (abs_nonneg (Real.sin x)))
      _ ≤ (n:ℝ)*|Real.sin x|+|Real.sin x| := add_le_add ih le_rfl
      _ = _ := by rw [add_mul,one_mul]

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro N x hN hs
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have h : |Real.sin ((N:ℝ)*x)/Real.sin x| ≤ (N:ℝ) := by
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hs)).mpr (sin_nat_mul_bound N x)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hpow
  calc
    _ ≤ (1/(N:ℝ))*(N:ℝ)^2 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by field_simp [hNp.ne']
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
