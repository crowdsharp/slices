/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b34-minkowski-geometry-numbers-root-disc-liminf/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Minkowski Geometry-of-Numbers Asymptotic Root-Discriminant Floor lim_{n→∞} (π/4)·(n^n / n!)^{2/n} = (π/4) e² ≈ 5.803 (`Minkowski totally complex factor (pi / 4) * exp(2) >= C  (5.803405...; Odlyzko explicit formula pushes |Delta_K|^(1/n) > 22)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (Real.pi / 4) * Real.exp 2 ∧ ∀ n : ℕ, 2 ≤ n → 1 < ((n : ℝ) ^ n / (Nat.factorial n : ℝ))

theorem target_bound : target_pred (580335108/100000000) := by
  constructor
  · have hE : (2.7182818283 : ℝ)^2 ≤ (Real.exp 1)^2 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
    have hEx : (Real.exp 1)^2 = Real.exp 2 := by
      rw [pow_two,← Real.exp_add]
      norm_num
    rw [hEx] at hE
    calc
      _ ≤ (3.14159265358979323846 : ℝ) / 4 * (2.7182818283 : ℝ)^2 := by norm_num
      _ ≤ (Real.pi / 4) * Real.exp 2 :=
        mul_le_mul (div_le_div_of_nonneg_right Real.pi_gt_d20.le (by norm_num)) hE
          (by positivity) (by positivity)
  · intro n hn
    have hN : n.factorial < n^n := by
      rw [← Nat.descFactorial_self]
      exact Nat.descFactorial_lt_pow (by omega) hn
    apply (one_lt_div (by positivity : (0 : ℝ)<n.factorial)).2
    exact_mod_cast hN

#print axioms target_bound

end SharpBounds
