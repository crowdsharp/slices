import MertensFunctionDag.Specs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith.Frontend

open scoped Classical

namespace MertensFunctionDag.NarrowEpsilonBeyond100MertensGate


theorem narrow_eps_mertens_gate_ok : MertensFunctionDag.Specs.NarrowEpsilonBeyond100MertensGateSpec := by

  intro _mobius large small frontier ε hε
  by_cases hwide : (1/2 : ℝ) ≤ ε
  · exact ⟨1,zero_lt_one,large ε hwide⟩
  obtain ⟨C,hC,hCtail⟩ := frontier ε hε (lt_of_not_ge hwide)
  refine ⟨C,lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro N hN
  change |Specs.mertensSum N| ≤ _
  by_cases hN100 : N ≤ 100
  · have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc
      _ ≤ Real.sqrt (N : ℝ) := small N hN hN100
      _ ≤ (N : ℝ)^((1/2 : ℝ)+ε) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)
  · exact hCtail N (by omega)


end MertensFunctionDag.NarrowEpsilonBeyond100MertensGate
