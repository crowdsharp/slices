/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-divisor-multiplicative-bound/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Local prime-power bound: for p ≥ 2^{1/ε}, (a+1) ≤ p^{aε} for all a ≥ 0. -/
def divisor_local_bound_spec : Prop :=
  ∀ (p a : ℕ) (ε : ℝ),
    Nat.Prime p → 0 < ε → (2 : ℝ) ≤ (p : ℝ) ^ ε →
    ((a + 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ ((a : ℝ) * ε)

theorem target_lemma : divisor_local_bound_spec := by
  intro p a ε hp hε h
  rw [mul_comm (a : ℝ) ε, Real.rpow_mul (by positivity : (0 : ℝ) ≤ p), Real.rpow_natCast]
  calc
    _ ≤ (2 : ℝ) ^ a := by
      induction a with
      | zero => norm_num
      | succ k ih =>
        push_cast at *
        rw [pow_succ]
        nlinarith
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h a

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
