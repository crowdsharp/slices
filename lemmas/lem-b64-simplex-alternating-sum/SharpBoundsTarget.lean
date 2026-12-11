/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b64_simplex_alternating_sum/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Binomial Alternating Sum Identity: ∑_{k=0}^n (-1)^k C(n, k) = 0 (n ≥ 1) -/
noncomputable def lem_b64_simplex_alternating_sum_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k) * (Nat.choose n k : ℝ)) = 0

theorem target_lemma : lem_b64_simplex_alternating_sum_spec := by
  intro n hn
  calc
    _ = ((-1 : ℝ) + 1) ^ n := by
      rw [add_pow]
      simp only [one_pow, mul_one]
    _ = 0 := by rw [neg_add_cancel, zero_pow (by omega)]

#print axioms target_lemma

end CrowdSharp.Lemmas
