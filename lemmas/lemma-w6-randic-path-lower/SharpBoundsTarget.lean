/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w6_randic_path_lower/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Path Randić Index Linear Lower Bound R(P_n) ≥ (n-1)/2. -/
noncomputable def lemma_w6_randic_path_lower_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((n - 1 : ℕ) : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) / 2 + Real.sqrt 2

theorem target_lemma : lemma_w6_randic_path_lower_spec := by
  intro n hn
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub hn, Nat.cast_one]
  norm_num only [Nat.cast_ofNat]
  have h : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h]

#print axioms target_lemma

end CrowdSharp.Lemmas
