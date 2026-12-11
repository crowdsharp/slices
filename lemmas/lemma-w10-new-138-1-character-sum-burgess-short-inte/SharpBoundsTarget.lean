/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_138_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_138_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-138-1-character-sum-burgess-short-inte`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-138-1-character-sum-burgess-short-inte/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-138-1-character-sum-burgess-short-inte`) feeding `summit-w10-character-sum-burgess-short-interval-exponent-frontier` (Explicit Burgess Character-Sum Threshold & Short-Character Pólya–Vinogradov Frontier):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 27, Shift m = 2) -/
def w10_new_138_1_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (27 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (27 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_new_138_1_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun i => a i + 2)
  have hs : (∑ i : Fin n, (a i + 2)) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (a i + 2) ^ 2) := by
    simpa using h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 27 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
