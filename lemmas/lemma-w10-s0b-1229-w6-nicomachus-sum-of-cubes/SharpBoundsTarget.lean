/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1229_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1229_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1229-w6-nicomachus-sum-of-cubes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1229-w6-nicomachus-sum-of-cubes/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1229-w6-nicomachus-sum-of-cubes`) feeding `summit-w6-nicomachus-sum-of-cubes` (Nicomachus's Theorem (∑_{k=1}^n k³ = (∑_{k=1}^n k)² = (n(n+1)/2)² for All n ∈ ℕ)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 41, Shift m = 8) -/
def w10_s0b_1229_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (41 : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ))) ^ 2 ≤
      (41 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1229_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun i => a i + 8)
  have hs : (∑ i : Fin n, (a i + 8)) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (a i + 8) ^ 2) := by
    simpa using h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 41 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
