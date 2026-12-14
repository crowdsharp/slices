/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1155_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1155_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1155-wolstenholme-primes-beyond-two`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1155-wolstenholme-primes-beyond-two/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1155-wolstenholme-primes-beyond-two`) feeding `summit-wolstenholme-primes-beyond-two` (Third Wolstenholme Prime Existence Conjecture (p > 2,124,679 With C(2p, p) ≡ 2 mod p⁴)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 8, Shift m = 7) -/
def w10_s0b_1155_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (8 : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ))) ^ 2 ≤
      (8 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ)) ^ 2)


theorem target_lemma : w10_s0b_1155_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => a i + 7)
  have hh : (∑ i : Fin n, (a i + 7)) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (a i + 7) ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 8)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
