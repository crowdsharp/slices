/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_shannon_gibbs_code_length_lower/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Shannon–Gibbs Prefix-Length Entropy Converse (∑ 2^{−ℓ_i} ≤ 1 ⇒ ∑ P_i ℓ_i ≥ H₂(P)) (`lemma-shannon-gibbs-code-length-lower`): Applying log(x) ≤ x − 1 to x_i = 2^{−ℓ_i} / P_i proves that no Kraft-valid code can beat the binary Shannon entropy H₂(P). -/
def lemma_shannon_gibbs_code_length_lower_spec : Prop :=
  ∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    1 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ 1 →
    (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) ≤ ∑ i : Fin M, P i * (ℓ i : ℝ)

theorem target_lemma : lemma_shannon_gibbs_code_length_lower_spec := by
  intro M P ℓ _ hP hsum hK
  let q (i : Fin M) : ℝ := (1/2 : ℝ)^(ℓ i)
  have hq (i : Fin M) : 0 < q i := pow_pos (by norm_num) _
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog (i : Fin M) : Real.log (q i) = -(ℓ i : ℝ) * Real.log 2 := by
    have ha : Real.log (1/2:ℝ) = -Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    rw [show q i = (1/2 : ℝ)^(ℓ i) from rfl, Real.log_pow, ha, neg_mul, mul_neg]
  have hpoint (i : Fin M) :
      -((P i * (ℓ i : ℝ)) * Real.log 2) - P i * Real.log (P i) ≤ q i-P i := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hP i))) (hP i).le
    rw [Real.log_div (hq i).ne' (hP i).ne', hlog] at hh
    have he : P i * (q i / P i - 1) = q i - P i := by field_simp [(hP i).ne']
    rw [he] at hh
    linarith only [hh]
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum] at hb
  have hEnt : (-∑ i, P i * (Real.log (P i)/Real.log 2)) =
      (-∑ i, P i * Real.log (P i)) / Real.log 2 := by
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, neg_mul]
  rw [hEnt, div_le_iff₀ hl]
  linarith only [hb, hK]

#print axioms target_lemma

end CrowdSharp.Lemmas
