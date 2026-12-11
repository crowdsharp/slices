import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/- @donor: finite-error-mean-square-budget | Converts any finite real L² error budget into a nonnegative L¹ threshold. -/
section CrowdSharpDonor
namespace CrowdSharpFiniteErrors
open scoped BigOperators

theorem absSumSq {ι : Type*} (S : Finset ι) (err : ι → ℝ) :
    (∑ q ∈ S, |err q|) ^ 2 ≤ (S.card : ℝ) * ∑ q ∈ S, (err q) ^ 2 := by
  simpa only [sq_abs] using (sq_sum_le_card_mul_sum_sq (s := S) (f := fun q => |err q|))

/-- A variance bound and a squared threshold suffice to bound the full first moment. -/
theorem absSumLe {ι : Type*} (S : Finset ι) (err : ι → ℝ) (variance threshold : ℝ)
    (hvariance : (∑ q ∈ S, (err q) ^ 2) ≤ variance)
    (hthreshold : 0 ≤ threshold) (hbudget : (S.card : ℝ) * variance ≤ threshold ^ 2) :
    (∑ q ∈ S, |err q|) ≤ threshold := by
  have hcard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hsq := (absSumSq S err).trans ((mul_le_mul_of_nonneg_left hvariance hcard).trans hbudget)
  exact le_of_sq_le_sq hsq hthreshold

example : (∑ _q ∈ ({0, 1} : Finset ℕ), |(-2 : ℝ)|) ≤ 4 := by
  apply absSumLe _ _ 8 4
  · norm_num [Finset.sum_insert, Finset.sum_singleton]
  · norm_num
  · norm_num [Finset.card_insert_of_notMem]

end CrowdSharpFiniteErrors
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-barban-davenport-halberstam/ -/



namespace CrowdSharp.Lemmas

/-- Nonnegativity and Cauchy–Schwarz bridge from L² BDH variance to L¹ average error over moduli q ≤ Q. -/
def bdh_l2_to_l1_spec : Prop :=
  ∀ (S : Finset ℕ) (err : ℕ → ℝ),
    (∑ q ∈ S, |err q|) ^ 2 ≤ (S.card : ℝ) * ∑ q ∈ S, (err q) ^ 2

theorem target_lemma : bdh_l2_to_l1_spec := by
  exact fun S err => CrowdSharpFiniteErrors.absSumSq S err

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
