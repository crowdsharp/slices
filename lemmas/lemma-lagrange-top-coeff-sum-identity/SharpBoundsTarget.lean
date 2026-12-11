import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Lagrange

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_lagrange_top_coeff_sum_identity/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Lagrange Grid-Sum Top-Coefficient Identity on Distinct Nodes (∑_{a∈S} a^t / ∏_{b∈S\{a}} (a − b) = 1 for |S| = t + 1) (`lemma-lagrange-top-coeff-sum-identity`): Comparing leading x^t coefficients in Lagrange's interpolation formula x^t = ∑_{i=0}^t s_i^t ∏_{j≠i} (x − s_j)/(s_i − s_j) yields the exact quantitative Michałek (2010) Combinatorial Nullstellensatz coefficient extractor! -/
def lemma_lagrange_top_coeff_sum_identity_spec : Prop :=
  ∀ (t : ℕ) (s : Fin (t + 1) → ℝ),
    Function.Injective s →
    (∑ i : Fin (t + 1),
      ((s i) ^ t) / (∏ j ∈ Finset.univ.erase i, (s i - s j))) = 1

theorem target_lemma : lemma_lagrange_top_coeff_sum_identity_spec := by
  intro t s hs
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ t).degree <
      ((Finset.univ : Finset (Fin (t + 1))).card : WithBot ℕ) := by
    simp only [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self t
  have h := Lagrange.coeff_eq_sum (s := Finset.univ) (v := s) hs.injOn hdeg
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Polynomial.coeff_X_pow_self,
    Polynomial.eval_pow, Polynomial.eval_X] using h.symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
