import Mathlib.FieldTheory.Finite.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_fermat_zero_indicator_polynomial/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fermat Little Theorem Zero-Indicator Identity (1 − a^{p−1} = if a = 0 then 1 else 0 in ZMod p) (`lemma-fermat-zero-indicator-polynomial`): Applies Fermat's Little Theorem a^{p−1} = 1 for a ≠ 0 in ZMod p (and 0^{p−1} = 0 for p ≥ 2) to turn algebraic zero testing into a degree-(p−1) polynomial! -/
def lemma_fermat_zero_indicator_polynomial_spec : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p),
    (1 : ZMod p) - a ^ (p - 1) = (if a = 0 then 1 else 0)

theorem target_lemma : lemma_fermat_zero_indicator_polynomial_spec := by
  intro p hp a
  by_cases ha : a = 0
  · have hpp : 2 ≤ p := hp.out.two_le
    have h : p - 1 ≠ 0 := by omega
    simp only [ha, ite_true, zero_pow h, sub_zero]
  · rw [if_neg ha, ZMod.pow_card_sub_one_eq_one ha, sub_self]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
