import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_uniform_virtual_valuation_zero_mean/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Zero Unconditional Mean of Discrete Uniform Virtual Valuation (`lemma-uniform-virtual-valuation-zero-mean`): Proves exact vanishing ∑_{k=0}^{m−1} (2k + 1 − m) = 0 of the discrete Uniform virtual valuation across all grid resolutions m ≥ 1. -/
def lemma_uniform_virtual_valuation_zero_mean_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∑ k : Fin m, (2 * (k.val : ℝ) + 1 - (m : ℝ))) = 0

theorem target_lemma : lemma_uniform_virtual_valuation_zero_mean_spec := by
  intro m hm
  have h : (∑ k : Fin m, (k.val : ℝ)) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Fin.sum_univ_eq_sum_range]
    have hn := Finset.sum_range_id_mul_two m
    have ht := congrArg (fun n : ℕ => (n : ℝ)) hn
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, Nat.cast_sub hm, Nat.cast_one] using ht
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
