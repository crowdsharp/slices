import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_chebyshev_double_sum_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_chebyshev_double_sum_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-chebyshev-double-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-chebyshev-double-sum/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Chebyshev Double-Sum Identity: 2(n ∑ a_i b_i - (∑ a_i)(∑ b_i)) = ∑_i ∑_j (a_i - a_j)(b_i - b_j) -/
noncomputable def lemma_chebyshev_double_sum_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    2 * ((n : ℝ) * (∑ i : Fin n, a i * b i) - (∑ i : Fin n, a i) * (∑ i : Fin n, b i)) =
      ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j)

theorem target_lemma : lemma_chebyshev_double_sum_spec := by
  intro n a b
  have h (i : Fin n) :
      (∑ j : Fin n, (a i - a j)*(b i-b j)) =
      (n : ℝ)*(a i*b i) - a i*(∑ j : Fin n, b j) -
        (∑ j : Fin n, a j)*b i + ∑ j : Fin n, a j*b j := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
