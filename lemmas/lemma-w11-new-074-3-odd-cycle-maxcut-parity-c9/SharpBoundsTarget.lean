import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_074_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_074_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-074-3-odd-cycle-maxcut-parity-c9`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-074-3-odd-cycle-maxcut-parity-c9/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-074-3-odd-cycle-maxcut-parity-c9`) feeding `summit-w11-odd-cycle-maxcut-parity-c9` (Odd-Cycle Max-Cut Parity Obstruction Theorem on C_9 (Max Cut = 8/9)):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 17, Offset 15) -/
def w11_new_074_3_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((17 : ℝ) * M i j + (15 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((17 : ℝ) * M i j + (15 : ℝ)) ^ 2)

theorem target_lemma : w11_new_074_3_spec := by
  intro rows cols M
  let v (i : Fin rows) (j : Fin cols) := (17:ℝ)*M i j + 15
  have hr (i : Fin rows) : (∑ j : Fin cols, v i j)^2 ≤
      (cols:ℝ)*∑ j : Fin cols, (v i j)^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin cols => (1:ℝ)) (v i)
  have hrow : (∑ i : Fin rows, ∑ j : Fin cols, v i j)^2 ≤
      (rows:ℝ) * ∑ i : Fin rows, (∑ j : Fin cols, v i j)^2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin rows => (1:ℝ))
        (fun i => ∑ j : Fin cols, v i j)
  change (∑ i : Fin rows, ∑ j : Fin cols, v i j)^2 ≤
    (rows:ℝ)*(cols:ℝ)*(∑ i : Fin rows, ∑ j : Fin cols, (v i j)^2)
  rw [mul_assoc]
  refine hrow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hr i)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
