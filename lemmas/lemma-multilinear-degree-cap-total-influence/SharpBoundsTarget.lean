/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_multilinear_degree_cap_total_influence/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Multilinear Degree-d Fourier Total-Influence Upper Bound (∑_i Inf_i(f) ≤ d · Var(f)) (`lemma-multilinear-degree-cap-total-influence`): Double-counting ∑_{i ∈ S} 1 = |S| ≤ d across all non-empty Fourier supports S proves total influence is at most d times variance. -/
def lemma_multilinear_degree_cap_total_influence_spec : Prop :=
  ∀ (n d : ℕ) (coef : Finset (Fin n) → ℝ),
    (∀ S : Finset (Fin n), d < S.card → coef S = 0) →
    (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), (coef S) ^ 2) ≤
      (d : ℝ) * ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.Nonempty), (coef S) ^ 2

private theorem countInfluence (n : ℕ) (coef : Finset (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), (coef S)^2) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * (coef S)^2 := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext i; simp
  rw [he]
  simp [nsmul_eq_mul]

theorem target_lemma : lemma_multilinear_degree_cap_total_influence_spec := by
  intro n d coef hdeg
  rw [countInfluence, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS]
    by_cases hd : S.card ≤ d
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
    · simp [hdeg S (lt_of_not_ge hd)]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he]

#print axioms target_lemma

end CrowdSharp.Lemmas
