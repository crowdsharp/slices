/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_degree1_bounded_linear_max_influence/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Degree-1 Bounded Linear Form Dimension-Free Influence Lower Bound (max_i a_i² ≥ (∑ a_i²)²) (`lemma-degree1-bounded-linear-max-influence`): When f(x) = ∑ a_i x_i maps {−1, +1}^n into [−1, 1], choosing x_i = sgn(a_i) forces ∑ |a_i| ≤ 1, yielding ∑ a_i² ≤ (max_i |a_i|)(∑ |a_i|) ≤ max_i |a_i|, i.e. max_i Inf_i(f) ≥ Var(f)² independent of n. -/
def lemma_degree1_bounded_linear_max_influence_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    1 ≤ n →
    (∀ x : Fin n → Bool, |∑ i : Fin n, a i * (if x i then (1 : ℝ) else -1)| ≤ 1) →
    ∃ i : Fin n, (∑ j : Fin n, (a j) ^ 2) ^ 2 ≤ (a i) ^ 2

private theorem linearInfluence (n : ℕ) (a : Fin n → ℝ) (hn : 1 ≤ n)
    (hbound : ∀ x : Fin n → Bool, |∑ i, a i*(if x i then (1:ℝ) else -1)| ≤ 1) :
    ∃ i : Fin n, ((∑ j, (a j)^2)^2) ≤ (a i)^2 := by
  let x (i : Fin n) : Bool := decide (0 ≤ a i)
  have hval (i : Fin n) : a i*(if x i then (1:ℝ) else -1) = |a i| := by
    by_cases hi : 0 ≤ a i
    · simp [x, hi, abs_of_nonneg hi]
    · simp [x, hi, abs_of_neg (lt_of_not_ge hi)]
  have hsum := hbound x
  simp_rw [hval] at hsum
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hsum
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |a j|) hne
  have hpt (j : Fin n) : (a j)^2 ≤ |a i| * |a j| := by
    calc
      _ = |a j| * |a j| := by rw [← pow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (abs_nonneg _)
  have hb : (∑ j, (a j)^2) ≤ |a i| := by
    calc
      _ ≤ ∑ j, |a i| * |a j| := Finset.sum_le_sum (fun j _ => hpt j)
      _ = |a i| * ∑ j, |a j| := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hsum
  exact ⟨i, (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb 2).trans_eq (sq_abs _)⟩

theorem target_lemma : lemma_degree1_bounded_linear_max_influence_spec := by
  intro n a hn h
  exact linearInfluence n a hn h

#print axioms target_lemma

end CrowdSharp.Lemmas
