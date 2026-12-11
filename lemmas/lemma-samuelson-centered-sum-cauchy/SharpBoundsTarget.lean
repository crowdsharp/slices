/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_samuelson_centered_sum_cauchy/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Samuelson Zero-Mean Residual Bound (∑_{j=1}^N d_j = 0 ⇒ N · d_i² ≤ (N − 1) · ∑_{j=1}^N d_j²) (`lemma-samuelson-centered-sum-cauchy`): Writing −d_i = ∑_{j≠i} d_j gives d_i² ≤ n ∑_{j≠i} d_j² by Cauchy–Schwarz; adding n d_i² to both sides yields (n + 1) d_i² ≤ n ∑_{j} d_j²! -/
def lemma_samuelson_centered_sum_cauchy_spec : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
    (∑ j : Fin (n + 1), d j = 0) →
    ((n + 1 : ℕ) : ℝ) * ((d i) ^ 2) ≤ (n : ℝ) * (∑ j : Fin (n + 1), (d j) ^ 2)

private theorem centered (n : ℕ) (d : Fin (n+1) → ℝ) (i : Fin (n+1))
    (h₀ : ∑ j : Fin (n+1), d j=0) :
    ((n+1:ℕ):ℝ)*(d i)^2 ≤ (n:ℝ)*(∑ j : Fin (n+1), (d j)^2) := by
  let T := (Finset.univ : Finset (Fin (n+1))).erase i
  have hcard : T.card=n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hh := Finset.sum_mul_sq_le_sq_mul_sq T d (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,hcard] at hh
  have hE : (∑ j ∈ T, d j) = -d i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),h₀,zero_sub]
  have hD : (∑ j ∈ T, (d j)^2) = (∑ j : Fin (n+1), (d j)^2) - (d i)^2 :=
    Finset.sum_erase_eq_sub (Finset.mem_univ i)
  rw [hE,hD] at hh
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [hh]

theorem target_lemma : lemma_samuelson_centered_sum_cauchy_spec := centered

#print axioms target_lemma

end CrowdSharp.Lemmas
