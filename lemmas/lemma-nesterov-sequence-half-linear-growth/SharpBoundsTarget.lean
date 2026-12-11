import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Nesterov Momentum Sequence Growth Lemma (t₀ = 1, t_{k+1} = (1 + √(1 + 4 t_k²))/2 ⟹ t_k ≥ (k + 2)/2) (`lemma-nesterov-sequence-half-linear-growth`): Since 1 + 4 t² ≥ 4 t² + 1 > (2t)², inductive substitution 4((k+2)/2)² + 1 = (k+2)² + 1 ≥ (k+2)² proves t_{k+1} ≥ (1 + (k+2))/2 = (k+3)/2. -/
def lemma_nesterov_sequence_half_linear_growth_spec : Prop :=
  ∀ (K : ℕ) (t : Fin (K + 1) → ℝ),
    t 0 = 1 →
    (∀ k : Fin K, t k.succ = (1 + Real.sqrt (1 + 4 * ((t k.castSucc) ^ 2))) / 2) →
    (((K : ℝ) + 2) / 2) ≤ t (Fin.last K)

theorem target_lemma : lemma_nesterov_sequence_half_linear_growth_spec := by
  intro K t h0 step
  have h (i : Fin (K+1)) : ((i.val:ℝ)+2)/2 ≤ t i := by
    induction i using Fin.induction with
    | zero => norm_num [h0]
    | succ i ih =>
      have hs : 2*t i.castSucc ≤ Real.sqrt (1+4*(t i.castSucc)^2) := Real.le_sqrt_of_sq_le (by nlinarith)
      rw [step]
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      linarith
  exact h (Fin.last K)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
