import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_delsarte_lp_dual_polynomial_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Delsarte Linear-Programming Dual Code-Size Lemma (f(0) + ∑_{u≠v} f(d_H(u,v)) ≥ 0 & f(w) ≤ 0 for w ≥ d ⇒ |C| ≤ f(0) / α₀) (`lemma-delsarte-lp-dual-polynomial-bound`): If f = α₀ K₀ + ∑_{k≥1} α_k K_k (α_k ≥ 0, α₀ > 0) satisfies f(w) ≤ 0 on {d..n}, then α₀ |C|² ≤ ∑_{u,v∈C} f(d_H(u,v)) ≤ |C| f(0), immediately giving Delsarte's bound |C| ≤ f(0) / α₀! -/
def lemma_delsarte_lp_dual_polynomial_bound_spec : Prop :=
  ∀ (n d : ℕ) (Code : Finset (Fin n → Bool)) (f : ℕ → ℝ) (α₀ : ℝ),
    Code.Nonempty → 0 < α₀ →
    let dH := fun u v : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card
    (∀ u ∈ Code, ∀ v ∈ Code, u ≠ v → d ≤ dH u v) →
    (∀ w : ℕ, d ≤ w → w ≤ n → f w ≤ 0) →
    α₀ * ((Code.card : ℝ) ^ 2) ≤ (∑ u ∈ Code, ∑ v ∈ Code, f (dH u v)) →
    (Code.card : ℝ) ≤ (f 0) / α₀

theorem target_lemma : lemma_delsarte_lp_dual_polynomial_bound_spec := by
  intro n d Code f α hne hα
  dsimp only
  intro hdist hf hlower
  have hrow (u : Fin n → Bool) (hu : u ∈ Code) :
      (∑ v ∈ Code, f ((Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card)) ≤ f 0 := by
    calc
      _ ≤ ∑ v ∈ Code, (if v = u then f 0 else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        split
        · rename_i h
          subst v
          simp only [ne_self_iff_false, Finset.filter_false, Finset.card_empty, le_rfl]
        · rename_i h
          have hcard := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => u i ≠ v i)
          rw [Finset.card_univ, Fintype.card_fin] at hcard
          exact hf _ (hdist u hu v hv (Ne.symm h)) hcard
      _ = f 0 := by simp only [Finset.sum_ite_eq', hu, ite_true]
  have hupper := calc
    (∑ u ∈ Code, ∑ v ∈ Code, f ((Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card))
        ≤ ∑ _u ∈ Code, f 0 := Finset.sum_le_sum hrow
    _ = (Code.card : ℝ) * f 0 := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hmul := hlower.trans hupper
  rw [pow_two] at hmul
  rw [mul_left_comm] at hmul
  have hc : 0 < (Code.card : ℝ) := by exact_mod_cast hne.card_pos
  exact (le_div_iff₀ hα).mpr (by
    rw [mul_comm (Code.card : ℝ)]
    exact le_of_mul_le_mul_left hmul hc)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
