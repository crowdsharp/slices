import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Razborov–Rudich Zero-False-Negative PRF Distinguishing Advantage Lemma (`lemma-natural-proof-prf-advantage-floor`): Proves that any [0, 1]-valued test P rejecting all outputs of a candidate PRF family while accepting at least a δ-fraction of true random functions achieves PRF distinguishing advantage at least δ. -/
def lemma_natural_proof_prf_advantage_floor_spec : Prop :=
  ∀ {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (P_rand : Fin M → ℝ) (P_prf : Fin N → ℝ) (delta : ℝ),
    delta * (M : ℝ) ≤ (∑ u : Fin M, P_rand u) →
    (∀ s : Fin N, P_prf s = 0) →
    delta ≤ |((∑ u : Fin M, P_rand u) / (M : ℝ)) - ((∑ s : Fin N, P_prf s) / (N : ℝ))|

theorem target_lemma : lemma_natural_proof_prf_advantage_floor_spec := by
  intro M N hM hN P Q delta hd hQ
  have pM : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  simp only [hQ,Finset.sum_const_zero,zero_div,sub_zero]
  exact ((le_div_iff₀ pM).2 hd).trans (le_abs_self _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
