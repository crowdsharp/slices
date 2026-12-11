import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Bombieri–Pila Degree Decay (∀ ε > 0, ∃ d ≥ 1, 1/d < ε) (`lemma-pila-wilkie-archimedean-degree-decay`):
    Certifies that the Bombieri–Pila interpolation exponent 1/d decays arbitrarily close to 0 as auxiliary polynomial degree d grows. -/
def lemma_pila_wilkie_archimedean_degree_decay_spec : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ d : ℕ, 1 ≤ d ∧ (1 : ℝ) / (d : ℝ) < ε

theorem target_lemma : lemma_pila_wilkie_archimedean_degree_decay_spec := by
  intro ε he
  obtain ⟨d, hd⟩ := exists_nat_gt (max (1:ℝ) (1/ε))
  have hd1 := (le_max_left (1:ℝ) (1/ε)).trans_lt hd
  have hd2 := (le_max_right (1:ℝ) (1/ε)).trans_lt hd
  refine ⟨d, by exact_mod_cast hd1.le, ?_⟩
  apply (div_lt_iff₀ (zero_lt_one.trans hd1)).2
  simpa only [mul_comm] using (div_lt_iff₀ he).1 hd2

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
