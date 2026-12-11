import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős Prime Modular Parabola Non-Collinearity Lemma (Distinct a, b, c ∈ 𝔽_p Have Nonzero Shoelace Determinant) (`lemma-erdos-modular-parabola-no-collinear-triple`): Proves that for every prime p ≥ 3 and pairwise distinct residues a, b, c ∈ ZMod p, the integer points (a.val, (a²).val) ∈ {0, …, p − 1}² have nonzero integer shoelace determinant (since modulo p it equals the Vandermonde product (b − a)(c − a)(c − b) ≠ 0), forcing |det| ≥ 1 and triangle area ≥ 1/2! -/
def lemma_erdos_modular_parabola_no_collinear_triple_spec : Prop :=
  ∀ {p : ℕ} [Fact (Nat.Prime p)] (a b c : ZMod p),
    a ≠ b → b ≠ c → a ≠ c →
    (b - a) * (c ^ 2 - a ^ 2) - (c - a) * (b ^ 2 - a ^ 2) ≠ 0

theorem target_lemma : lemma_erdos_modular_parabola_no_collinear_triple_spec := by
  intro p _ a b c hab hbc hac
  rw [show (b - a) * (c ^ 2 - a ^ 2) - (c - a) * (b ^ 2 - a ^ 2) =
      (b - a) * (c - a) * (c - b) by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
