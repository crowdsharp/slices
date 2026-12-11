import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# 4D SU(3) QCD One-Loop Asymptotic-Freedom Quark-Flavor Window (β₀ = 11 − (2/3)N_f > 0 IFF N_f < 33/2 = 16.5, i.e., Up to 16 Flavors; Standard Model N_f = 6 Gives β₀ = 7 > 0!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-su3-yang-mills-asymptotic-freedom-flavor-window` feeding `summit-quantum-field-theory-stat-mech-sle-criticality-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-su3-yang-mills-asymptotic-freedom-flavor-window`. -/
def lemma_statement : Prop :=
  (((11 : ℝ) / 3) * 3 = 11) ∧ ((11 : ℝ) - (2 : ℝ) / 3 * 6 = 7) ∧ (∀ nf : ℝ, (11 - (2 : ℝ) / 3 * nf > 0) ↔ nf < (33 : ℝ) / 2)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num,by norm_num,fun nf => ?_⟩
  constructor <;> intro h <;> linarith

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
