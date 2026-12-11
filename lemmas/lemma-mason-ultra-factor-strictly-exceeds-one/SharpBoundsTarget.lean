import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Mason Ultra-Log-Concavity Amplification Factor ((k+1)/k)·((n−k+1)/(n−k)) > 1 (`lemma-mason-ultra-factor-strictly-exceeds-one`):
    Proves that Mason's strongest conjecture strictly strengthens ordinary log-concavity for every 1 ≤ k < n. -/
def lemma_mason_ultra_factor_strictly_exceeds_one_spec : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k < n →
    (1 : ℝ) < (((k : ℝ) + 1) / (k : ℝ)) * (((n : ℝ) - (k : ℝ) + 1) / ((n : ℝ) - (k : ℝ)))

theorem target_lemma : lemma_mason_ultra_factor_strictly_exceeds_one_spec := by
  intro n k hk hkn
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have np : (k:ℝ)<n := by exact_mod_cast hkn
  have pn : 0<(n:ℝ)-k := sub_pos.mpr np
  have ha : 1 < ((k:ℝ)+1)/k := (lt_div_iff₀ kp).2 (by linarith)
  have hb : 1 < ((n:ℝ)-k+1)/((n:ℝ)-k) := (lt_div_iff₀ pn).2 (by linarith)
  exact ha.trans_le (by simpa using mul_le_mul_of_nonneg_left hb.le (zero_lt_one.trans ha).le)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
