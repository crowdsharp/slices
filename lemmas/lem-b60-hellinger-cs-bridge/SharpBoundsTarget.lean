import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Hellinger–TV Cauchy–Schwarz Bridge: (a - b)² ≤ (√a - √b)² (√a + √b)² -/
noncomputable def lem_b60_hellinger_cs_bridge_spec : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
    (p - q) ^ 2 = (Real.sqrt p - Real.sqrt q) ^ 2 * (Real.sqrt p + Real.sqrt q) ^ 2

theorem target_lemma : lem_b60_hellinger_cs_bridge_spec := by
  intro p q hp hq
  rw [← mul_pow]
  have h : (Real.sqrt p-Real.sqrt q)*(Real.sqrt p+Real.sqrt q) = p-q := by
    calc
      _ = (Real.sqrt p)^2 - (Real.sqrt q)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hp,Real.sq_sqrt hq]
  rw [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
