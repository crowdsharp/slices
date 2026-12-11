import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Alon–Boppana Asymptotic Second Eigenvalue Lower Bound: Defines the Ramanujan optimality frontier for d-regular expanders. -/
noncomputable def lemma_b79_alon_boppana_spec : Prop :=
  ∀ (d : ℝ), 2 ≤ d → 0 < 2 * Real.sqrt (d - 1) ∧ 2 * Real.sqrt (d - 1) ≤ d

theorem target_lemma : lemma_b79_alon_boppana_spec := by
  intro d hd
  have h : 0 < d-1 := by linarith
  refine ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr h), ?_⟩
  have hq := Real.sq_sqrt h.le
  have hs := Real.sqrt_nonneg (d-1)
  by_contra! hp
  nlinarith [sq_nonneg (d-2), mul_pos (sub_pos.mpr hp)
    (show 0 < 2*Real.sqrt (d-1)+d by linarith)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
