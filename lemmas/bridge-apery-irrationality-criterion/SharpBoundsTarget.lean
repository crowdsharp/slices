/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-apery-irrationality-criterion/ -/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Apéry–Beukers irrationality bridge: arbitrarily small non-zero integer linear combinations qα - p force Irrational α. -/
def bridge_apery_irrational_spec : Prop :=
  ∀ (α : ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ (p q : ℤ), 0 < |(q : ℝ) * α - (p : ℝ)| ∧ |(q : ℝ) * α - (p : ℝ)| < ε) →
    Irrational α

theorem target_lemma : bridge_apery_irrational_spec := by
  intro α h
  rw [irrational_iff_ne_rational]
  intro a b hb hα
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : 0 < |(b : ℝ)| := abs_pos.mpr hb'
  obtain ⟨p, q, hpos, hlt⟩ := h (1 / |(b : ℝ)|) (by positivity)
  have hm : ((q : ℝ) * α - (p : ℝ)) * (b : ℝ) = (((q * a - p * b : ℤ)) : ℝ) := by
    rw [hα]
    push_cast
    field_simp [hb']
  have hh : |(((q * a - p * b : ℤ)) : ℝ)| = |(q : ℝ) * α - (p : ℝ)| * |(b : ℝ)| := by
    rw [← hm, abs_mul]
  have hsmall : |(((q * a - p * b : ℤ)) : ℝ)| < 1 := by
    rw [hh]
    exact (lt_div_iff₀ hp).mp hlt
  have hlarge : (0 : ℝ) < |(((q * a - p * b : ℤ)) : ℝ)| := by rw [hh]; exact mul_pos hpos hp
  have hsmall' : |q * a - p * b| < (1 : ℤ) := by exact_mod_cast hsmall
  have hlarge' : (0 : ℤ) < |q * a - p * b| := by exact_mod_cast hlarge
  omega

#print axioms target_lemma

end CrowdSharp.Lemmas
