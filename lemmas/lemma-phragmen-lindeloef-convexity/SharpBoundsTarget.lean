import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Explicit Phragmén–Lindelöf strip convexity inequality for bounded analytic functions. -/
def phragmen_lindeloef_spec : Prop :=
  ∀ (f : ℂ → ℂ) (σ₀ σ₁ M₀ M₁ : ℝ),
    σ₀ < σ₁ → 0 < M₀ → 0 < M₁ →
    DifferentiableOn ℂ f {z : ℂ | σ₀ < z.re ∧ z.re < σ₁} →
    ContinuousOn f {z : ℂ | σ₀ ≤ z.re ∧ z.re ≤ σ₁} →
    (∃ B : ℝ, ∀ z, σ₀ ≤ z.re → z.re ≤ σ₁ → ‖f z‖ ≤ B) →
    (∀ t : ℝ, ‖f (Complex.mk σ₀ t)‖ ≤ M₀) →
    (∀ t : ℝ, ‖f (Complex.mk σ₁ t)‖ ≤ M₁) →
    ∀ (σ t : ℝ), σ₀ ≤ σ → σ ≤ σ₁ →
      ‖f (Complex.mk σ t)‖ ≤
        M₀ ^ ((σ₁ - σ) / (σ₁ - σ₀)) * M₁ ^ ((σ - σ₀) / (σ₁ - σ₀))

theorem target_lemma : phragmen_lindeloef_spec := by
  intro f a b u v hab _ _ hd hc hbounded hu hv x t ha hb
  let z := Complex.mk x t
  have hcl : closure (Complex.HadamardThreeLines.verticalStrip a b) =
      Complex.HadamardThreeLines.verticalClosedStrip a b := by
    rw [Complex.HadamardThreeLines.verticalStrip, Complex.HadamardThreeLines.verticalClosedStrip,
      Complex.closure_preimage_re, closure_Ioo hab.ne]
  obtain ⟨B,hB⟩ := hbounded
  have h := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z:=z) hab
    (show z ∈ Complex.HadamardThreeLines.verticalClosedStrip a b from ⟨ha,hb⟩)
    (show DiffContOnCl ℂ f _ from ⟨hd, hcl ▸ hc⟩) (b := v) (a := u)
    ⟨B, by rintro _ ⟨w,hw,rfl⟩; exact hB w hw.1 hw.2⟩
    (by rintro ⟨re,im⟩ hr; change re=a at hr; subst re; exact hu im)
    (by rintro ⟨re,im⟩ hr; change re=b at hr; subst re; exact hv im)
  change ‖f z‖ ≤ u ^ ((b-x)/(b-a))*v^((x-a)/(b-a))
  have e : (b-x)/(b-a)=1-(x-a)/(b-a) := by field_simp [(sub_pos.mpr hab).ne']; ring
  rw [e]
  exact h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
