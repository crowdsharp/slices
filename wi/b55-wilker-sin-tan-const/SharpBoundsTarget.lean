import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Wilker's Inequality on `(0, π/2)`:
    `C ≤ (sin x / x)² + tan x / x` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < Real.pi / 2 → C ≤ (Real.sin x / x) ^ 2 + Real.tan x / x

end SharpBounds

namespace SharpBounds

private theorem fromDerivative {f df : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (df t) t)
    (h0 : ∀ t ∈ Set.Icc 0 x, 0 ≤ df t) : f 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := df) (convex_Icc _ _) ?_ ?_ ?_
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => h0 t (interior_subset ht)
  exact hmono ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx

private theorem sinTan {x : ℝ} (hx : 0 < x) (hhalf : x < Real.pi/2) :
    3*x ≤ 2*Real.sin x+Real.tan x := by
  let F (t : ℝ) := 2*Real.sin t+Real.tan t-3*t
  have hcos (t : ℝ) (ht : t ∈ Set.Icc 0 x) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [ht.1,Real.pi_pos], ht.2.trans_lt hhalf⟩
  have hf := fromDerivative (f:=F) (df:=fun t => 2*Real.cos t+1/Real.cos t^2-3) hx.le
    (fun t ht => by
      convert (((Real.hasDerivAt_sin t).const_mul 2).add
        (Real.hasDerivAt_tan (hcos t ht).ne')).sub ((hasDerivAt_id t).const_mul 3) using 1 <;>
        (try funext y) <;> (try simp [F,id,Pi.sub_apply,Pi.add_apply]) <;> ring) (fun t ht => by
      have hc := hcos t ht
      have he : 2*Real.cos t+1/Real.cos t^2-3 =
          (Real.cos t-1)^2*(2*Real.cos t+1)/Real.cos t^2 := by
        field_simp [hc.ne'] <;> ring
      rw [he]
      positivity)
  have hF : 0 ≤ F x := by simpa [F] using hf
  exact sub_nonneg.mp hF

private theorem huygensRatio {x : ℝ} (hx : 0 < x) (hhalf : x < Real.pi/2) :
    (3:ℝ) ≤ 2*(Real.sin x/x)+Real.tan x/x := by
  have h := (le_div_iff₀ hx).2 (sinTan hx hhalf)
  simpa only [add_div, mul_div_assoc] using h

theorem target_bound : target_pred (2) := by
  intro x hx hp
  nlinarith only [huygensRatio hx hp, sq_nonneg (Real.sin x/x-1)]

end SharpBounds

#print axioms SharpBounds.target_bound
