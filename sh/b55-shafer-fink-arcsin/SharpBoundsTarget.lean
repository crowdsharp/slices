import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Shafer–Fink Inequality on `[0, 1]`:
    `C · x / (2 + √(1 - x²)) ≤ arcsin x` (exact `C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → C * x / (2 + Real.sqrt (1 - x ^ 2)) ≤ Real.arcsin x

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

private theorem cusaNumerator {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ Real.pi/2) :
    3*Real.sin x ≤ x*(2+Real.cos x) := by
  let G (t : ℝ) := Real.sin t-t*Real.cos t
  let H (t : ℝ) := 2*(1-Real.cos t)-t*Real.sin t
  let F (t : ℝ) := t*(2+Real.cos t)-3*Real.sin t
  have g {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ Real.pi/2) : 0 ≤ G u := by
    have h := fromDerivative (f:=G) (df:=fun t => t*Real.sin t) hu
      (fun t _ => by
        convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1 <;>
          (try funext y) <;> (try simp [G,id,Pi.sub_apply,Pi.mul_apply]) <;> ring)
      (fun t ht => mul_nonneg ht.1
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
            (ht.2.trans (hU.trans (by linarith only [Real.pi_pos])))))
    simpa [G] using h
  have h {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ Real.pi/2) : 0 ≤ H u := by
    have h := fromDerivative (f:=H) (df:=G) hu
      (fun t _ => by
        convert (((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).const_mul 2).sub
          ((hasDerivAt_id t).mul (Real.hasDerivAt_sin t)) using 1 <;>
          (try funext y) <;> (try simp [G,H,id,Pi.sub_apply,Pi.mul_apply]) <;> ring)
      (fun t ht => g ht.1 (ht.2.trans hU))
    simpa [H] using h
  have hf := fromDerivative (f:=F) (df:=H) hx
    (fun t _ => by
      convert ((hasDerivAt_id t).mul ((hasDerivAt_const t (2:ℝ)).add (Real.hasDerivAt_cos t))).sub
        ((Real.hasDerivAt_sin t).const_mul 3) using 1 <;>
        (try funext y) <;> (try simp [F,H,id,Pi.sub_apply,Pi.mul_apply]) <;> ring)
    (fun t ht => h ht.1 (ht.2.trans hxhalf))
  have hF : 0 ≤ F x := by simpa [F] using hf
  exact sub_nonneg.mp hF

theorem target_bound : target_pred (3) := by
  intro x hx h1
  have h := cusaNumerator (Real.arcsin_nonneg.mpr hx) (Real.arcsin_le_pi_div_two x)
  rw [Real.sin_arcsin (by linarith) h1,Real.cos_arcsin] at h
  exact (div_le_iff₀ (by positivity)).2 h

end SharpBounds

#print axioms SharpBounds.target_bound
