import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Becker–Stark Tangent Inequality on `(0, π/2)`:
    `tan x / x ≤ π² / (π² - C x²)` (exact `C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → x < Real.pi / 2 →
    C * x ^ 2 < Real.pi ^ 2 ∧ Real.tan x / x ≤ Real.pi ^ 2 / (Real.pi ^ 2 - C * x ^ 2)

end SharpBounds

namespace SharpBounds

private theorem cotAntitone :
    AntitoneOn (fun x : ℝ => x*Real.cos x/Real.sin x) (Set.Ioc 0 (Real.pi/2)) := by
  have hd (t : ℝ) (ht : t ∈ Set.Ioc 0 (Real.pi/2)) :
      HasDerivAt (fun x : ℝ => x*Real.cos x/Real.sin x)
        ((Real.sin t*Real.cos t-t)/Real.sin t^2) t := by
    have hsp : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
      (ht.2.trans_lt (by linarith only [Real.pi_pos]))
    convert (((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).div
      (Real.hasDerivAt_sin t) hsp.ne') using 1
    · funext y
      rfl
    · simp only [id_eq,Pi.mul_apply]
      congr 1
      linear_combination t*Real.sin_sq_add_cos_sq t
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => (Real.sin t*Real.cos t-t)/Real.sin t^2) (convex_Ioc _ _) ?_ ?_ ?_
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hm := interior_subset ht
    have hsn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi hm.1.le
      (hm.2.trans (by linarith only [Real.pi_pos]))
    have hs := Real.sin_le hm.1.le
    have hsc : Real.sin t*Real.cos t ≤ t := by
      calc
        _ ≤ Real.sin t*1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hsn
        _ ≤ _ := by simpa using hs
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsc) (sq_nonneg _)

private theorem numeratorNonpos {x : ℝ} (hx : 0 < x) (hb : x < Real.pi/2) :
    (Real.pi^2-4*x^2)*Real.sin x ≤ Real.pi^2*x*Real.cos x := by
  let F (t : ℝ) := (Real.pi^2-4*t^2)*Real.sin t-Real.pi^2*t*Real.cos t
  let D (t : ℝ) := t*((Real.pi^2-8)*Real.sin t-4*t*Real.cos t)
  let H (t : ℝ) := Real.pi^2-8-4*(t*Real.cos t/Real.sin t)
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    convert (((hasDerivAt_const t (Real.pi^2)).sub
      (((hasDerivAt_id t).pow 2).const_mul 4)).mul (Real.hasDerivAt_sin t)).sub
      (((hasDerivAt_id t).const_mul (Real.pi^2)).mul (Real.hasDerivAt_cos t)) using 1 <;>
      (try funext y) <;> (try simp [F,D,id,Pi.sub_apply,Pi.mul_apply]) <;> ring
  have hD (t : ℝ) (ht : t ∈ Set.Ioc 0 (Real.pi/2)) :
      D t = t*Real.sin t*H t := by
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (by linarith only [Real.pi_pos]))
    unfold D H
    field_simp [hs.ne'] <;> ring
  have hH : MonotoneOn H (Set.Ioc 0 (Real.pi/2)) := by
    intro s hs t ht hst
    have hh := cotAntitone hs ht hst
    dsimp [H]
    linarith only [hh]
  have hxmem : x ∈ Set.Ioc 0 (Real.pi/2) := ⟨hx,hb.le⟩
  have hout : F x ≤ 0 := by
    by_cases h : H x ≤ 0
    · have hanti : AntitoneOn F (Set.Icc 0 x) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc _ _) ?_ ?_ ?_
        · exact fun t _ => (hd t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd t).hasDerivWithinAt
        · intro t ht
          have hi := Set.mem_Ioo.mp (by simpa only [interior_Icc] using ht)
          have hm : t ∈ Set.Ioc 0 (Real.pi/2) := ⟨hi.1,hi.2.le.trans hb.le⟩
          have htH := (hH hm hxmem hi.2.le).trans h
          have hs := Real.sin_nonneg_of_nonneg_of_le_pi hi.1.le
            (hm.2.trans (by linarith only [Real.pi_pos]))
          rw [hD t hm]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hi.1.le hs) htH
      simpa [F] using hanti (show (0:ℝ) ∈ Set.Icc 0 x from ⟨le_rfl,hx.le⟩)
        (show x ∈ Set.Icc 0 x from ⟨hx.le,le_rfl⟩) hx.le
    · have hmono : MonotoneOn F (Set.Icc x (Real.pi/2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _) ?_ ?_ ?_
        · exact fun t _ => (hd t).continuousAt.continuousWithinAt
        · exact fun t _ => (hd t).hasDerivWithinAt
        · intro t ht
          have hi := Set.mem_Ioo.mp (by simpa only [interior_Icc] using ht)
          have hm : t ∈ Set.Ioc 0 (Real.pi/2) := ⟨hx.trans hi.1,hi.2.le⟩
          have htH := (le_of_lt (lt_of_not_ge h)).trans (hH hxmem hm hi.1.le)
          have hs := Real.sin_nonneg_of_nonneg_of_le_pi hm.1.le
            (hm.2.trans (by linarith only [Real.pi_pos]))
          rw [hD t hm]
          exact mul_nonneg (mul_nonneg hm.1.le hs) htH
      have hh := hmono (show x ∈ Set.Icc x (Real.pi/2) from ⟨le_rfl,hb.le⟩)
        (show Real.pi/2 ∈ Set.Icc x (Real.pi/2) from ⟨hb.le,le_rfl⟩) hb.le
      have hzero : F (Real.pi/2) = 0 := by
        simp [F,Real.sin_pi_div_two,Real.cos_pi_div_two] <;> ring
      rwa [hzero] at hh
  exact sub_nonpos.mp hout

theorem target_bound : target_pred (4) := by
  intro x hx hb
  have hpi := Real.pi_pos
  have hprod := mul_pos (show 0 < Real.pi-2*x by linarith only [hb])
    (show 0 < Real.pi+2*x by positivity)
  have hd : 0 < Real.pi^2-4*x^2 := by nlinarith only [hprod]
  have hc : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [hx,hpi],hb⟩
  refine ⟨sub_pos.mp hd,?_⟩
  rw [Real.tan_eq_sin_div_cos,div_div]
  apply (div_le_div_iff₀ (mul_pos hc hx) hd).2
  simpa only [mul_comm (Real.sin x), mul_assoc, mul_comm (Real.cos x) x] using
    numeratorNonpos hx hb

end SharpBounds

#print axioms SharpBounds.target_bound
