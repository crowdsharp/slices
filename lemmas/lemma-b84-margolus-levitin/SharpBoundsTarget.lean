import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Deriv

namespace CrowdSharp.Lemmas

/-- Margolus–Levitin Quantum Speed Limit: Sets the fundamental physical limit on quantum gate clock speed. -/
noncomputable def lemma_b84_margolus_levitin_spec : Prop :=
  ∀ (x : ℝ), 0 ≤ x → Real.cos x ≥ 1 - (2 / Real.pi) * (x + Real.sin x)


end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

private theorem halfAngleArea {x : ℝ} (hx : 0 ≤ x) (hp : x ≤ Real.pi/2) :
    (Real.pi/2)*Real.sin x^2 ≤ x+Real.sin x*Real.cos x := by
  let F (t : ℝ) := t+Real.sin t*Real.cos t-(Real.pi/2)*Real.sin t^2
  let G (t : ℝ) := 2*Real.cos t-Real.pi*Real.sin t
  have hd (t : ℝ) : HasDerivAt F (Real.cos t*G t) t := by
    convert ((hasDerivAt_id t).add ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))).sub
      (((Real.hasDerivAt_sin t).pow 2).const_mul (Real.pi/2)) using 1
    · funext y
      rfl
    · simp only [G,Pi.mul_apply,id_eq]
      nlinarith only [Real.sin_sq_add_cos_sq t]
  have ha : AntitoneOn G (Set.Icc 0 (Real.pi/2)) := by
    intro u hu v hv huv
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hu.1
      (hv.2.trans (by linarith only [Real.pi_pos])) huv
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ u by linarith only [hu.1,Real.pi_pos]) hv.2 huv
    dsimp [G]
    linarith only [hcos,mul_le_mul_of_nonneg_left hsin Real.pi_pos.le]
  have hcos (t : ℝ) (ht : t ∈ Set.Icc 0 (Real.pi/2)) : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ht.1,Real.pi_pos],ht.2⟩
  have hresult : 0 ≤ F x := by
    by_cases hg : 0 ≤ G x
    · have hm : MonotoneOn F (Set.Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t => Real.cos t*G t)
          (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).hasDerivWithinAt) ?_
        intro t ht
        have hi : t ∈ Set.Icc 0 x := interior_subset ht
        have hh : t ∈ Set.Icc 0 (Real.pi/2) := ⟨hi.1,hi.2.trans hp⟩
        exact mul_nonneg (hcos t hh) (hg.trans (ha hh ⟨hx,hp⟩ hi.2))
      simpa [F] using hm ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx
    · have hm : AntitoneOn F (Set.Icc x (Real.pi/2)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun t => Real.cos t*G t)
          (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
          (fun t _ => (hd t).hasDerivWithinAt) ?_
        intro t ht
        have hi : t ∈ Set.Icc x (Real.pi/2) := interior_subset ht
        have hh : t ∈ Set.Icc 0 (Real.pi/2) := ⟨hx.trans hi.1,hi.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hcos t hh)
          ((ha ⟨hx,hp⟩ hh hi.1).trans (le_of_lt (lt_of_not_ge hg)))
      simpa [F,Real.sin_pi_div_two,Real.cos_pi_div_two] using
        hm ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩ hp
  exact sub_nonneg.mp hresult

theorem target_lemma : lemma_b84_margolus_levitin_spec := by
  intro x hx
  have hpi := Real.pi_pos
  by_cases hp : x ≤ Real.pi
  · let t := x/2
    have h := halfAngleArea (x:=t) (by dsimp [t]; linarith only [hx])
      (by dsimp [t]; linarith only [hp])
    have hxx : x = 2*t := by dsimp [t]; ring
    have hc : Real.cos x = 1-2*Real.sin t^2 := by
      rw [hxx,Real.cos_two_mul]
      nlinarith only [Real.sin_sq_add_cos_sq t]
    have hs : Real.sin x = 2*Real.sin t*Real.cos t := by rw [hxx,Real.sin_two_mul]
    have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (4:ℝ)/Real.pi by positivity)
    have hE : (4/Real.pi)*(Real.pi/2*Real.sin t^2) = 2*Real.sin t^2 := by
      field_simp [hpi.ne'] <;> ring
    rw [hE] at hh
    rw [hc,hs,hxx,show (2/Real.pi)*(2*t+2*Real.sin t*Real.cos t) =
      (4/Real.pi)*(t+Real.sin t*Real.cos t) by ring]
    linarith only [hh]
  · let F (t : ℝ) := t+Real.sin t
    have hd (t : ℝ) : HasDerivAt F (1+Real.cos t) t := by
      convert (hasDerivAt_id t).add (Real.hasDerivAt_sin t) using 1
      funext y
      rfl
    have hm : MonotoneOn F (Set.Icc Real.pi x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun t=>1+Real.cos t)
        (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt) ?_
      intro t _
      linarith only [Real.neg_one_le_cos t]
    have hp' := (lt_of_not_ge hp).le
    have hh : Real.pi ≤ x+Real.sin x := by
      simpa [F,Real.sin_pi] using hm ⟨le_rfl,hp'⟩ ⟨hp',le_rfl⟩ hp'
    have h2 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)/Real.pi by positivity)
    rw [show (2:ℝ)/Real.pi*Real.pi=2 by field_simp [hpi.ne']] at h2
    linarith only [h2,Real.neg_one_le_cos x]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
