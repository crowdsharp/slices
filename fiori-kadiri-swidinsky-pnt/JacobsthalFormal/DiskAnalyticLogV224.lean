import JacobsthalFormal.DiskPrimitiveV224

/-! A normalized analytic logarithm on a zero-free disk, constructed from
an actual primitive of f'/f rather than a choice of principal arguments. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped Topology NNReal
noncomputable section

/-- A zero-free analytic function on a closed disk admits an analytic logarithm
of f/f(c) on the interior, normalized at c, with derivative f'/f. -/
theorem exists_normalized_disk_log {f : ℂ → ℂ} {c : ℂ} {R : ℝ≥0}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hn : ∀ z ∈ closedBall c R, f z ≠ 0) :
    ∃ P : ℂ → ℂ, P c = 0 ∧ DifferentiableOn ℂ P (ball c R) ∧
      (∀ z ∈ ball c R, HasDerivAt P (deriv f z/f z) z) ∧
      ∀ z ∈ ball c R, Complex.exp (P z) = f z/f c := by
  let k : ℂ → ℂ := fun z => deriv f z/f z
  have hk : AnalyticOnNhd ℂ k (closedBall c R) :=
    fun z hz => (hf.deriv z hz).div (hf z hz) (hn z hz)
  obtain ⟨P, hPc, hPd⟩ := exists_normalized_disk_primitive hR
    (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
  refine ⟨P, hPc, (fun z hz => (hPd z hz).differentiableAt.differentiableWithinAt), hPd, ?_⟩
  let u : ℂ → ℂ := fun z => f z*Complex.exp (-P z)
  have hu : ∀ z ∈ ball c R, HasDerivAt u 0 z := by
    intro z hz
    have hnz := hn z (ball_subset_closedBall hz)
    have hd := ((hf z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt).mul
      ((Complex.hasDerivAt_exp (-P z)).comp z (hPd z hz).neg)
    convert hd using 1
    · funext w
      rfl
    · change 0 = deriv f z * Complex.exp (-P z) +
        f z * (Complex.exp (-P z) * -(deriv f z / f z))
      field_simp [hnz] <;> ring
  intro z hz
  have hc : c ∈ ball c (R:ℝ) := mem_ball_self (by exact_mod_cast hR)
  have hconst : u z = u c := by
    have h := (convex_ball c (R:ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hu w hw).hasDerivWithinAt.hasFDerivWithinAt)
      (C := 0) (fun w _ => by simp) hc hz
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h
  have huc : u c = f c := by simp [u, hPc]
  rw [huc] at hconst
  have he := congrArg (fun x => x*Complex.exp (P z)) hconst
  change (f z*Complex.exp (-P z))*Complex.exp (P z) = f c*Complex.exp (P z) at he
  rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at he
  exact (eq_div_iff (hn c (mem_closedBall_self R.coe_nonneg))).mpr
    (by simpa only [mul_comm] using he.symm)

/-- The real part of any such logarithm is exactly the logarithm of the norm ratio. -/
theorem normalized_disk_log_re {f P : ℂ → ℂ} {c z : ℂ}
    (he : Complex.exp (P z) = f z/f c) :
    (P z).re = Real.log (‖f z‖/‖f c‖) := by
  have h := congrArg norm he
  rw [show ‖Complex.exp (P z)‖ = Real.exp (P z).re from Complex.norm_exp _, norm_div] at h
  have hlog := congrArg Real.log h
  simpa only [Real.log_exp] using hlog

/-- A norm upper bound and a positive center lower bound control the real part
of the normalized logarithm, on its entire domain of construction. -/
theorem normalized_disk_log_re_le {f P : ℂ → ℂ} {c z : ℂ} {L M : ℝ}
    (hL : 0 < L) (hc : L ≤ ‖f c‖) (hz : ‖f z‖ ≤ M)
    (hn : f z ≠ 0) (he : Complex.exp (P z) = f z/f c) :
    (P z).re ≤ Real.log (M/L) := by
  rw [normalized_disk_log_re he]
  apply Real.log_le_log (div_pos (norm_pos_iff.mpr hn) (hL.trans_le hc))
  exact div_le_div₀ ((norm_nonneg _).trans hz) hz hL hc

end
end JacobsthalFormal
