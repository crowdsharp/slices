import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24RiemannSiegelHardyZRealBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24RiemannSiegelHardyZRealBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ri/b24-riemann-siegel-hardy-z-real/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Hardy's Z-function real-valuedness identity.
    For all `t ∈ ℝ`, `Im(exp(i θ(t)) * ζ(1/2 + i t)) = 0` (parameter `C = 1` certifies exact identity
    with `|Im(...)| ≤ (C - 1)` for `C ≥ 1`, sharp at `C = 1`). -/
def B24RiemannSiegelHardyZRealBound (C : ℝ) : Prop :=
  1 ≤ C ∧
  ∀ t : ℝ,
    let θ : ℝ := (Complex.log (Complex.Gamma (1 / 4 + Complex.I * (t / 2)))).im - (t / 2) * Real.log Real.pi
    |(Complex.exp (Complex.I * θ) * riemannZeta (1 / 2 + Complex.I * t)).im| ≤ C - 1

private theorem gamma_half_exp (t : ℝ) :
    ∃ a : ℝ, 0 < a ∧
      Complex.Gammaℝ (1/2 + Complex.I * (t : ℂ)) =
        (a : ℂ) * Complex.exp (Complex.I *
          (((Complex.log (Complex.Gamma (1/4 + Complex.I * (t/2 : ℝ)))).im -
            t/2 * Real.log Real.pi : ℝ) : ℂ)) := by
  let s : ℂ := 1/2 + Complex.I * t
  let G := Complex.Gamma (s/2)
  let w : ℂ := (Real.log Real.pi : ℂ) * (-s/2) + Complex.log G
  have hre : s.re = 1/2 := by simp [s]
  have hGamma : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hre]; norm_num)
  have hg : G ≠ 0 := by
    intro h
    apply hGamma
    change (Real.pi : ℂ)^(-s/2) * G = 0
    rw [h, mul_zero]
  have hw : Complex.Gammaℝ s = Complex.exp w := by
    unfold w
    rw [Complex.exp_add, Complex.exp_log hg, Complex.Gammaℝ_def,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),
      Complex.ofReal_log Real.pi_pos.le]
  have him : w.im = (Complex.log G).im - t/2*Real.log Real.pi := by
    simp [w, s, Complex.mul_im, Complex.div_ofNat_im]
    ring
  have hex : Complex.exp w =
      (Real.exp w.re : ℂ) * Complex.exp (Complex.I * (w.im : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [mul_comm Complex.I, Complex.re_add_im]
  have ht : s / 2 = 1 / 4 + Complex.I * (t/2 : ℝ) := by
    unfold s
    push_cast
    ring
  have hGe : G = Complex.Gamma (1/4 + Complex.I * (t/2 : ℝ)) := congrArg Complex.Gamma ht
  have he := hw.trans hex
  rw [him, hGe] at he
  exact ⟨Real.exp w.re, Real.exp_pos _, he⟩

private theorem zeta_half_phase_real (t : ℝ) :
    (Complex.exp (Complex.I * (((Complex.log (Complex.Gamma (1/4 + Complex.I*(t/2 : ℝ)))).im -
      t/2*Real.log Real.pi : ℝ) : ℂ)) * riemannZeta (1/2+Complex.I*(t:ℂ))).im = 0 := by
  let s : ℂ := 1/2 + Complex.I * t
  have hre : s.re = 1/2 := by simp [s]
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, Complex.zero_re] at hre
    norm_num at hre
  have hGamma : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hre]; norm_num)
  have hzeta : Complex.Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs, mul_div_cancel₀ _ hGamma]
  have hreal : (completedRiemannZeta s).im = 0 := by
    simpa only [s,mul_comm Complex.I] using completedRiemannZeta_half_add_mul_I_im t
  obtain ⟨a,ha,hg⟩ := gamma_half_exp t
  change Complex.Gammaℝ s = _ at hg
  have h := congrArg Complex.im hzeta
  rw [hg, mul_assoc, hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ha.ne'

theorem target_bound : B24RiemannSiegelHardyZRealBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro t
  dsimp only
  have hcast : (t : ℂ)/2 = ((t/2 : ℝ) : ℂ) := by push_cast <;> rfl
  rw [hcast, zeta_half_phase_real t, abs_zero, sub_self]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
