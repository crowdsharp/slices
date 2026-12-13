import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b71-bieberbach-koebe-a2/ (exclude .lake/) -/


namespace SharpBounds

/-- Koebe function second Taylor coefficient `(d/dz)|_0 (1/(1-z)^2) = 2 ≥ C`: `∀ n : ℕ, n = 2 → C ≤ n` (`C = 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ (f : ℂ → ℂ), DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    Set.InjOn f (Metric.ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    C ≤ ‖deriv (deriv f) 0‖ / 2

open Filter

private noncomputable def koebe (z : ℂ) : ℂ := z / (1 - z)^2

theorem target_bound : target_pred (2) := by
  have hder (z : ℂ) (hz : 1 - z ≠ 0) : HasDerivAt koebe ((1 + z) / (1 - z)^3) z := by
    have h1 : HasDerivAt (fun x : ℂ => 1 - x) (-1) z := by
      exact (hasDerivAt_id' z).const_sub 1
    have h := (hasDerivAt_id' z).fun_div (h1.pow 2) (pow_ne_zero 2 hz)
    have hcoef : ((1 : ℂ) * (1 - z)^2 - z * ((2 : ℂ) * (1 - z) * (-1))) / ((1 - z)^2)^2 =
        (1 + z) / (1 - z)^3 := by
      field_simp
      ring
    rw [← hcoef]
    unfold koebe
    simpa only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] using h
  have hne (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
    intro h
    have e : z = 1 := (sub_eq_zero.mp h).symm
    have hn : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [e] at hn
    norm_num [Complex.norm_def] at hn
  refine ⟨koebe, fun z hz => (hder z (hne z hz)).differentiableAt.differentiableWithinAt,
    ?_, by simp only [koebe, zero_div], ?_, ?_⟩
  · intro x hx y hy he
    have hxy : ‖x * y‖ < 1 := by
      have hn1 : ‖x‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      have hn2 : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      rw [Complex.norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg x) hn2.le).trans_lt hn1
    have hp : 1 - x * y ≠ 0 := by
      intro h
      exact (lt_irrefl (1 : ℝ)) (by simpa only [(sub_eq_zero.mp h).symm, norm_one] using hxy)
    change x / (1 - x)^2 = y / (1 - y)^2 at he
    have hh := (div_eq_div_iff (pow_ne_zero 2 (hne x hx)) (pow_ne_zero 2 (hne y hy))).mp he
    have hzero : (x - y) * (1 - x * y) = 0 := by linear_combination hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hp)
  · simpa using (hder 0 (by norm_num)).deriv
  · have hball : Metric.ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) :=
      Metric.ball_mem_nhds _ zero_lt_one
    have he : deriv koebe =ᶠ[nhds (0 : ℂ)] (fun z => (1 + z) / (1 - z)^3) := by
      filter_upwards [hball] with z hz
      exact (hder z (hne z hz)).deriv
    rw [he.deriv_eq]
    have htop : HasDerivAt (fun z : ℂ => 1 + z) 1 0 := by
      exact (hasDerivAt_id' (0 : ℂ)).const_add 1
    have hbottom : HasDerivAt (fun z : ℂ => 1 - z) (-1) 0 := by
      exact (hasDerivAt_id' (0 : ℂ)).const_sub 1
    have hv : HasDerivAt (fun z : ℂ => (1 + z) / (1 - z)^3) 4 0 := by
      convert htop.fun_div (hbottom.pow 3) (by norm_num) using 1
      norm_num
    rw [hv.deriv]
    norm_num [Complex.norm_def]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
