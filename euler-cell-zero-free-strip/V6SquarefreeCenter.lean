import JacobsthalFormal.ZetaEulerContinuationV224
import Mathlib.Tactic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! The squarefree center constant via finite Euler products and their limits.
The positive comparison product is ζ(4)/ζ(2), equal to π²/15. -/
namespace JacobsthalFormal.V6Transfer
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1000000

private theorem real_euler_factor_norm {p k : ℕ} (hk : 0<k) (hp : 1<p) :
    ‖(1-(p:ℂ)^(-(k:ℂ)))⁻¹‖ = (1-1/(p:ℝ)^k)⁻¹ := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp
  have hpow : (1:ℝ)<(p:ℝ)^k := one_lt_pow₀ hp1 (by omega)
  have hpos : 0<1-1/(p:ℝ)^k := by
    have h := (div_lt_one (by positivity : (0:ℝ)<(p:ℝ)^k)).mpr hpow
    linarith
  have he : (1-(p:ℂ)^(-(k:ℂ)))⁻¹ = (((1-1/(p:ℝ)^k)⁻¹:ℝ):ℂ) := by
    simp only [Complex.cpow_neg,Complex.cpow_natCast]
    push_cast
    simp only [one_div]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]

private theorem euler_factor_comparison {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : s.re=2) :
    ‖(1-(p:ℂ)^(-(4:ℂ)))⁻¹‖ ≤
      ‖(1-(p:ℂ)^(-(2:ℂ)))⁻¹‖*‖(1-(p:ℂ)^(-s))⁻¹‖ := by
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ)<p := by linarith
  let a : ℝ := 1/(p:ℝ)^2
  have ha0 : 0≤a := by dsimp [a];positivity
  have ha1 : a<1 := by
    apply (div_lt_one (pow_pos hp0 2)).mpr
    nlinarith
  have hn : ‖(p:ℂ)^(-s)‖=a := by
    rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp0,
      Complex.neg_re,hs,Real.rpow_neg (by positivity),Real.rpow_two]
    simp only [a,one_div]
  have hd : 0<‖1-(p:ℂ)^(-s)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have he : (p:ℂ)^(-s)=1 := by linear_combination -h
    rw [he,norm_one] at hn
    linarith
  have hu : ‖1-(p:ℂ)^(-s)‖≤1+a := by
    simpa only [norm_one,hn] using norm_sub_le (1:ℂ) ((p:ℂ)^(-s))
  have hinv : (1+a)⁻¹≤‖(1-(p:ℂ)^(-s))⁻¹‖ := by
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hd hu
  have hfour := real_euler_factor_norm (k:=4) (by norm_num) hp.one_lt
  have htwo := real_euler_factor_norm (k:=2) (by norm_num) hp.one_lt
  norm_num only [Nat.cast_ofNat] at hfour htwo
  rw [hfour,htwo]
  have h4 : 1/(p:ℝ)^4=a^2 := by dsimp [a];ring
  rw [h4]
  change (1-a^2)⁻¹ ≤ (1-a)⁻¹*_
  have he : (1-a^2)⁻¹=(1-a)⁻¹*(1+a)⁻¹ := by
    rw [←mul_inv]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr (by linarith))

/-- Unconditional squarefree center lower bound on Re(s)=2. -/
theorem zeta_norm_lower_two_squarefree {s : ℂ} (hs : s.re=2) :
    Real.pi^2/15≤‖riemannZeta s‖ := by
  have h2 := (riemannZeta_eulerProduct (s:=(2:ℂ)) (by norm_num)).norm
  have h4 := (riemannZeta_eulerProduct (s:=(4:ℂ)) (by norm_num)).norm
  have hS := (riemannZeta_eulerProduct (s:=s) (by rw [hs];norm_num)).norm
  have hlim : ‖riemannZeta 4‖≤‖riemannZeta 2‖*‖riemannZeta s‖ := by
    apply le_of_tendsto_of_tendsto h4 (h2.mul hS)
    apply Filter.Eventually.of_forall
    intro n
    simp only [norm_prod]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    exact euler_factor_comparison (Nat.mem_primesBelow.mp hp).2 hs
  rw [riemannZeta_four,riemannZeta_two] at hlim
  norm_num [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at hlim
  have hpi : 0<Real.pi^2 := pow_pos Real.pi_pos 2
  nlinarith only [hlim,hpi]

theorem zetaPoleRemoved_center_lower_two_squarefree (t : ℝ) :
    (Real.pi^2/15)*Real.sqrt (1+t^2) ≤
      ‖zetaPoleRemoved ((2:ℂ)+Complex.I*t)‖ := by
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hre : c.re=2 := by simp [c]
  have hne : c≠1 := by
    intro h
    have he := congrArg Complex.re h
    simp [hre] at he
  have hc : ‖c-1‖=Real.sqrt (1+t^2) := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq,c,pow_two]
  change _≤‖zetaPoleRemoved c‖
  rw [zetaPoleRemoved,Function.update_of_ne hne,norm_mul,hc]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (zeta_norm_lower_two_squarefree hre)
    (Real.sqrt_nonneg (1+t^2))

end
end JacobsthalFormal.V6Transfer
