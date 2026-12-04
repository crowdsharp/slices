import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real analytic monotonicity and endpoint transfers for revised Lemma 5.2. -/
namespace Oppermann

theorem hasDerivAt_decay_log {ρ δ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ (-δ) * Real.log (ρ * t))
      (x ^ (-δ - 1) * (1 - δ * Real.log (ρ * x))) x := by
  have hp := Real.hasDerivAt_rpow_const (p := -δ) (Or.inl hx.ne')
  have hl := ((hasDerivAt_id x).const_mul ρ).log (mul_pos hρ hx).ne'
  convert hp.mul hl using 1
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp
  ring

theorem strictAntiOn_decay_log {ρ δ N₀ : ℝ}
    (hρ : 1 ≤ ρ) (hN₀ : 0 < N₀) (hδ : 0 < δ)
    (hthreshold : 1 < δ * Real.log N₀) :
    StrictAntiOn (fun t : ℝ => t ^ (-δ) * Real.log (ρ * t)) (Set.Ici N₀) := by
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  apply strictAntiOn_of_deriv_neg (convex_Ici N₀)
  · intro x hx
    exact (hasDerivAt_decay_log hρpos (hN₀.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    have hx₀ : N₀ ≤ x := interior_subset hx
    have hxpos : 0 < x := hN₀.trans_le hx₀
    rw [(hasDerivAt_decay_log hρpos hxpos).deriv]
    have hmul : N₀ ≤ ρ * x := hx₀.trans (by nlinarith)
    have hlog := Real.log_le_log hN₀ hmul
    have hδlog := mul_le_mul_of_nonneg_left hlog hδ.le
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hxpos _) (by linarith)

theorem decay_log_le_endpoint {ρ δ N₀ N : ℝ}
    (hρ : 1 ≤ ρ) (hN₀ : 0 < N₀) (hδ : 0 < δ)
    (hthreshold : 1 < δ * Real.log N₀) (hN : N₀ ≤ N) :
    N ^ (-δ) * Real.log (ρ * N) ≤ N₀ ^ (-δ) * Real.log (ρ * N₀) := by
  exact (strictAntiOn_decay_log hρ hN₀ hδ hthreshold).antitoneOn
    (show N₀ ∈ Set.Ici N₀ by simp) (show N ∈ Set.Ici N₀ from hN) hN

theorem half_interval_ratio_bound {N₀ N X : ℝ}
    (hN₀ : 0 < N₀) (hN : N₀ ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N + 2 * Real.sqrt N) :
    1 < X / N ∧ X / N ≤ 1 + 2 / Real.sqrt N₀ := by
  have hNpos := hN₀.trans_le hN
  have hsN := Real.sqrt_pos.2 hNpos
  have hsN₀ := Real.sqrt_pos.2 hN₀
  constructor
  · exact (lt_div_iff₀ hNpos).2 (by simpa using hXlo)
  · calc
      X / N ≤ (N + 2 * Real.sqrt N) / N :=
        div_le_div_of_nonneg_right hXhi hNpos.le
      _ = 1 + 2 / Real.sqrt N := by
        apply (div_eq_iff hNpos.ne').2
        field_simp
        nlinarith [Real.sq_sqrt hNpos.le]
      _ ≤ 1 + 2 / Real.sqrt N₀ := by
        apply add_le_add_left
        apply (div_le_div_iff₀ hsN hsN₀).2
        nlinarith [Real.sqrt_le_sqrt hN]

theorem power_div_sqrt_factorization {N X θ : ℝ} (hN : 0 < N) (hX : 0 < X) :
    X ^ θ / Real.sqrt N = (X / N) ^ θ * N ^ (θ - 1/2) := by
  rw [Real.div_rpow hX.le hN.le, Real.rpow_sub hN, ← Real.sqrt_eq_rpow]
  field_simp [(Real.rpow_pos_of_pos hN θ).ne']

theorem normalized_power_le_of_ratio {N₀ N X ρ θ : ℝ}
    (hN₀ : 0 < N₀) (hN : N₀ ≤ N) (hX : 0 < X) (hρ : 0 < ρ)
    (hratio : X / N ≤ ρ) (hθ : 0 ≤ θ) (hθhalf : θ ≤ 1/2) :
    X ^ θ / Real.sqrt N ≤ ρ ^ θ * N₀ ^ (θ - 1/2) := by
  have hNpos := hN₀.trans_le hN
  rw [power_div_sqrt_factorization hNpos hX]
  exact mul_le_mul
    (Real.rpow_le_rpow (div_pos hX hNpos).le hratio hθ)
    (Real.rpow_le_rpow_of_nonpos hN₀ hN (by linarith))
    (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hρ.le _)

theorem normalized_power_log_le_of_ratio {N₀ N X ρ θ : ℝ}
    (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N) (hXlo : N < X) (hρ : 1 ≤ ρ)
    (hratio : X / N ≤ ρ) (hθ : 0 ≤ θ) (hθhalf : θ < 1/2)
    (hthreshold : 1 < (1/2 - θ) * Real.log N₀) :
    X ^ θ * Real.log X / Real.sqrt N ≤
      ρ ^ θ * N₀ ^ (θ - 1/2) * Real.log (ρ * N₀) := by
  have hN₀pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN₀
  have hNpos := hN₀pos.trans_le hN
  have hXpos := hNpos.trans hXlo
  have hρpos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hpow := Real.rpow_le_rpow (div_pos hXpos hNpos).le hratio hθ
  have hlog := Real.log_le_log hXpos ((div_le_iff₀ hNpos).1 hratio)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg ((hN₀.trans hN).trans hXlo.le)
  have hend : N ^ (θ - 1/2) * Real.log (ρ * N) ≤
      N₀ ^ (θ - 1/2) * Real.log (ρ * N₀) := by
    have he : θ - 1/2 = -(1/2 - θ) := by ring
    rw [he]
    exact decay_log_le_endpoint hρ hN₀pos (by linarith) hthreshold hN
  calc
    X ^ θ * Real.log X / Real.sqrt N =
        ((X / N) ^ θ * N ^ (θ - 1/2)) * Real.log X := by
      rw [← power_div_sqrt_factorization hNpos hXpos]
      ring
    _ ≤ (ρ ^ θ * N ^ (θ - 1/2)) * Real.log (ρ * N) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hNpos.le _))
        hlog hlogX (mul_nonneg (Real.rpow_nonneg hρpos.le _) (Real.rpow_nonneg hNpos.le _))
    _ ≤ ρ ^ θ * N₀ ^ (θ - 1/2) * Real.log (ρ * N₀) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hend (Real.rpow_nonneg hρpos.le θ)

/-- Lemma 5.2(i), strengthened to every base point `N₀ ≥ 1`. -/
theorem normalized_remainder_log_bound {N₀ N X η : ℝ}
    (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N + 2 * Real.sqrt N)
    (hη : 0 < η) (hηhalf : η < 1/2)
    (hthreshold : 1 < (1/2 - η) * Real.log N₀) :
    X ^ η * Real.log X / Real.sqrt N ≤
      (1 + 2 / Real.sqrt N₀) ^ η * N₀ ^ (η - 1/2) *
        Real.log ((1 + 2 / Real.sqrt N₀) * N₀) := by
  have hN₀pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN₀
  have hratio := (half_interval_ratio_bound hN₀pos hN hXlo hXhi).2
  have hρ : 1 ≤ 1 + 2 / Real.sqrt N₀ := le_add_of_nonneg_right (by positivity)
  exact normalized_power_log_le_of_ratio hN₀ hN hXlo hρ hratio hη.le hηhalf hthreshold

/-- Lemma 5.2(ii); neither a logarithmic threshold nor `N₀ ≥ 10^30` is needed. -/
theorem normalized_remainder_power_bound {N₀ N X η : ℝ}
    (hN₀ : 0 < N₀) (hN : N₀ ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N + 2 * Real.sqrt N)
    (hη : 0 ≤ η) (hηhalf : η ≤ 1/2) :
    X ^ η / Real.sqrt N ≤
      (1 + 2 / Real.sqrt N₀) ^ η * N₀ ^ (η - 1/2) := by
  have hratio := (half_interval_ratio_bound hN₀ hN hXlo hXhi).2
  have hXpos := (hN₀.trans_le hN).trans hXlo
  exact normalized_power_le_of_ratio hN₀ hN hXpos (by positivity) hratio hη hηhalf

theorem weighted_remainder_factorization {N X α : ℝ} (hN : 0 < N) (hX : 0 < X) :
    X ^ (1/2 - α) * Real.log X / Real.sqrt N =
      (X / N) ^ (1/2 - α) * N ^ (-α) * Real.log X := by
  have hp := power_div_sqrt_factorization (θ := 1/2 - α) hN hX
  have he : (1/2 - α) - 1/2 = -α := by ring
  rw [he] at hp
  calc
    _ = (X ^ (1/2 - α) / Real.sqrt N) * Real.log X := by ring
    _ = _ := by rw [hp]

/-- Lemma 5.2(iii), including the boundary case `α = 1/2`. -/
theorem weighted_remainder_log_bound {N₀ N X α : ℝ}
    (hN₀ : 1 ≤ N₀) (hN : N₀ ≤ N)
    (hXlo : N < X) (hXhi : X ≤ N + 2 * Real.sqrt N)
    (hα : 0 < α) (hαhalf : α ≤ 1/2)
    (hthreshold : 1 < α * Real.log N₀) :
    X ^ (1/2 - α) * Real.log X / Real.sqrt N ≤
      (1 + 2 / Real.sqrt N₀) ^ (1/2 - α) * N₀ ^ (-α) *
        Real.log ((1 + 2 / Real.sqrt N₀) * N₀) := by
  have hN₀pos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN₀
  have hratio := (half_interval_ratio_bound hN₀pos hN hXlo hXhi).2
  have hρ : 1 ≤ 1 + 2 / Real.sqrt N₀ := le_add_of_nonneg_right (by positivity)
  have h := normalized_power_log_le_of_ratio (θ := 1/2 - α)
    hN₀ hN hXlo hρ hratio (by linarith) (by linarith)
    (by convert hthreshold using 1; ring)
  have he : (1/2 - α) - 1/2 = -α := by ring
  simpa only [he] using h

end Oppermann
