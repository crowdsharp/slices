import Pass109.FiniteCutoffs

namespace Subcubic.Pass109
open Oppermann

/-- A numerical certificate can update H once per integer. Only prime positions
need a comparison with the normalized Euler product. -/
structure PrefixCertificate (Z R : ℕ) (ε B : ℝ) (H : ℕ → ℝ) : Prop where
  ordered : ∀ n < R, H n ≤ H (n+1)
  majorizes : ∀ p : ℕ, p.Prime → 3 ≤ p → p < R → sieveDensity p*Real.log p ≤ H p
  terminal : H R ≤ B
  start : H Z < (1+ε)*(sieveDensity Z*Real.log Z)
  jumps : ∀ q : ℕ, q.Prime → Z ≤ q → q < R →
    H q ≤ (1+ε)*(sieveDensity (q+1:ℕ)*Real.log q)

theorem finite_products_of_running_max {Z R : ℕ} {ε B : ℝ} {H : ℕ → ℝ} (hzr : Z ≤ R)
    (hc : PrefixCertificate Z R ε B H) : FiniteProducts Z ε R B := by
  have mono {a b : ℕ} (hab : a ≤ b) (hb : b ≤ R) : H a ≤ H b := by
    induction b,hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (hc.ordered b (by omega))
  constructor
  · intro p hp h3 hr
    have hpr : p < R := by exact_mod_cast hr
    exact (hc.majorizes p hp h3 hpr).trans ((mono hpr.le le_rfl).trans hc.terminal)
  · intro p hp h3 hz
    have h : p < Z := by exact_mod_cast hz
    have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
    have hm := (hc.majorizes p hp h3 (h.trans_le hzr)).trans_lt ((mono h.le hzr).trans_lt hc.start)
    apply (lt_div_iff₀ hlog).mpr
    apply (mul_lt_mul_left (sieveDensity_pos _)).mp
    rw [← mul_assoc,Pass106.density_cancel (Nat.cast_nonneg _) hz.le]
    linarith only [hm]
  · intro p q hp hq h3 hpq hz hr
    have hqr : q < R := by exact_mod_cast hr
    have hzq : Z ≤ q := by exact_mod_cast hz
    have hm := (hc.majorizes p hp h3 (hpq.trans_lt hqr)).trans
      ((mono hpq hqr.le).trans (hc.jumps q hq hzq hqr))
    apply (le_div_iff₀ (Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt))).mpr
    apply (mul_le_mul_left (sieveDensity_pos _)).mp
    rw [← mul_assoc,Pass106.density_cancel (Nat.cast_nonneg _) (by exact_mod_cast (by omega : p ≤ q+1))]
    linarith only [hm]

end Subcubic.Pass109
