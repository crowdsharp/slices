import Oppermann.GammaEnclosure
import Oppermann.BackupWindowRemainders

/-! backup window's complete numerical lower-sieve contribution, including the
remainder and the actual Euler--Mascheroni constant. Published results are
still explicit hypotheses. -/
namespace Oppermann.BackupWindow

theorem euler_gamma_upper_bound :
    Real.exp (-Real.eulerMascheroniConstant) ≤ (gammaExpHi : ℝ) := by
  simpa [gammaExpHi] using exp_euler_gamma_enclosure.2.le

theorem lower_sieve_backup_window_final
    (hsq : SquarefreeCountInput)
    {f C₂ : ℝ → ℝ} {N X : ℝ}
    (hsieve : PublishedLowerSieveInput f C₂)
    (hform : LowerClosedFormInput Real.eulerMascheroniConstant f)
    (hmertens : MertensLowerInput Real.eulerMascheroniConstant) (hC : LowerCoefficientInput C₂)
    (hpartial : PartialMertensInput 7080 (113/100000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    (hN : (N₀ : ℝ) ≤ N) (hXlo : N < X) (hXhi : X ≤ N+2*Real.sqrt N)
    (hcard : Real.sqrt N-1 ≤ A.card) :
    (1.22644849 : ℝ)*Real.sqrt N/Real.log X <
      (43/150 : ℝ)*(siftedSet A (X^(1/(43/5 : ℝ)))).card := by
  have hNpos : 0 < N := (by exact_mod_cast base_pos : (0 : ℝ) < N₀).trans_le hN
  have harea : Real.sqrt N*(areaLo : ℝ) ≤ A.card := by
    simpa [areaLo] using (relative_cardinality_bound hN hcard).le
  have hlower := lower_sieve_backup_window_numeric_main hsq hsieve hform hmertens hC hpartial hA
    (hN.trans hXlo.le) euler_gamma_upper_bound (Real.sqrt_pos.mpr hNpos) harea
  have hrem := squarefree_remainder_numeric hN hXlo hXhi
  ring_nf at hlower hrem ⊢
  linarith only [hlower, hrem]

end Oppermann.BackupWindow
