import BrunTitchmarsh.WheelSieve
import BrunTitchmarsh.PrimeCounting

/-! The revised manuscript's real-interval prime-deletion identity.
No Q7 or Q10 discrepancy table is assumed. A Q6 base certificate is still needed
to instantiate the new transition route numerically.
-/
namespace BrunTitchmarsh
open Finset

theorem density_delete_prime {Q p : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hcop : ¬p ∣ Q) :
    density (Q * p) = density Q * (1 - 1 / (p : ℝ)) := by
  have hc : Q.Coprime p := (hp.coprime_iff_not_dvd.mpr hcop).symm
  simp only [density_eq_totient, Nat.totient_mul hc, Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hq : (Q : ℝ) ≠ 0 := by positivity
  have hpp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

end BrunTitchmarsh
