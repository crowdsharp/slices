import Subcubic.SymmetricLadderGuard

/-! Integer certificates for a one-gap semiprime bridge with a lower-square
collision guard. The gap bound remains an explicit external input. -/
namespace Subcubic

theorem continuous_semiprime_block_lower_guard_of_certificates {G X p lo hi m n : ℕ}
    (hgap : Oppermann.GapBound G X) (hp : p.Prime) (hop : Odd p)
    (hlo : 1 ≤ lo) (hn : 0 < n) (hβ : 2*n ≤ m) (hstart : 2*p ≤ lo^2)
    (hwidth : (n*(G*p+1))^n < m^n*lo^(m-n))
    (hmax : (hi+1)^m < (p*X)^n) (hguard : p^(2*n) < lo^m)
    {x : ℝ} (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ hi) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ InPowerInterval ((m : ℝ)/n) x (p*q) ∧
      OddSquarefreeAlmostPrime 2 (p*q) ∧ Oppermann.omega (p*q) = 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hloR : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hβR : (2 : ℝ) ≤ (m : ℝ)/n :=
    (le_div_iff₀ hnR).mpr (by exact_mod_cast hβ)
  have hlow := Real.rpow_le_rpow_of_exponent_le hloR hβR
  rw [Real.rpow_two] at hlow
  have hstartR : (2 : ℝ)*p ≤ (lo : ℝ)^2 := by exact_mod_cast hstart
  have hw := fractional_width_of_certificate (by omega : 0 < lo) hn (by omega) hwidth
  have hu : ((hi : ℝ)+1)^((m : ℝ)/n) < (p : ℝ)*X := by
    apply fractional_power_lt_of_power_lt (m := m) (n := n)
      (by positivity) (by positivity) hn
    exact_mod_cast hmax
  have hg : (p : ℝ)^2 < (lo : ℝ)^((m : ℝ)/n) := by
    apply lt_fractional_power_of_power_lt (m := m) (n := n) (by positivity) hn
    rw [← pow_mul]
    exact_mod_cast hguard
  exact continuous_semiprime_block_one_gap hgap hp hop (by linarith) (by linarith)
    (hstartR.trans hlow) (by exact_mod_cast hw) hu (Or.inl hg.le) hxlo hxhi

end Subcubic
