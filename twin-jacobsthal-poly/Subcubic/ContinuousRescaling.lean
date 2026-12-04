import Subcubic.RealPrimeGap

/-! Proposition 2.4 with an explicit lower-endpoint condition, and its exact
integer-power certificate interface. -/
namespace Subcubic

theorem continuous_semiprime_block {G X p : ℕ} {β lo hi x : ℝ}
    (hgap : Oppermann.GapBound G X) (hp : p.Prime) (hop : Odd p)
    (hβ : 1 < β) (hlo : 0 < lo) (hstart : 2*p ≤ lo^β)
    (hwidth : (requiredGap G X p : ℝ)*p+1 < β*lo^(β-1))
    (hmax : (hi+1)^β < p*X) (hxlo : lo ≤ x) (hxhi : x ≤ hi) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ InPowerInterval β x (p*q) ∧
      OddSquarefreeAlmostPrime 2 (p*q) ∧ Oppermann.omega (p*q) = 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hx : 0 < x := hlo.trans_le hxlo
  have hlow := Real.rpow_le_rpow hlo.le hxlo (by linarith : 0 ≤ β)
  have hderiv := Real.rpow_le_rpow hlo.le hxlo (by linarith : 0 ≤ β-1)
  have hupper := Real.rpow_le_rpow (by linarith : 0 ≤ x+1)
    (by linarith : x+1 ≤ hi+1) (by linarith : 0 ≤ β)
  have hinc := power_increment_strict hx hβ
  let a : ℝ := x^β/p
  let b : ℝ := ((x+1)^β-1)/p
  have ha : 2 ≤ a := (le_div_iff₀ hpR).mpr (hstart.trans hlow)
  have hb : b ≤ X := (div_le_iff₀ hpR).mpr (by nlinarith)
  have hw : a+(requiredGap G X p : ℝ) < b := by
    apply (lt_div_iff₀ hpR).mpr
    have he : a*(p : ℝ) = x^β := div_mul_cancel₀ _ hpR.ne'
    nlinarith
  obtain ⟨q,hq,hoq,hne,hqa,hqb⟩ := distinct_prime_in_real_interval hgap ha hb hw
  have hprod := distinct_odd_prime_product hp hq hop hoq hne.symm
  refine ⟨q,hq,hne,?_,hprod.1,hprod.2⟩
  constructor
  · have := (div_lt_iff₀ hpR).mp hqa
    push_cast
    nlinarith
  · have := (lt_div_iff₀ hpR).mp hqb
    push_cast
    nlinarith

theorem fractional_width_of_certificate {lo m n c : ℕ}
    (hlo : 0 < lo) (hn : 0 < n) (hm : n ≤ m)
    (hcert : (n*c)^n < m^n*lo^(m-n)) :
    (c : ℝ) < ((m : ℝ)/n)*(lo : ℝ)^((m : ℝ)/n-1) := by
  have hmpos : 0 < m := hn.trans_le hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have h := Oppermann.rpow_lower_of_integer_certificate hlo hmpos hn hcert
  have he : ((m-n : ℕ) : ℝ)/n = (m : ℝ)/n-1 := by
    rw [Nat.cast_sub hm]
    field_simp
  rw [he] at h
  have hh := (div_lt_iff₀ hmR).mp h
  push_cast at hh
  rw [show ((m : ℝ)/n)*(lo : ℝ)^((m : ℝ)/n-1) =
    ((lo : ℝ)^((m : ℝ)/n-1)*m)/n by ring]
  exact (lt_div_iff₀ hnR).mpr (by nlinarith)

/-- Every hypothesis below is an integer comparison or a primality certificate.
The extra `2*p <= lo^2` discharges the real lower endpoint explicitly. -/
theorem continuous_semiprime_block_of_certificates {G X p lo hi m n : ℕ}
    (hgap : Oppermann.GapBound G X) (hp : p.Prime) (hop : Odd p)
    (hlo : 1 ≤ lo) (hn : 0 < n) (hβ : 2*n ≤ m) (hstart : 2*p ≤ lo^2)
    (hwidth : (n*(requiredGap G X p*p+1))^n < m^n*lo^(m-n))
    (hmax : (hi+1)^m < (p*X)^n) {x : ℝ} (hxlo : (lo : ℝ) ≤ x) (hxhi : x ≤ hi) :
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
  exact continuous_semiprime_block hgap hp hop (by linarith) (by linarith)
    (hstartR.trans hlow) (by exact_mod_cast hw) hu hxlo hxhi

end Subcubic
