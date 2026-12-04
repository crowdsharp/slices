import TwinJacobsthal.StrictHarmonic

open scoped BigOperators
open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

/-- Scaling identifies positive multiples below a strict real cutoff. -/
theorem sum_contour_multiples (f : ℕ→ℝ) (x : ℝ) {d : ℕ} (hd : 0<d) :
    (∑ n∈(contourBelow x).filter (fun n => d∣n),f n)=
      ∑ n∈contourBelow (x/(d:ℝ)),f (d*n) := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  symm
  apply Finset.sum_bij (fun n _ => d*n)
  · intro n hn
    obtain ⟨hn,hlt⟩ := mem_contourBelow.mp hn
    refine Finset.mem_filter.mpr ⟨mem_contourBelow.mpr ⟨Nat.mul_pos hd hn,?_⟩,dvd_mul_right d n⟩
    simpa only [Nat.cast_mul,mul_comm] using (lt_div_iff₀ hdR).mp hlt
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro n hn
    obtain ⟨hn,hdn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn,hlt⟩ := mem_contourBelow.mp hn
    obtain ⟨k,rfl⟩ := hdn
    refine ⟨k,mem_contourBelow.mpr ⟨by nlinarith,?_⟩,rfl⟩
    apply (lt_div_iff₀ hdR).mpr
    simpa only [Nat.cast_mul,mul_comm] using hlt
  · intro n _; rfl

theorem strictHarmonic_multiples (x : ℝ) {d : ℕ} (hd : 0<d) :
    (∑ n∈(contourBelow x).filter (fun n => d∣n),(n:ℝ)⁻¹)=
      (d:ℝ)⁻¹*strictHarmonic (x/(d:ℝ)) := by
  rw [sum_contour_multiples _ x hd,strictHarmonic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [mul_comm]

theorem coprime_six_iff_not_dvd (n : ℕ) :
    n.Coprime 6 ↔ ¬2∣n ∧ ¬3∣n := by
  rw [show 6=2*3 by decide,Nat.coprime_mul_iff_right]
  exact and_congr
    (Nat.coprime_comm.trans (by decide : Nat.Prime 2).coprime_iff_not_dvd)
    (Nat.coprime_comm.trans (by decide : Nat.Prime 3).coprime_iff_not_dvd)

/-- Exact exclusion of multiples of two and three, with no restriction on x. -/
theorem wheelHarmonic_inclusion_exclusion (x : ℝ) :
    wheelHarmonic x=strictHarmonic x-(2:ℝ)⁻¹*strictHarmonic (x/2)-
      (3:ℝ)⁻¹*strictHarmonic (x/3)+(6:ℝ)⁻¹*strictHarmonic (x/6) := by
  have h2 := strictHarmonic_multiples x (by decide : 0<2)
  have h3 := strictHarmonic_multiples x (by decide : 0<3)
  have h6 := strictHarmonic_multiples x (by decide : 0<6)
  simp only [Nat.cast_ofNat] at h2 h3 h6
  rw [← h2,← h3,← h6,wheelHarmonic_eq_sum,strictHarmonic]
  simp only [Finset.sum_filter,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have h6 : 6∣n ↔ 2∣n ∧ 3∣n := by omega
  simp only [coprime_six_iff_not_dvd,h6]
  by_cases h2 : 2∣n <;> by_cases h3 : 3∣n <;> simp [h2,h3]

/-- Constant term in the six-wheel harmonic sum. -/
def sixWheelEulerConstant : ℝ :=
  Real.eulerMascheroniConstant/3+Real.log 2/3+Real.log 3/6

theorem sixWheelEulerConstant_pos : 0<sixWheelEulerConstant := by
  have hg := Real.one_half_lt_eulerMascheroniConstant
  have h2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  unfold sixWheelEulerConstant
  linarith

theorem sixWheel_log_inclusion_exclusion {x : ℝ} (hx : 0<x) :
    (Real.log x+Real.eulerMascheroniConstant)-
      (2:ℝ)⁻¹*(Real.log (x/2)+Real.eulerMascheroniConstant)-
      (3:ℝ)⁻¹*(Real.log (x/3)+Real.eulerMascheroniConstant)+
      (6:ℝ)⁻¹*(Real.log (x/6)+Real.eulerMascheroniConstant)=
      Real.log x/3+sixWheelEulerConstant := by
  rw [Real.log_div hx.ne' (by norm_num : (2:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (3:ℝ)≠0),
    Real.log_div hx.ne' (by norm_num : (6:ℝ)≠0)]
  have h6 : Real.log 6=Real.log 2+Real.log 3 := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  rw [h6,sixWheelEulerConstant]
  ring

/-- Four ordinary harmonic errors, each contributing at most 1/x. -/
theorem wheelHarmonic_log_error {x : ℝ} (hx : 0<x) :
    |wheelHarmonic x-Real.log x/3-sixWheelEulerConstant|≤4/x := by
  let E := fun y : ℝ => strictHarmonic y-Real.log y-Real.eulerMascheroniConstant
  have he : wheelHarmonic x-Real.log x/3-sixWheelEulerConstant=
      E x-(2:ℝ)⁻¹*E (x/2)-(3:ℝ)⁻¹*E (x/3)+(6:ℝ)⁻¹*E (x/6) := by
    have hm := sixWheel_log_inclusion_exclusion hx
    rw [wheelHarmonic_inclusion_exclusion]
    dsimp only [E]
    linarith
  have h1 : |E x|≤1/x := strictHarmonic_log_error hx
  have h2 : |E (x/2)|≤1/(x/2) := strictHarmonic_log_error (by positivity)
  have h3 : |E (x/3)|≤1/(x/3) := strictHarmonic_log_error (by positivity)
  have h6 : |E (x/6)|≤1/(x/6) := strictHarmonic_log_error (by positivity)
  rw [he]
  calc
    _ ≤ |E x|+|(2:ℝ)⁻¹*E (x/2)|+|(3:ℝ)⁻¹*E (x/3)|+|(6:ℝ)⁻¹*E (x/6)| := by
      have ha := abs_add (E x-(2:ℝ)⁻¹*E (x/2)-(3:ℝ)⁻¹*E (x/3)) ((6:ℝ)⁻¹*E (x/6))
      have hb := abs_sub (E x-(2:ℝ)⁻¹*E (x/2)) ((3:ℝ)⁻¹*E (x/3))
      have hc := abs_sub (E x) ((2:ℝ)⁻¹*E (x/2))
      linarith
    _ ≤ 1/x+(2:ℝ)⁻¹*(1/(x/2))+(3:ℝ)⁻¹*(1/(x/3))+(6:ℝ)⁻¹*(1/(x/6)) := by
      simp only [abs_mul,abs_inv,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (by norm_num : (0:ℝ)<6)]
      nlinarith
    _ = 4/x := by ring

theorem wheelHarmonic_log_bounds {x : ℝ} (hx : 0<x) :
    Real.log x/3+sixWheelEulerConstant-4/x≤wheelHarmonic x ∧
      wheelHarmonic x≤Real.log x/3+sixWheelEulerConstant+4/x := by
  have h := abs_le.mp (wheelHarmonic_log_error hx)
  constructor <;> linarith

end
end TwinJacobsthal
