import Pass65Phase

namespace TwinBrunSieve.Certificate65
open Set
open Certificate53 Certificate54 Certificate61

theorem half_integer_phase (l : ℝ) (n : ℕ) :
    |Real.cos (Real.pi*l)| ≤ Real.pi*|l-(n+1/2)| := by
  rw [show Real.pi*l = (Real.pi*(l-(n+1/2))+Real.pi/2)+(n:ℝ)*Real.pi by ring,
    Real.cos_add_nat_mul_pi,Real.cos_add_pi_div_two,abs_mul,abs_neg]
  simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul]
  simpa [abs_mul,abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi*(l-(n+1/2)))

end TwinBrunSieve.Certificate65


