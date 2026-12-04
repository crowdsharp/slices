import JacobsthalFormal.PrimeThetaLowerV216
import JacobsthalFormal.SupportAbelIdentityV215

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The Chebyshev measure gives prime p the mass log p. -/
def primeThetaWeight (p : ℕ) : ℝ := if p.Prime then Real.log (p:ℝ) else 0

theorem primeThetaWeight_nonneg (p : ℕ) : 0≤primeThetaWeight p := by
  unfold primeThetaWeight
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · rfl

theorem primeThetaWeight_cumulative (t : ℝ) :
    supportCumulative primeThetaWeight t=primeThetaNat ⌊t⌋₊ := by
  simp only [supportCumulative,primeThetaWeight,primeThetaNat,Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_Icc,Finset.mem_range]
  omega

/-- Real-cutoff transfer keeps the floor loss explicit. -/
theorem primeThetaWeight_lower_floor {t : ℝ} (ht : 36288≤t) :
    (9/10:ℝ)*(t-1)≤supportCumulative primeThetaWeight t := by
  have hn : 36288≤⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have h := primeThetaNat_thirty_lower hn
  have hf : t<(⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one t
  rw [primeThetaWeight_cumulative]
  linarith

/-- A convenient homogeneous lower estimate, with the stronger floor version retained. -/
theorem primeThetaWeight_lower {t : ℝ} (ht : 36288≤t) :
    (8999/10000:ℝ)*t≤supportCumulative primeThetaWeight t := by
  have h := primeThetaWeight_lower_floor ht
  linarith

end
end JacobsthalFormal
