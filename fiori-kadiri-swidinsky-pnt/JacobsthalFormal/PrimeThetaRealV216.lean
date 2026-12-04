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

theorem primeThetaWeight_upper {t : ℝ} (ht : 36288≤t) :
    supportCumulative primeThetaWeight t≤(557/500:ℝ)*t := by
  have hn : 36288≤⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have h := primeThetaNat_thirty_tail hn
  have hf : (⌊t⌋₊:ℝ)≤t := Nat.floor_le (by linarith : 0≤t)
  rw [primeThetaWeight_cumulative]
  linarith

theorem primeThetaWeight_sandwich {t : ℝ} (ht : 36288≤t) :
    (8999/10000:ℝ)*t≤supportCumulative primeThetaWeight t ∧
      supportCumulative primeThetaWeight t≤(557/500:ℝ)*t :=
  ⟨primeThetaWeight_lower ht,primeThetaWeight_upper ht⟩

/-- No prime can be hidden by real-to-natural rounding when the theta endpoints differ. -/
theorem prime_exists_of_theta_increase {a b : ℝ} (ha : 0≤a) (hab : a≤b)
    (hinc : supportCumulative primeThetaWeight a<supportCumulative primeThetaWeight b) :
    ∃ p : ℕ, p.Prime ∧ a<p ∧ (p:ℝ)≤b := by
  classical
  by_contra hn
  push_neg at hn
  have hzero : ∀ p ∈ Finset.Icc 0 ⌊b⌋₊, p ∉ Finset.Icc 0 ⌊a⌋₊ → primeThetaWeight p=0 := by
    intro p hp hpnot
    have hpB : p≤⌊b⌋₊ := (Finset.mem_Icc.mp hp).2
    have hpA : ⌊a⌋₊<p := by simp only [Finset.mem_Icc] at hpnot; omega
    have hpa : a<(p:ℝ) := (Nat.floor_lt ha).mp hpA
    have hpb : (p:ℝ)≤b := (Nat.le_floor_iff (ha.trans hab)).mp hpB
    have hnp : ¬p.Prime := fun h => (not_lt_of_ge hpb) (hn p h hpa)
    simp [primeThetaWeight,hnp]
  have he : supportCumulative primeThetaWeight a=supportCumulative primeThetaWeight b := by
    exact Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab)) hzero
  linarith

/-- A uniform elementary prime interval, valid at every real endpoint in the active tail. -/
theorem prime_exists_in_thirty_interval {a : ℝ} (ha : 36288≤a) :
    ∃ p : ℕ, p.Prime ∧ a<p ∧ (p:ℝ)≤(31/25)*a := by
  have hab : a≤(31/25:ℝ)*a := by linarith
  apply prime_exists_of_theta_increase (by linarith) hab
  have hl := primeThetaWeight_lower_floor (ha.trans hab)
  have hu := primeThetaWeight_upper ha
  linarith

end
end JacobsthalFormal
