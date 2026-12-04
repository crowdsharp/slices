import TwinJacobsthal.Pass182RankinConvolution
import TwinJacobsthal.Pass180EulerCertificate

namespace TwinJacobsthal.Pass183
open scoped BigOperators
open Pass180 Pass182

noncomputable def rankinEulerTerm (k p : ℕ) : ℝ :=
  if 5 ≤ p ∧ p.Prime then 1+rankinEulerWeight k p/(p:ℝ) else 1

noncomputable def rankinEulerHead (W k : ℕ) : ℝ :=
  ∏ p ∈ Finset.range W, rankinEulerTerm k p

theorem rankin_euler_head_eq (W k : ℕ) : rankinEulerHead (W+1) k = rankinEulerMajorant W k := by
  unfold rankinEulerHead rankinEulerTerm rankinEulerMajorant
  rw [← Finset.prod_filter]
  congr 1
  ext p
  simp only [rankinEulerPrimes,Finset.mem_filter,Finset.mem_Icc,Finset.mem_range,Nat.lt_succ_iff]
  tauto

theorem rankin_euler_term_one_le (k p : ℕ) : 1 ≤ rankinEulerTerm k p := by
  unfold rankinEulerTerm
  split_ifs with h
  · exact le_add_of_nonneg_right (div_nonneg (rankin_euler_weight_nonneg h.1) (by positivity))
  · rfl

noncomputable def rankinEulerCertificateTerm (k p r : ℕ) : ℚ :=
  if 5 ≤ p ∧ r ≠ 0 then 1+((1+2/((p:ℚ)-2))^k-1)/(p:ℚ) else 1

private theorem rankin_euler_certificate_cast {k p r : ℕ} (h : 5 ≤ p ∧ r ≠ 0) :
    (rankinEulerCertificateTerm k p r:ℝ) = 1+rankinEulerWeight k p/(p:ℝ) := by
  simp only [rankinEulerCertificateTerm,if_pos h,rankinEulerWeight]
  push_cast
  rfl

theorem rankin_euler_certificate_nonneg (k p r : ℕ) : 0 ≤ rankinEulerCertificateTerm k p r := by
  apply (Rat.cast_nonneg (K:=ℝ)).mp
  by_cases h : 5 ≤ p ∧ r ≠ 0
  · rw [rankin_euler_certificate_cast h]
    exact add_nonneg zero_le_one (div_nonneg (rankin_euler_weight_nonneg h.1) (by positivity))
  · simp [rankinEulerCertificateTerm,h]

private theorem rankin_euler_row_term_le {p r t : ℕ} (hc : EulerRowCheck p r t) (k : ℕ) :
    rankinEulerTerm k p ≤ (rankinEulerCertificateTerm k p r:ℝ) := by
  by_cases hp : 5 ≤ p ∧ p.Prime
  · have hr : r ≠ 0 := by
      intro hr
      have he : p < 2 ∨ (2 ≤ t ∧ t < p ∧ p % t = 0) := by
        simpa only [EulerRowCheck,hr,if_true] using hc
      rcases he with he | ⟨h₂,ht,hd⟩
      · omega
      · have := (Nat.dvd_prime hp.2).mp (Nat.dvd_of_mod_eq_zero hd)
        omega
    rw [rankinEulerTerm,if_pos hp,rankin_euler_certificate_cast ⟨hp.1,hr⟩]
  · rw [rankinEulerTerm,if_neg hp]
    by_cases he : 5 ≤ p ∧ r ≠ 0
    · rw [rankin_euler_certificate_cast he]
      exact le_add_of_nonneg_right (div_nonneg (rankin_euler_weight_nonneg he.1) (by positivity))
    · simp [rankinEulerCertificateTerm,he]

theorem rankin_euler_cert_page {start budget k : ℕ} {rows : Array (ℕ × ℕ)}
    (h : EulerPageCheck start rows budget) :
    (∏ j ∈ Finset.range 250, rankinEulerTerm k (start+j)) ≤
      ((∏ j ∈ Finset.range 250, rankinEulerCertificateTerm k (start+j) (eulerPageRow rows j).1 : ℚ):ℝ) := by
  push_cast
  exact Finset.prod_le_prod
    (fun j _ => zero_le_one.trans (rankin_euler_term_one_le k (start+j)))
    (fun j hj => rankin_euler_row_term_le (h.1 ⟨j,Finset.mem_range.mp hj⟩) k)

theorem rankin_euler_cert_extend {start budget k prior next : ℕ} {rows : Array (ℕ × ℕ)}
    (h : EulerPageCheck start rows budget) (hp : rankinEulerHead start k ≤ ((prior:ℚ)/10^12:ℚ))
    (hn : ((prior:ℚ)/10^12)*(∏ j ∈ Finset.range 250, rankinEulerCertificateTerm k (start+j)
      (eulerPageRow rows j).1) ≤ (next:ℚ)/10^12) :
    rankinEulerHead (start+250) k ≤ ((next:ℚ)/10^12:ℚ) := by
  have hA : 0 ≤ ∏ j ∈ Finset.range 250, rankinEulerTerm k (start+j) :=
    Finset.prod_nonneg fun j _ => zero_le_one.trans (rankin_euler_term_one_le k (start+j))
  have hB : (0:ℝ) ≤ ((prior:ℚ)/10^12:ℚ) := by positivity
  rw [rankinEulerHead,Finset.prod_range_add]
  exact (mul_le_mul hp (rankin_euler_cert_page (k:=k) h) hA hB).trans
    (by exact_mod_cast hn)

end TwinJacobsthal.Pass183
