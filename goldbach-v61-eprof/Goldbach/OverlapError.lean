import Goldbach.ArithmeticCertificates

/-! Quantitative accounting for the cofactor restriction. Dropping that
restriction is an approximation and creates repeated-prime contributions. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem supportSum_nonneg {P : Finset ℕ} {h : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) (W : ℝ) : 0 ≤ supportSum P h W := by
  unfold supportSum
  apply Finset.sum_nonneg
  intro d hd
  split_ifs
  · exact Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hd hp))
  · exact le_rfl

theorem supportSum_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q) {h : ℕ → ℝ}
    (hh : ∀ p ∈ Q, 0 ≤ h p) (W : ℝ) : supportSum P h W ≤ supportSum Q h W := by
  unfold supportSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hPQ)
  intro d hd hnot
  split_ifs
  · exact Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hd hp))
  · exact le_rfl

/-- The exact error in unrestricted removal of one prime is a squared-prime term. -/
theorem single_prime_overlap_identity {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hp0 : 0 < p)
    (h : ℕ → ℝ) (W : ℝ) :
    supportSum P h W - (supportSum (insert p P) h W -
      h p * supportSum (insert p P) h (W/(p : ℝ))) =
      (h p)^2 * supportSum P h (W/((p : ℝ)*(p : ℝ))) := by
  rw [supportSum_insert hp hp0, supportSum_insert hp hp0, div_div]
  ring

theorem single_prime_unrestricted_lower {P : Finset ℕ} {p : ℕ}
    (hp : p ∉ P) (hp0 : 0 < p) {h : ℕ → ℝ} (hh : ∀ q ∈ P, 0 ≤ h q) (W : ℝ) :
    supportSum (insert p P) h W - h p * supportSum (insert p P) h (W/(p : ℝ)) ≤
      supportSum P h W := by
  have he := single_prime_overlap_identity hp hp0 h W
  have hn := mul_nonneg (sq_nonneg (h p)) (supportSum_nonneg hh (W/((p : ℝ)*(p : ℝ))))
  linarith

/-- A weighted union bound over the primes being excluded. -/
theorem excluded_mass_le (P B : Finset ℕ) (F : Finset ℕ → ℝ)
    (hF : ∀ m ∈ P.powerset, 0 ≤ F m) :
    (∑ m ∈ P.powerset, F m) - (∑ m ∈ (P \ B).powerset, F m) ≤
      ∑ p ∈ B, containingMass P {p} F := by
  have hf : P.powerset.filter (fun m => Disjoint B m) = (P \ B).powerset := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    rw [disjoint_comm]
  rw [← hf, Finset.sum_filter, ← Finset.sum_sub_distrib]
  unfold containingMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro m hm
  by_cases hdisj : Disjoint B m
  · rw [if_pos hdisj, sub_self]
    apply Finset.sum_nonneg
    intro p hp
    split_ifs <;> first | exact hF m hm | exact le_rfl
  · rw [if_neg hdisj, sub_zero]
    have hex : ∃ p ∈ B, p ∈ m := by
      by_contra hn
      apply hdisj
      apply Finset.disjoint_left.mpr
      intro p hpB hpm
      exact hn ⟨p,hpB,hpm⟩
    obtain ⟨p,hpB,hpm⟩ := hex
    have hterm : (if ({p} : Finset ℕ) ⊆ m then F m else 0) = F m := by
      rw [if_pos (Finset.singleton_subset_iff.mpr hpm)]
    nth_rw 1 [← hterm]
    apply Finset.single_le_sum (s := B) (a := p)
      (f := fun q : ℕ => if ({q} : Finset ℕ) ⊆ m then F m else 0)
    · intro q hq
      dsimp only
      split_ifs <;> first | exact hF m hm | exact le_rfl
    · exact hpB

/-- Explicit upper bound on the cost of forgetting cofactor coprimality. -/
theorem cofactor_gap_bound {P B : Finset ℕ} (hB : B ⊆ P)
    (hp : ∀ p ∈ P, 0 < p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p) (W : ℝ) :
    0 ≤ supportSum P h W - supportSum (P \ B) h W ∧
      supportSum P h W - supportSum (P \ B) h W ≤
        ∑ p ∈ B, h p * supportSum P h (W/(p : ℝ)) := by
  constructor
  · exact sub_nonneg.mpr (supportSum_mono Finset.sdiff_subset hh W)
  · have hF : ∀ m ∈ P.powerset,
        0 ≤ (if (∏ p ∈ m, (p : ℝ)) ≤ W then ∏ p ∈ m, h p else 0) := by
      intro m hm
      split_ifs
      · exact Finset.prod_nonneg (fun p hp' => hh p (Finset.mem_powerset.mp hm hp'))
      · exact le_rfl
    have hu := excluded_mass_le P B
      (fun m => if (∏ p ∈ m, (p : ℝ)) ≤ W then ∏ p ∈ m, h p else 0) hF
    apply hu.trans
    apply Finset.sum_le_sum
    intro p hpB
    rw [containingMass_factor (Finset.singleton_subset_iff.mpr (hB hpB)) hp]
    simp only [Finset.prod_singleton]
    exact mul_le_mul_of_nonneg_left
      (supportSum_mono Finset.sdiff_subset hh (W/(p : ℝ))) (hh p (hB hpB))

/-- The error bound for one term after discarding its coprimality restriction. -/
theorem weighted_cofactor_gap {P d : Finset ℕ} (hd : d ⊆ P)
    (hp : ∀ p ∈ P, 0 < p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p) (W : ℝ) :
    (∏ p ∈ d, h p) * (supportSum P h (W/(∏ p ∈ d, (p : ℝ))) -
      supportSum (P \ d) h (W/(∏ p ∈ d, (p : ℝ)))) ≤
      (∏ p ∈ d, h p) * ∑ p ∈ d, h p *
        supportSum P h (W/((∏ q ∈ d, (q : ℝ))*(p : ℝ))) := by
  have hc := (cofactor_gap_bound hd hp hh (W/(∏ p ∈ d, (p : ℝ)))).2
  simp_rw [div_div] at hc
  exact mul_le_mul_of_nonneg_left hc (Finset.prod_nonneg (fun p hp' => hh p (hd hp')))


/-- The tempting formula whose cofactor sum has no excluded-prime condition. -/
def unrestrictedIE (P B : Finset ℕ) (h : ℕ → ℝ) (W : ℝ) : ℝ :=
  ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, h p) *
    supportSum P h (W/(∏ p ∈ d, (p : ℝ)))

/-- A rigorous error budget for replacing every restricted cofactor sum by
an unrestricted one. The inner p already divides the removed support d,
so its extra occurrence is the repeated-prime overlap being charged. -/
theorem unrestrictedIE_error_bound {P B : Finset ℕ} (hB : B ⊆ P)
    (hp : ∀ p ∈ P, 0 < p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p) (W : ℝ) :
    |supportSum (P \ B) h W - unrestrictedIE P B h W| ≤
      ∑ d ∈ B.powerset, (∏ p ∈ d, h p) * ∑ p ∈ d, h p *
        supportSum P h (W/((∏ q ∈ d, (q : ℝ))*(p : ℝ))) := by
  rw [support_inclusion_exclusion hB hp]
  unfold unrestrictedIE
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro d hd
  have hdP := (Finset.mem_powerset.mp hd).trans hB
  have hH : 0 ≤ ∏ p ∈ d, h p := Finset.prod_nonneg (fun p hp' => hh p (hdP hp'))
  have hgap := (cofactor_gap_bound hdP hp hh (W/(∏ p ∈ d, (p : ℝ)))).1
  rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg hH, abs_sub_comm, abs_of_nonneg hgap]
  exact weighted_cofactor_gap hdP hp hh W


/-- Exact regression: at p=5,W=25 the lost mass is (2/3)^2=4/9. -/
theorem overlap_at_five_square :
    supportSum (∅ : Finset ℕ) (fun p => 2/((p : ℝ)-2)) 25 -
      (supportSum {5} (fun p => 2/((p : ℝ)-2)) 25 -
        (2/3 : ℝ)*supportSum {5} (fun p => 2/((p : ℝ)-2)) 5) = 4/9 := by
  have h := singleton_at_square (fun p => 2/((p : ℝ)-2))
  rw [h.1, h.2.1, h.2.2]
  norm_num

end LogDP

namespace ArithmeticSupports

/-- The overlap-error estimate expressed entirely in arithmetic divisor sums. -/
theorem divisor_unrestricted_error_bound {P B : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hB : B ⊆ P) {h : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) (W : ℝ) :
    |divisorSum (P \ B) h W -
      ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, h p) *
        divisorSum P h (W/(primeProduct d : ℝ))| ≤
      ∑ d ∈ B.powerset, (∏ p ∈ d, h p) * ∑ p ∈ d, h p *
        divisorSum P h (W/((primeProduct d : ℝ)*(p : ℝ))) := by
  have he := LogDP.unrestrictedIE_error_bound hB (fun p hp => (hP p hp).pos) hh W
  unfold LogDP.unrestrictedIE at he
  rw [supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)] at he
  simp_rw [supportSum_eq_divisorSum hP] at he
  simpa only [primeProduct, Nat.cast_prod] using he

end ArithmeticSupports
end Goldbach
