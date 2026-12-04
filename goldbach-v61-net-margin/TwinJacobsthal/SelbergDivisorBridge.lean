import TwinJacobsthal.SelbergPrimeWeights

namespace TwinJacobsthal
open scoped BigOperators
noncomputable section

theorem selbergSupport_squarefree {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) :
    Squarefree (∏ p ∈ Q, p) := by
  have hp : PrimeSupport Q.toList := ⟨Finset.nodup_toList _, fun p hp => hQ p (Finset.mem_toList.mp hp)⟩
  simpa only [Finset.prod_toList] using hp.squarefree

theorem selbergDivisorFamily_primeFactors {Q d : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    {x : ℝ} (hd : d ∈ selbergDivisorFamily Q x) :
    (∏ p ∈ d, p : ℕ).primeFactors=d :=
  Nat.primeFactors_prod (fun p hp => hQ p ((mem_selbergDivisorFamily.mp hd).1 hp))

theorem selberg_primeFactors_lcm {m n : ℕ} (hm : m≠0) (hn : n≠0) :
    (Nat.lcm m n).primeFactors=m.primeFactors ∪ n.primeFactors := by
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors_of_ne_zero hm,
    Nat.mem_primeFactors_of_ne_zero hn, Nat.mem_primeFactors_of_ne_zero (Nat.lcm_ne_zero hm hn)]
  constructor
  · rintro ⟨hp,hd⟩
    rcases hp.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul m n)) with h | h
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp,h⟩
  · rintro (⟨hp,hd⟩ | ⟨hp,hd⟩)
    · exact ⟨hp,hd.trans (Nat.dvd_lcm_left m n)⟩
    · exact ⟨hp,hd.trans (Nat.dvd_lcm_right m n)⟩

theorem selbergLCM_omega {Q d e : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    {x : ℝ} (hd : d ∈ selbergDivisorFamily Q x) (he : e ∈ selbergDivisorFamily Q x) :
    (Nat.lcm (∏ p ∈ d, p) (∏ p ∈ e, p)).primeFactors.card=(d ∪ e).card := by
  have hd0 := (selbergSupport_squarefree (fun p hp => hQ p ((mem_selbergDivisorFamily.mp hd).1 hp))).ne_zero
  have he0 := (selbergSupport_squarefree (fun p hp => hQ p ((mem_selbergDivisorFamily.mp he).1 hp))).ne_zero
  rw [selberg_primeFactors_lcm hd0 he0, selbergDivisorFamily_primeFactors hQ hd,
    selbergDivisorFamily_primeFactors hQ he]

/-- This is the actual bijection between the subset cutoff and the paper's natural divisors. -/
theorem selbergSubsetSum_eq_divisorSum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (x : ℝ) (f : Finset ℕ → ℚ) :
    (∑ d ∈ selbergDivisorFamily Q x, f d)=
      ∑ n ∈ (contourBelow x).filter (fun n => n ∣ ∏ p ∈ Q, p), f n.primeFactors := by
  apply Finset.sum_bij (fun d _ => ∏ p ∈ d, p)
  · intro d hd
    have hd' := mem_selbergDivisorFamily.mp hd
    exact Finset.mem_filter.mpr ⟨mem_contourBelow.mpr
      ⟨Finset.prod_pos (fun p hp => (hQ p (hd'.1 hp)).pos),hd'.2⟩,
      Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hd'.1⟩
  · intro d hd e he hde
    have h := congrArg Nat.primeFactors hde
    simpa only [selbergDivisorFamily_primeFactors hQ hd,
      selbergDivisorFamily_primeFactors hQ he] using h
  · intro n hn
    obtain ⟨hn,hdvd⟩ := Finset.mem_filter.mp hn
    have hsq := (selbergSupport_squarefree hQ).squarefree_of_dvd hdvd
    have heq := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : n.primeFactors ⊆ Q := by
      have h := Nat.primeFactors_mono hdvd (selbergSupport_squarefree hQ).ne_zero
      simpa only [Nat.primeFactors_prod hQ] using h
    refine ⟨n.primeFactors,mem_selbergDivisorFamily.mpr ⟨hsub,?_⟩,heq⟩
    simpa only [heq] using (mem_contourBelow.mp hn).2
  · intro d hd
    rw [selbergDivisorFamily_primeFactors hQ hd]

theorem selbergG2_eq_divisor_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (x : ℝ) :
    selbergG2 Q x=∑ n ∈ (contourBelow x).filter (fun n => n ∣ ∏ p ∈ Q, p),
      ∏ p ∈ n.primeFactors, 2/((p:ℚ)-2) :=
  selbergSubsetSum_eq_divisorSum hQ x selbergPrimeMass

theorem selbergQ6_eq_divisor_sum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (x : ℝ) :
    selbergQ6 Q x=∑ n ∈ (contourBelow x).filter (fun n => n ∣ ∏ p ∈ Q, p),
      ∏ p ∈ n.primeFactors, 2*((p:ℚ)+1)/((p:ℚ)-2) := by
  rw [selbergQ6_eq_prime_product_sum]
  exact selbergSubsetSum_eq_divisorSum hQ x _

/-- At the unrestricted support, this is the G2 already used by the analytic formalization. -/
theorem selbergG2_cast_contour (x : ℝ) :
    (selbergG2 (contourPrimeSupport x) x:ℝ)=G2 x := by
  rw [selbergG2_eq_divisor_sum (fun _ hp => (mem_contourPrimeSupport.mp hp).1)]
  push_cast
  exact (G2_eq_prime_support_sum x).symm

theorem selbergQ6_cast_contour (x : ℝ) :
    (selbergQ6 (contourPrimeSupport x) x:ℝ)=Q6 x := by
  rw [selbergQ6_eq_divisor_sum (fun _ hp => (mem_contourPrimeSupport.mp hp).1)]
  push_cast
  exact (Q6_eq_prime_support_sum x).symm

/-- Exact weighted norm, now expressed with the existing real Q6 and G2 functions. -/
theorem selbergPrimeWeight_norm_Q6_G2 {x : ℝ} (hx : 1<x) :
    ((∑ d ∈ selbergDivisorFamily (contourPrimeSupport x) x,
      |selbergPrimeWeight (contourPrimeSupport x) x d| * (2:ℚ)^d.card:ℚ):ℝ)=Q6 x/G2 x := by
  rw [selbergPrimeWeight_norm (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hx]
  push_cast
  rw [selbergQ6_cast_contour, selbergG2_cast_contour]

theorem selbergPrimeWeight_decay_Q6_G2 {x : ℝ} (hx : 1<x) :
    ((∑ d ∈ selbergDivisorFamily (contourPrimeSupport x) x,
      ∑ e ∈ selbergDivisorFamily (contourPrimeSupport x) x,
      |selbergPrimeWeight (contourPrimeSupport x) x d*selbergPrimeWeight (contourPrimeSupport x) x e| *
        (2:ℚ)^(d ∪ e).card:ℚ):ℝ)≤(Q6 x/G2 x)^2 := by
  have h := contourSelbergWeight_decay x hx
  have hr : ((∑ d ∈ selbergDivisorFamily (contourPrimeSupport x) x,
      ∑ e ∈ selbergDivisorFamily (contourPrimeSupport x) x,
      |selbergPrimeWeight (contourPrimeSupport x) x d*selbergPrimeWeight (contourPrimeSupport x) x e| *
        (2:ℚ)^(d ∪ e).card:ℚ):ℝ)≤
      ((selbergQ6 (contourPrimeSupport x) x:ℝ)/(selbergG2 (contourPrimeSupport x) x:ℝ))^2 := by
    exact_mod_cast h
  simpa only [selbergQ6_cast_contour, selbergG2_cast_contour] using hr

/-- Literal lcm prime-factor counts in the manuscript's double remainder sum. -/
theorem selbergPrimeWeight_decay_lcm {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) (hQ : ∀ p ∈ Q, 5≤p) {x : ℝ} (hx : 1<x) :
    (∑ d ∈ selbergDivisorFamily Q x, ∑ e ∈ selbergDivisorFamily Q x,
      |selbergPrimeWeight Q x d*selbergPrimeWeight Q x e| *
        (2:ℚ)^(Nat.lcm (∏ p ∈ d, p) (∏ p ∈ e, p)).primeFactors.card)≤
      (selbergQ6 Q x/selbergG2 Q x)^2 := by
  calc
    _ = ∑ d ∈ selbergDivisorFamily Q x, ∑ e ∈ selbergDivisorFamily Q x,
        |selbergPrimeWeight Q x d*selbergPrimeWeight Q x e| * (2:ℚ)^(d ∪ e).card := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [selbergLCM_omega hprime hd he]
    _ ≤ _ := selbergPrimeWeight_decay hQ hx

end
end TwinJacobsthal
