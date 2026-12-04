import Subcubic.FinitePartialSummation

/-! The previously external GreavesLogInput is a theorem of finite partial
summation and calculus. No prime-distribution statement is assumed here. -/
namespace Subcubic
open Oppermann Set
open scoped BigOperators

theorem greaves_log_input : GreavesLogInput := by
  classical
  intro z y E φ φ' hz hzy hE hprime hpos hanti hd hc
  suffices h : (∑ p ∈ primeWindow z y, (1/(p:ℝ))*φ p) ≤
      (∫ t in z..y, φ t * logDensity t) +
        (Real.log (Real.log z)-Real.log (Real.log z)+E)*φ z by
    simpa only [sub_self,zero_add] using h
  apply finite_decreasing_weight_bound (primeWindow z y)
    (fun p => 1/(p:ℝ)) (fun p => (p:ℝ)) (B := fun t => Real.log (Real.log t)-Real.log (Real.log z)+E)
    (g := logDensity) hzy
    (fun p hp => (mem_primeWindow.mp hp).2)
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with he | hzt
    · subst t
      have hzero : (∑ p ∈ primeWindow z y, if (p:ℝ) < z then 1/(p:ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact if_neg (not_lt_of_ge (mem_primeWindow.mp hp).2.1)
      simpa only [hzero,sub_self,zero_add] using hE
    · have hfilter : (primeWindow z y).filter (fun p : ℕ => (p:ℝ) < t) = primeWindow z t := by
        ext p
        simp only [Finset.mem_filter,mem_primeWindow]
        constructor
        · rintro ⟨⟨hp,hzp,_⟩,hpt⟩
          exact ⟨hp,hzp,hpt⟩
        · rintro ⟨hp,hzp,hpt⟩
          exact ⟨⟨hp,hzp,hpt.trans_le ht.2⟩,hpt⟩
      rw [← Finset.sum_filter,hfilter]
      exact hprime z t le_rfl hzt ht.2
  · exact (hpos y ⟨hzy.le,le_rfl⟩).le
  · exact hanti
  · exact hd
  · exact hc
  · intro t ht
    simpa only [sub_zero,add_zero] using
      ((hasDerivAt_logLog (hz.trans_le ht.1)).sub_const (Real.log (Real.log z))).add_const E
  · exact continuousOn_logDensity hz

end Subcubic
