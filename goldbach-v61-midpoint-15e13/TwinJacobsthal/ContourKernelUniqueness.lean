import TwinJacobsthal.ContourConvolution

open ArithmeticFunction
namespace TwinJacobsthal
noncomputable section

/-- A multiplicative cubic kernel on the six-wheel is uniquely specified by
its first three coefficients at each prime at least five. -/
theorem contour_cubic_ext {f g : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hf6 : ∀ n,¬n.Coprime 6 → f n=0) (hg6 : ∀ n,¬n.Coprime 6 → g n=0)
    (h1 : ∀ p,p.Prime → 5≤p → f p=g p)
    (h2 : ∀ p,p.Prime → 5≤p → f (p^2)=g (p^2))
    (h3 : ∀ p,p.Prime → 5≤p → f (p^3)=g (p^3))
    (h4 : ∀ p,p.Prime → ∀ k,f (p^(k+4))=g (p^(k+4))) : f=g := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers f hf g hg).mpr
  intro p e hp
  by_cases he : e=0
  · simp [he,hf.map_one,hg.map_one]
  by_cases hc : p.Coprime 6
  · have h5 := prime_ge_five_of_coprime_six hp hc
    rcases e with _|_|_|_|e
    · exact (he rfl).elim
    · simpa only [Nat.zero_add,Nat.pow_one] using h1 p hp h5
    · exact h2 p hp h5
    · exact h3 p hp h5
    · exact h4 p hp e
  · have hc' : ¬(p^e).Coprime 6 := by
      rwa [Nat.coprime_pow_left_iff (by omega)]
    rw [hf6 _ hc',hg6 _ hc']

theorem qContourCorrection_unique (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (h6 : ∀ n,¬n.Coprime 6 → f n=0)
    (h1 : ∀ p,p.Prime → 5≤p → f p=6/((p:ℝ)-2))
    (h2 : ∀ p,p.Prime → 5≤p → f (p^2)= -(3*(p:ℝ)+6)/((p:ℝ)-2))
    (h3 : ∀ p,p.Prime → 5≤p → f (p^3)=(2*(p:ℝ)+2)/((p:ℝ)-2))
    (h4 : ∀ p,p.Prime → ∀ k,f (p^(k+4))=0) : f=qContourCorrection := by
  apply contour_cubic_ext hf qContourCorrection_multiplicative h6
    (fun _ h => qContourCorrection_eq_zero h)
  · intro p hp h5; rw [h1 p hp h5,qContourCorrection_prime hp h5]
  · intro p hp h5; rw [h2 p hp h5,qContourCorrection_prime_square hp h5]
  · intro p hp h5; rw [h3 p hp h5,qContourCorrection_prime_cube hp h5]
  · intro p hp k; rw [h4 p hp k,qContourCorrection_prime_pow_ge_four hp k]

theorem gContourCorrection_unique (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (h6 : ∀ n,¬n.Coprime 6 → f n=0)
    (h1 : ∀ p,p.Prime → 5≤p → f p=4/((p:ℝ)*((p:ℝ)-2)))
    (h2 : ∀ p,p.Prime → 5≤p → f (p^2)= -(3*(p:ℝ)+2)/((p:ℝ)^2*((p:ℝ)-2)))
    (h3 : ∀ p,p.Prime → 5≤p → f (p^3)=2/((p:ℝ)^2*((p:ℝ)-2)))
    (h4 : ∀ p,p.Prime → ∀ k,f (p^(k+4))=0) : f=gContourCorrection := by
  apply contour_cubic_ext hf gContourCorrection_multiplicative h6
    (fun _ h => gContourCorrection_eq_zero h)
  · intro p hp h5; rw [h1 p hp h5,gContourCorrection_prime hp h5]
  · intro p hp h5; rw [h2 p hp h5,gContourCorrection_prime_square hp h5]
  · intro p hp h5; rw [h3 p hp h5,gContourCorrection_prime_cube hp h5]
  · intro p hp k; rw [h4 p hp k,gContourCorrection_prime_pow_ge_four hp k]

end
end TwinJacobsthal
