import TwinJacobsthal.TwinProductRounding

namespace TwinJacobsthal

/-- Reuse the kernel-verified primality check, restricting to primes at least five. -/
def qLeadingPrimeCheck (n : ℕ) : Bool := decide (5≤n) && twinPrimeCheck n

noncomputable section

theorem qLeadingPrimeCheck_iff (n : ℕ) :
    qLeadingPrimeCheck n=true ↔ n.Prime ∧ 5≤n := by
  simp only [qLeadingPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, twinPrimeCheck_iff]
  constructor
  · rintro ⟨h5,hp,_⟩; exact ⟨hp,h5⟩
  · rintro ⟨hp,h5⟩; exact ⟨h5,hp,by omega⟩

end
end TwinJacobsthal
