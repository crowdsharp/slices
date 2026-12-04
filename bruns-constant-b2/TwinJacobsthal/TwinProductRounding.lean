import TwinJacobsthal.ContourPolynomialCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace TwinJacobsthal

/-- A fixed sufficient bound below the certificate cutoff; exhaustive trial division otherwise. -/
def twinTrialBound (n : ℕ) : ℕ := if n<40000 then 200 else n

/-- Boolean trial division, skipping one and divisors at least the candidate. -/
def twinPrimeCheck (n : ℕ) : Bool :=
  decide (3≤n) && (List.range (twinTrialBound n)).all
    (fun d => decide (d<2 ∨ n≤d ∨ ¬d∣n))

noncomputable section

theorem twinTrialBound_sqrt (n : ℕ) : n.sqrt<twinTrialBound n := by
  unfold twinTrialBound
  split_ifs with h
  · exact Nat.sqrt_lt.mpr (by norm_num; exact h)
  · exact Nat.sqrt_lt_self (by omega)

theorem twinPrimeCheck_iff (n : ℕ) : twinPrimeCheck n=true ↔ n.Prime ∧ 3≤n := by
  simp only [twinPrimeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨h3,hall⟩
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, h3⟩
    intro d hd2 hdtop
    have hd := hall d (lt_of_le_of_lt hdtop (twinTrialBound_sqrt n))
    have hdn : d<n := lt_of_le_of_lt hdtop (Nat.sqrt_lt_self (by omega))
    exact (hd.resolve_left (by omega)).resolve_left (by omega)
  · rintro ⟨hp,h3⟩
    refine ⟨h3, ?_⟩
    intro d hd
    by_cases h2 : d<2
    · exact Or.inl h2
    · right
      by_cases hdn : n≤d
      · exact Or.inl hdn
      · exact Or.inr (by
          intro hdvd
          rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega)

end
end TwinJacobsthal
