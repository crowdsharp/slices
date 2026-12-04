import TwinJacobsthal.GFiniteFactorCheck
import TwinJacobsthal.RoundedRationalSum

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- The rounding rule only needs the bound for the term being added. -/
theorem roundedRationalSumStep_sound_at (f : ℕ → ℝ) (lo hi : ℕ → ℚ)
    (n : ℕ) (B : ℤ×ℤ) (hb : (lo n:ℝ)≤f n ∧ f n≤(hi n:ℝ))
    (hB : RationalSumBracket f n B) :
    RationalSumBracket f (n+1) (roundedRationalSumStep lo hi n B) := by
  have hlo := (rat_floor_real_bounds ((1000000000000:ℚ)*lo n)).1
  have hhi := (rat_floor_real_bounds ((1000000000000:ℚ)*hi n)).2
  simp only [Rat.cast_mul,Rat.cast_ofNat,Int.cast_add,Int.cast_one] at hlo hhi
  rcases hB with ⟨hBl,hBu⟩
  simp only [RationalSumBracket,roundedRationalSumStep,Prod.fst,Prod.snd,
    Int.cast_add,Int.cast_one,Finset.sum_range_succ]
  constructor <;> linarith

theorem roundedRationalSumRun_sound_on (f : ℕ → ℝ) (lo hi : ℕ → ℚ)
    (n k : ℕ) (B : ℤ×ℤ) (hB : RationalSumBracket f n B)
    (hb : ∀ i<k,(lo (n+i):ℝ)≤f (n+i) ∧ f (n+i)≤(hi (n+i):ℝ)) :
    RationalSumBracket f (n+k) (roundedRationalSumRun lo hi n k B) := by
  induction k generalizing n B with
  | zero => simpa [roundedRationalSumRun] using hB
  | succ k ih =>
    have h0 : (lo n:ℝ)≤f n ∧ f n≤(hi n:ℝ) := by simpa using hb 0 (by omega)
    have hb' : ∀ i<k,(lo (n+1+i):ℝ)≤f (n+1+i) ∧ f (n+1+i)≤(hi (n+1+i):ℝ) := by
      intro i hi
      simpa [Nat.add_assoc,Nat.add_comm 1 i] using hb (i+1) (by omega)
    have h := ih (n+1) (roundedRationalSumStep lo hi n B)
      (roundedRationalSumStep_sound_at f lo hi n B h0 hB) hb'
    simpa only [roundedRationalSumRun,Nat.add_assoc,Nat.add_comm 1 k] using h

theorem G2_of_rationalSumBracket {N : ℕ} {B : ℤ×ℤ}
    (h : RationalSumBracket gContourArithmetic N B) :
    (B.1:ℝ)/1000000000000≤G2 (N:ℝ) ∧ G2 (N:ℝ)≤(B.2:ℝ)/1000000000000 := by
  rw [G2_nat_eq_sum]
  exact rationalSumBracket_divide _ h

end
end TwinJacobsthal
