import TwinJacobsthal.GPrimeLogRounding

open scoped BigOperators
namespace TwinJacobsthal

/-- Reusable directed integer rounding for rational lower and upper summands. -/
def roundedRationalSumStep (lo hi : ℕ → ℚ) (n : ℕ) (B : ℤ×ℤ) : ℤ×ℤ :=
  (B.1+⌊(1000000000000:ℚ)*lo n⌋,B.2+⌊(1000000000000:ℚ)*hi n⌋+1)

def roundedRationalSumRun (lo hi : ℕ → ℚ) (n : ℕ) : ℕ → ℤ×ℤ → ℤ×ℤ
  | 0,B => B
  | k+1,B => roundedRationalSumRun lo hi (n+1) k (roundedRationalSumStep lo hi n B)

noncomputable section

def RationalSumBracket (f : ℕ → ℝ) (n : ℕ) (B : ℤ×ℤ) : Prop :=
  (B.1:ℝ)≤1000000000000*(∑ i∈Finset.range n,f i) ∧
    1000000000000*(∑ i∈Finset.range n,f i)≤(B.2:ℝ)

theorem roundedRationalSumStep_sound (f : ℕ → ℝ) (lo hi : ℕ → ℚ)
    (hb : ∀ n,(lo n:ℝ)≤f n ∧ f n≤(hi n:ℝ))
    (n : ℕ) (B : ℤ×ℤ) (hB : RationalSumBracket f n B) :
    RationalSumBracket f (n+1) (roundedRationalSumStep lo hi n B) := by
  have hlo := (rat_floor_real_bounds ((1000000000000:ℚ)*lo n)).1
  have hhi := (rat_floor_real_bounds ((1000000000000:ℚ)*hi n)).2
  simp only [Rat.cast_mul,Rat.cast_ofNat,Int.cast_add,Int.cast_one] at hlo hhi
  have ht := hb n
  rcases hB with ⟨hBl,hBu⟩
  simp only [RationalSumBracket,roundedRationalSumStep,Prod.fst,Prod.snd,
    Int.cast_add,Int.cast_one,Finset.sum_range_succ]
  constructor <;> linarith

theorem roundedRationalSumRun_sound (f : ℕ → ℝ) (lo hi : ℕ → ℚ)
    (hb : ∀ n,(lo n:ℝ)≤f n ∧ f n≤(hi n:ℝ))
    (n k : ℕ) (B : ℤ×ℤ) (hB : RationalSumBracket f n B) :
    RationalSumBracket f (n+k) (roundedRationalSumRun lo hi n k B) := by
  induction k generalizing n B with
  | zero => simpa [roundedRationalSumRun] using hB
  | succ k ih =>
    have h := ih (n+1) (roundedRationalSumStep lo hi n B)
      (roundedRationalSumStep_sound f lo hi hb n B hB)
    simpa only [roundedRationalSumRun,Nat.add_assoc,Nat.add_comm 1 k] using h

theorem rationalSumBracket_zero (f : ℕ → ℝ) : RationalSumBracket f 0 (0,0) := by
  simp [RationalSumBracket]

theorem rationalSumBracket_step (f : ℕ → ℝ) (lo hi : ℕ → ℚ)
    (hb : ∀ n,(lo n:ℝ)≤f n ∧ f n≤(hi n:ℝ)) {n k : ℕ} {B C : ℤ×ℤ}
    (hB : RationalSumBracket f n B) (hc : roundedRationalSumRun lo hi n k B=C) :
    RationalSumBracket f (n+k) C := by
  rw [← hc]
  exact roundedRationalSumRun_sound f lo hi hb n k B hB

theorem rationalSumBracket_divide (f : ℕ → ℝ) {n : ℕ} {B : ℤ×ℤ}
    (h : RationalSumBracket f n B) :
    (B.1:ℝ)/1000000000000≤∑ i∈Finset.range n,f i ∧
      (∑ i∈Finset.range n,f i)≤(B.2:ℝ)/1000000000000 := by
  rcases h with ⟨h1,h2⟩
  constructor <;> linarith

end
end TwinJacobsthal
