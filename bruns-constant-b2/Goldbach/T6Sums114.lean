import TwinJacobsthal.T6ErrorCell

namespace Goldbach.CubicJ0Tail
open TwinJacobsthal

def divisorTerm (n : ℕ) : ℚ := if n.Coprime 6 then (n.divisors.card : ℚ)/n else 0

def divisorBlock (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => divisorBlock n k + divisorTerm (n+k)

theorem sum_block (n k : ℕ) : t6RationalSum (n+k) = t6RationalSum n + divisorBlock n k := by
  induction k with
  | zero => simp [divisorBlock]
  | succ k ih =>
    rw [Nat.add_succ, show t6RationalSum (n+k+1) = t6RationalSum (n+k) + divisorTerm (n+k) by
      simp only [t6RationalSum, divisorTerm, Finset.sum_range_succ]]
    rw [ih,divisorBlock,add_assoc]

theorem certify_sum {n k : ℕ} {start inc stop : ℚ}
    (h1 : t6RationalSum n = start) (h2 : divisorBlock n k = inc) (h3 : start+inc=stop) :
    t6RationalSum (n+k) = stop := by rw [sum_block,h1,h2,h3]

end Goldbach.CubicJ0Tail
