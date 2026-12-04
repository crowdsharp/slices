import Pass52CutoffCoefficient

namespace TwinBrunSieve.Certificate69
open scoped BigOperators

/-- Finite rational evaluation of the five-rough sieve weight. -/
def weight (q : ℕ) : ℚ :=
  if q.Coprime 6 ∧ q.primeFactorsList.Nodup then
    ∏ p ∈ q.primeFactorsList.toFinset, (2 / ((p : ℚ) - 2))
  else 0

theorem weight_eq {q : ℕ} (hq : q ≠ 0) : weight q = fiveRoughSieve q := by
  rw [Certificate52.fiveRoughSieve_of_factor_list hq (Nat.prod_primeFactorsList hq)
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)]
  simp only [weight, and_comm]

/-- Upper cost per unit of sqrt(x), at the least permitted sqrt(x). -/
def normalizedCost (q : ℕ) : ℚ :=
  1021813/15000000 + (8988/10000) * (8000000 * q / (4000 - q)) / 2000000000

def credit (q : ℕ) : ℕ := ⌊10000000 * weight q / normalizedCost q⌋₊

/-- A plain natural-number recursion for kernel reduction of consecutive sums. -/
def blockSum (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => blockSum f lo n + f (lo+n)

theorem blockSum_eq (f : ℕ → ℕ) (lo n : ℕ) :
    blockSum f lo n = ∑ q ∈ Finset.Ico lo (lo+n), f q := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    change blockSum f lo n + f (lo+n) = ∑ q ∈ Finset.Ico lo ((lo+n)+1), f q
    rw [Finset.sum_Ico_succ_top (Nat.le_add_right lo n), ih]

def twinIndicator (n : ℕ) : ℕ := if n.Prime ∧ (n+2).Prime then 1 else 0

end TwinBrunSieve.Certificate69
