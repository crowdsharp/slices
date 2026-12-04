import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.Range
import Mathlib.Algebra.Group.Prod

/-! Pure integer computations, separated from the analytic sieve imports. -/
namespace BrunTitchmarsh

def sparsePrimeTrial (ps : List ℕ) (n : ℕ) : Bool :=
  decide (2 ≤ n) && ps.all (fun p => decide (n ≤ p ∨ ¬p ∣ n))

def sparsePrimeSegment (ps : List ℕ) (M a len : ℕ) : List ℕ :=
  (List.range' a len).filter (fun p => sparsePrimeTrial ps p && decide (p.Coprime M))

def sparsePrimesThrough (ps : List ℕ) (M W : ℕ) : List ℕ :=
  (List.range (W+1)).filter (fun p => sparsePrimeTrial ps p && decide (p.Coprime M))

def integerSieveTotals (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => if 1 ≤ W then (S*1/phi, (S*psi+phi-1)/phi) else (0, 0)
  | p :: qs => if W < p then
      (if 1 ≤ W then (S*1/phi, (S*psi+phi-1)/phi) else (0, 0)) else
      integerSieveTotals S W qs phi psi +
        integerSieveTotals S (W/p) qs (phi*(p-1)) (psi*(p+1))

end BrunTitchmarsh
