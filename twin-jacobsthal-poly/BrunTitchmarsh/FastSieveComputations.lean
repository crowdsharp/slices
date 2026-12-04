import BrunTitchmarsh.SparsePrimeComputations

/-! Pure integer computations with a shortcut when only prime singletons remain. -/
namespace BrunTitchmarsh

def primeTailTotals (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => (0,0)
  | p :: qs => if W < p then (0,0) else
      (S / (phi*(p-1)), (S*(psi*(p+1))+phi*(p-1)-1)/(phi*(p-1))) +
        primeTailTotals S W qs phi psi

def fastSieveTotals (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => if 1 ≤ W then (S/phi,(S*psi+phi-1)/phi) else (0,0)
  | p :: qs => if W < p then
      (if 1 ≤ W then (S/phi,(S*psi+phi-1)/phi) else (0,0)) else
      if W < p*p then
        (S/phi,(S*psi+phi-1)/phi) + primeTailTotals S W (p::qs) phi psi
      else fastSieveTotals S W qs phi psi +
        fastSieveTotals S (W/p) qs (phi*(p-1)) (psi*(p+1))

end BrunTitchmarsh
