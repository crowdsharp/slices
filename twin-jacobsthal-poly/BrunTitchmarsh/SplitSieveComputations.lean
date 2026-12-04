import BrunTitchmarsh.FastSieveComputations

namespace BrunTitchmarsh

/-- Totals for nonempty squarefree selections; the empty selection is excluded. -/
def nonemptySieveTotals (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => (0, 0)
  | p :: qs => if W < p then (0, 0) else
      if W < p*p then primeTailTotals S W (p::qs) phi psi else
      nonemptySieveTotals S W qs phi psi +
        fastSieveTotals S (W/p) qs (phi*(p-1)) (psi*(p+1))

/-- Composite terms, grouped by their least prime. -/
def compositeSieveTotals (S W : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => (0, 0)
  | p :: qs => if W < p*p then (0, 0) else
      compositeSieveTotals S W qs phi psi +
        nonemptySieveTotals S (W/p) qs (phi*(p-1)) (psi*(p+1))

/-- A bounded number of least-prime branches, for small kernel certificates. -/
def compositeSieveChunk (S W n : ℕ) (ps : List ℕ) (phi psi : ℕ) : ℕ × ℕ :=
  match n, ps with
  | 0, _ => (0,0)
  | _, [] => (0,0)
  | n+1, p :: qs => if W < p*p then (0,0) else
      compositeSieveChunk S W n qs phi psi +
        nonemptySieveTotals S (W/p) qs (phi*(p-1)) (psi*(p+1))

end BrunTitchmarsh
