import BrunTitchmarsh.FoldedEnumeration
import BrunTitchmarsh.CanonicalPrimeLists

/-! Transfer a directly accumulated pair of integer totals to the
all-origin prime-counting bound. The evaluator has no extra hypotheses. -/
namespace BrunTitchmarsh

theorem primeCounting_from_folded_certificate {W J U K : ℕ} {ps : List ℕ} {x y : ℝ}
    (hc : PrimeListCovers 210 W ps) (hsort : ps.Pairwise (· < ·))
    (hW : 7 ≤ W) (hJ : 0 < J)
    (ht : foldedSieveTotals 1000000000000 W ps 1 1 = (J, U))
    (hK : Nat.primeCounting W ≤ K) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope J * y + rungError J U K := by
  have he := (foldedSieveTotals_eq_enumeration hc.prime hsort 1000000000000 W).symm.trans ht
  have hj := congrArg Prod.fst he
  have hu := congrArg Prod.snd he
  exact primeCounting_from_rung_certificate hc hsort hW hJ
    (le_of_eq hj.symm) (le_of_eq hu) hK hy

end BrunTitchmarsh
