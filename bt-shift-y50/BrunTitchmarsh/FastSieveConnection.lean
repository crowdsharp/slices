import BrunTitchmarsh.FastSieveComputations
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

namespace BrunTitchmarsh

theorem integerSieveTotals_of_all_gt {S W phi psi : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, W < p) :
    integerSieveTotals S W ps phi psi =
      if 1 ≤ W then (S/phi,(S*psi+phi-1)/phi) else (0,0) := by
  cases ps with
  | nil => simp [integerSieveTotals]
  | cons p qs => simp [integerSieveTotals,h p (by simp)]

theorem integerSieveTotals_prime_tail {S W phi psi : ℕ} {ps : List ℕ}
    (hs : ps.Pairwise (· < ·)) (hW : 1 ≤ W)
    (hl : ∀ p ∈ ps, W < p*p) :
    integerSieveTotals S W ps phi psi =
      (S/phi,(S*psi+phi-1)/phi) + primeTailTotals S W ps phi psi := by
  induction ps with
  | nil => simp [integerSieveTotals,primeTailTotals,hW]
  | cons p qs ih =>
    have htail := hs.tail
    by_cases hp : W < p
    · simp [integerSieveTotals,primeTailTotals,hp,hW]
    · have hpW : p ≤ W := by omega
      have hpp := hl p (by simp)
      have hpos : 0 < p := by nlinarith
      have hdiv : W/p < p := (Nat.div_lt_iff_lt_mul hpos).mpr hpp
      have hdiv1 : 1 ≤ W/p := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hpW)
      have hgt : ∀ q ∈ qs, W/p < q := by
        intro q hq
        exact hdiv.trans ((List.pairwise_cons.mp hs).1 q hq)
      rw [integerSieveTotals,if_neg hp]
      rw [ih htail (fun q hq => hl q (by simp [hq]))]
      rw [integerSieveTotals_of_all_gt hgt]
      simp only [hdiv1,ite_true,one_mul,mul_one]
      simp only [primeTailTotals,hp,ite_false]
      ac_rfl

theorem fastSieveTotals_eq_integer {S W phi psi : ℕ} {ps : List ℕ}
    (hs : ps.Pairwise (· < ·)) :
    fastSieveTotals S W ps phi psi = integerSieveTotals S W ps phi psi := by
  induction ps generalizing W phi psi with
  | nil => simp [fastSieveTotals,integerSieveTotals]
  | cons p qs ih =>
    by_cases hp : W < p
    · simp [fastSieveTotals,integerSieveTotals,hp]
    · by_cases hpp : W < p*p
      · have hpos : 0 < p := by nlinarith
        have hW : 1 ≤ W := by omega
        have hall : ∀ q ∈ p::qs, W < q*q := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hpp
          · have hlt := (List.pairwise_cons.mp hs).1 q hq
            nlinarith
        rw [fastSieveTotals,if_neg hp,if_pos hpp]
        exact (integerSieveTotals_prime_tail hs hW hall).symm
      · simp only [fastSieveTotals,integerSieveTotals,hp,hpp,ite_false]
        rw [ih hs.tail,ih hs.tail]

theorem sorted_filter_le_eq_takeWhile {ps : List ℕ} (hs : ps.Pairwise (· < ·)) (W : ℕ) :
    ps.filter (fun p => decide (p ≤ W)) = ps.takeWhile (fun p => decide (p ≤ W)) := by
  induction ps with
  | nil => rfl
  | cons p qs ih =>
    by_cases hp : p ≤ W
    · simp [hp,ih hs.tail]
    · have hq : qs.filter (fun q => decide (q ≤ W)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hmem
        have hlt := (List.pairwise_cons.mp hs).1 q hmem
        simpa using (show ¬ q ≤ W by omega)
      simp [hp,hq]

end BrunTitchmarsh
