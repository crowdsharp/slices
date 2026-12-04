import Goldbach.Counterexamples
import Goldbach.FixedPoint
import Mathlib.Tactic.IntervalCases

/-! Repaired exact small-cutoff facts. Historical counterexamples remain true
of the OLD decimal envelope; these are the positive replacement facts. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
noncomputable section
namespace Goldbach
namespace RepairedJ

theorem jFinite_coprime_filter (N : ℕ) : PaperAudit.jFinite N =
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d.Coprime 6),
      if Squarefree d then ∏ p ∈ d.primeFactors, (2 : ℚ) / ((p : ℚ)-2) else 0 := by
  unfold PaperAudit.jFinite
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hs : Squarefree d <;> by_cases hc : d.Coprime 6 <;>
    simp only [hs, hc, and_self, and_true, and_false, true_and, false_and,
      if_true, if_false, ite_self]

theorem jFinite_13 : PaperAudit.jFinite 13 = 1223/495 := by
  have hI : (Finset.Icc 1 13).filter (fun d => d.Coprime 6) = {1,5,7,11,13} := by decide
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  rw [jFinite_coprime_filter, hI]
  norm_num [h5.primeFactors, h5.squarefree, h7.primeFactors, h7.squarefree, h11.primeFactors, h11.squarefree, h13.primeFactors, h13.squarefree]

theorem jFinite_25 : PaperAudit.jFinite 25 = 165931/58905 := by
  have hI : (Finset.Icc 1 25).filter (fun d => d.Coprime 6) = {1,5,7,11,13,17,19,23,25} := by decide
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have h25 : ¬ Squarefree (25 : ℕ) := by
    intro h
    have hh := Nat.squarefree_iff_prime_squarefree.mp h 5 h5
    norm_num at hh
  rw [jFinite_coprime_filter, hI]
  norm_num [h5.primeFactors, h5.squarefree, h7.primeFactors, h7.squarefree, h11.primeFactors, h11.squarefree, h13.primeFactors, h13.squarefree, h17.primeFactors, h17.squarefree, h19.primeFactors, h19.squarefree, h23.primeFactors, h23.squarefree, h25]

theorem jFinite_33 : PaperAudit.jFinite 33 = 15169037/5124735 := by
  have hI : (Finset.Icc 1 33).filter (fun d => d.Coprime 6) = {1,5,7,11,13,17,19,23,25,29,31} := by decide
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have h29 : Nat.Prime 29 := by norm_num
  have h31 : Nat.Prime 31 := by norm_num
  have h25 : ¬ Squarefree (25 : ℕ) := by
    intro h
    have hh := Nat.squarefree_iff_prime_squarefree.mp h 5 h5
    norm_num at hh
  rw [jFinite_coprime_filter, hI]
  norm_num [h5.primeFactors, h5.squarefree, h7.primeFactors, h7.squarefree, h11.primeFactors, h11.squarefree, h13.primeFactors, h13.squarefree, h17.primeFactors, h17.squarefree, h19.primeFactors, h19.squarefree, h23.primeFactors, h23.squarefree, h29.primeFactors, h29.squarefree, h31.primeFactors, h31.squarefree, h25]

theorem jFinite_34 : PaperAudit.jFinite 34 = 15169037/5124735 := by
  have hI : (Finset.Icc 1 34).filter (fun d => d.Coprime 6) = {1,5,7,11,13,17,19,23,25,29,31} := by decide
  have h5 : Nat.Prime 5 := by norm_num
  have h7 : Nat.Prime 7 := by norm_num
  have h11 : Nat.Prime 11 := by norm_num
  have h13 : Nat.Prime 13 := by norm_num
  have h17 : Nat.Prime 17 := by norm_num
  have h19 : Nat.Prime 19 := by norm_num
  have h23 : Nat.Prime 23 := by norm_num
  have h29 : Nat.Prime 29 := by norm_num
  have h31 : Nat.Prime 31 := by norm_num
  have h25 : ¬ Squarefree (25 : ℕ) := by
    intro h
    have hh := Nat.squarefree_iff_prime_squarefree.mp h 5 h5
    norm_num at hh
  rw [jFinite_coprime_filter, hI]
  norm_num [h5.primeFactors, h5.squarefree, h7.primeFactors, h7.squarefree, h11.primeFactors, h11.squarefree, h13.primeFactors, h13.squarefree, h17.primeFactors, h17.squarefree, h19.primeFactors, h19.squarefree, h23.primeFactors, h23.squarefree, h29.primeFactors, h29.squarefree, h31.primeFactors, h31.squarefree, h25]

theorem interval_at_7 : FixedPoint.Contains (10^15)
    ⟨2066666666666666, 2066666666666667⟩ (PaperAudit.jFinite 7 : ℝ) := by
  rw [PaperAudit.jFinite_seven]
  norm_num [FixedPoint.Contains]

theorem interval_at_13 : FixedPoint.Contains (10^15)
    ⟨2470707070707070, 2470707070707071⟩ (PaperAudit.jFinite 13 : ℝ) := by
  rw [jFinite_13]
  norm_num [FixedPoint.Contains]

theorem interval_at_33 : FixedPoint.Contains (10^15)
    ⟨2959965149417482, 2959965149417483⟩ (PaperAudit.jFinite 33 : ℝ) := by
  rw [jFinite_33]
  norm_num [FixedPoint.Contains]

theorem interval_at_34 : FixedPoint.Contains (10^15)
    ⟨2959965149417482, 2959965149417483⟩ (PaperAudit.jFinite 34 : ℝ) := by
  rw [jFinite_34]
  norm_num [FixedPoint.Contains]

/-- The symbolic coefficient restores the exact cancellation. This theorem
is algebraic and does not assert the analytic asymptotic expansion. -/
theorem leading_constant_eight {C : ℝ} (hC : C ≠ 0) :
    (1/6 : ℝ) / (2*C*((1/4)*(1/(24*C)))) = 8 := by
  field_simp
  ring

theorem jFinite_tiny {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4) : PaperAudit.jFinite n = 1 := by
  interval_cases n <;> norm_num [PaperAudit.jFinite, Nat.Coprime, Finset.sum_Icc_succ_top]

theorem jFinite_five : PaperAudit.jFinite 5 = 5/3 := by
  have hI : (Finset.Icc 1 5).filter (fun d => d.Coprime 6) = {1,5} := by decide
  have h5 : Nat.Prime 5 := by norm_num
  rw [jFinite_coprime_filter, hI]
  norm_num [h5.primeFactors, h5.squarefree]

/-- The printed unrestricted inner J0 sum at z=5 and W=25 (no two
removed primes can have product at most 25). -/
def printedIE25 : ℚ := PaperAudit.jFinite 25 -
  ∑ p ∈ ({5,7,11,13,17,19,23} : Finset ℕ),
    (2 : ℚ)/((p : ℚ)-2) * PaperAudit.jFinite (25/p)

theorem printedIE25_value : printedIE25 = 5/9 := by
  have h1 : PaperAudit.jFinite 1 = 1 := jFinite_tiny (by omega) (by omega)
  have h2 : PaperAudit.jFinite 2 = 1 := jFinite_tiny (by omega) (by omega)
  have h3 : PaperAudit.jFinite 3 = 1 := jFinite_tiny (by omega) (by omega)
  norm_num [printedIE25, jFinite_25, jFinite_five, h1, h2, h3]

theorem printedIE25_ne_one : printedIE25 ≠ 1 := by
  rw [printedIE25_value]
  norm_num

end RepairedJ
end Goldbach
