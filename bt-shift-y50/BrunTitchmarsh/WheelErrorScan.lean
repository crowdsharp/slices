import BrunTitchmarsh.RealDiscrepancy

/-! A linear recurrence checker for every scaled-error residue in a wheel. -/
namespace BrunTitchmarsh

def wheelErrorScan (Q : ℕ) (m lo hi : ℤ) : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | count + 1, n, e => decide (lo ≤ e ∧ e ≤ hi) &&
      wheelErrorScan Q m lo hi count (n + 1) (e + Q * unitIndicator Q (n + 1) - m)

theorem scaledError_succ (Q n : ℕ) :
    scaledError Q (n + 1) = scaledError Q n + Q * unitIndicator Q (n + 1) - mass Q := by
  unfold scaledError
  rw [prefix_succ]
  push_cast
  ring

theorem wheelErrorScan_sound {Q : ℕ} {m lo hi : ℤ} (hm : mass Q = m)
    {count n : ℕ} {e : ℤ} (he : scaledError Q n = e)
    (hc : wheelErrorScan Q m lo hi count n e = true) :
    ∀ i < count, lo ≤ scaledError Q (n + i) ∧ scaledError Q (n + i) ≤ hi := by
  induction count generalizing n e with
  | zero => intro i hi; omega
  | succ count ih =>
    simp only [wheelErrorScan, Bool.and_eq_true, decide_eq_true_eq] at hc
    intro i hi
    cases i with
    | zero => simpa only [Nat.add_zero, he] using hc.1
    | succ i =>
      have hn : scaledError Q (n + 1) = e + Q * unitIndicator Q (n + 1) - m := by
        rw [scaledError_succ, he, hm]
      have h := ih hn hc.2 i (by omega)
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i] using h

theorem wheelErrorScan_residues {Q : ℕ} {m lo hi : ℤ} (hm : mass Q = m)
    (hc : wheelErrorScan Q m lo hi Q 0 0 = true) :
    ∀ r : Fin Q, lo ≤ scaledError Q r ∧ scaledError Q r ≤ hi := by
  intro r
  have hz : scaledError Q 0 = 0 := by simp [scaledError, prefix_zero]
  simpa only [Nat.zero_add] using wheelErrorScan_sound hm hz hc r.val r.isLt

end BrunTitchmarsh
