import BrunTitchmarsh.BridgeRungCertificates
import Mathlib.Data.List.Range

/-! Computable prime lists. A supplied trial bound B avoids evaluating a
well-founded square-root algorithm in every kernel reduction. Its sufficiency
is proved from W < (B+1)^2, including the small primes at or below B. -/
namespace BrunTitchmarsh

def primeTrialTest (B n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (B + 1)).all (fun d => decide (d < 2 ∨ n ≤ d ∨ ¬d ∣ n))

theorem primeTrialTest_iff {B n : ℕ} (hB : n < (B + 1)^2) :
    primeTrialTest B n = true ↔ n.Prime := by
  have hs : n.sqrt ≤ B := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hB)
  simp only [primeTrialTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hn, hd⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn, fun d hd2 hdN => ?_⟩
    have hdlt : d < n := hdN.trans_lt (Nat.sqrt_lt_self hn)
    rcases hd d (hdN.trans hs) with h | h | h
    · omega
    · omega
    · exact h
  · intro hn
    refine ⟨hn.two_le, fun d _ => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl (by omega)
    by_cases hdn : n ≤ d
    · exact Or.inr (Or.inl hdn)
    exact Or.inr (Or.inr (Nat.prime_def_lt'.mp hn |>.2 d (by omega) (by omega)))

def wheelPrimesThrough (B M W : ℕ) : List ℕ :=
  (List.range (W + 1)).filter (fun p => primeTrialTest B p && decide (p.Coprime M))

def wheelPrimeSegment (B M a len : ℕ) : List ℕ :=
  (List.range' a len).filter (fun p => primeTrialTest B p && decide (p.Coprime M))

theorem wheelPrimeSegment_append (B M a m n : ℕ) :
    wheelPrimeSegment B M a (m + n) =
      wheelPrimeSegment B M a m ++ wheelPrimeSegment B M (a + m) n := by
  unfold wheelPrimeSegment
  rw [← List.range'_append_1 (s := a) (m := m) (n := n), List.filter_append]

theorem wheelPrimesThrough_eq_segment (B M W : ℕ) :
    wheelPrimesThrough B M W = wheelPrimeSegment B M 0 (W + 1) := by
  simp [wheelPrimesThrough, wheelPrimeSegment, List.range_eq_range']

theorem wheelPrimesThrough_covers {B W : ℕ} (M : ℕ) (hB : W < (B + 1)^2) :
    PrimeListCovers M W (wheelPrimesThrough B M W) := by
  intro p
  simp only [wheelPrimesThrough, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hpW, hp, hcop⟩
    exact ⟨(primeTrialTest_iff (hpW.trans_lt hB)).mp hp, hpW, hcop⟩
  · rintro ⟨hp, hpW, hcop⟩
    exact ⟨hpW, (primeTrialTest_iff (hpW.trans_lt hB)).mpr hp, hcop⟩

theorem wheelPrimesThrough_sorted (B M W : ℕ) :
    (wheelPrimesThrough B M W).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  exact List.pairwise_lt_range

theorem PrimeListCovers.filter_coprime {W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 W ps) (M : ℕ) :
    PrimeListCovers M W (ps.filter (fun p => decide (p.Coprime M))) := by
  intro p
  simp only [List.mem_filter, decide_eq_true_eq, hc p, Nat.coprime_one_right,
    and_true, and_assoc]
  simp

theorem primeCounting_eq_length_of_covers {W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 W ps) (hn : ps.Nodup) : Nat.primeCounting W = ps.length := by
  have hs : ps.toFinset = (Finset.range (W + 1)).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, hc p, Finset.mem_filter, Finset.mem_range]
    simp [Nat.lt_succ_iff, and_comm]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, ← hs]
  exact List.toFinset_card_of_nodup hn

theorem primeCounting_eq_trial_length {B W : ℕ} (hB : W < (B + 1)^2) :
    Nat.primeCounting W = (wheelPrimesThrough B 1 W).length := by
  have hs : (wheelPrimesThrough B 1 W).toFinset = (Finset.range (W + 1)).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, wheelPrimesThrough_covers 1 hB p,
      Finset.mem_filter, Finset.mem_range]
    simp [Nat.lt_succ_iff, and_comm]
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, ← hs]
  exact List.toFinset_card_of_nodup ((wheelPrimesThrough_sorted B 1 W).imp Nat.ne_of_lt)

end BrunTitchmarsh
