import Goldbach.RankinComputedConstant

/-! A bounded trial-division checker, proved equivalent to the mathematical
prime predicate on the strict 20,000 cutoff. Its evaluation is kernel checked. -/
namespace Goldbach
namespace PrimeTable

def trialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem trialDivisors_complete : ∀ d : Fin 142, d.val ∈ trialDivisors ↔ d.val.Prime := by
  decide

theorem trialDivisors_bounds : ∀ d ∈ trialDivisors, 2 ≤ d ∧ d < 142 := by decide

def primeFlag (n : ℕ) : Bool :=
  decide (5 ≤ n) && trialDivisors.all (fun d => decide (d = n ∨ n % d ≠ 0))

theorem primeFlag_iff {n : ℕ} (hn : n < 20000) :
    primeFlag n = true ↔ 5 ≤ n ∧ n.Prime := by
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h5, h⟩
    refine ⟨h5, ?_⟩
    by_contra hnot
    have hpos : 0 < n := by omega
    have hsq := Nat.minFac_sq_le_self hpos hnot
    have hmin := Nat.minFac_prime (show n ≠ 1 by omega)
    have hlo := hmin.two_le
    have hbound : n.minFac < 142 := by nlinarith
    have hdvd := Nat.minFac_dvd n
    have hm := h n.minFac ((trialDivisors_complete ⟨n.minFac,hbound⟩).mpr hmin)
    rcases hm with hm | hm
    · nlinarith
    · exact hm (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h5, hp⟩
    refine ⟨h5, ?_⟩
    intro d hd
    by_cases heq : d = n
    · exact Or.inl heq
    refine Or.inr ?_
    intro hm
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hm
    have hd2 : 2 ≤ d := (trialDivisors_bounds d hd).1
    rcases (Nat.prime_def.mp hp).2 d hdvd with h1 | hn
    · omega
    · exact heq hn

def checkedBlock (b : ℕ) : List ℕ :=
  (List.range' (100*b) 100).filter primeFlag

theorem mem_checkedBlock {n b : ℕ} (hb : b < 200) :
    n ∈ checkedBlock b ↔ 100*b ≤ n ∧ n < 100*(b+1) ∧ 5 ≤ n ∧ n.Prime := by
  simp only [checkedBlock, List.mem_filter, List.mem_range'_1]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    have hn : n < 20000 := by omega
    exact ⟨hlo, by omega, (primeFlag_iff hn).mp hp⟩
  · rintro ⟨hlo,hhi,h5,hp⟩
    have hn : n < 20000 := by omega
    exact ⟨⟨hlo,by omega⟩,(primeFlag_iff hn).mpr ⟨h5,hp⟩⟩

end PrimeTable
end Goldbach
