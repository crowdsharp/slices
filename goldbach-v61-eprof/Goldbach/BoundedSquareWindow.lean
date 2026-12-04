import Goldbach.BoundedSixTails

/-! Cardinality bounds restricted to the actual unsieved square-prime interval. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def sixIntervalCount (z U : ℕ) : ℕ := if z ≤ U then U/6+1-z/6 else 0

theorem finite_six_interval_card (Q : Finset ℕ) (z U r : ℕ)
    (hQz : ∀ q ∈ Q, z ≤ q) (hQU : ∀ q ∈ Q, q ≤ U) (hres : ∀ q ∈ Q, q % 6 = r) :
    Q.card ≤ sixIntervalCount z U := by
  unfold sixIntervalCount
  split_ifs with hzU
  · have h := Finset.card_le_card_of_injOn (s := Q) (t := Finset.Icc (z/6) (U/6))
      (fun q => q/6) (fun q hq => by
        have := hQz q hq
        have := hQU q hq
        apply Finset.mem_Icc.mpr
        constructor <;> (dsimp only; omega))
      (by intro p hp q hq he; dsimp only at he; have := hres p hp; have := hres q hq; omega)
    simpa only [Nat.card_Icc] using h
  · have he : Q = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun q hq => by
      have := hQz q hq
      have := hQU q hq
      omega)
    simp [he]

def boundedWheelPrimeCount (z U : ℕ) : ℕ :=
  min (wheelPrimeCount U) (if z ≤ U then
    sixIntervalCount (sixCutoffOne z) (sixUpperOne U)+
      sixIntervalCount (sixCutoffFive z) (sixUpperFive U) else 0)

theorem finite_prime_card_le_bounded_wheel (Q : Finset ℕ) (z U : ℕ) (hz : 5 ≤ z)
    (hQ : ∀ q ∈ Q, q.Prime) (hQz : ∀ q ∈ Q, z ≤ q) (hQU : ∀ q ∈ Q, q ≤ U) :
    Q.card ≤ boundedWheelPrimeCount z U := by
  apply le_min (finite_prime_card_le_wheel Q U hQ (fun q hq => hz.trans (hQz q hq)) hQU)
  split_ifs with hzU
  · have h1 := finite_six_interval_card (Q.filter (fun q => q % 6 = 1))
      (sixCutoffOne z) (sixUpperOne U) 1
      (fun q hq => sixCutoffOne_le_of_mod (hQz q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2)
      (fun q hq => sixUpperOne_ge_of_mod (hQU q (Finset.mem_filter.mp hq).1) (Finset.mem_filter.mp hq).2)
      (fun _ hq => (Finset.mem_filter.mp hq).2)
    have hm (q : ℕ) (hq : q ∈ Q.filter (fun q => ¬q % 6 = 1)) : q % 6 = 5 :=
      (prime_mod_six_one_or_five (hQ q (Finset.mem_filter.mp hq).1)
        (hz.trans (hQz q (Finset.mem_filter.mp hq).1))).resolve_left (Finset.mem_filter.mp hq).2
    have h5 := finite_six_interval_card (Q.filter (fun q => ¬q % 6 = 1))
      (sixCutoffFive z) (sixUpperFive U) 5
      (fun q hq => sixCutoffFive_le_of_mod (hQz q (Finset.mem_filter.mp hq).1) (hm q hq))
      (fun q hq => sixUpperFive_ge_of_mod (hQU q (Finset.mem_filter.mp hq).1) (hm q hq)) hm
    have he := Finset.filter_card_add_filter_neg_card_eq_card (s := Q) (fun q => q % 6 = 1)
    omega
  · have he : Q = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun q hq => by
      have := hQz q hq
      have := hQU q hq
      omega)
    simp [he]

theorem boundedWheelPrimeCount_le_previous (z U : ℕ) :
    boundedWheelPrimeCount z U ≤ wheelPrimeCount U := min_le_left _ _

theorem boundedWheelPrimeCount_eq_zero {z U : ℕ} (hUz : U < z) :
    boundedWheelPrimeCount z U = 0 := by
  simp [boundedWheelPrimeCount, show ¬z ≤ U by omega]

theorem squarePrimeWindow_card_le_bounded {N z : ℕ} (hz : 5 ≤ z) (P : Finset ℕ)
    (hcover : PrimeCutoffCovered P z) :
    (squarePrimeWindow N P).card ≤ boundedWheelPrimeCount z (Nat.sqrt N) := by
  apply finite_prime_card_le_bounded_wheel _ z _ hz
  · intro q hq
    exact (mem_deletionPrimeWindow.mp (squarePrimeWindow_subset N P hq)).2.1
  · intro q hq
    exact deletionPrimeWindow_ge_cutoff hcover (squarePrimeWindow_subset N P hq)
  · intro q hq
    exact Nat.le_sqrt'.mpr (Finset.mem_filter.mp hq).2

theorem squarePrimeWindow_eq_empty_of_cutoff {N z : ℕ} (P : Finset ℕ)
    (hcover : PrimeCutoffCovered P z) (hUz : Nat.sqrt N < z) : squarePrimeWindow N P = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro q hq
  have hlo := deletionPrimeWindow_ge_cutoff hcover (squarePrimeWindow_subset N P hq)
  have hhi := Nat.le_sqrt'.mpr (Finset.mem_filter.mp hq).2
  omega

end SelbergCounting
end Goldbach
