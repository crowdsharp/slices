import TwinJacobsthal.Stage1Table1SeventhJoin
import TwinJacobsthal.Pass164Applications

namespace TwinJacobsthal.Stage1

open Pass128 Goldbach.ArithmeticSupports
open private paired_bound_of_positive_count paired_and_twin_of_bound from TwinJacobsthal.Pass164Applications

noncomputable section

/-- A positive count on the strict sieve suffices for every prime
support contained in it. Extend its forbidden classes by empty sets. -/
theorem six_wheel_of_positive_strict_count {z : ℝ} {L : ℕ} (hL : 0 < L)
    {ps : List ℕ} (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ strictSievePrimes z)
    (hCount : ∀ B : ℕ → Finset ℕ, (∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p) →
      (∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) → 0 < strictIntervalCount z B L) :
    pairedJacobsthal (6*ps.prod) ≤ 6*L ∧ twinJacobsthal (6*ps.prod) ≤ 6*L := by
  classical
  have hBase : ∀ p ∈ ps, 5 ≤ p := fun p hp => ((mem_strictSievePrimes z p).mp (hs p hp)).2.1
  apply paired_and_twin_of_bound hps hBase
  apply paired_bound_of_positive_count hps hBase hL
  intro B hValid hCard
  let C (p : ℕ) := if p ∈ ps.toFinset then B p else ∅
  have hcValid : ∀ p ∈ strictSievePrimes z, ∀ r ∈ C p, r < p := by
    intro p _ r hr
    by_cases hp : p ∈ ps.toFinset
    · exact hValid p hp r (by simpa only [C,if_pos hp] using hr)
    · simp only [C,if_neg hp,Finset.not_mem_empty] at hr
  have hcCard : ∀ p ∈ strictSievePrimes z, (C p).card ≤ 2 := by
    intro p _
    by_cases hp : p ∈ ps.toFinset
    · simpa only [C,if_pos hp] using hCard p hp
    · simp only [C,if_neg hp,Finset.card_empty,Nat.zero_le]
  refine (hCount C hcValid hcCard).trans_le ?_
  unfold strictIntervalCount
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hRange,hAvoid⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨hRange, fun p hp => ?_⟩
  simpa only [C,if_pos hp] using hAvoid p (hs p (List.mem_toFinset.mp hp))

/-- All eight original coefficients transfer on the verified prefix.
The extra unit inside the floor ensures a strictly positive count. -/
theorem table1_prefix_six_wheel_floor
    (hPrefix : Table1CountPrefixCoverage seventhLogLower) (i : Fin 8)
    {z : ℝ} (hz : 19 ≤ z) (hHi : Real.log z < (seventhLogUpper : ℝ))
    {ps : List ℕ} (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ strictSievePrimes z) :
    let N := 6*(⌊((table1Target i).coefficient : ℝ) *
      sweepMeshLevel z (table1Target i).tick⌋₊+1)
    pairedJacobsthal (6*ps.prod) ≤ N ∧ twinJacobsthal (6*ps.prod) ≤ N := by
  let T : ℝ := ((table1Target i).coefficient : ℝ) * sweepMeshLevel z (table1Target i).tick
  let L : ℕ := ⌊T⌋₊+1
  have hLt : T < (L : ℝ) := by simpa only [L, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one T
  apply six_wheel_of_positive_strict_count (show 0 < L by omega) hps hs
  intro B hClasses hCard
  have h := table1_prefix_through_seventh_of_prefix hPrefix i hz hHi B L hLt.le hClasses hCard
  have hLog : 0 < Real.log z := Real.log_pos (by linarith)
  have hPos : 0 < (1/25 : ℝ)*((L : ℝ)-T)/(Real.log z)^2 :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr hLt)) (sq_pos_of_pos hLog)
  exact_mod_cast hPos.trans_le h

end
end TwinJacobsthal.Stage1
