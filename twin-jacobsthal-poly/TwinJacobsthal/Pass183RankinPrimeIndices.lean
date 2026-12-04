import TwinJacobsthal.Pass183RankinEulerConstants
import TwinJacobsthal.Pass183RankinRaySmooth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial

namespace TwinJacobsthal.Pass183
open scoped BigOperators
open Pass180 Pass181 Pass182

/-- One-based indexing agrees with the manuscript. -/
noncomputable def rankinNthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n-1)

noncomputable def rankinReserve (n : ℕ) : Finset ℕ :=
  (rankinNthPrime n+1).primesBelow \ (rankinNthPrime (n/2)+1).primesBelow

theorem rankin_nth_prime_count {n : ℕ} (hn : 0 < n) :
    ((rankinNthPrime n+1).primesBelow).card = n := by
  unfold rankinNthPrime
  rw [Nat.primesBelow_succ,if_pos (Nat.prime_nth_prime _),
    Finset.card_insert_of_not_mem (Nat.not_mem_primesBelow _),Nat.primesBelow_card_eq_primeCounting',
    Nat.primeCounting'_nth_eq]
  omega

theorem rankin_reserve_count (n : ℕ) (hn : 2 ≤ n) : (rankinReserve n).card = (n+1)/2 := by
  have hsub : (rankinNthPrime (n/2)+1).primesBelow ⊆ (rankinNthPrime n+1).primesBelow := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesBelow.mp hp
    have hmono : rankinNthPrime (n/2) ≤ rankinNthPrime n :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
    exact Nat.mem_primesBelow.mpr ⟨h₁.trans_le (Nat.add_le_add_right hmono 1),h₂⟩
  rw [rankinReserve, Finset.card_sdiff hsub, rankin_nth_prime_count (by omega),
    rankin_nth_prime_count (by omega : 0 < n/2)]
  omega

theorem rankin_reserve_prime {n p : ℕ} (hp : p ∈ rankinReserve n) :
    p.Prime ∧ rankinNthPrime (n/2) < p := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hp
  have hpr := Nat.prime_of_mem_primesBelow h₁
  exact ⟨hpr,lt_of_not_ge fun h => h₂ (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h,hpr⟩)⟩

theorem rankin_prime_split_primorial {n : ℕ} :
    (∏ p ∈ (rankinNthPrime (n/2)+1).primesBelow ∪ rankinReserve n,p) = primorial (rankinNthPrime n) := by
  let S := (rankinNthPrime (n/2)+1).primesBelow
  let P := (rankinNthPrime n+1).primesBelow
  have hsub : S ⊆ P := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesBelow.mp hp
    have hmono : rankinNthPrime (n/2) ≤ rankinNthPrime n :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
    exact Nat.mem_primesBelow.mpr ⟨h₁.trans_le (Nat.add_le_add_right hmono 1),h₂⟩
  change (∏ p ∈ S ∪ (P \ S), p) = _
  rw [Finset.union_comm,Finset.sdiff_union_of_subset hsub]
  rfl

/-- For the first n primes, the remaining gate is the numerical smooth plus
Selberg envelope times the small-prime density. -/
theorem rankin_jacobsthal_at_prime_index {n N : ℕ} (hn : 2 ≤ n)
    (hN : 3 ≤ N) (hNx : N ≤ rankinNthPrime (n/2))
    {ξ sm : ℝ}
    (hξ : 1 < ξ) (hξx : ξ ≤ (rankinNthPrime (n/2):ℝ))
    (hx : 16 ≤ Real.log (rankinNthPrime (n/2):ℝ))
    (hW : 0 < (Pass179.rankinLength (rankinNthPrime (n/2))+2)/(rankinNthPrime (n/2)+1))
    (hsm : ((smoothTwinMembers (Pass179.rankinLength (rankinNthPrime (n/2))) (N+1)).card:ℝ) ≤ sm)
    (hgate : (sm+rankinCofactorEnvelope (Pass179.rankinLength (rankinNthPrime (n/2)))
      ((Pass179.rankinLength (rankinNthPrime (n/2))+2)/(rankinNthPrime (n/2)+1)) ξ
      (12845/10000) (17877/10000))*(sieveVInclusive (N:ℝ)/6) < (((n+1)/2:ℕ):ℝ)+1) :
    Pass179.rankinLength (rankinNthPrime (n/2)) < twinJacobsthal (primorial (rankinNthPrime n)) := by
  rw [← rankin_prime_split_primorial]
  apply rankin_jacobsthal_of_cofactor_envelope hN hNx hx (rankinReserve n)
    (fun _ hp => rankin_reserve_prime hp) hξ hξx hW (rankin_euler_constants _).1 (rankin_euler_constants _).2 hsm
  simpa only [rankin_reserve_count n hn] using hgate

/-- At a half-index prime with logarithm at least 600, the prime split,
smoothness cutoff, and all count transfers are automatic. -/
theorem rankin_jacobsthal_ray_of_gate {n : ℕ} (hn : 2 ≤ n)
    (hx : 600 ≤ Real.log (rankinNthPrime (n/2):ℝ))
    (hgate :
      let x := rankinNthPrime (n/2)
      let N := rankinSmoothCutoff x
      let ξ := (x:ℝ)^(1/3:ℝ)
      (Pass179.rankinSmoothTerm x+rankinCofactorEnvelope (Pass179.rankinLength x)
        ((Pass179.rankinLength x+2)/(x+1)) ξ (12845/10000) (17877/10000))*
        (sieveVInclusive (N:ℝ)/6) < (((n+1)/2:ℕ):ℝ)+1) :
    Pass179.rankinLength (rankinNthPrime (n/2)) < twinJacobsthal (primorial (rankinNthPrime n)) := by
  let x := rankinNthPrime (n/2)
  let N := rankinSmoothCutoff x
  let ξ := (x:ℝ)^(1/3:ℝ)
  have hx₁ : (1:ℝ) < x := by
    apply lt_of_not_ge
    intro h
    have hh := Real.log_nonpos (Nat.cast_nonneg (α:=ℝ) x) h
    change 600 ≤ Real.log (x:ℝ) at hx
    linarith only [hh,hx]
  have hξ : 1 < ξ := Real.one_lt_rpow hx₁ (by norm_num)
  have hξx : ξ ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx₁.le (by norm_num : (1/3:ℝ) ≤ 1)
  obtain ⟨hN,hNx,_⟩ := rankin_ray_smooth_cutoff hx
  have hN₁ : 3 ≤ N := (by decide : 3 ≤ 4000000).trans hN
  exact rankin_jacobsthal_at_prime_index hn hN₁ hNx hξ hξx
    (by linarith only [hx]) (rankin_ray_cofactor_width hx) (rankin_ray_smooth_count hx) hgate

end TwinJacobsthal.Pass183
