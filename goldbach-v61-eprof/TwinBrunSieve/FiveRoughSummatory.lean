import TwinBrunSieve.FiveRoughPrimePowers
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Ring.Real

namespace TwinBrunSieve
open scoped BigOperators
open Finset

/-- Finite hyperbola rearrangement. All index sets are finite and positive. -/
theorem divisor_hyperbola_sum (F : ℕ → ℕ → ℚ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, ∑ a ∈ k.divisorsAntidiagonal, F a.1 a.2) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N/n), F n m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun a _ => ⟨a.2.1,a.2.2⟩)
  · intro a ha
    rcases Finset.mem_sigma.mp ha with ⟨hk,hab⟩
    have hk' := Finset.mem_Icc.mp hk
    have hab' := Nat.mem_divisorsAntidiagonal.mp hab
    have hn : 0 < a.2.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab)
    have hm : 0 < a.2.2 := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab)
    apply Finset.mem_sigma.mpr
    dsimp only
    constructor
    · apply Finset.mem_Icc.mpr
      constructor
      · omega
      · have hle := Nat.le_mul_of_pos_right a.2.1 hm
        omega
    · apply Finset.mem_Icc.mpr
      refine ⟨by omega, (Nat.le_div_iff_mul_le hn).mpr ?_⟩
      nlinarith [hab'.1]
  · rintro ⟨k,n,m⟩ ha ⟨l,r,s⟩ hb he
    have he1 : n=r := congrArg Sigma.fst he
    have he2 : m=s := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
    have ha' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
    have hb' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hb).2).1
    simp only at he1 he2 ha' hb'
    subst r
    subst s
    have hkl : k=l := by omega
    exact congrArg (fun t : ℕ => (⟨t,(n,m)⟩ : Σ _ : ℕ, ℕ × ℕ)) hkl
  · rintro ⟨n,m⟩ ha
    rcases Finset.mem_sigma.mp ha with ⟨hn,hm⟩
    dsimp only at hn hm
    rcases Finset.mem_Icc.mp hn with ⟨hn1,hnN⟩
    rcases Finset.mem_Icc.mp hm with ⟨hm1,hmN⟩
    refine ⟨⟨n*m,(n,m)⟩, ?_, rfl⟩
    apply Finset.mem_sigma.mpr
    have hmul : m*n ≤ N := (Nat.le_div_iff_mul_le (by omega : 0<n)).mp hmN
    constructor
    · apply Finset.mem_Icc.mpr
      constructor <;> nlinarith
    · apply Nat.mem_divisorsAntidiagonal.mpr
      exact ⟨rfl, Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))⟩
  · intro a ha
    rfl

/-- Summatory form of Dirichlet convolution at every natural cutoff. -/
theorem arithmetic_convolution_sum (f g : ArithmeticFunction ℚ) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (f*g) k) =
      ∑ n ∈ Finset.Icc 1 N, f n * (∑ m ∈ Finset.Icc 1 (N/n), g m) := by
  simp only [ArithmeticFunction.mul_apply]
  rw [divisor_hyperbola_sum (fun n m => f n * g m)]
  apply Finset.sum_congr rfl
  intro n hn
  exact (Finset.mul_sum _ _ _).symm

noncomputable def fiveRoughJ (u : ℝ) : ℚ :=
  ∑ q ∈ Finset.Icc 1 ⌊u⌋₊, fiveRoughSieve q

noncomputable def weightedDivisorSum (u : ℝ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 ⌊u⌋₊, (m.divisors.card : ℚ)/(m : ℚ)

theorem fiveRoughJ_explicit (u : ℝ) :
    fiveRoughJ u = ∑ q ∈ Finset.Icc 1 ⌊u⌋₊,
      if Squarefree q ∧ Nat.Coprime q 6 then
        ∏ p ∈ q.primeFactors, (2/((p : ℚ)-2)) else 0 := by
  simp only [fiveRoughJ,fiveRoughSieve_apply]

/-- The manuscript's exact five-rough convolution identity, including
positive real cutoffs below one. In fact the floor convention covers all u. -/
theorem fiveRoughJ_convolution (u : ℝ) :
    fiveRoughJ u = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
      fiveRoughKernel n * weightedDivisorSum (u/(n : ℝ)) := by
  unfold fiveRoughJ
  rw [← fiveRough_convolution, arithmetic_convolution_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [weightedDivisorSum, Nat.floor_div_natCast, divisorOverN_apply]

theorem weightedDivisorSum_eq_zero_below_one {u : ℝ} (hu : u < 1) :
    weightedDivisorSum u = 0 := by
  have hf : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr hu
  simp [weightedDivisorSum,hf]

theorem fiveRoughJ_eq_zero_below_one {u : ℝ} (hu : u < 1) :
    fiveRoughJ u = 0 := by
  have hf : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr hu
  simp [fiveRoughJ,hf]

theorem weightedDivisorSum_vanishes_after_cutoff {u : ℝ} {n : ℕ}
    (hu : 0 ≤ u) (hn : ⌊u⌋₊ < n) : weightedDivisorSum (u/(n : ℝ)) = 0 := by
  have hn0 : 0 < n := by omega
  apply weightedDivisorSum_eq_zero_below_one
  apply (div_lt_one (by exact_mod_cast hn0 : (0:ℝ)<n)).mpr
  exact (Nat.floor_lt hu).mp hn

/-- Real-valued version of the exact identity, ready for analytic estimates. -/
theorem fiveRoughJ_convolution_real (u : ℝ) :
    (fiveRoughJ u : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
      (fiveRoughKernel n : ℝ) * (weightedDivisorSum (u/(n : ℝ)) : ℝ) := by
  rw [fiveRoughJ_convolution]
  push_cast
  rfl


theorem fiveRough_convolution_term_zero {u : ℝ} (hu : 0 ≤ u) {n : ℕ}
    (hn : n ∉ Finset.Icc 1 ⌊u⌋₊) :
    (fiveRoughKernel n : ℝ) * (weightedDivisorSum (u/(n : ℝ)) : ℝ) = 0 := by
  by_cases hn0 : n=0
  · subst n; simp
  · have hn' : ⌊u⌋₊ < n := by simp only [Finset.mem_Icc] at hn; omega
    rw [weightedDivisorSum_vanishes_after_cutoff hu hn']
    simp

/-- The infinite extension is justified by vanishing terms, without any
assumption on the growth or absolute summability of the kernel itself. -/
theorem fiveRoughJ_hasSum {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun n : ℕ => (fiveRoughKernel n : ℝ) *
      (weightedDivisorSum (u/(n : ℝ)) : ℝ)) (fiveRoughJ u : ℝ) := by
  have hs := hasSum_sum_of_ne_finset_zero (s := Finset.Icc 1 ⌊u⌋₊)
    (fun n hn => fiveRough_convolution_term_zero hu hn)
  exact (fiveRoughJ_convolution_real u).symm ▸ hs

theorem fiveRoughJ_tsum {u : ℝ} (hu : 0 ≤ u) :
    (fiveRoughJ u : ℝ) = ∑' n : ℕ, (fiveRoughKernel n : ℝ) *
      (weightedDivisorSum (u/(n : ℝ)) : ℝ) :=
  (fiveRoughJ_hasSum hu).tsum_eq.symm

end TwinBrunSieve
