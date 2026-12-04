import Subcubic.OddRadicalSupport
import Mathlib.NumberTheory.ArithmeticFunction

/-! Divisor closure and exact finite rearrangements for the Selberg weights. -/
namespace Subcubic
open scoped BigOperators

theorem oddRadicals_divisor_closed {W : ℝ} (hW : 0 ≤ W) {N d : ℕ}
    (hN : N ∈ oddRadicals W) (hd : d ∣ N) : d ∈ oddRadicals W := by
  obtain ⟨hN0,hNW,hNo,hNs⟩ := (mem_oddRadicals hW).mp hN
  refine (mem_oddRadicals hW).mpr ⟨Nat.pos_of_dvd_of_pos hd hN0, ?_,
    hNo.of_dvd_nat hd, hNs.squarefree_of_dvd hd⟩
  have hdN : (d:ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN0 hd
  exact hdN.trans hNW

theorem oddRadicals_filter_dvd {W : ℝ} (hW : 0 ≤ W) {N : ℕ}
    (hN : N ∈ oddRadicals W) :
    (oddRadicals W).filter (fun d => d ∣ N) = N.divisors := by
  ext d
  have hN0 := ((mem_oddRadicals hW).mp hN).1.ne'
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact Nat.mem_divisors.mpr ⟨h.2,hN0⟩
  · intro h
    have hd := Nat.dvd_of_mem_divisors h
    exact ⟨oddRadicals_divisor_closed hW hN hd,hd⟩

theorem oddRadicals_sum_multiples {W : ℝ} (hW : 0 ≤ W) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ oddRadicals W, ∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N), f d N) =
      ∑ N ∈ oddRadicals W, ∑ d ∈ N.divisors, f d N := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N hN
  rw [← Finset.sum_filter, oddRadicals_filter_dvd hW hN]

theorem squarefree_divisor_sum {N : ℕ} (hN : Squarefree N) :
    (∑ d ∈ N.divisors, (d:ℝ)) = ∏ p ∈ N.primeFactors, ((p:ℝ)+1) := by
  have h := ArithmeticFunction.isMultiplicative_id.prodPrimeFactors_one_add_of_squarefree hN
  simp only [ArithmeticFunction.id_apply] at h
  have hR := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast at hR
  simpa only [add_comm] using hR.symm

theorem squarefree_divisor_totient_sum {N : ℕ} (hN : Squarefree N) :
    (∑ d ∈ N.divisors, (d:ℝ))/(N.totient:ℝ) =
      ∏ p ∈ N.primeFactors, ((p:ℝ)+1)/(p-1:ℕ) := by
  rw [squarefree_divisor_sum hN, ← squarefreeTotient_eq hN]
  simp only [squarefreeTotient, Nat.cast_prod, Finset.prod_div_distrib]

theorem oddSelbergDenominator_nonneg (W : ℝ) : 0 ≤ oddSelbergDenominator W := by
  rw [oddSelbergDenominator_eq_sum]
  exact Finset.sum_nonneg (fun d _ => by positivity)

theorem oddSelbergDenominator_one_le {W : ℝ} (hW : 1 ≤ W) :
    1 ≤ oddSelbergDenominator W := by
  have hmem : 1 ∈ oddRadicals W := (mem_oddRadicals (by linarith)).mpr
    ⟨by omega,by simpa using hW,by decide,by norm_num⟩
  have h := Finset.single_le_sum
    (fun d (_ : d ∈ oddRadicals W) => by positivity : ∀ d ∈ oddRadicals W, (0:ℝ) ≤ (d.totient:ℝ)⁻¹)
    hmem
  rw [← oddSelbergDenominator_eq_sum] at h
  simpa using h

end Subcubic
