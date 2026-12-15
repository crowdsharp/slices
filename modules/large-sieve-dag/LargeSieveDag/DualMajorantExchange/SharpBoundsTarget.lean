import LargeSieveDag.Specs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace LargeSieveDag.DualMajorantExchange
open LargeSieveDag.Specs

private theorem phase (x : ℝ) : eChar x = Complex.exp (Complex.I * ↑(2 * Real.pi * x)) := by
  unfold eChar
  congr 1
  push_cast
  ring

private theorem norm_phase (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [phase, Complex.norm_exp_I_mul_ofReal]

private theorem phase_zero : eChar 0 = 1 := by simp [phase]

private theorem phase_difference (n x y : ℝ) :
    eChar (n * x) * conj (eChar (n * y)) = eChar (n * (x - y)) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 1500000 in
theorem dual_majorant_exchange_ok : DualMajorantExchangeSpec := by
  classical
  unfold DualMajorantExchangeSpec
  intro N R α δ w _ hsep hw hw₀ hmaj hbound hvanish c
  let b (n : ℤ) := ∑ i : Fin R, c i * eChar ((n : ℝ) * α i)
  let k (n : ℤ) (i j : Fin R) :=
    (c i * conj (c j)) * ((w n : ℂ) * eChar ((n : ℝ) * (α i - α j)))
  have hkernel (θ : ℝ) : Summable (fun n : ℤ => (w n : ℂ) * eChar ((n : ℝ) * θ)) := by
    apply hw.of_norm_bounded
    intro n
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw₀ n)]
  have hks (i j : Fin R) : Summable (fun n => k n i j) :=
    (hkernel (α i - α j)).mul_left _
  have hpoint (n : ℤ) : ((w n * ‖b n‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, k n i j := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [b, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold k
    rw [← phase_difference]
    ring
  have hexchange : (∑' n : ℤ, ((w n * ‖b n‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i, ∑ j, ∑' n : ℤ, k n i j := by
    simp only [hpoint]
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hks i j)]
    exact Finset.sum_congr rfl (fun i _ => Summable.tsum_finsetSum fun j _ => hks i j)
  have hdiag (i : Fin R) : (∑ j, ∑' n : ℤ, k n i j) =
      (c i * conj (c i)) * ((∑' n : ℤ, w n) : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [k, tsum_mul_left, phase_zero]
    · intro j _ hji
      simp only [k, tsum_mul_left, hvanish _ (hsep i j hji.symm), mul_zero]
    · simp
  have htotal : (∑' n : ℤ, w n * ‖b n‖ ^ 2) =
      (∑' n : ℤ, w n) * ∑ i : Fin R, ‖c i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, hexchange]
    simp only [hdiag, Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_pow, Finset.mul_sum]
    rw [Complex.ofReal_tsum]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hsum : Summable (fun n : ℤ => w n * ‖b n‖ ^ 2) := by
    apply Complex.summable_ofReal.mp
    simpa only [hpoint] using
      (summable_sum (s := Finset.univ) fun i _ => summable_sum (s := Finset.univ) fun j _ => hks i j)
  change (∑ n ∈ Finset.Icc (1 : ℤ) ↑N, ‖b n‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) ↑N, w n * ‖b n‖ ^ 2 :=
      Finset.sum_le_sum (fun n hn => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hmaj n hn) (sq_nonneg ‖b n‖))
    _ ≤ ∑' n : ℤ, w n * ‖b n‖ ^ 2 :=
      hsum.sum_le_tsum _ (fun n _ => mul_nonneg (hw₀ n) (sq_nonneg _))
    _ = _ := htotal
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (Finset.sum_nonneg fun _ _ => sq_nonneg _)

#print axioms dual_majorant_exchange_ok
end LargeSieveDag.DualMajorantExchange
