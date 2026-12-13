import FanoDataProcessingDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace FanoDataProcessingDag.MarkovChannelKlDataProcessingWitness

private theorem positive_log_sum {α : Type} (T : Finset α) (hT : T.Nonempty)
    (p q : α → ℝ) (hp : ∀ i ∈ T, 0 < p i) (hq : ∀ i ∈ T, 0 < q i) :
    (∑ i ∈ T, p i) * Real.log ((∑ i ∈ T, p i)/(∑ i ∈ T, q i)) ≤
      ∑ i ∈ T, p i*Real.log (p i/q i) := by
  let A := ∑ i ∈ T, p i
  let B := ∑ i ∈ T, q i
  have hA : 0 < A := Finset.sum_pos hp hT
  have hB : 0 < B := Finset.sum_pos hq hT
  have hpoint (i : α) (hi : i ∈ T) :
      p i*(Real.log (A/B)-Real.log (p i/q i)) ≤ (A/B)*q i-p i := by
    have hpi := (hp i hi).ne'
    have hqi := (hq i hi).ne'
    have he : Real.log (A/B)-Real.log (p i/q i) = Real.log (A*q i/(B*p i)) := by
      rw [Real.log_div hA.ne' hB.ne', Real.log_div hpi hqi,
        Real.log_div (mul_ne_zero hA.ne' hqi) (mul_ne_zero hB.ne' hpi),
        Real.log_mul hA.ne' hqi, Real.log_mul hB.ne' hpi]
      ring
    rw [he]
    calc
      _ ≤ p i*(A*q i/(B*p i)-1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (mul_pos hA (hq i hi)) (mul_pos hB (hp i hi))))
        (hp i hi).le
      _ = _ := by field_simp
  have htotal := Finset.sum_le_sum hpoint
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at htotal
  change A*Real.log (A/B) - (∑ i ∈ T, p i*Real.log (p i/q i)) ≤ (A/B)*B-A at htotal
  rw [div_mul_cancel₀ A hB.ne',sub_self] at htotal
  exact sub_nonpos.mp htotal
theorem markov_kl_dpi_ok : FanoDataProcessingDag.Specs.MarkovChannelKlDataProcessingWitnessSpec := by
  intro n m P Q W hp hsP hsQ hW hrow
  have hN : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsP
    exact zero_ne_one hsP
  have hcol (j : Fin m) :
      (∑ i, P i*W i j) * Real.log ((∑ i, P i*W i j)/(∑ i, Q i*W i j)) ≤
      ∑ i, (P i*W i j)*Real.log (P i/Q i) := by
    have he (i : Fin n) : P i*W i j/(Q i*W i j)=P i/Q i := by
      field_simp [(hW i j).ne', (hp i).2.ne']
    simpa only [he] using positive_log_sum Finset.univ hN
      (fun i => P i*W i j) (fun i => Q i*W i j)
      (fun i _ => mul_pos (hp i).1 (hW i j)) (fun i _ => mul_pos (hp i).2 (hW i j))
  calc
    _ ≤ ∑ j : Fin m, ∑ i : Fin n, (P i*W i j)*Real.log (P i/Q i) :=
      Finset.sum_le_sum fun j _ => hcol j
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have he (j : Fin m) : (P i*W i j)*Real.log (P i/Q i) =
          W i j*(P i*Real.log (P i/Q i)) := by ring
      simp only [he, ← Finset.sum_mul,hrow,one_mul]

end FanoDataProcessingDag.MarkovChannelKlDataProcessingWitness
