import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Selberg / Maynard–Tao Divisor-Sum Diagonalization (λ_d ↔ y_r via Möbius Inversion) (`lemma-bpg-mobius-inversion-sieve-weights`):
    Exact Möbius inversion diagonalizing the quadratic form ∑_{d,e} λ_d λ_e / [d,e] into ∑_r y_r² / φ(r) in the Selberg and Maynard–Tao sieves. -/
def mobius_inversion_sieve_weights : Prop :=
  ∀ (R : ℕ) (f : ℕ → ℝ),
    (∀ d, R < d → f d = 0) →
    ∀ d : ℕ, 1 ≤ d → d ≤ R → Squarefree d →
      f d = (Finset.Icc 1 R).sum (fun r =>
        if d ∣ r then (ArithmeticFunction.moebius (r / d) : ℝ) *
          ((Finset.Icc 1 R).sum (fun e => if r ∣ e then f e else 0))
        else 0)

private theorem divisor_coefficient {R d e : ℕ} (hd : 0 < d) (he : e ∈ Finset.Icc 1 R) :
    (∑ r ∈ Finset.Icc 1 R,
      if d ∣ r ∧ r ∣ e then (ArithmeticFunction.moebius (r / d) : ℝ) else 0) =
      if e = d then 1 else 0 := by
  by_cases hde : d ∣ e
  · have heq := Nat.mul_div_cancel' hde
    have hepos : 0 < e := (Finset.mem_Icc.mp he).1
    have hquot : e / d ≠ 0 := by
      intro h
      rw [h, mul_zero] at heq
      exact hepos.ne' heq.symm
    have hsum :
        (∑ r ∈ (Finset.Icc 1 R).filter (fun r => d ∣ r ∧ r ∣ e),
          (ArithmeticFunction.moebius (r / d) : ℝ)) =
          ∑ k ∈ (e / d).divisors, (ArithmeticFunction.moebius k : ℝ) := by
      refine Finset.sum_bij' (fun r _ => r / d) (fun k _ => d * k) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        exact Nat.mem_divisors.mpr ⟨Nat.dvd_div_of_mul_dvd (by
          simpa only [Nat.mul_div_cancel' h.1] using h.2), hquot⟩
      · intro k hk
        have hkdiv := (Nat.mem_divisors.mp hk).1
        have hdiv : d * k ∣ e := by
          rw [← heq]
          exact Nat.mul_dvd_mul_left d hkdiv
        have hpos := Nat.mul_pos hd (Nat.pos_of_dvd_of_pos hkdiv (Nat.pos_of_ne_zero hquot))
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hpos, (Nat.le_of_dvd hepos hdiv).trans (Finset.mem_Icc.mp he).2⟩, dvd_mul_right _ _, hdiv⟩
      · intro r hr
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2.1
      · intro k _
        exact Nat.mul_div_cancel_left k hd
      · intro r _
        rfl
    rw [← Finset.sum_filter, hsum]
    have hz := congrArg (fun g : ArithmeticFunction ℝ => g (e / d))
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply] at hz
    rw [hz]
    have heq_iff : e / d = 1 ↔ e = d := by
      constructor
      · intro h
        simpa only [h, mul_one] using heq.symm
      · rintro rfl
        exact Nat.div_self hd
    simp only [heq_iff]
  · have hne : e ≠ d := fun h => hde (h ▸ dvd_refl d)
    have hnone (r : ℕ) : ¬ (d ∣ r ∧ r ∣ e) := fun h => hde (h.1.trans h.2)
    simp [hnone, hne]

theorem target_lemma : mobius_inversion_sieve_weights := by
  intro R f _ d hd hdR _
  symm
  let s := Finset.Icc 1 R
  change (∑ r ∈ s, if d ∣ r then (ArithmeticFunction.moebius (r / d) : ℝ) *
    (∑ e ∈ s, if r ∣ e then f e else 0) else 0) = f d
  calc
    _ = ∑ r ∈ s, ∑ e ∈ s,
        (if d ∣ r ∧ r ∣ e then (ArithmeticFunction.moebius (r / d) : ℝ) else 0) * f e := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : d ∣ r
      · simp only [hr, ite_true, true_and, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        by_cases h : r ∣ e <;> simp [h]
      · simp [hr]
    _ = ∑ e ∈ s, if e = d then f e else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_mul, divisor_coefficient hd he]
      by_cases h : e = d <;> simp [h]
    _ = f d := by simp [s, Finset.mem_Icc.mpr ⟨hd, hdR⟩]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
