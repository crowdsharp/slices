import QuantumKleinPinskerDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace QuantumKleinPinskerDag.ClassicalPositivePinskerBridgeWitness

/- Adapted from CrowdSharp summit record #105 by ChubbyChaCha. -/
private theorem refined_relative_entropy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (a - b) ^ 2 / ((a + 2 * b) / 3) ≤ 2 * (a * Real.log (a / b) - a + b) := by
  rcases ha.eq_or_lt with rfl | ha
  · have hpos : 0 < (0 + 2 * b) / 3 := by positivity
    apply (div_le_iff₀ hpos).2
    simp
    nlinarith [sq_nonneg b]
  let f (t : ℝ) := t * Real.log t - (5 / 2 : ℝ) * t + 7 - (27 / 2 : ℝ) / (t + 2)
  let g (t : ℝ) := Real.log t - 3 / 2 + (27 / 2 : ℝ) / (t + 2) ^ 2
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hne : t + 2 ≠ 0 := by positivity
    have hdiv := (hasDerivAt_const t (27 / 2 : ℝ)).div ((hasDerivAt_id t).add_const 2) hne
    have h := ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_id t).const_mul (5 / 2 : ℝ))).add_const 7).sub hdiv
    convert h using 1
    · rfl
    · dsimp [g]
      field_simp [ht.ne', hne]; ring
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g (1 / t - 27 / (t + 2) ^ 3) t := by
    have hne : t + 2 ≠ 0 := by positivity
    have hdiv := (hasDerivAt_const t (27 / 2 : ℝ)).div
      (((hasDerivAt_id t).add_const 2).pow 2) (pow_ne_zero _ hne)
    have h := ((Real.hasDerivAt_log ht.ne').sub_const (3 / 2 : ℝ)).add hdiv
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply, zero_mul, zero_sub, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, mul_one]
      field_simp [ht.ne', hne]; ring
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hg t ht').deriv, sub_nonneg, div_le_div_iff₀ (by positivity) ht']
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ t + 8 by positivity)]
  have hg0 : g 1 = 0 := by norm_num [g]
  have hf0 : f 1 = 0 := by norm_num [f]
  have hOnePos : (1 : ℝ) ∈ Set.Ioi 0 := by norm_num [Set.mem_Ioi]
  let z := a / b
  have hz : 0 < z := div_pos ha hb
  have hfz : 0 ≤ f z := by
    rw [← hf0]
    by_cases h : z ≤ 1
    · have hanti : AntitoneOn f (Set.Ioc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        · exact fun t ht => (hf t ht.1).continuousAt.continuousWithinAt
        · exact fun t ht => (hf t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ioc 0 1 := interior_subset ht
          rw [(hf t ht'.1).deriv, ← hg0]
          exact hmono ht'.1 hOnePos ht'.2
      exact hanti ⟨hz, h⟩ ⟨zero_lt_one, le_rfl⟩ h
    · have hfmono : MonotoneOn f (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun t ht => (hf t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (hf t (zero_lt_one.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : 1 ≤ t := interior_subset ht
          rw [(hf t (zero_lt_one.trans_le ht')).deriv, ← hg0]
          exact hmono hOnePos (zero_lt_one.trans_le ht') ht'
      have hmem : (1 : ℝ) ∈ Set.Ici 1 := by norm_num [Set.mem_Ici]
      exact hfmono hmem (le_of_not_ge h) (le_of_not_ge h)
  have hbz : a = b * z := by dsimp [z]; field_simp
  have heq : (a - b) ^ 2 / ((a + 2 * b) / 3) - 2 * (a * Real.log z - a + b) = -2 * b * f z := by
    rw [hbz]
    dsimp only [f]
    field_simp [hb.ne', show z + 2 ≠ 0 by positivity,
      show b * z + 2 * b ≠ 0 by positivity]; ring
  exact sub_nonpos.mp (heq.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) hfz))

private theorem finite_pinsker {I : Type*} [Fintype I] (P Q : I → ℝ)
    (hPQ : ∀ i, 0 ≤ P i ∧ 0 < Q i) (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1) :
    (((1 / 2 : ℝ) * ∑ i, |P i - Q i|) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i, P i * Real.log (P i / Q i) := by
  let d (i : I) := (P i + 2 * Q i) / 3
  let t (i : I) := (P i - Q i) ^ 2 / d i
  have hd (i : I) : 0 < d i := by
    dsimp only [d]
    have := (hPQ i).1
    have := (hPQ i).2
    positivity
  have hd₁ : ∑ i, d i = 1 := by
    simp only [d, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ]
    norm_num
  have ht : ∀ i, 0 ≤ t i := fun i => div_nonneg (sq_nonneg _) (hd i).le
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (fun i _ => ht i) (fun i _ => (hd i).le)
    (fun i _ => by
      rw [sq_abs, show t i * d i = (P i - Q i) ^ 2 from div_mul_cancel₀ _ (hd i).ne'])
  have hsum : (∑ i, t i) ≤ 2 * ∑ i, P i * Real.log (P i / Q i) := by
    calc
      _ ≤ ∑ i, 2 * (P i * Real.log (P i / Q i) - P i + Q i) := Finset.sum_le_sum
        (fun i _ => refined_relative_entropy _ _ (hPQ i).1 (hPQ i).2)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ]; ring
  rw [hd₁, mul_one] at hCS
  nlinarith [hCS.trans hsum]

theorem classical_pos_pinsker_ok : QuantumKleinPinskerDag.Specs.ClassicalPositivePinskerBridgeWitnessSpec := by
  intro n p q hp hp₁ hq₁
  have h := finite_pinsker p q (fun i => ⟨(hp i).1.le, (hp i).2⟩) hp₁ hq₁
  have hlog (i : Fin n) : Real.log (p i / q i) = Real.log (p i) - Real.log (q i) :=
    Real.log_div (hp i).1.ne' (hp i).2.ne'
  simpa only [hlog] using h

end QuantumKleinPinskerDag.ClassicalPositivePinskerBridgeWitness
