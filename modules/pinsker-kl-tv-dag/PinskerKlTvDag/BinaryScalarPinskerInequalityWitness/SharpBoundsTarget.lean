import PinskerKlTvDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace PinskerKlTvDag.BinaryScalarPinskerInequalityWitness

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

theorem binary_scalar_pinsker_ok : PinskerKlTvDag.Specs.BinaryScalarPinskerInequalityWitnessSpec := by
  intro p q hp hp₁ hq hq₁
  let P (i : Fin 2) := if i = 0 then p else 1 - p
  let Q (i : Fin 2) := if i = 0 then q else 1 - q
  have hPQ (i : Fin 2) : 0 ≤ P i ∧ 0 < Q i := by
    by_cases hi : i = 0
    · simp [P, Q, hi, hp, hq]
    · simp [P, Q, hi, sub_nonneg.mpr hp₁, sub_pos.mpr hq₁]
  have hP : ∑ i, P i = 1 := by
    rw [Fin.sum_univ_two]
    simp [P]
  have hQ : ∑ i, Q i = 1 := by
    rw [Fin.sum_univ_two]
    simp [Q]
  have h := finite_pinsker P Q hPQ hP hQ
  simp only [Fin.sum_univ_two] at h
  have hP₀ : P 0 = p := by simp [P]
  have hP₁ : P 1 = 1 - p := by simp [P]
  have hQ₀ : Q 0 = q := by simp [Q]
  have hQ₁ : Q 1 = 1 - q := by simp [Q]
  rw [hP₀, hP₁, hQ₀, hQ₁] at h
  have habs : |1 - p - (1 - q)| = |p - q| := by
    rw [show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]
  rw [habs] at h
  have he : ((1 / 2 : ℝ) * (|p - q| + |p - q|)) ^ 2 = (p - q) ^ 2 := by
    calc
      _ = |p - q| ^ 2 := by ring
      _ = _ := sq_abs _
  simpa only [he] using h

end PinskerKlTvDag.BinaryScalarPinskerInequalityWitness
