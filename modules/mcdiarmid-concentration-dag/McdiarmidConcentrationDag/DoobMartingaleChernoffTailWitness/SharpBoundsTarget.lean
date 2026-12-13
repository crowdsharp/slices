import McdiarmidConcentrationDag.Specs
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace McdiarmidConcentrationDag.DoobMartingaleChernoffTailWitness

open Finset

/- The one-coordinate Hoeffding estimate is from verified CrowdSharp module record 5443. -/

open MeasureTheory ProbabilityTheory in
private theorem coordHoeffding : McdiarmidConcentrationDag.Specs.HoeffdingDiscreteCoordinateMgfWitnessSpec := by
  classical
  intro m q g C s hC hs hq hsum hosc
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ g huniv
  have hg (i : Fin m) : g i ∈ Set.Icc (g a) (g a + C) :=
    ⟨ha i (Finset.mem_univ _), by linarith only [(abs_le.mp (hosc i a)).2]⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (q i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i), hsum, ENNReal.ofReal_one])
  have integ (f : Fin m → ℝ) : ∫ i, f i ∂P.toMeasure = ∑ i, q i * f i := by
    rw [P.integral_eq_sum]
    simp [P, ENNReal.toReal_ofReal, hq, smul_eq_mul]
  have bound := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := g)
    (measurable_of_finite g).aemeasurable (Filter.Eventually.of_forall hg)).mgf_le s
  change (∫ i, Real.exp (s * (g i - ∫ j, g j ∂P.toMeasure)) ∂P.toMeasure) ≤ _ at bound
  rw [integ, integ] at bound
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    abs_of_nonneg hC, NNReal.coe_ofNat] at bound
  convert bound using 2 <;> ring

private abbrev Outcomes {n : ℕ} (k : Fin n → ℕ) := (i : Fin n) → Fin (k i)
private abbrev Weights {n : ℕ} (k : Fin n → ℕ) := (i : Fin n) → Fin (k i) → ℝ

private def expected {n : ℕ} (k : Fin n → ℕ) (p : Weights k) (f : Outcomes k → ℝ) : ℝ :=
  ∑ x, (∏ i, p i (x i)) * f x

private theorem mass_one {n : ℕ} (k : Fin n → ℕ) (p : Weights k)
    (h : ∀ i, ∑ a, p i a = 1) : (∑ x : Outcomes k, ∏ i, p i (x i)) = 1 := by
  classical
  simpa only [Fintype.piFinset_univ, h, prod_const_one] using
    (prod_univ_sum (fun i => (univ : Finset (Fin (k i)))) p).symm

private theorem expect_cons {n : ℕ} (k : Fin (n + 1) → ℕ) (p : Weights k)
    (f : Outcomes k → ℝ) :
    expected k p f =
      ∑ a : Fin (k 0), p 0 a *
        expected (fun i : Fin n => k i.succ) (fun i => p i.succ) (fun z => f (Fin.cons a z)) := by
  classical
  unfold expected
  rw [← (Fin.consEquiv (fun i => Fin (k i))).sum_comp (fun x => (∏ i, p i (x i)) * f x),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum, mul_assoc]

private theorem expected_mgf
    (n : ℕ) (k : Fin n → ℕ) (p : Weights k) (c : Fin n → ℝ)
    (f : Outcomes k → ℝ) (s : ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hP : ∀ i, ∑ a, p i a = 1)
    (hc : ∀ i, 0 ≤ c i) (hs : 0 ≤ s)
    (hosc : ∀ (i : Fin n) (x y : Outcomes k),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    expected k p (fun x => Real.exp (s * (f x - expected k p f))) ≤
      Real.exp (s ^ 2 * (∑ i, c i ^ 2) / 8) := by
  classical
  induction n with
  | zero =>
    let x₀ : Outcomes k := fun i => Fin.elim0 i
    have hu : (univ : Finset (Outcomes k)) = {x₀} := by
      ext x
      simp only [mem_univ, mem_singleton, true_iff]
      exact funext fun i => Fin.elim0 i
    simp [expected, hu]
  | succ n ih =>
    let k' (i : Fin n) := k i.succ
    let p' (i : Fin n) := p i.succ
    let f' (a : Fin (k 0)) (z : Outcomes k') := f (Fin.cons a z)
    let g (a : Fin (k 0)) := expected k' p' (f' a)
    let μ := expected k p f
    let v := ∑ i : Fin n, (c i.succ) ^ 2
    have hμ : μ = ∑ a, p 0 a * g a := expect_cons k p f
    have htail (a : Fin (k 0)) :
        expected k' p' (fun z => Real.exp (s * (f' a z - g a))) ≤ Real.exp (s ^ 2 * v / 8) := by
      apply ih k' p' (fun i => c i.succ) (f' a) (fun i b => hp i.succ b)
        (fun i => hP i.succ) (fun i => hc i.succ)
      intro i x y hxy
      apply hosc i.succ (Fin.cons a x) (Fin.cons a y)
      intro j
      refine Fin.cases (fun _ => by simp) (fun b hb => ?_) j
      simpa only [Fin.cons_succ] using hxy b (fun h => hb (congrArg Fin.succ h))
    have hoscHead (a b : Fin (k 0)) : |g a - g b| ≤ c 0 := by
      have hpt (z : Outcomes k') : |f' a z - f' b z| ≤ c 0 := by
        apply hosc 0 (Fin.cons a z) (Fin.cons b z)
        intro j
        exact Fin.cases (fun h => (h rfl).elim) (fun _ _ => by simp) j
      have hn (z : Outcomes k') : 0 ≤ ∏ i, p' i (z i) :=
        prod_nonneg fun i _ => hp i.succ (z i)
      change |expected k' p' (f' a) - expected k' p' (f' b)| ≤ _
      simp only [expected, ← sum_sub_distrib, ← mul_sub]
      calc
        _ ≤ ∑ z, |(∏ i, p' i (z i)) * (f' a z - f' b z)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ z, (∏ i, p' i (z i)) * c 0 := sum_le_sum fun z _ => by
          rw [abs_mul, abs_of_nonneg (hn z)]
          exact mul_le_mul_of_nonneg_left (hpt z) (hn z)
        _ = _ := by rw [← sum_mul, mass_one k' p' (fun i => hP i.succ), one_mul]
    have hhead : (∑ a, p 0 a * Real.exp (s * (g a - μ))) ≤
        Real.exp (s ^ 2 * (c 0) ^ 2 / 8) := by
      rw [hμ]
      exact coordHoeffding _ (p 0) g _ s (hc 0) hs (hp 0) (hP 0) hoscHead
    have hfactor (a : Fin (k 0)) :
        expected k' p' (fun z => Real.exp (s * (f' a z - μ))) =
        Real.exp (s * (g a - μ)) * expected k' p' (fun z => Real.exp (s * (f' a z - g a))) := by
      simp only [expected, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [show s * (f' a z - μ) = s * (g a - μ) + s * (f' a z - g a) by ring, Real.exp_add]
      ring
    change expected k p (fun z => Real.exp (s * (f z - μ))) ≤ _
    calc
      _ = ∑ a, p 0 a * expected k' p' (fun z => Real.exp (s * (f' a z - μ))) :=
        expect_cons k p (fun z => Real.exp (s * (f z - μ)))
      _ ≤ ∑ a, p 0 a * (Real.exp (s * (g a - μ)) * Real.exp (s ^ 2 * v / 8)) :=
        sum_le_sum fun a _ => by
          rw [hfactor]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (htail a) (Real.exp_pos _).le) (hp 0 a)
      _ = (∑ a, p 0 a * Real.exp (s * (g a - μ))) * Real.exp (s ^ 2 * v / 8) := by
        rw [sum_mul]
        simp only [mul_assoc]
      _ ≤ Real.exp (s ^ 2 * (c 0) ^ 2 / 8) * Real.exp (s ^ 2 * v / 8) :=
        mul_le_mul_of_nonneg_right hhead (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        dsimp [v]
        ring

theorem doob_martingale_mcdiarmid_ok : Specs.DoobMartingaleChernoffTailWitnessSpec := by
  classical
  intro n k p c f t hp hP hc hv hosc ht μ
  let v := ∑ i, (c i) ^ 2
  let s := 4 * t / v
  have hs : 0 ≤ s := div_nonneg (mul_nonneg (by norm_num) ht) hv.le
  let weight (x : Outcomes k) := ∏ i, p i (x i)
  let E := univ.filter (fun x : Outcomes k => μ + t ≤ f x)
  have hw (x) : 0 ≤ weight x := prod_nonneg fun i _ => hp i (x i)
  have hM : (∑ x ∈ E, weight x) * Real.exp (s * t) ≤
      expected k p (fun x => Real.exp (s * (f x - μ))) := calc
    _ = ∑ x ∈ E, weight x * Real.exp (s * t) := sum_mul _ _ _
    _ ≤ ∑ x ∈ E, weight x * Real.exp (s * (f x - μ)) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_sub_iff_add_le.mpr (by simpa [add_comm] using (mem_filter.mp hx).2)) hs)) (hw x)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun x _ _ => mul_nonneg (hw x) (Real.exp_pos _).le)
  have hMGF := expected_mgf n k p c f s hp hP hc hs hosc
  have hb := (le_div_iff₀ (Real.exp_pos (s * t))).mpr (hM.trans hMGF)
  rw [← Real.exp_sub] at hb
  change (∑ x ∈ E, weight x) ≤ Real.exp (-2 * t ^ 2 / v)
  convert hb using 2
  dsimp [s]
  field_simp [show v ≠ 0 from hv.ne']
  ring

#print axioms doob_martingale_mcdiarmid_ok
end McdiarmidConcentrationDag.DoobMartingaleChernoffTailWitness
