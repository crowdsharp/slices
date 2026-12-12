import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/- @donor: finite-bounded-differences-mgf | Moment bound for finite independent coordinates by slicing off one coordinate and applying Hoeffding's lemma. -/
section CrowdSharpDonor

private theorem finite_hoeffding {α : Type*} [Fintype α] (p X : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ a b, |X a-X b| ≤ c) (s : ℝ) :
    (∑ a, p a * Real.exp (s*(X a - ∑ b, p b * X b))) ≤ Real.exp (s^2*c^2/8) := by
  classical
  let E := ∑ a, p a * X a
  have hNE : (Finset.univ : Finset α).Nonempty := by
    by_contra! hn
    rw [hn, Finset.sum_empty] at hp1
    norm_num at hp1
  let S := Finset.univ.image X
  have hS : S.Nonempty := hNE.image _
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
  let : MeasurableSpace α := ⊤
  let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hnorm : ∑ a, ENNReal.ofReal (p a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hp1, ENNReal.ofReal_one]
  let P := PMF.ofFintype _ hnorm
  let Y : α → ℝ := fun a => X a-E
  have ew (g : α → ℝ) : ∫ x, g x ∂P.toMeasure = ∑ x, p x*g x := by
    rw [P.integral_eq_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [P, ENNReal.toReal_ofReal (hp a), smul_eq_mul]
  have hcenter : ∫ x, Y x ∂P.toMeasure = 0 := by
    rw [ew]
    simp only [Y, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    exact sub_self _
  have hb : ∀ᵐ x ∂P.toMeasure, Y x ∈ Set.Icc (X a-E) (X a-E+c) := by
    apply Filter.Eventually.of_forall
    intro x
    have hm : X a ≤ X x := ha.trans_le (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hX := (abs_le.mp (hd x a)).2
    exact ⟨sub_le_sub_right hm _, by dsimp [Y]; linarith⟩
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite Y).aemeasurable hb hcenter).mgf_le s
  rw [mgf, ew] at h
  convert h using 2
  simp only [show X a-E+c-(X a-E) = c by ring, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
  rw [abs_of_nonneg hc]
  ring

def productWeight {n : ℕ} {k : Fin n → ℕ} (p : ∀ i, Fin (k i) → ℝ)
    (x : ∀ i, Fin (k i)) : ℝ := ∏ i, p i (x i)

private theorem productWeight_nonneg {n : ℕ} {k : Fin n → ℕ}
    {p : ∀ i, Fin (k i) → ℝ} (hp : ∀ i a, 0 ≤ p i a) (x : ∀ i, Fin (k i)) :
    0 ≤ productWeight p x := Finset.prod_nonneg (fun i _ => hp i (x i))

private theorem productWeight_sum {n : ℕ} {k : Fin n → ℕ}
    {p : ∀ i, Fin (k i) → ℝ} (hp1 : ∀ i, ∑ a, p i a = 1) :
    ∑ x, productWeight p x = 1 := by
  unfold productWeight
  classical
  have h := Finset.prod_univ_sum (fun i : Fin n => (Finset.univ : Finset (Fin (k i)))) p
  simpa [hp1, Fintype.piFinset_univ, eq_comm] using h

private theorem finiteProduct_split {n : ℕ} {k : Fin (n+1) → ℕ}
    (p : ∀ i, Fin (k i) → ℝ) (f : (∀ i, Fin (k i)) → ℝ) :
    ∑ x, productWeight p x * f x =
      ∑ a, p 0 a * ∑ x, productWeight (fun i : Fin n => p i.succ) x * f (Fin.cons a x) := by
  rw [← (Fin.consEquiv (fun i => Fin (k i))).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, productWeight,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, Finset.mul_sum]

theorem finite_bounded_differences_mgf (n : ℕ) (k : Fin n → ℕ)
    (p : ∀ i, Fin (k i) → ℝ) (c : Fin n → ℝ) (f : (∀ i, Fin (k i)) → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (hc : ∀ i, 0 ≤ c i)
    (hd : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) (s : ℝ) :
    let E := ∑ x, productWeight p x * f x
    ∑ x, productWeight p x * Real.exp (s * (f x-E)) ≤
      Real.exp (s^2*(∑ i, (c i)^2)/8) := by
  induction n with
  | zero =>
    let : Unique (∀ i : Fin 0, Fin (k i)) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext (fun i => Fin.elim0 i)⟩
    simp [productWeight]
  | succ n ih =>
    let q (i : Fin n) := p i.succ
    let V (a : Fin (k 0)) := ∑ x, productWeight q x * f (Fin.cons a x)
    let E := ∑ a, p 0 a * V a
    let B := Real.exp (s^2*(∑ i : Fin n, (c i.succ)^2)/8)
    have hE : (∑ x, productWeight p x * f x) = E := finiteProduct_split p f
    have hslice (a : Fin (k 0)) :
        ∑ x, productWeight q x * Real.exp (s*(f (Fin.cons a x)-V a)) ≤ B := by
      apply ih (fun i => k i.succ) q (fun i => c i.succ) (fun x => f (Fin.cons a x))
        (fun i => hp i.succ) (fun i => hp1 i.succ) (fun i => hc i.succ)
      intro i x y hxy
      apply hd i.succ
      intro j
      refine Fin.cases (fun _ => rfl) (fun l => ?_) j
      intro hl
      simpa only [Fin.cons_succ] using hxy l (fun h => hl (congrArg Fin.succ h))
    have hdiam (a b : Fin (k 0)) : |V a-V b| ≤ c 0 := by
      have hd' (x : ∀ i : Fin n, Fin (k i.succ)) :
          |f (Fin.cons a x)-f (Fin.cons b x)| ≤ c 0 := by
        apply hd 0
        intro j hj
        refine Fin.cases (fun h => False.elim (h rfl)) (fun l _ => by simp) j hj
      have hw := productWeight_sum (p := q) (fun i => hp1 i.succ)
      dsimp [V]
      rw [← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      calc
        _ ≤ ∑ x, |productWeight q x * (f (Fin.cons a x)-f (Fin.cons b x))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x, productWeight q x * c 0 := by
          apply Finset.sum_le_sum
          intro x _
          have hq := productWeight_nonneg (fun i => hp i.succ) x
          rw [abs_mul, abs_of_nonneg hq]
          exact mul_le_mul_of_nonneg_left (hd' x) hq
        _ = c 0 := by rw [← Finset.sum_mul, hw, one_mul]
    dsimp only
    rw [hE, finiteProduct_split]
    calc
      _ = ∑ a, (p 0 a * Real.exp (s*(V a-E))) *
          (∑ x, productWeight q x * Real.exp (s*(f (Fin.cons a x)-V a))) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [show s*(f (Fin.cons a x)-E) = s*(V a-E) + s*(f (Fin.cons a x)-V a) by ring,
          Real.exp_add]
        ring
      _ ≤ ∑ a, (p 0 a * Real.exp (s*(V a-E))) * B :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hslice a)
          (mul_nonneg (hp 0 a) (Real.exp_nonneg _)))
      _ ≤ Real.exp (s^2*(c 0)^2/8) * B := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (finite_hoeffding (p 0) V (hp 0) (hp1 0) (hc 0) hdiam s)
          (Real.exp_nonneg _)
      _ = _ := by rw [Fin.sum_univ_succ]; dsimp [B]; rw [← Real.exp_add]; congr 1; ring

example (s : ℝ) : Real.exp (s*(1-1)) ≤ Real.exp (s^2*0^2/8) := by
  simpa using finite_hoeffding (α := Fin 1) (fun _ => 1) (fun _ => 1)
    (by simp) (by simp) (by simp : (0 : ℝ) ≤ 0) (by simp) s

end CrowdSharpDonor
/- @end_donor -/

namespace SharpBounds

/-- The upper-tail bounded-differences inequality for independent finite coordinates. -/
noncomputable def target_conjecture : Prop :=
  ∀ (n : ℕ) (k : Fin n → ℕ) (p : (i : Fin n) → Fin (k i) → ℝ) (c : Fin n → ℝ)
    (f : ((i : Fin n) → Fin (k i)) → ℝ) (t : ℝ),
    (∀ (i : Fin n) (a : Fin (k i)), 0 ≤ p i a) →
    (∀ i : Fin n, ∑ a : Fin (k i), p i a = 1) →
    (∀ i : Fin n, 0 ≤ c i) →
    (0 < ∑ i : Fin n, (c i) ^ 2) →
    (∀ (i : Fin n) (x y : (j : Fin n) → Fin (k j)), (∀ j : Fin n, j ≠ i → x j = y j) → |f x - f y| ≤ c i) →
    0 ≤ t →
    let μ := ∑ x : ((i : Fin n) → Fin (k i)), (∏ i : Fin n, p i (x i)) * f x
    (∑ x ∈ Finset.univ.filter (fun x : ((i : Fin n) → Fin (k i)) => μ + t ≤ f x), (∏ i : Fin n, p i (x i))) ≤
      Real.exp ((-2 * t ^ 2) / (∑ i : Fin n, (c i) ^ 2))

theorem target_theorem : target_conjecture := by
  intro n k p c f t hp hp1 hc hV hd ht
  let V := ∑ i : Fin n, (c i)^2
  let w := productWeight p
  let E := ∑ x, w x * f x
  let s := 4*t/V
  have hs : 0 ≤ s := div_nonneg (mul_nonneg (by norm_num) ht) hV.le
  let A : Finset (∀ i, Fin (k i)) := Finset.univ.filter (fun x => E + t ≤ f x)
  change (∑ x ∈ A, w x) ≤ Real.exp (-2*t^2/V)
  have hm : (∑ x ∈ A, w x) * Real.exp (s*t) ≤ ∑ x, w x * Real.exp (s*(f x-E)) := by
    dsimp [A]
    rw [Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    have hw : 0 ≤ w x := productWeight_nonneg hp x
    split_ifs with hx
    · gcongr
      linarith only [hx]
    · simp [mul_nonneg hw (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (s^2*V/8) / Real.exp (s*t) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr
        (hm.trans (finite_bounded_differences_mgf n k p c f hp hp1 hc hd s))
    _ = _ := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [s]
      field_simp [show V ≠ 0 from hV.ne']
      ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
