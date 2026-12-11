import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory

namespace SharpBounds

private theorem finite_hoeffding {α : Type*} [Fintype α] (p f : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (c l : ℝ)
    (hc : 0 ≤ c) (hwidth : ∀ a b, |f a - f b| ≤ c) :
    (∑ a, p a * Real.exp (l * (f a - (∑ b, p b * f b)))) ≤
      Real.exp (l^2 * c^2 / 8) := by
  classical
  let : MeasurableSpace α := ⊤
  let : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hnon : (Finset.univ : Finset α).Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hs
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image (Finset.univ : Finset α) f hnon
  let P := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hs, ENNReal.ofReal_one])
  let : IsProbabilityMeasure P.toMeasure := inferInstance
  have hmem : ∀ b : α, f b ∈ Set.Icc (f a) (f a + c) := by
    intro b
    exact ⟨ha b (Finset.mem_univ _), by linarith [(abs_le.mp (hwidth b a)).2]⟩
  have heq (g : α → ℝ) : (∫ a, g a ∂P.toMeasure) = ∑ a, p a * g a := by
    rw [PMF.integral_eq_sum]
    simp [P, hp, smul_eq_mul]
  have hg := hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := f)
    (Measurable.aemeasurable (Measurable.of_discrete (f := f))) (Filter.Eventually.of_forall hmem)
  have h := hg.mgf_le l
  rw [ProbabilityTheory.mgf, heq, heq] at h
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
    coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hc] at h
  have hexp : (c/2)^2 * l^2 / 2 = l^2*c^2/8 := by ring
  simpa only [hexp] using h

private def weight {n : ℕ} {k : Fin n → ℕ} (p : (i : Fin n) → Fin (k i) → ℝ)
    (x : (i : Fin n) → Fin (k i)) : ℝ :=
  ∏ i, p i (x i)

private def expect {n : ℕ} {k : Fin n → ℕ} (p : (i : Fin n) → Fin (k i) → ℝ)
    (f : ((i : Fin n) → Fin (k i)) → ℝ) : ℝ :=
  ∑ x, weight p x * f x

private theorem expect_succ {n : ℕ} {k : Fin (n+1) → ℕ}
    (p : (i : Fin (n+1)) → Fin (k i) → ℝ) (f : ((i : Fin (n+1)) → Fin (k i)) → ℝ) :
    expect p f =
      expect (fun i => p i.succ) (fun y => ∑ a, p 0 a * f (Fin.cons a y)) := by
  unfold expect
  rw [← (Fin.consEquiv (fun i => Fin (k i))).sum_comp]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change weight p (Fin.cons a y) * f (Fin.cons a y) =
    weight (fun i => p i.succ) y * (p 0 a * f (Fin.cons a y))
  simp only [weight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring


/-- Grand Problem Specification — McDiarmid's Bounded-Differences Inequality (`summit-mcdiarmid-bounded-differences`):
    For independent discrete coordinates `X_i` on `Fin (k i)` with marginals `p i`, if changing coordinate `i` alters
    `f` by at most `c i` (with `∑ c_i² > 0`), then for every `t ≥ 0`, `ℙ(f(X) - 𝔼[f(X)] ≥ t) ≤ exp(-2 t² / ∑ c_i²)`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-mcdiarmid-bounded-differences/`. -/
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


private theorem finite_mgf_tensor :
    ∀ (n : ℕ) (k : Fin n → ℕ) (p : (i : Fin n) → Fin (k i) → ℝ)
      (c : Fin n → ℝ) (f : ((i : Fin n) → Fin (k i)) → ℝ) (l : ℝ),
      (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a, p i a = 1) → (∀ i, 0 ≤ c i) →
      (∀ i x y, (∀ j : Fin n, j ≠ i → x j = y j) → |f x - f y| ≤ c i) →
      expect p (fun x => Real.exp (l * (f x - expect p f))) ≤
        Real.exp (l^2 * (∑ i, (c i)^2) / 8) := by
  intro n
  induction n with
  | zero =>
    intro k p c f l _ _ _ _
    simp [expect, weight]
  | succ n ih =>
    intro k p c f l hp hs hc hf
    let kt := fun i : Fin n => k i.succ
    let pt := fun i : Fin n => p i.succ
    let ct := fun i : Fin n => c i.succ
    let g := fun y : (i : Fin n) → Fin (kt i) => ∑ a, p 0 a * f (Fin.cons a y)
    have hg : ∀ (i : Fin n) (x y : (j : Fin n) → Fin (kt j)),
        (∀ j : Fin n, j ≠ i → x j = y j) → |g x - g y| ≤ ct i := by
      intro i x y hxy
      have hx (a : Fin (k 0)) : |f (Fin.cons a x) - f (Fin.cons a y)| ≤ ct i := by
        apply hf i.succ
        intro j hj
        induction j using Fin.cases with
        | zero => simp
        | succ j =>
          simp only [Fin.cons_succ]
          exact hxy j (fun h => hj (congrArg Fin.succ h))
      have hrewrite : g x - g y =
          ∑ a, p 0 a * (f (Fin.cons a x) - f (Fin.cons a y)) := by
        simp [g, mul_sub, Finset.sum_sub_distrib]
      rw [hrewrite]
      calc
        _ ≤ ∑ a, |p 0 a * (f (Fin.cons a x) - f (Fin.cons a y))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, p 0 a * ct i := by
          apply Finset.sum_le_sum
          intro a _
          rw [abs_mul, abs_of_nonneg (hp 0 a)]
          exact mul_le_mul_of_nonneg_left (hx a) (hp 0 a)
        _ = _ := by rw [← Finset.sum_mul, hs 0, one_mul]
    have hE : expect p f = expect pt g := expect_succ p f
    have hrow (y : (i : Fin n) → Fin (kt i)) :
        (∑ a, p 0 a * Real.exp (l * (f (Fin.cons a y) - expect p f))) ≤
           Real.exp (l^2*(c 0)^2/8) * Real.exp (l * (g y - expect pt g)) := by
      have hwidth (a b : Fin (k 0)) : |f (Fin.cons a y) - f (Fin.cons b y)| ≤ c 0 := by
        apply hf 0
        intro j hj
        induction j using Fin.cases with
        | zero => contradiction
        | succ j => simp
      have hH := finite_hoeffding (p 0) (fun a => f (Fin.cons a y)) (hp 0) (hs 0)
        (c 0) l (hc 0) hwidth
      change (∑ a, p 0 a * Real.exp (l * (f (Fin.cons a y) - g y))) ≤ _ at hH
      rw [hE]
      have hSplit (a : Fin (k 0)) :
          Real.exp (l * (f (Fin.cons a y) - expect pt g)) =
            Real.exp (l * (f (Fin.cons a y) - g y)) * Real.exp (l * (g y - expect pt g)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hSplit, ← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le
    rw [expect_succ]
    calc
      _ ≤ expect pt (fun y => Real.exp (l^2*(c 0)^2/8) * Real.exp (l * (g y - expect pt g))) := by
        unfold expect
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hrow y) (Finset.prod_nonneg fun i _ => hp i.succ (y i))
      _ = Real.exp (l^2*(c 0)^2/8) * expect pt (fun y => Real.exp (l * (g y - expect pt g))) := by
        unfold expect
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ ≤ Real.exp (l^2*(c 0)^2/8) * Real.exp (l^2*(∑ i, (ct i)^2)/8) :=
        mul_le_mul_of_nonneg_left (ih kt pt ct g l (fun i => hp i.succ)
          (fun i => hs i.succ) (fun i => hc i.succ) hg) (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        change Real.exp _ = Real.exp (l^2 * ((c 0)^2 + ∑ i, (ct i)^2) / 8)
        congr 1
        ring

theorem target_theorem : target_conjecture := by
  classical
  intro n k p c f t hp hs hc hC hf ht
  let E := expect p f
  let C := ∑ i, (c i)^2
  let l := 4*t/C
  let S := Finset.univ.filter (fun x => E + t ≤ f x)
  change (∑ x ∈ S, weight p x) ≤ Real.exp (-2*t^2/C)
  have hC' : 0 < C := hC
  have hl : 0 ≤ l := div_nonneg (by positivity) hC'.le
  have hMGF := finite_mgf_tensor n k p c f l hp hs hc hf
  have hmark : (∑ x ∈ S, weight p x) * Real.exp (l*t) ≤
      expect p (fun x => Real.exp (l*(f x-E))) := by
    unfold expect
    rw [Finset.sum_mul]
    apply (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
        exact mul_nonneg (Finset.prod_nonneg fun i _ => hp i (x i)) (Real.exp_pos _).le)
    have hx' : E+t ≤ f x := (Finset.mem_filter.mp hx).2
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hp i (x i))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hl)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (l*t))
  calc
    _ ≤ expect p (fun x => Real.exp (l*(f x-E))) := hmark
    _ ≤ Real.exp (l^2*C/8) := hMGF
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp [l]
      field_simp
      ring

end SharpBounds
#print axioms SharpBounds.target_theorem
