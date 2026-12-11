/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-azuma-hoeffding-martingale-tail`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-azuma-hoeffding-martingale-tail/ (exclude .lake/) -/

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

open MeasureTheory ProbabilityTheory

namespace SharpBounds

/-- Grand Problem Specification — Azuma–Hoeffding Bounded-Difference Martingale MGF & Tail Concentration Theorem (`summit-azuma-hoeffding-martingale-tail`):
    Every zero-mean bounded increment X ∈ [−c, c] satisfies 𝔼[e^{sX}] ≤ cosh(s c) ≤ exp(s² c² / 2), telescoping across T martingale steps to inf_{s>0} exp(−s t + s² V / 2) = exp(−t² / (2V)).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-azuma-hoeffding-martingale-tail/`. -/
def target_conjecture : Prop :=
  ∀ (m : ℕ) (p x : Fin m → ℝ) (c s : ℝ),
    0 ≤ c →
    (∀ i : Fin m, 0 ≤ p i ∧ |x i| ≤ c) →
    (∑ i : Fin m, p i = 1) →
    (∑ i : Fin m, p i * x i = 0) →
    (∑ i : Fin m, p i * Real.exp (s * x i)) ≤ Real.exp (((s ^ 2) * (c ^ 2)) / 2)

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

theorem target_theorem : target_conjecture := by
  intro m p x c s hc hp hsum hmean
  have hwidth (i j : Fin m) : |x i-x j| ≤ 2*c := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp (hp i).2
    obtain ⟨hlo',hhi'⟩ := abs_le.mp (hp j).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h := finite_hoeffding p x (fun i => (hp i).1) hsum (2*c) s (by linarith) hwidth
  rw [hmean] at h
  simp only [sub_zero] at h
  have he : s^2*(2*c)^2/8 = s^2*c^2/2 := by ring
  simpa only [he] using h

#print axioms target_theorem
end SharpBounds
