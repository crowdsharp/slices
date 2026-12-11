/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-multiplicative-weights-hedge-regret`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-multiplicative-weights-hedge-regret/ (exclude .lake/) -/

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Hedge / Multiplicative Weights √(½ T ln N) Adversarial Regret Theorem (`summit-multiplicative-weights-hedge-regret`):
    Decomposed into Hoeffding [0, 1] CGF η²/8 lemma + log-sum-exp potential telescoping: no-regret online prediction against arbitrary loss sequences.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-multiplicative-weights-hedge-regret/`. -/
def target_conjecture : Prop :=
  ∀ (N T : ℕ) (ℓ : ℕ → Fin N → ℝ),
    2 ≤ N → 1 ≤ T →
    (∀ (t : ℕ) (i : Fin N), 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
    let η : ℝ := Real.sqrt ((8 * Real.log (N : ℝ)) / (T : ℝ))
    let w : ℕ → Fin N → ℝ := fun t i => Real.exp (-η * ∑ s ∈ Finset.range t, ℓ s i)
    ∀ i_star : Fin N,
      (∑ t ∈ Finset.range T, ((∑ i : Fin N, w t i * ℓ t i) / (∑ i : Fin N, w t i))) -
        (∑ t ∈ Finset.range T, ℓ t i_star) ≤
      Real.sqrt ((1 / 2 : ℝ) * (T : ℝ) * Real.log (N : ℝ))

/- @donor: finite-hoeffding-weighted-exponential | Convert Mathlib's Hoeffding lemma into a normalized finite weighted exponential inequality. -/
private theorem weighted_hoeffding {I : Type*} [Fintype I] (p x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp₁ : (∑ i, p i) = 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (a : ℝ) :
    (∑ i, p i * Real.exp (a * x i)) ≤ Real.exp (a * (∑ i, p i * x i) + a^2/8) := by
  classical
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  let μ : MeasureTheory.Measure I :=
    MeasureTheory.Measure.sum (fun i => ENNReal.ofReal (p i) • MeasureTheory.Measure.dirac i)
  haveI : MeasureTheory.IsProbabilityMeasure μ := ⟨by
    simp only [μ, MeasureTheory.Measure.sum_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hp₁,
      ENNReal.ofReal_one]⟩
  have hint (f : I → ℝ) :
      (∫ i, f i ∂μ) = ∑ i, p i * f i := by
    rw [MeasureTheory.integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simp [tsum_fintype, ENNReal.toReal_ofReal, hp, smul_eq_mul]
  have hm : AEMeasurable x μ := (show Measurable x from fun _ _ => trivial).aemeasurable
  have hmem : ∀ᵐ i ∂μ, x i ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall hx
  have hh := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hmem).mgf_le a
  let avg := ∑ i, p i * x i
  have hμ : (∫ i, x i ∂μ) = avg := hint x
  have hc : (∑ i, p i * Real.exp (a*(x i - avg))) ≤ Real.exp (a^2/8) := by
    unfold ProbabilityTheory.mgf at hh
    rw [hμ, hint] at hh
    convert hh using 1 <;> norm_num <;> ring
  calc
    _ = Real.exp (a*avg) * (∑ i, p i * Real.exp (a*(x i-avg))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, mul_comm (Real.exp _) (p i), mul_assoc, ← Real.exp_add]
      ring_nf
    _ ≤ Real.exp (a*avg) * Real.exp (a^2/8) :=
      mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

example (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (a : ℝ) :
    Real.exp (a*x) ≤ Real.exp (a*x+a^2/8) := by
  simpa using weighted_hoeffding (I := Fin 1) (fun _ => 1) (fun _ => x)
    (fun _ => zero_le_one) (by simp) (fun _ => hx) a
/- @end_donor -/

theorem target_theorem : target_conjecture := by
  classical
  intro N T ℓ hN hT hℓ
  dsimp only
  let η : ℝ := Real.sqrt ((8 * Real.log (N : ℝ)) / (T : ℝ))
  let w : ℕ → Fin N → ℝ := fun t i => Real.exp (-η * ∑ s ∈ Finset.range t, ℓ s i)
  let Z t := ∑ i, w t i
  let L t := (∑ i, w t i * ℓ t i) / Z t
  intro best
  change (∑ t ∈ Finset.range T, L t) - (∑ t ∈ Finset.range T, ℓ t best) ≤
    Real.sqrt ((1 / 2 : ℝ) * (T : ℝ) * Real.log (N : ℝ))
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hln : 0 < Real.log (N : ℝ) := Real.log_pos hn
  have hηarg : 0 < 8 * Real.log (N : ℝ) / (T : ℝ) := by positivity
  have hη : 0 < η := Real.sqrt_pos.2 hηarg
  have hηsq : η^2 = 8*Real.log (N : ℝ)/(T : ℝ) := Real.sq_sqrt hηarg.le
  have hZ (t : ℕ) : 0 < Z t := by
    dsimp [Z]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨best, Finset.mem_univ _⟩
  have hnext (t : ℕ) : Real.log (Z (t+1)) - Real.log (Z t) ≤ -η * L t + η^2/8 := by
    let p (i : Fin N) := w t i / Z t
    have hp (i : Fin N) : 0 ≤ p i := div_nonneg (Real.exp_pos _).le (hZ t).le
    have hprob : (∑ i, p i) = 1 := by
      dsimp only [p]
      rw [← Finset.sum_div]
      exact div_self (hZ t).ne'
    have hmean : (∑ i, p i * ℓ t i) = L t := by
      dsimp only [p,L]
      simp_rw [div_mul_eq_mul_div]
      exact (Finset.sum_div _ _ _).symm
    have hrecur (i : Fin N) : w (t+1) i = w t i * Real.exp (-η * ℓ t i) := by
      simp only [w, Finset.sum_range_succ, mul_add, Real.exp_add]
    have haz : Z (t+1) / Z t = ∑ i, p i * Real.exp (-η * ℓ t i) := by
      dsimp only [Z,p]
      simp_rw [hrecur, div_mul_eq_mul_div]
      exact Finset.sum_div _ _ _
    have hh := weighted_hoeffding p (ℓ t) hp hprob (hℓ t) (-η)
    rw [hmean, ← haz, neg_sq] at hh
    have hlog := Real.log_le_log (div_pos (hZ (t+1)) (hZ t)) hh
    simpa only [Real.log_div (hZ (t+1)).ne' (hZ t).ne', Real.log_exp] using hlog
  have htel (n : ℕ) : (∑ t ∈ Finset.range n, (Real.log (Z (t+1)) - Real.log (Z t))) =
      Real.log (Z n) - Real.log (Z 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hZ0 : Z 0 = (N : ℝ) := by simp [Z,w]
  have hbest : -η * (∑ t ∈ Finset.range T, ℓ t best) ≤ Real.log (Z T) := by
    have h := Finset.single_le_sum (f := w T)
      (fun i _ => (Real.exp_pos (-η * ∑ t ∈ Finset.range T, ℓ t i)).le) (Finset.mem_univ best)
    have hh := Real.log_le_log (Real.exp_pos (-η * ∑ t ∈ Finset.range T, ℓ t best)) h
    simpa only [w, Real.log_exp] using hh
  have hsum := Finset.sum_le_sum (s := Finset.range T) (fun t _ => hnext t)
  rw [htel, hZ0, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hre : (T : ℝ) * (η^2/8) = Real.log N := by
    rw [hηsq]
    field_simp [ht.ne']
    <;> ring
  have hscale : η * Real.sqrt ((1/2 : ℝ) * (T : ℝ) * Real.log (N : ℝ)) = 2*Real.log N := by
    dsimp [η]
    rw [← Real.sqrt_mul hηarg.le]
    have harg : 8 * Real.log (N : ℝ) / (T : ℝ) *
        ((1/2 : ℝ) * (T : ℝ) * Real.log (N : ℝ)) = (2*Real.log (N : ℝ))^2 := by
      field_simp [ht.ne']
      <;> ring
    rw [harg, Real.sqrt_sq (by positivity)]
  apply le_of_mul_le_mul_left _ hη
  rw [hscale,mul_sub]
  linarith only [hsum, hbest, hre]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
