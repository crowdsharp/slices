import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-paley-zygmund-shifted-m2-19d2-th-1d6/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-paley-zygmund-shifted-m2-19d2-th-1d6` — Probability · Shifted Paley–Zygmund Anti-Concentration):
    Shifted Paley–Zygmund Anti-Concentration Floor (θ = 1/6, Second Moment M₂ = 19/2).
    Petrov's (2007) exact shifted Paley–Zygmund lower bound (1−θ)²/(M₂−2θ+θ²) = 25/331 at θ = 1/6, M₂ = 19/2, strictly improving classical Paley–Zygmund (1−θ)²/M₂ = 25/342. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ ((19 : ℝ) / (2 : ℝ)) →
    C ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / (6 : ℝ)) < x i), w i)

theorem target_bound : target_pred (25/331) := by
  intro n w x hw hmass hmean hsecond
  let S := Finset.univ.filter (fun i : Fin n => (1/6 : ℝ) < x i)
  let r (i : Fin n) := w i * (x i - (1/6 : ℝ))
  let E (i : Fin n) := w i * (x i - (1/6 : ℝ))^2
  have hrall : (∑ i : Fin n, r i) = (5/6 : ℝ) := by
    simp only [r, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean, hmass, one_mul]
    norm_num
  have hr : (5/6 : ℝ) ≤ ∑ i ∈ S, r i := by
    rw [← hrall]
    apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.filter_subset _ _)
    intro i hi hn
    exact mul_nonpos_of_nonneg_of_nonpos (hw i)
      (sub_nonpos.mpr (le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩))))
  have hE (i : Fin n) : 0 ≤ E i := mul_nonneg (hw i) (sq_nonneg _)
  have hEtot : (∑ i : Fin n, E i) ≤ (331/36 : ℝ) := by
    calc
      _ = ∑ i : Fin n, (w i * (x i)^2 + (-(1/3 : ℝ)) * (w i * x i) + w i * (1/36 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [E]
        ring
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmass, hmean, mul_one, one_mul]
        linarith only [hsecond]
  have hEbound : (∑ i ∈ S, E i) ≤ (331/36 : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hE i)).trans hEtot
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := r) (f := E) (g := w)
    (fun i _ => hE i) (fun i _ => hw i) (fun i _ => by dsimp only [r,E]; apply le_of_eq; ring)
  have hsquare : ((5/6 : ℝ))^2 ≤ (∑ i ∈ S, r i)^2 :=
    pow_le_pow_left₀ (by norm_num) hr 2
  have hmul := mul_le_mul_of_nonneg_right hEbound (Finset.sum_nonneg (s := S) (fun i _ => hw i))
  change (25/331 : ℝ) ≤ ∑ i ∈ S, w i
  linarith only [hsquare.trans hc |>.trans hmul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
