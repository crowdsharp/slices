/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-differential-privacy-composition`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-differential-privacy-composition/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Differential Privacy Adaptive Composition & Post-Processing Closure (`summit-differential-privacy-composition`):
    Decomposed into Markov post-processing immunity + capped-ratio coupling: (ε₁, δ₁)-DP followed by adaptive (ε₂, δ₂)-DP is (ε₁ + ε₂, δ₁ + δ₂)-DP.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-differential-privacy-composition/`. -/
def target_conjecture : Prop :=
  ∀ (Y₁ Y₂ : ℕ) (ε₁ δ₁ ε₂ δ₂ : ℝ)
    (M₁ M₁' : Fin Y₁ → ℝ) (M₂ M₂' : Fin Y₁ → Fin Y₂ → ℝ),
    0 ≤ ε₁ → 0 ≤ δ₁ → 0 ≤ ε₂ → 0 ≤ δ₂ →
    (∀ y₁ : Fin Y₁, 0 ≤ M₁ y₁ ∧ 0 ≤ M₁' y₁) →
    (∑ y₁ : Fin Y₁, M₁ y₁ = 1) → (∑ y₁ : Fin Y₁, M₁' y₁ = 1) →
    (∀ (y₁ : Fin Y₁) (y₂ : Fin Y₂), 0 ≤ M₂ y₁ y₂ ∧ 0 ≤ M₂' y₁ y₂) →
    (∀ y₁ : Fin Y₁, (∑ y₂ : Fin Y₂, M₂ y₁ y₂ = 1) ∧ (∑ y₂ : Fin Y₂, M₂' y₁ y₂ = 1)) →
    (∀ S₁ : Finset (Fin Y₁), (∑ y₁ ∈ S₁, M₁ y₁) ≤ Real.exp ε₁ * (∑ y₁ ∈ S₁, M₁' y₁) + δ₁) →
    (∀ (y₁ : Fin Y₁) (S₂ : Finset (Fin Y₂)), (∑ y₂ ∈ S₂, M₂ y₁ y₂) ≤ Real.exp ε₂ * (∑ y₂ ∈ S₂, M₂' y₁ y₂) + δ₂) →
    ∀ E : Finset (Fin Y₁ × Fin Y₂),
      (∑ p ∈ E, M₁ p.1 * M₂ p.1 p.2) ≤
        Real.exp (ε₁ + ε₂) * (∑ p ∈ E, M₁' p.1 * M₂' p.1 p.2) + δ₁ + δ₂

/- @donor: finite-capped-mass-deficit | Eventwise bounds control the mass trimmed by a pointwise cap. -/
private theorem capped_mass_deficit {α : Type*} [Fintype α] (p q w : α → ℝ) (a δ : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (h : ∀ s : Finset α, (∑ i ∈ s, p i) ≤ a * (∑ i ∈ s, q i) + δ) :
    (∑ i, (p i - min (p i) (a * q i)) * w i) ≤ δ := by
  classical
  let s : Finset α := Finset.univ.filter (fun i => a * q i < p i)
  calc
    _ ≤ ∑ i, (p i - min (p i) (a * q i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (sub_nonneg.mpr (min_le_left ..)) (hw i).2
    _ = ∑ i ∈ s, (p i - a * q i) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : a * q i < p i
      · simp [hi, min_eq_right hi.le]
      · simp [hi, min_eq_left (le_of_not_gt hi)]
    _ ≤ δ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith only [h s]

example (p q : Fin 2 → ℝ) (a δ : ℝ)
    (h : ∀ s : Finset (Fin 2), (∑ i ∈ s, p i) ≤ a * (∑ i ∈ s, q i) + δ) :
    (∑ i, (p i - min (p i) (a * q i))) ≤ δ := by
  simpa using capped_mass_deficit p q (fun _ => 1) a δ (fun _ => ⟨zero_le_one, le_rfl⟩) h
/- @end_donor -/

theorem target_theorem : target_conjecture := by
  classical
  intro Y₁ Y₂ ε₁ δ₁ ε₂ δ₂ M₁ M₁' M₂ M₂' _ _ _ hδ₂ h₁ hmass _ h₂ hmass₂ hdp₁ hdp₂ E
  let a := Real.exp ε₁
  let b := Real.exp ε₂
  let m i := min (M₁ i) (a * M₁' i)
  let S (i : Fin Y₁) : Finset (Fin Y₂) := Finset.univ.filter (fun j => (i,j) ∈ E)
  let u i := ∑ j ∈ S i, M₂ i j
  let v i := ∑ j ∈ S i, M₂' i j
  have huv i : 0 ≤ u i ∧ u i ≤ 1 :=
    ⟨Finset.sum_nonneg (fun j _ => (h₂ i j).1), by
      rw [← (hmass₂ i).1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (h₂ i j).1)⟩
  have hv i : 0 ≤ v i := Finset.sum_nonneg (fun j _ => (h₂ i j).2)
  have hm i : 0 ≤ m i :=
    le_min (h₁ i).1 (mul_nonneg (Real.exp_pos _).le (h₁ i).2)
  have hm_sum : (∑ i, m i) ≤ 1 := by
    rw [← hmass]
    exact Finset.sum_le_sum (fun i _ => min_le_left ..)
  have hp : (∑ i, M₁ i * u i) ≤ (∑ i, m i * u i) + δ₁ := by
    have h := capped_mass_deficit M₁ M₁' u a δ₁ huv hdp₁
    simp_rw [sub_mul, Finset.sum_sub_distrib] at h
    linarith only [h]
  have hjoint (P : Fin Y₁ → ℝ) (Q : Fin Y₁ → Fin Y₂ → ℝ) :
      (∑ p ∈ E, P p.1 * Q p.1 p.2) = ∑ i, P i * (∑ j ∈ S i, Q i j) := by
    classical
    have hE : Finset.univ.filter (fun p => p ∈ E) = E := by ext p; simp
    conv_lhs => rw [← hE, Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [S]
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hjoint M₁ M₂, hjoint M₁' M₂', Real.exp_add]
  change (∑ i, M₁ i * u i) ≤ a*b*(∑ i, M₁' i * v i) + δ₁ + δ₂
  have hrow : (∑ i, m i * u i) ≤ (∑ i, m i * (b * v i + δ₂)) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdp₂ i (S i)) (hm i))
  have hmain : (∑ i, m i * (b * v i)) ≤ a*b*(∑ i, M₁' i * v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      m i * (b * v i) ≤ (a * M₁' i) * (b * v i) :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (mul_nonneg (Real.exp_pos _).le (hv i))
      _ = _ := by ring
  have herr : (∑ i, m i * δ₂) ≤ δ₂ := by
    rw [← Finset.sum_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm_sum hδ₂
  simp_rw [mul_add, Finset.sum_add_distrib] at hrow
  linarith only [hp, hrow, hmain, herr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
