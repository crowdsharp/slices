module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

private noncomputable def diskCost (a b : ℂ) (w : ℝ) : ℝ :=
  (1 - (a * starRingEnd ℂ b).re) / w

private theorem diskDecomposition (a b : ℂ) (w : ℝ) (hw : 0 < w) :
    2*w*diskCost a b w = ‖a-b‖^2 + (1-‖a‖^2) + (1-‖b‖^2) := by
  unfold diskCost
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp [hw.ne']; ring

private theorem diskDefect {a : ℂ} (ha : ‖a‖ ≤ 1) : 0 ≤ 1 - ‖a‖^2 := by
  have h : ‖a‖^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg a) ha 2
  linarith only [h]

private theorem diskCostNonneg {a b : ℂ} {w : ℝ} (hw : 0 < w) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    0 ≤ diskCost a b w := by
  have h := diskDecomposition a b w hw
  by_contra! hc
  have hneg := mul_neg_of_pos_of_neg (show 0 < 2*w by positivity) hc
  linarith only [hneg,h,diskDefect ha,diskDefect hb,sq_nonneg ‖a-b‖]

private theorem diskStep {a b c : ℂ} {w : ℝ} (hw : 0 < w)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    diskCost a c w ≤ diskCost a b w + diskCost b c w +
      2 * (Real.sqrt (diskCost a b w) * Real.sqrt (diskCost b c w)) := by
  have hAB := diskDecomposition a b w hw
  have hBC := diskDecomposition b c w hw
  have hAC := diskDecomposition a c w hw
  have hSAB := Real.sq_sqrt (diskCostNonneg hw ha hb)
  have hSBC := Real.sq_sqrt (diskCostNonneg hw hb hc)
  have hNorm := norm_sub_le_norm_sub_add_norm_sub a b c
  have hNormSq := pow_le_pow_left₀ (norm_nonneg (a-c)) hNorm 2
  have hab : ‖a-b‖^2 ≤ 2*w*(Real.sqrt (diskCost a b w))^2 := by
    rw [hSAB,hAB]
    linarith only [diskDefect ha,diskDefect hb]
  have hbc : ‖b-c‖^2 ≤ 2*w*(Real.sqrt (diskCost b c w))^2 := by
    rw [hSBC,hBC]
    linarith only [diskDefect hb,diskDefect hc]
  have hcross : ‖a-b‖ * ‖b-c‖ ≤
      2*w*(Real.sqrt (diskCost a b w) * Real.sqrt (diskCost b c w)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = ‖a-b‖^2 * ‖b-c‖^2 := by ring
      _ ≤ (2*w*(Real.sqrt (diskCost a b w))^2)*(2*w*(Real.sqrt (diskCost b c w))^2) :=
        mul_le_mul hab hbc (sq_nonneg _) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < 2*w by positivity)
  nlinarith only [hNormSq,hAB,hBC,hAC,hcross,diskDefect hb]

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22PretentiousTriangleIneqBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22PretentiousTriangleIneqBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b22-pretentious-triangle-ineq/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Granville–Soundararajan pretentious distance triangle inequality
    for complex unit-disk functions `f, g, h : ℕ → ℂ` (`C = 1` exact). -/
def B22PretentiousTriangleIneqBound (C : ℝ) : Prop :=
  let dist : (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℝ := fun u v N =>
    Real.sqrt (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      (1 - (u p * starRingEnd ℂ (v p)).re) / (p : ℝ))
  ∀ (N : ℕ) (f g h : ℕ → ℂ),
    (∀ p, ‖f p‖ ≤ 1) → (∀ p, ‖g p‖ ≤ 1) → (∀ p, ‖h p‖ ≤ 1) →
    dist f h N ≤ C * (dist f g N + dist g h N)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : B22PretentiousTriangleIneqBound (1) := by
  unfold B22PretentiousTriangleIneqBound
  dsimp only
  intro N f g h hf hg hh
  simp only [one_mul]
  let s := (Finset.Icc 2 N).filter Nat.Prime
  have hw (p : ℕ) (hp : p ∈ s) : 0 < (p:ℝ) := by
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  let A (p : ℕ) := diskCost (f p) (g p) (p:ℝ)
  let B (p : ℕ) := diskCost (g p) (h p) (p:ℝ)
  let D (p : ℕ) := diskCost (f p) (h p) (p:ℝ)
  change Real.sqrt (∑ p ∈ s, D p) ≤ Real.sqrt (∑ p ∈ s, A p) + Real.sqrt (∑ p ∈ s, B p)
  have hA (p : ℕ) (hp : p ∈ s) : 0 ≤ A p := diskCostNonneg (hw p hp) (hf p) (hg p)
  have hB (p : ℕ) (hp : p ∈ s) : 0 ≤ B p := diskCostNonneg (hw p hp) (hg p) (hh p)
  have hD (p : ℕ) (hp : p ∈ s) : 0 ≤ D p := diskCostNonneg (hw p hp) (hf p) (hh p)
  have hsumA : 0 ≤ ∑ p ∈ s, A p := Finset.sum_nonneg hA
  have hsumB : 0 ≤ ∑ p ∈ s, B p := Finset.sum_nonneg hB
  have hsumD : 0 ≤ ∑ p ∈ s, D p := Finset.sum_nonneg hD
  have hAeq : (∑ p ∈ s, (Real.sqrt (A p))^2) = ∑ p ∈ s, A p :=
    Finset.sum_congr rfl (fun p hp => Real.sq_sqrt (hA p hp))
  have hBeq : (∑ p ∈ s, (Real.sqrt (B p))^2) = ∑ p ∈ s, B p :=
    Finset.sum_congr rfl (fun p hp => Real.sq_sqrt (hB p hp))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun p => Real.sqrt (A p)) (fun p => Real.sqrt (B p))
  rw [hAeq,hBeq] at hcs
  have hcross : (∑ p ∈ s, Real.sqrt (A p) * Real.sqrt (B p)) ≤
      Real.sqrt (∑ p ∈ s, A p) * Real.sqrt (∑ p ∈ s, B p) := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun p _ => by positivity)) (by positivity)).mp
    simpa only [mul_pow,Real.sq_sqrt hsumA,Real.sq_sqrt hsumB] using hcs
  have hsteps := Finset.sum_le_sum (s:=s) (fun p hp => diskStep (hw p hp) (hf p) (hg p) (hh p))
  change (∑ p ∈ s, D p) ≤ ∑ p ∈ s, (A p + B p + 2*(Real.sqrt (A p) * Real.sqrt (B p))) at hsteps
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsteps
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hsumD]
  nlinarith only [hsteps,hcross,Real.sq_sqrt hsumA,Real.sq_sqrt hsumB]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
