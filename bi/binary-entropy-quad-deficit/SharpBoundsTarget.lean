/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BinaryEntropyQuadDeficitBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BinaryEntropyQuadDeficitBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/binary-entropy-quad-deficit/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Binary Entropy Quadratic Deficit Constant C · (p − 1/2)² ≤ ln 2 − h₂(p) (`binary-entropy-quad-deficit`):
    Sharp quadratic deficit constant C = 2 in ln 2 − h₂(p) ≥ 2(p − 1/2)². -/
def BinaryEntropyQuadDeficitBound (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    C * ((p - (1 / 2 : ℝ)) ^ 2) ≤ Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)

private theorem entropyDeficit (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    2 * (p - (1 / 2 : ℝ)) ^ 2 ≤
      Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
  let F (q : ℝ) := Real.binEntropy q + 2 * (q - 1 / 2) ^ 2
  let F' (q : ℝ) := Real.log (1 - q) - Real.log q + 4 * (q - 1 / 2)
  let F'' (q : ℝ) := -(1 - q)⁻¹ - q⁻¹ + 4
  have hF : ConcaveOn ℝ (Set.Ioo 0 1) F := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := F') (f'' := F'')
      (convex_Ioo 0 1)
    · exact (Real.binEntropy_continuous.add (by fun_prop)).continuousOn
    · intro q hq
      rw [isOpen_Ioo.interior_eq] at hq
      have hq₀ : q ≠ 0 := hq.1.ne'
      have hd := (Real.hasDerivAt_binEntropy hq₀ hq.2.ne).add
        ((((hasDerivAt_id q).sub_const (1 / 2 : ℝ)).pow 2).const_mul 2)
      apply HasDerivAt.hasDerivWithinAt
      convert hd using 1
      · rfl
      · simp [F']; ring
    · intro q hq
      rw [isOpen_Ioo.interior_eq] at hq
      have hq₀ : q ≠ 0 := hq.1.ne'
      have hq₁ : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
      have hd := (((Real.hasDerivAt_log hq₁).comp q ((hasDerivAt_id q).const_sub 1)).sub
          (Real.hasDerivAt_log hq₀)).add (((hasDerivAt_id q).sub_const (1 / 2 : ℝ)).const_mul 4)
      apply HasDerivAt.hasDerivWithinAt
      convert hd using 1
      · rfl
      · simp [F'']
    · intro q hq
      rw [isOpen_Ioo.interior_eq] at hq
      have h₀ : 0 < q := hq.1
      have h₁ : 0 < 1 - q := sub_pos.mpr hq.2
      dsimp [F'']
      field_simp [h₀, h₁]
      nlinarith [sq_nonneg (2*q - 1)]
  have hsym : F (1 - p) = F p := by
    dsimp [F]
    rw [Real.binEntropy_one_sub]
    ring
  have h := hF.2 (show p ∈ Set.Ioo (0 : ℝ) 1 from ⟨hp, hp'⟩)
    (show 1 - p ∈ Set.Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, hsym] at h
  have hmid : (1 / 2 : ℝ) * p + (1 / 2 : ℝ) * (1 - p) = 1 / 2 := by ring
  rw [hmid] at h
  have hv : F (1 / 2) = Real.log 2 := by
    simp [F, one_div, Real.binEntropy_two_inv]
  rw [hv] at h
  have hb : Real.binEntropy p = - (p * Real.log p) - (1 - p) * Real.log (1 - p) := by
    simp only [Real.binEntropy, Real.log_inv, mul_neg]
    ring
  dsimp [F] at h
  rw [hb] at h
  linarith

theorem target_bound : BinaryEntropyQuadDeficitBound 2 := by
  exact entropyDeficit

theorem coefficient_ceiling (C : ℝ) (h : BinaryEntropyQuadDeficitBound C) : C ≤ 2 := by
  by_contra! hC
  let F (q : ℝ) := Real.binEntropy q + C * (q - 1 / 2) ^ 2
  let F' (q : ℝ) := Real.log (1 - q) - Real.log q + 2 * C * (q - 1 / 2)
  let F'' (q : ℝ) := -(1 - q)⁻¹ - q⁻¹ + 2 * C
  have hd (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F (F' q) q := by
    have hd := (Real.hasDerivAt_binEntropy hq.1.ne' hq.2.ne).add
      ((((hasDerivAt_id q).sub_const (1 / 2 : ℝ)).pow 2).const_mul C)
    convert hd using 1
    · rfl
    · simp [F']; ring
  have hdd (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt F' (F'' q) q := by
    have hq₁ : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
    have hd := (((Real.hasDerivAt_log hq₁).comp q ((hasDerivAt_id q).const_sub 1)).sub
        (Real.hasDerivAt_log hq.1.ne')).add
          (((hasDerivAt_id q).sub_const (1 / 2 : ℝ)).const_mul (2 * C))
    convert hd using 1
    · rfl
    · simp [F'']
  have hc : ContinuousAt F'' (1 / 2) := by dsimp [F'']; fun_prop (disch := norm_num)
  have hpos : 0 < F'' (1 / 2) := by norm_num [F'']; linarith
  have hev := (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) (1 / 2)).eventually_lt hc hpos
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hev
  let d : ℝ := min (ε / 2) (1 / 4)
  have hd₀ : 0 < d := lt_min (by linarith) (by norm_num)
  have hd₁ : d ≤ 1 / 4 := min_le_right _ _
  have hd₂ : d < ε := (min_le_left _ _).trans_lt (by linarith)
  let S := Set.Ioo ((1 / 2 : ℝ) - d) (1 / 2 + d)
  have subS (q : ℝ) (hq : q ∈ S) : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by have := hq.1; linarith,
     by have := hq.2; linarith⟩
  have diffEq : Set.EqOn (deriv F) F' (Set.Ioo (0 : ℝ) 1) :=
    fun q hq => (hd q hq).deriv
  have hcv : StrictConvexOn ℝ S F := by
    apply strictConvexOn_of_deriv2_pos (convex_Ioo _ _)
      ((Real.binEntropy_continuous.add (by fun_prop)).continuousOn)
    intro q hq
    have hqS : q ∈ S := interior_subset hq
    have hmem : ∀ᶠ r in nhds q, r ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds (subS q hqS)
    have heq : deriv F =ᶠ[nhds q] F' := hmem.mono fun _ hr => diffEq hr
    have ha : |q - 1 / 2| < ε := by
      have ha₁ := hqS.1
      have ha₂ := hqS.2
      change 1 / 2 - d < q at ha₁
      change q < 1 / 2 + d at ha₂
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    change 0 < deriv (deriv F) q
    rw [heq.deriv_eq, (hdd q (subS q hqS)).deriv]
    exact he (by simpa only [Real.dist_eq] using ha)
  let q : ℝ := 1 / 2 + d / 2
  have hq : q ∈ S := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq' : 1 - q ∈ S := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hs : F (1 - q) = F q := by
    dsimp [F]
    rw [Real.binEntropy_one_sub]
    ring
  have hv : F (1 / 2) = Real.log 2 := by simp [F, one_div, Real.binEntropy_two_inv]
  have hmid : (1 / 2 : ℝ) * q + (1 / 2 : ℝ) * (1 - q) = 1 / 2 := by ring
  have ht := hcv.2 hq hq' (show q ≠ 1 - q from by dsimp [q]; intro hh; linarith)
    (show 0 < (1 / 2 : ℝ) by norm_num) (show 0 < (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, hmid, hv, hs] at ht
  have hbound := h q (subS q hq).1 (subS q hq).2
  dsimp [F] at ht
  simp only [Real.binEntropy, Real.log_inv, mul_neg] at ht
  linarith

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
