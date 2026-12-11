import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ZetaValues

set_option maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false

-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.Basic
section ImportedBV43
open scoped ComplexConjugate
open Finset Matrix

noncomputable section

namespace BoundedGaps.Maynard

/-- The exact off-diagonal expression in Montgomery--Vaughan Theorem 1,
equation (1.2). Real lifts are retained; only the later separation hypothesis
uses their images in `UnitAddCircle` (SEM-447). -/
noncomputable def cosecantBilinearForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    u r * star (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

namespace CosecantHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! The matrix and row conventions below are those of equations (3.1)--(3.9):
`K r s = csc (pi (x r - x s))` off the diagonal and `H = I • K`.
-/

def cosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun r s =>
  if r = s then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

def hermitianCosecantKernel (x : ι → ℝ) : Matrix ι ι ℂ :=
  Complex.I • cosecantKernel x

def sourceRowSum (x : ι → ℝ) (u : ι → ℂ) (s : ι) : ℂ :=
  ∑ r ∈ Finset.univ.erase s,
    u r * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

omit [Fintype ι] in
lemma cosecantKernel_diag (x : ι → ℝ) (r : ι) : cosecantKernel x r r = 0 := by
  simp [cosecantKernel]

omit [Fintype ι] in
lemma cosecantKernel_swap (x : ι → ℝ) (r s : ι) :
    cosecantKernel x s r = -cosecantKernel x r s := by
  by_cases hrs : r = s
  · subst s
    simp [cosecantKernel]
  · rw [cosecantKernel, cosecantKernel, if_neg hrs, if_neg (Ne.symm hrs)]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
    norm_cast

omit [Fintype ι] in
lemma star_cosecantKernel (x : ι → ℝ) (r s : ι) :
    star (cosecantKernel x r s) = cosecantKernel x r s := by
  by_cases hrs : r = s
  · subst s
    simp [cosecantKernel]
  · rw [cosecantKernel, if_neg hrs]
    exact Complex.conj_ofReal _

omit [Fintype ι] in
lemma hermitianCosecantKernel_isHermitian (x : ι → ℝ) :
    (hermitianCosecantKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro r s
  change star (Complex.I * (cosecantKernel x) s r) =
    Complex.I * (cosecantKernel x) r s
  calc
    star (Complex.I * (cosecantKernel x) s r) =
        star Complex.I * star ((cosecantKernel x) s r) := by rw [star_mul']
    _ = (-Complex.I) * (cosecantKernel x) s r := by
      rw [show star Complex.I = -Complex.I by exact Complex.conj_I,
        star_cosecantKernel]
    _ = (-Complex.I) * (-(cosecantKernel x) r s) := by
      rw [cosecantKernel_swap]
    _ = Complex.I * (cosecantKernel x) r s := by ring

lemma sourceRowSum_eq_neg_mulVec (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    sourceRowSum x u s = -(cosecantKernel x *ᵥ u) s := by
  have hdiag : (cosecantKernel x) s s * u s = 0 := by
    rw [cosecantKernel_diag, zero_mul]
  have hsum :
      ∑ i ∈ Finset.univ.erase s, (cosecantKernel x) s i * u i =
        ∑ i, (cosecantKernel x) s i * u i :=
    Finset.sum_erase Finset.univ hdiag
  rw [sourceRowSum, mulVec, dotProduct, ← hsum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [show (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) =
      (cosecantKernel x) r s by simp [cosecantKernel, hrs]]
  rw [cosecantKernel_swap]
  ring

lemma sourceRowSum_of_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : hermitianCosecantKernel x *ᵥ u = (μ : ℂ) • u) (s : ι) :
    sourceRowSum x u s = Complex.I * μ * u s := by
  have hs := congr_fun hu s
  rw [sourceRowSum_eq_neg_mulVec]
  have hs' : Complex.I * (cosecantKernel x *ᵥ u) s = (μ : ℂ) * u s := by
    simpa only [hermitianCosecantKernel, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      using hs
  calc
    -(cosecantKernel x *ᵥ u) s =
        Complex.I * (Complex.I * (cosecantKernel x *ᵥ u) s) := by
          rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    _ = Complex.I * ((μ : ℂ) * u s) := by rw [hs']
    _ = Complex.I * μ * u s := by ring

/-! Exposing this finite reindexing lemma keeps all erase conventions explicit
for the source-cancellation module; no diagonal term is hidden by notation.
-/
lemma sum_erase_eq_sum_ite (a : ι) (f : ι → ℂ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩

lemma cosecantBilinearForm_eq_sum_star_mul_sourceRowSum
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u = ∑ s, star (u s) * sourceRowSum x u s := by
  simp_rw [cosecantBilinearForm, sourceRowSum, Finset.mul_sum,
    sum_erase_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hrs : r = s
  · subst s
    simp
  · simp [hrs, Ne.symm hrs]
    ring

end CosecantHilbert

end BoundedGaps.Maynard
end
end ImportedBV43



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.FiniteExpansion
section ImportedBV44
/-!
# Finite Montgomery--Vaughan expansion

This file formalizes the finite square expansion through equation (3.5) and states the
trigonometric identity (3.6) used in Montgomery--Vaughan's sharp cosecant Hilbert inequality.
-/

open scoped ComplexConjugate
open Finset Matrix

noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section SourceCancellation

/-- The row inside the absolute square on the right side of (3.3). -/
def conjugateCosecantRow (x : ι → ℝ) (u : ι → ℂ) (r : ι) : ℂ :=
  ∑ s ∈ Finset.univ.erase r,
    star (u s) * (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)

/-- The expanded diagonal contribution `S_1` from (3.4), in row-first order. -/
def montgomeryVaughanS1 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    star (u s) * u s *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) ^ 2

/-- The expanded off-diagonal contribution `S_2` from (3.5).
The inner erase makes `r`, `s`, and `t` pairwise distinct. -/
def montgomeryVaughanS2 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)

/-- The equality part of (3.3): expansion of the sum of squared row norms. -/
lemma cauchyEnergy_eq_S1_add_S2 (x : ι → ℝ) (u : ι → ℂ) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) =
      montgomeryVaughanS1 x u + montgomeryVaughanS2 x u := by
  rw [montgomeryVaughanS1, montgomeryVaughanS2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_add_distrib]
  rw [conjugateCosecantRow, Complex.normSq_eq_conj_mul_self]
  rw [mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  simp_rw [starRingEnd_apply, star_star]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  have hsmem : s ∈ Finset.univ.erase r := hs
  rw [← Finset.sum_erase_add (Finset.univ.erase r)
    (fun t =>
      star (u s) *
        ↑(Real.sin (Real.pi * (x r - x s)))⁻¹ *
        (u t * ↑(Real.sin (Real.pi * (x r - x t)))⁻¹)) hsmem]
  ring_nf

lemma offDiagonal_sum_comm (f : ι → ι → ℂ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  simp_rw [sum_erase_eq_sum_ite]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]

omit [Fintype ι] in
private lemma bv44_sum_erase_eq_sum_ite_on (S : Finset ι) (a : ι) (f : ι → ℂ) :
    ∑ b ∈ S.erase a, f b = ∑ b ∈ S, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩

omit [Fintype ι] in
lemma offDiagonal_sum_comm_on (S : Finset ι) (f : ι → ι → ℂ) :
    (∑ s ∈ S, ∑ r ∈ S.erase s, f s r) =
      ∑ r ∈ S, ∑ s ∈ S.erase r, f s r := by
  simp_rw [bv44_sum_erase_eq_sum_ite_on]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]

/-- The cotangent factor occurring in (3.6)--(3.9). -/
def cotangentPiDiff (x : ι → ℝ) (r s : ι) : ℝ :=
  Real.cos (Real.pi * (x r - x s)) *
    (Real.sin (Real.pi * (x r - x s)))⁻¹

/-- Equation (3.6), isolated as the precise trigonometric input to the finite algebra. -/
def CosecantCotangentIdentity (x : ι → ℝ) : Prop :=
  ∀ r s t, r ≠ s → r ≠ t → s ≠ t →
    (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))

end SourceCancellation

end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV44



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.FiniteCancellation
section ImportedBV45
/-!
# Finite Montgomery--Vaughan cancellation

This file formalizes the `S_3`, `S_4`, and `S_5` cancellation in equations (3.7)--(3.9) of
Montgomery--Vaughan's proof of the sharp cosecant Hilbert inequality.
-/

open scoped ComplexConjugate
open Finset Matrix

noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section SourceCancellation

private def bv45_montgomeryVaughanA (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)

private def bv45_montgomeryVaughanB (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ r, ∑ s ∈ Finset.univ.erase r,
    ∑ t ∈ (Finset.univ.erase r).erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)

lemma montgomeryVaughanS2_eq_A_sub_B
    (x : ι → ℝ) (u : ι → ℂ) (htrig : CosecantCotangentIdentity x) :
    montgomeryVaughanS2 x u =
      bv45_montgomeryVaughanA x u - bv45_montgomeryVaughanB x u := by
  rw [montgomeryVaughanS2, bv45_montgomeryVaughanA, bv45_montgomeryVaughanB,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  have htr : t ≠ r := by
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
  have hts : t ≠ s := Finset.ne_of_mem_erase ht
  have hi := htrig r s t hrs (Ne.symm htr) (Ne.symm hts)
  calc
    star (u s) * u t *
        (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) =
      (star (u s) * u t) *
        ((((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
        (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ)) := by ring
    _ = (star (u s) * u t) *
        ((((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        ((cotangentPiDiff x r s : ℂ) - (cotangentPiDiff x r t : ℂ))) := by rw [hi]
    _ = star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) -
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma cotangentPiDiff_swap (x : ι → ℝ) (r s : ι) :
    cotangentPiDiff x s r = -cotangentPiDiff x r s := by
  rw [cotangentPiDiff, cotangentPiDiff]
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.cos_neg,
    Real.sin_neg, inv_neg]
  ring

lemma reverseSourceRowSum_eq_neg (x : ι → ℝ) (u : ι → ℂ) (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      u r * (((Real.sin (Real.pi * (x s - x r)))⁻¹ : ℝ) : ℂ)) =
      -sourceRowSum x u s := by
  rw [sourceRowSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg]
  rw [Complex.ofReal_neg]
  ring

/-- The sum denoted `S_3` in (3.7). Here `r=t` is allowed. -/
def montgomeryVaughanS3 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)

/-- The sum denoted `S_4` in (3.8). Here `r=s` is allowed. -/
def montgomeryVaughanS4 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
    star (u s) * u t *
      (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r t : ℂ)

/-- The correction term denoted `S_5` in (3.9). -/
def montgomeryVaughanS5 (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ)

/-- Hermitian matrix whose quadratic form is `S_5`. The row/column order matches (3.9). -/
def cscCotangentKernel (x : ι → ℝ) : Matrix ι ι ℂ := fun s r =>
  if s = r then 0
  else (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
    (cotangentPiDiff x r s : ℂ)

omit [Fintype ι] in
lemma cscCotangentKernel_isHermitian (x : ι → ℝ) :
    (cscCotangentKernel x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro s r
  by_cases hsr : s = r
  · subst r
    simp [cscCotangentKernel]
  · rw [cscCotangentKernel, cscCotangentKernel, if_neg hsr,
      if_neg (Ne.symm hsr)]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
      cotangentPiDiff_swap]
    push_cast
    ring

lemma montgomeryVaughanS5_eq_star_dotProduct_mulVec
    (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = star u ⬝ᵥ (cscCotangentKernel x *ᵥ u) := by
  rw [montgomeryVaughanS5, dotProduct]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro s hs
  have hdiag : (cscCotangentKernel x) s s * u s = 0 := by
    simp [cscCotangentKernel]
  have hsum :
      ∑ r ∈ Finset.univ.erase s, (cscCotangentKernel x) s r * u r =
        ∑ r, (cscCotangentKernel x) s r * u r :=
    Finset.sum_erase Finset.univ hdiag
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≠ s := Finset.ne_of_mem_erase hr
  rw [cscCotangentKernel, if_neg (Ne.symm hrs)]
  rw [Pi.star_apply]
  ring

lemma montgomeryVaughanS5_im (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).im = 0 := by
  rw [montgomeryVaughanS5_eq_star_dotProduct_mulVec]
  exact (cscCotangentKernel_isHermitian x).im_star_dotProduct_mulVec_self u

lemma star_montgomeryVaughanS5 (x : ι → ℝ) (u : ι → ℂ) :
    star (montgomeryVaughanS5 x u) = montgomeryVaughanS5 x u := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact montgomeryVaughanS5_im x u

lemma montgomeryVaughanS5_row_first (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        star (u s) * u r *
          (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) := by
  rw [montgomeryVaughanS5]
  exact offDiagonal_sum_comm (fun r s =>
    star (u s) * u r *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ) *
      (cotangentPiDiff x r s : ℂ))

lemma montgomeryVaughanS5_same_orientation (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        star (u r) * u t *
          (((Real.sin (Real.pi * (x r - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) := by
  rw [montgomeryVaughanS5]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  rw [show x t - x r = -(x r - x t) by ring, mul_neg, Real.sin_neg, inv_neg,
    Complex.ofReal_neg, cotangentPiDiff_swap, Complex.ofReal_neg]
  ring

private lemma bv45_montgomeryVaughanB_t_first (x : ι → ℝ) (u : ι → ℂ) :
    bv45_montgomeryVaughanB x u =
      ∑ r, ∑ t ∈ Finset.univ.erase r,
        ∑ s ∈ (Finset.univ.erase r).erase t,
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (cotangentPiDiff x r t : ℂ) := by
  rw [bv45_montgomeryVaughanB]
  apply Finset.sum_congr rfl
  intro r hr
  exact offDiagonal_sum_comm_on (Finset.univ.erase r)
    (fun s t =>
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ))

lemma montgomeryVaughanS3_eq_A_sub_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS3 x u =
      bv45_montgomeryVaughanA x u - montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS3]
  calc
    (∑ s, ∑ r ∈ Finset.univ.erase s, ∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, ∑ t ∈ Finset.univ.erase s,
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r s : ℂ) :=
        offDiagonal_sum_comm (fun r s =>
          ∑ t ∈ Finset.univ.erase s,
            star (u s) * u t *
              (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
              (cotangentPiDiff x r s : ℂ))
    _ = bv45_montgomeryVaughanA x u - montgomeryVaughanS5 x u := by
      rw [bv45_montgomeryVaughanA, montgomeryVaughanS5_row_first,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsr : s ≠ r := Finset.ne_of_mem_erase hs
      have hrmem : r ∈ Finset.univ.erase s := by simp [Ne.symm hsr]
      rw [← Finset.sum_erase_add (Finset.univ.erase s)
        (fun t =>
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (cotangentPiDiff x r s : ℂ)) hrmem]
      rw [Finset.erase_right_comm]
      rw [show x s - x r = -(x r - x s) by ring, mul_neg, Real.sin_neg, inv_neg,
        Complex.ofReal_neg]
      ring

lemma montgomeryVaughanS4_eq_B_add_S5 (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS4 x u =
      bv45_montgomeryVaughanB x u + montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS4]
  calc
    (∑ t, ∑ r ∈ Finset.univ.erase t, ∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)) =
      ∑ r, ∑ t ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase t,
        star (u s) * u t *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
          (cotangentPiDiff x r t : ℂ) :=
        offDiagonal_sum_comm (fun r t =>
          ∑ s ∈ Finset.univ.erase t,
            star (u s) * u t *
              (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
              (cotangentPiDiff x r t : ℂ))
    _ = bv45_montgomeryVaughanB x u + montgomeryVaughanS5 x u := by
      rw [bv45_montgomeryVaughanB_t_first, montgomeryVaughanS5_same_orientation,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      have htr : t ≠ r := Finset.ne_of_mem_erase ht
      have hrmem : r ∈ Finset.univ.erase t := by simp [Ne.symm htr]
      rw [← Finset.sum_erase_add (Finset.univ.erase t)
        (fun s =>
          star (u s) * u t *
            (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
            (cotangentPiDiff x r t : ℂ)) hrmem]
      rw [Finset.erase_right_comm]

lemma montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5
    (x : ι → ℝ) (u : ι → ℂ) (htrig : CosecantCotangentIdentity x) :
    montgomeryVaughanS2 x u =
      montgomeryVaughanS3 x u - montgomeryVaughanS4 x u +
        2 * montgomeryVaughanS5 x u := by
  rw [montgomeryVaughanS2_eq_A_sub_B x u htrig]
  have h3 := montgomeryVaughanS3_eq_A_sub_S5 x u
  have h4 := montgomeryVaughanS4_eq_B_add_S5 x u
  linear_combination -h3 + h4

lemma montgomeryVaughanS5_eq_ofReal_re (x : ι → ℝ) (u : ι → ℂ) :
    montgomeryVaughanS5 x u = ((montgomeryVaughanS5 x u).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [montgomeryVaughanS5_im]

/-- The common diagonal expression obtained from both (3.7) and (3.8). -/
def cotangentWeightedDiagonal (x : ι → ℝ) (u : ι → ℂ) : ℂ :=
  ∑ s, ∑ r ∈ Finset.univ.erase s,
    star (u s) * u s * (cotangentPiDiff x r s : ℂ)

lemma montgomeryVaughanS3_eq_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS3, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show (∑ t ∈ Finset.univ.erase s,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r s : ℂ)) =
      star (u s) *
        (∑ t ∈ Finset.univ.erase s,
          u t * (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
        (cotangentPiDiff x r s : ℂ) by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t ht
          ring]
  rw [reverseSourceRowSum_eq_neg, hu]
  ring

lemma montgomeryVaughanS4_eq_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS4 x u =
      (-Complex.I * μ) * cotangentWeightedDiagonal x u := by
  rw [montgomeryVaughanS4, cotangentWeightedDiagonal]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hconj :
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) =
        -Complex.I * μ * star (u t) := by
    have hstar := congrArg star (hu t)
    rw [sourceRowSum] at hstar
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def,
      Complex.conj_I] at hstar
    simpa only [Complex.star_def] using hstar
  rw [show (∑ s ∈ Finset.univ.erase t,
      star (u s) * u t *
        (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ) *
        (cotangentPiDiff x r t : ℂ)) =
      (∑ s ∈ Finset.univ.erase t,
        star (u s) *
          (((Real.sin (Real.pi * (x s - x t)))⁻¹ : ℝ) : ℂ)) *
        u t * (cotangentPiDiff x r t : ℂ) by
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro s hs
          ring]
  rw [hconj]
  ring

lemma montgomeryVaughanS3_eq_S4_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS3 x u = montgomeryVaughanS4 x u := by
  rw [montgomeryVaughanS3_eq_of_source_eigenvector x u μ hu,
    montgomeryVaughanS4_eq_of_source_eigenvector x u μ hu]

/-- Equations (3.6)--(3.9), including the eigenvector cancellation `S_3=S_4`. -/
lemma montgomeryVaughanS2_eq_two_re_S5_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : CosecantCotangentIdentity x)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) :
    montgomeryVaughanS2 x u =
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [montgomeryVaughanS2_eq_S3_sub_S4_add_two_S5 x u htrig,
    montgomeryVaughanS3_eq_S4_of_source_eigenvector x u μ hu, sub_self, zero_add]
  exact congrArg (fun z : ℂ => 2 * z) (montgomeryVaughanS5_eq_ofReal_re x u)

end SourceCancellation

end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV45



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.Spectral
section ImportedBV46
open scoped ComplexConjugate
open Finset Matrix

noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! This file contains the finite-dimensional spectral reduction behind
Montgomery--Vaughan (3.1).  The remaining eigenvalue estimate is supplied by
the separately audited pointwise and circle-packing modules (SEM-447).
-/

section EigenbasisBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq ι] in
/-- A Hermitian diagonalization estimate, independent of how its basis was found. -/
lemma norm_inner_apply_le_of_orthonormal_eigenbasis
    (T : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hT : ∀ i, T (b i) = (μ i : ℂ) • b i)
    {C : ℝ} (_hC : 0 ≤ C) (hμ : ∀ i, |μ i| ≤ C) (u : E) :
    ‖inner ℂ u (T u)‖ ≤ C * ‖u‖ ^ 2 := by
  let a : ι → ℂ := fun i => (b.repr u).ofLp i
  have hu : ∑ i, a i • b i = u := b.sum_repr u
  have hTu : T u = ∑ i, ((μ i : ℂ) * a i) • b i := by
    rw [← hu, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, hT]
    simp only [smul_smul]
    ring_nf
  have hinner :
      inner ℂ u (T u) = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
    calc
      inner ℂ u (T u) =
          inner ℂ (∑ i, a i • b i) (∑ i, ((μ i : ℂ) * a i) • b i) := by
            rw [hu, hTu]
      _ = ∑ i, star (a i) * ((μ i : ℂ) * a i) := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_smul_left]
        rw [b.orthonormal.inner_right_fintype]
        rw [Complex.star_def]
  have hnorm : ∑ i, ‖a i‖ ^ 2 = ‖u‖ ^ 2 := by
    change (∑ i, ‖(b.repr u).ofLp i‖ ^ 2) = ‖u‖ ^ 2
    rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (b.repr u)]
    rw [b.repr.norm_map]
  rw [hinner]
  calc
    ‖∑ i, star (a i) * ((μ i : ℂ) * a i)‖ ≤
        ∑ i, ‖star (a i) * ((μ i : ℂ) * a i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, C * ‖a i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : 0 ≤ ‖a i‖ := norm_nonneg _
      nlinarith [hμ i]
    _ = C * ∑ i, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
    _ = C * ‖u‖ ^ 2 := by rw [hnorm]

/-- Matrix form of the reusable eigenbasis estimate. -/
lemma norm_star_dotProduct_mulVec_le_of_eigenvalues
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (hμ : ∀ i, |hA.eigenvalues i| ≤ C)
    (u : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hbound := norm_inner_apply_le_of_orthonormal_eigenbasis
    (ι := ι) (E := EuclideanSpace ℂ ι) ((Matrix.toLpLin 2 2) A)
    hA.eigenvectorBasis hA.eigenvalues
    (fun i => by
      rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis]
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
    hC hμ U
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hbound
  change ‖star u ⬝ᵥ (A *ᵥ u)‖ ≤ C * ∑ i, ‖u i‖ ^ 2
  simpa only [U, WithLp.ofLp_toLp, Matrix.toLpLin_apply,
    PiLp.norm_sq_eq_of_L2, dotProduct_comm] using hbound

lemma cosecantBilinearForm_eq_I_mul_hermitianForm
    (x : ι → ℝ) (u : ι → ℂ) :
    cosecantBilinearForm x u =
      Complex.I * (star u ⬝ᵥ (hermitianCosecantKernel x *ᵥ u)) := by
  rw [cosecantBilinearForm_eq_sum_star_mul_sourceRowSum, dotProduct]
  simp_rw [sourceRowSum_eq_neg_mulVec]
  rw [hermitianCosecantKernel, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    star (u s) * -(cosecantKernel x *ᵥ u) s =
        -(star (u s) * (cosecantKernel x *ᵥ u) s) := by ring
    _ = (Complex.I * Complex.I) *
        (star (u s) * (cosecantKernel x *ᵥ u) s) := by
          rw [Complex.I_mul_I]
          ring
    _ = Complex.I *
        (star (u s) * (Complex.I * (cosecantKernel x *ᵥ u) s)) := by ring

/-- The spectral reduction: it remains only to bound each squared eigenvalue. -/
lemma norm_cosecantBilinearForm_le_of_eigenvalue_sq_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (heigen : ∀ i,
      (hermitianCosecantKernel_isHermitian x).eigenvalues i ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  have hC : 0 ≤ δ⁻¹ := (inv_pos.mpr hδ).le
  have habs : ∀ i,
      |(hermitianCosecantKernel_isHermitian x).eigenvalues i| ≤ δ⁻¹ := by
    intro i
    rw [← (sq_le_sq₀ (abs_nonneg _) hC)]
    simpa only [sq_abs] using heigen i
  rw [cosecantBilinearForm_eq_I_mul_hermitianForm, norm_mul, Complex.norm_I,
    one_mul]
  exact norm_star_dotProduct_mulVec_le_of_eigenvalues
    (hermitianCosecantKernel x) (hermitianCosecantKernel_isHermitian x)
    hC habs u

/-! This bridge exposes the exact hypothesis consumed by the later
Montgomery--Vaughan cancellation proof, without asserting an analytic bound. -/
lemma norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hanalytic : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, sourceRowSum x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 → μ ^ 2 ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_eigenvalue_sq_le x hδ
  intro i
  let hH := hermitianCosecantKernel_isHermitian x
  let v : ι → ℂ := (hH.eigenvectorBasis i).ofLp
  have hv : hermitianCosecantKernel x *ᵥ v =
      (hH.eigenvalues i : ℂ) • v := by
    have heig := hH.mulVec_eigenvectorBasis i
    change hermitianCosecantKernel x *ᵥ (hH.eigenvectorBasis i).ofLp =
      (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp
    rw [heig]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  apply hanalytic (hH.eigenvalues i) v
  · exact fun s => sourceRowSum_of_eigenvector x v (hH.eigenvalues i) hv s
  · have hvnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hsquare := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) (hH.eigenvectorBasis i)
    simpa only [v, hvnorm, one_pow] using hsquare.symm

end EigenbasisBound

end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV46



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.EigenvectorCancellation
section ImportedBV47
open scoped ComplexConjugate
open Finset

noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conjugateCosecantRow_of_source_eigenvector
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s) (r : ι) :
    conjugateCosecantRow x u r = Complex.I * μ * star (u r) := by
  have hstar := congrArg star (reverseSourceRowSum_eq_neg x u r)
  simp only [map_sum, map_mul, Complex.conj_ofReal, map_neg, Complex.star_def] at hstar
  rw [hu] at hstar
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal] at hstar
  rw [conjugateCosecantRow]
  change (∑ s ∈ Finset.univ.erase r,
    (starRingEnd ℂ) (u s) *
      (((Real.sin (Real.pi * (x r - x s)))⁻¹ : ℝ) : ℂ)) =
    Complex.I * μ * (starRingEnd ℂ) (u r)
  calc
    _ = -(-Complex.I * μ * (starRingEnd ℂ) (u r)) := hstar
    _ = Complex.I * μ * (starRingEnd ℂ) (u r) := by ring

/-- The normalized Cauchy energy is `mu^2` under the source-row eigen equation. -/
lemma cauchyEnergy_eq_eigenvalue_sq
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (∑ r, (Complex.normSq (conjugateCosecantRow x u r) : ℂ)) = (μ ^ 2 : ℂ) := by
  have hsquare (r : ι) :
      Complex.normSq (Complex.I * (μ : ℂ) * star (u r)) = μ ^ 2 * ‖u r‖ ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      Complex.normSq_ofReal]
    change 1 * (μ * μ) * Complex.normSq ((starRingEnd ℂ) (u r)) =
      μ ^ 2 * ‖u r‖ ^ 2
    rw [Complex.normSq_conj, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [conjugateCosecantRow_of_source_eigenvector x u μ hu, hsquare]
  have hnormC : (∑ r, (‖u r‖ : ℂ) ^ 2) = 1 := by
    exact_mod_cast hnorm
  push_cast
  rw [← Finset.mul_sum, hnormC]
  norm_num

/-- The complex form of Montgomery--Vaughan (3.3)--(3.9), including the
eigenvector cancellation in (3.6)--(3.8). -/
lemma eigenvalue_sq_eq_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : CosecantCotangentIdentity x)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (μ ^ 2 : ℂ) = montgomeryVaughanS1 x u +
      2 * ((montgomeryVaughanS5 x u).re : ℂ) := by
  rw [← cauchyEnergy_eq_eigenvalue_sq x u μ hu hnorm,
    cauchyEnergy_eq_S1_add_S2,
    montgomeryVaughanS2_eq_two_re_S5_of_source_eigenvector x u μ htrig hu]

/-- The real identity at the end of Montgomery--Vaughan equation (3.9). -/
lemma eigenvalue_sq_eq_re_S1_add_two_re_S5
    (x : ι → ℝ) (u : ι → ℂ) (μ : ℝ)
    (htrig : CosecantCotangentIdentity x)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 = (montgomeryVaughanS1 x u).re +
      2 * (montgomeryVaughanS5 x u).re := by
  have h := congrArg Complex.re
    (eigenvalue_sq_eq_S1_add_two_re_S5 x u μ htrig hu hnorm)
  norm_num [pow_two, Complex.mul_re] at h
  simpa [pow_two] using h

/-- A normalized-eigenvector energy estimate yields the cosecant bound for
every coefficient vector. -/
lemma norm_cosecantBilinearForm_le_of_energy_bound
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (htrig : CosecantCotangentIdentity x)
    (henergy : ∀ (μ : ℝ) (v : ι → ℂ),
      (∀ s, sourceRowSum x v s = Complex.I * μ * v s) →
      (∑ r, ‖v r‖ ^ 2) = 1 →
      (montgomeryVaughanS1 x v).re + 2 * (montgomeryVaughanS5 x v).re ≤ δ⁻¹ ^ 2)
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate x hδ
  intro μ v hv hnorm
  rw [eigenvalue_sq_eq_re_S1_add_two_re_S5 x v μ htrig hv hnorm]
  exact henergy μ v hv hnorm

end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV47



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.TrigonometricIdentity
section ImportedBV48
/-!
# The separated Montgomery--Vaughan trigonometric identity

This file derives every off-diagonal non-pole fact from positive circle
separation and proves equation (3.6) on real frequency lifts. See SEM-447.
-/

open Metric

noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

lemma sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (a : ℝ)
    (ha : (a : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * a) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ha
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hna : (n : ℝ) = a := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hna

lemma quotientDiff_ne_zero
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    ((x r - x s : ℝ) : UnitAddCircle) ≠ 0 := by
  change (x r : UnitAddCircle) - (x s : UnitAddCircle) ≠ 0
  rw [sub_ne_zero]
  intro heq
  have hzero : dist (x r : UnitAddCircle) (x s : UnitAddCircle) = 0 := by
    rw [heq, dist_self]
  linarith [hsep r s hrs]

/-- Equation (3.6), with all three non-pole conditions derived from the
pairwise modulo-one separation hypothesis. -/
lemma cosecantCotangentIdentity_of_separated
    {ι : Type*} (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle)) :
    CosecantCotangentIdentity x := by
  intro r s t hrs hrt hst
  have hrs0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x s)
    (quotientDiff_ne_zero x hδ hsep hrs)
  have hrt0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x r - x t)
    (quotientDiff_ne_zero x hδ hsep hrt)
  have hst0 := sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (x s - x t)
    (quotientDiff_ne_zero x hδ hsep hst)
  have real_identity (a b c : ℝ) (hc : c = b-a)
      (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0) (hs : Real.sin c ≠ 0) :
      (Real.sin a)⁻¹ * (Real.sin b)⁻¹ =
        (Real.sin c)⁻¹ * (Real.cos a * (Real.sin a)⁻¹ - Real.cos b * (Real.sin b)⁻¹) := by
    field_simp [ha,hb,hs]
    rw [hc,Real.sin_sub]
    ring
  have hangle : Real.pi * (x s - x t) =
      Real.pi * (x r - x t) - Real.pi * (x r - x s) := by ring
  have hh := real_identity _ _ _ hangle hrs0 hrt0 hst0
  simpa only [Complex.ofReal_mul,Complex.ofReal_sub,cotangentPiDiff]
    using congrArg Complex.ofReal hh

end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV48



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CircleReciprocalSquarePacking
section ImportedBV49
/-!
# Reciprocal-square packing on the unit circle

This file independently proves the strict packing estimate used on printed
p. 80 of MontgomeryVaughanHilbert1974. Centered representatives split the
off-diagonal points into two half-circles, and an injective binning compares
each side with the Basel series. See SEM-446.
-/

open scoped BigOperators
open Set Metric

noncomputable section

private def bv49_centeredRepresentative (z : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z

private lemma bv49_centeredRepresentative_mem (z : UnitAddCircle) :
    bv49_centeredRepresentative z ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
  have hz := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) z).property
  constructor
  · exact hz.1
  · dsimp [bv49_centeredRepresentative]
    linarith [hz.2]

private lemma bv49_coe_centeredRepresentative (z : UnitAddCircle) :
    (bv49_centeredRepresentative z : UnitAddCircle) = z := by
  exact AddCircle.coe_equivIco

private lemma bv49_abs_centeredRepresentative_le (z : UnitAddCircle) :
    |bv49_centeredRepresentative z| ≤ (1 / 2 : ℝ) := by
  rw [abs_le]
  exact ⟨(bv49_centeredRepresentative_mem z).1,
    (bv49_centeredRepresentative_mem z).2.le⟩

private lemma bv49_norm_eq_abs_centeredRepresentative (z : UnitAddCircle) :
    ‖z‖ = |bv49_centeredRepresentative z| := by
  calc
    ‖z‖ = ‖(bv49_centeredRepresentative z : UnitAddCircle)‖ := by
      rw [bv49_coe_centeredRepresentative]
    _ = |bv49_centeredRepresentative z| :=
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by
        simpa using bv49_abs_centeredRepresentative_le z)

private lemma bv49_dist_eq_abs_centeredRepresentative_sub (a b : UnitAddCircle) :
    dist a b = |bv49_centeredRepresentative (b - a)| := by
  rw [dist_comm, dist_eq_norm, bv49_norm_eq_abs_centeredRepresentative]

private lemma bv49_dist_le_abs_centeredRepresentative_sub_sub
    (a b base : UnitAddCircle) :
    dist a b ≤
      |bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base)| := by
  rw [dist_eq_norm]
  have hcoe :
      ((bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base) : ℝ) :
          UnitAddCircle) = a - b := by
    change (bv49_centeredRepresentative (a - base) : UnitAddCircle) -
      (bv49_centeredRepresentative (b - base) : UnitAddCircle) = a - b
    rw [bv49_coe_centeredRepresentative, bv49_coe_centeredRepresentative]
    abel
  calc
    ‖a - b‖ =
        ‖((bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base) : ℝ) :
          UnitAddCircle)‖ := by rw [hcoe]
    _ ≤ |bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base)| := by
      change ‖(QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (bv49_centeredRepresentative (a - base)) -
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
          (bv49_centeredRepresentative (b - base))‖ ≤
            |bv49_centeredRepresentative (a - base) - bv49_centeredRepresentative (b - base)|
      rw [← map_sub]
      exact QuotientAddGroup.norm_mk_le_norm

private def bv49_packingBin {ι : Type*} (y : ι → UnitAddCircle) (i j : ι) (δ : ℝ) : ℕ :=
  ⌊|bv49_centeredRepresentative (y j - y i)| / δ⌋₊

private def bv49_packingKey {ι : Type*} (y : ι → UnitAddCircle) (i : ι) (δ : ℝ)
    (j : {j // j ≠ i}) : ℕ ⊕ ℕ :=
  if 0 ≤ bv49_centeredRepresentative (y j - y i) then
    Sum.inl (bv49_packingBin y i j δ)
  else
    Sum.inr (bv49_packingBin y i j δ)

private lemma bv49_packingKey_injective {ι : Type*} [Fintype ι]
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) :
    Function.Injective (bv49_packingKey y i δ) := by
  intro a b hab
  by_contra hab'
  have hab_val : (a : ι) ≠ b := fun h => hab' (Subtype.ext h)
  have hsep_ab : δ ≤ dist (y a) (y b) := hsep hab_val
  let ca := bv49_centeredRepresentative (y a - y i)
  let cb := bv49_centeredRepresentative (y b - y i)
  have hmetric : dist (y a) (y b) ≤ |ca - cb| := by
    simpa [ca, cb] using bv49_dist_le_abs_centeredRepresentative_sub_sub (y a) (y b) (y i)
  have hfloor_bounds (c : ℝ) :
      ((⌊|c| / δ⌋₊ : ℕ) : ℝ) * δ ≤ |c| ∧
        |c| < (((⌊|c| / δ⌋₊ : ℕ) : ℝ) + 1) * δ := by
    constructor
    · exact (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le))
    · exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (|c| / δ))
  by_cases ha : 0 ≤ ca <;> by_cases hb : 0 ≤ cb
  · have hn : bv49_packingBin y i a δ = bv49_packingBin y i b δ := by
      simpa [bv49_packingKey, ca, cb, ha, hb] using hab
    have hba := hfloor_bounds ca
    have hbb := hfloor_bounds cb
    have hca : |ca| = ca := abs_of_nonneg ha
    have hcb : |cb| = cb := abs_of_nonneg hb
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [bv49_packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith
  · exfalso
    simp [bv49_packingKey, ca, cb, ha, hb] at hab
  · exfalso
    simp [bv49_packingKey, ca, cb, ha, hb] at hab
  · have hn : bv49_packingBin y i a δ = bv49_packingBin y i b δ := by
      simpa [bv49_packingKey, ca, cb, ha, hb] using hab
    have hba := hfloor_bounds ca
    have hbb := hfloor_bounds cb
    have hca : |ca| = -ca := abs_of_nonpos (le_of_not_ge ha)
    have hcb : |cb| = -cb := abs_of_nonpos (le_of_not_ge hb)
    rw [hca] at hba
    rw [hcb] at hbb
    have hbin : (⌊|ca| / δ⌋₊ : ℝ) = (⌊|cb| / δ⌋₊ : ℝ) := by
      exact_mod_cast (show ⌊|ca| / δ⌋₊ = ⌊|cb| / δ⌋₊ by
        simpa [bv49_packingBin, ca, cb] using hn)
    rw [hca, hcb] at hbin
    rw [← hbin] at hbb
    have : |ca - cb| < δ := by rw [abs_lt]; constructor <;> nlinarith
    linarith

private def bv49_packingMajorant (δ : ℝ) : ℕ ⊕ ℕ → ℝ :=
  Sum.elim (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)
    (fun n => (1 / (n : ℝ) ^ 2) / δ ^ 2)

private lemma bv49_packingMajorant_term_eq (n : ℕ) (δ : ℝ) :
    (((n : ℝ) * δ) ^ 2)⁻¹ = (1 / (n : ℝ) ^ 2) / δ ^ 2 := by
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  by_cases hδ : δ = 0
  · simp [hδ]
  field_simp

private lemma bv49_hasSum_packingMajorant (δ : ℝ) :
    HasSum (bv49_packingMajorant δ) (Real.pi ^ 2 / (3 * δ ^ 2)) := by
  have hnat : HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
      ((Real.pi ^ 2 / 6) / δ ^ 2) := hasSum_zeta_two.div_const (δ ^ 2)
  have hsum : HasSum (bv49_packingMajorant δ)
      ((Real.pi ^ 2 / 6) / δ ^ 2 + (Real.pi ^ 2 / 6) / δ ^ 2) := by
    apply HasSum.sum
    · change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2)
      exact hnat
    · change HasSum (fun n : ℕ => (1 / (n : ℝ) ^ 2) / δ ^ 2)
        ((Real.pi ^ 2 / 6) / δ ^ 2)
      exact hnat
  convert hsum using 1
  ring

private lemma bv49_packingTerm_le_majorant {ι : Type*} [Fintype ι]
    (y : ι → UnitAddCircle) (i : ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : Pairwise fun j k => δ ≤ dist (y j) (y k)) (j : {j // j ≠ i}) :
    (dist (y i) (y j) ^ 2)⁻¹ ≤ bv49_packingMajorant δ (bv49_packingKey y i δ j) := by
  let c := bv49_centeredRepresentative (y j - y i)
  let n := bv49_packingBin y i j δ
  have hsep_ij : δ ≤ dist (y i) (y j) := hsep (Ne.symm j.property)
  have hdist_pos : 0 < dist (y i) (y j) := hδ.trans_le hsep_ij
  have hdist : dist (y i) (y j) = |c| := by
    simpa [c] using bv49_dist_eq_abs_centeredRepresentative_sub (y i) (y j)
  have hn_le : (n : ℝ) * δ ≤ dist (y i) (y j) := by
    rw [hdist]
    exact (le_div_iff₀ hδ).mp
      (Nat.floor_le (div_nonneg (abs_nonneg c) hδ.le) :
        (n : ℝ) ≤ |c| / δ)
  have hratio : 1 ≤ |c| / δ := by
    apply (le_div_iff₀ hδ).2
    simpa [← hdist] using hsep_ij
  have hn_pos : 0 < n := by
    exact Nat.floor_pos.mpr hratio
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos (by exact_mod_cast hn_pos) hδ
  have hsquare : ((n : ℝ) * δ) ^ 2 ≤ dist (y i) (y j) ^ 2 :=
    (sq_le_sq₀ hnδ_pos.le (dist_nonneg : 0 ≤ dist (y i) (y j))).2 hn_le
  have hinv : (dist (y i) (y j) ^ 2)⁻¹ ≤ (((n : ℝ) * δ) ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hnδ_pos) hsquare
  rw [bv49_packingMajorant_term_eq] at hinv
  by_cases hc : 0 ≤ c
  · simpa [bv49_packingMajorant, bv49_packingKey, bv49_packingBin, c, n, hc] using hinv
  · simpa [bv49_packingMajorant, bv49_packingKey, bv49_packingBin, c, n, hc] using hinv

namespace BoundedGaps.Maynard

/-- The strict two-sided Basel packing bound for separated points on `ℝ/ℤ`.
This is the geometric estimate on p. 80 of MontgomeryVaughanHilbert1974. -/
theorem sum_inv_sq_circle_dist_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) <
      Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  have hpair : Pairwise fun j k => δ ≤ dist (y j) (y k) := fun j k hjk => hsep j k hjk
  let J := {j // j ≠ i}
  let f : J → ℝ := fun j => (dist (y i) (y j) ^ 2)⁻¹
  let e : J → ℕ ⊕ ℕ := bv49_packingKey y i δ
  let g : ℕ ⊕ ℕ → ℝ := bv49_packingMajorant δ
  let S : Finset (ℕ ⊕ ℕ) := Finset.univ.image e
  let project : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let T : Finset ℕ := insert 0 (S.image project)
  obtain ⟨m, hm⟩ := Finset.exists_notMem T
  have hm_zero : m ≠ 0 := by
    intro hm0
    apply hm
    simp [T, hm0]
  let missing : ℕ ⊕ ℕ := Sum.inl m
  have hmissing : missing ∉ S := by
    intro hmem
    apply hm
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨missing, hmem, by simp [project, missing]⟩
  have hmissing_pos : 0 < g missing := by
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm_zero
    simp only [g, missing, bv49_packingMajorant, Sum.elim_inl]
    positivity
  have hsum_le : (∑ j : J, f j) ≤ ∑ j : J, g (e j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact bv49_packingTerm_le_majorant y i hδ hpair j
  have hreindex : (∑ j : J, g (e j)) = ∑ k ∈ S, g k := by
    symm
    exact Finset.sum_image (bv49_packingKey_injective y i hδ hpair).injOn
  have hfinite_lt : (∑ k ∈ S, g k) < ∑' k, g k := by
    have hproper : (∑ k ∈ S, g k) < ∑ k ∈ insert missing S, g k := by
      rw [Finset.sum_insert hmissing]
      linarith
    exact hproper.trans_le ((bv49_hasSum_packingMajorant δ).summable.sum_le_tsum
      (insert missing S) (by
        intro k hk
        cases k <;>
          simp only [g, bv49_packingMajorant, Sum.elim_inl, Sum.elim_inr] <;> positivity))
  calc
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) = ∑ j : J, f j := by
      change (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) =
        ∑ j : {j // j ≠ i}, (dist (y i) (y j) ^ 2)⁻¹
      exact Finset.sum_subtype (p := fun j => j ≠ i)
        (Finset.univ.erase i) (fun j => by simp)
        (fun j => (dist (y i) (y j) ^ 2)⁻¹)
    _ ≤ ∑ j : J, g (e j) := hsum_le
    _ = ∑ k ∈ S, g k := hreindex
    _ < ∑' k, g k := hfinite_lt
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := (bv49_hasSum_packingMajorant δ).tsum_eq

/-- The non-strict circle-packing bound consumed by the Hilbert inequality. -/
theorem sum_inv_sq_circle_dist_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (y r) (y s)) (i : ι) :
    (∑ j ∈ Finset.univ.erase i, (dist (y i) (y j) ^ 2)⁻¹) ≤
      Real.pi ^ 2 / (3 * δ ^ 2) :=
  (sum_inv_sq_circle_dist_lt y hδ hsep i).le

end BoundedGaps.Maynard
end
end ImportedBV49



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantPointwise
section ImportedBV50
/-!
# The pointwise Montgomery--Vaughan cosecant majorant

This file proves the finite-valued content of Lemma 1 of
MontgomeryVaughanHilbert1974, Section 2, p. 76.
The argument uses a fresh calculus proof of the required quartic cosine
bound and keeps the formal finite-valued non-pole restriction explicit. See SEM-445.
-/

namespace BoundedGaps.Maynard

/-- The real cosecant of `pi * x`, used with a real frequency lift. -/
noncomputable def cosecantPi (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x))⁻¹

private theorem bv50_cos_le_quartic {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let f : ℝ → ℝ := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y
  have hderiv (y : ℝ) :
      deriv f y = Real.sin y - (y - y ^ 3 / 6) := by
    simp (disch := fun_prop) [f]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro y hy
    rw [hderiv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hy))
  have h := hmono (by simp) ht ht
  norm_num [f] at h
  linarith

private theorem bv50_trig_core {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * |Real.cos t|) ≤ 3 * Real.sin t ^ 2 := by
  have hcos0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcos0]
  have hcos := bv50_cos_le_quartic ht0
  have hsin := Real.sin_ge_sub_cube ht0
  have hsin0 : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0
      (ht.trans (by linarith [Real.pi_pos]))
  have ht_two : t ≤ 2 := by linarith [Real.pi_lt_four]
  have hpoly0 : 0 ≤ t - t ^ 3 / 6 := by
    nlinarith [sq_nonneg t, mul_self_le_mul_self ht0 ht_two]
  have hsq : (t - t ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg t]

private theorem bv50_abs_sin_pi_eq_sin_pi_norm (x : ℝ) :
    |Real.sin (Real.pi * x)| =
      Real.sin (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have hzle : |Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hlocal : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * |z|) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hzle]
    rw [abs_mul, abs_of_pos Real.pi_pos]
  have hshift := Real.sin_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
    rw [abs_zpow]
    simp
  rw [abs_mul, hsign, one_mul] at habs
  rw [← habs, hlocal, hzabs]

private theorem bv50_abs_cos_pi_eq_cos_pi_norm (x : ℝ) :
    |Real.cos (Real.pi * x)| =
      Real.cos (Real.pi * ‖(x : UnitAddCircle)‖) := by
  let z : ℝ := x - (round x : ℝ)
  have hzabs : |z| = ‖(x : UnitAddCircle)‖ := by
    simp only [z, UnitAddCircle.norm_eq]
  have htheta : Real.pi * |z| ≤ Real.pi / 2 := by
    have := abs_sub_round x
    dsimp [z]
    nlinarith [Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (Real.pi * |z|) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by
        have : 0 ≤ Real.pi * |z| := by positivity
        linarith [Real.pi_pos]) htheta
  have hlocal : |Real.cos (Real.pi * z)| = Real.cos (Real.pi * |z|) := by
    rw [← Real.cos_abs]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg hcos0]
  have hshift := Real.cos_sub_int_mul_pi (Real.pi * x) (round x)
  have habs := congrArg abs hshift
  rw [show Real.pi * x - (round x : ℝ) * Real.pi = Real.pi * z by
    simp [z]
    ring] at habs
  have hsign : |((-1 : ℝ) ^ (round x))| = 1 := by
    rw [abs_zpow]
    simp
  rw [abs_mul, hsign, one_mul] at habs
  rw [← habs, hlocal, hzabs]

private theorem bv50_cosecantPi_sq_mul_one_add_two_abs_cos_le
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  let d : ℝ := ‖(x : UnitAddCircle)‖
  let t : ℝ := Real.pi * d
  have hd0 : 0 < d := norm_pos_iff.mpr hx
  have hdhalf : d ≤ 1 / 2 := by
    simpa [d] using
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
        (x := (x : UnitAddCircle)))
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ Real.pi / 2 := by
    dsimp [t]
    nlinarith [Real.pi_pos]
  have hsinpos : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have htrig := bv50_trig_core ht0 ht
  have hcost0 : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) ht
  rw [abs_of_nonneg hcost0] at htrig
  have hsinequal : |Real.sin (Real.pi * x)| = Real.sin t := by
    simpa [t, d] using bv50_abs_sin_pi_eq_sin_pi_norm x
  have hcosequal : |Real.cos (Real.pi * x)| = Real.cos t := by
    simpa [t, d] using bv50_abs_cos_pi_eq_cos_pi_norm x
  have hpi : 0 < Real.pi := Real.pi_pos
  change cosecantPi x ^ 2 * (1 + 2 * |Real.cos (Real.pi * x)|) ≤
    3 / (Real.pi ^ 2 * d ^ 2)
  rw [hcosequal]
  simp only [cosecantPi]
  rw [← sq_abs (Real.sin (Real.pi * x))⁻¹, abs_inv, hsinequal]
  rw [inv_pow, inv_mul_eq_div]
  rw [div_le_div_iff₀ (sq_pos_of_pos hsinpos)
    (mul_pos (sq_pos_of_pos hpi) (sq_pos_of_pos hd0))]
  dsimp [t] at htrig
  nlinarith

/-- Montgomery--Vaughan's exact pointwise csc/cot majorant. The quotient
nonzero hypothesis is the formal finite-valued restriction excluding poles. -/
theorem cosecant_cotangent_majorant
    (x : ℝ) (hx : (x : UnitAddCircle) ≠ 0) :
    cosecantPi x ^ 2 +
        2 * |Real.cot (Real.pi * x) * cosecantPi x| ≤
      3 / (Real.pi ^ 2 * ‖(x : UnitAddCircle)‖ ^ 2) := by
  have hfactor := bv50_cosecantPi_sq_mul_one_add_two_abs_cos_le x hx
  convert hfactor using 1
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  simp only [cosecantPi]
  rw [abs_mul, abs_mul]
  have habs :
      |(Real.sin (Real.pi * x))⁻¹| * |(Real.sin (Real.pi * x))⁻¹| =
        (Real.sin (Real.pi * x))⁻¹ ^ 2 := by
    rw [← sq, sq_abs]
  rw [mul_assoc, habs]
  ring

end BoundedGaps.Maynard
end ImportedBV50



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert.AnalyticEstimate
section ImportedBV51
/-!
# The coefficient-one analytic estimate

This file combines the SEM-445 pointwise majorant with the SEM-446 circle
packing theorem. The factors `3 / pi^2` and `pi^2 / 3` cancel exactly, closing
the normalized eigenvalue estimate in MontgomeryVaughanHilbert1974, p. 80.
-/

open scoped ComplexConjugate
open Finset Metric

noncomputable section

namespace BoundedGaps.Maynard.CosecantHilbert

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma bv51_sum_erase_eq_sum_ite_real (a : ι) (f : ι → ℝ) :
    ∑ b ∈ Finset.univ.erase a, f b = ∑ b, if b = a then 0 else f b := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, zero_add]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₂, h₁⟩

private lemma bv51_offDiagonal_sum_comm_real (f : ι → ι → ℝ) :
    (∑ s, ∑ r ∈ Finset.univ.erase s, f r s) =
      ∑ r, ∑ s ∈ Finset.univ.erase r, f r s := by
  simp_rw [bv51_sum_erase_eq_sum_ite_real]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : r = s
  · subst s
    simp
  · simp [h, Ne.symm h]

omit [Fintype ι] [DecidableEq ι] in
private lemma bv51_cotangentPiDiff_eq_cot (x : ι → ℝ) (r s : ι) :
    cotangentPiDiff x r s = Real.cot (Real.pi * (x r - x s)) := by
  rw [cotangentPiDiff, Real.cot_eq_cos_div_sin, div_eq_mul_inv]

private def bv51_cscCotangentWeight (x : ι → ℝ) (r s : ι) : ℝ :=
  |cotangentPiDiff x r s * cosecantPi (x r - x s)|

private lemma bv51_cosecantPi_neg (a : ℝ) :
    cosecantPi (-a) = -cosecantPi a := by
  rw [cosecantPi, cosecantPi, mul_neg, Real.sin_neg, inv_neg]

omit [Fintype ι] [DecidableEq ι] in
private lemma bv51_cscCotangentWeight_comm (x : ι → ℝ) (r s : ι) :
    bv51_cscCotangentWeight x r s = bv51_cscCotangentWeight x s r := by
  rw [bv51_cscCotangentWeight, bv51_cscCotangentWeight, cotangentPiDiff_swap,
    show x s - x r = -(x r - x s) by ring, bv51_cosecantPi_neg]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
private lemma bv51_csc_sq_add_two_weight_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    {r s : ι} (hrs : r ≠ s) :
    cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s ≤
      3 / (Real.pi ^ 2 *
        dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
  have hpoint := cosecant_cotangent_majorant (x r - x s)
    (quotientDiff_ne_zero x hδ hsep hrs)
  have hnorm : ‖((x r - x s : ℝ) : UnitAddCircle)‖ =
      dist (x r : UnitAddCircle) (x s : UnitAddCircle) := by
    change ‖(x r : UnitAddCircle) - (x s : UnitAddCircle)‖ = _
    rw [dist_eq_norm]
  rw [hnorm] at hpoint
  rw [bv51_cscCotangentWeight, bv51_cotangentPiDiff_eq_cot]
  exact hpoint

private lemma bv51_sum_csc_sq_add_two_weight_le_inv_sq
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (s : ι) :
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s)) ≤
      δ⁻¹ ^ 2 := by
  calc
    (∑ r ∈ Finset.univ.erase s,
      (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s)) ≤
        ∑ r ∈ Finset.univ.erase s,
          3 / (Real.pi ^ 2 *
            dist (x r : UnitAddCircle) (x s : UnitAddCircle) ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      exact bv51_csc_sq_add_two_weight_le x hδ hsep (Finset.ne_of_mem_erase hr)
    _ = (3 / Real.pi ^ 2) *
        ∑ r ∈ Finset.univ.erase s,
          (dist (x s : UnitAddCircle) (x r : UnitAddCircle) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [dist_comm (x s : UnitAddCircle) (x r : UnitAddCircle)]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev]
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left
      · exact sum_inv_sq_circle_dist_le
          (fun r => (x r : UnitAddCircle)) hδ hsep s
      · positivity
    _ = δ⁻¹ ^ 2 := by
      field_simp [ne_of_gt Real.pi_pos, hδ.ne']

private lemma bv51_montgomeryVaughanS1_re_eq (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS1 x u).re =
      ∑ r, ∑ s ∈ Finset.univ.erase r,
        ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
  rw [montgomeryVaughanS1, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [show star (u s) * u s = (‖u s‖ ^ 2 : ℂ) by
    exact RCLike.conj_mul (u s)]
  rw [cosecantPi]
  norm_cast

private lemma bv51_montgomeryVaughanS5_re_le (x : ι → ℝ) (u : ι → ℂ) :
    (montgomeryVaughanS5 x u).re ≤
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s := by
  rw [montgomeryVaughanS5, Complex.re_sum]
  apply Finset.sum_le_sum
  intro s hs
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro r hr
  apply (Complex.re_le_norm _).trans_eq
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  rw [bv51_cscCotangentWeight, cosecantPi, cotangentPiDiff, abs_mul]
  simp only [abs_mul]
  ring

private lemma bv51_two_mul_sum_norm_mul_norm_weight_le
    (x : ι → ℝ) (u : ι → ℂ) :
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) := by
  let D := ∑ s, ∑ r ∈ Finset.univ.erase s,
    ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s
  have hyoung :
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * bv51_cscCotangentWeight x r s := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s hs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    calc
      2 * (‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) =
          (2 * ‖u s‖ * ‖u r‖) * bv51_cscCotangentWeight x r s := by ring
      _ ≤ (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * bv51_cscCotangentWeight x r s :=
        mul_le_mul_of_nonneg_right (two_mul_le_add_sq _ _) (abs_nonneg _)
  have hswap :
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s) = D := by
    calc
      (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s) =
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s :=
        bv51_offDiagonal_sum_comm_real
          (fun r s => ‖u r‖ ^ 2 * bv51_cscCotangentWeight x r s)
      _ = D := by
        dsimp [D]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro s hs
        rw [bv51_cscCotangentWeight_comm]
  calc
    2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
      ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) ≤
        ∑ s, ∑ r ∈ Finset.univ.erase s,
          (‖u s‖ ^ 2 + ‖u r‖ ^ 2) * bv51_cscCotangentWeight x r s := hyoung
    _ = D + D := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hswap]
    _ = 2 * D := by ring
    _ = 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) := rfl

private lemma bv51_montgomeryVaughan_energy_le
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
      δ⁻¹ ^ 2 := by
  have hS1 : (montgomeryVaughanS1 x u).re =
      ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2 := by
    rw [bv51_montgomeryVaughanS1_re_eq]
    exact (bv51_offDiagonal_sum_comm_real
      (fun r s => ‖u s‖ ^ 2 * cosecantPi (x r - x s) ^ 2)).symm
  have hS5 : 2 * (montgomeryVaughanS5 x u).re ≤
      2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) := by
    calc
      2 * (montgomeryVaughanS5 x u).re ≤
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ * ‖u r‖ * bv51_cscCotangentWeight x r s) :=
        mul_le_mul_of_nonneg_left (bv51_montgomeryVaughanS5_re_le x u) (by norm_num)
      _ ≤ 2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) :=
        bv51_two_mul_sum_norm_mul_norm_weight_le x u
  calc
    (montgomeryVaughanS1 x u).re + 2 * (montgomeryVaughanS5 x u).re ≤
        (montgomeryVaughanS1 x u).re +
          2 * (∑ s, ∑ r ∈ Finset.univ.erase s,
            ‖u s‖ ^ 2 * bv51_cscCotangentWeight x r s) :=
      add_le_add_right hS5 _
    _ = ∑ s, ∑ r ∈ Finset.univ.erase s,
        ‖u s‖ ^ 2 *
          (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s) := by
      rw [hS1]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      ring_nf
    _ ≤ ∑ s, ‖u s‖ ^ 2 * δ⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      calc
        (∑ r ∈ Finset.univ.erase s,
          ‖u s‖ ^ 2 *
            (cosecantPi (x r - x s) ^ 2 + 2 * bv51_cscCotangentWeight x r s)) =
            ‖u s‖ ^ 2 *
              ∑ r ∈ Finset.univ.erase s,
                (cosecantPi (x r - x s) ^ 2 +
                  2 * bv51_cscCotangentWeight x r s) := by
          rw [Finset.mul_sum]
        _ ≤ ‖u s‖ ^ 2 * δ⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (bv51_sum_csc_sq_add_two_weight_le_inv_sq x hδ hsep s)
            (sq_nonneg ‖u s‖)
    _ = δ⁻¹ ^ 2 := by
      rw [← Finset.sum_mul, hnorm, one_mul]

/-- Every normalized source eigenvector has eigenvalue at most `delta⁻¹` in
square, with the trigonometric identity derived from separation. -/
lemma normalizedEigenvalue_sq_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) (μ : ℝ)
    (hu : ∀ s, sourceRowSum x u s = Complex.I * μ * u s)
    (hnorm : (∑ r, ‖u r‖ ^ 2) = 1) :
    μ ^ 2 ≤ δ⁻¹ ^ 2 := by
  rw [eigenvalue_sq_eq_re_S1_add_two_re_S5 x u μ
    (cosecantCotangentIdentity_of_separated x hδ hsep) hu hnorm]
  exact bv51_montgomeryVaughan_energy_le x hδ hsep u hnorm

/-- Internal all-vector composition consumed by the public SEM-447 facade. -/
lemma norm_cosecantBilinearForm_le_of_separated
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ i, ‖u i‖ ^ 2 := by
  apply norm_cosecantBilinearForm_le_of_normalized_eigenvector_estimate x hδ
  intro μ v hv hnorm
  exact normalizedEigenvalue_sq_le_of_separated x hδ hsep v μ hv hnorm

end BoundedGaps.Maynard.CosecantHilbert
end
end ImportedBV51



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.CosecantHilbert
section ImportedBV52
/-!
# Montgomery--Vaughan's coefficient-one cosecant Hilbert inequality

This file exposes Theorem 1, equation (1.2), from
MontgomeryVaughanHilbert1974, printed p. 73 and proved on pp. 79--80. The
kernel uses chosen real lifts; circle points occur only in the spacing
hypothesis. See SEM-447.
-/

open scoped BigOperators
open Metric

noncomputable section

namespace BoundedGaps.Maynard

/-- The exact coefficient-one cosecant Hilbert inequality for a finite
family of real frequency lifts separated modulo one. -/
theorem norm_cosecantBilinearForm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (x r : UnitAddCircle) (x s : UnitAddCircle))
    (u : ι → ℂ) :
    ‖cosecantBilinearForm x u‖ ≤ δ⁻¹ * ∑ r, ‖u r‖ ^ 2 :=
  CosecantHilbert.norm_cosecantBilinearForm_le_of_separated x hδ hsep u

end BoundedGaps.Maynard
end
end ImportedBV52



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.AdditiveLargeSieve.FiniteDuality
section ImportedBV53
/-!
# Finite complex transpose duality

This file proves the finite squared-`ell2` transpose principle used in
Montgomery--Vaughan's additive large-sieve argument. See SEM-448.
-/

open scoped BigOperators ComplexConjugate

namespace BoundedGaps.Maynard.AdditiveLargeSieve

private lemma bv53_norm_sum_mul_sq_le (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have hnorm :
      ‖∑ i ∈ s, a i * b i‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖a i * b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖a i‖ * ‖b i‖ := by simp_rw [Complex.norm_mul]
  calc
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
        (∑ i ∈ s, ‖a i‖ * ‖b i‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b i)))).mpr hnorm
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖b i‖)

private lemma bv53_complex_norm_sq_cast (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

private def bv53_transposeSum
    (s : Finset ι) (C : ι → κ → ℂ) (v : ι → ℂ) (n : κ) : ℂ :=
  ∑ r ∈ s, C r n * v r

private def bv53_matrixSum
    (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) (r : ι) : ℂ :=
  ∑ n ∈ t, C r n * w n

private lemma bv53_energy_nonneg (s : Finset ι) (f : ι → ℂ) :
    0 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg ‖f i‖

private lemma bv53_matrix_energy_as_pairing
    (s : Finset ι) (t : Finset κ) (C : ι → κ → ℂ) (w : κ → ℂ) :
    (((∑ r ∈ s, ‖bv53_matrixSum t C w r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ t, w n * ∑ r ∈ s, C r n * star (bv53_matrixSum t C w r) := by
  calc
    (((∑ r ∈ s, ‖bv53_matrixSum t C w r‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ s, star (bv53_matrixSum t C w r) * bv53_matrixSum t C w r := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact bv53_complex_norm_sq_cast _
    _ = ∑ r ∈ s, ∑ n ∈ t,
          star (bv53_matrixSum t C w r) * (C r n * w n) := by
      simp_rw [bv53_matrixSum, Finset.mul_sum]
    _ = ∑ n ∈ t, ∑ r ∈ s,
          star (bv53_matrixSum t C w r) * (C r n * w n) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ t, ∑ r ∈ s,
          w n * (C r n * star (bv53_matrixSum t C w r)) := by
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = ∑ n ∈ t, w n * ∑ r ∈ s,
          C r n * star (bv53_matrixSum t C w r) := by
      simp_rw [Finset.mul_sum]

/-- Finite complex transpose duality for a squared `ℓ2` bound. The
coefficient conjugation is placed in the test vector, so the matrix itself is
transposed without conjugating its entries (SEM-448). -/
theorem finite_transpose_l2_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : ι → κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hdual : ∀ v : ι → ℂ,
      (∑ n, ‖∑ r, C r n * v r‖ ^ 2) ≤
        A * ∑ r, ‖v r‖ ^ 2)
    (w : κ → ℂ) :
    (∑ r, ‖∑ n, C r n * w n‖ ^ 2) ≤
      A * ∑ n, ‖w n‖ ^ 2 := by
  let z : ι → ℂ := bv53_matrixSum Finset.univ C w
  let v : ι → ℂ := fun r => star (z r)
  let L : ℝ := ∑ r, ‖z r‖ ^ 2
  let W : ℝ := ∑ n, ‖w n‖ ^ 2
  let R : ℝ := ∑ n, ‖bv53_transposeSum Finset.univ C v n‖ ^ 2
  have hL : 0 ≤ L := bv53_energy_nonneg Finset.univ z
  have hW : 0 ≤ W := bv53_energy_nonneg Finset.univ w
  have hpair : (L : ℂ) = ∑ n, w n * bv53_transposeSum Finset.univ C v n := by
    dsimp only [L, v, z, bv53_transposeSum]
    rw [bv53_matrix_energy_as_pairing]
  have hcs : L ^ 2 ≤ W * R := by
    calc
      L ^ 2 = ‖(L : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hL]
      _ = ‖∑ n, w n * bv53_transposeSum Finset.univ C v n‖ ^ 2 := by rw [hpair]
      _ ≤ W * R := bv53_norm_sum_mul_sq_le Finset.univ w
        (bv53_transposeSum Finset.univ C v)
  have hR : R ≤ A * L := by
    calc
      R ≤ A * ∑ r, ‖v r‖ ^ 2 := by
        dsimp only [R, bv53_transposeSum]
        exact hdual v
      _ = A * L := by
        dsimp only [L, v]
        rw [Complex.star_def]
        simp only [Complex.norm_conj]
  have hsq : L ^ 2 ≤ (A * W) * L := by
    calc
      L ^ 2 ≤ W * R := hcs
      _ ≤ W * (A * L) := mul_le_mul_of_nonneg_left hR hW
      _ = (A * W) * L := by ring
  have hmain : L ≤ A * W := by
    rcases hL.eq_or_lt with hLzero | hLpos
    · rw [← hLzero]
      exact mul_nonneg hA hW
    · rw [← mul_le_mul_iff_right₀ hLpos]
      simpa only [pow_two, mul_assoc, mul_comm] using hsq
  simpa only [L, W, z, bv53_matrixSum] using hmain

end BoundedGaps.Maynard.AdditiveLargeSieve
end ImportedBV53



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.ReducedFractionFrequencies
section ImportedBV54
/-!
# Reduced-fraction frequencies on the additive unit circle

This file indexes the reduced fractions with denominator at most `Q`, embeds
them in `ℝ / ℤ`, and proves their exact `Q⁻²` separation. It also identifies
the positive-sign circle character with `ZMod.stdAddChar`. See SEM-444 and
MontgomeryVaughanLargeSieve1973, p. 123.
-/

namespace BoundedGaps.Maynard

open scoped BigOperators

noncomputable section

/-- Positive natural moduli bounded above by `Q`. -/
abbrev positiveModuliUpTo (Q : ℕ) :=
  {q : ℕ // q ∈ Finset.Icc 1 Q}

/-- Reduced residue classes for every positive modulus at most `Q`. -/
abbrev reducedFractionIndices (Q : ℕ) :=
  Σ q : positiveModuliUpTo Q, (ZMod q.1)ˣ

/-- The bounded collection of reduced-fraction indices is finite. -/
noncomputable instance reducedFractionIndicesFintype (Q : ℕ) :
    Fintype (reducedFractionIndices Q) := Fintype.ofFinite _

/-- Every modulus occurring in a reduced-fraction index is nonzero. -/
instance positiveModulusNeZero {Q : ℕ}
    (q : positiveModuliUpTo Q) : NeZero q.1 := ⟨by
  have hq := q.2
  simp only [Finset.mem_Icc] at hq
  omega⟩

/-- The point `u / q` in `ℝ / ℤ` attached to a reduced residue `u mod q`. -/
noncomputable def reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) : UnitAddCircle :=
  ZMod.toAddCircle (x.2 : ZMod x.1.1)

/-- The standard positive-sign additive character on `ℝ / ℤ`. -/
noncomputable def unitAddCircleAddChar : AddChar UnitAddCircle ℂ :=
  Circle.coeHom.compAddChar AddCircle.toCircle_addChar

/-- Evaluating the circle character at `n * (u/q)` gives `e_q(u*n)`. -/
theorem unitAddCircleAddChar_nsmul_reducedFractionPoint
    {Q : ℕ} (x : reducedFractionIndices Q) (n : ℕ) :
    unitAddCircleAddChar (n • reducedFractionPoint x) =
      ZMod.stdAddChar ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
  calc
    unitAddCircleAddChar (n • reducedFractionPoint x) =
        unitAddCircleAddChar (reducedFractionPoint x) ^ n :=
      AddChar.map_nsmul_eq_pow _ _ _
    _ = ZMod.stdAddChar (x.2 : ZMod x.1.1) ^ n := by
      rfl
    _ = ZMod.stdAddChar (n • (x.2 : ZMod x.1.1)) := by
      rw [AddChar.map_nsmul_eq_pow]
    _ = ZMod.stdAddChar
        ((x.2 : ZMod x.1.1) * (n : ZMod x.1.1)) := by
      congr 1
      simp [nsmul_eq_mul, mul_comm]

private theorem bv54_addOrderOf_coe_unit {q : ℕ} [NeZero q]
    (u : (ZMod q)ˣ) :
    addOrderOf (u : ZMod q) = q := by
  rw [← ZMod.natCast_zmod_val (u : ZMod q)]
  rw [ZMod.addOrderOf_coe (u : ZMod q).val (NeZero.ne q)]
  have hu := ZMod.val_coe_unit_coprime u
  rw [Nat.gcd_comm, hu.gcd_eq_one, Nat.div_one]

/-- A reduced point with denominator `q` has exact additive order `q`. -/
theorem addOrderOf_reducedFractionPoint {Q : ℕ}
    (x : reducedFractionIndices Q) :
    addOrderOf (reducedFractionPoint x) = x.1.1 := by
  apply Nat.dvd_antisymm
  · rw [← bv54_addOrderOf_coe_unit x.2]
    exact addOrderOf_map_dvd ZMod.toAddCircle (x.2 : ZMod x.1.1)
  · rw [← bv54_addOrderOf_coe_unit x.2,
      addOrderOf_dvd_iff_nsmul_eq_zero]
    apply ZMod.toAddCircle_injective x.1.1
    rw [AddMonoidHom.map_nsmul, map_zero]
    rw [show ZMod.toAddCircle (x.2 : ZMod x.1.1) =
      reducedFractionPoint x by rfl]
    rw [addOrderOf_nsmul_eq_zero]

/-- Distinct reduced-fraction indices give distinct points of `ℝ / ℤ`. -/
theorem reducedFractionPoint_injective {Q : ℕ} :
    Function.Injective
      (reducedFractionPoint : reducedFractionIndices Q → UnitAddCircle) := by
  intro x y hxy
  have hq : x.1.1 = y.1.1 := by
    rw [← addOrderOf_reducedFractionPoint x,
      ← addOrderOf_reducedFractionPoint y, hxy]
  rcases x with ⟨q, u⟩
  rcases y with ⟨r, v⟩
  have hqr : q = r := Subtype.ext hq
  subst r
  have huv : u = v := by
    apply Units.ext
    apply ZMod.toAddCircle_injective q.1
    exact hxy
  subst v
  exact Sigma.ext_iff.mpr ⟨rfl, HEq.rfl⟩

/-- Distinct reduced fractions of denominator at most `Q` are `Q⁻²`-separated. -/
theorem one_div_sq_le_dist_reducedFractionPoint
    {Q : ℕ} {x y : reducedFractionIndices Q} (hxy : x ≠ y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤
      dist (reducedFractionPoint x) (reducedFractionPoint y) := by
  have hxq := x.1.2
  have hyq := y.1.2
  simp only [Finset.mem_Icc] at hxq hyq
  have hQ : 0 < Q := by omega
  have hxzero : x.1.1 • reducedFractionPoint x = 0 := by
    rw [← addOrderOf_reducedFractionPoint x, addOrderOf_nsmul_eq_zero]
  have hyzero : y.1.1 • reducedFractionPoint y = 0 := by
    rw [← addOrderOf_reducedFractionPoint y, addOrderOf_nsmul_eq_zero]
  have hproduct :
      (x.1.1 * y.1.1) •
          (reducedFractionPoint x - reducedFractionPoint y) = 0 := by
    rw [nsmul_sub]
    rw [mul_nsmul, hxzero, nsmul_zero]
    rw [mul_comm, mul_nsmul, hyzero, nsmul_zero, sub_zero]
  have hproduct_pos : 0 < x.1.1 * y.1.1 := Nat.mul_pos hxq.1 hyq.1
  have hfinite :
      IsOfFinAddOrder (reducedFractionPoint x - reducedFractionPoint y) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨x.1.1 * y.1.1, hproduct_pos, hproduct⟩
  have hdiff : reducedFractionPoint x - reducedFractionPoint y ≠ 0 :=
    sub_ne_zero.mpr (reducedFractionPoint_injective.ne hxy)
  have horder :
      addOrderOf (reducedFractionPoint x - reducedFractionPoint y) ≤
        x.1.1 * y.1.1 :=
    addOrderOf_le_of_nsmul_eq_zero hproduct_pos hproduct
  have hunit :
      (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
    simpa [nsmul_eq_mul] using
      AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hfinite hdiff
  rw [dist_eq_norm]
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hQ))]
  calc
    (1 : ℝ) ≤
        (addOrderOf
          (reducedFractionPoint x - reducedFractionPoint y) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := hunit
    _ ≤ ((x.1.1 * y.1.1 : ℕ) : ℝ) *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      gcongr
    _ ≤ (Q : ℝ) ^ 2 *
          ‖reducedFractionPoint x - reducedFractionPoint y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_cast
      nlinarith
    _ = ‖reducedFractionPoint x - reducedFractionPoint y‖ *
          (Q : ℝ) ^ 2 := by ring

end

end BoundedGaps.Maynard
end ImportedBV54



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.AdditiveLargeSieve.ConsecutiveIntervalKernel
section ImportedBV55
/-!
# The exact additive-character kernel on a consecutive interval

This file proves the half-bv55_phase reciprocal-sine identity used in the proof of
Montgomery--Vaughan's additive large sieve. See SEM-448 and
MontgomeryVaughanLargeSieve1973, equation (2.3).
-/

open scoped BigOperators

noncomputable section

namespace BoundedGaps.Maynard.AdditiveLargeSieve

private noncomputable def bv55_phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

private lemma bv55_phase_nat_mul (x : ℝ) (n : ℕ) :
    bv55_phase ((n : ℝ) * x) = bv55_phase x ^ n := by
  rw [bv55_phase, bv55_phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma bv55_phase_add (x y : ℝ) :
    bv55_phase (x + y) = bv55_phase x * bv55_phase y := by
  rw [bv55_phase, bv55_phase, bv55_phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bv55_sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) :
    Real.sin (Real.pi * t) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  apply ht
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have hnt : (n : ℝ) = t := by
    nlinarith [Real.pi_pos]
  simpa [zsmul_eq_mul] using hnt

private lemma bv55_phase_half_denominator (t : ℝ) :
    (1 - bv55_phase t) * Complex.I =
      2 * bv55_phase (t / 2) * (Real.sin (Real.pi * t) : ℂ) := by
  rw [show bv55_phase t = bv55_phase (t / 2 + t / 2) by congr 1; ring,
    bv55_phase_add]
  simp only [bv55_phase]
  have hhalf : Complex.exp (2 * Real.pi * Complex.I * ((t / 2 : ℝ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I * t) := by
    congr 1
    push_cast
    ring
  rw [hhalf]
  rw [Complex.ofReal_sin]
  rw [show ((Real.pi * t : ℝ) : ℂ) =
      (Real.pi : ℂ) * (t : ℂ) by push_cast; rfl]
  change (1 - Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (Real.pi * Complex.I * t)) * Complex.I =
    2 * Complex.exp (Real.pi * Complex.I * t) *
      (Complex.sin (Real.pi * t) : ℂ)
  rw [Complex.sin]
  have hcancel :
      Complex.exp (Real.pi * Complex.I * t) *
          Complex.exp (-(Real.pi * Complex.I * t)) = 1 := by
    rw [← Complex.exp_add]
    simp
  ring_nf
  rw [show Complex.I * Complex.exp (Real.pi * Complex.I * t) *
      Complex.exp (-(Real.pi * Complex.I * t)) = Complex.I by
        rw [mul_assoc, hcancel, mul_one]]

private lemma bv55_unitAddCircleAddChar_nsmul_coe (n : ℕ) (t : ℝ) :
    BoundedGaps.Maynard.unitAddCircleAddChar
        (n • (t : UnitAddCircle)) = bv55_phase ((n : ℝ) * t) := by
  rw [AddChar.map_nsmul_eq_pow, bv55_phase_nat_mul]
  congr 1
  rw [BoundedGaps.Maynard.unitAddCircleAddChar]
  change ((AddCircle.toCircle (t : UnitAddCircle) : Circle) : ℂ) = bv55_phase t
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp only [bv55_phase]
  congr 1
  push_cast
  ring

private lemma bv55_phase_ne_one_of_unitAddCircle_ne_zero (t : ℝ)
    (ht : (t : UnitAddCircle) ≠ 0) : bv55_phase t ≠ 1 := by
  intro hphase
  have hzero : (1 - bv55_phase t) * Complex.I = 0 := by rw [hphase]; ring
  have hzero' :
      2 * bv55_phase (t / 2) * (Real.sin (Real.pi * t) : ℂ) = 0 := by
    rw [← bv55_phase_half_denominator]
    exact hzero
  have hsinC : (Real.sin (Real.pi * t) : ℂ) = 0 :=
    (mul_eq_zero.mp hzero').resolve_left
      (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  exact bv55_sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero t ht
    (Complex.ofReal_eq_zero.mp hsinC)

private lemma bv55_sum_Ioc_nat_eq_sum_range_succ
    {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), f n) =
      ∑ k ∈ Finset.range N, f (m0 + k + 1) := by
  let e : ℕ ↪ ℕ :=
    ⟨fun k ↦ m0 + k + 1, by intro a b hab; dsimp at hab; omega⟩
  have hset : Finset.Ioc m0 (m0 + N) = (Finset.range N).map e := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, e]
    constructor
    · intro hn
      try dsimp [e]
      refine ⟨n - m0 - 1, ?_, ?_⟩
      · omega
      · omega
    · rintro ⟨k, hk, rfl⟩
      try dsimp [e]
      omega
  rw [hset, Finset.sum_map]
  simp [e]

private lemma bv55_sum_phase_Ioc (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      bv55_phase ((n : ℝ) * t)) =
      bv55_phase (((m0 : ℝ) + 1) * t) *
        ((1 - bv55_phase ((N : ℝ) * t)) / (1 - bv55_phase t)) := by
  rw [bv55_sum_Ioc_nat_eq_sum_range_succ]
  have hterm (k : ℕ) :
      bv55_phase (((m0 + k + 1 : ℕ) : ℝ) * t) =
        bv55_phase (((m0 : ℝ) + 1) * t) * bv55_phase t ^ k := by
    have harg : (((m0 + k + 1 : ℕ) : ℝ) * t) =
        (((m0 : ℝ) + 1) * t) + ((k : ℝ) * t) := by
      push_cast
      ring
    rw [harg, bv55_phase_add, bv55_phase_nat_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, geom_sum_eq
    (bv55_phase_ne_one_of_unitAddCircle_ne_zero t ht)]
  rw [bv55_phase_nat_mul]
  congr 1
  rw [show bv55_phase t - 1 = -(1 - bv55_phase t) by ring, div_neg]
  ring

private lemma bv55_phase_one_half_split (a t : ℝ) :
    bv55_phase ((a + 1) * t) =
      bv55_phase ((a + 1 / 2) * t) * bv55_phase (t / 2) := by
  rw [show (a + 1) * t = (a + 1 / 2) * t + t / 2 by ring,
    bv55_phase_add]

private lemma bv55_phase_add_nat_interval (a t : ℝ) (N : ℕ) :
    bv55_phase ((a + 1) * t) * bv55_phase ((N : ℝ) * t) =
      bv55_phase (((a + (N : ℝ)) + 1) * t) := by
  rw [← bv55_phase_add]
  congr 1
  ring

private lemma bv55_half_phase_ratio {H Z s : ℂ}
    (hden : (1 - Z) * Complex.I = 2 * H * s)
    (hZ : Z ≠ 1) (hs : s ≠ 0) :
    H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ := by
  field_simp [sub_ne_zero.mpr hZ, hs]
  calc
    H * 2 * s = 2 * H * s := by ring
    _ = (1 - Z) * Complex.I := hden.symm

/-- Exact geometric-series evaluation on `m0 < n ≤ m0 + N`.

The nonzero circle hypothesis excludes every integer sine pole.  The endpoint
phases are retained as real lifts, matching Montgomery--Vaughan (1973),
equation (2.3), with the positive additive-character convention of SEM-444.
-/
theorem sum_unitAddCircleAddChar_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      BoundedGaps.Maynard.unitAddCircleAddChar (n • (t : UnitAddCircle))) =
      Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        BoundedGaps.Maynard.unitAddCircleAddChar
          (n • (t : UnitAddCircle))) =
        ∑ n ∈ Finset.Ioc m0 (m0 + N), bv55_phase ((n : ℝ) * t) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact bv55_unitAddCircleAddChar_nsmul_coe n t
    _ = bv55_phase (((m0 : ℝ) + 1) * t) *
        ((1 - bv55_phase ((N : ℝ) * t)) / (1 - bv55_phase t)) :=
      bv55_sum_phase_Ioc t ht m0 N
    _ = Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
      let A : ℂ := bv55_phase (((m0 : ℝ) + 1 / 2) * t)
      let B : ℂ := bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)
      let H : ℂ := bv55_phase (t / 2)
      let Z : ℂ := bv55_phase t
      let s : ℂ := (Real.sin (Real.pi * t) : ℂ)
      have hstart : bv55_phase (((m0 : ℝ) + 1) * t) = A * H := by
        dsimp [A, H]
        exact bv55_phase_one_half_split (m0 : ℝ) t
      have hend : bv55_phase (((m0 : ℝ) + 1) * t) *
          bv55_phase ((N : ℝ) * t) = B * H := by
        have h₁ := bv55_phase_add_nat_interval (m0 : ℝ) t N
        have h₂ := bv55_phase_one_half_split (((m0 + N : ℕ) : ℝ)) t
        dsimp [B, H]
        calc
          _ = bv55_phase (((m0 : ℝ) + (N : ℝ) + 1) * t) := h₁
          _ = bv55_phase ((((m0 + N : ℕ) : ℝ) + 1) * t) := by
            congr 1
            push_cast
            ring
          _ = _ := h₂
      have hnum : bv55_phase (((m0 : ℝ) + 1) * t) *
          (1 - bv55_phase ((N : ℝ) * t)) = (A - B) * H := by
        calc
          _ = bv55_phase (((m0 : ℝ) + 1) * t) -
              bv55_phase (((m0 : ℝ) + 1) * t) * bv55_phase ((N : ℝ) * t) := by ring
          _ = A * H - bv55_phase (((m0 : ℝ) + 1) * t) *
              bv55_phase ((N : ℝ) * t) := by rw [hstart]
          _ = A * H - B * H := by rw [hend]
          _ = (A - B) * H := by ring
      have hden : (1 - Z) * Complex.I = 2 * H * s := by
        dsimp [Z, H, s]
        exact bv55_phase_half_denominator t
      have hratio : H * (1 - Z)⁻¹ = (Complex.I / 2) * s⁻¹ :=
        bv55_half_phase_ratio hden
          (bv55_phase_ne_one_of_unitAddCircle_ne_zero t ht)
          (Complex.ofReal_ne_zero.mpr
            (bv55_sin_pi_mul_ne_zero_of_unitAddCircle_ne_zero t ht))
      dsimp [A, B, H, Z, s] at hnum hratio ⊢
      calc
        bv55_phase (((m0 : ℝ) + 1) * t) *
            ((1 - bv55_phase ((N : ℝ) * t)) / (1 - bv55_phase t)) =
            (bv55_phase (((m0 : ℝ) + 1) * t) *
              (1 - bv55_phase ((N : ℝ) * t))) * (1 - bv55_phase t)⁻¹ := by
                rw [div_eq_mul_inv]
                ring
        _ = ((bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
              bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
              bv55_phase (t / 2)) * (1 - bv55_phase t)⁻¹ := by rw [hnum]
        _ = (Complex.I / 2) *
              (bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
                bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
              (Real.sin (Real.pi * t) : ℂ)⁻¹ := by
                rw [show ((bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
                    bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
                    bv55_phase (t / 2)) * (1 - bv55_phase t)⁻¹ =
                  (bv55_phase (((m0 : ℝ) + 1 / 2) * t) -
                    bv55_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
                    (bv55_phase (t / 2) * (1 - bv55_phase t)⁻¹) by ring]
                rw [hratio]
                ring
        _ = _ := by
          simp only [bv55_phase]
          push_cast
          ring


end BoundedGaps.Maynard.AdditiveLargeSieve
end
end ImportedBV55



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.AdditiveLargeSieve.ConsecutiveInterval
section ImportedBV56
/-!
# The additive large sieve on a consecutive interval

This file proves the generic Montgomery--Vaughan additive large-sieve
inequality from the exact SEM-448 interval kernel, the coefficient-one
cosecant Hilbert inequality of SEM-447, and finite transpose duality.
-/

open scoped BigOperators ComplexConjugate
open Metric

namespace BoundedGaps.Maynard

noncomputable section

open AdditiveLargeSieve

private noncomputable def bv56_phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private def bv56_lift (x : UnitAddCircle) : ℝ :=
  AddCircle.equivIco 1 (0 : ℝ) x

private lemma bv56_coe_lift (x : UnitAddCircle) : (bv56_lift x : UnitAddCircle) = x := by
  exact AddCircle.coe_equivIco

private lemma bv56_phase_norm (x : ℝ) : ‖bv56_phase x‖ = 1 := by
  rw [bv56_phase]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma bv56_char_coe_phase (x : ℝ) (n : ℕ) :
    unitAddCircleAddChar (n • (x : UnitAddCircle)) = bv56_phase ((n : ℝ) * x) := by
  unfold unitAddCircleAddChar bv56_phase
  change Circle.coeHom (AddCircle.toCircle (n • (x : UnitAddCircle))) = _
  rw [AddCircle.toCircle_nsmul, map_pow, AddCircle.toCircle_apply_mk]
  rw [show Circle.coeHom (Circle.exp (2 * Real.pi / 1 * x)) =
      Complex.exp ((2 * Real.pi / 1 * x : ℝ) * Complex.I) by rfl]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring_nf

private lemma bv56_char_lift_phase (x : UnitAddCircle) (n : ℕ) :
    unitAddCircleAddChar (n • x) = bv56_phase ((n : ℝ) * bv56_lift x) := by
  calc
    unitAddCircleAddChar (n • x) =
        unitAddCircleAddChar (n • (bv56_lift x : UnitAddCircle)) := by
      rw [bv56_coe_lift]
    _ = bv56_phase ((n : ℝ) * bv56_lift x) := bv56_char_coe_phase (bv56_lift x) n

private lemma bv56_phase_sub_factor (a x y : ℝ) :
    bv56_phase (a * (x - y)) = bv56_phase (a * x) * star (bv56_phase (a * y)) := by
  unfold bv56_phase
  simp only [Complex.star_def]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  push_cast
  simp [Complex.conj_ofReal, Complex.conj_I]
  rw [show (starRingEnd ℂ) (2 : ℂ) = 2 by
    rw [map_ofNat]]
  ring_nf

private lemma bv56_sum_phase_norm_sq_expand
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
  calc
    (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ S,
          (∑ r, bv56_phase ((n : ℝ) * y r) * v r) *
            star (∑ s, bv56_phase ((n : ℝ) * y s) * v s) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      rw [Complex.star_def]
      -- commutativity changes `star z * z` to `z * star z`
      ring
    _ = ∑ n ∈ S, ∑ r, ∑ s,
          (bv56_phase ((n : ℝ) * y r) * v r) *
            star (bv56_phase ((n : ℝ) * y s) * v s) := by
      simp only [Complex.star_def, map_sum, star_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      simp only [map_mul]
      ring
    _ = ∑ r, ∑ s,
          v r * star (v s) *
            ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
      simp only [Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      simp only [map_mul]
      have hphase := bv56_phase_sub_factor (n : ℝ) (y r) (y s)
      simp only [Complex.star_def] at hphase
      calc
        bv56_phase ((n : ℝ) * y r) * v r *
            ((starRingEnd ℂ) (bv56_phase ((n : ℝ) * y s)) *
              (starRingEnd ℂ) (v s)) =
            (bv56_phase ((n : ℝ) * y r) *
              (starRingEnd ℂ) (bv56_phase ((n : ℝ) * y s))) *
              (v r * (starRingEnd ℂ) (v s)) := by ring
        _ = bv56_phase ((n : ℝ) * (y r - y s)) *
              (v r * (starRingEnd ℂ) (v s)) := by rw [← hphase]
        _ = v r * (starRingEnd ℂ) (v s) *
              bv56_phase ((n : ℝ) * (y r - y s)) := by ring

private lemma bv56_sum_phase_diag (S : Finset ℕ) (y : ℝ) :
    ∑ n ∈ S, bv56_phase ((n : ℝ) * (y - y)) = (S.card : ℂ) := by
  simp [bv56_phase]

private lemma bv56_sum_phase_norm_sq_eq_diag_add_offDiagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ℕ) (y : ι → ℝ) (v : ι → ℂ) :
    (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
      ((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) +
        ∑ r, ∑ s ∈ Finset.univ.erase r,
          v r * star (v s) *
            ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
  rw [bv56_sum_phase_norm_sq_expand S y v]
  calc
    (∑ r, ∑ s,
        v r * star (v s) *
          ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s))) =
        ∑ r, (v r * star (v r) *
            ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y r)) +
          ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s))) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [add_comm]
      exact (Finset.sum_erase_add Finset.univ
        (fun s => v r * star (v s) *
          ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)))
        (Finset.mem_univ r)).symm
    _ = ∑ r, (((S.card : ℝ) * ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
      rw [Finset.sum_add_distrib]
      apply congrArg (fun z : ℂ => z + _)
      apply Finset.sum_congr rfl
      intro r _
      rw [bv56_sum_phase_diag]
      simp only [Complex.star_def, RCLike.mul_conj]
      push_cast
      exact mul_comm _ _
    _ = (((S.card : ℝ) * ∑ r, ‖v r‖ ^ 2 : ℝ) : ℂ) +
          ∑ r, ∑ s ∈ Finset.univ.erase r,
            v r * star (v s) *
              ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s)) := by
      congr 1
      push_cast
      rw [Finset.mul_sum]

private lemma bv56_sum_phase_Ioc_eq_cosecant
    (t : ℝ) (ht : (t : UnitAddCircle) ≠ 0) (m0 N : ℕ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N), bv56_phase ((n : ℝ) * t)) =
      Complex.I / 2 *
        (bv56_phase (((m0 : ℝ) + 1 / 2) * t) -
          bv56_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t)) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) := by
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N), bv56_phase ((n : ℝ) * t)) =
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          unitAddCircleAddChar (n • (t : UnitAddCircle)) := by
      apply Finset.sum_congr rfl
      intro n _
      exact (bv56_char_coe_phase t n).symm
    _ = Complex.I / 2 *
        (Complex.exp (2 * Real.pi * Complex.I *
          (((m0 : ℝ) + 1 / 2) * t)) -
         Complex.exp (2 * Real.pi * Complex.I *
          ((((m0 + N : ℕ) : ℝ) + 1 / 2) * t))) *
        (((Real.sin (Real.pi * t))⁻¹ : ℝ) : ℂ) :=
      sum_unitAddCircleAddChar_Ioc_eq_cosecant t ht m0 N
    _ = _ := by
      simp only [bv56_phase]
      congr 3 <;> push_cast <;> ring_nf

private lemma bv56_offDiagonal_eq_endpoint_forms
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) (v : ι → ℂ)
    (hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0)
    (m0 N : ℕ) :
    (∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          bv56_phase ((n : ℝ) * (y r - y s))) =
      Complex.I / 2 *
        (cosecantBilinearForm y
            (fun r => v r * bv56_phase (((m0 : ℝ) + 1 / 2) * y r)) -
          cosecantBilinearForm y
            (fun r => v r *
              bv56_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r))) := by
  rw [cosecantBilinearForm, cosecantBilinearForm]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hrs : r ≠ s := Ne.symm (Finset.ne_of_mem_erase hs)
  rw [bv56_sum_phase_Ioc_eq_cosecant (y r - y s) (hneq r s hrs)]
  rw [bv56_phase_sub_factor, bv56_phase_sub_factor]
  simp only [star_mul']
  ring

private lemma bv56_phase_twist_energy
    {ι : Type*} [Fintype ι]
    (a : ℝ) (y : ι → ℝ) (v : ι → ℂ) :
    (∑ r, ‖v r * bv56_phase (a * y r)‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.norm_mul, bv56_phase_norm, mul_one]

private lemma bv56_norm_offDiagonal_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (v : ι → ℂ) (m0 N : ℕ) :
    ‖∑ r, ∑ s ∈ Finset.univ.erase r,
      v r * star (v s) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N),
          bv56_phase ((n : ℝ) * (y r - y s))‖ ≤
      δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by
  have hneq : ∀ r s, r ≠ s →
      ((y r - y s : ℝ) : UnitAddCircle) ≠ 0 := by
    intro r s hrs
    change (y r : UnitAddCircle) - (y s : UnitAddCircle) ≠ 0
    exact sub_ne_zero.mpr (dist_pos.mp (hδ.trans_le (hsep r s hrs)))
  rw [bv56_offDiagonal_eq_endpoint_forms y v hneq m0 N]
  let u₀ : ι → ℂ :=
    fun r => v r * bv56_phase (((m0 : ℝ) + 1 / 2) * y r)
  let u₁ : ι → ℂ :=
    fun r => v r * bv56_phase ((((m0 + N : ℕ) : ℝ) + 1 / 2) * y r)
  have h₀ := norm_cosecantBilinearForm_le y hδ hsep u₀
  have h₁ := norm_cosecantBilinearForm_le y hδ hsep u₁
  have he₀ : (∑ r, ‖u₀ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
    exact bv56_phase_twist_energy _ y v
  have he₁ : (∑ r, ‖u₁ r‖ ^ 2) = ∑ r, ‖v r‖ ^ 2 := by
    exact bv56_phase_twist_energy _ y v
  calc
    ‖Complex.I / 2 *
        (cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁)‖ =
        (1 / 2 : ℝ) *
          ‖cosecantBilinearForm y u₀ - cosecantBilinearForm y u₁‖ := by
      rw [Complex.norm_mul, norm_div, Complex.norm_I]
      norm_num
    _ ≤ (1 / 2 : ℝ) *
        (‖cosecantBilinearForm y u₀‖ +
          ‖cosecantBilinearForm y u₁‖) := by
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        (δ⁻¹ * ∑ r, ‖v r‖ ^ 2 + δ⁻¹ * ∑ r, ‖v r‖ ^ 2) := by
      gcongr
      · simpa only [he₀] using h₀
      · simpa only [he₁] using h₁
    _ = δ⁻¹ * ∑ r, ‖v r‖ ^ 2 := by ring

private lemma bv56_sum_phase_norm_sq_Ioc_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle))
    (m0 N : ℕ) (v : ι → ℂ) :
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
      ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let E : ℝ := ∑ r, ‖v r‖ ^ 2
  let O : ℂ := ∑ r, ∑ s ∈ Finset.univ.erase r,
    v r * star (v s) *
      ∑ n ∈ S, bv56_phase ((n : ℝ) * (y r - y s))
  have hexpand :
      (((∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2 : ℝ) : ℂ)) =
        ((S.card : ℝ) * E : ℝ) + O := by
    exact bv56_sum_phase_norm_sq_eq_diag_add_offDiagonal S y v
  have hre := congrArg Complex.re hexpand
  have hre' :
      (∑ n ∈ S, ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2) =
        (S.card : ℝ) * E + O.re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using hre
  have hcard : (S.card : ℝ) = N := by
    dsimp only [S]
    rw [Nat.card_Ioc]
    norm_num
  have hO : ‖O‖ ≤ δ⁻¹ * E := by
    exact bv56_norm_offDiagonal_le y hδ hsep v m0 N
  calc
    (∑ n ∈ Finset.Ioc m0 (m0 + N),
        ‖∑ r, bv56_phase ((n : ℝ) * y r) * v r‖ ^ 2) =
        (N : ℝ) * E + O.re := by rw [hre', hcard]
    _ ≤ (N : ℝ) * E + ‖O‖ :=
      add_le_add_right (Complex.re_le_norm O) _
    _ ≤ (N : ℝ) * E + δ⁻¹ * E :=
      add_le_add_right hO _
    _ = ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
      dsimp only [E]
      ring

/-- The additive large sieve for a finite family of points of the unit
circle separated by at least `delta`, on the interval `m0 < n <= m0 + N`.
The coefficient is exactly `N + delta^(-1)`. -/
theorem sum_norm_sq_unitAddCircleAddChar_Ioc_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → UnitAddCircle) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r s, r ≠ s → δ ≤ dist (x r) (x s))
    (m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ r, ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
      c n * unitAddCircleAddChar (n • x r)‖ ^ 2) ≤
      ((N : ℝ) + δ⁻¹) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  let S : Finset ℕ := Finset.Ioc m0 (m0 + N)
  let y : ι → ℝ := fun r => bv56_lift (x r)
  let C : ι → {n : ℕ // n ∈ S} → ℂ :=
    fun r n => unitAddCircleAddChar (n.1 • x r)
  let w : {n : ℕ // n ∈ S} → ℂ := fun n => c n.1
  have hsep' : ∀ r s, r ≠ s →
      δ ≤ dist (y r : UnitAddCircle) (y s : UnitAddCircle) := by
    intro r s hrs
    simpa only [y, bv56_coe_lift] using hsep r s hrs
  have hA : 0 ≤ (N : ℝ) + δ⁻¹ :=
    add_nonneg (Nat.cast_nonneg N) (inv_nonneg.mpr hδ.le)
  have hdual : ∀ v : ι → ℂ,
      (∑ n : {n : ℕ // n ∈ S}, ‖∑ r, C r n * v r‖ ^ 2) ≤
        ((N : ℝ) + δ⁻¹) * ∑ r, ‖v r‖ ^ 2 := by
    intro v
    dsimp only [C]
    rw [Finset.sum_coe_sort S
      (fun n : ℕ => ‖∑ r, unitAddCircleAddChar (n • x r) * v r‖ ^ 2)]
    simpa only [S, y, bv56_char_lift_phase] using
      bv56_sum_phase_norm_sq_Ioc_le y hδ hsep' m0 N v
  have htranspose := finite_transpose_l2_bound C hA hdual w
  dsimp only [C, w] at htranspose
  have hinner (r : ι) :
      (∑ n : {n : ℕ // n ∈ S},
        unitAddCircleAddChar (n.1 • x r) * c n.1) =
        ∑ n ∈ S, unitAddCircleAddChar (n • x r) * c n :=
    Finset.sum_coe_sort S
      (fun n : ℕ => unitAddCircleAddChar (n • x r) * c n)
  simp_rw [hinner] at htranspose
  rw [Finset.sum_coe_sort S (fun n : ℕ => ‖c n‖ ^ 2)] at htranspose
  simpa only [S, mul_comm] using htranspose

end

end BoundedGaps.Maynard
end ImportedBV56



-- Source: Mathlib.TwinRetryGaps.BombieriVinogradov.Analytic.AdditiveLargeSieve.ReducedFractionLargeSieve
section ImportedBV57
/-!
# The additive large sieve at reduced fractions

This file specializes the consecutive-interval large sieve to all reduced
fractions with positive denominator at most `Q`. See SEM-448 and
MontgomeryVaughanLargeSieve1973, Theorem 1 and printed p. 123.
-/

open scoped BigOperators

noncomputable section

namespace BoundedGaps.Maynard

/-- The consecutive-interval additive large sieve over all reduced fractions
of denominator at most `Q`, with exact coefficient `N + Q^2`. -/
theorem sum_norm_sq_reducedFraction_stdAddChar_Ioc_le
    (Q m0 N : ℕ) (c : ℕ → ℂ) :
    (∑ z : reducedFractionIndices Q,
      ‖∑ n ∈ Finset.Ioc m0 (m0 + N),
        c n * ZMod.stdAddChar
          ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ioc m0 (m0 + N), ‖c n‖ ^ 2 := by
  classical
  by_cases hQ : Q = 0
  · subst Q
    simp [reducedFractionIndices, positiveModuliUpTo]
    positivity
  · have hQpos : (0 : ℝ) < Q := by
      exact_mod_cast Nat.pos_of_ne_zero hQ
    have hdelta : (0 : ℝ) < 1 / (Q : ℝ) ^ 2 :=
      div_pos zero_lt_one (sq_pos_of_pos hQpos)
    have hlarge := sum_norm_sq_unitAddCircleAddChar_Ioc_le
      (x := reducedFractionPoint)
      (δ := (1 : ℝ) / (Q : ℝ) ^ 2) hdelta
      (fun r s hrs => one_div_sq_le_dist_reducedFractionPoint hrs)
      m0 N c
    simp_rw [unitAddCircleAddChar_nsmul_reducedFractionPoint] at hlarge
    simpa only [inv_div, div_one] using hlarge

end BoundedGaps.Maynard
end
end ImportedBV57



/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BpgLargeSieveMVConst (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BpgLargeSieveMVConst (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bp/bpg-large-sieve-montgomery-vaughan-const/ (exclude .lake/) -/



open scoped Classical

namespace SharpBounds

/-- Bounded Prime Gaps Stepping-Stone Constant — Montgomery–Vaughan Large Sieve Constant C (Exact C = 1 in (N + C Q²)‖a‖₂²) (`bpg-large-sieve-montgomery-vaughan-const`):
    Montgomery–Vaughan (1974) sharp additive Large Sieve constant C = 1 for Farey fractions a/q with q ≤ Q. -/
def BpgLargeSieveMVConst (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q →
    (Finset.Icc 1 Q).sum (fun q =>
      ((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q)).sum (fun r =>
        ‖(Finset.Icc 1 N).sum (fun n => a n * Complex.exp (2 * Real.pi * Complex.I * (r * n : ℂ) / (q : ℂ)))‖ ^ 2)) ≤
    ((N : ℝ) + C * (Q : ℝ) ^ 2) * (Finset.Icc 1 N).sum (fun n => ‖a n‖ ^ 2)

open scoped BigOperators

private theorem reducedResidueRow
    (N q : ℕ) [NeZero q] (a : ℕ → ℂ) :
    (∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.Icc 1 N,
        a n * Complex.exp (2 * Real.pi * Complex.I * (r * n : ℂ) / (q : ℂ))‖ ^ 2) ≤
    (∑ u : (ZMod q)ˣ,
      ‖∑ n ∈ Finset.Icc 1 N, a n * ZMod.stdAddChar
        ((u : ZMod q) * (n : ZMod q))‖ ^ 2) := by
  classical
  let e (r : ℕ) : (ZMod q)ˣ :=
    if h : Nat.Coprime r q then ZMod.unitOfCoprime r h else 1
  have eh (r : ℕ) (hr : Nat.Coprime r q) : (e r : ZMod q) = r := by
    change (↑(if h : Nat.Coprime r q then ZMod.unitOfCoprime r h else 1) : ZMod q) = _
    rw [dif_pos hr, ZMod.coe_unitOfCoprime]
  apply Finset.sum_le_sum_of_injOn e
  · intro r hr s hs hrs
    have hr' := Finset.mem_filter.mp hr
    have hs' := Finset.mem_filter.mp hs
    obtain ⟨hr1, hrq⟩ := Finset.mem_Icc.mp hr'.1
    obtain ⟨hs1, hsq⟩ := Finset.mem_Icc.mp hs'.1
    have heq := congrArg (fun u : (ZMod q)ˣ => (u : ZMod q).val) hrs
    have hv (u : ℕ) (hu : Nat.Coprime u q) : (e u : ZMod q).val = u % q := by
      rw [eh u hu, ZMod.val_natCast]
    rw [hv r hr'.2, hv s hs'.2] at heq
    rcases hrq.eq_or_lt with rfl | hrq <;> rcases hsq.eq_or_lt with h | h
    · exact h.symm
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h] at heq
      omega
    · rw [h, Nat.mod_self, Nat.mod_eq_of_lt hrq] at heq
      omega
    · simpa only [Nat.mod_eq_of_lt hrq, Nat.mod_eq_of_lt h] using heq
  · exact Finset.subset_univ _
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).2
    apply le_of_eq
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    apply Finset.sum_congr rfl
    intro n hn
    have harg : (e r : ZMod q) * (n : ZMod q) = ((r * n : ℕ) : ZMod q) := by
      rw [eh r hr', Nat.cast_mul]
    rw [harg, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Nat.cast_mul]
  · intro u _ _
    positivity

theorem target_bound : BpgLargeSieveMVConst (1 : ℝ) := by
  classical
  refine ⟨zero_lt_one, ?_⟩
  intro N Q a hN hQ
  have hs := BoundedGaps.Maynard.sum_norm_sq_reducedFraction_stdAddChar_Ioc_le Q 0 N a
  have hi : Finset.Ioc 0 N = Finset.Icc 1 N := (Finset.Icc_succ_left_eq_Ioc 0 N).symm
  simp only [zero_add, hi, one_mul] at hs ⊢
  let f (z : BoundedGaps.Maynard.reducedFractionIndices Q) : ℝ :=
    ‖∑ n ∈ Finset.Icc 1 N, a n * ZMod.stdAddChar
      ((z.2 : ZMod z.1.1) * (n : ZMod z.1.1))‖ ^ 2
  change (∑ z, f z) ≤ _ at hs
  have hsum :
      (∑ z, f z) = ∑ q : BoundedGaps.Maynard.positiveModuliUpTo Q, ∑ u, f ⟨q, u⟩ := by
    have h := @Fintype.sum_sigma (BoundedGaps.Maynard.positiveModuliUpTo Q)
      (fun q => (ZMod q.1)ˣ) ℝ _ _ _ f
    convert h using 1
    congr 1
    ext z
    simp
  rw [hsum] at hs
  apply le_trans _ hs
  rw [← Finset.sum_coe_sort (Finset.Icc 1 Q)]
  exact Finset.sum_le_sum (fun q _ => reducedResidueRow N q a)

set_option pp.fullNames true in
#print axioms target_bound

end SharpBounds
