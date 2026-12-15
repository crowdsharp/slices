/- Extends CrowdSharp record 32289 by using both unit contact points. -/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-
John ellipsoid machinery adapted from Mario Ullrich's Lean-SNumbers,
https://github.com/mario-ullrich/Lean-SNumbers/tree/f82baa1cebdb1ca53055328313363ae2264ed4d5,
Apache 2.0, with source notices below.
Coordinate volume-product invariance adapted from OpenAI's Mahler formalization,
https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/Mahler,
Apache 2.0. The surrounding code derives the explicit dimension-four bound using
Mathlib's gauge, Haar volume, Euclidean ball formulas and numerical pi bound.
-/

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


/-!
# Determinant facts: adjoint, diagonal and bordered matrices

* `LinearMap.det_adjoint`: `det T* = conj (det T)`, for an endomorphism of a
  finite-dimensional inner product space. In an orthonormal basis the matrix of
  the adjoint is the conjugate transpose, and `det Aᴴ = conj (det A)`.
* `LinearMap.det_eq_prod_of_apply_eq_smul`: the determinant of an endomorphism
  that is diagonal in some basis (`T (b i) = μ i • b i`) is the product `∏ μᵢ`.
* `Matrix.det_eq_corner_mul_det_submatrix`, the **bordered determinant**: if,
  above the corner, the last column of a `(k+1)×(k+1)` matrix is a combination
  of the first `k` columns, then `det M` is the corner entry left after that
  column operation times the determinant of the top-left `k×k` block. The
  elementary column-operation form of the Schur determinant formula, over any
  commutative ring and with no invertibility hypothesis.
-/


open LinearMap
open scoped ComplexConjugate

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **`det T* = conj (det T)`.** In an orthonormal basis the matrix of the
adjoint is the conjugate transpose, and `det Aᴴ = conj (det A)`. -/
theorem LinearMap.det_adjoint (T : E →ₗ[𝕜] E) :
    LinearMap.det (adjoint T) = conj (LinearMap.det T) := by
  set v := stdOrthonormalBasis 𝕜 E with hv
  rw [← LinearMap.det_toMatrix v.toBasis (adjoint T), LinearMap.toMatrix_adjoint v v T,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix v.toBasis T, starRingEnd_apply]

/-! ## Determinant of an endomorphism diagonal in a basis -/

/-- If a basis `b` consists of eigenvectors of `T`, with `T (b i) = μ i • b i`, then
`det T = ∏ᵢ μᵢ`. (The matrix of `T` in the basis `b` is `diagonal μ`.) -/
theorem LinearMap.det_eq_prod_of_apply_eq_smul {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M) (T : M →ₗ[R] M)
    (μ : ι → R) (h : ∀ i, T (b i) = μ i • b i) :
    LinearMap.det T = ∏ i, μ i := by
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, h j, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

/-! ## Bordered determinants

If the last column of a `(k+1)×(k+1)` matrix `M` is, *above the corner*, the
combination of the first `k` columns with coefficients `w`, then subtracting
that combination clears the column and Laplace expansion gives `det M` as the
resulting corner entry times the determinant of the top-left `k×k` block. -/

/-- **Bordered determinant.** Let `M` be a `(k+1)×(k+1)` matrix and `w` a
vector of `k` scalars such that the entries of the last column of `M` above the
corner are given by the combination of the first `k` columns with coefficients
`w`, i.e. `M i last = ∑ⱼ M i j · wⱼ` for `i < k`. Then

  `det M = (M last last - ∑ⱼ M last j · wⱼ) · det (M restricted to the first k
  rows and columns)`.

No invertibility of the top-left block is required; this is the elementary
column-operation form of the Schur determinant formula. -/
theorem Matrix.det_eq_corner_mul_det_submatrix {R : Type*} [CommRing R] {k : ℕ}
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (w : Fin k → R)
    (hw : ∀ i : Fin k, M i.castSucc (Fin.last k)
      = ∑ j, M i.castSucc j.castSucc * w j) :
    M.det = (M (Fin.last k) (Fin.last k) - ∑ j, M (Fin.last k) j.castSucc * w j)
      * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  classical
  -- The coefficients of the column operation: keep the last column, subtract
  -- `wⱼ` times the `j`-th one.
  set c : Fin (k + 1) → R := Fin.lastCases 1 (fun j => -w j) with hc
  have hclast : c (Fin.last k) = 1 := by rw [hc]; simp
  have hccast : ∀ j : Fin k, c j.castSucc = -w j := fun j => by rw [hc]; simp
  -- The column obtained from the operation.
  have hcol : ∀ r : Fin (k + 1), (∑ i, c i • M r i)
      = M r (Fin.last k) - ∑ j, M r j.castSucc * w j := by
    intro r
    rw [Fin.sum_univ_castSucc, hclast, one_smul]
    have hterm : ∀ j : Fin k,
        c j.castSucc • M r j.castSucc = -(M r j.castSucc * w j) := by
      intro j
      rw [hccast j, neg_smul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_neg_distrib]
    ring
  -- The matrix after the column operation; its determinant is unchanged.
  set M' := M.updateCol (Fin.last k) (fun r => ∑ i, c i • M r i) with hM'
  have hMM' : M'.det = M.det := by
    rw [hM', Matrix.det_updateCol_sum, hclast, one_smul]
  have hlastcol : ∀ r, M' r (Fin.last k)
      = M r (Fin.last k) - ∑ j, M r j.castSucc * w j := fun r => by
    rw [hM', Matrix.updateCol_self, hcol r]
  -- The last column of `M'` vanishes above the corner.
  have hzero : ∀ i : Fin k, M' i.castSucc (Fin.last k) = 0 := fun i => by
    rw [hlastcol, hw i, sub_self]
  -- The top-left block is unchanged.
  have hsub : M'.submatrix Fin.castSucc Fin.castSucc
      = M.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, hM',
      Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne]
  -- Laplace expansion along the last column of `M'`.
  have hsign : ((-1 : R)) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
    rw [Fin.val_last]
    exact Even.neg_one_pow ⟨k, rfl⟩
  rw [← hMM', Matrix.det_succ_column M' (Fin.last k),
    Finset.sum_eq_single (Fin.last k)
      (fun i _ hi => by
        obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        rw [hzero i', mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h),
    hsign, one_mul, Fin.succAbove_last, hsub, hlastcol]
end

section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


/-!
# The convex hull of a compact set is compact

In a finite-dimensional real normed space the convex hull of a compact set is compact
(`IsCompact.convexHull`). Mathlib has the case of a *finite* set
(`Set.Finite.isCompact_convexHull`) and `TotallyBounded.convexHull`, which gives total
boundedness of the hull and so compactness only of its closure; the point here is that in
finite dimension the hull is already closed. By Carathéodory's theorem the hull is the
continuous image of the compact set of weights of convex combinations of `dim + 1` points
(`isCompact_convexWeights`) times the `(dim + 1)`-fold power of the set.

John's theorem (`BasicResults.John`) uses this for the convex hull of the rank-one
operators `u ⊗ u` at the contact points `u`.
-/


section CompactConvexHull

/-- **The weights of convex combinations form a compact set**: the vectors `w ∈ ℝᵏ` with
nonnegative entries summing to one.  It is closed, as an intersection of closed half-spaces
with a hyperplane, and bounded, since each entry lies in `[0, 1]`. -/
theorem isCompact_convexWeights (k : ℕ) :
    IsCompact {w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩
  · rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le
      (continuous_const : Continuous fun _ : Fin k → ℝ => (0 : ℝ)) (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · rw [← hw.2]
    exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The convex hull of a compact set is compact**, in a finite-dimensional real normed
space. Mathlib has the finite-set case (`Set.Finite.isCompact_convexHull`) and
`TotallyBounded.convexHull`, which gives total boundedness of the hull and so
compactness only of its *closure*; the point here is that in finite dimension the
hull is already closed.

By Carathéodory's theorem every point of the hull is a convex combination of at most
`finrank ℝ E + 1` affinely independent points of `s`, so the hull is the image of the
compact set `{weights} × s^(finrank+1)` under the continuous map `(w, z) ↦ ∑ᵢ wᵢ • zᵢ`. -/
theorem IsCompact.convexHull {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x₀, hx₀⟩
  · simp only [convexHull_empty]; exact isCompact_empty
  have hK : IsCompact ({w : Fin (Module.finrank ℝ E + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ
      Set.univ.pi fun _ : Fin (Module.finrank ℝ E + 1) => s) :=
    (isCompact_convexWeights _).prod (isCompact_univ_pi fun _ => hs)
  have himg : _root_.convexHull ℝ s =
      (fun p : (Fin (Module.finrank ℝ E + 1) → ℝ) × (Fin (Module.finrank ℝ E + 1) → E) =>
          ∑ i, p.1 i • p.2 i) ''
        ({w : Fin (Module.finrank ℝ E + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ
          Set.univ.pi fun _ : Fin (Module.finrank ℝ E + 1) => s) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hzs, hai, hw0, hw1, hxeq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let : Fintype ι := hfin
      -- Carathéodory: affinely independent families have at most `finrank + 1` members.
      have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        le_trans hai.card_le_finrank_succ (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      -- embed the index type into `Fin (finrank + 1)`
      set f : ι → Fin (Module.finrank ℝ E + 1) :=
        fun j => Fin.castLE hcard ((Fintype.equivFin ι) j) with hf
      have hfinj : Function.Injective f := by
        intro a b hab
        have h2 := congrArg Fin.val hab
        simp only [hf, Fin.val_castLE] at h2
        exact (Fintype.equivFin ι).injective (Fin.ext h2)
      -- pad the family by weight-0 copies of a fixed point of `s`
      set w' : Fin (Module.finrank ℝ E + 1) → ℝ :=
        fun i => if h : ∃ j, f j = i then w h.choose else 0 with hw'
      set z' : Fin (Module.finrank ℝ E + 1) → E :=
        fun i => if h : ∃ j, f j = i then z h.choose else x₀ with hz'
      have hchoose : ∀ (j : ι) (h : ∃ j', f j' = f j), h.choose = j :=
        fun j h => hfinj h.choose_spec
      have hw'f : ∀ j, w' (f j) = w j := fun j => by
        simp only [hw']
        rw [dite_eq_left ⟨j, rfl⟩, hchoose j ⟨j, rfl⟩]
      have hz'f : ∀ j, z' (f j) = z j := fun j => by
        simp only [hz']
        rw [dite_eq_left ⟨j, rfl⟩, hchoose j ⟨j, rfl⟩]
      have hw'zero : ∀ i, i ∉ Finset.univ.image f → w' i = 0 := fun i hi => by
        simp only [hw']
        exact dite_eq_right fun h =>
          hi (Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩)
      have hw'sum : ∑ i, w' i = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
          fun i _ hi => hw'zero i hi]
        rw [Finset.sum_image fun a _ b _ hab => hfinj hab]
        rw [Finset.sum_congr rfl fun j _ => hw'f j]
        exact hw1
      have hsum : ∑ i, w' i • z' i = x := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
          fun i _ hi => by rw [hw'zero i hi, zero_smul]]
        rw [Finset.sum_image fun a _ b _ hab => hfinj hab]
        rw [Finset.sum_congr rfl fun j _ => by rw [hw'f j, hz'f j]]
        exact hxeq
      refine ⟨(w', z'), ⟨⟨fun i => ?_, hw'sum⟩, Set.mem_univ_pi.mpr fun i => ?_⟩, hsum⟩
      · simp only [hw']
        by_cases h : ∃ j, f j = i
        · rw [dite_eq_left h]; exact (hw0 _).le
        · rw [dite_eq_right h]
      · simp only [hz']
        by_cases h : ∃ j, f j = i
        · rw [dite_eq_left h]; exact hzs (Set.mem_range_self _)
        · rw [dite_eq_right h]; exact hx₀
    · rintro x ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => hz i (Set.mem_univ i)) rfl
  rw [himg]
  refine hK.image (continuous_finsetSum _ fun i _ => ?_)
  exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

end CompactConvexHull
end

section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


/-!
# Ingredients of John's ellipsoid theorem

General-purpose results needed by the proof of the John decomposition of identity
(`BasicResults/John.lean`), none of which are specific to convex bodies. Each is a
candidate for upstreaming to Mathlib. The compactness of the convex hull of a compact set,
which the proof also needs, is in `BasicResults/CompactConvexHull.lean`.

* `Real.exp_sub_two_mul_sq_le` and `one_sub_two_mul_sum_sq_le_prod_one_add`: a
  quantitative Weierstrass-type product bound: if `∑ aᵢ = 0` and `|aᵢ| ≤ 1/2`, then
  `∏ (1 + aᵢ) ≥ 1 - 2 ∑ aᵢ²`. This is why a trace-zero perturbation `1 + tH` of the
  identity loses determinant only to *second* order in `t`.
* `Seminorm.exists_inner_le_of_apply`: the supporting-vector form of Hahn–Banach
  dominated by a *seminorm* on an inner product space over `RCLike 𝕜`: every point
  admits a supporting functional `x ↦ re ⟪x, v⟫` of the seminorm attaining its value
  at the point. The extension itself is Mathlib's
  `Module.Dual.exists_extension_of_le_seminorm`; what is added is the representing
  vector `v`.
* `ContinuousLinearMap.exists_trace_repr`, trace duality: every linear functional on
  the endomorphisms of a finite-dimensional inner product space is `A ↦ tr (A ∘ G)`
  for some endomorphism `G`.
-/


open scoped InnerProductSpace ComplexConjugate

/-! ## A quantitative Weierstrass product inequality -/

/-- Pointwise exponential bound: `exp (a - 2a²) ≤ 1 + a` for `a ≥ -1/2`.

This is the elementary inequality behind the second-order determinant bound: it
follows from `1 + x ≤ exp x` applied to `x = 2a² - a`, since
`(1 + 2a² - a) * (1 + a) = 1 + a² (1 + 2a) ≥ 1` when `1 + 2a ≥ 0`. -/
lemma Real.exp_sub_two_mul_sq_le {a : ℝ} (ha : -(1 / 2) ≤ a) :
    Real.exp (a - 2 * a ^ 2) ≤ 1 + a := by
  have h₂ : Real.exp (a - 2 * a ^ 2) = (Real.exp (2 * a ^ 2 - a))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hexp := Real.add_one_le_exp (2 * a ^ 2 - a)
  rw [h₂, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0 : ℝ) ≤ 1 + 2 * a),
    mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + a)
      (by linarith : (0 : ℝ) ≤ Real.exp (2 * a ^ 2 - a) - 1 - (2 * a ^ 2 - a))]

/-- **Weierstrass-type product lower bound.** If `∑ aᵢ = 0` and every `|aᵢ| ≤ 1/2`,
then `∏ (1 + aᵢ) ≥ 1 - 2 ∑ aᵢ²`.

Mathematically: a multiplicative perturbation with vanishing first-order term loses
volume only to second order. Proof: `∏ (1 + aᵢ) ≥ ∏ exp (aᵢ - 2aᵢ²)
= exp (∑ aᵢ - 2 ∑ aᵢ²) = exp (-2 ∑ aᵢ²) ≥ 1 - 2 ∑ aᵢ²`, using
`Real.exp_sub_two_mul_sq_le` and `Real.add_one_le_exp`. -/
lemma one_sub_two_mul_sum_sq_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1 / 2) (hsum : ∑ i ∈ s, a i = 0) :
    1 - 2 * ∑ i ∈ s, a i ^ 2 ≤ ∏ i ∈ s, (1 + a i) := by
  have key : Real.exp (∑ i ∈ s, (a i - 2 * a i ^ 2)) ≤ ∏ i ∈ s, (1 + a i) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      fun i hi => Real.exp_sub_two_mul_sq_le (abs_le.mp (ha i hi)).1
  have hs : ∑ i ∈ s, (a i - 2 * a i ^ 2) = -(2 * ∑ i ∈ s, a i ^ 2) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.mul_sum]
    simp
  calc 1 - 2 * ∑ i ∈ s, a i ^ 2 = -(2 * ∑ i ∈ s, a i ^ 2) + 1 := by ring
    _ ≤ Real.exp (-(2 * ∑ i ∈ s, a i ^ 2)) := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ s, (a i - 2 * a i ^ 2)) := by rw [hs]
    _ ≤ ∏ i ∈ s, (1 + a i) := key

/-! ## Hahn–Banach dominated by a seminorm, inner-product form -/

section SeminormHahnBanach

open RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]

/-- **Hahn–Banach dominated by a seminorm**, inner-product form. For every continuous
seminorm `q` on a finite-dimensional inner product space over `RCLike 𝕜` and every point
`u`, there is a vector `v` whose associated real functional `x ↦ re ⟪x, v⟫` is dominated
by `q` everywhere and attains the value `q u` at `u`.

Mathematically: the convex body `{q ≤ 1}` has a supporting hyperplane at each boundary
point. On the `𝕜`-span of `u` the functional `c • u ↦ c · q u` satisfies `‖f z‖ = q z`
outright, so Mathlib's seminorm Hahn–Banach
(`Module.Dual.exists_extension_of_le_seminorm`) extends it to all of `E` keeping that
bound; the Riesz isomorphism (`InnerProductSpace.toDual`) then represents the extension
by a vector. -/
theorem Seminorm.exists_inner_le_of_apply (q : Seminorm 𝕜 E) (u : E) :
    ∃ v : E, (∀ x, re ⟪x, v⟫_𝕜 ≤ q x) ∧ re ⟪u, v⟫_𝕜 = q u := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨0, fun x => by simp, by simp⟩
  -- `f : c • u ↦ c * q u` on the span of `u`; at `z = c • u` both sides are `‖c‖ * q u`
  set f : Module.Dual 𝕜 (𝕜 ∙ u) :=
    (q u : 𝕜) • (ContinuousLinearEquiv.coord 𝕜 u hu).toLinearMap with hf
  have hcoord : ∀ z : (𝕜 ∙ u), (ContinuousLinearEquiv.coord 𝕜 u hu z) • u = (z : E) :=
    fun z => LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 E u hu z
  have hdom : ∀ z : (𝕜 ∙ u), ‖f z‖ ≤ q z := by
    intro z
    have hq : q (z : E) = ‖ContinuousLinearEquiv.coord 𝕜 u hu z‖ * q u := by
      rw [← hcoord z, map_smul_eq_mul]
    rw [hf]
    simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (apply_nonneg q u), hq]
    exact le_of_eq (mul_comm _ _)
  -- extend to all of `E`, still dominated by `q`
  obtain ⟨g, hg_eq, hg_le⟩ := Module.Dual.exists_extension_of_le_seminorm (𝕜 ∙ u) f hdom
  have hgu : g u = (q u : 𝕜) := by
    rw [hg_eq ⟨u, Submodule.mem_span_singleton_self u⟩, hf]
    simp [RCLike.real_smul_eq_coe_mul]
  -- represent the extension by a vector via Riesz
  set v : E := (InnerProductSpace.toDual 𝕜 E).symm (LinearMap.toContinuousLinearMap g) with hv
  have hre : ∀ x, re ⟪x, v⟫_𝕜 = re (g x) := fun x => by
    rw [← inner_conj_symm x v, RCLike.conj_re, hv, InnerProductSpace.toDual_symm_apply]
    rfl
  exact ⟨v, fun x => (hre x).le.trans ((re_le_norm (g x)).trans (hg_le x)),
    by rw [hre u, hgu, RCLike.ofReal_re]⟩

end SeminormHahnBanach

/-! ## Trace duality for endomorphisms of a finite-dimensional inner product space -/

section TraceDuality

open ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] [CompleteSpace E]

/-- The trace of the adjoint is the conjugate of the trace:
`tr G* = conj (tr G)`. (Compute both traces in an orthonormal basis.) -/
lemma ContinuousLinearMap.trace_adjoint (G : E →L[𝕜] E) :
    LinearMap.trace 𝕜 E ((ContinuousLinearMap.adjoint G : E →L[𝕜] E) : E →ₗ[𝕜] E)
      = starRingEnd 𝕜 (LinearMap.trace 𝕜 E (G : E →ₗ[𝕜] E)) := by
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 E), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

/-- **Trace duality.** Every `𝕜`-linear functional `f` on the continuous endomorphisms of
a finite-dimensional inner product space is of the form `A ↦ tr (A ∘ G)` for some
endomorphism `G`.

The pairing `(G, A) ↦ tr (A ∘ G)` is nondegenerate: testing against `A = G*` gives
`tr (G* ∘ G) = ∑ᵢ ‖G eᵢ‖²`. So `G ↦ tr (· ∘ G)` is an injective linear map into the
dual, hence surjective by equality of dimensions. -/
theorem ContinuousLinearMap.exists_trace_repr (f : (E →L[𝕜] E) →ₗ[𝕜] 𝕜) :
    ∃ G : E →L[𝕜] E, ∀ A : E →L[𝕜] E,
      f A = LinearMap.trace 𝕜 E ((A : E →ₗ[𝕜] E) ∘ₗ (G : E →ₗ[𝕜] E)) := by
  classical
  have : FiniteDimensional 𝕜 (E →L[𝕜] E) :=
    Module.Finite.equiv
      (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] E) ≃ₗ[𝕜] (E →L[𝕜] E))
  -- the pairing `G ↦ (A ↦ tr (A ∘ G))`, as a linear map into the dual
  set J : (E →L[𝕜] E) →ₗ[𝕜] Module.Dual 𝕜 (E →L[𝕜] E) :=
    { toFun := fun G =>
        { toFun := fun A => LinearMap.trace 𝕜 E ((A : E →ₗ[𝕜] E) ∘ₗ (G : E →ₗ[𝕜] E))
          map_add' := fun A B => by
            simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.add_comp, map_add]
          map_smul' := fun c A => by
            simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_comp, map_smul,
              RingHom.id_apply] }
      map_add' := fun G₁ G₂ => by
        ext A
        simp only [ContinuousLinearMap.toLinearMap_add, LinearMap.comp_add, map_add,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c G => by
        ext A
        simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.comp_smul, map_smul,
          LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply] } with hJ
  -- injectivity: test against the adjoint
  have hJinj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    have h0 : LinearMap.trace 𝕜 E
        (((ContinuousLinearMap.adjoint G : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ (G : E →ₗ[𝕜] E))
          = 0 := by
      have h := DFunLike.congr_fun hG (ContinuousLinearMap.adjoint G)
      simpa [hJ] using h
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis 𝕜 E)] at h0
    have hterm : ∀ i, ⟪stdOrthonormalBasis 𝕜 E i,
        ((((ContinuousLinearMap.adjoint G : E →L[𝕜] E) : E →ₗ[𝕜] E)
          ∘ₗ (G : E →ₗ[𝕜] E)) (stdOrthonormalBasis 𝕜 E i))⟫_𝕜
        = ((‖G (stdOrthonormalBasis 𝕜 E i)‖ : 𝕜) ^ 2) := fun i => by
      rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    rw [Finset.sum_congr rfl fun i _ => hterm i] at h0
    -- a sum of squares of norms vanishes, so `G` kills an orthonormal basis
    have hreal : ∑ i, ‖G (stdOrthonormalBasis 𝕜 E i)‖ ^ 2 = 0 := by
      have h1 : ((∑ i, ‖G (stdOrthonormalBasis 𝕜 E i)‖ ^ 2 : ℝ) : 𝕜) = 0 := by
        push_cast
        exact h0
      exact_mod_cast h1
    have hzero : ∀ i, G (stdOrthonormalBasis 𝕜 E i) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hreal i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hi)
    apply ContinuousLinearMap.coe_injective
    apply Module.Basis.ext (stdOrthonormalBasis 𝕜 E).toBasis
    intro i
    simp [hzero i]
  -- surjectivity by dimension count
  have hJsurj : Function.Surjective J := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hJinj, Subspace.dual_finrank_eq]
  obtain ⟨G, hG⟩ := hJsurj f
  exact ⟨G, fun A => (DFunLike.congr_fun hG A).symm⟩

end TraceDuality
end

section
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/


/-!
# John's ellipsoid: the maximal-volume position

This is the first step towards the Kadets–Snobar and Garling–Gordon projection
theorems (`BasicResults/KadetsSnobar.lean`, `BasicResults/GarlingGordon.lean`),
whose sharp `‖P‖ ≤ √n` bounds rest on John's ellipsoid theorem (absent from
Mathlib). Everything is done over an arbitrary `RCLike` field `𝕜` (so both the
real and complex cases are covered at once).

We model an ellipsoid inside a symmetric convex body as the image `T (B₂)` of the
Euclidean unit ball under a continuous linear map `T : 𝕜^k →L 𝕜^k`; its volume is
proportional to `‖det T‖`. The body is described by a norm, given here as a
`Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))` `p` that is equivalent to the Euclidean
norm (`c‖x‖ ≤ p x ≤ C‖x‖`, `c > 0`). The ellipsoid `T (B₂)` lies in the body
`{p ≤ 1}` exactly when `T` is *feasible*: `p (T u) ≤ ‖u‖` for all `u`.

## Main results

* `John.exists_maxVolume`: among the feasible operators there is one, `T₀`, of
  maximal `‖det‖`; it is invertible (`det ≠ 0`). This is the maximal-volume
  inscribed ellipsoid.
* `John.exists_johnPosition`: the John position along any continuous linear
  equivalence `L : 𝕜^k ≃L W`: an equivalence `M` and a body seminorm `q` with
  `q u ≤ ‖u‖`, `‖det S‖ ≤ 1` for every feasible `S`, and `‖M z‖ = q z`. The
  common core of both projection theorems below.
* `John.john_decomposition`: the **decomposition of identity** in John position,
  `∑ᵢ cᵢ uᵢ⊗uᵢ = id` over contact points with `∑ᵢ cᵢ = dim`. By the classical
  variational argument: Hahn–Banach separation of `k⁻¹ • id` from the
  compact convex hull of the contact projections, trace duality to produce a
  self-adjoint trace-zero improving direction, the first-order perturbation
  `(1-ρ)⁻¹ • (id + tH)` to contradict maximality, and Carathéodory to extract the
  finite combination. The general-purpose ingredients (compactness of convex hulls,
  seminorm Hahn–Banach, trace duality, the product bound `∏(1+aᵢ) ≥ 1-2∑aᵢ²`) live
  in `BasicResults/CompactConvexHull.lean` and `BasicResults/JohnIngredients.lean`.
* `John.exists_projection`, **Kadets–Snobar**: every finite-dimensional subspace
  of a normed `𝕜`-space is the range of a projection `P` with `‖P‖ ≤ √(dim)`. Its
  analytic core is the weighted Cauchy–Schwarz bound `John.norm_sum_weight_smul_le`.
* `John.exists_projection_ker`, **Garling–Gordon** (ε-form), dual to
  Kadets–Snobar: every closed subspace `M` with finite-dimensional quotient is the
  kernel of a projection `P` with `‖P‖ ≤ √(codim M) + ε`, for every `ε > 0`. Built
  on the dual `(X ⧸ M)*`, representing contact points via `Φ.flip` (avoiding the
  topological double dual).
-/


universe u

open scoped InnerProductSpace ComplexConjugate

open RCLike (re)

namespace John

variable {𝕜 : Type u} [RCLike 𝕜] {k : ℕ}

/-- An operator `T : 𝕜^k →L 𝕜^k` is *feasible* for the body seminorm `p` when the
image `T (B₂)` of the Euclidean unit ball lies in `{p ≤ 1}`, i.e. `p (T u) ≤ ‖u‖`
for every `u`. -/
def Feasible (p : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))) :
    Set (EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)) :=
  {T | ∀ u, p (T u) ≤ ‖u‖}

/-- The feasible set is closed: for each `u`, `T ↦ p (T u)` is continuous. -/
lemma isClosed_feasible (p : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k)))
    (hp : Continuous p) : IsClosed (Feasible p) := by
  rw [Feasible, Set.ofPred_forall]
  refine isClosed_iInter fun u => isClosed_le ?_ continuous_const
  exact hp.comp (continuous_id.clm_apply continuous_const)

/-- The feasible set is bounded: `c‖x‖ ≤ p x` forces `‖T‖ ≤ 1/c`. -/
lemma feasible_subset_closedBall (p : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k)))
    {c : ℝ} (hc : 0 < c) (hlo : ∀ x, c * ‖x‖ ≤ p x) :
    Feasible p ⊆ Metric.closedBall 0 (1 / c) := by
  intro T hT
  simp only [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have h1 : c * ‖T u‖ ≤ ‖u‖ := le_trans (hlo (T u)) (hT u)
  have h2 : ‖T u‖ ≤ ‖u‖ / c := by rw [le_div_iff₀ hc]; linarith
  exact h2.trans_eq (by rw [one_div, inv_mul_eq_div])

/-- **Maximal-volume inscribed ellipsoid.** For a body seminorm `p` equivalent to
the Euclidean norm (`c‖x‖ ≤ p x ≤ C‖x‖`, `c > 0`), among the feasible operators
there is one of maximal `‖det‖`, and it is invertible. -/
theorem exists_maxVolume (p : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k)))
    (hp : Continuous p) {c : ℝ} (hc : 0 < c) (hlo : ∀ x, c * ‖x‖ ≤ p x)
    {C : ℝ} (hup : ∀ x, p x ≤ C * ‖x‖) :
    ∃ T ∈ Feasible p, T.det ≠ 0 ∧ ∀ S ∈ Feasible p, ‖S.det‖ ≤ ‖T.det‖ := by
  classical
  set C' : ℝ := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hup' : ∀ x, p x ≤ C' * ‖x‖ := fun x =>
    (hup x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- A small multiple of the identity is feasible: gives nonemptiness.
  set δ : ℝ := 1 / (C' + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ * C' ≤ 1 := by
    rw [hδ, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  set T₀ : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
    (δ : 𝕜) • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)) with hT₀
  have hT₀feas : T₀ ∈ Feasible p := by
    intro u
    have hpu : p (T₀ u) = δ * p u := by
      rw [hT₀]
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hδpos]
    rw [hpu]
    calc δ * p u ≤ δ * (C' * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hup' u) hδpos.le
      _ = (δ * C') * ‖u‖ := by ring
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hδ1 (norm_nonneg _)
      _ = ‖u‖ := one_mul _
  -- The determinant is continuous and the feasible set is compact.
  have : ProperSpace (EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)) :=
    FiniteDimensional.proper_rclike 𝕜 _
  have hcompact : IsCompact (Feasible p) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_feasible p hp)
      (Metric.isBounded_closedBall.subset (feasible_subset_closedBall p hc hlo))
  obtain ⟨T, hTfeas, hTmax⟩ :=
    hcompact.exists_isMaxOn ⟨T₀, hT₀feas⟩
      (continuous_norm.comp ContinuousLinearMap.continuous_det).continuousOn
  refine ⟨T, hTfeas, ?_, fun S hS => hTmax hS⟩
  -- `det T₀ = δ ^ (finrank) ≠ 0`, and `‖det T‖ ≥ ‖det T₀‖ > 0`, so `det T ≠ 0`.
  have hcoe : (T₀ : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))
      = (δ : 𝕜) • LinearMap.id := by rw [hT₀]; ext x; simp
  have hval : T₀.det = (δ : 𝕜) ^ Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k)) := by
    simp only [ContinuousLinearMap.det, hcoe, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdet₀ne : T₀.det ≠ 0 := by
    rw [hval]; exact pow_ne_zero _ (by exact_mod_cast ne_of_gt hδpos)
  have hpos : 0 < ‖T.det‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hdet₀ne) (hTmax hT₀feas)
  exact fun h => by simp [h] at hpos

/-- **John position along an equivalence.** Given a continuous linear equivalence
`L : 𝕜^k ≃L W` onto a normed space `W` (with `0 < k`), there are an equivalence
`M : 𝕜^k ≃L W` and a body seminorm `q` in *John position*: `q` is continuous, the
identity is feasible for `q` (`q u ≤ ‖u‖`), every feasible operator has `‖det‖ ≤ 1`,
and `q` is the pullback of the norm of `W` along `M` (`‖M z‖ = q z`).

Mathematically: pull the norm of `W` back to a body seminorm `p = ‖L ·‖` on `𝕜^k`
(equivalent to the Euclidean norm since `L` is an equivalence and `k > 0`), take a
maximal-volume feasible operator `T₀` (`exists_maxVolume`), and set `q = p ∘ T₀`,
`M = L ∘ T₀`. This is the common core of the Kadets–Snobar and Garling–Gordon
projection theorems below. -/
theorem exists_johnPosition {W : Type u} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (hk : 0 < k) (L : EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] W) :
    ∃ (M : EuclideanSpace 𝕜 (Fin k) ≃L[𝕜] W)
      (q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))),
      Continuous q ∧ (∀ u, q u ≤ ‖u‖) ∧ (∀ S ∈ Feasible q, ‖S.det‖ ≤ 1) ∧
      ∀ z, ‖M z‖ = q z := by
  classical
  -- the body seminorm `p x = ‖L x‖`, equivalent to the Euclidean norm
  set p : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k)) :=
    (normSeminorm 𝕜 W).comp (L : EuclideanSpace 𝕜 (Fin k) →L[𝕜] W).toLinearMap with hpdef
  have hp_apply : ∀ x, p x = ‖L x‖ := fun x => by
    simp only [hpdef, Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_coe]
  have hpc : Continuous p := by
    refine (continuous_norm.comp L.continuous).congr fun x => ?_
    exact (hp_apply x).symm
  -- upper bound `p x ≤ ‖L‖ ‖x‖`
  have hup : ∀ x, p x ≤ ‖(L : EuclideanSpace 𝕜 (Fin k) →L[𝕜] W)‖ * ‖x‖ := fun x => by
    rw [hp_apply]
    exact (L : EuclideanSpace 𝕜 (Fin k) →L[𝕜] W).le_opNorm x
  -- lower bound `‖L.symm‖⁻¹ ‖x‖ ≤ p x`; the constant is positive since `0 < k`
  set D : ℝ := ‖(L.symm : W →L[𝕜] EuclideanSpace 𝕜 (Fin k))‖ with hD
  have hDpos : 0 < D := by
    have hne : (L.symm : W →L[𝕜] EuclideanSpace 𝕜 (Fin k)) ≠ 0 := by
      intro hzero
      have he1 : ‖(EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : 𝕜))‖ = 1 := by
        rw [PiLp.norm_single, norm_one]
      have hcontra : (EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : 𝕜)) = 0 := by
        have h2 : (L.symm : W →L[𝕜] EuclideanSpace 𝕜 (Fin k))
            (L (EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : 𝕜))) = 0 := by
          rw [hzero]; rfl
        rwa [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h2
      rw [hcontra, norm_zero] at he1
      exact one_ne_zero he1.symm
    rw [hD]
    rcases eq_or_lt_of_le (norm_nonneg (L.symm : W →L[𝕜] EuclideanSpace 𝕜 (Fin k))) with h | h
    · exact absurd ((ContinuousLinearMap.opNorm_zero_iff _).mp h.symm) hne
    · exact h
  have hlo : ∀ x, D⁻¹ * ‖x‖ ≤ p x := fun x => by
    have hbound : ‖x‖ ≤ D * p x := by
      rw [hp_apply]
      have e : ‖x‖ = ‖(L.symm : W →L[𝕜] EuclideanSpace 𝕜 (Fin k)) (L x)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply]
      rw [e]
      exact (L.symm : W →L[𝕜] EuclideanSpace 𝕜 (Fin k)).le_opNorm (L x)
    have h2 := mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos.mpr hDpos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hDpos), one_mul] at h2
  -- the maximal-volume ellipsoid `T₀` and the John-position seminorm `q = p ∘ T₀`
  obtain ⟨T₀, hT₀feas, hT₀det, hT₀max⟩ :=
    exists_maxVolume p hpc (inv_pos.mpr hDpos) hlo hup
  set q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k)) := p.comp T₀.toLinearMap with hqdef
  have hq1 : ∀ u, q u ≤ ‖u‖ := fun u => by
    rw [hqdef, Seminorm.comp_apply]; exact hT₀feas u
  have hqc : Continuous q := by
    rw [hqdef]; exact hpc.comp T₀.continuous
  have hqmax : ∀ S ∈ Feasible q, ‖S.det‖ ≤ 1 := fun S hS => by
    have hTS : T₀.comp S ∈ Feasible p := fun u => by
      have h := hS u
      rw [hqdef, Seminorm.comp_apply, ContinuousLinearMap.coe_coe] at h
      simpa [ContinuousLinearMap.comp_apply] using h
    have hdc : (T₀.comp S).det = T₀.det * S.det := by
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    have hle := hT₀max (T₀.comp S) hTS
    rw [hdc, norm_mul] at hle
    exact (mul_le_iff_le_one_right (norm_pos_iff.mpr hT₀det)).mp hle
  -- the composite equivalence `M = L ∘ T₀`
  refine ⟨(T₀.toContinuousLinearEquivOfDetNeZero hT₀det).trans L, q, hqc, hq1, hqmax,
    fun z => ?_⟩
  rw [ContinuousLinearEquiv.trans_apply,
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply, hqdef,
    Seminorm.comp_apply, ContinuousLinearMap.coe_coe, hp_apply]

/-- The **contact set** of a body seminorm `q`: unit vectors `u` whose associated
linear functional `x ↦ re ⟪x, u⟫` is dominated by `q`. These are the points where
the Euclidean unit sphere touches the boundary `{q = 1}` with a shared supporting
hyperplane; the John decomposition of identity is supported on this set. -/
def Contact (q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))) :
    Set (EuclideanSpace 𝕜 (Fin k)) :=
  {u | ‖u‖ = 1 ∧ ∀ x, re ⟪x, u⟫_𝕜 ≤ q x}

/-- The contact set is compact: it is a closed subset of the (compact) unit
sphere. -/
lemma isCompact_contact (q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))) :
    IsCompact (Contact q) := by
  have hsub : Contact q ⊆ Metric.sphere 0 1 := fun u hu => by
    simpa using hu.1
  have hcl : IsClosed (Contact q) := by
    have heq : Contact q =
        {u : EuclideanSpace 𝕜 (Fin k) | ‖u‖ = 1} ∩ ⋂ x, {u | re ⟪x, u⟫_𝕜 ≤ q x} := by
      ext u
      simp only [Contact, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    refine (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_iInter fun x => isClosed_le ?_ continuous_const)
    exact RCLike.continuous_re.comp (continuous_const.inner continuous_id)
  exact (isCompact_sphere 0 1).of_isClosed_subset hcl hsub

/-- The self-adjoint **rank-one operator** `u ⊗ u : x ↦ ⟪u, x⟫ • u`. The John
decomposition of identity expresses `id` as a positive combination of these over
contact points. -/
noncomputable def rankOneSA (u : EuclideanSpace 𝕜 (Fin k)) :
    EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
  (innerSL 𝕜 u).smulRight u

@[simp] lemma rankOneSA_apply (u x : EuclideanSpace 𝕜 (Fin k)) :
    rankOneSA u x = ⟪u, x⟫_𝕜 • u := rfl

/-- **Contact support.** A contact point `u` has `‖⟪x, u⟫‖ ≤ q x` for all `x`:
choosing a unit phase `a` with `re ⟪a • x, u⟫ = ‖⟪x, u⟫‖`, the contact bound and
`𝕜`-homogeneity of `q` give the claim. -/
lemma norm_inner_le_of_contact {q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))}
    {u : EuclideanSpace 𝕜 (Fin k)} (hu : u ∈ Contact q) (x : EuclideanSpace 𝕜 (Fin k)) :
    ‖⟪x, u⟫_𝕜‖ ≤ q x := by
  rcases eq_or_ne (⟪x, u⟫_𝕜) 0 with h | h
  · rw [h, norm_zero]; exact apply_nonneg q x
  · set c := ⟪x, u⟫_𝕜 with hcdef
    have hcnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hkey : re ⟪(c / (‖c‖ : 𝕜)) • x, u⟫_𝕜 = ‖c‖ := by
      rw [inner_smul_left, map_div₀, RCLike.conj_ofReal, div_mul_eq_mul_div,
        RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_div, RCLike.ofReal_re,
        pow_two, mul_div_assoc, div_self hcnorm, mul_one]
    have hle := hu.2 ((c / (‖c‖ : 𝕜)) • x)
    rw [hkey, map_smul_eq_mul, norm_div, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg c), div_self hcnorm, one_mul] at hle
    exact hle

/-- **Quadratic form of a decomposition of identity.** If
`∑ᵢ ((cᵢ:𝕜) · ⟪uᵢ, x⟫) • uᵢ = x` for all `x`, then `∑ᵢ cᵢ · ‖⟪uᵢ, z⟫‖² = ‖z‖²`. -/
lemma sum_weight_inner_sq {N : ℕ} (c : Fin N → ℝ) (u : Fin N → EuclideanSpace 𝕜 (Fin k))
    (hdec : ∀ x, ∑ i, ((c i : 𝕜) * ⟪u i, x⟫_𝕜) • u i = x) (z : EuclideanSpace 𝕜 (Fin k)) :
    ∑ i, c i * ‖⟪u i, z⟫_𝕜‖ ^ 2 = ‖z‖ ^ 2 := by
  have h : re ⟪(∑ i, ((c i : 𝕜) * ⟪u i, z⟫_𝕜) • u i), z⟫_𝕜 = re ⟪z, z⟫_𝕜 := by
    rw [hdec z]
  rw [sum_inner, map_sum, inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, map_mul (starRingEnd 𝕜), RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.re_ofReal_mul, RCLike.ofReal_re]

/-- **Weighted Cauchy–Schwarz.** For nonnegative weights `cᵢ`,
`∑ᵢ cᵢ tᵢ ≤ √(∑ᵢ cᵢ) · √(∑ᵢ cᵢ tᵢ²)`.

Cauchy–Schwarz applied to the vectors `(√cᵢ)` and `(√cᵢ · tᵢ)`. Paired with a
decomposition of identity (where `∑ᵢ cᵢ` is the dimension) this is what turns a
quadratic bound into the linear bound needed for a projection norm. -/
lemma sum_weight_mul_le_sqrt {N : ℕ} (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i) (t : Fin N → ℝ) :
    ∑ i, c i * t i ≤ Real.sqrt (∑ i, c i) * Real.sqrt (∑ i, c i * t i ^ 2) := by
  have hcsum : 0 ≤ ∑ i, c i := Finset.sum_nonneg fun i _ => hc i
  have hquad : 0 ≤ ∑ i, c i * t i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  -- Cauchy–Schwarz for the two vectors `√cᵢ` and `√cᵢ · tᵢ`.
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (c i)) (fun i => Real.sqrt (c i) * t i)
  have e1 : ∀ i, Real.sqrt (c i) * (Real.sqrt (c i) * t i) = c i * t i := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hc i)]
  have e2 : ∀ i, (Real.sqrt (c i)) ^ 2 = c i := fun i => Real.sq_sqrt (hc i)
  have e3 : ∀ i, (Real.sqrt (c i) * t i) ^ 2 = c i * t i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  simp only [e1, e2, e3] at h
  -- `(∑ cᵢtᵢ)² ≤ (∑ cᵢ)(∑ cᵢtᵢ²)`, so the claim follows by taking square roots.
  calc ∑ i, c i * t i ≤ |∑ i, c i * t i| := le_abs_self _
    _ = Real.sqrt ((∑ i, c i * t i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i, c i) * ∑ i, c i * t i ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (∑ i, c i) * Real.sqrt (∑ i, c i * t i ^ 2) := Real.sqrt_mul hcsum _

/-! ### Ingredients for the John decomposition of identity

The proof of `john_decomposition` below is the classical variational argument
(F. John; K. Ball, *An elementary introduction to modern convex geometry*):

1. `mem_contact_of_apply_eq_one`: every unit vector where the body touches the
   Euclidean sphere is a contact point (Hahn–Banach for the seminorm `q`).
2. `exists_selfAdjoint_of_not_mem_convexHull`: if `k⁻¹ • id` did *not* lie in the
   convex hull of the contact projections `uᵢ ⊗ uᵢ`, geometric Hahn–Banach separation
   plus trace duality would produce a self-adjoint, trace-zero `H` with
   `re ⟪u, H u⟫ ≤ -δ < 0` at every contact point.
3. `no_neg_direction_of_maxVolume`: no such `H` exists, since for small `t > 0` the operator
   `(1 - ρ)⁻¹ • (id + t H)` would be feasible with `‖det‖ > 1`, because the feasibility
   slack grows linearly in `t` while (trace being zero) the determinant only loses
   `O(t²)`, contradicting the John-position maximality. Its four ingredients are the
   compactness gap `exists_gap_of_lt_one_on_compact`, the norm estimate
   `norm_add_smul_le_of_inner_le`, the rescaling step
   `smul_mem_feasible_of_le_on_sphere`, and the determinant bound
   `one_sub_le_norm_det_one_add_smul`.
4. Carathéodory (`mem_convexHull_iff_exists_fintype`) turns hull membership into the
   finite positive combination.
-/

/-- **Every touching point is a contact point.** If `q ≤ ‖·‖` and `u` is a unit vector
with `q u = 1`, then `u ∈ Contact q`. The supporting functional of `{q ≤ 1}` at `u`
produced by seminorm-Hahn–Banach (`Seminorm.exists_inner_le_of_apply`) is represented by
a vector `v` with `re ⟪u, v⟫ = 1` and `‖v‖ ≤ 1`; equality in Cauchy–Schwarz forces
`v = u`, so `u` itself supports the body. -/
lemma mem_contact_of_apply_eq_one {q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))}
    (hq1 : ∀ x, q x ≤ ‖x‖) {u : EuclideanSpace 𝕜 (Fin k)} (hu : ‖u‖ = 1) (hqu : q u = 1) :
    u ∈ Contact q := by
  obtain ⟨v, hvle, hvu⟩ := q.exists_inner_le_of_apply u
  rw [hqu] at hvu
  have hv1 : ‖v‖ ≤ 1 := by
    have h := (hvle v).trans (hq1 v)
    rw [inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
  have hveq : v = u := by
    have hsub : ‖u - v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), hu, hvu]
      nlinarith [hv1, norm_nonneg v]
    have h0 : ‖u - v‖ = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsub (sq_nonneg _))
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  refine ⟨hu, fun x => ?_⟩
  have h := hvle x
  rwa [hveq] at h

/-- The map `u ↦ u ⊗ u` sending a vector to its rank-one projection is continuous. -/
lemma continuous_rankOneSA :
    Continuous fun u : EuclideanSpace 𝕜 (Fin k) => rankOneSA (𝕜 := 𝕜) u := by
  show Continuous fun u : EuclideanSpace 𝕜 (Fin k) => (innerSL 𝕜 u).smulRight u
  have h : Continuous fun u : EuclideanSpace 𝕜 (Fin k) =>
      ContinuousLinearMap.smulRightL 𝕜 (EuclideanSpace 𝕜 (Fin k))
        (EuclideanSpace 𝕜 (Fin k)) (innerSL 𝕜 u) :=
    (ContinuousLinearMap.smulRightL 𝕜 (EuclideanSpace 𝕜 (Fin k))
      (EuclideanSpace 𝕜 (Fin k))).continuous.comp (innerSL 𝕜).continuous
  simpa using h.clm_apply continuous_id

/-- The trace of `(u ⊗ u) ∘ G` is the quadratic-form value `⟪u, G u⟫`. -/
lemma trace_rankOneSA_comp (u : EuclideanSpace 𝕜 (Fin k))
    (G : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)) :
    LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
      ((rankOneSA u : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) ∘ₗ
        (G : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))) = ⟪u, G u⟫_𝕜 := by
  have hcomp : (rankOneSA u : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) ∘ₗ
      (G : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))
      = LinearMap.smulRight
          (((innerSL 𝕜 u).comp G : EuclideanSpace 𝕜 (Fin k) →L[𝕜] 𝕜) :
            EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] 𝕜) u := by
    ext x
    simp [rankOneSA_apply]
  rw [hcomp, LinearMap.trace_smulRight]
  simp

/-- **The separation step of John's theorem.** If, in John position, `k⁻¹ • id` is not a
convex combination of contact projections `u ⊗ u`, then some self-adjoint trace-zero
direction `H` improves all contact points at once: `re ⟪u, H u⟫ ≤ -δ < 0` on `Contact q`.

Proof: the contact set is compact, so the set of its rank-one projections is compact and
(in finite dimensions) its convex hull is compact, hence closed; geometric Hahn–Banach
(`RCLike.geometric_hahn_banach_closed_point`) separates `k⁻¹ • id` from it. Trace duality
(`ContinuousLinearMap.exists_trace_repr`) writes the separating functional as
`A ↦ tr (A ∘ G)`; on rank-one projections this evaluates to `re ⟪u, G u⟫`
(`trace_rankOneSA_comp`). Passing to the self-adjoint part of `G` and subtracting the
right multiple of the identity makes the trace zero without changing the inequality. -/
lemma exists_selfAdjoint_of_not_mem_convexHull (hk : 0 < k)
    {q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))}
    (hmem : ((k : ℝ)⁻¹ • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)))
      ∉ convexHull ℝ (rankOneSA '' Contact q)) :
    ∃ (H : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)) (δ : ℝ), 0 < δ ∧
      IsSelfAdjoint H ∧
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
        (H : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) = 0 ∧
      ∀ u ∈ Contact q, re ⟪u, H u⟫_𝕜 ≤ -δ := by
  classical
  have : FiniteDimensional ℝ
      (EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)) :=
    Module.Finite.trans 𝕜 (EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k))
  -- the convex hull of the contact projections is compact, hence closed
  have hcompact : IsCompact (convexHull ℝ (rankOneSA '' Contact q)) :=
    ((isCompact_contact q).image continuous_rankOneSA).convexHull
  -- separate the point from the closed convex hull
  obtain ⟨f, β, hfs, hfx⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (convex_convexHull ℝ _) hcompact.isClosed hmem
  -- represent the separating functional by trace duality
  obtain ⟨G, hG⟩ := ContinuousLinearMap.exists_trace_repr (𝕜 := 𝕜) f.toLinearMap
  have hfu : ∀ u : EuclideanSpace 𝕜 (Fin k), f (rankOneSA u) = ⟪u, G u⟫_𝕜 := fun u => by
    have h := hG (rankOneSA u)
    rwa [trace_rankOneSA_comp] at h
  have hfid : f (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)))
      = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
          (G : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) := by
    have h := hG (ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)))
    rwa [ContinuousLinearMap.coe_id, LinearMap.id_comp] at h
  -- the self-adjoint part of `G`, normalized to trace zero
  set H₀ : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
    ((((1 : ℝ) / 2 : ℝ)) : 𝕜) • (G + ContinuousLinearMap.adjoint G) with hH₀
  set τ : ℝ := re (LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
    (G : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))) / k with hτ
  set H : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
    H₀ - ((τ : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)) with hH
  -- pointwise form of `H`
  have hHapp : ∀ w, H w = ((((1 : ℝ) / 2 : ℝ)) : 𝕜) • (G w + ContinuousLinearMap.adjoint G w)
      - ((τ : ℝ) : 𝕜) • w := fun w => by
    simp only [hH, hH₀, sub_apply, smul_apply,
      add_apply, ContinuousLinearMap.id_apply]
  -- `H` is self-adjoint: its quadratic form is symmetric
  have hHsa : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    show ⟪H x, y⟫_𝕜 = ⟪x, H y⟫_𝕜
    rw [hHapp x, hHapp y]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, RCLike.conj_ofReal,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  -- traces
  have htrH₀ : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
      (H₀ : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))
      = ((re (LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
          (G : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))) : ℝ) : 𝕜) := by
    rw [hH₀, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
      map_smul, map_add, ContinuousLinearMap.trace_adjoint, RCLike.add_conj, smul_eq_mul]
    push_cast
    ring
  have htrH : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
      (H : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) = 0 := by
    have hkK : ((k : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    rw [hH, ContinuousLinearMap.toLinearMap_sub, map_sub, htrH₀, ContinuousLinearMap.toLinearMap_smul,
      map_smul, ContinuousLinearMap.coe_id, LinearMap.trace_id, finrank_euclideanSpace_fin,
      hτ, smul_eq_mul]
    push_cast
    field_simp
    ring
  -- the gap
  set δ : ℝ := re (f ((k : ℝ)⁻¹ • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)))) - β
    with hδdef
  have hδpos : 0 < δ := sub_pos.mpr hfx
  -- the quadratic form of the self-adjoint part is that of `G`
  have hquad : ∀ w : EuclideanSpace 𝕜 (Fin k),
      re ⟪w, ((((1 : ℝ) / 2 : ℝ)) : 𝕜) • (G w + ContinuousLinearMap.adjoint G w)⟫_𝕜
        = re ⟪w, G w⟫_𝕜 := fun w => by
    have h2 : re ⟪w, ContinuousLinearMap.adjoint G w⟫_𝕜 = re ⟪w, G w⟫_𝕜 := by
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm w (G w), RCLike.conj_re]
    rw [inner_smul_right, RCLike.re_ofReal_mul, inner_add_right, map_add, h2]
    ring
  have hτre : re (f ((k : ℝ)⁻¹ • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)))) = τ := by
    rw [ContinuousLinearMap.map_smul_of_tower, RCLike.smul_re, hfid, hτ]
    ring
  refine ⟨H, δ, hδpos, hHsa, htrH, fun u hu => ?_⟩
  -- the contact bound
  have h1 : re (f (rankOneSA u)) < β :=
    hfs _ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hu))
  rw [hfu u] at h1
  have h2 : re ⟪u, H u⟫_𝕜 = re ⟪u, G u⟫_𝕜 - τ := by
    rw [hHapp u, inner_sub_right, map_sub, hquad u, inner_smul_right,
      RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hu.1]
    ring
  rw [h2, hδdef, hτre]
  linarith

/-- **Uniform gap on a compact set.** If a continuous seminorm satisfies `q < 1` on a
compact set `C`, it stays below `1 - η` on `C` for a uniform `0 < η ≤ 1` (extreme value
theorem; `η ≤ 1` because `q ≥ 0`). -/
lemma exists_gap_of_lt_one_on_compact {q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))}
    (hqc : Continuous q) {C : Set (EuclideanSpace 𝕜 (Fin k))} (hC : IsCompact C)
    (hlt : ∀ u ∈ C, q u < 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ u ∈ C, q u ≤ 1 - η := by
  rcases C.eq_empty_or_nonempty with hCe | hCne
  · exact ⟨1 / 2, by norm_num, by norm_num,
      fun u hu => absurd (hCe ▸ hu) (Set.notMem_empty u)⟩
  · obtain ⟨u₀, hu₀C, hu₀max⟩ := hC.exists_isMaxOn hCne hqc.continuousOn
    refine ⟨1 - q u₀, by linarith [hlt u₀ hu₀C], by linarith [apply_nonneg q u₀], ?_⟩
    intro u hu
    linarith [(isMaxOn_iff.mp hu₀max) u hu]

/-- **Rescaling to feasibility.** If `q (T u) ≤ s` for every unit vector `u` (with
`s > 0`), then `s⁻¹ • T` is feasible for `q`: by homogeneity, `q (T x) ≤ s ‖x‖` for
every `x`. Part of the John's-ellipsoid perturbation argument. -/
lemma smul_mem_feasible_of_le_on_sphere {q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))}
    {T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)} {s : ℝ} (hs : 0 < s)
    (hT : ∀ u, ‖u‖ = 1 → q (T u) ≤ s) : ((s⁻¹ : ℝ) : 𝕜) • T ∈ Feasible q := by
  intro x
  rw [smul_apply, map_smul_eq_mul, RCLike.norm_ofReal,
    abs_of_pos (inv_pos.mpr hs)]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set u : EuclideanSpace 𝕜 (Fin k) := ((‖x‖⁻¹ : ℝ) : 𝕜) • x with hudef
    have hun : ‖u‖ = 1 := by
      rw [hudef, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxn),
        inv_mul_cancel₀ hxn.ne']
    have hxu : x = ((‖x‖ : ℝ) : 𝕜) • u := by
      rw [hudef, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hxn.ne',
        RCLike.ofReal_one, one_smul]
    have hTx : q (T x) = ‖x‖ * q (T u) := by
      conv_lhs => rw [hxu]
      rw [map_smul, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hxn]
    rw [hTx]
    calc s⁻¹ * (‖x‖ * q (T u)) ≤ s⁻¹ * (‖x‖ * s) := by
          have h3 : ‖x‖ * q (T u) ≤ ‖x‖ * s :=
            mul_le_mul_of_nonneg_left (hT u hun) hxn.le
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = s⁻¹ * s * ‖x‖ := by ring
      _ = ‖x‖ := by rw [inv_mul_cancel₀ hs.ne', one_mul]

/-- **Linear norm shrinking near the touching set.** If `re ⟪u, H u⟫ ≤ -(δ/2)` at a
unit vector `u`, then `‖u + t • H u‖ ≤ 1 - tδ/4` for `0 < t` with `t‖H‖² ≤ δ/2` and
`tδ ≤ 4`: expanding the square,
`‖u + tHu‖² ≤ 1 - tδ + t²‖H‖² ≤ 1 - tδ/2 ≤ (1 - tδ/4)²`.
This is the first-order feasibility gain of the John perturbation. -/
lemma norm_add_smul_le_of_inner_le
    {H : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)}
    {u : EuclideanSpace 𝕜 (Fin k)} (hu : ‖u‖ = 1) {t δ : ℝ} (ht0 : 0 < t)
    (h1 : t * ‖H‖ ^ 2 ≤ δ / 2) (h2 : t * δ ≤ 4)
    (hA : re ⟪u, H u⟫_𝕜 ≤ -(δ / 2)) :
    ‖u + ((t : ℝ) : 𝕜) • H u‖ ≤ 1 - t * δ / 4 := by
  have hHu : ‖H u‖ ≤ ‖H‖ := by simpa [hu] using H.le_opNorm u
  have hnorm : ‖u + ((t : ℝ) : 𝕜) • H u‖ ^ 2 ≤ 1 - t * δ / 2 := by
    rw [norm_add_sq (𝕜 := 𝕜), hu, inner_smul_right, norm_smul,
      RCLike.re_ofReal_mul, RCLike.norm_ofReal, abs_of_pos ht0]
    have e1 : t * re ⟪u, H u⟫_𝕜 ≤ t * (-(δ / 2)) := mul_le_mul_of_nonneg_left hA ht0.le
    have e2 : (t * ‖H u‖) ^ 2 ≤ (t * ‖H‖) ^ 2 := by
      have h3 : t * ‖H u‖ ≤ t * ‖H‖ := mul_le_mul_of_nonneg_left hHu ht0.le
      exact pow_le_pow_left₀ (by positivity) h3 2
    have e3 : (t * ‖H‖) ^ 2 ≤ t * (δ / 2) := by
      have h4 : (t * ‖H‖) ^ 2 = t * (t * ‖H‖ ^ 2) := by ring
      rw [h4]
      exact mul_le_mul_of_nonneg_left h1 ht0.le
    nlinarith [e1, e2, e3]
  have h3 : (0 : ℝ) ≤ 1 - t * δ / 4 := by linarith
  have h4 : ‖u + ((t : ℝ) : 𝕜) • H u‖ ^ 2 ≤ (1 - t * δ / 4) ^ 2 := by
    nlinarith [hnorm, sq_nonneg (t * δ)]
  exact le_of_sq_le_sq h4 h3

/-- **Second-order determinant bound for a trace-zero perturbation.** For a
self-adjoint `H` with `tr H = 0` and `0 < t` with `t‖H‖ ≤ 1/2`,
`‖det (id + t • H)‖ ≥ 1 - 2t²·(k·‖H‖²)`.

In an orthonormal eigenbasis (spectral theorem for symmetric operators),
`det (id + tH) = ∏ᵢ (1 + tλᵢ)` with real eigenvalues `λᵢ` satisfying
`∑ᵢ λᵢ = tr H = 0` and `|λᵢ| ≤ ‖H‖`; the Weierstrass-type bound
`one_sub_two_mul_sum_sq_le_prod_one_add` then gives
`∏(1+tλᵢ) ≥ 1 - 2t²∑λᵢ² ≥ 1 - 2t²k‖H‖²`. The trace-zero hypothesis is what makes
the determinant loss second order in `t`. -/
lemma one_sub_le_norm_det_one_add_smul
    {H : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)}
    (hHsa : IsSelfAdjoint H)
    (htr : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
      (H : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) = 0)
    {t : ℝ} (ht0 : 0 < t) (htH : t * ‖H‖ ≤ 1 / 2) :
    1 - 2 * (t ^ 2 * ((k : ℝ) * ‖H‖ ^ 2))
      ≤ ‖(ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k))
          + ((t : ℝ) : 𝕜) • H).det‖ := by
  classical
  set T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
    ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)) + ((t : ℝ) : 𝕜) • H with hT
  -- eigenvalues of `H`
  have hsym : (H : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hHsa
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k)) = k := finrank_euclideanSpace_fin
  set lam : Fin k → ℝ := hsym.eigenvalues hn with hlam
  set b : OrthonormalBasis (Fin k) 𝕜 (EuclideanSpace 𝕜 (Fin k)) :=
    hsym.eigenvectorBasis hn with hb
  have hbnorm : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hbeig : ∀ i, H (b i) = ((lam i : ℝ) : 𝕜) • b i := fun i => by
    have h := hsym.apply_eigenvectorBasis hn i
    rw [hlam, hb]
    exact h
  have hsum0 : ∑ i, lam i = 0 := by
    have h := hsym.trace_eq_sum_eigenvalues hn
    rw [htr] at h
    exact_mod_cast h.symm
  have hlam_le : ∀ i, |lam i| ≤ ‖H‖ := fun i => by
    have h1 : ‖H (b i)‖ = |lam i| := by
      rw [hbeig i, norm_smul, RCLike.norm_ofReal, hbnorm i, mul_one]
    calc |lam i| = ‖H (b i)‖ := h1.symm
      _ ≤ ‖H‖ * ‖b i‖ := H.le_opNorm _
      _ = ‖H‖ := by rw [hbnorm i, mul_one]
  have hlam_half : ∀ i, |t * lam i| ≤ 1 / 2 := fun i => by
    rw [abs_mul, abs_of_pos ht0]
    calc t * |lam i| ≤ t * ‖H‖ := mul_le_mul_of_nonneg_left (hlam_le i) ht0.le
      _ ≤ 1 / 2 := htH
  have hfac_pos : ∀ i, 0 < 1 + t * lam i := fun i => by
    have h := abs_le.mp (hlam_half i)
    linarith [h.1]
  -- `det (id + tH) = ∏ (1 + tλᵢ)` in the eigenbasis
  have hTeig : ∀ i, T (b i) = ((1 + t * lam i : ℝ) : 𝕜) • b i := fun i => by
    rw [hT, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hbeig i, smul_smul, RCLike.ofReal_add,
      RCLike.ofReal_one, RCLike.ofReal_mul, add_smul, one_smul]
  have hdetT : T.det = ∏ i, ((1 + t * lam i : ℝ) : 𝕜) := by
    have h := LinearMap.det_eq_prod_of_apply_eq_smul b.toBasis
      (T : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k))
      (fun i => ((1 + t * lam i : ℝ) : 𝕜))
      (fun i => by simpa [OrthonormalBasis.coe_toBasis] using hTeig i)
    simpa [ContinuousLinearMap.det] using h
  -- the product bound, with `∑λᵢ² ≤ k‖H‖²`
  have hprod : 1 - 2 * (t ^ 2 * ((k : ℝ) * ‖H‖ ^ 2)) ≤ ∏ i, (1 + t * lam i) := by
    have h := one_sub_two_mul_sum_sq_le_prod_one_add Finset.univ (fun i => t * lam i)
      (fun i _ => hlam_half i) (by rw [← Finset.mul_sum, hsum0, mul_zero])
    have hΛle : ∑ i, (t * lam i) ^ 2 ≤ t ^ 2 * ((k : ℝ) * ‖H‖ ^ 2) := by
      calc ∑ i, (t * lam i) ^ 2 ≤ ∑ _i : Fin k, t ^ 2 * ‖H‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h2 : lam i ^ 2 ≤ ‖H‖ ^ 2 := by
              rw [← sq_abs (lam i)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hlam_le i) 2
            nlinarith [sq_nonneg t]
        _ = t ^ 2 * ((k : ℝ) * ‖H‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith [h]
  rw [hdetT, norm_prod]
  calc 1 - 2 * (t ^ 2 * ((k : ℝ) * ‖H‖ ^ 2)) ≤ ∏ i, (1 + t * lam i) := hprod
    _ = ∏ i, ‖((1 + t * lam i : ℝ) : 𝕜)‖ := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [RCLike.norm_ofReal, abs_of_pos (hfac_pos i)]

-- The eigenvalue/determinant bookkeeping below needs more than the default budget.
set_option maxHeartbeats 400000 in
/-- **First-order optimality in John position.** If the identity has maximal `‖det‖`
among feasible operators for `q` (with `q ≤ ‖·‖`), then no self-adjoint trace-zero `H`
can satisfy `re ⟪u, H u⟫ ≤ -δ < 0` at every unit vector `u` touching the body
(`q u = 1`).

Otherwise `S = (1 - ρ)⁻¹ • (id + t H)` with `ρ = tδ/4` would be feasible for small
`t > 0`: near the touching set the Euclidean norm of `(id + t H) u` shrinks linearly in
`t` (`norm_add_smul_le_of_inner_le`; this is where `re ⟪u, H u⟫ ≤ -δ` enters), and
away from it `q` is uniformly below `1` by compactness
(`exists_gap_of_lt_one_on_compact`), so `S` is feasible by rescaling
(`smul_mem_feasible_of_le_on_sphere`). Meanwhile the trace-zero determinant bound
`one_sub_le_norm_det_one_add_smul` shows the perturbation loses only `O(t²)` of
determinant, which the first-order gain `(1 - ρ)⁻¹ ≥ 1 + tδ/4` beats. So `‖det S‖ > 1`,
contradicting maximality. -/
lemma no_neg_direction_of_maxVolume (hk : 0 < k)
    {q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k))} (hqc : Continuous q)
    (hq1 : ∀ x, q x ≤ ‖x‖) (hmax : ∀ S ∈ Feasible q, ‖S.det‖ ≤ 1)
    {H : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k)}
    (hHsa : IsSelfAdjoint H)
    (htr : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 (Fin k))
      (H : EuclideanSpace 𝕜 (Fin k) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin k)) = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hneg : ∀ u, ‖u‖ = 1 → q u = 1 → re ⟪u, H u⟫_𝕜 ≤ -δ) : False := by
  classical
  set CH : ℝ := ‖H‖ with hCH
  -- the set `B` of unit vectors where `H` does not improve, and its `q`-gap `η`
  set B : Set (EuclideanSpace 𝕜 (Fin k)) :=
    {u | ‖u‖ = 1 ∧ -(δ / 2) ≤ re ⟪u, H u⟫_𝕜} with hB
  have hBclosed : IsClosed B := by
    rw [hB, Set.ofPred_and]
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_le continuous_const
        (RCLike.continuous_re.comp (Continuous.inner continuous_id H.continuous)))
  have hBcompact : IsCompact B := by
    have hsub : B ⊆ Metric.sphere 0 1 := fun u hu => by simpa using hu.1
    exact (isCompact_sphere 0 1).of_isClosed_subset hBclosed hsub
  have hBlt : ∀ u ∈ B, q u < 1 := by
    intro u hu
    have hle : q u ≤ 1 := (hq1 u).trans_eq hu.1
    rcases hle.lt_or_eq with h | h
    · exact h
    · exact absurd (hneg u hu.1 h) (not_le.mpr (by linarith [hu.2]))
  obtain ⟨η, hη0, hη1, hηB⟩ := exists_gap_of_lt_one_on_compact hqc hBcompact hBlt
  -- a perturbation size `t` small enough for all four estimates below
  obtain ⟨t, ht0, hta, htb, htc, htd⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ δ / (2 * CH ^ 2 + 1) ∧
      t ≤ η / (2 * CH + 1) ∧ t ≤ 2 * η / δ ∧ t ≤ δ / (20 * ((k : ℝ) * CH ^ 2 + 1)) :=
    ⟨min (min (δ / (2 * CH ^ 2 + 1)) (η / (2 * CH + 1)))
        (min (2 * η / δ) (δ / (20 * ((k : ℝ) * CH ^ 2 + 1)))),
      by refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _),
      le_trans (min_le_right _ _) (min_le_left _ _),
      le_trans (min_le_right _ _) (min_le_right _ _)⟩
  have hbound1 : t * CH ^ 2 ≤ δ / 2 := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * CH ^ 2 + 1)).mp hta
    nlinarith [ht0]
  have hbound2 : t * CH ≤ η / 2 := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * CH + 1)).mp htb
    nlinarith [ht0]
  have hbound3 : t * δ ≤ 2 * η := by
    have h2 : t * δ ≤ 2 * η / δ * δ := mul_le_mul_of_nonneg_right htc hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne'] at h2
  have hbound4 : t * (20 * ((k : ℝ) * CH ^ 2 + 1)) ≤ δ :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 20 * ((k : ℝ) * CH ^ 2 + 1))).mp htd
  have htCH : t * CH ≤ 1 / 2 := by linarith
  have htδ4 : t * δ ≤ 4 := by linarith
  -- the perturbed operator and the uniform feasibility slack `ρ = tδ/4`
  set T : EuclideanSpace 𝕜 (Fin k) →L[𝕜] EuclideanSpace 𝕜 (Fin k) :=
    ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)) + ((t : ℝ) : 𝕜) • H with hT
  have hTapp : ∀ x, T x = x + ((t : ℝ) : 𝕜) • H x := fun x => by
    rw [hT, add_apply, smul_apply,
      ContinuousLinearMap.id_apply]
  set ρ : ℝ := t * δ / 4 with hρ
  have hρη : ρ ≤ η / 2 := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρhalf : ρ ≤ 1 / 2 := by linarith
  have hslack : ∀ u, ‖u‖ = 1 → q (T u) ≤ 1 - ρ := by
    intro u hu
    rcases le_or_gt (re ⟪u, H u⟫_𝕜) (-(δ / 2)) with hA | hAB
    · -- near the touching set: the Euclidean norm itself shrinks
      calc q (T u) ≤ ‖T u‖ := hq1 _
        _ ≤ 1 - t * δ / 4 := by
            rw [hTapp u]
            exact norm_add_smul_le_of_inner_le hu ht0 hbound1 htδ4 hA
        _ = 1 - ρ := by rw [hρ]
    · -- away from the touching set: `q` has a uniform gap `η`
      have huB : u ∈ B := by
        rw [hB]
        exact ⟨hu, hAB.le⟩
      have hHu : ‖H u‖ ≤ CH := by simpa [hu] using H.le_opNorm u
      have h1 : q (T u) ≤ q u + t * q (H u) := by
        rw [hTapp u]
        refine le_trans (map_add_le_add q _ _) ?_
        rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht0]
      calc q (T u) ≤ q u + t * q (H u) := h1
        _ ≤ 1 - η + t * CH := add_le_add (hηB u huB)
            (mul_le_mul_of_nonneg_left (le_trans (hq1 _) hHu) ht0.le)
        _ ≤ 1 - η + η / 2 := by linarith [hbound2]
        _ = 1 - η / 2 := by ring
        _ ≤ 1 - ρ := by linarith
  -- the scaled perturbation is feasible, and its determinant exceeds 1
  have h1ρ : 0 < 1 - ρ := by linarith
  have hcpos : 0 < (1 - ρ)⁻¹ := inv_pos.mpr h1ρ
  have hSfeas : (((1 - ρ)⁻¹ : ℝ) : 𝕜) • T ∈ Feasible q :=
    smul_mem_feasible_of_le_on_sphere h1ρ hslack
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin k)) = k := finrank_euclideanSpace_fin
  have hdetS : ‖((((1 - ρ)⁻¹ : ℝ) : 𝕜) • T).det‖ = (1 - ρ)⁻¹ ^ k * ‖T.det‖ := by
    have hsm : ((((1 - ρ)⁻¹ : ℝ) : 𝕜) • T).det = (((1 - ρ)⁻¹ : ℝ) : 𝕜) ^ k * T.det := by
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul, hn]
    rw [hsm, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hcpos]
  have hdetT : 1 - 2 * (t ^ 2 * ((k : ℝ) * CH ^ 2)) ≤ ‖T.det‖ := by
    have h := one_sub_le_norm_det_one_add_smul hHsa htr ht0
      (by rw [← hCH]; exact htCH)
    rw [hT, hCH]
    exact h
  -- arithmetic: the first-order gain beats the second-order loss
  have hcge : 1 + ρ ≤ (1 - ρ)⁻¹ := by
    have h2 : (1 + ρ) * (1 - ρ) ≤ 1 := by nlinarith [sq_nonneg ρ]
    calc 1 + ρ = (1 + ρ) * (1 - ρ) * (1 - ρ)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ h1ρ.ne', mul_one]
      _ ≤ 1 * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 - ρ)⁻¹ := one_mul _
  have hc1 : 1 ≤ (1 - ρ)⁻¹ := by linarith
  have hck : 1 + ρ ≤ (1 - ρ)⁻¹ ^ k := le_trans hcge (le_self_pow₀ hc1 hk.ne')
  have hsmall : 2 * (t ^ 2 * ((k : ℝ) * CH ^ 2)) * (1 + ρ) < ρ := by
    have hρ32 : 1 + ρ ≤ 3 / 2 := by linarith
    have h1 : t * ((k : ℝ) * CH ^ 2 + 1) ≤ δ / 20 := by nlinarith [hbound4]
    have h2 : t * ((k : ℝ) * CH ^ 2) ≤ δ / 20 := by nlinarith [ht0]
    have h3 : 2 * (t ^ 2 * ((k : ℝ) * CH ^ 2)) * (1 + ρ)
        ≤ 3 * (t * (t * ((k : ℝ) * CH ^ 2))) := by
      nlinarith [mul_nonneg (mul_nonneg ht0.le ht0.le)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) * CH ^ 2), hρ32, hρ0]
    have h4 : t * (t * ((k : ℝ) * CH ^ 2)) ≤ t * (δ / 20) :=
      mul_le_mul_of_nonneg_left h2 ht0.le
    have h5 : 3 * (t * (δ / 20)) < ρ := by
      rw [hρ]
      nlinarith [mul_pos ht0 hδ]
    linarith [h3, h4, h5]
  have hprod0 : 0 ≤ 1 - 2 * (t ^ 2 * ((k : ℝ) * CH ^ 2)) := by
    nlinarith [hsmall, hρ0, hρhalf, mul_nonneg (mul_nonneg (sq_nonneg t)
      (by positivity : (0 : ℝ) ≤ (k : ℝ) * CH ^ 2)) hρ0.le]
  have hgt : 1 < ‖((((1 - ρ)⁻¹ : ℝ) : 𝕜) • T).det‖ := by
    rw [hdetS]
    calc (1 : ℝ) < (1 + ρ) * (1 - 2 * (t ^ 2 * ((k : ℝ) * CH ^ 2))) := by
          nlinarith [hsmall]
      _ ≤ (1 - ρ)⁻¹ ^ k * (1 - 2 * (t ^ 2 * ((k : ℝ) * CH ^ 2))) :=
          mul_le_mul_of_nonneg_right hck hprod0
      _ ≤ (1 - ρ)⁻¹ ^ k * ‖T.det‖ := mul_le_mul_of_nonneg_left hdetT (by positivity)
  exact absurd (hmax _ hSfeas) (not_le.mpr hgt)

/-- **John decomposition of identity**, the classical core of John's ellipsoid
theorem.

In John position, that is, when the identity is a maximal-volume feasible operator for
the body seminorm `q` (`q u ≤ ‖u‖`, and `‖det S‖ ≤ 1` for every feasible `S`), the
identity is a positive combination of the rank-one projections onto contact
points, with weights summing to the dimension `k`:
`∑ᵢ ((cᵢ:𝕜) · ⟪uᵢ, x⟫) • uᵢ = x`, with `uᵢ ∈ Contact q`, `cᵢ ≥ 0`, `∑ᵢ cᵢ = k`.

Proof: `k⁻¹ • id` lies in the convex hull of `{u ⊗ u : u ∈ Contact q}`; otherwise
`exists_selfAdjoint_of_not_mem_convexHull` would produce a self-adjoint trace-zero
improving direction, which `no_neg_direction_of_maxVolume` forbids (all unit vectors
with `q u = 1` are contact points by `mem_contact_of_apply_eq_one`). Carathéodory
(`mem_convexHull_iff_exists_fintype`) turns hull membership into a finite convex
combination `∑ᵢ wᵢ (uᵢ ⊗ uᵢ) = k⁻¹ • id`; multiplying by `k` and evaluating at `x`
gives the decomposition with `cᵢ = k wᵢ`. -/
theorem john_decomposition (q : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin k)))
    (hq : Continuous q) (hq1 : ∀ u, q u ≤ ‖u‖)
    (hmax : ∀ S ∈ Feasible q, ‖S.det‖ ≤ 1) :
    ∃ (N : ℕ) (u : Fin N → EuclideanSpace 𝕜 (Fin k)) (c : Fin N → ℝ),
      (∀ i, u i ∈ Contact q) ∧ (∀ i, 0 ≤ c i) ∧ (∑ i, c i = (k : ℝ)) ∧
      (∀ x, ∑ i, ((c i : 𝕜) * ⟪u i, x⟫_𝕜) • u i = x) := by
  classical
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · -- the space is trivial: the empty decomposition works
    subst hk0
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      by simp, fun x => ?_⟩
    have hx : x = 0 := by
      ext i
      exact i.elim0
    simp [hx]
  -- `k⁻¹ • id` is a convex combination of contact projections
  have hmem : ((k : ℝ)⁻¹ • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin k)))
      ∈ convexHull ℝ (rankOneSA '' Contact q) := by
    by_contra hmem
    obtain ⟨H, δ, hδ, hHsa, htr, hneg⟩ := exists_selfAdjoint_of_not_mem_convexHull hk hmem
    exact no_neg_direction_of_maxVolume hk hq hq1 hmax hHsa htr hδ
      fun u hu hqu => hneg u (mem_contact_of_apply_eq_one hq1 hu hqu)
  obtain ⟨ι, hfin, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hmem
  let : Fintype ι := hfin
  choose v hv hvz using fun i => hz i
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  have hkR : ((k : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨Fintype.card ι, fun j => v (e j), fun j => (k : ℝ) * w (e j),
    fun j => hv (e j), fun j => mul_nonneg (Nat.cast_nonneg k) (hw0 (e j)), ?_, ?_⟩
  · -- the weights sum to `k`
    rw [Equiv.sum_comp e (fun i => (k : ℝ) * w i), ← Finset.mul_sum, hw1, mul_one]
  · -- the decomposition of identity, evaluated at `x`
    intro x
    have hx := DFunLike.congr_fun hsum x
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hx
    have hzi : ∀ i, z i x = ⟪v i, x⟫_𝕜 • v i := fun i => by
      rw [← hvz i, rankOneSA_apply]
    have hx2 : ∑ i, ((((k : ℝ) * w i : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i = x := by
      have h3 : ∑ i, (k : ℝ) • w i • z i x = x := by
        have h4 : (k : ℝ) • ∑ i, w i • z i x = (k : ℝ) • ((k : ℝ)⁻¹ • x) := by rw [hx]
        rwa [smul_smul, mul_inv_cancel₀ hkR, one_smul, Finset.smul_sum] at h4
      calc ∑ i, ((((k : ℝ) * w i : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i
          = ∑ i, (k : ℝ) • w i • z i x := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hzi i, smul_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
        _ = x := h3
    calc ∑ j, ((((k : ℝ) * w (e j) : ℝ) : 𝕜) * ⟪v (e j), x⟫_𝕜) • v (e j)
        = ∑ i, ((((k : ℝ) * w i : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i :=
          Equiv.sum_comp e (fun i => ((((k : ℝ) * w i : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜) • v i)
      _ = x := hx2


end John
end

namespace CrowdSharpMahler

open Set MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev V := Fin 4 → ℝ
private def L : E ≃L[ℝ] V := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

private def coordinatePolar {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∀ x ∈ K, (∑ i : Fin n, y i * x i) ≤ 1}

private lemma inner_coordinates (x y : E) :
    ⟪x, y⟫_ℝ = ∑ i : Fin 4, L y i * L x i := by
  simp [L, PiLp.inner_apply, Real.inner_apply, mul_comm]

def coordinateTransposeMap {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' (LinearMap.toMatrix' T).transpose

lemma det_coordinateTransposeMap {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    LinearMap.det (coordinateTransposeMap T) = LinearMap.det T := by
  rw [← LinearMap.det_toMatrix', coordinateTransposeMap, LinearMap.toMatrix'_toLin',
    Matrix.det_transpose, LinearMap.det_toMatrix']

def coordinateTranspose {n : ℕ} (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (coordinateTransposeMap T.toLinearMap).equivOfDetNeZero
    (by rw [det_coordinateTransposeMap]; exact T.isUnit_det'.ne_zero)

lemma coordinateTranspose_apply {n : ℕ} (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (p x : Fin n → ℝ) :
    (∑ i, coordinateTranspose T p i * x i) = ∑ i, p i * T x i := by
  change (Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap).transpose p) ⬝ᵥ x =
    p ⬝ᵥ T.toLinearMap x
  rw [Matrix.toLin'_apply, dotProduct_comm]
  rw [Matrix.dotProduct_transpose_mulVec]
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

lemma det_coordinateTranspose {n : ℕ} (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    LinearMap.det (coordinateTranspose T).toLinearMap = LinearMap.det T.toLinearMap :=
  det_coordinateTransposeMap _

lemma coordinatePolar_image {n : ℕ} (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) :
    coordinatePolar (T '' K) = coordinateTranspose T ⁻¹' coordinatePolar K := by
  ext p
  simp only [coordinatePolar, Set.mem_ofPred_eq, mem_preimage, forall_mem_image,
    coordinateTranspose_apply]

lemma coordinatePolar_image_eq {n : ℕ} (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (K : Set (Fin n → ℝ)) :
    coordinatePolar (T '' K) = (coordinateTranspose T).symm '' coordinatePolar K := by
  rw [coordinatePolar_image, LinearEquiv.image_eq_preimage_symm, LinearEquiv.symm_symm]

theorem volumeProduct_linear_image {n : ℕ}
    (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (K : Set (Fin n → ℝ)) :
    (volume (T '' K)).toReal * (volume (coordinatePolar (T '' K))).toReal =
      (volume K).toReal * (volume (coordinatePolar K)).toReal := by
  rw [coordinatePolar_image]
  have hi := Measure.addHaar_image_linearMap volume T.toLinearMap K
  change volume (T '' K) = _ at hi
  rw [hi, Measure.addHaar_preimage_linearEquiv, LinearEquiv.det_coe_symm,
    det_coordinateTranspose, abs_inv, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
  have hd : |LinearMap.det T.toLinearMap| ≠ 0 := abs_ne_zero.mpr T.isUnit_det'.ne_zero
  field_simp


private theorem johnGauge (K : Set V) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (0 : V) ∈ interior K) (hsym : ∀ x ∈ K, -x ∈ K) :
    ∃ (T : E ≃L[ℝ] E) (q : Seminorm ℝ E),
      Continuous q ∧ (∀ x, q x ≤ ‖x‖) ∧ (∀ x, ‖x‖ ≤ 2 * q x) ∧
      (∀ x, (q x ≤ 1 ↔ L (T x) ∈ K)) ∧
      ∃ u : E, ‖u‖ = 1 ∧ ∀ x, |⟪x,u⟫_ℝ| ≤ q x := by
  let S := L ⁻¹' K
  have hSc : IsCompact S := L.toHomeomorph.isCompact_preimage.mpr hK
  have hSconv : Convex ℝ S := hconv.linear_preimage L.toLinearMap
  have hSn : S ∈ 𝓝 (0 : E) := by
    exact L.continuous.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero] using mem_interior_iff_mem_nhds.mp hint)
  have hSb : Balanced ℝ S := (balanced_iff_neg_mem hSconv).2 (by
    intro x hx
    change L (-x) ∈ K
    rw [map_neg]
    exact hsym _ hx)
  have hSa : Absorbent ℝ S := absorbent_nhds_zero hSn
  let p := gaugeSeminorm hSb hSconv hSa
  have hp : Continuous p := continuous_gauge hSconv hSn
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp hSn
  obtain ⟨R, hR, hlarge⟩ := hSc.isBounded.subset_closedBall_lt 0 (0 : E)
  have hlo (x : E) : R⁻¹ * ‖x‖ ≤ p x := by
    change R⁻¹ * ‖x‖ ≤ gauge S x
    simpa [div_eq_mul_inv, mul_comm] using
      (le_gauge_of_subset_closedBall (x := x) hSa hR.le hlarge)
  have hup (x : E) : p x ≤ r⁻¹ * ‖x‖ := by
    change gauge S x ≤ r⁻¹ * ‖x‖
    have h := gauge_mono (absorbent_nhds_zero (Metric.ball_mem_nhds (0 : E) hr)) hsmall x
    simpa [gauge_ball hr.le, div_eq_mul_inv, mul_comm] using h
  obtain ⟨A, hA, hdet, hmax⟩ := John.exists_maxVolume p hp (inv_pos.mpr hR) hlo hup
  let T := A.toContinuousLinearEquivOfDetNeZero hdet
  let q := p.comp A.toLinearMap
  have hq : Continuous q := hp.comp A.continuous
  have hq1 (x : E) : q x ≤ ‖x‖ := hA x
  have hqmax (B : E →L[ℝ] E) (hB : B ∈ John.Feasible q) : ‖B.det‖ ≤ 1 := by
    have hAB : A.comp B ∈ John.Feasible p := fun x => hB x
    have h := hmax (A.comp B) hAB
    rw [show (A.comp B).det = A.det * B.det by
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp], norm_mul] at h
    exact (mul_le_iff_le_one_right (norm_pos_iff.mpr hdet)).mp h
  obtain ⟨N, u, c, hu, hc, hsum, hdec⟩ := John.john_decomposition q hq hq1 hqmax
  refine ⟨T, q, hq, hq1, fun x => ?_, fun x => ?_, ?_⟩
  · have hx := John.sum_weight_inner_sq c u hdec x
    have hle (i : Fin N) : ‖⟪u i, x⟫_ℝ‖ ≤ q x := by
      rw [real_inner_comm]
      exact John.norm_inner_le_of_contact (hu i) x
    have hs : ∑ i, c i * ‖⟪u i, x⟫_ℝ‖ ^ 2 ≤ ∑ i, c i * q x ^ 2 := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle i) 2) (hc i)
    rw [hx, ← Finset.sum_mul, hsum] at hs
    have hsq : ‖x‖ ^ 2 ≤ (2 * q x) ^ 2 := by
      calc
        _ ≤ (4 : ℝ) * q x ^ 2 := by exact_mod_cast hs
        _ = _ := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg x)
      (mul_nonneg (by norm_num) (apply_nonneg q x)) (by decide : (2 : ℕ) ≠ 0)).mp hsq
  · change gauge S (A x) ≤ 1 ↔ L (T x) ∈ K
    rw [gauge_le_one_iff_mem_closure hSconv hSn, hSc.isClosed.closure_eq]
    rfl

  · have hN : 0 < N := by
      by_contra hn
      have hz : N = 0 := by omega
      subst N
      simp at hsum
    let i : Fin N := ⟨0,hN⟩
    exact ⟨u i, (hu i).1, fun x => by
      simpa only [Real.norm_eq_abs] using John.norm_inner_le_of_contact (hu i) x⟩

private def innerPolar (Q : Set E) : Set E :=
  {y | ∀ x ∈ Q, ⟪x, y⟫_ℝ ≤ 1}

private theorem innerPolar_compact {Q : Set E} (hQ : Metric.closedBall 0 1 ⊆ Q) :
    IsCompact (innerPolar Q) := by
  have hclosed : IsClosed (innerPolar Q) := by
    simp only [innerPolar, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset hclosed
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hn : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
      inv_mul_cancel₀ hpos.ne']
  have hx : ‖y‖⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hn] using (le_rfl : (1 : ℝ) ≤ 1)
  have h := hy _ (hQ hx)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
    ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h
  exact h

private theorem ball_volume_real (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : E) r)).toReal = r ^ 4 * (Real.pi ^ 2 / 2) := by
  have hdim : Module.finrank ℝ E = 2 * 2 := by simp [E]
  rw [InnerProductSpace.volume_closedBall_of_dim_even hdim, hdim, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

theorem volumeProduct_ge (K : Set V) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hint : (0 : V) ∈ interior K) (hsym : ∀ x ∈ K, -x ∈ K) :
    (1559 / 1000 : ℝ) ≤ (volume K).toReal * (volume (coordinatePolar K)).toReal := by
  obtain ⟨T, q, hq, hinner, houter, hmem, u, hu,huQ⟩ := johnGauge K hK hconv hint hsym
  let Q : Set E := {x | q x ≤ 1}
  have hsmall : Metric.closedBall 0 1 ⊆ Q := by
    intro x hx
    exact (hinner x).trans (by simpa [Metric.mem_closedBall] using hx)
  have hlarge : Q ⊆ Metric.closedBall 0 2 := by
    intro x hx
    have hx' : q x ≤ 1 := hx
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [houter x]
  have hQ : IsCompact Q :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset (isClosed_le hq continuous_const) hlarge
  have hPsmall : Metric.closedBall 0 (1/2) ⊆ innerPolar Q := by
    intro y hy x hx
    have hny : ‖y‖ ≤ 1/2 := by simpa [Metric.mem_closedBall] using hy
    have hnx : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hlarge hx
    calc
      ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ 2 * (1/2) :=
        mul_le_mul hnx hny (norm_nonneg y) (by norm_num)
      _ = 1 := by norm_num
  have hP := innerPolar_compact hsmall
  let G : Set V := L '' Q
  have hGeq : L ⁻¹' G = Q := L.injective.preimage_image _
  have hPGeq : L ⁻¹' coordinatePolar G = innerPolar Q := by
    ext y
    simp only [G, coordinatePolar, innerPolar, Set.mem_preimage, Set.mem_setOf_eq,
      Set.forall_mem_image, inner_coordinates]
  have hMP : MeasurePreserving L :=
    PiLp.volume_preserving_ofLp (Fin 4)
  have hVol : volume G = volume Q := by
    rw [← hMP.measure_preimage (hQ.image L.continuous).measurableSet.nullMeasurableSet, hGeq]
  have hPolarVol : volume (coordinatePolar G) = volume (innerPolar Q) := by
    have hs : coordinatePolar G = L '' innerPolar Q := by
      rw [← hPGeq, Set.image_preimage_eq _ L.surjective]
    have hm : MeasurableSet (coordinatePolar G) := by
      rw [hs]
      exact (hP.image L.continuous).measurableSet
    rw [← hMP.measure_preimage hm.nullMeasurableSet, hPGeq]
  let A : V ≃ₗ[ℝ] V := (L.toLinearEquiv.symm.trans T.toLinearEquiv).trans L.toLinearEquiv
  have hcomp : (fun x : E => A (L x)) = fun x => L (T x) := by
    funext x
    change L (T (L.symm (L x))) = L (T x)
    rw [L.symm_apply_apply]
  have hKimage : A '' G = K := by
    rw [show A '' G = (fun x : E => L (T x)) '' Q by
      change A '' (L '' Q) = _
      rw [← Set.image_comp]
      exact congrArg (fun f : E → V => f '' Q) hcomp]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
    · intro hz
      refine ⟨T.symm (L.symm z), (hmem _).mpr ?_, by simp⟩
      simpa using hz
  rw [← hKimage, volumeProduct_linear_image, hVol, hPolarVol]
  have h₁ := ENNReal.toReal_mono (hQ.measure_lt_top (μ := volume)).ne (measure_mono hsmall)
  let B₀ := Metric.closedBall (0 : E) (1/2)
  let B₁ := Metric.ball ((2/3 : ℝ) • u) (1/6)
  let B₂ := Metric.ball ((2/3 : ℝ) • (-u)) (1/6)
  have hball (v : E) (hv : ∀ x ∈ Q, ⟪x,v⟫_ℝ ≤ 1) :
      Metric.ball ((2/3 : ℝ) • v) (1/6) ⊆ innerPolar Q := by
    intro z hz x hx
    have hnorm : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall] using hlarge hx
    have hz' : ‖z - (2/3 : ℝ) • v‖ < 1/6 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
    have hb : ⟪x,z - (2/3 : ℝ) • v⟫_ℝ ≤ (2 : ℝ) * (1/6) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hnorm hz'.le (norm_nonneg _) (by norm_num))
    have hvx := hv x hx
    rw [inner_sub_right, real_inner_smul_right] at hb
    linarith only [hb,hvx]
  have hp₁ : B₁ ⊆ innerPolar Q := hball u (fun x hx =>
    ((le_abs_self _).trans ((huQ x).trans (show q x ≤ 1 from hx))))
  have hp₂ : B₂ ⊆ innerPolar Q := hball (-u) (fun x hx => by
    rw [inner_neg_right]
    exact (neg_le_abs _).trans ((huQ x).trans (show q x ≤ 1 from hx)))
  have hcenter (v : E) (hv : ‖v‖ = 1) :
      dist (0 : E) ((2/3 : ℝ) • v) = 2/3 := by
    rw [dist_zero_left,norm_smul,Real.norm_eq_abs,hv]
    norm_num
  have hd₁ : Disjoint B₀ B₁ := by
    refine Metric.closedBall_disjoint_ball ?_
    rw [hcenter u hu]
    norm_num
  have hd₂ : Disjoint B₀ B₂ := by
    refine Metric.closedBall_disjoint_ball ?_
    rw [hcenter (-u) (by simpa using hu)]
    norm_num
  have hd₃ : Disjoint B₁ B₂ := by
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, Real.norm_eq_abs, hu]
    norm_num
  have hsub : B₀ ∪ (B₁ ∪ B₂) ⊆ innerPolar Q :=
    Set.union_subset hPsmall (Set.union_subset hp₁ hp₂)
  have h₂ := ENNReal.toReal_mono (hP.measure_lt_top (μ := volume)).ne (measure_mono hsub)
  have hb₁ : volume B₁ ≠ ⊤ := (measure_mono hp₁).trans_lt (hP.measure_lt_top (μ := volume)) |>.ne
  have hb₂ : volume B₂ ≠ ⊤ := (measure_mono hp₂).trans_lt (hP.measure_lt_top (μ := volume)) |>.ne
  have hb₀ : volume B₀ ≠ ⊤ := (measure_mono hPsmall).trans_lt (hP.measure_lt_top (μ := volume)) |>.ne
  have hvol : volume (B₀ ∪ (B₁ ∪ B₂)) = volume B₀ + (volume B₁ + volume B₂) := by
    rw [measure_union (Set.disjoint_union_right.mpr ⟨hd₁,hd₂⟩)
      (measurableSet_ball.union measurableSet_ball), measure_union hd₃ measurableSet_ball]
  rw [hvol, ENNReal.toReal_add hb₀ (ENNReal.add_ne_top.mpr ⟨hb₁,hb₂⟩),
    ENNReal.toReal_add hb₁ hb₂] at h₂
  have hballVol (v : E) (r : ℝ) (hr : 0 ≤ r) :
      (volume (Metric.ball v r)).toReal = r^4 * (Real.pi^2/2) := by
    have hdim : Module.finrank ℝ E = 2 * 2 := by simp [E]
    rw [InnerProductSpace.volume_ball_of_dim_even hdim, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]
  have h₃ : (1559/1000 : ℝ) ≤
      (volume (Metric.closedBall (0 : E) 1)).toReal *
        ((volume B₀).toReal + ((volume B₁).toReal + (volume B₂).toReal)) := by
    dsimp only [B₀,B₁,B₂]
    rw [ball_volume_real 1 (by norm_num),ball_volume_real (1/2) (by norm_num),
      hballVol _ _ (by norm_num),hballVol _ _ (by norm_num)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.141592) Real.pi_gt_d6.le 4
    calc
      _ ≤ (83 / 5184 : ℝ) * 3.141592^4 := by norm_num
      _ ≤ (83 / 5184 : ℝ) * Real.pi^4 := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring
  exact h₃.trans (mul_le_mul h₁ h₂ (add_nonneg ENNReal.toReal_nonneg
    (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)

end
end CrowdSharpMahler


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — 4-Dimensional Centrally Symmetric Mahler Volume-Product Floor (vol₄(K) · vol₄(K°) ≥ C) (`mahler-d4-volume-product-floor`):
    Universal lower bound C on vol₄(K) · vol₄(K°) over centrally symmetric convex bodies in ℝ⁴. -/
def MahlerD4VolumeProductFloorBound (C : ℝ) : Prop :=
  ∀ (K : Set (Fin 4 → ℝ)),
    IsCompact K → Convex ℝ K → (0 : Fin 4 → ℝ) ∈ interior K →
    (∀ x ∈ K, (-x) ∈ K) →
    C ≤ (MeasureTheory.volume K).toReal *
        (MeasureTheory.volume {y : Fin 4 → ℝ | ∀ x ∈ K, (∑ i : Fin 4, x i * y i) ≤ 1}).toReal

end SharpBounds

namespace SharpBounds
theorem target_bound : MahlerD4VolumeProductFloorBound (1559 / 1000) := by
  intro K hK hconv hint hsym
  have h := CrowdSharpMahler.volumeProduct_ge K hK hconv hint hsym
  simpa only [CrowdSharpMahler.coordinatePolar, mul_comm] using h
end SharpBounds

#print axioms SharpBounds.target_bound
