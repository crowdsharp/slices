import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/-
Adapted from Thomas Dybdahl Ahle, WinogradLowerBound.lean.
Copyright (c) 2026 Thomas Dybdahl Ahle. All rights reserved.
Source revision d3fece88a24d632dc4dd5f1c53102e68cac4e381
https://github.com/thomasahle/matrix-multiplication/blob/d3fece88a24d632dc4dd5f1c53102e68cac4e381/AlgebraicComplexity/Examples/WinogradLowerBound.lean
Changes: retained the standalone trilinear proof, adjusted its Lean/Mathlib
imports, and supplied a bridge from CrowdSharp's entrywise hypothesis.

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
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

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

namespace AlgebraicComplexity
-- Module-level substitution lemmas from AlgebraicComplexity/Tensor/SubstitutionMethod.lean
namespace Tensor
universe u v
variable {K : Type u} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M]
def substProj (φ : M →ₗ[K] K) (v : M) : M →ₗ[K] M :=
  LinearMap.id - φ.smulRight v

/-- Evaluation formula for the substitution projection. -/
@[simp] theorem substProj_apply (φ : M →ₗ[K] K) (v w : M) :
    substProj φ v w = w - φ w • v := by
  simp [substProj]

theorem phi_substProj_apply {φ : M →ₗ[K] K} {v : M} (hv : φ v = 1) (w : M) :
    φ (substProj φ v w) = 0 := by
  simp [hv, smul_eq_mul]

end Tensor


universe u

namespace Winograd

variable {K : Type u} [Field K]

/-! ### Matrix units and elementary matrix computations -/

/-- The `2 × 2` matrix unit with a one in row 0, column 0. -/
private def E00 : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]

/-- The `2 × 2` matrix unit with a one in row 0, column 1. -/
private def E01 : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]

/-- The `2 × 2` matrix unit with a one in row 1, column 0. -/
private def E10 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]

/-- The `2 × 2` matrix unit with a one in row 1, column 1. -/
private def E11 : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1]

/-- Every `2 × 2` matrix is the combination of the four matrix units weighted by its entries. -/
private theorem matrix_eq_sum_units (M : Matrix (Fin 2) (Fin 2) K) :
    M = M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E00, E01, E10, E11]

/-- A linear form on `2 × 2` matrices is determined by its four values on the matrix units. -/
private theorem form_apply_eq (w : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (M : Matrix (Fin 2) (Fin 2) K) :
    w M = M 0 0 * w E00 + M 0 1 * w E01 + M 1 0 * w E10 + M 1 1 * w E11 := by
  conv_lhs => rw [matrix_eq_sum_units M]
  simp [smul_eq_mul]

/-! ### Trilinear-form decompositions -/

/-- One term of a trilinear decomposition: a triple of linear forms on `2 × 2` matrices.  The
term evaluates on a matrix triple `(A, B, C)` to the product `u A * v B * w C`. -/
structure Triple (K : Type u) [Field K] where
  /-- The linear form applied to the first argument. -/
  u : Matrix (Fin 2) (Fin 2) K →ₗ[K] K
  /-- The linear form applied to the second argument. -/
  v : Matrix (Fin 2) (Fin 2) K →ₗ[K] K
  /-- The linear form applied to the third argument. -/
  w : Matrix (Fin 2) (Fin 2) K →ₗ[K] K

/-- The list `L` of rank-one trilinear terms computes the trilinear form `F`: for all matrix
arguments, the sum of the term products equals the value of `F`. -/
def Computes (F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K →
    Matrix (Fin 2) (Fin 2) K → K) (L : List (Triple K)) : Prop :=
  ∀ A B C, (L.map fun t => t.u A * t.v B * t.w C).sum = F A B C

/-- The trace trilinear form `(A, B, C) ↦ trace (A * B * C)` of `2 × 2` matrix
multiplication. -/
def mulTrace (K : Type u) [Field K] :
    Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → K :=
  fun A B C => (A * B * C).trace

/-- If a decomposition computes `F` and `F` is nonzero at a point, then some term of the
decomposition has all three factors nonzero at that point. -/
private theorem exists_triple_of_ne_zero
    {F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → K}
    {L : List (Triple K)} (h : Computes F L) {X Y Z : Matrix (Fin 2) (Fin 2) K}
    (hF : F X Y Z ≠ 0) :
    ∃ t ∈ L, t.u X ≠ 0 ∧ t.v Y ≠ 0 ∧ t.w Z ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hF
  rw [← h X Y Z]
  apply List.sum_eq_zero
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨t, ht, rfl⟩ := ha
  by_cases hu : t.u X = 0
  · simp [hu]
  by_cases hv : t.v Y = 0
  · simp [hv]
  have hw := hall t ht hu hv
  simp [hw]

/-! ### The substitution step

Each substitution replaces one matrix variable of the trilinear identity by a linear combination
of the other variables.  Formally the variable matrix is mapped through the projection
`X ↦ X - c⁻¹ * f X • E` onto the kernel of a detecting form `f`, where `E` is the matrix unit of
the substituted position and `c = f E ≠ 0`.  Applying this projection to one argument of a
decomposition annihilates every term whose corresponding form is proportional to `f`, in
particular the chosen term, so the surviving decomposition is strictly shorter.  This is the
classical substitution method of Winograd and Hopcroft–Kerr, implemented directly on trilinear
forms. -/

/-- The bundled substitution projection `X ↦ X - (f E)⁻¹ * f X • E`: the module-level
`Tensor.substProj` of `Tensor/SubstitutionMethod.lean` against the covector `f` normalized so
that it takes the value one at `E`. -/
private def subProj (f : Matrix (Fin 2) (Fin 2) K →ₗ[K] K) (E : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K :=
  Tensor.substProj ((f E)⁻¹ • f) E

/-- Evaluation formula for the substitution projection. -/
private theorem subProj_apply (f : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (E X : Matrix (Fin 2) (Fin 2) K) :
    subProj f E X = X - ((f E)⁻¹ * f X) • E := by
  simp [subProj, smul_eq_mul]

/-- The substitution projection annihilates its detecting form. -/
private theorem apply_subProj (f : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    {E : Matrix (Fin 2) (Fin 2) K} (hE : f E ≠ 0) (X : Matrix (Fin 2) (Fin 2) K) :
    f (subProj f E X) = 0 := by
  have hnorm : ((f E)⁻¹ • f) E = 1 := by
    simp [smul_eq_mul, inv_mul_cancel₀ hE]
  have h := Tensor.phi_substProj_apply hnorm X
  rw [LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hE)

/-- Substitution step in the third argument: a term whose `w`-form is nonzero at the matrix `E`
can be killed, shortening the decomposition by one at the price of projecting the third
argument of the computed trilinear form.

`killV` and `killU` below are deliberate mirrors: the three proofs are identical modulo which
field of `Triple` is projected.  Collapsing them would need a `Triple.rotate` together with
`Computes.rotate : Computes F L → Computes (fun A B C ↦ F C A B) (L.map Triple.rotate)`, and the
rotated shape of `F` makes the five call sites in `Computes.length_ge_seven` markedly harder to
read than the explicit forms; the triplication is kept on purpose. -/
private theorem killW
    {F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → K}
    {L : List (Triple K)} (h : Computes F L) {t₀ : Triple K} (ht₀ : t₀ ∈ L)
    {E : Matrix (Fin 2) (Fin 2) K} (hE : t₀.w E ≠ 0) :
    ∃ L' : List (Triple K), L'.length + 1 = L.length ∧
      Computes (fun A B C => F A B (C - ((t₀.w E)⁻¹ * t₀.w C) • E)) L' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ht₀
  refine ⟨(s ++ t).map fun t' => ⟨t'.u, t'.v, t'.w ∘ₗ subProj t₀.w E⟩,
    by simp only [List.length_map, List.length_append, List.length_cons]; omega, ?_⟩
  intro A B C
  have hsub := h A B (subProj t₀.w E C)
  have hkill : t₀.w (subProj t₀.w E C) = 0 := apply_subProj t₀.w hE C
  rw [subProj_apply] at hsub hkill
  show _ = F A B (C - ((t₀.w E)⁻¹ * t₀.w C) • E)
  rw [← hsub]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map]
  rw [hkill, mul_zero, zero_add]
  congr 1

/-- Substitution step in the second argument; see `killW`. -/
private theorem killV
    {F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → K}
    {L : List (Triple K)} (h : Computes F L) {t₀ : Triple K} (ht₀ : t₀ ∈ L)
    {E : Matrix (Fin 2) (Fin 2) K} (hE : t₀.v E ≠ 0) :
    ∃ L' : List (Triple K), L'.length + 1 = L.length ∧
      Computes (fun A B C => F A (B - ((t₀.v E)⁻¹ * t₀.v B) • E) C) L' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ht₀
  refine ⟨(s ++ t).map fun t' => ⟨t'.u, t'.v ∘ₗ subProj t₀.v E, t'.w⟩,
    by simp only [List.length_map, List.length_append, List.length_cons]; omega, ?_⟩
  intro A B C
  have hsub := h A (subProj t₀.v E B) C
  have hkill : t₀.v (subProj t₀.v E B) = 0 := apply_subProj t₀.v hE B
  rw [subProj_apply] at hsub hkill
  show _ = F A (B - ((t₀.v E)⁻¹ * t₀.v B) • E) C
  rw [← hsub]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map]
  rw [hkill, mul_zero, zero_mul, zero_add]
  congr 1

/-- Substitution step in the first argument; see `killW`. -/
private theorem killU
    {F : Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → Matrix (Fin 2) (Fin 2) K → K}
    {L : List (Triple K)} (h : Computes F L) {t₀ : Triple K} (ht₀ : t₀ ∈ L)
    {E : Matrix (Fin 2) (Fin 2) K} (hE : t₀.u E ≠ 0) :
    ∃ L' : List (Triple K), L'.length + 1 = L.length ∧
      Computes (fun A B C => F (A - ((t₀.u E)⁻¹ * t₀.u A) • E) B C) L' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ht₀
  refine ⟨(s ++ t).map fun t' => ⟨t'.u ∘ₗ subProj t₀.u E, t'.v, t'.w⟩,
    by simp only [List.length_map, List.length_append, List.length_cons]; omega, ?_⟩
  intro A B C
  have hsub := h (subProj t₀.u E A) B C
  have hkill : t₀.u (subProj t₀.u E A) = 0 := apply_subProj t₀.u hE A
  rw [subProj_apply] at hsub hkill
  show _ = F (A - ((t₀.u E)⁻¹ * t₀.u A) • E) B C
  rw [← hsub]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_map]
  rw [hkill, zero_mul, zero_mul, zero_add]
  congr 1

/-! ### The sandwich normalization

The trace form is invariant under `(A, B, C) ↦ (P' * A, B * R', R * C * P)` whenever `P'` and
`R'` are two-sided inverses of `P` and `R`: the three matrix products telescope into a
conjugation inside the trace.  This transports any decomposition to a decomposition of the same
length whose `w`-forms are precomposed with `C ↦ R * C * P`.  Choosing `R` and `P` adapted to
one fixed nonzero `w`-form realizes the normalization `w (E₀₀) = 0`, `w (E₁₀) = 1` that starts
the substitution chain. -/

/-- Left multiplication by a fixed matrix, as a linear map. -/
private def mulLeftLM (G : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun A := G * A
  map_add' A B := Matrix.mul_add G A B
  map_smul' s A := by simp

@[local simp] private theorem mulLeftLM_apply (G A : Matrix (Fin 2) (Fin 2) K) :
    mulLeftLM G A = G * A := rfl

/-- Right multiplication by a fixed matrix, as a linear map. -/
private def mulRightLM (G : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun A := A * G
  map_add' A B := Matrix.add_mul A B G
  map_smul' s A := by simp

@[local simp] private theorem mulRightLM_apply (G A : Matrix (Fin 2) (Fin 2) K) :
    mulRightLM G A = A * G := rfl

/-- Two-sided multiplication `C ↦ R * C * P`, as a linear map. -/
private def sandwichLM (R P : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun C := R * C * P
  map_add' C D := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' s C := by simp

@[local simp] private theorem sandwichLM_apply (R P C : Matrix (Fin 2) (Fin 2) K) :
    sandwichLM R P C = R * C * P := rfl

/-- Sandwiching a decomposition of the trace form by two inverse pairs yields another
decomposition of the trace form of the same length.

Proof sketch: instantiating the given decomposition at `(P' * A, B * R', R * C * P)` makes the
matrix products telescope, `P' * A * (B * R') * (R * C * P) = P' * (A * B * C) * P`, and the
trace of the conjugated product equals the trace of `A * B * C` by cyclicity. -/
private theorem computes_sandwich {L : List (Triple K)} (h : Computes (mulTrace K) L)
    {P P' R R' : Matrix (Fin 2) (Fin 2) K}
    (hPP' : P * P' = 1) (hR'R : R' * R = 1) :
    Computes (mulTrace K)
      (L.map fun t => ⟨t.u ∘ₗ mulLeftLM P', t.v ∘ₗ mulRightLM R', t.w ∘ₗ sandwichLM R P⟩) := by
  intro A B C
  have hval := h (P' * A) (B * R') (R * C * P)
  rw [List.map_map]
  have hmap : ((fun t : Triple K => t.u A * t.v B * t.w C) ∘
      fun t : Triple K => Triple.mk (t.u ∘ₗ mulLeftLM P') (t.v ∘ₗ mulRightLM R')
        (t.w ∘ₗ sandwichLM R P)) =
      fun t : Triple K => t.u (P' * A) * t.v (B * R') * t.w (R * C * P) := by
    funext t
    simp
  rw [hmap, hval]
  unfold mulTrace
  have hprod : P' * A * (B * R') * (R * C * P) = P' * (A * B * C) * P := by
    calc P' * A * (B * R') * (R * C * P)
        = P' * A * (B * (R' * R) * C * P) := by
          simp only [Matrix.mul_assoc]
      _ = P' * (A * B * C) * P := by
          rw [hR'R, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hprod]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPP', Matrix.one_mul]

/-- Constructive normal form for a nonzero pair: an explicit determinant-one matrix `R`, with
explicit inverse, whose first column is annihilated by the covector `(φ₀, φ₁)` while the second
column takes the value one. -/
private theorem exists_column_normalizer (φ₀ φ₁ : K) (hφ : φ₀ ≠ 0 ∨ φ₁ ≠ 0) :
    ∃ R R' : Matrix (Fin 2) (Fin 2) K, R * R' = 1 ∧ R' * R = 1 ∧
      φ₀ * R 0 0 + φ₁ * R 1 0 = 0 ∧ φ₀ * R 0 1 + φ₁ * R 1 1 = 1 := by
  by_cases h0 : φ₀ = 0
  · have h1 : φ₁ ≠ 0 := by
      rcases hφ with h | h
      · exact absurd h0 h
      · exact h
    refine ⟨!![φ₁, 0; 0, φ₁⁻¹], !![φ₁⁻¹, 0; 0, φ₁], ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1, inv_mul_cancel₀ h1]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1, inv_mul_cancel₀ h1]
    · simp [h0]
    · simp [h0, h1]
  · refine ⟨!![φ₁, φ₀⁻¹; -φ₀, 0], !![0, -φ₀⁻¹; φ₀, φ₁], ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · try simp [Matrix.mul_apply, Fin.sum_univ_two]
          try field_simp
          try ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · try simp [Matrix.mul_apply, Fin.sum_univ_two]
          try field_simp
          try ring
    · simp
      ring
    · simp [h0]

/-- The value of a form on `R * E₀₀ * P` and `R * E₁₀ * P` depends only on the first row of `P`
and the values of the form on the corresponding column of matrix units; explicit version for
`P = 1` (first row `(1,0)`, selecting column 0). -/
private theorem sandwich_value_col0 (w : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (R : Matrix (Fin 2) (Fin 2) K) :
    w (R * E00 * 1) = R 0 0 * w E00 + R 1 0 * w E10 ∧
      w (R * E10 * 1) = R 0 1 * w E00 + R 1 1 * w E10 := by
  have h1 : R * E00 * 1 = R 0 0 • E00 + R 1 0 • E10 := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, E10, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : R * E10 * 1 = R 0 1 • E00 + R 1 1 • E10 := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, E10, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [h1]; simp [smul_eq_mul]
  · rw [h2]; simp [smul_eq_mul]

/-- Explicit version of the sandwich values for `P` the swap matrix (first row `(0,1)`,
selecting column 1). -/
private theorem sandwich_value_col1 (w : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (R : Matrix (Fin 2) (Fin 2) K) :
    w (R * E00 * !![0, 1; 1, 0]) = R 0 0 * w E01 + R 1 0 * w E11 ∧
      w (R * E10 * !![0, 1; 1, 0]) = R 0 1 * w E01 + R 1 1 * w E11 := by
  have h1 : R * E00 * !![0, 1; 1, 0] = R 0 0 • E01 + R 1 0 • E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E00, E01, E11, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : R * E10 * !![0, 1; 1, 0] = R 0 1 • E01 + R 1 1 • E11 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E10, E01, E11, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rw [h1]; simp [smul_eq_mul]
  · rw [h2]; simp [smul_eq_mul]

/-- For every nonzero linear form `w` on `2 × 2` matrices there are two invertible sandwich
matrices `R`, `P`, with explicit two-sided inverses, such that the transported form
`C ↦ w (R * C * P)` vanishes on the matrix unit `E₀₀` and takes the value one on `E₁₀`.

Proof sketch: some matrix unit detects `w`.  The products `R * E₀₀ * P` and `R * E₁₀ * P` are
combinations of the units in the column selected by the first row of `P`, weighted by the
columns of `R`.  Choose `P` to select a column `j` on which `w` does not vanish identically and
choose `R` by `exists_column_normalizer` for the value pair of `w` on column `j`. -/
private theorem exists_sandwich_normalizer (w : Matrix (Fin 2) (Fin 2) K →ₗ[K] K)
    (hw : w ≠ 0) :
    ∃ R R' P P' : Matrix (Fin 2) (Fin 2) K,
      R * R' = 1 ∧ R' * R = 1 ∧ P * P' = 1 ∧ P' * P = 1 ∧
      w (R * E00 * P) = 0 ∧ w (R * E10 * P) = 1 := by
  have hunit : ¬(w (E00 (K := K)) = 0 ∧ w (E01 (K := K)) = 0 ∧
      w (E10 (K := K)) = 0 ∧ w (E11 (K := K)) = 0) := by
    rintro ⟨h1, h2, h3, h4⟩
    apply hw
    ext M
    rw [form_apply_eq, h1, h2, h3, h4]
    simp
  by_cases hcol0 : w (E00 (K := K)) ≠ 0 ∨ w (E10 (K := K)) ≠ 0
  · obtain ⟨R, R', hRR', hR'R, hker, hone⟩ :=
      exists_column_normalizer (w E00) (w E10) hcol0
    refine ⟨R, R', 1, 1, hRR', hR'R, Matrix.one_mul 1, Matrix.one_mul 1, ?_, ?_⟩
    · rw [(sandwich_value_col0 w R).1]
      calc R 0 0 * w E00 + R 1 0 * w E10
          = w E00 * R 0 0 + w E10 * R 1 0 := by ring
        _ = 0 := hker
    · rw [(sandwich_value_col0 w R).2]
      calc R 0 1 * w E00 + R 1 1 * w E10
          = w E00 * R 0 1 + w E10 * R 1 1 := by ring
        _ = 1 := hone
  · push Not at hcol0
    have hcol1 : w (E01 (K := K)) ≠ 0 ∨ w (E11 (K := K)) ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hunit ⟨hcol0.1, hboth.1, hcol0.2, hboth.2⟩
    obtain ⟨R, R', hRR', hR'R, hker, hone⟩ :=
      exists_column_normalizer (w E01) (w E11) hcol1
    have hswap : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; 1, 0] = 1 := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      norm_num
    refine ⟨R, R', !![0, 1; 1, 0], !![0, 1; 1, 0], hRR', hR'R, hswap, hswap, ?_, ?_⟩
    · rw [(sandwich_value_col1 w R).1]
      calc R 0 0 * w E01 + R 1 0 * w E11
          = w E01 * R 0 0 + w E11 * R 1 0 := by ring
        _ = 0 := hker
    · rw [(sandwich_value_col1 w R).2]
      calc R 0 1 * w E01 + R 1 1 * w E11
          = w E01 * R 0 1 + w E11 * R 1 1 := by ring
        _ = 1 := hone

/-! ### The explicit trace computations

Each substitution step is justified by evaluating the current trilinear identity at a triple of
matrix units.  The accumulated substitutions contribute corrections along fixed matrix units
whose products vanish structurally, so every test value is exactly `1` and the two final slices
are exactly the matrix entries `A 0 0` and `A 0 1`, independently of all substitution
parameters.  The parameters `s, a, b, b', k, g, g', p, q` below are those correction
coefficients. -/

/-- Test value for the first `v`-kill: the trace identity at `(E₁₁, E₁₁, E₁₁)` after the
`w`-substitution along `E₁₀`. -/
private theorem trace_T2 (s : K) : mulTrace K E11 E11 (E11 - s • E10) = 1 := by
  unfold mulTrace
  simp [E10, E11, Matrix.trace_fin_two]

/-- Test value for the second `v`-kill, at `(E₁₀, E₀₁, E₁₁)`. -/
private theorem trace_T3 (a s : K) :
    mulTrace K E10 (E01 - a • E11) (E11 - s • E10) = 1 := by
  unfold mulTrace
  simp [E01, E10, E11, Matrix.trace_fin_two]

/-- Test value for the first `u`-kill, at `(E₁₀, E₀₀, E₀₁)`. -/
private theorem trace_T4 (b b' s : K) :
    mulTrace K E10 ((E00 - b • E01) - b' • E11) (E01 - s • E10) = 1 := by
  unfold mulTrace
  simp [E00, E01, E10, E11, Matrix.trace_fin_two]

/-- Test value for the second `u`-kill, at `(E₁₁, E₁₀, E₀₁)`. -/
private theorem trace_T5 (k g g' s : K) :
    mulTrace K (E11 - k • E10) ((E10 - g • E01) - g' • E11) (E01 - s • E10) = 1 := by
  unfold mulTrace
  simp [E01, E10, E11, Matrix.trace_fin_two]

/-- First final slice: after all five substitutions the identity at `(A, E₀₀, E₀₀)` computes the
matrix entry `A 0 0`. -/
private theorem trace_sliceA (A : Matrix (Fin 2) (Fin 2) K) (q p b b' : K) :
    mulTrace K ((A - q • E11) - p • E10) ((E00 - b • E01) - b' • E11) E00 = A 0 0 := by
  unfold mulTrace
  simp [E00, E01, E10, E11, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- Second final slice: after all five substitutions the identity at `(A, E₁₀, E₀₀)` computes
the matrix entry `A 0 1`. -/
private theorem trace_sliceB (A : Matrix (Fin 2) (Fin 2) K) (q p g g' : K) :
    mulTrace K ((A - q • E11) - p • E10) ((E10 - g • E01) - g' • E11) E00 = A 0 1 := by
  unfold mulTrace
  simp [E00, E01, E10, E11, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The initial detection value: the trace identity at `(E₀₀, E₀₀, E₀₀)` equals one. -/
private theorem trace_T0 : mulTrace K E00 E00 E00 = 1 := by
  unfold mulTrace
  simp [E00, Matrix.trace_fin_two]

/-! ### The main lower bound for trilinear decompositions -/

/-- **Winograd's lower bound, trilinear form.**  Every decomposition of the `2 × 2` matrix
trace form `(A, B, C) ↦ trace (A * B * C)` into rank-one products of linear forms has at least
seven terms, over every field.

Proof sketch: this is the substitution-method proof of Bläser–Christandl–Zuiddam (2018),
specialized to the exact tensor and sequentialized.  First a term with nonzero `w`-form is
sandwich-normalized so that its `w`-form vanishes on `E₀₀` and equals one on `E₁₀`
(`exists_sandwich_normalizer`; this uses the invariance of the trace form under
`(A,B,C) ↦ (P'A, BR', RCP)`).  Killing that term substitutes the `C`-variable along `E₁₀`.
Four further adaptive kills follow: `v`-forms at `E₁₁` and `E₀₁`, then `u`-forms at `E₁₀` and
`E₁₁`; each detecting term exists because the current identity evaluates to `1` at an explicit
triple of matrix units (`trace_T2`–`trace_T5`), uniformly in all substitution parameters.  At
most `length - 5` terms remain, but the surviving identity computes both slices `A ↦ A 0 0` and
`A ↦ A 0 1` (`trace_sliceA`, `trace_sliceB`; here the normalization `w(E₀₀) = 0` enters), and a
list of at most one rank-one term cannot compute two linearly independent forms.  Hence
`length ≥ 7`. -/
theorem Computes.length_ge_seven {L : List (Triple K)} (h : Computes (mulTrace K) L) :
    7 ≤ L.length := by
  by_contra hlt
  push Not at hlt
  -- Step 0: find a term with a nonzero `w`-form.
  obtain ⟨t₀, ht₀, -, -, hw₀⟩ :=
    exists_triple_of_ne_zero h (X := E00) (Y := E00) (Z := E00)
      (by rw [trace_T0]; exact one_ne_zero)
  have hwform : t₀.w ≠ 0 := by
    intro h0
    rw [h0] at hw₀
    exact hw₀ rfl
  -- Step 0': sandwich-normalize that term.
  obtain ⟨R, R', P, P', hRR', hR'R, hPP', hP'P, hn0, hn1⟩ :=
    exists_sandwich_normalizer t₀.w hwform
  have h₁ := computes_sandwich h hPP' hR'R
  set t₁ : Triple K :=
    ⟨t₀.u ∘ₗ mulLeftLM P', t₀.v ∘ₗ mulRightLM R', t₀.w ∘ₗ sandwichLM R P⟩ with ht₁def
  have ht₁ : t₁ ∈ L.map fun t : Triple K =>
      (⟨t.u ∘ₗ mulLeftLM P', t.v ∘ₗ mulRightLM R', t.w ∘ₗ sandwichLM R P⟩ : Triple K) :=
    List.mem_map_of_mem ht₀
  have hw100 : t₁.w E00 = 0 := by
    rw [ht₁def]
    simpa using hn0
  have hw110 : t₁.w E10 = 1 := by
    rw [ht₁def]
    simpa using hn1
  -- Kill 1: the normalized `w`-form, substituting `C` along `E₁₀`.
  obtain ⟨L₂, hlen₂, h₂⟩ := killW h₁ ht₁ (E := E10) (by rw [hw110]; exact one_ne_zero)
  simp only [hw110, inv_one, one_mul] at h₂
  -- Kill 2: a `v`-form detected at `E₁₁`, substituting `B` along `E₁₁`.
  obtain ⟨t₂, ht₂, -, hv₂, -⟩ :=
    exists_triple_of_ne_zero h₂ (X := E11) (Y := E11) (Z := E11)
      (by
        show mulTrace K E11 E11 (E11 - t₁.w E11 • E10) ≠ 0
        rw [trace_T2]; exact one_ne_zero)
  obtain ⟨L₃, hlen₃, h₃⟩ := killV h₂ ht₂ (E := E11) hv₂
  -- Kill 3: a `v`-form detected at `E₀₁`, substituting `B` along `E₀₁`.
  obtain ⟨t₃, ht₃, -, hv₃, -⟩ :=
    exists_triple_of_ne_zero h₃ (X := E10) (Y := E01) (Z := E11)
      (by
        show mulTrace K E10 (E01 - ((t₂.v E11)⁻¹ * t₂.v E01) • E11)
          (E11 - t₁.w E11 • E10) ≠ 0
        rw [trace_T3]; exact one_ne_zero)
  obtain ⟨L₄, hlen₄, h₄⟩ := killV h₃ ht₃ (E := E01) hv₃
  -- Kill 4: a `u`-form detected at `E₁₀`, substituting `A` along `E₁₀`.
  obtain ⟨t₄, ht₄, hu₄, -, -⟩ :=
    exists_triple_of_ne_zero h₄ (X := E10) (Y := E00) (Z := E01)
      (by
        show mulTrace K E10
          ((E00 - ((t₃.v E01)⁻¹ * t₃.v E00) • E01) -
            ((t₂.v E11)⁻¹ * t₂.v (E00 - ((t₃.v E01)⁻¹ * t₃.v E00) • E01)) • E11)
          (E01 - t₁.w E01 • E10) ≠ 0
        rw [trace_T4]; exact one_ne_zero)
  obtain ⟨L₅, hlen₅, h₅⟩ := killU h₄ ht₄ (E := E10) hu₄
  -- Kill 5: a `u`-form detected at `E₁₁`, substituting `A` along `E₁₁`.
  obtain ⟨t₅, ht₅, hu₅, -, -⟩ :=
    exists_triple_of_ne_zero h₅ (X := E11) (Y := E10) (Z := E01)
      (by
        show mulTrace K (E11 - ((t₄.u E10)⁻¹ * t₄.u E11) • E10)
          ((E10 - ((t₃.v E01)⁻¹ * t₃.v E10) • E01) -
            ((t₂.v E11)⁻¹ * t₂.v (E10 - ((t₃.v E01)⁻¹ * t₃.v E10) • E01)) • E11)
          (E01 - t₁.w E01 • E10) ≠ 0
        rw [trace_T5]; exact one_ne_zero)
  obtain ⟨L₆, hlen₆, h₆⟩ := killU h₅ ht₅ (E := E11) hu₅
  -- The two surviving slices.
  have hsA : ∀ A : Matrix (Fin 2) (Fin 2) K,
      (L₆.map fun t => t.u A * t.v E00 * t.w E00).sum = A 0 0 := by
    intro A
    have hh := h₆ A E00 E00
    rw [hh]
    show mulTrace K
      ((A - ((t₅.u E11)⁻¹ * t₅.u A) • E11) -
        ((t₄.u E10)⁻¹ * t₄.u (A - ((t₅.u E11)⁻¹ * t₅.u A) • E11)) • E10)
      ((E00 - ((t₃.v E01)⁻¹ * t₃.v E00) • E01) -
        ((t₂.v E11)⁻¹ * t₂.v (E00 - ((t₃.v E01)⁻¹ * t₃.v E00) • E01)) • E11)
      (E00 - t₁.w E00 • E10) = A 0 0
    rw [hw100, zero_smul, sub_zero]
    exact trace_sliceA A _ _ _ _
  have hsB : ∀ A : Matrix (Fin 2) (Fin 2) K,
      (L₆.map fun t => t.u A * t.v E10 * t.w E00).sum = A 0 1 := by
    intro A
    have hh := h₆ A E10 E00
    rw [hh]
    show mulTrace K
      ((A - ((t₅.u E11)⁻¹ * t₅.u A) • E11) -
        ((t₄.u E10)⁻¹ * t₄.u (A - ((t₅.u E11)⁻¹ * t₅.u A) • E11)) • E10)
      ((E10 - ((t₃.v E01)⁻¹ * t₃.v E10) • E01) -
        ((t₂.v E11)⁻¹ * t₂.v (E10 - ((t₃.v E01)⁻¹ * t₃.v E10) • E01)) • E11)
      (E00 - t₁.w E00 • E10) = A 0 1
    rw [hw100, zero_smul, sub_zero]
    exact trace_sliceB A _ _ _ _
  -- Length bookkeeping: at most one term survives.
  have hlenL : (L.map fun t : Triple K =>
      (⟨t.u ∘ₗ mulLeftLM P', t.v ∘ₗ mulRightLM R', t.w ∘ₗ sandwichLM R P⟩ : Triple K)).length =
      L.length := List.length_map _
  have hL₆ : L₆.length ≤ 1 := by omega
  -- A list of length at most one cannot compute both slices.
  match L₆, hL₆, hsA, hsB with
  | [], _, hsA, _ =>
      have h1 := hsA (E00 (K := K))
      simp [E00] at h1
  | [ta], _, hsA, hsB =>
      have e1 : ta.u E00 * ta.v E00 * ta.w E00 = 1 := by
        simpa [E00] using hsA (E00 (K := K))
      have e2 : ta.u E00 * ta.v E10 * ta.w E00 = 0 := by
        simpa [E00] using hsB (E00 (K := K))
      have e3 : ta.u E01 * ta.v E10 * ta.w E00 = 1 := by
        simpa [E01] using hsB (E01 (K := K))
      have hne : ta.u E00 * ta.v E00 * ta.w E00 ≠ 0 := by
        rw [e1]; exact one_ne_zero
      have hu00 : ta.u E00 ≠ 0 := by
        intro h0; exact hne (by rw [h0, zero_mul, zero_mul])
      have hw00 : ta.w E00 ≠ 0 := by
        intro h0; exact hne (by rw [h0, mul_zero])
      have hv10 : ta.v E10 = 0 := by
        rcases mul_eq_zero.mp e2 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' hu00
          · exact h''
        · exact absurd h' hw00
      rw [hv10, mul_zero, zero_mul] at e3
      exact zero_ne_one e3

end Winograd
end AlgebraicComplexity

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (R : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mm/b47-mm-rank-2-2-2-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Winograd (1971) lower bound `R(2, 2, 2) ≥ R` over `ℝ`. -/
def target_pred (R : ℝ) : Prop :=
  ∀ (r : ℕ)
    (U : Fin r → Fin 2 → Fin 2 → ℝ)
    (V : Fin r → Fin 2 → Fin 2 → ℝ)
    (W : Fin r → Fin 2 → Fin 2 → ℝ),
    (∀ (A B : Fin 2 → Fin 2 → ℝ) (i k : Fin 2),
      (∑ t : Fin r,
        W t i k * (∑ a : Fin 2, ∑ b : Fin 2, U t a b * A a b) *
          (∑ b : Fin 2, ∑ c : Fin 2, V t b c * B b c)) =
      ∑ j : Fin 2, A i j * B j k) →
    R ≤ (r : ℝ)

private def matrixEntryForm (c : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun A := ∑ i : Fin 2, ∑ j : Fin 2, c i j * A i j
  map_add' A B := by
    simp only [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem matrixEntryForm_apply (c A : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixEntryForm c A = ∑ i : Fin 2, ∑ j : Fin 2, c i j * A i j := rfl

theorem target_bound : target_pred (7) := by
  intro r U V W h
  let term (t : Fin r) : AlgebraicComplexity.Winograd.Triple ℝ :=
    ⟨matrixEntryForm (U t),matrixEntryForm (V t),
     matrixEntryForm (fun k i => W t i k)⟩
  let L := List.ofFn term
  have hcomp : AlgebraicComplexity.Winograd.Computes (AlgebraicComplexity.Winograd.mulTrace ℝ) L := by
    intro A B C
    let f (t : Fin r) := ∑ a : Fin 2, ∑ b : Fin 2, U t a b * A a b
    let g (t : Fin r) := ∑ b : Fin 2, ∑ c : Fin 2, V t b c * B b c
    have hAB (i k : Fin 2) : (∑ t : Fin r, W t i k * f t * g t) = (A*B) i k :=
      h A B i k
    calc
      _ = ∑ t : Fin r, f t * g t * (∑ k : Fin 2, ∑ i : Fin 2, W t i k * C k i) := by
        simp only [L,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
        rfl
      _ = ∑ t : Fin r, f t * g t * (∑ i : Fin 2, ∑ k : Fin 2, W t i k * C k i) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm]
      _ = ∑ i : Fin 2, ∑ k : Fin 2, (∑ t : Fin r, W t i k * f t * g t) * C k i := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = (A*B*C).trace := by
        simp only [hAB,Matrix.trace,Matrix.diag_apply]
        rfl
      _ = _ := rfl
  have hlen := AlgebraicComplexity.Winograd.Computes.length_ge_seven hcomp
  simp only [L,List.length_ofFn] at hlen
  exact_mod_cast hlen

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
