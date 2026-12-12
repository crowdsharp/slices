import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Pointwise

/- The geometric proof below is adapted from the Formal Conjectures authors,
   mo271/formal-conjectures at 07a6d25f07ba0e16a916be14e9830c36cfcb9777.
   https://github.com/mo271/formal-conjectures/tree/07a6d25f07ba0e16a916be14e9830c36cfcb9777/FormalConjectures/Wikipedia/Borsuk
   Changes: combined the needed modules, replaced umbrella imports and
   metadata-only attributes, adapted to Lean 4.36.0 and the CrowdSharp lock.
   The upstream copyright notices and Apache License 2.0 are included. -/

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

section
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Borsuk's conjecture: definitions and basic API

This file defines `HasBorsukCover k s` (the set `s` can be covered by `k` sets of strictly
smaller extended diameter) and `BorsukConjecture n` (every bounded subset of $\mathbb{R}^n$
with at least two points has a Borsuk cover by `n + 1` sets), together with basic API:
monotonicity in the number of pieces, restriction of the pieces to `s`, and transfer along
isometries and scalings.

We use the extended diameter `Metric.ediam` (with values in `ℝ≥0∞`) rather than
`Metric.diam`, since the latter takes the junk value `0` on unbounded sets, which would make
`Set.univ` a "small" covering set. With `Metric.ediam` no such degeneracy occurs.

The statements of the conjecture and of the known results, with references, are in
`FormalConjectures.Wikipedia.BorsukConjecture`. The proofs are in the other files of
`FormalConjectures/Wikipedia/Borsuk/`.
-/

namespace Borsuk

open Metric Bornology Set
open scoped Pointwise ENNReal EuclideanGeometry

section PseudoEMetric

variable {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]

/-- `HasBorsukCover k s` means that the set `s` can be covered by `k` sets, each of
strictly smaller (extended) diameter than `s` itself.

Note the built-in degeneracies: a set of diameter `0` (in particular a singleton) admits no
Borsuk cover at all, and an unbounded set admits no *finite* Borsuk cover, since every
covering set would have to be bounded.  This matches Borsuk's formulation, which considers
bounded sets with at least two points. -/
def HasBorsukCover (k : ℕ) (s : Set E) : Prop :=
  ∃ c : Fin k → Set E, s ⊆ ⋃ i, c i ∧ ∀ i, ediam (c i) < ediam s

/--
**Borsuk's conjecture** in dimension `n`: every bounded subset of $\mathbb{R}^n$ with at
least two points can be partitioned into $n + 1$ sets of strictly smaller diameter.
-/
def BorsukConjecture (n : ℕ) : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin n)), IsBounded s → s.Nontrivial → HasBorsukCover (n + 1) s

namespace HasBorsukCover

/-- A nonempty set with a Borsuk cover has positive diameter; equivalently, it is not a
subsingleton. -/

theorem ediam_pos {k : ℕ} {s : Set E} (h : HasBorsukCover k s) (hs : s.Nonempty) :
    0 < ediam s := by
  obtain ⟨c, hcov, hdiam⟩ := h
  obtain ⟨x, hx⟩ := hs
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact lt_of_le_of_lt zero_le (hdiam i)

/-- Monotonicity in the number of pieces: a Borsuk cover by `k` sets yields one by `l ≥ k`
sets, for nonempty `s` (the extra pieces are empty).  The nonemptiness hypothesis is needed:
the empty set is covered by zero sets, but a cover by one set would require a set of
diameter less than `0`. -/

theorem mono {k l : ℕ} {s : Set E} (h : HasBorsukCover k s) (hs : s.Nonempty)
    (hkl : k ≤ l) : HasBorsukCover l s := by
  have hpos : 0 < ediam s := h.ediam_pos hs
  obtain ⟨c, hcov, hdiam⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < k then c ⟨j, hj⟩ else ∅, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    refine mem_iUnion.mpr ⟨Fin.castLE hkl i, ?_⟩
    simpa [Fin.castLE, i.isLt] using hi
  · intro j
    dsimp only
    split
    · exact hdiam _
    · simpa [ediam_empty] using hpos

/-- The pieces of a Borsuk cover may be taken to be subsets of `s`. -/

theorem exists_subsets {k : ℕ} {s : Set E} (h : HasBorsukCover k s) :
    ∃ c : Fin k → Set E, (∀ i, c i ⊆ s) ∧ s = ⋃ i, c i ∧ ∀ i, ediam (c i) < ediam s := by
  obtain ⟨c, hcov, hdiam⟩ := h
  refine ⟨fun i => c i ∩ s, fun i => inter_subset_right, ?_, fun i =>
    lt_of_le_of_lt (ediam_mono inter_subset_left) (hdiam i)⟩
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => inter_subset_right)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
  exact mem_iUnion.mpr ⟨i, hi, hx⟩

/-- Borsuk covers are preserved by isometries (applied to the whole space).  This is the
workhorse for transferring the Borsuk problem along coordinate changes, e.g. identifying a
hyperplane in `ℝ^(n+1)` with `ℝ^n`. -/

theorem image {k : ℕ} {s : Set E} (e : E ≃ᵢ F) (h : HasBorsukCover k s) :
    HasBorsukCover k (e '' s) := by
  obtain ⟨c, hcov, hdiam⟩ := h
  refine ⟨fun i => e '' c i, ?_, fun i => ?_⟩
  · rw [← image_iUnion]
    exact image_mono hcov
  · rw [e.ediam_image, e.ediam_image]
    exact hdiam i

/-- Transfer of a Borsuk cover along an isometric equivalence, preimage version. -/

theorem preimage {k : ℕ} {s : Set F} (e : E ≃ᵢ F) (h : HasBorsukCover k (e ⁻¹' s)) :
    HasBorsukCover k s := by
  have h2 := h.image e
  rwa [image_preimage_eq s e.surjective] at h2

/-- Borsuk covers are preserved by nonzero scalar rescalings. -/

theorem smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {s : Set E}
    {r : ℝ} (hr : r ≠ 0) (h : HasBorsukCover k s) : HasBorsukCover k (r • s) := by
  obtain ⟨c, hcov, hdiam⟩ := h
  refine ⟨fun i => r • c i, ?_, fun i => ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    exact mem_iUnion.mpr ⟨i, smul_mem_smul_set hi⟩
  · rw [ediam_smul₀, ediam_smul₀]
    have hr0 : (0 : ℝ≥0∞) < (‖r‖₊ : ℝ≥0∞) := by
      simpa [pos_iff_ne_zero] using hr
    rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_comm,
      mul_comm (‖r‖₊ : ℝ≥0∞)]
    exact ENNReal.mul_lt_mul_left hr0.ne' ENNReal.coe_ne_top (hdiam i)

end HasBorsukCover

end PseudoEMetric

end Borsuk
end


section
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Gale's octahedron cover in dimension three

Every compact set of diameter at most `√3` in `ℝ³` can be rotated and translated into
the regular octahedron `{x : |x₁| + |x₂| + |x₃| ≤ 3/2}` (whose opposite faces are at
distance `√3`).

The proof follows Gale.  The four functionals `L₁ = x₁+x₂+x₃`, `L₂ = x₁-x₂-x₃`,
`L₃ = -x₁+x₂-x₃`, `L₄ = -x₁-x₂+x₃` (the unnormalised outer normals of four pairwise
non-opposite faces) sum to zero, and rotating by `π/2` about the third axis carries the
frame to its negation: `Lᵢ (rot (t+π/2) x) = -L_{τ i} (rot t x)` for the 4-cycle
`τ = (1 3 4 2)`.  Consequently the sum `F(t)` of all slab midpoints
`(sup + inf) Lᵢ (rot t ·)` over `K` satisfies `F(t + π/2) = -F(t)`, so the
intermediate value theorem provides `t*` with `F(t*) = 0`; at such an angle a single
translation centres all four slabs simultaneously (solvable because `ΣLᵢ = 0`), and
each centred slab has half-width `≤ 3/2` since `sup Lᵢ - inf Lᵢ ≤ ‖nᵢ‖ · diam K = 3`.
Finally `max (±L₁, ±L₂, ±L₃, ±L₄) = |x₁| + |x₂| + |x₃|`.

Main result: `Space.exists_oct_position`.
-/

namespace Borsuk

open Metric Bornology Set Real

namespace Space

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/- ### The four octahedral functionals -/

/-- First octahedral functional, `x₁ + x₂ + x₃`. -/
def L1 (y : E3) : ℝ := y 0 + y 1 + y 2

/-- Second octahedral functional, `x₁ - x₂ - x₃`. -/
def L2 (y : E3) : ℝ := y 0 - y 1 - y 2

/-- Third octahedral functional, `-x₁ + x₂ - x₃`. -/
def L3 (y : E3) : ℝ := -y 0 + y 1 - y 2

/-- Fourth octahedral functional, `-x₁ - x₂ + x₃`. -/
def L4 (y : E3) : ℝ := -y 0 - y 1 + y 2

/-- The four functionals sum to zero. -/

theorem L_sum (y : E3) : L1 y + L2 y + L3 y + L4 y = 0 := by
  simp only [L1, L2, L3, L4]; ring

/- ### Rotation about the third axis -/

/-- Rotation by angle `t` about the third coordinate axis. -/
noncomputable def rot (t : ℝ) (x : E3) : E3 :=
  !₂[cos t * x 0 - sin t * x 1, sin t * x 0 + cos t * x 1, x 2]

@[simp] theorem rot_apply_zero (t : ℝ) (x : E3) :
    rot t x 0 = cos t * x 0 - sin t * x 1 := rfl

@[simp] theorem rot_apply_one (t : ℝ) (x : E3) :
    rot t x 1 = sin t * x 0 + cos t * x 1 := rfl

@[simp] theorem rot_apply_two (t : ℝ) (x : E3) : rot t x 2 = x 2 := rfl

/-- The rotation preserves distances. -/

theorem dist_rot (t : ℝ) (x y : E3) : dist (rot t x) (rot t y) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [rot_apply_zero, rot_apply_one, rot_apply_two, Real.dist_eq, sq_abs]
  have h := sin_sq_add_cos_sq t
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * h

/-- Rotations compose additively in the angle. -/

theorem rot_rot (s t : ℝ) (x : E3) : rot s (rot t x) = rot (s + t) x := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change rot s (rot t x) 0 = rot (s + t) x 0
    simp only [rot_apply_zero, rot_apply_one, cos_add, sin_add]; ring
  · change rot s (rot t x) 1 = rot (s + t) x 1
    simp only [rot_apply_zero, rot_apply_one, cos_add, sin_add]; ring
  · change rot s (rot t x) 2 = rot (s + t) x 2
    simp only [rot_apply_two]

/-- Rotation by `0` is the identity. -/

theorem rot_zero (x : E3) : rot 0 x = x := by
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change rot 0 x 0 = x 0
    simp
  · change rot 0 x 1 = x 1
    simp
  · rfl

/- ### The frame-swap identities

Rotating by an extra `π/2` carries each functional to the negation of another:
the 4-cycle `L₁ ↦ -L₃ ↦ -(-L₄) …`, recorded functional-by-functional. -/

theorem L1_rot_add (t : ℝ) (x : E3) : L1 (rot (t + π / 2) x) = -L3 (rot t x) := by
  simp only [L1, L3, rot_apply_zero, rot_apply_one, rot_apply_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem L2_rot_add (t : ℝ) (x : E3) : L2 (rot (t + π / 2) x) = -L1 (rot t x) := by
  simp only [L1, L2, rot_apply_zero, rot_apply_one, rot_apply_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem L3_rot_add (t : ℝ) (x : E3) : L3 (rot (t + π / 2) x) = -L4 (rot t x) := by
  simp only [L3, L4, rot_apply_zero, rot_apply_one, rot_apply_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem L4_rot_add (t : ℝ) (x : E3) : L4 (rot (t + π / 2) x) = -L2 (rot t x) := by
  simp only [L2, L4, rot_apply_zero, rot_apply_one, rot_apply_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

/- ### Lipschitz estimates -/

/-- Distance in `E3`, written out in coordinates. -/

theorem dist_eq_sqrt (y z : E3) :
    dist y z = Real.sqrt ((y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 + (y 2 - z 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- From `u² ≤ 3v²` with `v ≥ 0` conclude `u ≤ √3 v`. -/

private theorem le_sqrt3_mul_of_sq_le {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ 3 * v ^ 2) :
    u ≤ Real.sqrt 3 * v := by
  have h1 : u ≤ |u| := le_abs_self u
  have h2 : |u| = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
  have h3 : Real.sqrt (u ^ 2) ≤ Real.sqrt (3 * v ^ 2) := Real.sqrt_le_sqrt h
  have h4 : Real.sqrt (3 * v ^ 2) = Real.sqrt 3 * v := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hv]
  linarith

/-- Each octahedral functional is `√3`-Lipschitz (Cauchy–Schwarz, `‖nᵢ‖ = √3`). -/

theorem L1_lip (y z : E3) : L1 y - L1 z ≤ Real.sqrt 3 * dist y z := by
  refine le_sqrt3_mul_of_sq_le dist_nonneg ?_
  rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  simp only [L1]
  nlinarith [sq_nonneg ((y 0 - z 0) - (y 1 - z 1)), sq_nonneg ((y 0 - z 0) - (y 2 - z 2)),
    sq_nonneg ((y 1 - z 1) - (y 2 - z 2)), sq_nonneg ((y 0 - z 0) + (y 1 - z 1)),
    sq_nonneg ((y 0 - z 0) + (y 2 - z 2)), sq_nonneg ((y 1 - z 1) + (y 2 - z 2))]

theorem L2_lip (y z : E3) : L2 y - L2 z ≤ Real.sqrt 3 * dist y z := by
  refine le_sqrt3_mul_of_sq_le dist_nonneg ?_
  rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  simp only [L2]
  nlinarith [sq_nonneg ((y 0 - z 0) - (y 1 - z 1)), sq_nonneg ((y 0 - z 0) - (y 2 - z 2)),
    sq_nonneg ((y 1 - z 1) - (y 2 - z 2)), sq_nonneg ((y 0 - z 0) + (y 1 - z 1)),
    sq_nonneg ((y 0 - z 0) + (y 2 - z 2)), sq_nonneg ((y 1 - z 1) + (y 2 - z 2))]

theorem L3_lip (y z : E3) : L3 y - L3 z ≤ Real.sqrt 3 * dist y z := by
  refine le_sqrt3_mul_of_sq_le dist_nonneg ?_
  rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  simp only [L3]
  nlinarith [sq_nonneg ((y 0 - z 0) - (y 1 - z 1)), sq_nonneg ((y 0 - z 0) - (y 2 - z 2)),
    sq_nonneg ((y 1 - z 1) - (y 2 - z 2)), sq_nonneg ((y 0 - z 0) + (y 1 - z 1)),
    sq_nonneg ((y 0 - z 0) + (y 2 - z 2)), sq_nonneg ((y 1 - z 1) + (y 2 - z 2))]

theorem L4_lip (y z : E3) : L4 y - L4 z ≤ Real.sqrt 3 * dist y z := by
  refine le_sqrt3_mul_of_sq_le dist_nonneg ?_
  rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  simp only [L4]
  nlinarith [sq_nonneg ((y 0 - z 0) - (y 1 - z 1)), sq_nonneg ((y 0 - z 0) - (y 2 - z 2)),
    sq_nonneg ((y 1 - z 1) - (y 2 - z 2)), sq_nonneg ((y 0 - z 0) + (y 1 - z 1)),
    sq_nonneg ((y 0 - z 0) + (y 2 - z 2)), sq_nonneg ((y 1 - z 1) + (y 2 - z 2))]

/-- The squared norm is the sum of squared coordinates. -/

theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three,
    Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Rotating a point through nearby angles moves it at most proportionally to the
angle difference. -/

theorem dist_rot_rot (t s : ℝ) (x : E3) :
    dist (rot t x) (rot s x) ≤ 2 * |t - s| * ‖x‖ := by
  have hB : (0 : ℝ) ≤ 2 * |t - s| * ‖x‖ := by positivity
  have hc2 : (cos t - cos s) ^ 2 ≤ (t - s) ^ 2 := by
    have h := abs_le.mp (Real.abs_cos_sub_cos_le t s)
    have h2 := sq_le_sq' h.1 h.2
    rwa [sq_abs] at h2
  have hs2 : (sin t - sin s) ^ 2 ≤ (t - s) ^ 2 := by
    have h := abs_le.mp (Real.abs_sin_sub_sin_le t s)
    have h2 := sq_le_sq' h.1 h.2
    rwa [sq_abs] at h2
  have hx01 : x 0 ^ 2 + x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]
    nlinarith [sq_nonneg (x 2)]
  rw [dist_eq_sqrt]
  have hA : (rot t x 0 - rot s x 0) ^ 2 + (rot t x 1 - rot s x 1) ^ 2 +
      (rot t x 2 - rot s x 2) ^ 2 ≤ (2 * |t - s| * ‖x‖) ^ 2 := by
    simp only [rot_apply_zero, rot_apply_one, rot_apply_two]
    have hid : (cos t * x 0 - sin t * x 1 - (cos s * x 0 - sin s * x 1)) ^ 2 +
        (sin t * x 0 + cos t * x 1 - (sin s * x 0 + cos s * x 1)) ^ 2 +
        (x 2 - x 2) ^ 2 =
        ((cos t - cos s) ^ 2 + (sin t - sin s) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [hid]
    have hsq : (2 * |t - s| * ‖x‖) ^ 2 = 4 * (t - s) ^ 2 * ‖x‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    rw [hsq]
    have h1 : (cos t - cos s) ^ 2 + (sin t - sin s) ^ 2 ≤ 2 * (t - s) ^ 2 := by linarith
    have h2 : ((cos t - cos s) ^ 2 + (sin t - sin s) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) ≤
        2 * (t - s) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : 2 * (t - s) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ 2 * (t - s) ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hx01 (by positivity)
    nlinarith [sq_nonneg (t - s), sq_nonneg ‖x‖]
  calc Real.sqrt ((rot t x 0 - rot s x 0) ^ 2 + (rot t x 1 - rot s x 1) ^ 2 +
        (rot t x 2 - rot s x 2) ^ 2)
      ≤ Real.sqrt ((2 * |t - s| * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hA
    _ = 2 * |t - s| * ‖x‖ := Real.sqrt_sq hB

/- ### Support values along the rotation -/

/-- Supremum of a functional over the rotated set. -/
noncomputable def suppMax (f : E3 → ℝ) (K : Set E3) (t : ℝ) : ℝ :=
  sSup ((fun x => f (rot t x)) '' K)

/-- Infimum of a functional over the rotated set. -/
noncomputable def suppMin (f : E3 → ℝ) (K : Set E3) (t : ℝ) : ℝ :=
  sInf ((fun x => f (rot t x)) '' K)

section Support

variable {K : Set E3} {f g : E3 → ℝ}

theorem bddAbove_rotImage (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) (t : ℝ) :
    BddAbove ((fun x => f (rot t x)) '' K) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨f (rot t x₀) + Real.sqrt 3 * diam K, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  have h1 := hf (rot t x) (rot t x₀)
  rw [dist_rot] at h1
  have h2 : dist x x₀ ≤ diam K := dist_le_diam_of_mem hb hx hx₀
  have h3 : Real.sqrt 3 * dist x x₀ ≤ Real.sqrt 3 * diam K :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 3)
  linarith

theorem bddBelow_rotImage (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) (t : ℝ) :
    BddBelow ((fun x => f (rot t x)) '' K) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨f (rot t x₀) - Real.sqrt 3 * diam K, ?_⟩
  rintro v ⟨x, hx, rfl⟩
  have h1 := hf (rot t x₀) (rot t x)
  rw [dist_rot] at h1
  have h2 : dist x₀ x ≤ diam K := dist_le_diam_of_mem hb hx₀ hx
  have h3 : Real.sqrt 3 * dist x₀ x ≤ Real.sqrt 3 * diam K :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 3)
  linarith

theorem le_suppMax (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) {t : ℝ} {x : E3} (hx : x ∈ K) :
    f (rot t x) ≤ suppMax f K t :=
  le_csSup (bddAbove_rotImage hf hb hne t) ⟨x, hx, rfl⟩

theorem suppMin_le (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) {t : ℝ} {x : E3} (hx : x ∈ K) :
    suppMin f K t ≤ f (rot t x) :=
  csInf_le (bddBelow_rotImage hf hb hne t) ⟨x, hx, rfl⟩

/-- The width bound: the slab has width at most `√3 · diam K`. -/

theorem suppMax_le (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) (t : ℝ) :
    suppMax f K t ≤ suppMin f K t + Real.sqrt 3 * diam K := by
  apply csSup_le (hne.image _)
  rintro v ⟨x, hx, rfl⟩
  have h1 : f (rot t x) - Real.sqrt 3 * diam K ≤ suppMin f K t := by
    apply le_csInf (hne.image _)
    rintro w ⟨y, hy, rfl⟩
    have h2 := hf (rot t x) (rot t y)
    rw [dist_rot] at h2
    have h3 : dist x y ≤ diam K := dist_le_diam_of_mem hb hx hy
    have h4 : Real.sqrt 3 * dist x y ≤ Real.sqrt 3 * diam K :=
      mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 3)
    linarith
  linarith

/-- One-sided Lipschitz estimate for the support values in the angle. -/

theorem suppMax_sub_le (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (t s : ℝ) : suppMax f K t ≤ suppMax f K s + 2 * Real.sqrt 3 * R * |t - s| := by
  apply csSup_le (hne.image _)
  rintro v ⟨x, hx, rfl⟩
  have h1 := hf (rot t x) (rot s x)
  have h2 := dist_rot_rot t s x
  have h3 : f (rot s x) ≤ suppMax f K s := le_suppMax hf hb hne hx
  have h4 : Real.sqrt 3 * dist (rot t x) (rot s x) ≤
      Real.sqrt 3 * (2 * |t - s| * ‖x‖) :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 3)
  have h5 : Real.sqrt 3 * (2 * |t - s| * ‖x‖) ≤ Real.sqrt 3 * (2 * |t - s| * R) := by
    have h6 : 2 * |t - s| * ‖x‖ ≤ 2 * |t - s| * R :=
      mul_le_mul_of_nonneg_left (hR x hx) (by positivity)
    exact mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg 3)
  have h7 : Real.sqrt 3 * (2 * |t - s| * R) = 2 * Real.sqrt 3 * R * |t - s| := by ring
  linarith

theorem suppMin_sub_le (hf : ∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z)
    (hb : IsBounded K) (hne : K.Nonempty) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (t s : ℝ) : suppMin f K t ≤ suppMin f K s + 2 * Real.sqrt 3 * R * |t - s| := by
  have h0 : suppMin f K t ≤ suppMin f K s + 2 * Real.sqrt 3 * R * |t - s| := by
    have h1 : suppMin f K s + 2 * Real.sqrt 3 * R * |t - s| ≥ suppMin f K t := by
      have h2 : ∀ x ∈ K, suppMin f K t - 2 * Real.sqrt 3 * R * |t - s| ≤ f (rot s x) := by
        intro x hx
        have h3 := suppMin_le hf hb hne (t := t) hx
        have h4 := hf (rot t x) (rot s x)
        have h5 := dist_rot_rot t s x
        have h6 : Real.sqrt 3 * dist (rot t x) (rot s x) ≤
            Real.sqrt 3 * (2 * |t - s| * R) := by
          have h7 : dist (rot t x) (rot s x) ≤ 2 * |t - s| * R :=
            h5.trans (mul_le_mul_of_nonneg_left (hR x hx) (by positivity))
          exact mul_le_mul_of_nonneg_left h7 (Real.sqrt_nonneg 3)
        have h8 : Real.sqrt 3 * (2 * |t - s| * R) = 2 * Real.sqrt 3 * R * |t - s| := by
          ring
        linarith
      have h9 : suppMin f K t - 2 * Real.sqrt 3 * R * |t - s| ≤ suppMin f K s := by
        apply le_csInf (hne.image _)
        rintro w ⟨y, hy, rfl⟩
        exact h2 y hy
      linarith
    linarith
  exact h0

/-- Transfer of the frame-swap identities to suprema. -/

private theorem suppMax_swap {t : ℝ}
    (hfg : ∀ x : E3, f (rot (t + π / 2) x) = -g (rot t x)) :
    suppMax f K (t + π / 2) = -suppMin g K t := by
  unfold suppMax suppMin
  have himg : (fun x => f (rot (t + π / 2) x)) '' K =
      -((fun x => g (rot t x)) '' K) := by
    rw [← Set.image_neg_eq_neg, Set.image_image]
    exact Set.image_congr fun x _ => hfg x
  rw [himg, Real.sSup_neg]

/-- Transfer of the frame-swap identities to infima. -/

private theorem suppMin_swap {t : ℝ}
    (hfg : ∀ x : E3, f (rot (t + π / 2) x) = -g (rot t x)) :
    suppMin f K (t + π / 2) = -suppMax g K t := by
  unfold suppMax suppMin
  have himg : (fun x => f (rot (t + π / 2) x)) '' K =
      -((fun x => g (rot t x)) '' K) := by
    rw [← Set.image_neg_eq_neg, Set.image_image]
    exact Set.image_congr fun x _ => hfg x
  rw [himg, Real.sInf_neg]

end Support

/- ### The midpoint sum and the intermediate value argument -/

/-- Twice the sum of the four slab midpoints of the rotated set. -/
noncomputable def Fmid (K : Set E3) (t : ℝ) : ℝ :=
  suppMax L1 K t + suppMin L1 K t + (suppMax L2 K t + suppMin L2 K t) +
    (suppMax L3 K t + suppMin L3 K t) + (suppMax L4 K t + suppMin L4 K t)

/-- The frame swap makes the midpoint sum anti-periodic with period `π/2`. -/

theorem Fmid_add (K : Set E3) (t : ℝ) : Fmid K (t + π / 2) = -Fmid K t := by
  unfold Fmid
  rw [suppMax_swap (fun x => L1_rot_add t x), suppMin_swap (fun x => L1_rot_add t x),
    suppMax_swap (fun x => L2_rot_add t x), suppMin_swap (fun x => L2_rot_add t x),
    suppMax_swap (fun x => L3_rot_add t x), suppMin_swap (fun x => L3_rot_add t x),
    suppMax_swap (fun x => L4_rot_add t x), suppMin_swap (fun x => L4_rot_add t x)]
  ring

section IVT

variable {K : Set E3}

/-- The midpoint sum is continuous in the angle. -/

theorem continuous_Fmid (hb : IsBounded K) (hne : K.Nonempty) {R : ℝ}
    (hR : ∀ x ∈ K, ‖x‖ ≤ R) : Continuous (Fmid K) := by
  have hC : ∀ t s : ℝ, Fmid K t - Fmid K s ≤ 16 * Real.sqrt 3 * R * |t - s| := by
    intro t s
    have h1 := suppMax_sub_le L1_lip hb hne hR t s
    have h2 := suppMax_sub_le L2_lip hb hne hR t s
    have h3 := suppMax_sub_le L3_lip hb hne hR t s
    have h4 := suppMax_sub_le L4_lip hb hne hR t s
    have h5 := suppMin_sub_le L1_lip hb hne hR t s
    have h6 := suppMin_sub_le L2_lip hb hne hR t s
    have h7 := suppMin_sub_le L3_lip hb hne hR t s
    have h8 := suppMin_sub_le L4_lip hb hne hR t s
    unfold Fmid
    linarith
  have habs : ∀ t s : ℝ, |Fmid K t - Fmid K s| ≤ 16 * Real.sqrt 3 * R * |t - s| := by
    intro t s
    rw [abs_le]
    constructor
    · have h := hC s t
      rw [abs_sub_comm] at h
      linarith
    · exact hC t s
  have hlip : LipschitzWith (Real.toNNReal (16 * Real.sqrt 3 * R)) (Fmid K) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.dist_eq, Real.dist_eq]
    calc |Fmid K t - Fmid K s| ≤ 16 * Real.sqrt 3 * R * |t - s| := habs t s
      _ ≤ Real.toNNReal (16 * Real.sqrt 3 * R) * |t - s| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [Real.coe_toNNReal']
          exact le_max_left _ _
  exact hlip.continuous

/-- **Gale's octahedron cover**: a nonempty bounded subset of `ℝ³` of diameter at most
`√3` can be rotated and translated into the regular octahedron
`{y : |y₁| + |y₂| + |y₃| ≤ 3/2}`, whose opposite faces lie at distance `√3`. -/

theorem exists_oct_position (hb : IsBounded K) (hne : K.Nonempty)
    (hd : diam K ≤ Real.sqrt 3) :
    ∃ (t : ℝ) (c : E3), ∀ x ∈ K,
      |(rot t x - c) 0| + |(rot t x - c) 1| + |(rot t x - c) 2| ≤ 3 / 2 := by
  obtain ⟨R, hRsub⟩ := hb.subset_closedBall (0 : E3)
  have hR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx => by
    have h := hRsub hx
    rwa [mem_closedBall, dist_zero_right] at h
  -- the intermediate value theorem produces an angle with vanishing midpoint sum
  have hcont : Continuous (Fmid K) := continuous_Fmid hb hne hR
  have hanti : Fmid K (0 + π / 2) = -Fmid K 0 := Fmid_add K 0
  rw [zero_add] at hanti
  have h0mem : (0 : ℝ) ∈ Set.uIcc (Fmid K 0) (Fmid K (π / 2)) := by
    rw [hanti]
    rcases le_total 0 (Fmid K 0) with h | h
    · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, h⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h, by linarith⟩)
  obtain ⟨t₀, -, hF0⟩ := intermediate_value_uIcc hcont.continuousOn h0mem
  -- the four slab midpoints, which sum to zero at `t₀`
  set γ1 := (suppMax L1 K t₀ + suppMin L1 K t₀) / 2 with hγ1
  set γ2 := (suppMax L2 K t₀ + suppMin L2 K t₀) / 2 with hγ2
  set γ3 := (suppMax L3 K t₀ + suppMin L3 K t₀) / 2 with hγ3
  set γ4 := (suppMax L4 K t₀ + suppMin L4 K t₀) / 2 with hγ4
  have hγsum : γ1 + γ2 + γ3 + γ4 = 0 := by
    unfold Fmid at hF0
    rw [hγ1, hγ2, hγ3, hγ4]
    linarith
  -- the simultaneous centering translation
  set c : E3 := !₂[(γ1 + γ2) / 2, (γ1 + γ3) / 2, -(γ2 + γ3) / 2] with hc
  have hc0 : c 0 = (γ1 + γ2) / 2 := rfl
  have hc1 : c 1 = (γ1 + γ3) / 2 := rfl
  have hc2 : c 2 = -(γ2 + γ3) / 2 := rfl
  refine ⟨t₀, c, fun x hx => ?_⟩
  -- per-functional slab bounds around the midpoints
  have hwidth : ∀ f : E3 → ℝ, (∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z) →
      suppMax f K t₀ - suppMin f K t₀ ≤ 3 := by
    intro f hf
    have h := suppMax_le hf hb hne t₀
    have h2 : Real.sqrt 3 * diam K ≤ Real.sqrt 3 * Real.sqrt 3 :=
      mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 3)
    rw [Real.mul_self_sqrt (by norm_num)] at h2
    linarith
  have hbound : ∀ f : E3 → ℝ, (∀ y z : E3, f y - f z ≤ Real.sqrt 3 * dist y z) →
      f (rot t₀ x) - (suppMax f K t₀ + suppMin f K t₀) / 2 ≤ 3 / 2 ∧
      (suppMax f K t₀ + suppMin f K t₀) / 2 - f (rot t₀ x) ≤ 3 / 2 := by
    intro f hf
    have h1 := le_suppMax hf hb hne (t := t₀) hx
    have h2 := suppMin_le hf hb hne (t := t₀) hx
    have h3 := hwidth f hf
    constructor <;> linarith
  obtain ⟨e1, e1'⟩ := hbound L1 L1_lip
  obtain ⟨e2, e2'⟩ := hbound L2 L2_lip
  obtain ⟨e3, e3'⟩ := hbound L3 L3_lip
  obtain ⟨e4, e4'⟩ := hbound L4 L4_lip
  rw [← hγ1] at e1 e1'
  rw [← hγ2] at e2 e2'
  rw [← hγ3] at e3 e3'
  rw [← hγ4] at e4 e4'
  -- rewrite everything in the coordinates of `rot t₀ x - c`
  have hsub0 : (rot t₀ x - c) 0 = rot t₀ x 0 - c 0 := rfl
  have hsub1 : (rot t₀ x - c) 1 = rot t₀ x 1 - c 1 := rfl
  have hsub2 : (rot t₀ x - c) 2 = rot t₀ x 2 - c 2 := rfl
  have hL1 : L1 (rot t₀ x) =
      (rot t₀ x - c) 0 + (rot t₀ x - c) 1 + (rot t₀ x - c) 2 + γ1 := by
    rw [hsub0, hsub1, hsub2, hc0, hc1, hc2]
    simp only [L1]
    ring
  have hL2 : L2 (rot t₀ x) =
      (rot t₀ x - c) 0 - (rot t₀ x - c) 1 - (rot t₀ x - c) 2 + γ2 := by
    rw [hsub0, hsub1, hsub2, hc0, hc1, hc2]
    simp only [L2]
    ring
  have hL3 : L3 (rot t₀ x) =
      -(rot t₀ x - c) 0 + (rot t₀ x - c) 1 - (rot t₀ x - c) 2 + γ3 := by
    rw [hsub0, hsub1, hsub2, hc0, hc1, hc2]
    simp only [L3]
    ring
  have hL4 : L4 (rot t₀ x) =
      -(rot t₀ x - c) 0 - (rot t₀ x - c) 1 + (rot t₀ x - c) 2 + γ4 := by
    rw [hsub0, hsub1, hsub2, hc0, hc1, hc2]
    simp only [L4]
    have h4 : γ4 = -γ1 - γ2 - γ3 := by linarith
    rw [h4]
    ring
  rw [hL1] at e1 e1'
  rw [hL2] at e2 e2'
  rw [hL3] at e3 e3'
  rw [hL4] at e4 e4'
  -- the eight sign patterns
  rcases abs_cases ((rot t₀ x - c) 0) with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;>
    rcases abs_cases ((rot t₀ x - c) 1) with ⟨h₂, -⟩ | ⟨h₂, -⟩ <;>
      rcases abs_cases ((rot t₀ x - c) 2) with ⟨h₃, -⟩ | ⟨h₃, -⟩ <;>
        rw [h₁, h₂, h₃] <;> linarith

end IVT

end Space

end Borsuk
end


section
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Truncating the octahedron at three corners

Grünbaum's refinement of Gale's cover: a set of diameter at most `√3` inside the
regular octahedron `{‖x‖₁ ≤ 3/2}` misses, for each coordinate axis, one of the two
corner caps cut off at height `13/15` — two points in opposite caps would be at
distance `26/15 > √3` apart.  Reflecting coordinates accordingly places the set inside
the truncated body `T = {‖x‖₁ ≤ 3/2, x₁ ≤ 13/15, x₂ ≤ 13/15, x₃ ≤ 13/15}`.  (The cut
`13/15 = 0.8667` is a rational hair above the deepest admissible depth `√3/2`, keeping
all later dissection data rational.)

Main result: `Space.exists_truncated_position`.
-/

namespace Borsuk

open Metric Bornology Set Real

namespace Space

/-- Coordinate distances are bounded by the Euclidean distance. -/

theorem abs_coord_sub_le_dist (j : Fin 3) (y z : E3) : |y j - z j| ≤ dist y z := by
  rw [dist_eq_sqrt, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases j
  · change (y 0 - z 0) ^ 2 ≤ _
    nlinarith [sq_nonneg (y 1 - z 1), sq_nonneg (y 2 - z 2)]
  · change (y 1 - z 1) ^ 2 ≤ _
    nlinarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 2 - z 2)]
  · change (y 2 - z 2) ^ 2 ≤ _
    nlinarith [sq_nonneg (y 0 - z 0), sq_nonneg (y 1 - z 1)]

/-- The rotation `rot t` as an isometric equivalence. -/
noncomputable def rotIso (t : ℝ) : E3 ≃ᵢ E3 where
  toFun := rot t
  invFun := rot (-t)
  left_inv x := by rw [rot_rot, neg_add_cancel, rot_zero]
  right_inv x := by rw [rot_rot, add_neg_cancel, rot_zero]
  isometry_toFun := Isometry.of_dist_eq fun x y => dist_rot t x y

@[simp] theorem rotIso_apply (t : ℝ) (x : E3) : rotIso t x = rot t x := rfl

/-- Reflection of coordinates by a sign vector, as an isometric equivalence. -/
def reflectIso (σ : Fin 3 → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) : E3 ≃ᵢ E3 where
  toFun x := !₂[σ 0 * x 0, σ 1 * x 1, σ 2 * x 2]
  invFun x := !₂[σ 0 * x 0, σ 1 * x 1, σ 2 * x 2]
  left_inv x := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change σ 0 * (σ 0 * x 0) = x 0
      rcases hσ 0 with h | h <;> rw [h] <;> ring
    · change σ 1 * (σ 1 * x 1) = x 1
      rcases hσ 1 with h | h <;> rw [h] <;> ring
    · change σ 2 * (σ 2 * x 2) = x 2
      rcases hσ 2 with h | h <;> rw [h] <;> ring
  right_inv x := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change σ 0 * (σ 0 * x 0) = x 0
      rcases hσ 0 with h | h <;> rw [h] <;> ring
    · change σ 1 * (σ 1 * x 1) = x 1
      rcases hσ 1 with h | h <;> rw [h] <;> ring
    · change σ 2 * (σ 2 * x 2) = x 2
      rcases hσ 2 with h | h <;> rw [h] <;> ring
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have hsq : ∀ j, σ j ^ 2 = 1 := fun j => by
      rcases hσ j with h | h <;> rw [h] <;> norm_num
    rw [dist_eq_sqrt, dist_eq_sqrt]
    congr 1
    change (σ 0 * x 0 - σ 0 * y 0) ^ 2 + (σ 1 * x 1 - σ 1 * y 1) ^ 2 +
      (σ 2 * x 2 - σ 2 * y 2) ^ 2 = _
    linear_combination (x 0 - y 0) ^ 2 * hsq 0 + (x 1 - y 1) ^ 2 * hsq 1 +
      (x 2 - y 2) ^ 2 * hsq 2

/-- **Truncated cover.**  A nonempty bounded set of diameter at most `√3` can be moved
by an isometric equivalence into the truncated octahedron: the `ℓ¹`-ball of radius
`3/2` with the three corner caps above height `13/15` removed. -/

theorem exists_truncated_position {K : Set E3} (hb : IsBounded K) (hne : K.Nonempty)
    (hd : diam K ≤ Real.sqrt 3) :
    ∃ e : E3 ≃ᵢ E3, ∀ x ∈ K,
      (|e x 0| + |e x 1| + |e x 2| ≤ 3 / 2) ∧
      e x 0 ≤ 13 / 15 ∧ e x 1 ≤ 13 / 15 ∧ e x 2 ≤ 13 / 15 := by
  have h26 : Real.sqrt 3 ≤ 26 / 15 := by
    rw [show (26 : ℝ) / 15 = Real.sqrt ((26 / 15) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    apply Real.sqrt_le_sqrt
    norm_num
  obtain ⟨t, c, hpos⟩ := exists_oct_position hb hne hd
  -- for each axis, either all points stay below the upper cut, or all stay above the
  -- lower cut (two points in opposite caps would be more than `√3` apart)
  have hlow : ∀ j : Fin 3, ¬(∀ x ∈ K, (rot t x - c) j ≤ 13 / 15) →
      ∀ x ∈ K, -(13 / 15) ≤ (rot t x - c) j := by
    intro j hj x hx
    push Not at hj
    obtain ⟨x₀, hx₀K, hx₀⟩ := hj
    have h1 : |(rot t x₀ - c) j - (rot t x - c) j| ≤ dist (rot t x₀ - c) (rot t x - c) :=
      abs_coord_sub_le_dist j _ _
    have h2 : dist (rot t x₀ - c) (rot t x - c) = dist x₀ x := by
      rw [dist_sub_right]
      exact dist_rot t x₀ x
    have h3 : dist x₀ x ≤ diam K := dist_le_diam_of_mem hb hx₀K hx
    have h4 : dist (rot t x₀ - c) (rot t x - c) ≤ Real.sqrt 3 := by
      rw [h2]
      exact h3.trans hd
    have h5 := (abs_le.mp (h1.trans h4)).2
    linarith
  -- choose the reflection signs axis by axis
  classical
  set σ : Fin 3 → ℝ :=
    fun j => if ∀ x ∈ K, (rot t x - c) j ≤ 13 / 15 then 1 else -1 with hσdef
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j => by
    simp only [hσdef]
    split <;> simp
  have hσbound : ∀ j : Fin 3, ∀ x ∈ K, σ j * (rot t x - c) j ≤ 13 / 15 := by
    intro j x hx
    simp only [hσdef]
    split
    · rename_i h
      have := h x hx
      linarith
    · rename_i h
      have := hlow j h x hx
      linarith
  -- assemble the isometric equivalence
  refine ⟨((rotIso t).trans (IsometryEquiv.addRight (-c))).trans (reflectIso σ hσ),
    fun x hx => ?_⟩
  have hex : ∀ j : Fin 3,
      (((rotIso t).trans (IsometryEquiv.addRight (-c))).trans (reflectIso σ hσ)) x j =
      σ j * (rot t x - c) j := by
    intro j
    have h1 : (((rotIso t).trans (IsometryEquiv.addRight (-c))).trans
        (reflectIso σ hσ)) x = (reflectIso σ hσ) (rot t x - c) := by
      simp only [IsometryEquiv.trans_apply, rotIso_apply, IsometryEquiv.addRight_apply]
      rw [sub_eq_add_neg]
    rw [h1]
    fin_cases j
    · rfl
    · rfl
    · rfl
  have habs : ∀ j : Fin 3, |σ j * (rot t x - c) j| = |(rot t x - c) j| := by
    intro j
    rw [abs_mul]
    rcases hσ j with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hex 0, hex 1, hex 2, habs 0, habs 1, habs 2]
    exact hpos x hx
  · rw [hex 0]
    exact hσbound 0 x hx
  · rw [hex 1]
    exact hσbound 1 x hx
  · rw [hex 2]
    exact hσbound 2 x hx

end Space

end Borsuk
end


section
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Distance certificates for the truncated-octahedron dissection

Machine-generated Positivstellensatz certificates (branch-and-certify: recursive
midpoint case splits with a degree-2 Handelman certificate at every leaf, found by
linear programming) proving that each piece of the dissection of the truncated
octahedron `{‖x‖₁ ≤ 3 / 2, xⱼ ≤ 13 / 15}` — the cap `A` (`x₀+x₁+x₂ ≥ 5 / 12`, all
`xⱼ ≥ -7 / 24`) and, for each sector, the two convex cells `C1` (`x₀` minimal, sum
`≤ 5 / 12`) and `C2` (`x₀` minimal, `x₀ ≤ -7 / 24`) — has squared diameter at most
`149 / 50 < 3`.  The exact maxima are `21121 / 7200` for `A` and `7057 / 2400` for the
sectors, so the bound has margin.  The hypotheses take the eight sign patterns of the
`ℓ¹` bound and the remaining facets in explicit `0 ≤ ⋯` form.

Generated by `certgen.py`; see `docs/dimension-3-4-program.md`.
-/

namespace Borsuk

-- the certificate lemmas share a uniform machine-generated hypothesis interface, in
-- which individual facet hypotheses may go unused by a particular certificate
set_option linter.unusedVariables false

namespace Space.Cert

set_option maxHeartbeats 1600000 in
-- the branch-and-certify case tree is large

theorem certAA (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx0 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 + x2)) (hx1 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 - x2))
    (hx2 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 + x2)) (hx3 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 - x2))
    (hx4 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 + x2)) (hx5 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 - x2))
    (hx6 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 + x2)) (hx7 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 - x2))
    (hx8 : (0 : ℝ) ≤ 13 / 15 - x0) (hx9 : (0 : ℝ) ≤ 13 / 15 - x1)
    (hx10 : (0 : ℝ) ≤ 13 / 15 - x2) (hx11 : (0 : ℝ) ≤ x0 + x1 + x2 - 5 / 12)
    (hx12 : (0 : ℝ) ≤ x0 + 7 / 24) (hx13 : (0 : ℝ) ≤ x1 + 7 / 24)
    (hx14 : (0 : ℝ) ≤ x2 + 7 / 24) (hy0 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 + y2))
    (hy1 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 - y2)) (hy2 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 + y2))
    (hy3 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 - y2)) (hy4 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 + y2))
    (hy5 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 - y2)) (hy6 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 + y2))
    (hy7 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 - y2)) (hy8 : (0 : ℝ) ≤ 13 / 15 - y0)
    (hy9 : (0 : ℝ) ≤ 13 / 15 - y1) (hy10 : (0 : ℝ) ≤ 13 / 15 - y2)
    (hy11 : (0 : ℝ) ≤ y0 + y1 + y2 - 5 / 12) (hy12 : (0 : ℝ) ≤ y0 + 7 / 24)
    (hy13 : (0 : ℝ) ≤ y1 + 7 / 24) (hy14 : (0 : ℝ) ≤ y2 + 7 / 24)
    :
    (x0 - y0) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ 149 / 50 := by
  rcases le_total y1 (1 / 2 : ℝ) with hbr0 | hbr0
  · have hbr0n : (0 : ℝ) ≤ 1 / 2 - y1 := by linarith
    rcases le_total y2 (1 / 2 : ℝ) with hbr1 | hbr1
    · have hbr1n : (0 : ℝ) ≤ 1 / 2 - y2 := by linarith
      rcases le_total x2 (1 / 2 : ℝ) with hbr2 | hbr2
      · have hbr2n : (0 : ℝ) ≤ 1 / 2 - x2 := by linarith
        rcases le_total x0 (1 / 2 : ℝ) with hbr3 | hbr3
        · have hbr3n : (0 : ℝ) ≤ 1 / 2 - x0 := by linarith
          rcases le_total y2 (0 : ℝ) with hbr4 | hbr4
          · have hbr4n : (0 : ℝ) ≤ 0 - y2 := by linarith
            linarith [mul_nonneg hx0 hx12, mul_nonneg hx4 hx11, mul_nonneg hx4 hbr0n,
              mul_nonneg hx4 hbr3n, mul_nonneg hx4 hbr4n, mul_nonneg hx9 hy14,
              mul_nonneg hx9 hbr0n, mul_nonneg hx9 hbr2n, mul_nonneg hx11 hy8,
              mul_nonneg hx11 hy11, mul_nonneg hx12 hy11, mul_nonneg hx12 hbr3n,
              mul_nonneg hy0 hy11, mul_nonneg hy2 hy11, mul_nonneg hy8 hy11, mul_nonneg hy8 hbr0n,
              mul_nonneg hy8 hbr3n, mul_nonneg hy8 hbr4n, mul_nonneg hy11 hbr4n,
              mul_nonneg hy13 hy14, mul_nonneg hy13 hbr0n, mul_nonneg hy13 hbr2n,
              mul_nonneg hy13 hbr3n, mul_nonneg hbr2n hbr4n]
          · have hbr4n : (0 : ℝ) ≤ y2 - (0) := by linarith
            rcases le_total y1 (0 : ℝ) with hbr5 | hbr5
            · have hbr5n : (0 : ℝ) ≤ 0 - y1 := by linarith
              linarith [mul_nonneg hx1 hy8, mul_nonneg hx4 hx11, mul_nonneg hx4 hx14,
                mul_nonneg hx9 hx13, mul_nonneg hx9 hy11, mul_nonneg hx9 hbr2n,
                mul_nonneg hx9 hbr5n, mul_nonneg hx11 hy11, mul_nonneg hx11 hy13,
                mul_nonneg hx11 hbr2n, mul_nonneg hx11 hbr4n, mul_nonneg hx12 hx14,
                mul_nonneg hx12 hy11, mul_nonneg hx12 hbr1n, mul_nonneg hx12 hbr3n,
                mul_nonneg hx14 hy8, mul_nonneg hx14 hy13, mul_nonneg hy2 hy11,
                mul_nonneg hy2 hbr2n, mul_nonneg hy8 hbr1n, mul_nonneg hy8 hbr3n,
                mul_nonneg hy13 hbr3n, mul_nonneg hy13 hbr5n]
            · have hbr5n : (0 : ℝ) ≤ y1 - (0) := by linarith
              linarith [mul_nonneg hx9 hx13, mul_nonneg hx9 hy11, mul_nonneg hx9 hbr0n,
                mul_nonneg hx9 hbr2n, mul_nonneg hx9 hbr4n, mul_nonneg hx11 hy11,
                mul_nonneg hx11 hbr0n, mul_nonneg hx11 hbr2n, mul_nonneg hx11 hbr4n,
                mul_nonneg hx12 hx14, mul_nonneg hx12 hy12, mul_nonneg hx12 hbr1n,
                mul_nonneg hx12 hbr3n, mul_nonneg hx13 hbr5n, mul_nonneg hx14 hy8,
                mul_nonneg hx14 hbr2n, mul_nonneg hy8 hy12, mul_nonneg hy8 hbr3n,
                mul_nonneg hbr0n hbr5n, mul_nonneg hbr1n hbr2n, mul_nonneg hbr1n hbr4n,
                mul_nonneg hbr2n hbr5n, mul_nonneg hbr3n hbr5n]
        · have hbr3n : (0 : ℝ) ≤ x0 - (1 / 2) := by linarith
          linarith [mul_nonneg hx0 hx8, mul_nonneg hx0 hx11, mul_nonneg hx0 hy12,
            mul_nonneg hx0 hbr0n, mul_nonneg hx1 hx13, mul_nonneg hx1 hy14, mul_nonneg hx1 hbr0n,
            mul_nonneg hx8 hx9, mul_nonneg hx8 hy11, mul_nonneg hx8 hy13, mul_nonneg hx8 hbr3n,
            mul_nonneg hx9 hbr0n, mul_nonneg hx11 hy11, mul_nonneg hx13 hy13,
            mul_nonneg hx13 hbr1n, mul_nonneg hx14 hy11, mul_nonneg hx14 hy14,
            mul_nonneg hx14 hbr2n, mul_nonneg hy8 hy12, mul_nonneg hy12 hbr2n,
            mul_nonneg hy12 hbr3n, mul_nonneg hy13 hbr0n, mul_nonneg hy14 hbr1n,
            mul_nonneg hbr1n hbr2n]
      · have hbr2n : (0 : ℝ) ≤ x2 - (1 / 2) := by linarith
        rcases le_total y0 (1 / 2 : ℝ) with hbr6 | hbr6
        · have hbr6n : (0 : ℝ) ≤ 1 / 2 - y0 := by linarith
          linarith [mul_nonneg hx0 hx10, mul_nonneg hx0 hx11, mul_nonneg hx0 hy14,
            mul_nonneg hx2 hx12, mul_nonneg hx2 hbr6n, mul_nonneg hx4 hx13, mul_nonneg hx4 hbr0n,
            mul_nonneg hx8 hx12, mul_nonneg hx8 hbr6n, mul_nonneg hx9 hx13, mul_nonneg hx9 hbr0n,
            mul_nonneg hx10 hy11, mul_nonneg hx10 hbr1n, mul_nonneg hx10 hbr2n,
            mul_nonneg hx11 hy11, mul_nonneg hx12 hy12, mul_nonneg hx13 hy13,
            mul_nonneg hy12 hbr6n, mul_nonneg hy13 hbr0n, mul_nonneg hy14 hbr1n,
            mul_nonneg hy14 hbr2n]
        · have hbr6n : (0 : ℝ) ≤ y0 - (1 / 2) := by linarith
          rcases le_total y2 (0 : ℝ) with hbr7 | hbr7
          · have hbr7n : (0 : ℝ) ≤ 0 - y2 := by linarith
            rcases le_total y1 (0 : ℝ) with hbr8 | hbr8
            · have hbr8n : (0 : ℝ) ≤ 0 - y1 := by linarith
              linarith [mul_nonneg hx0 hx12, mul_nonneg hx0 hy14, mul_nonneg hx1 hx12,
                mul_nonneg hx4 hx13, mul_nonneg hx4 hy12, mul_nonneg hx4 hbr8n, mul_nonneg hx8 hy8,
                mul_nonneg hx9 hx10, mul_nonneg hx9 hy14, mul_nonneg hx10 hy13,
                mul_nonneg hx10 hbr2n, mul_nonneg hx10 hbr7n, mul_nonneg hx11 hy11,
                mul_nonneg hx12 hbr2n, mul_nonneg hx12 hbr6n, mul_nonneg hx12 hbr7n,
                mul_nonneg hx13 hy8, mul_nonneg hx14 hy8, mul_nonneg hy4 hy11, mul_nonneg hy8 hy12,
                mul_nonneg hy8 hbr8n, mul_nonneg hy11 hbr8n, mul_nonneg hy13 hy14,
                mul_nonneg hy14 hbr2n, mul_nonneg hy14 hbr7n]
            · have hbr8n : (0 : ℝ) ≤ y1 - (0) := by linarith
              rcases le_total x1 (1 / 2 : ℝ) with hbr9 | hbr9
              · have hbr9n : (0 : ℝ) ≤ 1 / 2 - x1 := by linarith
                linarith [mul_nonneg hx1 hx10, mul_nonneg hx2 hx12, mul_nonneg hx2 hy8,
                  mul_nonneg hx8 hx10, mul_nonneg hx8 hy8, mul_nonneg hx10 hbr2n,
                  mul_nonneg hx10 hbr6n, mul_nonneg hx10 hbr8n, mul_nonneg hx10 hbr9n,
                  mul_nonneg hx11 hbr8n, mul_nonneg hx11 hbr9n, mul_nonneg hx12 hbr0n,
                  mul_nonneg hx12 hbr6n, mul_nonneg hx13 hy8, mul_nonneg hx13 hy14,
                  mul_nonneg hy1 hbr8n, mul_nonneg hy1 hbr9n, mul_nonneg hy8 hbr0n,
                  mul_nonneg hy8 hbr6n, mul_nonneg hy14 hbr0n, mul_nonneg hy14 hbr2n,
                  mul_nonneg hy14 hbr7n]
              · have hbr9n : (0 : ℝ) ≤ x1 - (1 / 2) := by linarith
                linarith [mul_nonneg hx0 hy8, mul_nonneg hx0 hbr9n, mul_nonneg hx4 hx8,
                  mul_nonneg hx4 hy12, mul_nonneg hx4 hbr2n, mul_nonneg hx4 hbr6n,
                  mul_nonneg hx8 hy8, mul_nonneg hx10 hx12, mul_nonneg hx13 hbr8n,
                  mul_nonneg hx14 hy14, mul_nonneg hy8 hy12, mul_nonneg hy14 hbr1n,
                  mul_nonneg hy14 hbr2n, mul_nonneg hbr0n hbr8n, mul_nonneg hbr2n hbr9n,
                  mul_nonneg hbr8n hbr9n]
          · have hbr7n : (0 : ℝ) ≤ y2 - (0) := by linarith
            linarith [mul_nonneg hx0 hx12, mul_nonneg hx0 hy8, mul_nonneg hx4 hx13,
              mul_nonneg hx4 hbr0n, mul_nonneg hx4 hbr6n, mul_nonneg hx8 hy8, mul_nonneg hx8 hbr7n,
              mul_nonneg hx9 hx10, mul_nonneg hx9 hbr0n, mul_nonneg hx10 hy13,
              mul_nonneg hx10 hbr2n, mul_nonneg hx11 hy13, mul_nonneg hx11 hbr2n,
              mul_nonneg hx12 hy11, mul_nonneg hx12 hbr2n, mul_nonneg hx13 hy13,
              mul_nonneg hx14 hbr7n, mul_nonneg hy8 hbr6n, mul_nonneg hy13 hbr0n,
              mul_nonneg hbr1n hbr7n, mul_nonneg hbr2n hbr7n]
    · have hbr1n : (0 : ℝ) ≤ y2 - (1 / 2) := by linarith
      rcases le_total x1 (1 / 2 : ℝ) with hbr10 | hbr10
      · have hbr10n : (0 : ℝ) ≤ 1 / 2 - x1 := by linarith
        rcases le_total x0 (1 / 2 : ℝ) with hbr11 | hbr11
        · have hbr11n : (0 : ℝ) ≤ 1 / 2 - x0 := by linarith
          linarith [mul_nonneg hx10 hx14, mul_nonneg hx11 hy10, mul_nonneg hx11 hy11,
            mul_nonneg hx11 hy13, mul_nonneg hx12 hy10, mul_nonneg hx12 hy12,
            mul_nonneg hx12 hbr11n, mul_nonneg hx13 hy2, mul_nonneg hx13 hy13,
            mul_nonneg hx13 hbr10n, mul_nonneg hx14 hy0, mul_nonneg hx14 hbr0n,
            mul_nonneg hx14 hbr1n, mul_nonneg hy0 hy10, mul_nonneg hy0 hy11, mul_nonneg hy0 hbr11n,
            mul_nonneg hy2 hy12, mul_nonneg hy2 hbr11n, mul_nonneg hy8 hy10, mul_nonneg hy8 hbr11n,
            mul_nonneg hy10 hbr1n, mul_nonneg hy12 hbr10n, mul_nonneg hy13 hbr0n,
            mul_nonneg hbr0n hbr10n]
        · have hbr11n : (0 : ℝ) ≤ x0 - (1 / 2) := by linarith
          rcases le_total y1 (0 : ℝ) with hbr12 | hbr12
          · have hbr12n : (0 : ℝ) ≤ 0 - y1 := by linarith
            linarith [mul_nonneg hx0 hx14, mul_nonneg hx1 hx13, mul_nonneg hx1 hbr1n,
              mul_nonneg hx1 hbr12n, mul_nonneg hx4 hx8, mul_nonneg hx8 hy2, mul_nonneg hx8 hbr10n,
              mul_nonneg hx8 hbr11n, mul_nonneg hx10 hy10, mul_nonneg hx13 hy10,
              mul_nonneg hx13 hy11, mul_nonneg hx14 hy13, mul_nonneg hx14 hbr1n,
              mul_nonneg hx14 hbr11n, mul_nonneg hy1 hy10, mul_nonneg hy2 hy12,
              mul_nonneg hy8 hy11, mul_nonneg hy10 hbr1n, mul_nonneg hy10 hbr11n,
              mul_nonneg hy11 hbr1n, mul_nonneg hy11 hbr12n, mul_nonneg hy12 hy13,
              mul_nonneg hy12 hbr10n, mul_nonneg hy12 hbr11n]
          · have hbr12n : (0 : ℝ) ≤ y1 - (0) := by linarith
            linarith [mul_nonneg hx0 hx8, mul_nonneg hx1 hbr0n, mul_nonneg hx2 hx14,
              mul_nonneg hx2 hy10, mul_nonneg hx8 hy8, mul_nonneg hx8 hbr1n, mul_nonneg hx8 hbr11n,
              mul_nonneg hx8 hbr12n, mul_nonneg hx11 hbr10n, mul_nonneg hx11 hbr12n,
              mul_nonneg hx13 hy12, mul_nonneg hx13 hbr12n, mul_nonneg hx14 hbr0n,
              mul_nonneg hx14 hbr1n, mul_nonneg hy0 hy10, mul_nonneg hy0 hy12,
              mul_nonneg hy4 hbr10n, mul_nonneg hy4 hbr11n, mul_nonneg hy4 hbr12n,
              mul_nonneg hy10 hbr0n, mul_nonneg hy10 hbr1n, mul_nonneg hy12 hbr1n,
              mul_nonneg hy12 hbr11n]
      · have hbr10n : (0 : ℝ) ≤ x1 - (1 / 2) := by linarith
        rcases le_total x0 (1 / 2 : ℝ) with hbr13 | hbr13
        · have hbr13n : (0 : ℝ) ≤ 1 / 2 - x0 := by linarith
          rcases le_total y1 (0 : ℝ) with hbr14 | hbr14
          · have hbr14n : (0 : ℝ) ≤ 0 - y1 := by linarith
            rcases le_total x0 (0 : ℝ) with hbr15 | hbr15
            · have hbr15n : (0 : ℝ) ≤ 0 - x0 := by linarith
              linarith [mul_nonneg hx4 hx14, mul_nonneg hx4 hy13, mul_nonneg hx9 hx13,
                mul_nonneg hx9 hy5, mul_nonneg hx9 hy14, mul_nonneg hx9 hbr14n,
                mul_nonneg hx10 hx11, mul_nonneg hx11 hy11, mul_nonneg hx11 hbr1n,
                mul_nonneg hx11 hbr10n, mul_nonneg hx11 hbr15n, mul_nonneg hx12 hx14,
                mul_nonneg hx12 hy10, mul_nonneg hx12 hy13, mul_nonneg hx14 hy8,
                mul_nonneg hx14 hbr1n, mul_nonneg hy0 hy13, mul_nonneg hy1 hy13,
                mul_nonneg hy2 hy11, mul_nonneg hy2 hy12, mul_nonneg hy2 hy14,
                mul_nonneg hy2 hbr15n, mul_nonneg hy8 hy10, mul_nonneg hy10 hy14,
                mul_nonneg hy10 hbr1n, mul_nonneg hy13 hbr14n]
            · have hbr15n : (0 : ℝ) ≤ x0 - (0) := by linarith
              linarith [mul_nonneg hx0 hx14, mul_nonneg hx1 hy1, mul_nonneg hx1 hy8,
                mul_nonneg hx1 hbr15n, mul_nonneg hx2 hy13, mul_nonneg hx4 hy10,
                mul_nonneg hx9 hx13, mul_nonneg hx9 hy12, mul_nonneg hx9 hbr10n,
                mul_nonneg hx9 hbr13n, mul_nonneg hx9 hbr14n, mul_nonneg hx10 hx14,
                mul_nonneg hx10 hy10, mul_nonneg hx14 hy11, mul_nonneg hx14 hbr1n,
                mul_nonneg hx14 hbr10n, mul_nonneg hx14 hbr13n, mul_nonneg hx14 hbr14n,
                mul_nonneg hy2 hy11, mul_nonneg hy8 hy10, mul_nonneg hy10 hbr15n,
                mul_nonneg hy11 hbr15n, mul_nonneg hy13 hbr13n, mul_nonneg hy13 hbr14n]
          · have hbr14n : (0 : ℝ) ≤ y1 - (0) := by linarith
            linarith [mul_nonneg hx0 hx9, mul_nonneg hx0 hx11, mul_nonneg hx1 hx12,
              mul_nonneg hx1 hy8, mul_nonneg hx4 hx14, mul_nonneg hx9 hy12, mul_nonneg hx9 hbr10n,
              mul_nonneg hx11 hy12, mul_nonneg hx11 hbr13n, mul_nonneg hx12 hy10,
              mul_nonneg hx12 hy12, mul_nonneg hx13 hbr14n, mul_nonneg hx14 hy8,
              mul_nonneg hx14 hbr1n, mul_nonneg hy0 hy11, mul_nonneg hy0 hbr13n,
              mul_nonneg hy2 hy12, mul_nonneg hy2 hbr13n, mul_nonneg hy8 hy10,
              mul_nonneg hy10 hbr1n, mul_nonneg hy12 hbr14n, mul_nonneg hbr0n hbr14n,
              mul_nonneg hbr1n hbr14n, mul_nonneg hbr10n hbr14n]
        · have hbr13n : (0 : ℝ) ≤ x0 - (1 / 2) := by linarith
          linarith [mul_nonneg hx0 hx14, mul_nonneg hx0 hy10, mul_nonneg hx1 hx6,
            mul_nonneg hx1 hx10, mul_nonneg hx1 hy14, mul_nonneg hx1 hbr10n, mul_nonneg hx1 hbr13n,
            mul_nonneg hx8 hbr13n, mul_nonneg hx9 hbr10n, mul_nonneg hy0 hy10, mul_nonneg hy0 hy11,
            mul_nonneg hy1 hy10, mul_nonneg hy10 hbr1n, mul_nonneg hy11 hbr1n,
            mul_nonneg hy12 hy13, mul_nonneg hy12 hbr13n, mul_nonneg hy13 hbr10n,
            mul_nonneg hbr10n hbr13n]
  · have hbr0n : (0 : ℝ) ≤ y1 - (1 / 2) := by linarith
    rcases le_total x2 (1 / 2 : ℝ) with hbr16 | hbr16
    · have hbr16n : (0 : ℝ) ≤ 1 / 2 - x2 := by linarith
      rcases le_total y0 (1 / 2 : ℝ) with hbr17 | hbr17
      · have hbr17n : (0 : ℝ) ≤ 1 / 2 - y0 := by linarith
        rcases le_total x0 (1 / 2 : ℝ) with hbr18 | hbr18
        · have hbr18n : (0 : ℝ) ≤ 1 / 2 - x0 := by linarith
          linarith [mul_nonneg hx9 hx13, mul_nonneg hx11 hy9, mul_nonneg hx11 hy11,
            mul_nonneg hx11 hy12, mul_nonneg hx12 hy4, mul_nonneg hx12 hy12,
            mul_nonneg hx12 hbr18n, mul_nonneg hx13 hy0, mul_nonneg hx13 hbr0n,
            mul_nonneg hx13 hbr17n, mul_nonneg hx14 hy9, mul_nonneg hx14 hy14,
            mul_nonneg hx14 hbr16n, mul_nonneg hy0 hy9, mul_nonneg hy0 hy11, mul_nonneg hy0 hbr16n,
            mul_nonneg hy4 hy14, mul_nonneg hy4 hbr16n, mul_nonneg hy9 hy10, mul_nonneg hy9 hbr0n,
            mul_nonneg hy10 hbr16n, mul_nonneg hy12 hbr17n, mul_nonneg hy14 hbr18n,
            mul_nonneg hbr17n hbr18n]
        · have hbr18n : (0 : ℝ) ≤ x0 - (1 / 2) := by linarith
          rcases le_total y0 (0 : ℝ) with hbr19 | hbr19
          · have hbr19n : (0 : ℝ) ≤ 0 - y0 := by linarith
            rcases le_total x2 (0 : ℝ) with hbr20 | hbr20
            · have hbr20n : (0 : ℝ) ≤ 0 - x2 := by linarith
              linarith [mul_nonneg hx1 hx13, mul_nonneg hx5 hy12, mul_nonneg hx6 hy4,
                mul_nonneg hx8 hx12, mul_nonneg hx8 hy3, mul_nonneg hx8 hy8, mul_nonneg hx8 hbr19n,
                mul_nonneg hx9 hx11, mul_nonneg hx11 hy11, mul_nonneg hx11 hy12,
                mul_nonneg hx11 hbr18n, mul_nonneg hx11 hbr20n, mul_nonneg hx13 hx14,
                mul_nonneg hx13 hy10, mul_nonneg hx13 hbr0n, mul_nonneg hx14 hy9,
                mul_nonneg hx14 hy12, mul_nonneg hy4 hy11, mul_nonneg hy4 hbr20n,
                mul_nonneg hy9 hy10, mul_nonneg hy12 hbr19n]
            · have hbr20n : (0 : ℝ) ≤ x2 - (0) := by linarith
              linarith [mul_nonneg hx0 hx13, mul_nonneg hx2 hy2, mul_nonneg hx2 hy10,
                mul_nonneg hx2 hbr20n, mul_nonneg hx4 hy12, mul_nonneg hx8 hx12,
                mul_nonneg hx8 hy9, mul_nonneg hx8 hy14, mul_nonneg hx8 hbr16n,
                mul_nonneg hx8 hbr18n, mul_nonneg hx8 hbr19n, mul_nonneg hx9 hy9,
                mul_nonneg hx13 hy11, mul_nonneg hx13 hy14, mul_nonneg hx13 hbr0n,
                mul_nonneg hx13 hbr18n, mul_nonneg hx13 hbr19n, mul_nonneg hy4 hy11,
                mul_nonneg hy9 hy10, mul_nonneg hy9 hbr20n, mul_nonneg hy11 hbr20n,
                mul_nonneg hy12 hbr16n, mul_nonneg hy12 hbr19n]
          · have hbr19n : (0 : ℝ) ≤ y0 - (0) := by linarith
            linarith [mul_nonneg hx0 hx8, mul_nonneg hx0 hx11, mul_nonneg hx1 hx13,
              mul_nonneg hx2 hx14, mul_nonneg hx2 hy10, mul_nonneg hx8 hy14, mul_nonneg hx8 hbr18n,
              mul_nonneg hx11 hy14, mul_nonneg hx11 hbr16n, mul_nonneg hx13 hy10,
              mul_nonneg hx13 hbr0n, mul_nonneg hx14 hy9, mul_nonneg hx14 hy14,
              mul_nonneg hy0 hy11, mul_nonneg hy0 hbr16n, mul_nonneg hy2 hbr19n,
              mul_nonneg hy4 hy11, mul_nonneg hy4 hy14, mul_nonneg hy4 hbr16n, mul_nonneg hy9 hy10,
              mul_nonneg hy9 hbr0n, mul_nonneg hbr0n hbr19n, mul_nonneg hbr17n hbr19n,
              mul_nonneg hbr18n hbr19n]
      · have hbr17n : (0 : ℝ) ≤ y0 - (1 / 2) := by linarith
        linarith [mul_nonneg hx0 hx11, mul_nonneg hx0 hy0, mul_nonneg hx0 hbr16n,
          mul_nonneg hx1 hx11, mul_nonneg hx1 hy1, mul_nonneg hx1 hbr16n, mul_nonneg hx8 hx12,
          mul_nonneg hx9 hx13, mul_nonneg hx12 hx13, mul_nonneg hx12 hy9, mul_nonneg hx12 hbr17n,
          mul_nonneg hx13 hy8, mul_nonneg hx13 hbr0n, mul_nonneg hx14 hy1, mul_nonneg hy0 hy1,
          mul_nonneg hy0 hy14, mul_nonneg hy0 hbr16n, mul_nonneg hy1 hbr0n, mul_nonneg hy1 hbr17n,
          mul_nonneg hy8 hy9, mul_nonneg hy8 hbr17n, mul_nonneg hy9 hbr0n]
    · have hbr16n : (0 : ℝ) ≤ x2 - (1 / 2) := by linarith
      rcases le_total y0 (1 / 2 : ℝ) with hbr21 | hbr21
      · have hbr21n : (0 : ℝ) ≤ 1 / 2 - y0 := by linarith
        rcases le_total x0 (1 / 2 : ℝ) with hbr22 | hbr22
        · have hbr22n : (0 : ℝ) ≤ 1 / 2 - x0 := by linarith
          rcases le_total y0 (0 : ℝ) with hbr23 | hbr23
          · have hbr23n : (0 : ℝ) ≤ 0 - y0 := by linarith
            linarith [mul_nonneg hx0 hx13, mul_nonneg hx2 hx12, mul_nonneg hx2 hbr0n,
              mul_nonneg hx2 hbr23n, mul_nonneg hx9 hy9, mul_nonneg hx10 hy4, mul_nonneg hx10 hy10,
              mul_nonneg hx10 hy12, mul_nonneg hx10 hbr16n, mul_nonneg hx10 hbr22n,
              mul_nonneg hx12 hy9, mul_nonneg hx12 hy11, mul_nonneg hx13 hy12,
              mul_nonneg hx13 hbr0n, mul_nonneg hx13 hbr16n, mul_nonneg hy2 hy9,
              mul_nonneg hy4 hy14, mul_nonneg hy9 hbr0n, mul_nonneg hy10 hy11,
              mul_nonneg hy11 hbr0n, mul_nonneg hy11 hbr23n, mul_nonneg hy12 hy14,
              mul_nonneg hy14 hbr16n, mul_nonneg hy14 hbr22n]
          · have hbr23n : (0 : ℝ) ≤ y0 - (0) := by linarith
            linarith [mul_nonneg hx0 hx10, mul_nonneg hx2 hbr21n, mul_nonneg hx4 hx13,
              mul_nonneg hx4 hy9, mul_nonneg hx10 hy10, mul_nonneg hx10 hbr0n,
              mul_nonneg hx10 hbr16n, mul_nonneg hx10 hbr23n, mul_nonneg hx11 hbr22n,
              mul_nonneg hx11 hbr23n, mul_nonneg hx12 hy14, mul_nonneg hx12 hbr23n,
              mul_nonneg hx13 hbr0n, mul_nonneg hx13 hbr21n, mul_nonneg hy0 hy9,
              mul_nonneg hy0 hy14, mul_nonneg hy1 hbr16n, mul_nonneg hy1 hbr22n,
              mul_nonneg hy1 hbr23n, mul_nonneg hy9 hbr0n, mul_nonneg hy9 hbr21n,
              mul_nonneg hy14 hbr0n, mul_nonneg hy14 hbr16n]
        · have hbr22n : (0 : ℝ) ≤ x0 - (1 / 2) := by linarith
          linarith [mul_nonneg hx0 hx13, mul_nonneg hx0 hy9, mul_nonneg hx2 hx5,
            mul_nonneg hx2 hx9, mul_nonneg hx2 hy13, mul_nonneg hx2 hbr0n, mul_nonneg hx8 hbr22n,
            mul_nonneg hx10 hbr16n, mul_nonneg hy0 hy11, mul_nonneg hy2 hy9, mul_nonneg hy9 hy10,
            mul_nonneg hy9 hbr0n, mul_nonneg hy9 hbr21n, mul_nonneg hy11 hbr0n,
            mul_nonneg hy12 hy14, mul_nonneg hy12 hbr22n, mul_nonneg hy14 hbr16n,
            mul_nonneg hbr16n hbr22n]
      · have hbr21n : (0 : ℝ) ≤ y0 - (1 / 2) := by linarith
        linarith [mul_nonneg hx0 hx10, mul_nonneg hx0 hx11, mul_nonneg hx1 hx10,
          mul_nonneg hx10 hy0, mul_nonneg hx10 hbr16n, mul_nonneg hx11 hbr16n,
          mul_nonneg hx12 hx13, mul_nonneg hx12 hbr21n, mul_nonneg hx13 hbr0n, mul_nonneg hx14 hy1,
          mul_nonneg hy0 hy14, mul_nonneg hy1 hy6, mul_nonneg hy1 hy10, mul_nonneg hy1 hbr16n,
          mul_nonneg hy8 hbr21n, mul_nonneg hy9 hbr0n, mul_nonneg hbr0n hbr21n]

set_option maxHeartbeats 1600000 in
-- the branch-and-certify case tree is large

theorem certC11 (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx0 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 + x2)) (hx1 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 - x2))
    (hx2 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 + x2)) (hx3 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 - x2))
    (hx4 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 + x2)) (hx5 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 - x2))
    (hx6 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 + x2)) (hx7 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 - x2))
    (hx8 : (0 : ℝ) ≤ 13 / 15 - x0) (hx9 : (0 : ℝ) ≤ 13 / 15 - x1)
    (hx10 : (0 : ℝ) ≤ 13 / 15 - x2) (hx11 : (0 : ℝ) ≤ 5 / 12 - (x0 + x1 + x2))
    (hx12 : (0 : ℝ) ≤ x1 - x0) (hx13 : (0 : ℝ) ≤ x2 - x0)
    (hy0 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 + y2)) (hy1 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 - y2))
    (hy2 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 + y2)) (hy3 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 - y2))
    (hy4 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 + y2)) (hy5 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 - y2))
    (hy6 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 + y2)) (hy7 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 - y2))
    (hy8 : (0 : ℝ) ≤ 13 / 15 - y0) (hy9 : (0 : ℝ) ≤ 13 / 15 - y1)
    (hy10 : (0 : ℝ) ≤ 13 / 15 - y2) (hy11 : (0 : ℝ) ≤ 5 / 12 - (y0 + y1 + y2))
    (hy12 : (0 : ℝ) ≤ y1 - y0) (hy13 : (0 : ℝ) ≤ y2 - y0)
    :
    (x0 - y0) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ 149 / 50 := by
  rcases le_total y2 (0 : ℝ) with hbr0 | hbr0
  · have hbr0n : (0 : ℝ) ≤ 0 - y2 := by linarith
    rcases le_total x2 (0 : ℝ) with hbr1 | hbr1
    · have hbr1n : (0 : ℝ) ≤ 0 - x2 := by linarith
      rcases le_total y1 (0 : ℝ) with hbr2 | hbr2
      · have hbr2n : (0 : ℝ) ≤ 0 - y1 := by linarith
        linarith [mul_nonneg hx4 hx13, mul_nonneg hx4 hbr0n, mul_nonneg hx5 hx11,
          mul_nonneg hx5 hx13, mul_nonneg hx5 hy7, mul_nonneg hx5 hbr1n, mul_nonneg hx6 hx9,
          mul_nonneg hx6 hx13, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr0n, mul_nonneg hx7 hx9,
          mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx9 hx12, mul_nonneg hx9 hbr2n,
          mul_nonneg hx12 hy12, mul_nonneg hx13 hy12, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13,
          mul_nonneg hy6 hbr1n, mul_nonneg hy7 hbr0n, mul_nonneg hy7 hbr2n, mul_nonneg hy12 hbr1n]
      · have hbr2n : (0 : ℝ) ≤ y1 - (0) := by linarith
        rcases le_total y0 (-1 : ℝ) with hbr3 | hbr3
        · have hbr3n : (0 : ℝ) ≤ -1 - y0 := by linarith
          linarith [mul_nonneg hx4 hx13, mul_nonneg hx4 hy4, mul_nonneg hx4 hbr0n,
            mul_nonneg hx5 hx13, mul_nonneg hx5 hy5, mul_nonneg hx5 hbr1n, mul_nonneg hx6 hx11,
            mul_nonneg hx6 hx13, mul_nonneg hx6 hbr0n, mul_nonneg hx6 hbr2n, mul_nonneg hx7 hx11,
            mul_nonneg hx7 hy7, mul_nonneg hx7 hbr2n, mul_nonneg hx9 hx12, mul_nonneg hx9 hbr1n,
            mul_nonneg hx11 hx12, mul_nonneg hx11 hbr3n, mul_nonneg hx12 hbr2n,
            mul_nonneg hx13 hbr3n, mul_nonneg hy4 hy13, mul_nonneg hy4 hbr1n, mul_nonneg hy5 hy12,
            mul_nonneg hy5 hbr2n, mul_nonneg hy7 hbr0n, mul_nonneg hbr2n hbr3n]
        · have hbr3n : (0 : ℝ) ≤ y0 - (-1) := by linarith
          linarith [mul_nonneg hx5 hx12, mul_nonneg hx5 hy9, mul_nonneg hx6 hx11,
            mul_nonneg hx6 hbr2n, mul_nonneg hx6 hbr3n, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7,
            mul_nonneg hx7 hbr2n, mul_nonneg hx7 hbr3n, mul_nonneg hx9 hy9, mul_nonneg hx12 hy12,
            mul_nonneg hx12 hy13, mul_nonneg hx12 hbr0n, mul_nonneg hx13 hy11,
            mul_nonneg hx13 hy13, mul_nonneg hx13 hbr1n, mul_nonneg hy4 hy13, mul_nonneg hy5 hy11,
            mul_nonneg hy9 hbr0n, mul_nonneg hy9 hbr2n, mul_nonneg hy11 hbr1n,
            mul_nonneg hy11 hbr3n, mul_nonneg hy13 hbr0n, mul_nonneg hy13 hbr3n,
            mul_nonneg hbr0n hbr1n]
    · have hbr1n : (0 : ℝ) ≤ x2 - (0) := by linarith
      rcases le_total y1 (0 : ℝ) with hbr4 | hbr4
      · have hbr4n : (0 : ℝ) ≤ 0 - y1 := by linarith
        rcases le_total x1 (0 : ℝ) with hbr5 | hbr5
        · have hbr5n : (0 : ℝ) ≤ 0 - x1 := by linarith
          linarith [mul_nonneg hx1 hbr4n, mul_nonneg hx4 hx12, mul_nonneg hx4 hy5,
            mul_nonneg hx5 hx10, mul_nonneg hx5 hx12, mul_nonneg hx5 hbr4n, mul_nonneg hx6 hx11,
            mul_nonneg hx6 hy7, mul_nonneg hx7 hy7, mul_nonneg hx10 hy6, mul_nonneg hx10 hbr0n,
            mul_nonneg hx10 hbr1n, mul_nonneg hx11 hy1, mul_nonneg hx11 hy11, mul_nonneg hx11 hy13,
            mul_nonneg hx12 hy12, mul_nonneg hx12 hy13, mul_nonneg hx13 hy13, mul_nonneg hy5 hy12,
            mul_nonneg hy5 hbr5n, mul_nonneg hy6 hy13, mul_nonneg hy7 hy11, mul_nonneg hy7 hbr4n,
            mul_nonneg hy13 hbr0n]
        · have hbr5n : (0 : ℝ) ≤ x1 - (0) := by linarith
          linarith [mul_nonneg hx4 hx11, mul_nonneg hx4 hx12, mul_nonneg hx4 hx13,
            mul_nonneg hx4 hy4, mul_nonneg hx4 hy7, mul_nonneg hx5 hx11, mul_nonneg hx6 hx11,
            mul_nonneg hx7 hy7, mul_nonneg hx9 hbr4n, mul_nonneg hx9 hbr5n, mul_nonneg hx10 hbr0n,
            mul_nonneg hx10 hbr1n, mul_nonneg hx11 hy11, mul_nonneg hx11 hy12,
            mul_nonneg hx11 hy13, mul_nonneg hx12 hy12, mul_nonneg hx13 hy13, mul_nonneg hy4 hy7,
            mul_nonneg hy5 hy12, mul_nonneg hy6 hy13, mul_nonneg hy7 hy11, mul_nonneg hy7 hbr0n,
            mul_nonneg hy12 hbr4n, mul_nonneg hbr1n hbr5n]
      · have hbr4n : (0 : ℝ) ≤ y1 - (0) := by linarith
        rcases le_total x0 (-1 / 2 : ℝ) with hbr6 | hbr6
        · have hbr6n : (0 : ℝ) ≤ -1 / 2 - x0 := by linarith
          linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hy9, mul_nonneg hx5 hy5,
            mul_nonneg hx6 hx9, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr0n, mul_nonneg hx6 hbr4n,
            mul_nonneg hx7 hy7, mul_nonneg hx7 hbr6n, mul_nonneg hx10 hy9, mul_nonneg hx10 hy11,
            mul_nonneg hx10 hbr0n, mul_nonneg hx10 hbr1n, mul_nonneg hx12 hy13,
            mul_nonneg hx12 hbr4n, mul_nonneg hy4 hy13, mul_nonneg hy5 hy11, mul_nonneg hy5 hbr1n,
            mul_nonneg hy6 hy13, mul_nonneg hy9 hbr4n, mul_nonneg hy11 hbr6n,
            mul_nonneg hy13 hbr1n, mul_nonneg hy13 hbr6n]
        · have hbr6n : (0 : ℝ) ≤ x0 - (-1 / 2) := by linarith
          rcases le_total y1 (1 / 2 : ℝ) with hbr7 | hbr7
          · have hbr7n : (0 : ℝ) ≤ 1 / 2 - y1 := by linarith
            linarith [mul_nonneg hx4 hx12, mul_nonneg hx5 hx12, mul_nonneg hx5 hy5,
              mul_nonneg hx6 hx11, mul_nonneg hx6 hy7, mul_nonneg hx6 hbr4n, mul_nonneg hx7 hy7,
              mul_nonneg hx10 hy4, mul_nonneg hx10 hy11, mul_nonneg hx10 hbr0n,
              mul_nonneg hx10 hbr1n, mul_nonneg hx11 hy13, mul_nonneg hx11 hbr7n,
              mul_nonneg hx12 hy13, mul_nonneg hx12 hbr4n, mul_nonneg hx13 hy13,
              mul_nonneg hy5 hy11, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13, mul_nonneg hy7 hy11,
              mul_nonneg hy7 hbr6n, mul_nonneg hy7 hbr7n, mul_nonneg hy13 hbr0n]
          · have hbr7n : (0 : ℝ) ≤ y1 - (1 / 2) := by linarith
            linarith [mul_nonneg hx4 hx12, mul_nonneg hx5 hx12, mul_nonneg hx6 hx11,
              mul_nonneg hx6 hy6, mul_nonneg hx6 hbr1n, mul_nonneg hx6 hbr4n, mul_nonneg hx7 hy5,
              mul_nonneg hx10 hy11, mul_nonneg hx10 hbr1n, mul_nonneg hx10 hbr6n,
              mul_nonneg hx11 hy9, mul_nonneg hx12 hy12, mul_nonneg hx12 hy13,
              mul_nonneg hx12 hbr7n, mul_nonneg hx13 hy13, mul_nonneg hy4 hy13,
              mul_nonneg hy5 hy11, mul_nonneg hy5 hy12, mul_nonneg hy5 hbr0n, mul_nonneg hy5 hbr1n,
              mul_nonneg hy5 hbr6n, mul_nonneg hy7 hy9, mul_nonneg hy9 hbr4n, mul_nonneg hy9 hbr7n,
              mul_nonneg hy13 hbr1n, mul_nonneg hy13 hbr7n]
  · have hbr0n : (0 : ℝ) ≤ y2 - (0) := by linarith
    rcases le_total y0 (-1 / 2 : ℝ) with hbr8 | hbr8
    · have hbr8n : (0 : ℝ) ≤ -1 / 2 - y0 := by linarith
      rcases le_total x2 (0 : ℝ) with hbr9 | hbr9
      · have hbr9n : (0 : ℝ) ≤ 0 - x2 := by linarith
        rcases le_total x1 (0 : ℝ) with hbr10 | hbr10
        · have hbr10n : (0 : ℝ) ≤ 0 - x1 := by linarith
          linarith [mul_nonneg hx5 hx12, mul_nonneg hx5 hy4, mul_nonneg hx5 hy9,
            mul_nonneg hx6 hx13, mul_nonneg hx6 hy10, mul_nonneg hx7 hy4, mul_nonneg hx7 hy7,
            mul_nonneg hx7 hbr9n, mul_nonneg hx7 hbr10n, mul_nonneg hx12 hy6, mul_nonneg hx12 hy10,
            mul_nonneg hx12 hbr8n, mul_nonneg hx13 hy9, mul_nonneg hx13 hbr0n,
            mul_nonneg hx13 hbr8n, mul_nonneg hy4 hy12, mul_nonneg hy4 hbr8n, mul_nonneg hy5 hbr8n,
            mul_nonneg hy6 hy9, mul_nonneg hy7 hy11, mul_nonneg hy9 hbr10n, mul_nonneg hy10 hbr0n,
            mul_nonneg hy10 hbr9n, mul_nonneg hy11 hbr0n, mul_nonneg hy11 hbr10n]
        · have hbr10n : (0 : ℝ) ≤ x1 - (0) := by linarith
          linarith [mul_nonneg hx4 hx13, mul_nonneg hx5 hx11, mul_nonneg hx5 hy5,
            mul_nonneg hx5 hbr0n, mul_nonneg hx6 hx13, mul_nonneg hx6 hy6, mul_nonneg hx7 hy7,
            mul_nonneg hx9 hy4, mul_nonneg hx9 hy10, mul_nonneg hx9 hbr10n, mul_nonneg hx11 hy10,
            mul_nonneg hx11 hbr8n, mul_nonneg hx13 hy12, mul_nonneg hx13 hbr0n,
            mul_nonneg hx13 hbr8n, mul_nonneg hy4 hy12, mul_nonneg hy6 hy9, mul_nonneg hy6 hbr9n,
            mul_nonneg hy6 hbr10n, mul_nonneg hy7 hbr8n, mul_nonneg hy10 hbr0n,
            mul_nonneg hy10 hbr9n, mul_nonneg hy12 hbr10n]
      · have hbr9n : (0 : ℝ) ≤ x2 - (0) := by linarith
        linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hy4, mul_nonneg hx5 hx12, mul_nonneg hx5 hy5,
          mul_nonneg hx5 hbr0n, mul_nonneg hx6 hx11, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr9n,
          mul_nonneg hx7 hx11, mul_nonneg hx7 hbr0n, mul_nonneg hx9 hy4, mul_nonneg hx11 hy9,
          mul_nonneg hx11 hbr8n, mul_nonneg hx12 hy6, mul_nonneg hx12 hy12, mul_nonneg hx13 hbr8n,
          mul_nonneg hy2 hbr0n, mul_nonneg hy3 hbr9n, mul_nonneg hy4 hy12, mul_nonneg hy5 hbr9n,
          mul_nonneg hy6 hy9, mul_nonneg hy6 hbr0n, mul_nonneg hy7 hy9, mul_nonneg hy7 hbr8n,
          mul_nonneg hy7 hbr9n, mul_nonneg hy11 hbr0n]
    · have hbr8n : (0 : ℝ) ≤ y0 - (-1 / 2) := by linarith
      rcases le_total x1 (0 : ℝ) with hbr11 | hbr11
      · have hbr11n : (0 : ℝ) ≤ 0 - x1 := by linarith
        rcases le_total y1 (0 : ℝ) with hbr12 | hbr12
        · have hbr12n : (0 : ℝ) ≤ 0 - y1 := by linarith
          linarith [mul_nonneg hx4 hy10, mul_nonneg hx5 hx11, mul_nonneg hx5 hx12,
            mul_nonneg hx5 hbr0n, mul_nonneg hx5 hbr8n, mul_nonneg hx6 hx13, mul_nonneg hx6 hy10,
            mul_nonneg hx7 hx10, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx10 hy10,
            mul_nonneg hx12 hy11, mul_nonneg hx12 hy12, mul_nonneg hx12 hbr11n,
            mul_nonneg hx13 hy11, mul_nonneg hx13 hy13, mul_nonneg hx13 hbr12n,
            mul_nonneg hy5 hbr11n, mul_nonneg hy6 hy11, mul_nonneg hy10 hy13,
            mul_nonneg hy10 hbr0n, mul_nonneg hy11 hbr8n, mul_nonneg hy11 hbr11n,
            mul_nonneg hy12 hbr8n, mul_nonneg hy12 hbr12n]
        · have hbr12n : (0 : ℝ) ≤ y1 - (0) := by linarith
          linarith [mul_nonneg hx4 hbr8n, mul_nonneg hx5 hx12, mul_nonneg hx5 hy9,
            mul_nonneg hx6 hx13, mul_nonneg hx6 hy10, mul_nonneg hx7 hx10, mul_nonneg hx7 hx11,
            mul_nonneg hx7 hy7, mul_nonneg hx7 hbr0n, mul_nonneg hx7 hbr8n, mul_nonneg hx11 hy11,
            mul_nonneg hx12 hy11, mul_nonneg hx12 hy12, mul_nonneg hx12 hbr11n,
            mul_nonneg hx12 hbr12n, mul_nonneg hx13 hy11, mul_nonneg hx13 hy13,
            mul_nonneg hx13 hbr0n, mul_nonneg hy9 hbr11n, mul_nonneg hy11 hy13,
            mul_nonneg hy11 hbr0n, mul_nonneg hy11 hbr12n, mul_nonneg hy12 hbr8n,
            mul_nonneg hy13 hbr8n, mul_nonneg hbr0n hbr12n]
      · have hbr11n : (0 : ℝ) ≤ x1 - (0) := by linarith
        rcases le_total x0 (-1 / 2 : ℝ) with hbr13 | hbr13
        · have hbr13n : (0 : ℝ) ≤ -1 / 2 - x0 := by linarith
          linarith [mul_nonneg hx2 hx5, mul_nonneg hx4 hx13, mul_nonneg hx4 hy10,
            mul_nonneg hx5 hy9, mul_nonneg hx5 hbr0n, mul_nonneg hx5 hbr11n, mul_nonneg hx6 hx13,
            mul_nonneg hx7 hx11, mul_nonneg hx7 hbr0n, mul_nonneg hx7 hbr8n, mul_nonneg hx11 hy10,
            mul_nonneg hx11 hy11, mul_nonneg hx12 hy12, mul_nonneg hx13 hy12, mul_nonneg hx13 hy13,
            mul_nonneg hy6 hy11, mul_nonneg hy6 hbr11n, mul_nonneg hy9 hy12, mul_nonneg hy10 hbr0n,
            mul_nonneg hy11 hbr13n, mul_nonneg hy12 hbr8n, mul_nonneg hy12 hbr11n,
            mul_nonneg hy12 hbr13n, mul_nonneg hbr11n hbr13n]
        · have hbr13n : (0 : ℝ) ≤ x0 - (-1 / 2) := by linarith
          linarith [mul_nonneg hx4 hx13, mul_nonneg hx5 hx10, mul_nonneg hx5 hx11,
            mul_nonneg hx5 hx12, mul_nonneg hx5 hbr0n, mul_nonneg hx5 hbr8n, mul_nonneg hx9 hy11,
            mul_nonneg hx9 hbr11n, mul_nonneg hx9 hbr13n, mul_nonneg hx11 hy10,
            mul_nonneg hx12 hy12, mul_nonneg hx13 hy13, mul_nonneg hx13 hbr0n,
            mul_nonneg hx13 hbr13n, mul_nonneg hy1 hy6, mul_nonneg hy4 hy12, mul_nonneg hy6 hy11,
            mul_nonneg hy6 hy13, mul_nonneg hy6 hbr0n, mul_nonneg hy6 hbr11n,
            mul_nonneg hy6 hbr13n, mul_nonneg hy9 hy12, mul_nonneg hy10 hbr0n,
            mul_nonneg hy10 hbr8n, mul_nonneg hy12 hbr8n, mul_nonneg hy12 hbr11n]

set_option maxHeartbeats 1600000 in
-- the branch-and-certify case tree is large

theorem certC22 (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx0 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 + x2)) (hx1 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 - x2))
    (hx2 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 + x2)) (hx3 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 - x2))
    (hx4 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 + x2)) (hx5 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 - x2))
    (hx6 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 + x2)) (hx7 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 - x2))
    (hx8 : (0 : ℝ) ≤ 13 / 15 - x0) (hx9 : (0 : ℝ) ≤ 13 / 15 - x1)
    (hx10 : (0 : ℝ) ≤ 13 / 15 - x2) (hx11 : (0 : ℝ) ≤ -(7 / 24) - x0)
    (hx12 : (0 : ℝ) ≤ x1 - x0) (hx13 : (0 : ℝ) ≤ x2 - x0)
    (hy0 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 + y2)) (hy1 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 - y2))
    (hy2 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 + y2)) (hy3 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 - y2))
    (hy4 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 + y2)) (hy5 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 - y2))
    (hy6 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 + y2)) (hy7 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 - y2))
    (hy8 : (0 : ℝ) ≤ 13 / 15 - y0) (hy9 : (0 : ℝ) ≤ 13 / 15 - y1)
    (hy10 : (0 : ℝ) ≤ 13 / 15 - y2) (hy11 : (0 : ℝ) ≤ -(7 / 24) - y0)
    (hy12 : (0 : ℝ) ≤ y1 - y0) (hy13 : (0 : ℝ) ≤ y2 - y0)
    :
    (x0 - y0) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ 149 / 50 := by
  rcases le_total y2 (0 : ℝ) with hbr0 | hbr0
  · have hbr0n : (0 : ℝ) ≤ 0 - y2 := by linarith
    rcases le_total x1 (0 : ℝ) with hbr1 | hbr1
    · have hbr1n : (0 : ℝ) ≤ 0 - x1 := by linarith
      rcases le_total x2 (0 : ℝ) with hbr2 | hbr2
      · have hbr2n : (0 : ℝ) ≤ 0 - x2 := by linarith
        linarith [mul_nonneg hx0 hx7, mul_nonneg hx1 hy9, mul_nonneg hx4 hx12, mul_nonneg hx5 hx12,
          mul_nonneg hx5 hbr2n, mul_nonneg hx6 hx13, mul_nonneg hx6 hy4, mul_nonneg hx6 hbr0n,
          mul_nonneg hx7 hy5, mul_nonneg hx7 hy7, mul_nonneg hx7 hbr1n, mul_nonneg hx12 hy11,
          mul_nonneg hx12 hy12, mul_nonneg hx12 hbr0n, mul_nonneg hx12 hbr1n, mul_nonneg hx13 hy11,
          mul_nonneg hx13 hy13, mul_nonneg hy2 hbr2n, mul_nonneg hy5 hy11, mul_nonneg hy6 hy9,
          mul_nonneg hy6 hbr2n, mul_nonneg hy7 hy9, mul_nonneg hy9 hbr1n, mul_nonneg hy13 hbr0n,
          mul_nonneg hbr0n hbr2n]
      · have hbr2n : (0 : ℝ) ≤ x2 - (0) := by linarith
        rcases le_total y1 (0 : ℝ) with hbr3 | hbr3
        · have hbr3n : (0 : ℝ) ≤ 0 - y1 := by linarith
          linarith [mul_nonneg hx0 hbr3n, mul_nonneg hx4 hy5, mul_nonneg hx4 hbr3n,
            mul_nonneg hx5 hx10, mul_nonneg hx5 hbr3n, mul_nonneg hx6 hx11, mul_nonneg hx6 hy7,
            mul_nonneg hx7 hx10, mul_nonneg hx7 hy7, mul_nonneg hx10 hy2, mul_nonneg hx10 hbr0n,
            mul_nonneg hx11 hy11, mul_nonneg hx11 hy13, mul_nonneg hx12 hy2, mul_nonneg hx12 hbr1n,
            mul_nonneg hx13 hy13, mul_nonneg hy0 hy7, mul_nonneg hy2 hy5, mul_nonneg hy4 hy13,
            mul_nonneg hy5 hy12, mul_nonneg hy5 hbr1n, mul_nonneg hy6 hy13, mul_nonneg hy7 hbr0n,
            mul_nonneg hy12 hbr3n]
        · have hbr3n : (0 : ℝ) ≤ y1 - (0) := by linarith
          rcases le_total y1 (1 / 2 : ℝ) with hbr4 | hbr4
          · have hbr4n : (0 : ℝ) ≤ 1 / 2 - y1 := by linarith
            linarith [mul_nonneg hx1 hy13, mul_nonneg hx5 hx10, mul_nonneg hx5 hy5,
              mul_nonneg hx6 hx11, mul_nonneg hx6 hy7, mul_nonneg hx6 hbr3n, mul_nonneg hx7 hx10,
              mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx7 hbr3n, mul_nonneg hx10 hy0,
              mul_nonneg hx10 hbr0n, mul_nonneg hx10 hbr2n, mul_nonneg hx10 hbr4n,
              mul_nonneg hx11 hy13, mul_nonneg hx12 hy12, mul_nonneg hx12 hbr1n,
              mul_nonneg hx12 hbr2n, mul_nonneg hx12 hbr3n, mul_nonneg hx13 hy13,
              mul_nonneg hy4 hy13, mul_nonneg hy5 hy11, mul_nonneg hy5 hbr0n, mul_nonneg hy6 hy13,
              mul_nonneg hy7 hbr4n, mul_nonneg hbr3n hbr4n]
          · have hbr4n : (0 : ℝ) ≤ y1 - (1 / 2) := by linarith
            linarith [mul_nonneg hx0 hy9, mul_nonneg hx1 hx6, mul_nonneg hx4 hx12,
              mul_nonneg hx5 hx12, mul_nonneg hx6 hx13, mul_nonneg hx6 hy4, mul_nonneg hx6 hy6,
              mul_nonneg hx6 hbr1n, mul_nonneg hx7 hx10, mul_nonneg hx7 hx11, mul_nonneg hx7 hy5,
              mul_nonneg hx7 hbr4n, mul_nonneg hx10 hy9, mul_nonneg hx12 hy0, mul_nonneg hx12 hy11,
              mul_nonneg hx12 hy12, mul_nonneg hx13 hy13, mul_nonneg hy5 hy9, mul_nonneg hy5 hy11,
              mul_nonneg hy5 hbr2n, mul_nonneg hy9 hbr1n, mul_nonneg hy9 hbr4n,
              mul_nonneg hy11 hbr4n, mul_nonneg hy13 hbr0n, mul_nonneg hy13 hbr2n,
              mul_nonneg hy13 hbr4n]
    · have hbr1n : (0 : ℝ) ≤ x1 - (0) := by linarith
      rcases le_total y1 (0 : ℝ) with hbr5 | hbr5
      · have hbr5n : (0 : ℝ) ≤ 0 - y1 := by linarith
        rcases le_total x2 (0 : ℝ) with hbr6 | hbr6
        · have hbr6n : (0 : ℝ) ≤ 0 - x2 := by linarith
          linarith [mul_nonneg hx0 hbr0n, mul_nonneg hx2 hbr0n, mul_nonneg hx3 hx9,
            mul_nonneg hx5 hx11, mul_nonneg hx6 hx9, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr0n,
            mul_nonneg hx7 hx9, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx9 hy5,
            mul_nonneg hx9 hy9, mul_nonneg hx9 hbr5n, mul_nonneg hx11 hy11, mul_nonneg hx11 hy12,
            mul_nonneg hx12 hy12, mul_nonneg hx13 hy13, mul_nonneg hx13 hbr6n, mul_nonneg hy0 hy7,
            mul_nonneg hy4 hy12, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13, mul_nonneg hy6 hbr5n,
            mul_nonneg hy7 hbr0n, mul_nonneg hy12 hbr6n, mul_nonneg hbr0n hbr6n]
        · have hbr6n : (0 : ℝ) ≤ x2 - (0) := by linarith
          rcases le_total x2 (1 / 2 : ℝ) with hbr7 | hbr7
          · have hbr7n : (0 : ℝ) ≤ 1 / 2 - x2 := by linarith
            linarith [mul_nonneg hx4 hx13, mul_nonneg hx4 hy4, mul_nonneg hx4 hbr6n,
              mul_nonneg hx6 hx9, mul_nonneg hx6 hbr0n, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7,
              mul_nonneg hx9 hy1, mul_nonneg hx9 hy5, mul_nonneg hx9 hy13, mul_nonneg hx9 hbr1n,
              mul_nonneg hx9 hbr5n, mul_nonneg hx9 hbr7n, mul_nonneg hx11 hy11,
              mul_nonneg hx11 hy12, mul_nonneg hx11 hy13, mul_nonneg hx11 hbr6n,
              mul_nonneg hx12 hy12, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13, mul_nonneg hy6 hbr7n,
              mul_nonneg hy7 hbr0n, mul_nonneg hy7 hbr5n, mul_nonneg hy12 hbr7n,
              mul_nonneg hbr0n hbr7n]
          · have hbr7n : (0 : ℝ) ≤ x2 - (1 / 2) := by linarith
            linarith [mul_nonneg hx4 hx6, mul_nonneg hx4 hx7, mul_nonneg hx4 hx12,
              mul_nonneg hx4 hy4, mul_nonneg hx4 hy5, mul_nonneg hx4 hbr1n, mul_nonneg hx4 hbr5n,
              mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx9 hx10, mul_nonneg hx9 hy5,
              mul_nonneg hx9 hy13, mul_nonneg hx9 hbr5n, mul_nonneg hx10 hy12,
              mul_nonneg hx10 hbr0n, mul_nonneg hx10 hbr6n, mul_nonneg hx11 hy13,
              mul_nonneg hx11 hbr1n, mul_nonneg hx11 hbr5n, mul_nonneg hy5 hy12,
              mul_nonneg hy5 hbr7n, mul_nonneg hy6 hy13, mul_nonneg hy7 hbr0n,
              mul_nonneg hy7 hbr5n, mul_nonneg hy13 hbr7n]
      · have hbr5n : (0 : ℝ) ≤ y1 - (0) := by linarith
        linarith [mul_nonneg hx1 hy13, mul_nonneg hx4 hy4, mul_nonneg hx4 hbr1n,
          mul_nonneg hx5 hx10, mul_nonneg hx5 hy5, mul_nonneg hx6 hx11, mul_nonneg hx6 hbr5n,
          mul_nonneg hx7 hy7, mul_nonneg hx9 hy13, mul_nonneg hx10 hbr0n, mul_nonneg hx11 hy0,
          mul_nonneg hx11 hy11, mul_nonneg hx13 hy5, mul_nonneg hx13 hy13, mul_nonneg hy4 hy13,
          mul_nonneg hy5 hy12, mul_nonneg hy5 hbr0n, mul_nonneg hy6 hy13, mul_nonneg hy7 hy9,
          mul_nonneg hy7 hy11, mul_nonneg hy7 hbr0n, mul_nonneg hy7 hbr1n, mul_nonneg hy9 hbr5n,
          mul_nonneg hbr1n hbr5n]
  · have hbr0n : (0 : ℝ) ≤ y2 - (0) := by linarith
    rcases le_total x1 (0 : ℝ) with hbr8 | hbr8
    · have hbr8n : (0 : ℝ) ≤ 0 - x1 := by linarith
      rcases le_total x2 (0 : ℝ) with hbr9 | hbr9
      · have hbr9n : (0 : ℝ) ≤ 0 - x2 := by linarith
        rcases le_total y1 (0 : ℝ) with hbr10 | hbr10
        · have hbr10n : (0 : ℝ) ≤ 0 - y1 := by linarith
          linarith [mul_nonneg hx2 hy12, mul_nonneg hx5 hx12, mul_nonneg hx5 hy4,
            mul_nonneg hx5 hbr10n, mul_nonneg hx6 hx13, mul_nonneg hx6 hy10, mul_nonneg hx7 hy7,
            mul_nonneg hx7 hbr8n, mul_nonneg hx7 hbr9n, mul_nonneg hx11 hy11, mul_nonneg hx12 hy12,
            mul_nonneg hx13 hy1, mul_nonneg hx13 hy11, mul_nonneg hx13 hy13, mul_nonneg hy1 hy10,
            mul_nonneg hy1 hbr8n, mul_nonneg hy5 hy10, mul_nonneg hy5 hbr8n, mul_nonneg hy6 hy11,
            mul_nonneg hy7 hy10, mul_nonneg hy7 hy11, mul_nonneg hy10 hbr9n,
            mul_nonneg hy12 hbr10n, mul_nonneg hbr8n hbr10n]
        · have hbr10n : (0 : ℝ) ≤ y1 - (0) := by linarith
          rcases le_total y2 (1 / 2 : ℝ) with hbr11 | hbr11
          · have hbr11n : (0 : ℝ) ≤ 1 / 2 - y2 := by linarith
            linarith [mul_nonneg hx0 hx7, mul_nonneg hx0 hy11, mul_nonneg hx4 hy4,
              mul_nonneg hx5 hx12, mul_nonneg hx5 hy9, mul_nonneg hx6 hx13, mul_nonneg hx6 hbr10n,
              mul_nonneg hx6 hbr11n, mul_nonneg hx7 hy7, mul_nonneg hx11 hy11, mul_nonneg hx12 hy2,
              mul_nonneg hx12 hy12, mul_nonneg hx12 hbr8n, mul_nonneg hx12 hbr10n,
              mul_nonneg hx13 hy11, mul_nonneg hx13 hbr9n, mul_nonneg hy4 hy13,
              mul_nonneg hy4 hbr0n, mul_nonneg hy4 hbr8n, mul_nonneg hy6 hy9, mul_nonneg hy7 hy11,
              mul_nonneg hy9 hbr8n, mul_nonneg hy9 hbr10n, mul_nonneg hy9 hbr11n,
              mul_nonneg hy11 hbr0n, mul_nonneg hbr9n hbr11n]
          · have hbr11n : (0 : ℝ) ≤ y2 - (1 / 2) := by linarith
            linarith [mul_nonneg hx0 hx7, mul_nonneg hx5 hx12, mul_nonneg hx5 hy4,
              mul_nonneg hx6 hx13, mul_nonneg hx6 hy10, mul_nonneg hx7 hy5, mul_nonneg hx7 hy7,
              mul_nonneg hx7 hbr8n, mul_nonneg hx7 hbr9n, mul_nonneg hx11 hy11,
              mul_nonneg hx12 hy10, mul_nonneg hx13 hy11, mul_nonneg hx13 hbr9n,
              mul_nonneg hx13 hbr11n, mul_nonneg hy4 hy7, mul_nonneg hy4 hy12,
              mul_nonneg hy4 hbr8n, mul_nonneg hy4 hbr10n, mul_nonneg hy5 hy10,
              mul_nonneg hy6 hy11, mul_nonneg hy7 hy11, mul_nonneg hy9 hy10, mul_nonneg hy9 hbr8n,
              mul_nonneg hy10 hbr11n, mul_nonneg hy11 hbr8n]
      · have hbr9n : (0 : ℝ) ≤ x2 - (0) := by linarith
        linarith [mul_nonneg hx0 hy11, mul_nonneg hx4 hx12, mul_nonneg hx4 hy4,
          mul_nonneg hx5 hx12, mul_nonneg hx6 hx13, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr8n,
          mul_nonneg hx7 hx10, mul_nonneg hx7 hx11, mul_nonneg hx7 hy5, mul_nonneg hx7 hy7,
          mul_nonneg hx7 hbr0n, mul_nonneg hx10 hbr9n, mul_nonneg hx11 hy11, mul_nonneg hx12 hy10,
          mul_nonneg hx12 hy11, mul_nonneg hx12 hy12, mul_nonneg hy4 hy13, mul_nonneg hy4 hbr0n,
          mul_nonneg hy5 hy11, mul_nonneg hy5 hbr9n, mul_nonneg hy6 hy9, mul_nonneg hy9 hbr8n,
          mul_nonneg hy11 hbr0n, mul_nonneg hbr0n hbr9n]
    · have hbr8n : (0 : ℝ) ≤ x1 - (0) := by linarith
      rcases le_total y1 (0 : ℝ) with hbr12 | hbr12
      · have hbr12n : (0 : ℝ) ≤ 0 - y1 := by linarith
        rcases le_total x2 (0 : ℝ) with hbr13 | hbr13
        · have hbr13n : (0 : ℝ) ≤ 0 - x2 := by linarith
          rcases le_total y2 (1 / 2 : ℝ) with hbr14 | hbr14
          · have hbr14n : (0 : ℝ) ≤ 1 / 2 - y2 := by linarith
            linarith [mul_nonneg hx5 hx11, mul_nonneg hx5 hy7, mul_nonneg hx5 hbr0n,
              mul_nonneg hx6 hy6, mul_nonneg hx7 hx9, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7,
              mul_nonneg hx7 hbr0n, mul_nonneg hx9 hy0, mul_nonneg hx9 hy11, mul_nonneg hx9 hbr8n,
              mul_nonneg hx9 hbr12n, mul_nonneg hx9 hbr14n, mul_nonneg hx11 hy12,
              mul_nonneg hx12 hy12, mul_nonneg hx13 hbr0n, mul_nonneg hx13 hbr8n,
              mul_nonneg hx13 hbr13n, mul_nonneg hy4 hy12, mul_nonneg hy5 hy12,
              mul_nonneg hy6 hy11, mul_nonneg hy6 hbr12n, mul_nonneg hy7 hbr14n,
              mul_nonneg hbr0n hbr14n]
          · have hbr14n : (0 : ℝ) ≤ y2 - (1 / 2) := by linarith
            linarith [mul_nonneg hx0 hx5, mul_nonneg hx0 hy10, mul_nonneg hx4 hx13,
              mul_nonneg hx4 hy10, mul_nonneg hx5 hy5, mul_nonneg hx5 hbr13n, mul_nonneg hx6 hx13,
              mul_nonneg hx7 hx11, mul_nonneg hx7 hy6, mul_nonneg hx7 hbr14n, mul_nonneg hx9 hy10,
              mul_nonneg hx9 hbr8n, mul_nonneg hx12 hy12, mul_nonneg hx13 hy0,
              mul_nonneg hx13 hy11, mul_nonneg hx13 hy13, mul_nonneg hy6 hy11,
              mul_nonneg hy6 hbr8n, mul_nonneg hy7 hy10, mul_nonneg hy10 hbr13n,
              mul_nonneg hy10 hbr14n, mul_nonneg hy11 hbr14n, mul_nonneg hy12 hbr8n,
              mul_nonneg hy12 hbr12n, mul_nonneg hy12 hbr14n]
        · have hbr13n : (0 : ℝ) ≤ x2 - (0) := by linarith
          linarith [mul_nonneg hx4 hy0, mul_nonneg hx4 hy4, mul_nonneg hx4 hbr12n,
            mul_nonneg hx4 hbr13n, mul_nonneg hx5 hx11, mul_nonneg hx5 hbr0n, mul_nonneg hx6 hx9,
            mul_nonneg hx6 hy6, mul_nonneg hx7 hbr0n, mul_nonneg hx9 hbr12n, mul_nonneg hx10 hy6,
            mul_nonneg hx10 hy12, mul_nonneg hx11 hy0, mul_nonneg hx11 hy11, mul_nonneg hx12 hy12,
            mul_nonneg hy0 hy6, mul_nonneg hy4 hy12, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13,
            mul_nonneg hy6 hbr12n, mul_nonneg hy7 hy11, mul_nonneg hy7 hbr12n,
            mul_nonneg hy7 hbr13n, mul_nonneg hy10 hbr0n]
      · have hbr12n : (0 : ℝ) ≤ y1 - (0) := by linarith
        linarith [mul_nonneg hx0 hx7, mul_nonneg hx0 hy4, mul_nonneg hx2 hx5, mul_nonneg hx4 hx13,
          mul_nonneg hx4 hy10, mul_nonneg hx5 hx10, mul_nonneg hx5 hy5, mul_nonneg hx5 hbr0n,
          mul_nonneg hx6 hx13, mul_nonneg hx6 hy10, mul_nonneg hx7 hx11, mul_nonneg hx9 hbr8n,
          mul_nonneg hx10 hy10, mul_nonneg hx11 hy11, mul_nonneg hx13 hbr0n, mul_nonneg hy4 hbr12n,
          mul_nonneg hy5 hy10, mul_nonneg hy6 hy11, mul_nonneg hy7 hbr8n, mul_nonneg hy12 hbr8n,
          mul_nonneg hbr8n hbr12n]

set_option maxHeartbeats 1600000 in
-- the branch-and-certify case tree is large

theorem certC12 (x0 x1 x2 y0 y1 y2 : ℝ)
    (hx0 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 + x2)) (hx1 : (0 : ℝ) ≤ 3 / 2 - (x0 + x1 - x2))
    (hx2 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 + x2)) (hx3 : (0 : ℝ) ≤ 3 / 2 - (x0 - x1 - x2))
    (hx4 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 + x2)) (hx5 : (0 : ℝ) ≤ 3 / 2 - (-x0 + x1 - x2))
    (hx6 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 + x2)) (hx7 : (0 : ℝ) ≤ 3 / 2 - (-x0 - x1 - x2))
    (hx8 : (0 : ℝ) ≤ 13 / 15 - x0) (hx9 : (0 : ℝ) ≤ 13 / 15 - x1)
    (hx10 : (0 : ℝ) ≤ 13 / 15 - x2) (hx11 : (0 : ℝ) ≤ 5 / 12 - (x0 + x1 + x2))
    (hx12 : (0 : ℝ) ≤ x1 - x0) (hx13 : (0 : ℝ) ≤ x2 - x0)
    (hy0 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 + y2)) (hy1 : (0 : ℝ) ≤ 3 / 2 - (y0 + y1 - y2))
    (hy2 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 + y2)) (hy3 : (0 : ℝ) ≤ 3 / 2 - (y0 - y1 - y2))
    (hy4 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 + y2)) (hy5 : (0 : ℝ) ≤ 3 / 2 - (-y0 + y1 - y2))
    (hy6 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 + y2)) (hy7 : (0 : ℝ) ≤ 3 / 2 - (-y0 - y1 - y2))
    (hy8 : (0 : ℝ) ≤ 13 / 15 - y0) (hy9 : (0 : ℝ) ≤ 13 / 15 - y1)
    (hy10 : (0 : ℝ) ≤ 13 / 15 - y2) (hy11 : (0 : ℝ) ≤ -(7 / 24) - y0)
    (hy12 : (0 : ℝ) ≤ y1 - y0) (hy13 : (0 : ℝ) ≤ y2 - y0)
    :
    (x0 - y0) ^ 2 + (x1 - y1) ^ 2 + (x2 - y2) ^ 2 ≤ 149 / 50 := by
  rcases le_total y1 (0 : ℝ) with hbr0 | hbr0
  · have hbr0n : (0 : ℝ) ≤ 0 - y1 := by linarith
    rcases le_total x2 (0 : ℝ) with hbr1 | hbr1
    · have hbr1n : (0 : ℝ) ≤ 0 - x2 := by linarith
      rcases le_total y2 (0 : ℝ) with hbr2 | hbr2
      · have hbr2n : (0 : ℝ) ≤ 0 - y2 := by linarith
        linarith [mul_nonneg hx4 hx13, mul_nonneg hx4 hy6, mul_nonneg hx5 hx11,
          mul_nonneg hx5 hx13, mul_nonneg hx5 hy7, mul_nonneg hx5 hbr1n, mul_nonneg hx6 hx9,
          mul_nonneg hx6 hx13, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr2n, mul_nonneg hx7 hx9,
          mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx9 hx12, mul_nonneg hx9 hbr0n,
          mul_nonneg hx12 hy12, mul_nonneg hx13 hy12, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13,
          mul_nonneg hy6 hbr1n, mul_nonneg hy7 hbr0n, mul_nonneg hy7 hbr2n, mul_nonneg hy12 hbr1n]
      · have hbr2n : (0 : ℝ) ≤ y2 - (0) := by linarith
        rcases le_total x1 (0 : ℝ) with hbr3 | hbr3
        · have hbr3n : (0 : ℝ) ≤ 0 - x1 := by linarith
          linarith [mul_nonneg hx2 hy10, mul_nonneg hx4 hx13, mul_nonneg hx4 hy10,
            mul_nonneg hx5 hx12, mul_nonneg hx5 hy5, mul_nonneg hx5 hbr0n, mul_nonneg hx6 hx13,
            mul_nonneg hx6 hbr3n, mul_nonneg hx7 hx11, mul_nonneg hx7 hy6, mul_nonneg hx7 hy7,
            mul_nonneg hx12 hy11, mul_nonneg hx12 hy12, mul_nonneg hx13 hy11, mul_nonneg hx13 hy13,
            mul_nonneg hx13 hbr0n, mul_nonneg hx13 hbr1n, mul_nonneg hy1 hbr3n,
            mul_nonneg hy5 hy10, mul_nonneg hy5 hbr3n, mul_nonneg hy6 hy11, mul_nonneg hy7 hy10,
            mul_nonneg hy7 hy11, mul_nonneg hy10 hbr1n, mul_nonneg hy10 hbr2n,
            mul_nonneg hy12 hbr0n]
        · have hbr3n : (0 : ℝ) ≤ x1 - (0) := by linarith
          rcases le_total y2 (1 / 2 : ℝ) with hbr4 | hbr4
          · have hbr4n : (0 : ℝ) ≤ 1 / 2 - y2 := by linarith
            linarith [mul_nonneg hx4 hx13, mul_nonneg hx5 hx11, mul_nonneg hx5 hy7,
              mul_nonneg hx6 hx9, mul_nonneg hx6 hx13, mul_nonneg hx6 hy6, mul_nonneg hx7 hy7,
              mul_nonneg hx9 hy4, mul_nonneg hx9 hbr0n, mul_nonneg hx9 hbr3n, mul_nonneg hx9 hbr4n,
              mul_nonneg hx11 hy11, mul_nonneg hx11 hy12, mul_nonneg hx11 hbr4n,
              mul_nonneg hx12 hy12, mul_nonneg hx13 hy12, mul_nonneg hx13 hy13,
              mul_nonneg hx13 hbr2n, mul_nonneg hy4 hy12, mul_nonneg hy5 hy12, mul_nonneg hy6 hy13,
              mul_nonneg hy6 hbr0n, mul_nonneg hy6 hbr1n, mul_nonneg hy7 hy11,
              mul_nonneg hy7 hbr4n]
          · have hbr4n : (0 : ℝ) ≤ y2 - (1 / 2) := by linarith
            linarith [mul_nonneg hx2 hx5, mul_nonneg hx4 hx13, mul_nonneg hx5 hy5,
              mul_nonneg hx5 hbr0n, mul_nonneg hx6 hx13, mul_nonneg hx7 hx11, mul_nonneg hx7 hy6,
              mul_nonneg hx7 hbr4n, mul_nonneg hx9 hbr3n, mul_nonneg hx11 hy10,
              mul_nonneg hx12 hy12, mul_nonneg hx13 hy11, mul_nonneg hx13 hy13,
              mul_nonneg hx13 hbr0n, mul_nonneg hx13 hbr4n, mul_nonneg hy1 hy12,
              mul_nonneg hy5 hy12, mul_nonneg hy6 hy11, mul_nonneg hy6 hbr3n, mul_nonneg hy7 hy10,
              mul_nonneg hy7 hy11, mul_nonneg hy10 hbr1n, mul_nonneg hy10 hbr4n,
              mul_nonneg hy12 hbr0n, mul_nonneg hy12 hbr3n, mul_nonneg hy12 hbr4n]
    · have hbr1n : (0 : ℝ) ≤ x2 - (0) := by linarith
      rcases le_total x1 (0 : ℝ) with hbr5 | hbr5
      · have hbr5n : (0 : ℝ) ≤ 0 - x1 := by linarith
        rcases le_total y2 (0 : ℝ) with hbr6 | hbr6
        · have hbr6n : (0 : ℝ) ≤ 0 - y2 := by linarith
          linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hy5, mul_nonneg hx5 hx12,
            mul_nonneg hx5 hy5, mul_nonneg hx6 hx11, mul_nonneg hx6 hy7, mul_nonneg hx7 hy7,
            mul_nonneg hx10 hy4, mul_nonneg hx10 hy10, mul_nonneg hx10 hbr1n,
            mul_nonneg hx10 hbr6n, mul_nonneg hx11 hy11, mul_nonneg hx11 hy13,
            mul_nonneg hx12 hy13, mul_nonneg hx13 hy13, mul_nonneg hy0 hy7, mul_nonneg hy5 hy12,
            mul_nonneg hy5 hbr5n, mul_nonneg hy6 hy13, mul_nonneg hy7 hbr0n, mul_nonneg hy7 hbr6n,
            mul_nonneg hy12 hbr0n, mul_nonneg hbr0n hbr5n]
        · have hbr6n : (0 : ℝ) ≤ y2 - (0) := by linarith
          linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hy4, mul_nonneg hx4 hbr0n,
            mul_nonneg hx5 hbr6n, mul_nonneg hx6 hx12, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr5n,
            mul_nonneg hx7 hx11, mul_nonneg hx7 hy7, mul_nonneg hx7 hbr6n, mul_nonneg hx10 hx13,
            mul_nonneg hx10 hbr1n, mul_nonneg hx10 hbr5n, mul_nonneg hx11 hy10,
            mul_nonneg hx11 hbr1n, mul_nonneg hx12 hy11, mul_nonneg hx12 hy12, mul_nonneg hy5 hy10,
            mul_nonneg hy5 hbr1n, mul_nonneg hy6 hy11, mul_nonneg hy7 hy10, mul_nonneg hy7 hy11,
            mul_nonneg hy10 hbr6n, mul_nonneg hy12 hbr0n, mul_nonneg hbr1n hbr6n]
      · have hbr5n : (0 : ℝ) ≤ x1 - (0) := by linarith
        linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hx13, mul_nonneg hx4 hy4, mul_nonneg hx5 hy5,
          mul_nonneg hx5 hy7, mul_nonneg hx6 hy6, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7,
          mul_nonneg hx9 hbr0n, mul_nonneg hx10 hy6, mul_nonneg hx10 hbr1n, mul_nonneg hx11 hy11,
          mul_nonneg hx11 hbr1n, mul_nonneg hx11 hbr5n, mul_nonneg hx12 hy12, mul_nonneg hx13 hy13,
          mul_nonneg hy5 hbr1n, mul_nonneg hy6 hy13, mul_nonneg hy7 hy10, mul_nonneg hy7 hy11,
          mul_nonneg hy7 hbr1n, mul_nonneg hy12 hbr0n, mul_nonneg hy12 hbr5n,
          mul_nonneg hy13 hbr1n, mul_nonneg hbr1n hbr5n]
  · have hbr0n : (0 : ℝ) ≤ y1 - (0) := by linarith
    rcases le_total x2 (0 : ℝ) with hbr7 | hbr7
    · have hbr7n : (0 : ℝ) ≤ 0 - x2 := by linarith
      rcases le_total x1 (0 : ℝ) with hbr8 | hbr8
      · have hbr8n : (0 : ℝ) ≤ 0 - x1 := by linarith
        rcases le_total y2 (0 : ℝ) with hbr9 | hbr9
        · have hbr9n : (0 : ℝ) ≤ 0 - y2 := by linarith
          linarith [mul_nonneg hx1 hy9, mul_nonneg hx4 hx12, mul_nonneg hx5 hx12,
            mul_nonneg hx5 hy9, mul_nonneg hx6 hx13, mul_nonneg hx6 hy4, mul_nonneg hx6 hy6,
            mul_nonneg hx6 hbr8n, mul_nonneg hx6 hbr9n, mul_nonneg hx7 hx11, mul_nonneg hx7 hy7,
            mul_nonneg hx11 hy11, mul_nonneg hx12 hy11, mul_nonneg hx12 hy12,
            mul_nonneg hx12 hbr9n, mul_nonneg hx13 hy13, mul_nonneg hx13 hbr7n,
            mul_nonneg hy0 hbr7n, mul_nonneg hy2 hbr7n, mul_nonneg hy5 hy11, mul_nonneg hy6 hy9,
            mul_nonneg hy6 hbr7n, mul_nonneg hy7 hy9, mul_nonneg hy9 hbr8n, mul_nonneg hy13 hbr9n]
        · have hbr9n : (0 : ℝ) ≤ y2 - (0) := by linarith
          rcases le_total y2 (1 / 2 : ℝ) with hbr10 | hbr10
          · have hbr10n : (0 : ℝ) ≤ 1 / 2 - y2 := by linarith
            linarith [mul_nonneg hx5 hx12, mul_nonneg hx6 hx13, mul_nonneg hx6 hy6,
              mul_nonneg hx6 hbr0n, mul_nonneg hx6 hbr10n, mul_nonneg hx7 hx11, mul_nonneg hx7 hy4,
              mul_nonneg hx7 hy5, mul_nonneg hx7 hy7, mul_nonneg hx7 hbr7n, mul_nonneg hx9 hy4,
              mul_nonneg hx11 hy11, mul_nonneg hx12 hy11, mul_nonneg hx12 hy12,
              mul_nonneg hx12 hbr8n, mul_nonneg hx12 hbr10n, mul_nonneg hx13 hy11,
              mul_nonneg hy4 hy7, mul_nonneg hy4 hy13, mul_nonneg hy4 hbr9n, mul_nonneg hy5 hy11,
              mul_nonneg hy6 hy9, mul_nonneg hy7 hy11, mul_nonneg hy9 hbr8n, mul_nonneg hy9 hbr10n,
              mul_nonneg hbr7n hbr10n]
          · have hbr10n : (0 : ℝ) ≤ y2 - (1 / 2) := by linarith
            linarith [mul_nonneg hx4 hx7, mul_nonneg hx5 hx12, mul_nonneg hx5 hy4,
              mul_nonneg hx6 hx13, mul_nonneg hx7 hx11, mul_nonneg hx7 hy5, mul_nonneg hx7 hy7,
              mul_nonneg hx8 hy11, mul_nonneg hx9 hy4, mul_nonneg hx11 hy11, mul_nonneg hx12 hy10,
              mul_nonneg hx12 hy11, mul_nonneg hx13 hy11, mul_nonneg hx13 hbr10n,
              mul_nonneg hy4 hy6, mul_nonneg hy4 hy12, mul_nonneg hy4 hbr8n, mul_nonneg hy5 hy10,
              mul_nonneg hy6 hy11, mul_nonneg hy9 hbr8n, mul_nonneg hy10 hbr7n,
              mul_nonneg hy10 hbr9n, mul_nonneg hy10 hbr10n]
      · have hbr8n : (0 : ℝ) ≤ x1 - (0) := by linarith
        linarith [mul_nonneg hx4 hx13, mul_nonneg hx4 hy4, mul_nonneg hx4 hy10,
          mul_nonneg hx5 hx12, mul_nonneg hx5 hy5, mul_nonneg hx6 hx13, mul_nonneg hx7 hx11,
          mul_nonneg hx7 hy7, mul_nonneg hx7 hbr0n, mul_nonneg hx9 hbr8n, mul_nonneg hx11 hy11,
          mul_nonneg hx13 hy9, mul_nonneg hx13 hy11, mul_nonneg hx13 hy13, mul_nonneg hx13 hbr7n,
          mul_nonneg hy1 hy10, mul_nonneg hy4 hbr0n, mul_nonneg hy5 hy10, mul_nonneg hy6 hy11,
          mul_nonneg hy6 hbr8n, mul_nonneg hy7 hy11, mul_nonneg hy9 hy10, mul_nonneg hy10 hy13,
          mul_nonneg hy10 hbr7n, mul_nonneg hy12 hbr8n, mul_nonneg hbr0n hbr8n]
    · have hbr7n : (0 : ℝ) ≤ x2 - (0) := by linarith
      rcases le_total x0 (-1 / 2 : ℝ) with hbr11 | hbr11
      · have hbr11n : (0 : ℝ) ≤ -1 / 2 - x0 := by linarith
        rcases le_total y2 (0 : ℝ) with hbr12 | hbr12
        · have hbr12n : (0 : ℝ) ≤ 0 - y2 := by linarith
          linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hy9, mul_nonneg hx5 hy5,
            mul_nonneg hx6 hx9, mul_nonneg hx6 hy6, mul_nonneg hx7 hy5, mul_nonneg hx7 hy7,
            mul_nonneg hx7 hbr11n, mul_nonneg hx10 hy9, mul_nonneg hx10 hbr7n, mul_nonneg hx11 hy9,
            mul_nonneg hx12 hy13, mul_nonneg hx12 hbr0n, mul_nonneg hy5 hy11, mul_nonneg hy5 hbr7n,
            mul_nonneg hy6 hy9, mul_nonneg hy7 hy9, mul_nonneg hy7 hy11, mul_nonneg hy7 hbr7n,
            mul_nonneg hy9 hbr0n, mul_nonneg hy11 hbr11n, mul_nonneg hy13 hbr7n,
            mul_nonneg hy13 hbr12n, mul_nonneg hbr11n hbr12n]
        · have hbr12n : (0 : ℝ) ≤ y2 - (0) := by linarith
          linarith [mul_nonneg hx4 hx12, mul_nonneg hx4 hy9, mul_nonneg hx5 hx12,
            mul_nonneg hx6 hx9, mul_nonneg hx6 hx13, mul_nonneg hx6 hy6, mul_nonneg hx6 hbr0n,
            mul_nonneg hx6 hbr7n, mul_nonneg hx7 hx11, mul_nonneg hx7 hbr0n, mul_nonneg hx7 hbr12n,
            mul_nonneg hx11 hy4, mul_nonneg hx11 hy11, mul_nonneg hx12 hy11, mul_nonneg hx12 hy12,
            mul_nonneg hx12 hbr0n, mul_nonneg hy4 hbr12n, mul_nonneg hy5 hy11,
            mul_nonneg hy5 hbr7n, mul_nonneg hy6 hy9, mul_nonneg hy11 hbr11n,
            mul_nonneg hy13 hbr7n, mul_nonneg hbr7n hbr12n]
      · have hbr11n : (0 : ℝ) ≤ x0 - (-1 / 2) := by linarith
        rcases le_total x1 (0 : ℝ) with hbr13 | hbr13
        · have hbr13n : (0 : ℝ) ≤ 0 - x1 := by linarith
          linarith [mul_nonneg hx6 hx13, mul_nonneg hx6 hbr0n, mul_nonneg hx6 hbr13n,
            mul_nonneg hx10 hy4, mul_nonneg hx10 hy9, mul_nonneg hx10 hbr7n, mul_nonneg hx11 hx12,
            mul_nonneg hx11 hy9, mul_nonneg hx11 hy11, mul_nonneg hx11 hbr11n, mul_nonneg hx12 hy7,
            mul_nonneg hx12 hy12, mul_nonneg hx12 hy13, mul_nonneg hx12 hbr0n,
            mul_nonneg hx12 hbr11n, mul_nonneg hx12 hbr13n, mul_nonneg hx13 hy13,
            mul_nonneg hy4 hy5, mul_nonneg hy4 hy13, mul_nonneg hy5 hy11, mul_nonneg hy5 hbr7n,
            mul_nonneg hy5 hbr11n, mul_nonneg hy6 hy13, mul_nonneg hy7 hbr11n,
            mul_nonneg hy9 hbr0n, mul_nonneg hy13 hbr13n]
        · have hbr13n : (0 : ℝ) ≤ x1 - (0) := by linarith
          linarith [mul_nonneg hx9 hy5, mul_nonneg hx10 hx13, mul_nonneg hx10 hy4,
            mul_nonneg hx10 hy6, mul_nonneg hx11 hx13, mul_nonneg hx11 hy10, mul_nonneg hx11 hy11,
            mul_nonneg hx11 hbr7n, mul_nonneg hx11 hbr13n, mul_nonneg hx12 hy11,
            mul_nonneg hx12 hy13, mul_nonneg hx12 hbr11n, mul_nonneg hx13 hy13,
            mul_nonneg hx13 hbr13n, mul_nonneg hy4 hy13, mul_nonneg hy4 hbr11n,
            mul_nonneg hy5 hy10, mul_nonneg hy5 hbr7n, mul_nonneg hy5 hbr11n, mul_nonneg hy7 hy11,
            mul_nonneg hy7 hbr7n, mul_nonneg hy7 hbr11n, mul_nonneg hy9 hbr0n,
            mul_nonneg hbr0n hbr13n, mul_nonneg hbr7n hbr13n]
end Space.Cert

end Borsuk
end


section
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Dissecting the truncated octahedron into four small pieces

The truncated octahedron `T = {‖y‖₁ ≤ 3/2, yⱼ ≤ 13/15}` is covered by four pieces:

* the cap `A`: `y₀ + y₁ + y₂ ≥ 5/12` and all `yⱼ ≥ -7/24`;
* three sectors `Bⱼ`: `yⱼ` is a minimal coordinate, and (`y₀+y₁+y₂ ≤ 5/12` or
  `yⱼ ≤ -7/24`).

Covering is a pure case analysis.  Every piece has diameter at most
`173/100 < √3`: each sector splits into two convex cells, and all the required
squared-distance bounds are the machine-generated certificates of
`FormalConjectures/Wikipedia/Borsuk/Space/Certificates.lean` — the sectors `B₁, B₂` reuse the `B₀` certificates
with permuted coordinates, since all other constraints are symmetric.
-/

namespace Borsuk

open Metric Set Real

namespace Space

/-- The truncated octahedron. -/
def TruncOct : Set E3 :=
  {y | |y 0| + |y 1| + |y 2| ≤ 3 / 2 ∧ y 0 ≤ 13 / 15 ∧ y 1 ≤ 13 / 15 ∧ y 2 ≤ 13 / 15}

/-- The cap piece of the dissection. -/
def pieceA : Set E3 :=
  {y ∈ TruncOct | 5 / 12 ≤ y 0 + y 1 + y 2 ∧
    -(7 / 24) ≤ y 0 ∧ -(7 / 24) ≤ y 1 ∧ -(7 / 24) ≤ y 2}

/-- The sector piece around the first axis. -/
def pieceB0 : Set E3 :=
  {y ∈ TruncOct | y 0 ≤ y 1 ∧ y 0 ≤ y 2 ∧
    (y 0 + y 1 + y 2 ≤ 5 / 12 ∨ y 0 ≤ -(7 / 24))}

/-- The sector piece around the second axis. -/
def pieceB1 : Set E3 :=
  {y ∈ TruncOct | y 1 ≤ y 0 ∧ y 1 ≤ y 2 ∧
    (y 0 + y 1 + y 2 ≤ 5 / 12 ∨ y 1 ≤ -(7 / 24))}

/-- The sector piece around the third axis. -/
def pieceB2 : Set E3 :=
  {y ∈ TruncOct | y 2 ≤ y 0 ∧ y 2 ≤ y 1 ∧
    (y 0 + y 1 + y 2 ≤ 5 / 12 ∨ y 2 ≤ -(7 / 24))}

/-- The four pieces cover the truncated octahedron. -/

theorem truncOct_subset_union :
    TruncOct ⊆ pieceA ∪ pieceB0 ∪ pieceB1 ∪ pieceB2 := by
  intro y hy
  by_cases hw0 : y 0 ≤ -(7 / 24)
  · rcases le_total (y 0) (y 1) with h01 | h01
    · rcases le_total (y 0) (y 2) with h02 | h02
      · exact Or.inl (Or.inl (Or.inr ⟨hy, h01, h02, Or.inr hw0⟩))
      · exact Or.inr ⟨hy, by linarith, by linarith, Or.inr (by linarith)⟩
    · rcases le_total (y 1) (y 2) with h12 | h12
      · exact Or.inl (Or.inr ⟨hy, h01, h12, Or.inr (by linarith)⟩)
      · exact Or.inr ⟨hy, by linarith, h12, Or.inr (by linarith)⟩
  · by_cases hw1 : y 1 ≤ -(7 / 24)
    · rcases le_total (y 1) (y 2) with h12 | h12
      · exact Or.inl (Or.inr ⟨hy, by linarith, h12, Or.inr hw1⟩)
      · exact Or.inr ⟨hy, by linarith, h12, Or.inr (by linarith)⟩
    · by_cases hw2 : y 2 ≤ -(7 / 24)
      · exact Or.inr ⟨hy, by linarith, by linarith, Or.inr hw2⟩
      · by_cases hs : 5 / 12 ≤ y 0 + y 1 + y 2
        · exact Or.inl (Or.inl (Or.inl ⟨hy, hs, by linarith, by linarith, by linarith⟩))
        · rcases le_total (y 0) (y 1) with h01 | h01
          · rcases le_total (y 0) (y 2) with h02 | h02
            · exact Or.inl (Or.inl (Or.inr ⟨hy, h01, h02, Or.inl (by linarith)⟩))
            · exact Or.inr ⟨hy, by linarith, by linarith, Or.inl (by linarith)⟩
          · rcases le_total (y 1) (y 2) with h12 | h12
            · exact Or.inl (Or.inr ⟨hy, h01, h12, Or.inl (by linarith)⟩)
            · exact Or.inr ⟨hy, by linarith, h12, Or.inl (by linarith)⟩

/-- Convert a certified squared-distance bound into a distance bound. -/

private theorem dist_le_of_sq {x y : E3}
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 ≤ 149 / 50) :
    dist x y ≤ 173 / 100 := by
  have hd2 : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    rw [dist_eq_sqrt, Real.sq_sqrt (by positivity)]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- The cap piece has diameter at most `173/100`. -/

theorem dist_le_pieceA {x y : E3} (hx : x ∈ pieceA) (hy : y ∈ pieceA) :
    dist x y ≤ 173 / 100 := by
  obtain ⟨⟨hxl, hxt0, hxt1, hxt2⟩, hxs, hxw0, hxw1, hxw2⟩ := hx
  obtain ⟨⟨hyl, hyt0, hyt1, hyt2⟩, hys, hyw0, hyw1, hyw2⟩ := hy
  have ax0 := le_abs_self (x 0); have ax0' := neg_abs_le (x 0)
  have ax1 := le_abs_self (x 1); have ax1' := neg_abs_le (x 1)
  have ax2 := le_abs_self (x 2); have ax2' := neg_abs_le (x 2)
  have ay0 := le_abs_self (y 0); have ay0' := neg_abs_le (y 0)
  have ay1 := le_abs_self (y 1); have ay1' := neg_abs_le (y 1)
  have ay2 := le_abs_self (y 2); have ay2' := neg_abs_le (y 2)
  exact dist_le_of_sq (Cert.certAA (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

section SectorBounds

set_option maxHeartbeats 800000 in
-- the certificate applications carry 28 linarith side goals each
/-- Distance bound between points of the two cells of a sector, stated for permuted
coordinates `(a, b, c)` of `x` and `(d, e, f)` of `y` in which the sector axis comes
first.  The four cell combinations reduce to the three generated certificates. -/

private theorem sector_sq_bound (a b c d e f : ℝ)
    (hxl1 : a + b + c ≤ 3 / 2) (hxl2 : a + b - c ≤ 3 / 2) (hxl3 : a - b + c ≤ 3 / 2)
    (hxl4 : a - b - c ≤ 3 / 2) (hxl5 : -a + b + c ≤ 3 / 2) (hxl6 : -a + b - c ≤ 3 / 2)
    (hxl7 : -a - b + c ≤ 3 / 2) (hxl8 : -a - b - c ≤ 3 / 2)
    (_hxt0 : a ≤ 13 / 15) (hxt1 : b ≤ 13 / 15) (hxt2 : c ≤ 13 / 15)
    (hxm1 : a ≤ b) (hxm2 : a ≤ c) (hxor : a + b + c ≤ 5 / 12 ∨ a ≤ -(7 / 24))
    (hyl1 : d + e + f ≤ 3 / 2) (hyl2 : d + e - f ≤ 3 / 2) (hyl3 : d - e + f ≤ 3 / 2)
    (hyl4 : d - e - f ≤ 3 / 2) (hyl5 : -d + e + f ≤ 3 / 2) (hyl6 : -d + e - f ≤ 3 / 2)
    (hyl7 : -d - e + f ≤ 3 / 2) (hyl8 : -d - e - f ≤ 3 / 2)
    (_hyt0 : d ≤ 13 / 15) (hyt1 : e ≤ 13 / 15) (hyt2 : f ≤ 13 / 15)
    (hym1 : d ≤ e) (hym2 : d ≤ f) (hyor : d + e + f ≤ 5 / 12 ∨ d ≤ -(7 / 24)) :
    (a - d) ^ 2 + (b - e) ^ 2 + (c - f) ^ 2 ≤ 149 / 50 := by
  rcases hxor with hxc | hxc
  · rcases hyor with hyc | hyc
    · exact Cert.certC11 a b c d e f
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
    · exact Cert.certC12 a b c d e f
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
  · rcases hyor with hyc | hyc
    · have h := Cert.certC12 d e f a b c
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have e1 : (a - d) ^ 2 = (d - a) ^ 2 := by ring
      have e2 : (b - e) ^ 2 = (e - b) ^ 2 := by ring
      have e3 : (c - f) ^ 2 = (f - c) ^ 2 := by ring
      linarith [h]
    · exact Cert.certC22 a b c d e f
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)

/-- The first sector piece has diameter at most `173/100`. -/

theorem dist_le_pieceB0 {x y : E3} (hx : x ∈ pieceB0) (hy : y ∈ pieceB0) :
    dist x y ≤ 173 / 100 := by
  obtain ⟨⟨hxl, hxt0, hxt1, hxt2⟩, hxm1, hxm2, hxor⟩ := hx
  obtain ⟨⟨hyl, hyt0, hyt1, hyt2⟩, hym1, hym2, hyor⟩ := hy
  have ax0 := le_abs_self (x 0); have ax0' := neg_abs_le (x 0)
  have ax1 := le_abs_self (x 1); have ax1' := neg_abs_le (x 1)
  have ax2 := le_abs_self (x 2); have ax2' := neg_abs_le (x 2)
  have ay0 := le_abs_self (y 0); have ay0' := neg_abs_le (y 0)
  have ay1 := le_abs_self (y 1); have ay1' := neg_abs_le (y 1)
  have ay2 := le_abs_self (y 2); have ay2' := neg_abs_le (y 2)
  have h := sector_sq_bound (x 0) (x 1) (x 2) (y 0) (y 1) (y 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hxt0 hxt1 hxt2 hxm1 hxm2 hxor
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hyt0 hyt1 hyt2 hym1 hym2 hyor
  exact dist_le_of_sq h

/-- The second sector piece has diameter at most `173/100`. -/

theorem dist_le_pieceB1 {x y : E3} (hx : x ∈ pieceB1) (hy : y ∈ pieceB1) :
    dist x y ≤ 173 / 100 := by
  obtain ⟨⟨hxl, hxt0, hxt1, hxt2⟩, hxm1, hxm2, hxor⟩ := hx
  obtain ⟨⟨hyl, hyt0, hyt1, hyt2⟩, hym1, hym2, hyor⟩ := hy
  have ax0 := le_abs_self (x 0); have ax0' := neg_abs_le (x 0)
  have ax1 := le_abs_self (x 1); have ax1' := neg_abs_le (x 1)
  have ax2 := le_abs_self (x 2); have ax2' := neg_abs_le (x 2)
  have ay0 := le_abs_self (y 0); have ay0' := neg_abs_le (y 0)
  have ay1 := le_abs_self (y 1); have ay1' := neg_abs_le (y 1)
  have ay2 := le_abs_self (y 2); have ay2' := neg_abs_le (y 2)
  have h := sector_sq_bound (x 1) (x 0) (x 2) (y 1) (y 0) (y 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hxt1 hxt0 hxt2 hxm1 hxm2
    (hxor.imp (fun h => by linarith) (fun h => h))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hyt1 hyt0 hyt2 hym1 hym2
    (hyor.imp (fun h => by linarith) (fun h => h))
  apply dist_le_of_sq
  linarith [h]

/-- The third sector piece has diameter at most `173/100`. -/

theorem dist_le_pieceB2 {x y : E3} (hx : x ∈ pieceB2) (hy : y ∈ pieceB2) :
    dist x y ≤ 173 / 100 := by
  obtain ⟨⟨hxl, hxt0, hxt1, hxt2⟩, hxm1, hxm2, hxor⟩ := hx
  obtain ⟨⟨hyl, hyt0, hyt1, hyt2⟩, hym1, hym2, hyor⟩ := hy
  have ax0 := le_abs_self (x 0); have ax0' := neg_abs_le (x 0)
  have ax1 := le_abs_self (x 1); have ax1' := neg_abs_le (x 1)
  have ax2 := le_abs_self (x 2); have ax2' := neg_abs_le (x 2)
  have ay0 := le_abs_self (y 0); have ay0' := neg_abs_le (y 0)
  have ay1 := le_abs_self (y 1); have ay1' := neg_abs_le (y 1)
  have ay2 := le_abs_self (y 2); have ay2' := neg_abs_le (y 2)
  have h := sector_sq_bound (x 2) (x 0) (x 1) (y 2) (y 0) (y 1)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hxt2 hxt0 hxt1 hxm1 hxm2
    (hxor.imp (fun h => by linarith) (fun h => h))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hyt2 hyt0 hyt1 hym1 hym2
    (hyor.imp (fun h => by linarith) (fun h => h))
  apply dist_le_of_sq
  linarith [h]

end SectorBounds

/-- The bound `173/100` is strictly below `√3`. -/

theorem bound_lt_sqrt3 : (173 : ℝ) / 100 < Real.sqrt 3 := by
  have h : (173 : ℝ) / 100 = Real.sqrt ((173 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  apply Real.sqrt_lt_sqrt (by positivity)
  norm_num

end Space

end Borsuk
end


section
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-!
# Borsuk's conjecture in dimension three

`borsukConjecture_three`: every bounded subset of `ℝ³` with at least two points can be
divided into four parts of strictly smaller diameter (Eggleston 1955; the proof
formalised here follows the Gale–Grünbaum–Heppes cover method).

The pipeline: rescale to diameter `√3`; move the set into the regular octahedron of
width `√3` (`FormalConjectures/Wikipedia/Borsuk/Space/OctCover.lean`); reflect it into the truncated octahedron
(`FormalConjectures/Wikipedia/Borsuk/Space/Truncate.lean`); intersect with the four-piece dissection whose pieces
have diameter at most `173/100 < √3` (`FormalConjectures/Wikipedia/Borsuk/Space/Dissect.lean`).
-/

namespace Borsuk

open Metric Bornology Set Real
open scoped Pointwise ENNReal

namespace Space

/-- The truncated octahedron admits a four-piece Borsuk cover of anything inside it:
any set `K` inside `TruncOct` of diameter exactly `√3` has a Borsuk cover by four sets. -/

theorem hasBorsukCover_of_subset_truncOct {K : Set E3} (hKT : K ⊆ TruncOct)
    (hdiam : ediam K = ENNReal.ofReal (Real.sqrt 3)) : HasBorsukCover 4 K := by
  have hlt : ENNReal.ofReal (173 / 100) < ediam K := by
    rw [hdiam]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr bound_lt_sqrt3
  have hpiece : ∀ (P : Set E3), (∀ x ∈ P, ∀ y ∈ P, dist x y ≤ 173 / 100) →
      ediam (P ∩ K) < ediam K := by
    intro P hP
    refine lt_of_le_of_lt ?_ hlt
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hP x hx.1 y hy.1)
  refine ⟨![pieceA ∩ K, pieceB0 ∩ K, pieceB1 ∩ K, pieceB2 ∩ K], ?_, ?_⟩
  · intro y hy
    rcases truncOct_subset_union (hKT hy) with ((hA | hB0) | hB1) | hB2
    · exact mem_iUnion.mpr ⟨0, hA, hy⟩
    · exact mem_iUnion.mpr ⟨1, hB0, hy⟩
    · exact mem_iUnion.mpr ⟨2, hB1, hy⟩
    · exact mem_iUnion.mpr ⟨3, hB2, hy⟩
  · intro i
    fin_cases i
    · exact hpiece pieceA (fun x hx y hy => dist_le_pieceA hx hy)
    · exact hpiece pieceB0 (fun x hx y hy => dist_le_pieceB0 hx hy)
    · exact hpiece pieceB1 (fun x hx y hy => dist_le_pieceB1 hx hy)
    · exact hpiece pieceB2 (fun x hx y hy => dist_le_pieceB2 hx hy)

/-- **Borsuk's conjecture in dimension `3`** (Eggleston 1955, here via the
Gale–Grünbaum cover method): every bounded set in `ℝ³` with at least two points can be
divided into four parts of strictly smaller diameter. -/

theorem _root_.Borsuk.borsukConjecture_three : BorsukConjecture 3 := by
  intro s hbs hs
  -- the diameter is positive
  have hDpos : 0 < diam s := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hs
    have h1 : 0 < dist x y := dist_pos.mpr hxy
    have h2 : dist x y ≤ diam s := dist_le_diam_of_mem hbs hx hy
    linarith
  -- rescale to diameter √3
  set r : ℝ := Real.sqrt 3 / diam s with hrdef
  have hr : 0 < r := div_pos (Real.sqrt_pos_of_pos (by norm_num)) hDpos
  set s' : Set E3 := r • s with hs'def
  have hbs' : IsBounded s' := by
    obtain ⟨R, hR⟩ := hbs.subset_closedBall (0 : E3)
    apply (isBounded_closedBall (x := (0 : E3)) (r := r * R)).subset
    rintro y ⟨x, hx, rfl⟩
    have h1 := hR hx
    rw [mem_closedBall, dist_zero_right] at h1 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left h1 hr.le
  have hnt' : s'.Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hs
    exact ⟨r • x, smul_mem_smul_set hx, r • y, smul_mem_smul_set hy,
      fun h => hxy (smul_right_injective E3 hr.ne' h)⟩
  have hdiam' : diam s' = Real.sqrt 3 := by
    rw [hs'def, diam_smul₀, Real.norm_eq_abs, abs_of_pos hr, hrdef]
    field_simp
  -- position inside the truncated octahedron
  obtain ⟨e, he⟩ :=
    exists_truncated_position hbs' hnt'.nonempty (le_of_eq hdiam')
  set K : Set E3 := ⇑e '' s' with hKdef
  have hKT : K ⊆ TruncOct := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hl1, ht0, ht1, ht2⟩ := he x hx
    exact ⟨hl1, ht0, ht1, ht2⟩
  have hediamK : ediam K = ENNReal.ofReal (Real.sqrt 3) := by
    rw [hKdef, e.isometry.ediam_image, ← hdiam', diam,
      ENNReal.ofReal_toReal hbs'.ediam_ne_top]
  -- the four-piece cover, transported back
  have hK := hasBorsukCover_of_subset_truncOct hKT hediamK
  have hs'cov : HasBorsukCover 4 s' := by
    have h2 := hK.image e.symm
    have h3 : ⇑e.symm '' K = s' := by
      rw [hKdef, Set.image_image]
      simp
    rwa [h3] at h2
  have hcov := HasBorsukCover.smul (r := r⁻¹) (by positivity) hs'cov
  have hss : r⁻¹ • s' = s := by
    rw [hs'def, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rwa [hss] at hcov

end Space

end Borsuk
end


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Borsuk's Partition Theorem in `ℝ^3`:
    there exists `k ≤ C` such that every finite set of diameter `≤ 1` splits into `k` subsets of diameter `< 1`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ C ∧
    ∀ (n : ℕ) (P : Fin n → Fin 3 → ℝ),
      (∀ i j : Fin n, (∑ r : Fin 3, (P i r - P j r) ^ 2) ≤ 1) →
      ∃ col : Fin n → Fin k,
        ∀ i j : Fin n, col i = col j → (∑ r : Fin 3, (P i r - P j r) ^ 2) < 1

end SharpBounds

namespace SharpBounds

open scoped ENNReal

theorem target_bound : target_pred (4) := by
  classical
  refine ⟨4,by decide,by norm_num,?_⟩
  intro n P hdiam
  let f (i : Fin n) : Borsuk.Space.E3 := WithLp.toLp 2 (P i)
  let S := Set.range f
  have hdist (i j : Fin n) :
      dist (f i) (f j) = Real.sqrt (∑ r : Fin 3, (P i r-P j r)^2) := by
    rw [Borsuk.Space.dist_eq_sqrt,Fin.sum_univ_three]
  by_cases hS : S.Nontrivial
  · have hB : Bornology.IsBounded S := (Set.finite_range f).isBounded
    obtain ⟨cover,hcov,hsmall⟩ := Borsuk.borsukConjecture_three S hB hS
    have hcap : Metric.ediam S ≤ ENNReal.ofReal 1 := by
      apply Metric.ediam_le
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      rw [edist_dist,hdist]
      exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by norm_num)).mpr
        (by simpa using hdiam i j))
    have hcolor (i : Fin n) : ∃ k : Fin 4, f i ∈ cover k :=
      Set.mem_iUnion.mp (hcov (Set.mem_range_self i))
    choose col hcol using hcolor
    refine ⟨col,fun i j heq => ?_⟩
    have hj := hcol j
    rw [← heq] at hj
    have hdist' := (Metric.edist_le_ediam_of_mem (hcol i) hj).trans_lt ((hsmall (col i)).trans_le hcap)
    rw [edist_dist,hdist,ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)] at hdist'
    have hnonneg : 0 ≤ ∑ r : Fin 3, (P i r-P j r)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa using (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mp hdist'
  · refine ⟨fun _ => 0,fun i j _ => ?_⟩
    have hsame : f i = f j := (Set.not_nontrivial_iff.mp hS)
      (Set.mem_range_self i) (Set.mem_range_self j)
    have hp : P i = P j := by
      exact congrArg (WithLp.ofLp : Borsuk.Space.E3 → Fin 3 → ℝ) hsame
    simp [hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
