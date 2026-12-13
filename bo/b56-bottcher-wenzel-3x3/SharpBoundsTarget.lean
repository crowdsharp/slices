import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Adapted from @tmarkovich's proof in Left to Solve PR #141891,
commit d46a992d99f866b7d786aeae58dfb8bbf5f7fcae.
https://github.com/lefttosolve2/open-math-agents/pull/141891
The nonnegative-weight argument is retained and specialized to the undeformed
commutator, then transferred to real matrices. Imports and proofs were adapted
for Mathlib on Lean v4.36.0. Distributed under Apache-2.0 (text below).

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

namespace QBW
open Matrix

variable {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]

/-- squared Frobenius norm -/
def F (M : Matrix m n ℂ) : ℝ := (trace (Mᴴ * M)).re

/-- real Frobenius inner product -/
def R (M N : Matrix m n ℂ) : ℝ := (trace (Mᴴ * N)).re

lemma trace_eq_sum (M N : Matrix m n ℂ) :
    trace (Mᴴ * N) = ∑ j, ∑ i, star (M i j) * N i j := by
  simp [trace, Matrix.mul_apply]

lemma F_eq_sum (M : Matrix m n ℂ) : F M = ∑ j, ∑ i, ‖M i j‖ ^ 2 := by
  unfold F
  rw [trace_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

lemma F_nonneg (M : Matrix m n ℂ) : 0 ≤ F M := by
  rw [F_eq_sum]; positivity

lemma F_eq_zero {M : Matrix m n ℂ} (h : F M = 0) : M = 0 := by
  rw [F_eq_sum] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h j (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 i (Finset.mem_univ _)
  simpa using h2

lemma F_conjT (M : Matrix m n ℂ) : F Mᴴ = F M := by
  rw [F_eq_sum, F_eq_sum, Finset.sum_comm]
  simp

lemma R_self (M : Matrix m n ℂ) : R M M = F M := rfl

lemma R_comm (M N : Matrix m n ℂ) : R M N = R N M := by
  unfold R
  have : trace (Mᴴ * N) = star (trace (Nᴴ * M)) := by
    rw [← trace_conjTranspose]; simp
  rw [this]; simp

lemma R_add_right (M N K : Matrix m n ℂ) : R M (N + K) = R M N + R M K := by
  simp [R, Matrix.mul_add]
lemma R_add_left (M N K : Matrix m n ℂ) : R (M + N) K = R M K + R N K := by
  simp [R, Matrix.add_mul]

lemma F_add (M N : Matrix m n ℂ) : F (M + N) = F M + F N + 2 * R M N := by
  have h := R_comm M N
  unfold F R at *
  simp [Matrix.add_mul, Matrix.mul_add]
  linarith

lemma F_smul (c : ℂ) (M : Matrix m n ℂ) : F (c • M) = ‖c‖ ^ 2 * F M := by
  simp only [F_eq_sum, Finset.mul_sum]
  simp [mul_pow]

lemma F_rsmul (c : ℝ) (M : Matrix m n ℂ) : F ((c : ℂ) • M) = c ^ 2 * F M := by
  rw [F_smul]; simp

lemma F_neg (M : Matrix m n ℂ) : F (-M) = F M := by
  have := F_smul (-1) M
  simpa using this

lemma R_smul_right (c : ℂ) (M N : Matrix m n ℂ) : R M (c • N) = (c * trace (Mᴴ * N)).re := by
  simp [R]

lemma F_mul_le (M : Matrix l m ℂ) (N : Matrix m n ℂ) : F (M * N) ≤ F M * F N := by
  have key : ∀ i j, ‖(M * N) i j‖ ^ 2 ≤ (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖N k j‖ ^ 2 := by
    intro i j
    rw [Matrix.mul_apply]
    have h1 : ‖∑ k, M i k * N k j‖ ≤ ∑ k, ‖M i k‖ * ‖N k j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp
    calc ‖∑ k, M i k * N k j‖ ^ 2 ≤ (∑ k, ‖M i k‖ * ‖N k j‖) ^ 2 := by
          gcongr
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [F_eq_sum, F_eq_sum, F_eq_sum]
  calc ∑ j, ∑ i, ‖(M * N) i j‖ ^ 2 ≤ ∑ j, ∑ i, (∑ k, ‖M i k‖ ^ 2) * ∑ k, ‖N k j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => key i j
    _ = (∑ j, ∑ i, ‖M i j‖ ^ 2) * ∑ j, ∑ i, ‖N i j‖ ^ 2 := by
        rw [Finset.sum_comm (f := fun j i => ‖M i j‖ ^ 2), Finset.sum_mul, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]

/-- Cauchy-Schwarz for the Frobenius inner product -/
lemma trace_sq_le (M N : Matrix m n ℂ) : ‖trace (Mᴴ * N)‖ ^ 2 ≤ F M * F N := by
  rw [trace_eq_sum, F_eq_sum, F_eq_sum]
  simp only [← Fintype.sum_prod_type']
  have h1 : ‖∑ x : n × m, star (M x.2 x.1) * N x.2 x.1‖ ≤ ∑ x : n × m, ‖M x.2 x.1‖ * ‖N x.2 x.1‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  calc _ ≤ (∑ x : n × m, ‖M x.2 x.1‖ * ‖N x.2 x.1‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma R_le (M N : Matrix m n ℂ) : R M N ^ 2 ≤ F M * F N := by
  refine le_trans ?_ (trace_sq_le M N)
  unfold R
  exact (sq_abs _).symm.le.trans (by gcongr; exact Complex.abs_re_le_norm _)

variable [DecidableEq m] [DecidableEq n]

/-- Pythagoras on the left -/
lemma pyth_left (v : Matrix m Unit ℂ) (hv : vᴴ * v = 1) (M : Matrix m n ℂ) :
    F M = F (vᴴ * M) + F ((1 - v * vᴴ) * M) := by
  have h : Mᴴ * M = (vᴴ * M)ᴴ * (vᴴ * M) + ((1 - v * vᴴ) * M)ᴴ * ((1 - v * vᴴ) * M) := by
    have hp : (1 - v * vᴴ) * (1 - v * vᴴ) = 1 - v * vᴴ := by
      have : v * vᴴ * (v * vᴴ) = v * vᴴ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul]
      simp [Matrix.mul_sub, Matrix.sub_mul, this]
    have hh : (1 - v * vᴴ)ᴴ = 1 - v * vᴴ := by simp
    rw [conjTranspose_mul, conjTranspose_mul, hh]
    have : Mᴴ * (1 - v * vᴴ) * ((1 - v * vᴴ) * M) = Mᴴ * ((1 - v * vᴴ) * (1 - v * vᴴ)) * M := by
      simp only [Matrix.mul_assoc]
    rw [this, hp]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  unfold F
  rw [h]; simp

lemma pyth_right (v : Matrix n Unit ℂ) (hv : vᴴ * v = 1) (M : Matrix m n ℂ) :
    F M = F (M * v) + F (M * (1 - v * vᴴ)) := by
  have h := pyth_left v hv Mᴴ
  rw [F_conjT] at h
  rw [h, ← F_conjT (M * v), ← F_conjT (M * (1 - v * vᴴ))]
  simp

end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_star (M N : Matrix ι ι ℂ) : trace (Mᴴ * N) = star (trace (Nᴴ * M)) := by
  rw [← trace_conjTranspose]; simp

structure Frame (B : Matrix ι ι ℂ) (v u : Matrix ι Unit ℂ) (s : ℝ) : Prop where
  hv : vᴴ * v = 1
  hu : uᴴ * u = 1
  hBv : B * v = (s : ℂ) • u
  hBu : Bᴴ * u = (s : ℂ) • v

namespace Frame
variable {B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ}

lemma huB (h : Frame B v u s) : uᴴ * B = (s : ℂ) • vᴴ := by
  have := congrArg conjTranspose h.hBu
  simpa using this

lemma huB' (h : Frame B v u s) : uᴴ * (B - (s : ℂ) • (u * vᴴ)) = 0 := by
  classical
  rw [Matrix.mul_sub, h.huB, Matrix.mul_smul, ← Matrix.mul_assoc, h.hu, Matrix.one_mul, sub_self]

lemma hB'v (h : Frame B v u s) : (B - (s : ℂ) • (u * vᴴ)) * v = 0 := by
  rw [Matrix.sub_mul, h.hBv, Matrix.smul_mul, Matrix.mul_assoc, h.hv, Matrix.mul_one, sub_self]

lemma B_right (h : Frame B v u s) : B * (1 - v * vᴴ) = B - (s : ℂ) • (u * vᴴ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.hBv, Matrix.smul_mul]

lemma B_left (h : Frame B v u s) : (1 - u * uᴴ) * B = B - (s : ℂ) • (u * vᴴ) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.huB, Matrix.mul_smul]

lemma F_B' (h : Frame B v u s) : F (B - (s : ℂ) • (u * vᴴ)) = F B - s ^ 2 := by
  have h1 := pyth_right v h.hv B
  rw [h.B_right, h.hBv, F_rsmul] at h1
  have : F u = 1 := by simp [F, h.hu]
  rw [this] at h1; linarith

end Frame

lemma F_one_of {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : F v = 1 := by simp [F, hv]

lemma proj_mul {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : vᴴ * (1 - v * vᴴ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hv, Matrix.one_mul, sub_self]

lemma mul_proj {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : (1 - v * vᴴ) * v = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hv, Matrix.mul_one, sub_self]

lemma F_smul_unit (c : ℂ) {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) : F (c • v) = ‖c‖ ^ 2 := by
  rw [F_smul, F_one_of hv, mul_one]

lemma F_col_mul_unit (y : Matrix ι Unit ℂ) {v : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) :
    F (y * vᴴ) = F y := by
  unfold F
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc vᴴ, hv, Matrix.one_mul, Matrix.trace_mul_comm]

set_option maxHeartbeats 1600000 in
/-- the certificate lemma -/
theorem cert {A B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ} (h : Frame B v u s)
    (hB : F B = 1) (T : ℝ) (hT : T = 1 - s ^ 2) (hT2 : T < 1 / 2) (lam mu : ℝ)
    (N : Matrix ι ι ℂ) (w : Matrix ι Unit ℂ) (k : ℂ) (tau rho : ℝ) (j : ℂ)
    (huw : uᴴ * w = 0)
    (hJv : ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) * v = (tau : ℂ) • u +
      k • ((T : ℂ) • w - (B - (s : ℂ) • (u * vᴴ)) * ((B - (s : ℂ) • (u * vᴴ))ᴴ * w)))
    (hJu : uᴴ * ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) = j • vᴴ)
    (hstar : 0 ≤ 2 * rho * tau - (1 - 2 * T) - rho ^ 2 * (F N / 2 +
      ‖k‖ ^ 2 * (T * F w - F ((B - (s : ℂ) • (u * vᴴ))ᴴ * w)) +
      F ((1 - u * uᴴ) * ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) * (1 - v * vᴴ)) / (1 - 2 * T))) :
    0 ≤ F A - F (B * A) - F (A * B) + 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) := by
  set J := (mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B) with hJ
  set B' := B - (s : ℂ) • (u * vᴴ) with hB'
  set H := (1 - u * uᴴ) * J * (1 - v * vᴴ) with hH
  set Z := (lam : ℂ) • (B * A) + (mu : ℂ) • (A * B) with hZ
  set a := vᴴ * A with ha
  set y := (1 - v * vᴴ) * A * u with hy
  set X := (1 - v * vᴴ) * A * (1 - u * uᴴ) with hX
  set al := a * (1 - u * uᴴ) with hal
  have FB' : F B' = T := by rw [hB', h.F_B', hB, hT]
  have hvy : vᴴ * y = 0 := by
    rw [hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul h.hv]; simp
  have hvX : vᴴ * X = 0 := by
    rw [hX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj_mul h.hv]; simp
  have hXu : X * u = 0 := by rw [hX, Matrix.mul_assoc, mul_proj h.hu, Matrix.mul_zero]
  have halu : al * u = 0 := by rw [hal, Matrix.mul_assoc, mul_proj h.hu, Matrix.mul_zero]
  have hBeq : B = B' + (s : ℂ) • (u * vᴴ) := by rw [hB']; abel
  have hBy : B * y = B' * y := by
    rw [hBeq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hvy]; simp
  have hBX : B * X = B' * X := by
    rw [hBeq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, hvX]; simp
  have hXB : X * B = X * B' := by
    rw [hBeq, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hXu]; simp
  -- costs
  have c1 : F A = F a + F y + F X := by
    rw [pyth_left v h.hv A, pyth_right u h.hu ((1 - v * vᴴ) * A)]; ring
  have c2 : F (B * A) = s ^ 2 * F a + F (B' * y) + F (B' * X) := by
    rw [pyth_left u h.hu (B * A), pyth_right u h.hu ((1 - u * uᴴ) * (B * A))]
    have e1 : uᴴ * (B * A) = (s : ℂ) • a := by rw [← Matrix.mul_assoc, h.huB, Matrix.smul_mul]
    have e0 : (1 - u * uᴴ) * (B * A) = B' * ((1 - v * vᴴ) * A) := by
      rw [← Matrix.mul_assoc, h.B_left, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, h.hB'v, Matrix.zero_mul, sub_zero]
    rw [e1, F_rsmul, e0, Matrix.mul_assoc B', Matrix.mul_assoc B']
    rw [← hy, ← hX, add_assoc]
  have c3 : F (A * B) = F (a * B) + s ^ 2 * F y + F (X * B') := by
    rw [pyth_left v h.hv (A * B), pyth_right v h.hv ((1 - v * vᴴ) * (A * B))]
    have e1 : vᴴ * (A * B) = a * B := by rw [← Matrix.mul_assoc]
    have e2 : (1 - v * vᴴ) * (A * B) * v = (s : ℂ) • y := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h.hBv, Matrix.mul_smul, Matrix.mul_smul, hy,
        Matrix.mul_assoc]
    have e3 : (1 - v * vᴴ) * (A * B) * (1 - v * vᴴ) = X * B' := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h.B_right, hX, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.sub_mul 1 (u * uᴴ), Matrix.one_mul, Matrix.mul_assoc u, h.huB', Matrix.mul_zero, sub_zero]
    rw [e1, e2, e3, F_rsmul, add_assoc]
  have c4 : F a = F (a * u) + F al := pyth_right u h.hu a
  have c5 : F (a * B) = s ^ 2 * F (a * u) + F (al * B') := by
    rw [pyth_right v h.hv (a * B)]
    have e1 : a * B * v = (s : ℂ) • (a * u) := by rw [Matrix.mul_assoc, h.hBv, Matrix.mul_smul]
    have e2 : a * B * (1 - v * vᴴ) = al * B' := by
      rw [Matrix.mul_assoc a B, h.B_right, hal, Matrix.mul_assoc a, Matrix.sub_mul 1 (u * uᴴ),
        Matrix.one_mul, Matrix.mul_assoc u, h.huB', Matrix.mul_zero, sub_zero]
    rw [e1, e2, F_rsmul]
  have b1 : F (B' * X) ≤ T * F X := by rw [← FB']; exact F_mul_le _ _
  have b2 : F (X * B') ≤ T * F X := by rw [← FB', mul_comm]; exact F_mul_le _ _
  have b3 : F (B' * y) ≤ T * F y := by rw [← FB']; exact F_mul_le _ _
  -- the linear functional
  set ze := trace (a * u) with hze
  have hzeF : F (a * u) = ‖ze‖ ^ 2 := by
    rw [F_eq_sum, hze]; simp [trace]
  have hAdec : A = v * a + y * uᴴ + X := by
    rw [ha, hy, hX]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hXdec : X = (1 - v * vᴴ) * X * (1 - u * uᴴ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc v, hvX, Matrix.mul_zero, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hXu, Matrix.zero_mul, sub_zero]
  set ph := k • ((T : ℂ) • w - B' * (B'ᴴ * w)) with hph
  have huph : uᴴ * ph = 0 := by
    rw [hph, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, huw, ← Matrix.mul_assoc, h.huB']
    simp
  have haph : a * ph = al * ph := by
    rw [hal, Matrix.mul_assoc a, Matrix.sub_mul 1 (u * uᴴ), Matrix.one_mul, Matrix.mul_assoc u, huph]; simp
  have t1 : trace (Nᴴ * Z) = (tau : ℂ) * ze + trace (al * ph) + trace (X * H) := by
    have e1 : trace (Nᴴ * Z) = trace (A * J) := by
      rw [hZ, hJ]
      simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul]
      rw [← Matrix.mul_assoc Nᴴ B A, Matrix.trace_mul_comm (Nᴴ * B) A,
        Matrix.trace_mul_comm Nᴴ (A * B), Matrix.mul_assoc A B, add_comm]
    have e2 : trace (A * J) = trace (a * (J * v)) + trace ((uᴴ * J) * y) + trace (X * J) := by
      conv_lhs => rw [hAdec]
      rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.mul_assoc v,
        Matrix.trace_mul_comm v, Matrix.mul_assoc y, Matrix.trace_mul_comm y, Matrix.mul_assoc a]
    have e3 : trace (X * J) = trace (X * H) := by
      conv_lhs => rw [hXdec]
      rw [hH, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [e1, e2, e3, hJu, hJv, Matrix.smul_mul, hvy, Matrix.mul_add, haph, Matrix.mul_smul,
      trace_add, trace_smul]
    simp [hze]
  set z : ℂ := (rho : ℂ) * ze with hz
  have hznorm : ‖z‖ ^ 2 = rho ^ 2 * ‖ze‖ ^ 2 := by rw [hz, norm_mul, mul_pow]; simp
  have q1 : 0 ≤ 4 * F Z - 4 * (star z * trace (Nᴴ * Z)).re + ‖z‖ ^ 2 * F N := by
    have := F_nonneg ((2 : ℂ) • Z + (-z) • N)
    rw [F_add, F_smul, F_smul, R_smul_right] at this
    have e : trace (((2 : ℂ) • Z)ᴴ * N) = 2 * star (trace (Nᴴ * Z)) := by
      rw [trace_star]; simp
    rw [e] at this
    have e2 : (-z * (2 * star (trace (Nᴴ * Z)))).re = -2 * (star z * trace (Nᴴ * Z)).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.neg_re, Complex.conj_re, Complex.conj_im,
        Complex.neg_im, Complex.mul_im]
      simp; ring
    rw [e2] at this
    simp at this ⊢
    linarith
  have hc : 0 < 1 - 2 * T := by linarith
  have q2 : 0 ≤ (1 - 2 * T) * F X + 2 * (star z * trace (X * H)).re + ‖z‖ ^ 2 * (F H / (1 - 2 * T)) := by
    have := F_nonneg (((1 - 2 * T : ℝ) : ℂ) • X + z • Hᴴ)
    rw [F_add, F_rsmul, F_smul, R_smul_right, F_conjT] at this
    have e : trace ((((1 - 2 * T : ℝ) : ℂ) • X)ᴴ * Hᴴ) = ((1 - 2 * T : ℝ) : ℂ) * star (trace (X * H)) := by
      rw [← trace_conjTranspose, conjTranspose_mul X H, Matrix.trace_mul_comm Hᴴ, conjTranspose_smul,
        Matrix.smul_mul, trace_smul]
      simp
    rw [e] at this
    have e2 : (z * (((1 - 2 * T : ℝ) : ℂ) * star (trace (X * H)))).re =
        (1 - 2 * T) * (star z * trace (X * H)).re := by
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e2] at this
    have e3 : (1 - 2 * T) * F X + 2 * (star z * trace (X * H)).re + ‖z‖ ^ 2 * (F H / (1 - 2 * T)) =
      ((1 - 2 * T) ^ 2 * F X + ‖z‖ ^ 2 * F H + 2 * ((1 - 2 * T) * (star z * trace (X * H)).re)) / (1 - 2 * T) := by
      field_simp; ring
    rw [e3]; positivity
  have q3 : 0 ≤ T * F al - F (al * B') + 2 * (star z * trace (al * ph)).re +
      ‖z‖ ^ 2 * (‖k‖ ^ 2 * (T * F w - F (B'ᴴ * w))) := by
    set c : ℂ := z * star k with hcdef
    have i1 : F ((al + c • wᴴ) * B') ≤ T * F (al + c • wᴴ) := by
      rw [← FB', mul_comm]; exact F_mul_le _ _
    rw [Matrix.add_mul, Matrix.smul_mul, F_add, F_add, F_smul, F_smul, R_smul_right, R_smul_right,
      F_conjT] at i1
    have i2 : F (wᴴ * B') = F (B'ᴴ * w) := by rw [← F_conjT (wᴴ * B')]; simp
    have i3 : ‖c‖ ^ 2 = ‖z‖ ^ 2 * ‖k‖ ^ 2 := by rw [hcdef, norm_mul, mul_pow]; simp
    have i4 : trace (alᴴ * wᴴ) = star (trace (al * w)) := by
      rw [← trace_conjTranspose, conjTranspose_mul al w, Matrix.trace_mul_comm wᴴ]
    have i5 : trace ((al * B')ᴴ * (wᴴ * B')) = star (trace (al * (B' * (B'ᴴ * w)))) := by
      rw [← trace_conjTranspose]
      have e : (al * (B' * (B'ᴴ * w)))ᴴ = (wᴴ * B') * (al * B')ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [e, Matrix.trace_mul_comm (wᴴ * B')]
    rw [i2, i3, i4, i5] at i1
    have i6 : trace (al * ph) = k * ((T : ℂ) * trace (al * w) - trace (al * (B' * (B'ᴴ * w)))) := by
      rw [hph, Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul]
      simp
    rw [i6]
    have i7 : (star z * (k * ((T : ℂ) * trace (al * w) - trace (al * (B' * (B'ᴴ * w)))))).re =
        T * (c * star (trace (al * w))).re - (c * star (trace (al * (B' * (B'ᴴ * w))))).re := by
      rw [hcdef]
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [i7]
    linarith
  -- assemble
  have t2 : (star z * trace (Nᴴ * Z)).re = rho * tau * ‖ze‖ ^ 2 + (star z * trace (al * ph)).re +
      (star z * trace (X * H)).re := by
    rw [t1, mul_add, mul_add, Complex.add_re, Complex.add_re]
    congr 2
    rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
    ring
  have fin : 0 ≤ ‖ze‖ ^ 2 * (2 * rho * tau - (1 - 2 * T) - rho ^ 2 * (F N / 2 +
      ‖k‖ ^ 2 * (T * F w - F (B'ᴴ * w)) + F H / (1 - 2 * T))) := mul_nonneg (by positivity) hstar
  rw [c1, c2, c3, c4, c5, hzeF]
  rw [t2] at q1
  rw [hznorm] at q1 q2 q3
  have hs : s ^ 2 = 1 - T := by linarith
  rw [hs]
  clear_value z ze H X y al a ph Z B' J
  linarith [q1, q2, q3, fin, b1, b2, b3]

end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma unit_eq (M : Matrix Unit Unit ℂ) : M = trace M • (1 : Matrix Unit Unit ℂ) := by
  ext i j; simp [trace]

lemma self_mul (r : Matrix ι Unit ℂ) : rᴴ * r = (F r : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  rw [unit_eq (rᴴ * r)]
  congr 1
  rw [trace_eq_sum, F_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

/-- decomposition of `u` along `v` -/
lemma exists_g {v u : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) (hu : uᴴ * u = 1) :
    (u = trace (vᴴ * u) • v) ∨ ∃ (g : Matrix ι Unit ℂ) (t : ℝ), 0 < t ∧ gᴴ * g = 1 ∧ vᴴ * g = 0 ∧
      u = trace (vᴴ * u) • v + (t : ℂ) • g ∧ ‖trace (vᴴ * u)‖ ^ 2 + t ^ 2 = 1 := by
  set c := trace (vᴴ * u) with hc
  set r := u - c • v with hr
  have hvu : vᴴ * u = c • (1 : Matrix Unit Unit ℂ) := unit_eq _
  have hvr : vᴴ * r = 0 := by
    rw [hr, Matrix.mul_sub, Matrix.mul_smul, hv, hvu, sub_self]
  have hur : u = c • v + r := by rw [hr]; abel
  have hF : F u = ‖c‖ ^ 2 + F r := by
    rw [hur, F_add, F_smul, F_one_of hv, mul_one]
    have : R (c • v) r = 0 := by
      unfold R; rw [conjTranspose_smul, Matrix.smul_mul, hvr]; simp
    rw [this]; ring
  rw [F_one_of hu] at hF
  rcases eq_or_lt_of_le (F_nonneg r) with h0 | h0
  · left
    have := F_eq_zero h0.symm
    rw [hur, this, add_zero]
  · right
    set t := Real.sqrt (F r) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have ht2 : t ^ 2 = F r := Real.sq_sqrt h0.le
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    refine ⟨((t⁻¹ : ℝ) : ℂ) • r, t, ht0, ?_, ?_, ?_, ?_⟩
    · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, self_mul, smul_smul, smul_smul]
      have : star ((t⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ) * (F r : ℂ) = 1 := by
        rw [← ht2]; simp; field_simp
      rw [this, one_smul]
    · rw [Matrix.mul_smul, hvr, smul_zero]
    · rw [smul_smul]
      have : (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
      rw [this, one_smul]; exact hur
    · rw [ht2]; linarith

lemma exists_N {v u : Matrix ι Unit ℂ} (hv : vᴴ * v = 1) (hu : uᴴ * u = 1) :
    ∃ N : Matrix ι ι ℂ, Nᴴ = N ∧ N * v = v ∧ N * u = u ∧ F N ≤ 2 := by
  rcases exists_g hv hu with h | ⟨g, t, ht, hg, hvg, hug, -⟩
  · refine ⟨v * vᴴ, by simp, by rw [Matrix.mul_assoc, hv, Matrix.mul_one], ?_, ?_⟩
    · rw [h, Matrix.mul_smul, Matrix.mul_assoc, hv, Matrix.mul_one]
    · rw [F_col_mul_unit v hv, F_one_of hv]; norm_num
  · have hgv : gᴴ * v = 0 := by
      have := congrArg conjTranspose hvg; simpa using this
    have n1 : (v * vᴴ + g * gᴴ) * v = v := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hv, hgv]; simp
    have n2 : (v * vᴴ + g * gᴴ) * g = g := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hg, hvg]; simp
    refine ⟨v * vᴴ + g * gᴴ, by simp, n1, ?_, ?_⟩
    · rw [hug, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, n1, n2]
    · rw [F_add, F_col_mul_unit v hv, F_col_mul_unit g hg, F_one_of hv, F_one_of hg]
      have : R (v * vᴴ) (g * gᴴ) = 0 := by
        unfold R
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ, hvg]; simp
      rw [this]; norm_num

theorem pos_case {A B : Matrix ι ι ℂ} {v u : Matrix ι Unit ℂ} {s : ℝ} (h : Frame B v u s)
    (hs : 0 < s) (hB : F B = 1) (hT2 : 1 - s ^ 2 < 1 / 2) (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hlm : lam + mu = 1) :
    0 ≤ F A - F (B * A) - F (A * B) + 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) := by
  obtain ⟨N, hN, hNv, hNu, hFN⟩ := exists_N h.hv h.hu
  have hvN : vᴴ * N = vᴴ := by
    have := congrArg conjTranspose hNv; rwa [conjTranspose_mul, hN] at this
  have huN : uᴴ * N = uᴴ := by
    have := congrArg conjTranspose hNu; rwa [conjTranspose_mul, hN] at this
  have hlmc : (mu : ℂ) + (lam : ℂ) = 1 := by rw [add_comm]; exact_mod_cast hlm
  set T := 1 - s ^ 2 with hT
  have hc : 0 < 1 - 2 * T := by linarith
  set H := (1 - u * uᴴ) * ((mu : ℂ) • (B * Nᴴ) + (lam : ℂ) • (Nᴴ * B)) * (1 - v * vᴴ) with hH
  set B' := B - (s : ℂ) • (u * vᴴ) with hB'
  have FB' : F B' = T := by rw [hB', h.F_B', hB]
  have hH2 : H = (mu : ℂ) • (B' * (N * (1 - v * vᴴ))) + (lam : ℂ) • (((1 - u * uᴴ) * N) * B') := by
    rw [hH, hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, ← Matrix.mul_assoc, h.B_left, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - u * uᴴ) N,
      Matrix.mul_assoc _ B, h.B_right]
  have g1 : F (N * (1 - v * vᴴ)) ≤ 1 := by
    have := pyth_right v h.hv N
    rw [hNv, F_one_of h.hv] at this; linarith
  have g2 : F ((1 - u * uᴴ) * N) ≤ 1 := by
    have := pyth_left u h.hu N
    rw [huN, F_conjT, F_one_of h.hu] at this; linarith
  have hT0 : 0 ≤ T := FB' ▸ F_nonneg _
  have f1 : F (B' * (N * (1 - v * vᴴ))) ≤ T := by
    calc _ ≤ F B' * F (N * (1 - v * vᴴ)) := F_mul_le _ _
      _ ≤ T * 1 := by rw [FB']; gcongr
      _ = T := mul_one _
  have f2 : F (((1 - u * uᴴ) * N) * B') ≤ T := by
    calc _ ≤ F ((1 - u * uᴴ) * N) * F B' := F_mul_le _ _
      _ ≤ 1 * T := by rw [FB']; gcongr
      _ = T := one_mul _
  have hFH : F H ≤ T := by
    set M1 := B' * (N * (1 - v * vᴴ))
    set M2 := ((1 - u * uᴴ) * N) * B'
    have k1 := F_nonneg (M1 + (-1 : ℂ) • M2)
    rw [F_add, F_smul, R_smul_right] at k1
    rw [hH2, F_add, F_rsmul, F_rsmul, R_smul_right]
    have e1 : (-1 * trace (M1ᴴ * M2)).re = - R M1 M2 := by simp [R]
    have e2 : ((lam : ℂ) * trace (((mu : ℂ) • M1)ᴴ * M2)).re = lam * mu * R M1 M2 := by
      simp [R]; ring
    rw [e1] at k1; rw [e2]
    simp at k1
    have hmu : mu = 1 - lam := by linarith
    have hp : 0 ≤ lam * mu := mul_nonneg hl hm
    subst hmu
    nlinarith [mul_nonneg hl (sub_nonneg.2 f2), mul_nonneg hm (sub_nonneg.2 f1), mul_nonneg hp (sub_nonneg.2 k1)]
  have hs2 : s ^ 2 = 1 - T := by rw [hT]; ring
  refine cert h hB T hT hT2 lam mu N 0 0 s ((1 - 2 * T) / s) s (by simp) ?_ ?_ ?_
  · rw [hN, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hNv,
      h.hBv, Matrix.mul_smul, hNu, smul_smul, smul_smul, ← add_smul, ← add_mul, hlmc]
    simp
  · rw [hN, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      huN, h.huB, Matrix.smul_mul, hvN, smul_smul, smul_smul, ← add_smul, ← add_mul, hlmc, one_mul]
  · have e : 2 * ((1 - 2 * T) / s) * s - (1 - 2 * T) - ((1 - 2 * T) / s) ^ 2 * (F N / 2 +
      ‖(0 : ℂ)‖ ^ 2 * (T * F (0 : Matrix ι Unit ℂ) - F (B'ᴴ * (0 : Matrix ι Unit ℂ))) + F H / (1 - 2 * T)) =
      ((1 - 2 * T) / s ^ 2) * (s ^ 2 - ((1 - 2 * T) * (F N / 2) + F H)) := by
      have hsn := hs.ne'
      simp only [norm_zero]
      field_simp
      ring
    rw [e]
    apply mul_nonneg (by positivity)
    rw [hs2]
    nlinarith

end QBW

namespace QBW
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma F_mul_le_of {σ : ℝ} {B : Matrix ι ι ℂ} (h : ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ σ * F y) (A : Matrix ι ι ℂ) :
    F (B * A) ≤ σ * F A := by
  have hcol : ∀ M : Matrix ι ι ℂ, F M = ∑ j, F (Matrix.of fun i (_ : Unit) => M i j) := by
    intro M
    rw [F_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F_eq_sum]; simp
  rw [hcol (B * A), hcol A, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := h (Matrix.of fun i (_ : Unit) => A i j)
  have e : (B * (Matrix.of fun i (_ : Unit) => A i j)) = (Matrix.of fun i (_ : Unit) => (B * A) i j) := by
    ext i k; simp [Matrix.mul_apply]
  rwa [e] at this

lemma exists_diag (B : Matrix ι ι ℂ) : ∃ (U : Matrix ι ι ℂ) (d : ι → ℝ), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Bᴴ * B = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := by
  have hH : (Bᴴ * B).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  refine ⟨(hH.eigenvectorUnitary : Matrix ι ι ℂ), hH.eigenvalues, ?_, ?_, ?_⟩
  · have := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  · have := hH.eigenvectorUnitary.2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this

lemma exists_top [Nonempty ι] (B : Matrix ι ι ℂ) : ∃ (v : Matrix ι Unit ℂ) (σ : ℝ), vᴴ * v = 1 ∧
    Bᴴ * (B * v) = (σ : ℂ) • v ∧ ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ σ * F y := by
  obtain ⟨U, dd, hUU, hUU', hsp⟩ := exists_diag B
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ dd Finset.univ_nonempty
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι Unit ℂ, E = Matrix.of fun i _ => if i = i0 then 1 else 0 := ⟨_, rfl⟩
  have hEE : Eᴴ * E = 1 := by
    ext a b; simp [Matrix.mul_apply, hE]
  have hdE : diagonal (fun i => (dd i : ℂ)) * E = (dd i0 : ℂ) • E := by
    ext i k
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, hE, smul_eq_mul, Matrix.of_apply]
    split_ifs with h
    · rw [h]
    · simp
  refine ⟨U * E, dd i0, ?_, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hEE]
  · rw [← Matrix.mul_assoc, hsp, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, Matrix.mul_assoc, hdE,
      Matrix.mul_smul]
  · intro y
    set z := Uᴴ * y with hz
    have hFz : F z = F y := by
      unfold F
      rw [hz, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU', Matrix.one_mul]
    have h1 : F (B * y) = ∑ i, dd i * ‖z i ()‖ ^ 2 := by
      have e1 : (B * y)ᴴ * (B * y) = zᴴ * (diagonal (fun i => (dd i : ℂ)) * z) := by
        have : (B * y)ᴴ * (B * y) = yᴴ * (Bᴴ * B) * y := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        rw [this, hsp, hz, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      unfold F
      rw [e1, trace_eq_sum, Complex.re_sum]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diagonal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    have h2 : F z = ∑ i, ‖z i ()‖ ^ 2 := by rw [F_eq_sum]; simp
    rw [h1, ← hFz, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ _)) (by positivity)

lemma op_conj {σ : ℝ} {B : Matrix ι ι ℂ} (hσ : 0 ≤ σ) (h : ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ σ * F y)
    (y : Matrix ι Unit ℂ) : F (Bᴴ * y) ≤ σ * F y := by
  have h1 : F (Bᴴ * y) = R y (B * (Bᴴ * y)) := by
    unfold F R; rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 := R_le y (B * (Bᴴ * y))
  have h3 := h (Bᴴ * y)
  rw [← h1] at h2
  have h4 : F (Bᴴ * y) ^ 2 ≤ F y * (σ * F (Bᴴ * y)) := h2.trans (mul_le_mul_of_nonneg_left h3 (F_nonneg _))
  rcases eq_or_lt_of_le (F_nonneg (Bᴴ * y)) with h0 | h0
  · rw [← h0]; exact mul_nonneg hσ (F_nonneg _)
  · nlinarith

/-- a frame from a top singular vector -/
lemma exists_frame [Nonempty ι] (B : Matrix ι ι ℂ) (hB : F B = 1) : ∃ (v u : Matrix ι Unit ℂ) (s : ℝ), 0 < s ∧
    Frame B v u s ∧ ∀ y : Matrix ι Unit ℂ, F (B * y) ≤ s ^ 2 * F y := by
  obtain ⟨v, σ, hv, hσv, hσ⟩ := exists_top B
  have hσ0 : 0 < σ := by
    have := F_mul_le_of hσ 1
    rw [Matrix.mul_one, hB] at this
    by_contra hcon
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) (F_nonneg (1 : Matrix ι ι ℂ))
    linarith
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ0
  have hs2 : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ0.le
  set s := Real.sqrt σ with hsdef
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hσc : (σ : ℂ) = (s : ℂ) * s := by rw [← hs2]; push_cast; ring
  refine ⟨v, ((s⁻¹ : ℝ) : ℂ) • (B * v), s, hs, ⟨hv, ?_, ?_, ?_⟩, ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_mul, Matrix.mul_assoc, hσv,
      Matrix.mul_smul, hv, smul_smul, smul_smul]
    have : star ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * (σ : ℂ) = 1 := by
      rw [hσc]; simp; field_simp
    rw [this, one_smul]
  · rw [smul_smul]
    have : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
    rw [this, one_smul]
  · rw [Matrix.mul_smul, hσv, smul_smul]
    have : ((s⁻¹ : ℝ) : ℂ) * (σ : ℂ) = s := by rw [hσc]; push_cast; field_simp
    rw [this]
  · intro y; rw [hs2]; exact hσ y

theorem Phi_pos [Nonempty ι] {A B : Matrix ι ι ℂ} (hA : F A = 1) (hB : F B = 1) (lam mu : ℝ) (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hlm : lam + mu = 1) :
    F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) ≤ 1 := by
  obtain ⟨v, u, s, hs, hfr, hop⟩ := exists_frame B hB
  rcases lt_or_ge (1 - s ^ 2) (1 / 2) with h | h
  · have := pos_case (A := A) hfr hs hB h lam mu hl hm hlm
    rw [hA] at this; linarith
  · have h1 := F_mul_le_of hop A
    have h2 : F (A * B) ≤ s ^ 2 * F A := by
      have := F_mul_le_of (op_conj (by positivity) hop) Aᴴ
      rwa [← conjTranspose_mul, F_conjT, F_conjT] at this
    have h3 := F_nonneg ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B))
    rw [hA] at h1 h2
    linarith

theorem Phi_pos_hom [Nonempty ι] (A B : Matrix ι ι ℂ) (lam mu : ℝ) (hlm : lam + mu = 1)
    (hl : 0 ≤ lam) (hm : 0 ≤ mu) :
    F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) ≤ F A * F B := by
  have unit : ∀ A B : Matrix ι ι ℂ, F A = 1 → F B = 1 →
      F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) ≤ 1 := by
    intro A B hA hB
    exact Phi_pos hA hB lam mu hl hm hlm
  have z : ∀ M : Matrix ι ι ℂ, F M = 0 → M = 0 := fun M => F_eq_zero
  have hF0 : F (0 : Matrix ι ι ℂ) = 0 := by simp [F]
  rcases eq_or_lt_of_le (F_nonneg A) with hA | hA
  · have hA0 := z A hA.symm
    subst hA0; simp [hF0]
  rcases eq_or_lt_of_le (F_nonneg B) with hB | hB
  · have hB0 := z B hB.symm
    subst hB0; simp [hF0]
  set α := (Real.sqrt (F A))⁻¹ with hα
  set β := (Real.sqrt (F B))⁻¹ with hβ
  have hα2 : α ^ 2 * F A = 1 := by rw [hα, inv_pow, Real.sq_sqrt hA.le]; field_simp
  have hβ2 : β ^ 2 * F B = 1 := by rw [hβ, inv_pow, Real.sq_sqrt hB.le]; field_simp
  have key := unit ((α : ℂ) • A) ((β : ℂ) • B) (by rw [F_rsmul, hα2]) (by rw [F_rsmul, hβ2])
  have e1 : (β : ℂ) • B * (α : ℂ) • A = ((α * β : ℝ) : ℂ) • (B * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rw [mul_comm]
  have e2 : (α : ℂ) • A * (β : ℂ) • B = ((α * β : ℝ) : ℂ) • (A * B) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rfl
  rw [e1, e2, smul_comm _ (((α * β : ℝ) : ℂ)), smul_comm _ (((α * β : ℝ) : ℂ)), ← smul_add, F_rsmul, F_rsmul, F_rsmul] at key
  set W := F (B * A) + F (A * B) - 2 * F ((lam : ℂ) • (B * A) + (mu : ℂ) • (A * B)) with hW
  have hab : (α * β) ^ 2 * (F A * F B) = 1 := by
    rw [mul_pow]; calc α ^ 2 * β ^ 2 * (F A * F B) = (α ^ 2 * F A) * (β ^ 2 * F B) := by ring
      _ = 1 := by rw [hα2, hβ2]; norm_num
  have key2 : (α * β) ^ 2 * W ≤ (α * β) ^ 2 * (F A * F B) := by rw [hab, hW]; linarith
  have hpos : 0 < (α * β) ^ 2 := by
    have := mul_pos hA hB
    by_contra hcon
    have h0 : (α * β) ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (sq_nonneg _)
    rw [h0] at hab; norm_num at hab
  exact le_of_mul_le_mul_left key2 hpos

theorem undeformed [Nonempty ι] (A B : Matrix ι ι ℂ) :
    F (A*B-B*A) ≤ 2 * F A * F B := by
  have h := Phi_pos_hom B A (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hneg (X Y : Matrix ι ι ℂ) : R X (-Y) = -R X Y := by
    simp [R,Matrix.mul_neg,trace_neg]
  have hrel (X Y : Matrix ι ι ℂ) :
      F (X-Y) = 2 * (F X + F Y - 2 * F (((1/2 : ℝ) : ℂ) • X + ((1/2 : ℝ) : ℂ) • Y)) := by
    rw [sub_eq_add_neg,F_add,F_neg,hneg,← smul_add,F_rsmul,F_add]
    ring
  rw [hrel]
  linarith only [h, show F B * F A = F A * F B by ring]

end QBW


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Böttcher–Wenzel Commutator Inequality (`3×3`):
    `‖A B - B A‖_F² ≤ C · ‖A‖_F² · ‖B‖_F²` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
    (∑ i : Fin 3, ∑ j : Fin 3, ((A * B - B * A) i j) ^ 2) ≤
      C * (∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2) * (∑ i : Fin 3, ∑ j : Fin 3, (B i j) ^ 2)

end SharpBounds

namespace SharpBounds

private def complexify : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.ofRealHom.mapMatrix

private theorem complexify_norm (M : Matrix (Fin 3) (Fin 3) ℝ) :
    QBW.F (complexify M) = ∑ i : Fin 3, ∑ j : Fin 3, (M i j) ^ 2 := by
  rw [QBW.F_eq_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change ‖((M i j : ℝ) : ℂ)‖ ^ 2 = (M i j)^2
  rw [Complex.norm_real]
  exact sq_abs (M i j)

theorem target_bound : target_pred (2 : ℝ) := by
  intro A B
  have h := QBW.undeformed (complexify A) (complexify B)
  rw [← map_mul, ← map_mul, ← map_sub, complexify_norm, complexify_norm, complexify_norm] at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
