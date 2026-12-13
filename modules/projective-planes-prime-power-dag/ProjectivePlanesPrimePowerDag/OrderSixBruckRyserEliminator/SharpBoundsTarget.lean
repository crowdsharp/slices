import ProjectivePlanesPrimePowerDag.Specs
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Block
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ProjectivePlanesPrimePowerDag.OrderSixBruckRyserEliminator

/-
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, Claude (AI assistant)
-/
/-
Adapted from karlesmarin/formalizations at d241d1dc9c35f48fd2421960840abf7f45cc054e.
Ported the quadratic-form and arithmetic lemmas to Lean v4.36.0 and replaced the geometric adapter with the locked order-six incidence matrix.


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

open Matrix

/-! ### Part B: extension of finite families of isometries on `ι → ℚ` (Witt-style) -/

section Extension

variable {ι κ : Type*} [Fintype ι]

/-- Reflection of `ι → ℚ` in the hyperplane orthogonal to `d` (identity when `d = 0`). -/
private noncomputable def refl (d x : ι → ℚ) : ι → ℚ :=
  if d = 0 then x else x - (2 * (x ⬝ᵥ d) / (d ⬝ᵥ d)) • d

private lemma refl_dot (d x y : ι → ℚ) : refl d x ⬝ᵥ refl d y = x ⬝ᵥ y := by
  unfold refl
  split_ifs with h
  · rfl
  · have hd : d ⬝ᵥ d ≠ 0 := fun h0 => h (dotProduct_self_eq_zero.mp h0)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm d y]
    field_simp
    ring

private lemma refl_fix (d x : ι → ℚ) (h : x ⬝ᵥ d = 0) : refl d x = x := by
  unfold refl
  split_ifs <;> simp [h]

/-- Finite families with equal Gram matrices are related by an isometry of `ι → ℚ`. -/
theorem exists_isometry (s : List κ) (u v : κ → ι → ℚ)
    (h : ∀ a ∈ s, ∀ b ∈ s, u a ⬝ᵥ u b = v a ⬝ᵥ v b) :
    ∃ O : (ι → ℚ) → (ι → ℚ), (∀ x y, O x ⬝ᵥ O y = x ⬝ᵥ y) ∧ ∀ a ∈ s, O (u a) = v a := by
  induction s with
  | nil => exact ⟨id, fun _ _ => rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨O', hO'1, hO'2⟩ := ih (fun b hb c hc => h b (List.mem_cons_of_mem _ hb) c
      (List.mem_cons_of_mem _ hc))
    set x := O' (u a) with hx
    set d := x - v a with hd
    have hxx : x ⬝ᵥ x = v a ⬝ᵥ v a := by
      rw [hx, hO'1]; exact h a (List.mem_cons_self) a (List.mem_cons_self)
    have horth : ∀ b ∈ s, v b ⬝ᵥ d = 0 := by
      intro b hb
      have h1 : O' (u b) = v b := hO'2 b hb
      have h2 := h a (List.mem_cons_self) b (List.mem_cons_of_mem _ hb)
      have e1 : O' (u b) ⬝ᵥ x = u b ⬝ᵥ u a := by rw [hx, hO'1]
      rw [h1, dotProduct_comm (u b), h2, dotProduct_comm] at e1
      rw [hd, dotProduct_sub, dotProduct_comm (v b) x, e1, dotProduct_comm (v a) (v b), sub_self]
    refine ⟨fun z => refl d (O' z), fun z w => by rw [refl_dot, hO'1], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · show refl d x = v b
      unfold refl
      split_ifs with h0
      · rw [hd] at h0; exact sub_eq_zero.mp h0
      · have hdd : d ⬝ᵥ d = 2 * (x ⬝ᵥ d) := by
          have : d ⬝ᵥ d = x ⬝ᵥ x - 2 * (x ⬝ᵥ v b) + v b ⬝ᵥ v b := by
            rw [hd]
            simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (v b) x]
            ring
          have h3 : x ⬝ᵥ d = x ⬝ᵥ x - x ⬝ᵥ v b := by rw [hd, dotProduct_sub]
          rw [this, h3, hxx]; ring
        have hd0 : d ⬝ᵥ d ≠ 0 := fun h0' => h0 (dotProduct_self_eq_zero.mp h0')
        have : 2 * (x ⬝ᵥ d) / (d ⬝ᵥ d) = 1 := by
          rw [hdd] at hd0 ⊢; exact div_self hd0
        rw [this, one_smul, hd]; abel
    · show refl d (O' (u b)) = v b
      rw [hO'2 b hb]
      exact refl_fix d _ (horth b hb)

end Extension

/-! ### Part C: Euler's four-square similarity on `ι → ℚ` when `4 ∣ card ι` -/

section Euler

/-- Left multiplication by the quaternion `a + bi + cj + dk` as a rational `4 × 4` matrix. -/
private def eulerMat (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

private lemma eulerMat_mul_transpose (a b c d : ℚ) :
    eulerMat a b c d * (eulerMat a b c d)ᵀ = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma eulerMat_transpose_mul (a b c d : ℚ) :
    (eulerMat a b c d)ᵀ * eulerMat a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eulerMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- A rational similarity of ratio `n` on `ι → ℚ`, as soon as `n` is a sum of four squares
and `4 ∣ card ι`. -/
private lemma exists_similarity {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (h4 : 4 ∣ Fintype.card ι) :
    ∃ M : Matrix ι ι ℚ, M * Mᵀ = (n : ℚ) • 1 ∧ Mᵀ * M = (n : ℚ) • 1 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares n
  obtain ⟨k, hk⟩ := h4
  let e : ι ≃ Fin 4 × Fin k := Fintype.equivOfCardEq (by simp [hk])
  have hn : ((a : ℚ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) = n := by exact_mod_cast habcd
  have key : ∀ B C : Matrix (Fin 4) (Fin 4) ℚ, B * C = (n : ℚ) • 1 →
      ((Matrix.blockDiagonal fun _ : Fin k => B).submatrix e e) *
        ((Matrix.blockDiagonal fun _ : Fin k => C).submatrix e e) = (n : ℚ) • 1 := by
    intro B C hBC
    rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    simp only [hBC]
    show (Matrix.blockDiagonal ((n : ℚ) • (1 : Fin k → Matrix (Fin 4) (Fin 4) ℚ))).submatrix e e
      = _
    rw [Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  refine ⟨(Matrix.blockDiagonal fun _ : Fin k => eulerMat a b c d).submatrix e e, ?_, ?_⟩
  · rw [Matrix.transpose_submatrix, Matrix.blockDiagonal_transpose]
    exact key _ _ (by rw [eulerMat_mul_transpose, hn])
  · rw [Matrix.transpose_submatrix, Matrix.blockDiagonal_transpose]
    exact key _ _ (by rw [eulerMat_transpose_mul, hn])

private lemma sim_dot {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ} {n : ℚ}
    (h : Mᵀ * M = n • 1) (x y : ι → ℚ) : (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = n * (x ⬝ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]

private lemma adj_dot {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ) (p g : ι → ℚ) :
    (Mᵀ *ᵥ p) ⬝ᵥ g = p ⬝ᵥ (M *ᵥ g) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- **Algebraic core.** Let `u a` and `g a` be families in `ι → ℚ`, with `4 ∣ card ι`, such that
the Gram matrix of `u` is `n` times that of `g`, and let `ε` be a unit vector orthogonal to all
`u a`. Then some vector of squared norm `n` is orthogonal to all `g a`. -/
theorem exists_orthogonal_vector {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (n : ℕ) (h4 : 4 ∣ Fintype.card ι) (u g : κ → ι → ℚ) (ε : ι → ℚ)
    (hG : ∀ a b, u a ⬝ᵥ u b = n * (g a ⬝ᵥ g b)) (hε : ∀ a, ε ⬝ᵥ u a = 0)
    (hε1 : ε ⬝ᵥ ε = 1) :
    ∃ r : ι → ℚ, (∀ a, r ⬝ᵥ g a = 0) ∧ r ⬝ᵥ r = n := by
  obtain ⟨M, hM1, hM2⟩ := exists_similarity (ι := ι) n h4
  obtain ⟨O, hO1, hO2⟩ := exists_isometry (Finset.univ : Finset κ).toList u (fun a => M *ᵥ g a)
    (fun a _ b _ => by rw [hG, sim_dot hM2])
  have hO2' : ∀ a, O (u a) = M *ᵥ g a := fun a => hO2 a (by simp)
  refine ⟨Mᵀ *ᵥ O ε, fun a => ?_, ?_⟩
  · rw [adj_dot, ← hO2' a, hO1, hε]
  · rw [sim_dot (M := Mᵀ) (n := (n : ℚ)) (by rw [transpose_transpose, hM1]), hO1, hε1, mul_one]

end Euler

/-! ### Part A: `n = d² + v c²` over `ℚ` with `v ≡ 1 (mod q)` forces even valuations -/

section Arithmetic

private lemma even_padicValNat_of_sq_add {q v : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (hv : (v : ZMod q) = 1) :
    ∀ N : ℕ, ∀ A B : ℤ, (N : ℤ) = A ^ 2 + v * B ^ 2 → N ≠ 0 → Even (multiplicity q N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A B h hN
  by_cases hqN : q ∣ N
  · have h0 : (A : ZMod q) ^ 2 + (B : ZMod q) ^ 2 = 0 := by
      have h1 := congrArg (Int.cast : ℤ → ZMod q) h
      push_cast at h1
      rw [hv, (ZMod.natCast_eq_zero_iff N q).mpr hqN] at h1
      linear_combination -h1
    have hB : (B : ZMod q) = 0 := by
      by_contra hB
      have hsq : IsSquare (-1 : ZMod q) := ⟨(A : ZMod q) / B, by
        field_simp
        linear_combination -h0⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hq3
    have hA : (A : ZMod q) = 0 := by
      rw [hB] at h0
      simpa using h0
    obtain ⟨A', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A q).mp hA
    obtain ⟨B', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd B q).mp hB
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    have hdvd : q ^ 2 ∣ N := by
      have : ((q ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := ⟨A' ^ 2 + v * B' ^ 2, by rw [h]; push_cast; ring⟩
      exact_mod_cast this
    obtain ⟨N', rfl⟩ := hdvd
    have hN' : N' ≠ 0 := fun h0 => hN (by simp [h0])
    have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
    have hlt : N' < q ^ 2 * N' := by
      have : 1 < q ^ 2 := by nlinarith
      have : 0 < N' := Nat.pos_of_ne_zero hN'
      nlinarith
    have hN'eq : (N' : ℤ) = A' ^ 2 + v * B' ^ 2 := by
      have : ((q : ℤ) ^ 2) * N' = (q : ℤ) ^ 2 * (A' ^ 2 + v * B' ^ 2) := by
        push_cast at h; rw [h]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hq0) this
    have := ih N' hlt A' B' hN'eq hN'
    rw [Nat.multiplicity_mul (pow_ne_zero 2 (Fact.out : q.Prime).ne_zero) hN',
      Nat.multiplicity_prime_pow]
    exact (even_two).add this
  · rw [multiplicity_eq_zero_of_not_dvd hqN]
    exact Even.zero

/-- If `n = d² + (n² + n + 1) c²` with `c d` rational, then `n` is a sum of two squares. -/
theorem exists_sq_add_sq_of_rat (n : ℕ) (c d : ℚ)
    (h : (n : ℚ) = d ^ 2 + ((n : ℚ) ^ 2 + n + 1) * c ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, rfl⟩
  rw [Nat.eq_sq_add_sq_iff]
  simp only [Nat.padicValNat_def]
  intro q hq hq3
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hqn : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hv : (((n ^ 2 + n + 1 : ℕ)) : ZMod q) = 1 := by
    have : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).mpr hqn
    push_cast
    rw [this]; ring
  set s : ℕ := c.den * d.den with hsdef
  have hs : 0 < s := Nat.mul_pos c.den_pos d.den_pos
  have hdq : d = d.num / d.den := (Rat.num_div_den d).symm
  have hcq : c = c.num / c.den := (Rat.num_div_den c).symm
  have hdd : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_nz
  have hcd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  have hA : ((d.num * c.den : ℤ) : ℚ) = d * s := by
    rw [hsdef]; push_cast
    nth_rewrite 2 [hdq]
    field_simp
  have hB : ((c.num * d.den : ℤ) : ℚ) = c * s := by
    rw [hsdef]; push_cast
    nth_rewrite 2 [hcq]
    field_simp
  have key : ((n * s ^ 2 : ℕ) : ℤ) = (d.num * c.den) ^ 2 + ((n ^ 2 + n + 1 : ℕ) : ℤ) *
      (c.num * d.den) ^ 2 := by
    have : ((n * s ^ 2 : ℕ) : ℚ) = ((d.num * c.den : ℤ) : ℚ) ^ 2 +
        (((n ^ 2 + n + 1 : ℕ) : ℤ) : ℚ) * ((c.num * d.den : ℤ) : ℚ) ^ 2 := by
      rw [hA, hB]
      push_cast
      linear_combination (s : ℚ) ^ 2 * h
    exact_mod_cast this
  have hne : n * s ^ 2 ≠ 0 := by positivity
  have hev := even_padicValNat_of_sq_add hq3 hv (n * s ^ 2) _ _ key hne
  rw [Nat.multiplicity_mul hn.ne' (pow_ne_zero 2 hs.ne'), Nat.multiplicity_pow s 2] at hev
  exact (Nat.even_add.mp hev).mpr (even_two_mul _)

end Arithmetic
theorem order_six_bruck_ryser_ok : ProjectivePlanesPrimePowerDag.Specs.OrderSixBruckRyserEliminatorSpec := by
  classical
  intro h
  obtain ⟨M, binary, degree, meet⟩ := h
  let A (i j : Fin 43) : ℚ := M i j
  have count (i k : Fin 43) : (∑ j : Fin 43, A i j * A k j) = if i = k then 7 else 1 := by
    by_cases hik : i = k
    · subst k
      rw [ite_eq_left (show i = i from rfl)]
      have hd : (∑ j : Fin 43, A i j) = 7 := by
        dsimp [A]
        exact_mod_cast degree i
      rw [← hd]
      apply Finset.sum_congr rfl
      intro j _
      rcases binary i j with hj | hj <;> simp [A, hj]
    · rw [ite_eq_right hik]
      dsimp [A]
      exact_mod_cast meet i k hik
  let g : Fin 43 × Fin 43 → Fin 43 ⊕ Unit → ℚ := fun p =>
    Pi.single (Sum.inl p.1) 1 - Pi.single (Sum.inl p.2) 1
  let u : Fin 43 × Fin 43 → Fin 43 ⊕ Unit → ℚ := fun p =>
    Sum.elim (fun j => A p.1 j - A p.2 j) (fun _ => 0)
  let ε : Fin 43 ⊕ Unit → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hε (p : Fin 43 × Fin 43) : ε ⬝ᵥ u p = 0 := by
    simp [dotProduct, Fintype.sum_sum_type, ε, u]
  have hε1 : ε ⬝ᵥ ε = 1 := by
    simp [dotProduct, Fintype.sum_sum_type, ε]
  have hG (a b : Fin 43 × Fin 43) : u a ⬝ᵥ u b = (6 : ℚ) * (g a ⬝ᵥ g b) := by
    have hu : u a ⬝ᵥ u b =
        (∑ j : Fin 43, A a.1 j * A b.1 j) - (∑ j : Fin 43, A a.1 j * A b.2 j) -
        (∑ j : Fin 43, A a.2 j * A b.1 j) + (∑ j : Fin 43, A a.2 j * A b.2 j) := by
      simp only [dotProduct, Fintype.sum_sum_type, u, Sum.elim_inl, Sum.elim_inr,
        mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hg : g a ⬝ᵥ g b = (if a.1 = b.1 then (1 : ℚ) else 0) - (if a.1 = b.2 then 1 else 0)
        - (if a.2 = b.1 then 1 else 0) + (if a.2 = b.2 then 1 else 0) := by
      simp [g, dotProduct_sub, Pi.single_apply]
      simp only [@eq_comm _ b.1 a.1, @eq_comm _ b.1 a.2, @eq_comm _ b.2 a.1, @eq_comm _ b.2 a.2]
      ring
    rw [hu, hg, count, count, count, count]
    split_ifs <;> norm_num
  have h4 : 4 ∣ Fintype.card (Fin 43 ⊕ Unit) := by norm_num
  obtain ⟨r, horth, hnorm⟩ := exists_orthogonal_vector (ι := Fin 43 ⊕ Unit) 6 h4 u g ε
    (by simpa using hG) hε hε1
  let c := r (Sum.inl (0 : Fin 43))
  let d := r (Sum.inr ())
  have hconst (j : Fin 43) : r (Sum.inl j) = c := by
    have hw := horth (j, 0)
    simpa [g, dotProduct_sub, dotProduct_single, c, sub_eq_zero] using hw
  have hs : r ⬝ᵥ r = 43 * c^2 + d^2 := by
    simp only [dotProduct, Fintype.sum_sum_type, hconst, d]
    simp [← sq]
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_of_rat 6 c d (by
    norm_num
    rw [hnorm] at hs
    norm_num at hs
    linarith)
  have ha : a ≤ 2 := by nlinarith
  have hb : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> norm_num at hab

end ProjectivePlanesPrimePowerDag.OrderSixBruckRyserEliminator
