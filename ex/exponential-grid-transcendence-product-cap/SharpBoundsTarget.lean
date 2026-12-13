import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Classical six-exponentials proof adapted from Shawn Krisman's StrongSix project.
https://github.com/telaviv/strong-six-exponentials/tree/b7f16499df6fa26840c72c1af0121f2ac4a159b5
The sections below retain the original Apache 2.0 notices.
Adaptations inline the classical dependency closure and port it to Lean and Mathlib 4.36.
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
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Basic definitions: logarithms of algebraic numbers and the space `L̃`

* `StrongSix.logAlg` : the set `𝓛 = {ℓ ∈ ℂ | exp ℓ is algebraic}` of logarithms of (nonzero)
  algebraic numbers. It is a `ℚ`-vector subspace of `ℂ` (proved later).
* `StrongSix.LTilde` : the `ℚ̄`-vector space `L̃` spanned by `1` and `𝓛`, i.e. the numbers
  `β₀ + β₁ ℓ₁ + ⋯ + βₙ ℓₙ` with `βᵢ` algebraic and `ℓᵢ ∈ 𝓛`.

Main statements (proved in later files):
* `StrongSix.SixExponentials` (Lang 1966, Ramachandra 1968),
* `StrongSix.StrongSixExponentials` (Roy 1992), with `ℚ̄`-linear independence hypotheses.
-/

open Complex

namespace StrongSix

/-- `𝓛`: the complex logarithms of nonzero algebraic numbers. -/
def logAlg : Set ℂ := {ℓ | IsAlgebraic ℚ (exp ℓ)}

/-- `L̃`: the `ℚ̄`-span of `1` and `𝓛`, i.e. numbers `β₀ + Σᵢ βᵢ ℓᵢ` with algebraic `βᵢ` and
`ℓᵢ ∈ 𝓛`. -/
def LTilde : Set ℂ :=
  {z | ∃ (n : ℕ) (β : Fin (n + 1) → ℂ) (ℓ : Fin n → ℂ),
      (∀ i, IsAlgebraic ℚ (β i)) ∧ (∀ i, ℓ i ∈ logAlg) ∧
      z = β 0 + ∑ i, β i.succ * ℓ i}

/-- **Six exponentials theorem** (Lang, Ramachandra). If `x₁, x₂` are `ℚ`-linearly independent
and `y₁, y₂, y₃` are `ℚ`-linearly independent, one of the six numbers `exp (xᵢ yⱼ)` is
transcendental. -/
def SixExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (exp (x i * y j))

/-- Linear independence over the field `ℚ̄` of algebraic numbers (inside `ℂ`). -/
def QbarIndep {n : ℕ} (v : Fin n → ℂ) : Prop :=
  ∀ c : Fin n → ℂ, (∀ i, IsAlgebraic ℚ (c i)) → ∑ i, c i * v i = 0 → ∀ i, c i = 0

/-- **Strong six exponentials theorem** (Roy 1992, Corollary 2). If `x₁, x₂` are linearly
independent over `ℚ̄` and `y₁, y₂, y₃` are linearly independent over `ℚ̄`, one of the six numbers
`xᵢ yⱼ` is not in `L̃`.

(Independence over `ℚ̄` is essential: `L̃` is a `ℚ̄`-vector space, so `x = (1, √2)` and
`y = (log 2, log 3, log 5)` give six products in `L̃`.) -/
def StrongSixExponentials : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 3 → ℂ), QbarIndep x → QbarIndep y →
    ∃ i j, x i * y j ∉ LTilde

end StrongSix

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Six exponentials: frequencies, points and the multiplicative identity

For `x : Fin 2 → ℂ`, `y : Fin 3 → ℂ` and natural-number index vectors `k`, `s` we set

  `μ_k = k₀ x₀ + k₁ x₁`,   `γ_s = s₀ y₀ + s₁ y₁ + s₂ y₂`.

* `ℚ`-linear independence of `x` (resp. `y`) makes `k ↦ μ_k` (resp. `s ↦ γ_s`) injective;
* `exp (μ_k γ_s) = ∏ᵢ ∏ⱼ exp (xᵢ yⱼ) ^ (kᵢ sⱼ)`, so the values of the auxiliary function at the
  points `γ_s` are polynomials in the six numbers `exp (xᵢ yⱼ)`;
* elementary size bounds for `μ_k` and `γ_s`.
-/

open Complex Finset

namespace StrongSix.SixExp

/-- Natural-number combination `∑ᵢ kᵢ vᵢ`. -/
def comb {n : ℕ} (v : Fin n → ℂ) (k : Fin n → ℕ) : ℂ := ∑ i, (k i : ℂ) * v i

theorem comb_injective {n : ℕ} {v : Fin n → ℂ} (hv : LinearIndependent ℚ v) :
    Function.Injective (comb v) := by
  intro k k' h
  unfold comb at h
  have h0 : ∑ i, (((k i : ℚ) - (k' i : ℚ)) • v i) = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, h,
      sub_self]
  have := Fintype.linearIndependent_iff.mp hv _ h0
  funext i
  have hi := this i
  rw [sub_eq_zero] at hi
  exact_mod_cast hi

theorem exp_comb_mul_comb (x : Fin 2 → ℂ) (y : Fin 3 → ℂ) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) :
    exp (comb x k * comb y s) = ∏ i, ∏ j, exp (x i * y j) ^ (k i * s j) := by
  unfold comb
  rw [Finset.sum_mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem norm_comb_le {n : ℕ} (v : Fin n → ℂ) (k : Fin n → ℕ) {V : ℝ} (hV : ∀ i, ‖v i‖ ≤ V)
    {N : ℕ} (hk : ∀ i, k i ≤ N) : ‖comb v k‖ ≤ n * N * V := by
  unfold comb
  calc ‖∑ i, (k i : ℂ) * v i‖ ≤ ∑ i, ‖(k i : ℂ) * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (N : ℝ) * V := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul (by exact_mod_cast hk i) (hV i) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = n * N * V := by simp [Finset.card_univ]; ring

end StrongSix.SixExp

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Six exponentials: the arithmetic side

`K` is a number field containing six numbers `aᵢⱼ` (with `σ aᵢⱼ = exp (xᵢ yⱼ)` for a fixed
embedding `σ`), and `d ≥ 1` is a common denominator: every `d * aᵢⱼ` is an algebraic integer.

* `val a k s = ∏ᵢ ∏ⱼ aᵢⱼ ^ (kᵢ sⱼ)`; its image under `σ` is `exp (μ_k γ_s)`.
* `ival d a E k s = d ^ E * val a k s` written as a manifest algebraic integer when
  `(∑ k)(∑ s) ≤ E`, with `house (ival …) ≤ (d A) ^ E`.
* `siegel_six`: Siegel's lemma produces the coefficients of the auxiliary function.
-/

open Complex Finset NumberField

namespace StrongSix.SixExp

variable {K : Type*} [Field K] [NumberField K]

set_option linter.unusedSectionVars false

/-! ### Submultiplicativity of the house over finite products -/

theorem house_one' : house (1 : K) = 1 := by
  have := house_intCast (K := K) 1
  simpa using this

theorem house_natCast' (n : ℕ) : house (n : K) = n := by
  have := house_intCast (K := K) n
  simpa using this

theorem house_prod_le' {ι : Type*} (s : Finset ι) (g : ι → K) :
    house (∏ i ∈ s, g i) ≤ ∏ i ∈ s, house (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_one']
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (house_nonneg _))

/-! ### Values -/

/-- `v(k, s) = ∏ᵢ ∏ⱼ aᵢⱼ ^ (kᵢ sⱼ)`. -/
def val (a : Fin 2 → Fin 3 → K) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : K :=
  ∏ i, ∏ j, a i j ^ (k i * s j)

theorem map_val (σ : K →+* ℂ) {x : Fin 2 → ℂ} {y : Fin 3 → ℂ} {a : Fin 2 → Fin 3 → K}
    (ha : ∀ i j, σ (a i j) = exp (x i * y j)) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) :
    σ (val a k s) = exp (comb x k * comb y s) := by
  rw [exp_comb_mul_comb, val, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [map_pow, ha]

/-- The weight `(∑ᵢ kᵢ)(∑ⱼ sⱼ)`. -/
def wt (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : ℕ := (∑ i, k i) * (∑ j, s j)

/-- `d ^ E * v(k, s)`, written so that it is visibly an algebraic integer. -/
def ival (d : ℕ) (a : Fin 2 → Fin 3 → K) (E : ℕ) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : K :=
  (d : K) ^ (E - wt k s) * ∏ i, ∏ j, ((d : K) * a i j) ^ (k i * s j)

theorem prod_prod_pow_const (c : K) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) :
    ∏ i, ∏ j, c ^ (k i * s j) = c ^ wt k s := by
  simp only [prod_pow_eq_pow_sum, wt, sum_mul_sum]

theorem ival_eq (d : ℕ) (a : Fin 2 → Fin 3 → K) {E : ℕ} (k : Fin 2 → ℕ) (s : Fin 3 → ℕ)
    (h : wt k s ≤ E) : ival d a E k s = (d : K) ^ E * val a k s := by
  unfold ival val
  simp only [mul_pow, prod_mul_distrib, prod_prod_pow_const]
  rw [← mul_assoc, pow_sub_mul_pow _ h]

theorem ival_integral (d : ℕ) {a : Fin 2 → Fin 3 → K} (hint : ∀ i j, IsIntegral ℤ ((d : K) * a i j))
    (E : ℕ) (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) : IsIntegral ℤ (ival d a E k s) := by
  have hmem : ival d a E k s ∈ integralClosure ℤ K := by
    unfold ival
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.natCast_mem _ d) _) ?_
    refine Subalgebra.prod_mem _ fun i _ => Subalgebra.prod_mem _ fun j _ => ?_
    exact Subalgebra.pow_mem _ (hint i j) _
  exact hmem

theorem house_ival_le (d : ℕ) (hd : 1 ≤ d) (a : Fin 2 → Fin 3 → K) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ i j, house (a i j) ≤ A) {E : ℕ} (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) (h : wt k s ≤ E) :
    house (ival d a E k s) ≤ ((d : ℝ) * A) ^ E := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdA : (d : ℝ) ≤ d * A := le_mul_of_one_le_right (by positivity) hA1
  have hdA0 : (0 : ℝ) ≤ d * A := by positivity
  unfold ival
  calc house ((d : K) ^ (E - wt k s) * ∏ i, ∏ j, ((d : K) * a i j) ^ (k i * s j))
      ≤ house ((d : K) ^ (E - wt k s)) * house (∏ i, ∏ j, ((d : K) * a i j) ^ (k i * s j)) :=
        house_mul_le _ _
    _ ≤ (d : ℝ) ^ (E - wt k s) * ∏ i, ∏ j, ((d : ℝ) * A) ^ (k i * s j) := by
        apply mul_le_mul
        · rw [house_pow, house_natCast']
        · refine (house_prod_le' _ _).trans (prod_le_prod₀ (fun _ _ => house_nonneg _) ?_)
          intro i _
          refine (house_prod_le' _ _).trans (prod_le_prod₀ (fun _ _ => house_nonneg _) ?_)
          intro j _
          rw [house_pow]
          refine pow_le_pow_left₀ (house_nonneg _) ?_ _
          refine (house_mul_le _ _).trans ?_
          rw [house_natCast']
          exact mul_le_mul_of_nonneg_left (hA i j) (Nat.cast_nonneg _)
        · exact house_nonneg _
        · positivity
    _ = (d : ℝ) ^ (E - wt k s) * ((d : ℝ) * A) ^ wt k s := by
        congr 1
        simp only [prod_pow_eq_pow_sum, wt, sum_mul_sum]
    _ ≤ ((d : ℝ) * A) ^ (E - wt k s) * ((d : ℝ) * A) ^ wt k s := by
        gcongr
    _ = ((d : ℝ) * A) ^ E := pow_sub_mul_pow _ h

theorem wt_le {L S : ℕ} (k : Fin 2 → Fin L) (s : Fin 3 → Fin S) :
    wt (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) ≤ 6 * L * S := by
  unfold wt
  have hk : ∑ i, ((k i : ℕ)) ≤ 2 * L := by
    calc ∑ i, ((k i : ℕ)) ≤ ∑ _i : Fin 2, L := sum_le_sum fun i _ => (k i).isLt.le
      _ = 2 * L := by simp
  have hs : ∑ j, ((s j : ℕ)) ≤ 3 * S := by
    calc ∑ j, ((s j : ℕ)) ≤ ∑ _j : Fin 3, S := sum_le_sum fun j _ => (s j).isLt.le
      _ = 3 * S := by simp
  calc (∑ i, ((k i : ℕ))) * ∑ j, ((s j : ℕ)) ≤ (2 * L) * (3 * S) := Nat.mul_le_mul hk hs
    _ = 6 * L * S := by ring

/-! ### Siegel's lemma for the six exponentials problem -/

/-- Real-power bound used to simplify Siegel's estimate. -/
theorem rpow_le_one_add {b t : ℝ} (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : b ^ t ≤ 1 + b := by
  rcases le_total b 1 with h | h
  · exact (Real.rpow_le_one hb h ht0).trans (le_add_of_nonneg_right hb)
  · calc b ^ t ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ht1
      _ = b := Real.rpow_one b
      _ ≤ 1 + b := le_add_of_nonneg_left zero_le_one

/-- Recover the uniform constant in Mathlib's number-field Siegel lemma from the
public theorem's type. The coefficient's private definition need not be opened. -/
private theorem exists_siegel_uniform_constant :
    ∃ c : ℝ, ∀ (L S : ℕ) (M : Matrix (Fin 3 → Fin S) (Fin 2 → Fin L) (𝓞 K))
      (A : ℝ), M ≠ 0 → 0 < S ^ 3 → S ^ 3 < L ^ 2 →
      (∀ s k, house ((algebraMap (𝓞 K) K) (M s k)) ≤ A) →
      ∃ ξ : (Fin 2 → Fin L) → 𝓞 K, ξ ≠ 0 ∧ M.mulVec ξ = 0 ∧
        ∀ k, house (ξ k : K) ≤ c *
          ((c * ((L ^ 2 : ℕ) : ℝ) * A) ^
            (((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ)))) := by
  classical
  exact ⟨_, fun L S M A hM hS hLS hhouse =>
    house.exists_ne_zero_int_vec_house_le K M hM hS hLS (by simp) hhouse (by simp)⟩
/-- **Siegel's lemma, specialized.** There is a constant `C ≥ 0` depending only on `K` such that
for all `L, S` with `0 < S` and `2 S³ ≤ L²` there are algebraic integers `ξ_k`, not all zero,
with `∑_k ξ_k v(k, s) = 0` for all `s ∈ [0,S)³` and `house ξ_k ≤ C (1 + C L² (d A)^{6LS})`. -/
theorem siegel_six (d : ℕ) (hd : 1 ≤ d) (a : Fin 2 → Fin 3 → K)
    (hint : ∀ i j, IsIntegral ℤ ((d : K) * a i j)) {A : ℝ} (hA1 : 1 ≤ A)
    (hA : ∀ i j, house (a i j) ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L S : ℕ, 0 < S → 2 * S ^ 3 ≤ L ^ 2 →
      ∃ ξ : (Fin 2 → Fin L) → 𝓞 K, ξ ≠ 0 ∧
        (∀ s : Fin 3 → Fin S,
          ∑ k, (ξ k : K) * val a (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) = 0) ∧
        ∀ k, house (ξ k : K) ≤ C * (1 + C * L ^ 2 * ((d : ℝ) * A) ^ (6 * L * S)) := by
  classical
  obtain ⟨c, hc⟩ := exists_siegel_uniform_constant (K := K)
  let C := |c|
  have hC : 0 ≤ C := abs_nonneg _
  refine ⟨C, hC, ?_⟩
  intro L S hS hLS
  have hS3 : 0 < S ^ 3 := pow_pos hS 3
  have hL2 : S ^ 3 < L ^ 2 := by omega
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hL2
    · exact h
  set E := 6 * L * S with hE
  -- the matrix of the linear system, with algebraic integer entries
  let M : Matrix (Fin 3 → Fin S) (Fin 2 → Fin L) (𝓞 K) := fun s k =>
    ⟨ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ)), ival_integral d hint _ _ _⟩
  have hM0 : M ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h (fun _ => ⟨0, hS⟩)) (fun _ => ⟨0, hL⟩)
    have h1 : ((M (fun _ => ⟨0, hS⟩) (fun _ => ⟨0, hL⟩) : 𝓞 K) : K) = 0 := by
      rw [h0]; rfl
    simp only [M, ival, wt] at h1
    simp at h1
    omega
  have hbound : ∀ s k, house ((algebraMap (𝓞 K) K) (M s k)) ≤ ((d : ℝ) * A) ^ E := by
    intro s k
    exact house_ival_le d hd a hA1 hA _ _ (wt_le k s)
  obtain ⟨ξ, hξ0, hMξ, hξb⟩ := hc L S M (((d : ℝ) * A) ^ E) hM0 hS3 hL2 hbound
  refine ⟨ξ, hξ0, ?_, ?_⟩
  · intro s
    have hs := congrFun hMξ s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs
    have hsK := congrArg (algebraMap (𝓞 K) K) hs
    rw [map_sum, map_zero] at hsK
    have hdE : ((d : K) ^ E) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show d ≠ 0 by omega))
    have : (d : K) ^ E * ∑ k, (ξ k : K) * val a (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) = 0 := by
      rw [mul_sum, ← hsK]
      refine sum_congr rfl fun k _ => ?_
      rw [map_mul]
      change _ = ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) * (ξ k : K)
      rw [ival_eq d a _ _ (wt_le k s)]
      ring
    exact (mul_eq_zero.mp this).resolve_left hdE
  · intro k
    have hk := hξb k
    have hp : (0 : ℝ) < S ^ 3 := by exact_mod_cast hS3
    have hqp : (0 : ℝ) < (L ^ 2 : ℕ) - (S ^ 3 : ℕ) := by
      have : (S ^ 3 : ℝ) < (L ^ 2 : ℝ) := by exact_mod_cast hL2
      push_cast; linarith
    have ht0 : (0 : ℝ) ≤ ((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ)) := by
      push_cast at hqp ⊢; positivity
    have ht1 : ((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ)) ≤ 1 := by
      rw [div_le_one hqp]
      have : (2 * S ^ 3 : ℝ) ≤ (L ^ 2 : ℝ) := by exact_mod_cast hLS
      push_cast; linarith
    let t : ℝ := ((S ^ 3 : ℕ) : ℝ) / ((L ^ 2 : ℕ) - (S ^ 3 : ℕ))
    let B : ℝ := ((L ^ 2 : ℕ) : ℝ) * ((d : ℝ) * A) ^ E
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have habs : |c * B| = C * B := by rw [abs_mul, abs_of_nonneg hB]
    have hk' : house (ξ k : K) ≤ c * (c * B) ^ t := by
      simpa only [B, t, mul_assoc] using hk
    calc house (ξ k : K) ≤ c * (c * B) ^ t := hk'
      _ ≤ |c * (c * B) ^ t| := le_abs_self _
      _ ≤ C * (C * B) ^ t := by
          rw [abs_mul, ← habs]
          exact mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _) hC
      _ ≤ C * (1 + C * B) :=
          mul_le_mul_of_nonneg_left (rpow_le_one_add (mul_nonneg hC hB) ht0 ht1) hC
      _ = C * (1 + C * (L : ℝ) ^ 2 * ((d : ℝ) * A) ^ (6 * L * S)) := by
          dsimp [B]; push_cast; ring

end StrongSix.SixExp

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# A Schwarz lemma for entire functions with many zeros

If an entire function `f` vanishes at the points of a finite set `Z` contained in the closed disc
of radius `r`, and `‖f‖ ≤ M` on the circle of radius `R > r`, then on the closed disc of radius `r`

  `‖f z‖ ≤ M * (2 r / (R - r)) ^ #Z`.

This is the analytic upper bound used in every transcendence proof of Schneider type.
-/

open Complex Metric Set Finset

namespace StrongSix

/-- Factor out the zeros: an entire function vanishing on a finite set `Z` is
`∏_{z ∈ Z} (w - z)` times an entire function. -/
theorem exists_entire_factor (f : ℂ → ℂ) (hf : Differentiable ℂ f) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, f z = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ w, f w = (∏ z ∈ Z, (w - z)) * g w := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨f, hf, fun w => by simp⟩
  | insert a Z haZ ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hZ z (Finset.mem_insert_of_mem hz))
    have hga : g a = 0 := by
      have h0 := hfg a
      rw [hZ a (Finset.mem_insert_self a Z)] at h0
      have hprod : (∏ z ∈ Z, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        exact haZ (sub_eq_zero.mp h ▸ hz)
      exact (mul_eq_zero.mp h0.symm).resolve_left hprod
    refine ⟨dslope g a, ?_, fun w => ?_⟩
    · have := (differentiableOn_dslope (s := univ) (f := g) (c := a) Filter.univ_mem).mpr
        hg.differentiableOn
      exact fun w => (this w trivial).differentiableAt Filter.univ_mem
    · have h1 : (w - a) • dslope g a w = g w - g a := sub_smul_dslope g a w
      rw [hga, sub_zero, smul_eq_mul] at h1
      rw [hfg w, Finset.prod_insert haZ, ← h1]
      ring

/-- **Schwarz lemma with many zeros.** -/
theorem norm_le_of_zeros (f : ℂ → ℂ) (hf : Differentiable ℂ f) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, f z = 0) {r R M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hZr : ∀ z ∈ Z, ‖z‖ ≤ r) (hM : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ M * (2 * r / (R - r)) ^ Z.card := by
  obtain ⟨g, hg, hfg⟩ := exists_entire_factor f hf Z hZ
  have hR : 0 < R := hr.trans_lt hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  -- bound for `g` on the circle of radius `R`
  have hgR : ∀ w : ℂ, ‖w‖ = R → ‖g w‖ ≤ M / (R - r) ^ Z.card := by
    intro w hw
    have hlow : (R - r) ^ Z.card ≤ ‖∏ z ∈ Z, (w - z)‖ := by
      rw [norm_prod, ← Finset.prod_const (s := Z)]
      apply Finset.prod_le_prod₀ (fun _ _ => hRr.le)
      intro z hz
      have := norm_sub_norm_le w z
      linarith [hZr z hz]
    have hpos : 0 < ‖∏ z ∈ Z, (w - z)‖ := lt_of_lt_of_le (pow_pos hRr _) hlow
    rw [le_div_iff₀ (pow_pos hRr _)]
    calc ‖g w‖ * (R - r) ^ Z.card ≤ ‖g w‖ * ‖∏ z ∈ Z, (w - z)‖ :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfg w, norm_mul, mul_comm]
      _ ≤ M := hM w hw
  -- maximum modulus principle on the ball of radius `R`
  have hgz : ‖g z‖ ≤ M / (R - r) ^ Z.card := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) R)
      isBounded_ball hg.diffContOnCl
    · intro w hw
      rw [frontier_ball (0 : ℂ) hR.ne'] at hw
      exact hgR w (by simpa using hw)
    · rw [closure_ball (0 : ℂ) hR.ne']
      simpa using hz.trans hrR.le
  -- upper bound for the product at `z`
  have hup : ‖∏ z' ∈ Z, (z - z')‖ ≤ (2 * r) ^ Z.card := by
    rw [norm_prod]
    calc ∏ z' ∈ Z, ‖z - z'‖ ≤ ∏ _z' ∈ Z, (2 * r) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro z' hz'
          have := norm_sub_le z z'
          linarith [hZr z' hz']
      _ = (2 * r) ^ Z.card := Finset.prod_const _
  calc ‖f z‖ = ‖∏ z' ∈ Z, (z - z')‖ * ‖g z‖ := by rw [hfg z, norm_mul]
    _ ≤ (2 * r) ^ Z.card * (M / (R - r) ^ Z.card) :=
        mul_le_mul hup hgz (norm_nonneg _) (by positivity)
    _ = M * (2 * r / (R - r)) ^ Z.card := by rw [div_pow]; ring

end StrongSix

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Exponential polynomials

`expPoly c μ z = ∑ i, c i * exp (μ i * z)` for finitely many coefficients `c i` and frequencies
`μ i`. We prove:

* `expPoly` is entire, with an explicit bound `‖expPoly c μ z‖ ≤ (∑ ‖c i‖) * exp (B * ‖z‖)`
  when all `‖μ i‖ ≤ B`;
* **linear independence of exponentials**: if the `μ i` are pairwise distinct and `expPoly c μ`
  vanishes identically, then `c = 0` (via the iterated derivatives at `0` and Vandermonde).
-/

open Complex Finset Matrix

namespace StrongSix

variable {ι : Type*} [Fintype ι]

/-- The exponential polynomial `z ↦ ∑ i, c i * exp (μ i * z)`. -/
noncomputable def expPoly (c μ : ι → ℂ) (z : ℂ) : ℂ := ∑ i, c i * exp (μ i * z)

theorem hasDerivAt_expPoly (c μ : ι → ℂ) (z : ℂ) :
    HasDerivAt (expPoly c μ) (expPoly (fun i => c i * μ i) μ z) z := by
  unfold expPoly
  have : ∀ i ∈ (univ : Finset ι), HasDerivAt (fun z => c i * exp (μ i * z))
      (c i * μ i * exp (μ i * z)) z := by
    intro i _
    have h := ((hasDerivAt_id z).const_mul (μ i)).cexp.const_mul (c i)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  simpa using HasDerivAt.fun_sum this

theorem differentiable_expPoly (c μ : ι → ℂ) : Differentiable ℂ (expPoly c μ) :=
  fun z => (hasDerivAt_expPoly c μ z).differentiableAt

theorem iteratedDeriv_expPoly (c μ : ι → ℂ) (m : ℕ) :
    iteratedDeriv m (expPoly c μ) = expPoly (fun i => c i * μ i ^ m) μ := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [(hasDerivAt_expPoly _ μ z).deriv]
    simp [expPoly, pow_succ, mul_assoc]

theorem iteratedDeriv_zero_function (m : ℕ) : iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iteratedDeriv_succ, ih]; funext z; simp

theorem expPoly_zero_arg (c μ : ι → ℂ) : expPoly c μ 0 = ∑ i, c i := by
  simp [expPoly]

/-- **Linear independence of exponentials with distinct frequencies.** -/
theorem eq_zero_of_expPoly_eq_zero {c μ : ι → ℂ} (hμ : Function.Injective μ)
    (h : ∀ z, expPoly c μ z = 0) : c = 0 := by
  classical
  -- transport to `Fin n`
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  set v : Fin n → ℂ := μ ∘ e.symm
  set c' : Fin n → ℂ := c ∘ e.symm
  have hv : Function.Injective v := hμ.comp e.symm.injective
  -- all power sums vanish
  have hsum : ∀ m : ℕ, ∑ i, c' i * v i ^ m = 0 := by
    intro m
    have h0 : expPoly c μ = fun _ => 0 := funext h
    have := congrFun (iteratedDeriv_expPoly c μ m) 0
    rw [h0, iteratedDeriv_zero_function, expPoly_zero_arg, Pi.zero_apply] at this
    have hs : ∑ i, c' i * v i ^ m = ∑ i, c i * μ i ^ m :=
      Equiv.sum_comp e.symm (fun i => c i * μ i ^ m)
    rw [hs, ← this]
  have hdet : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hvec : c' ᵥ* Matrix.vandermonde v = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    exact hsum j
  have hc' : c' = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
  funext i
  have := congrFun hc' (e i)
  simpa [c'] using this

/-- Growth bound for an exponential polynomial. -/
theorem norm_expPoly_le (c μ : ι → ℂ) {B : ℝ} (hB : ∀ i, ‖μ i‖ ≤ B) (z : ℂ) :
    ‖expPoly c μ z‖ ≤ (∑ i, ‖c i‖) * Real.exp (B * ‖z‖) := by
  unfold expPoly
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_exp]
  gcongr
  calc (μ i * z).re ≤ ‖μ i * z‖ := re_le_norm _
    _ = ‖μ i‖ * ‖z‖ := norm_mul _ _
    _ ≤ B * ‖z‖ := by gcongr; exact hB i

end StrongSix

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Liouville's inequality for algebraic integers

For a nonzero algebraic integer `β` of a number field `K` and any embedding `σ : K →+* ℂ`,

  `1 ≤ ‖σ β‖ * house β ^ ([K : ℚ] - 1)`.

This is the arithmetic lower bound used in every transcendence proof: a nonzero algebraic
integer cannot be too small at one place if it is not too large at all the others.
-/

open NumberField

namespace StrongSix

variable {K : Type*} [Field K] [NumberField K]

theorem one_le_norm_algebraNorm_of_integral {β : K} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ β‖ := by
  let b : 𝓞 K := ⟨β, hβ⟩
  have hb0 : b ≠ 0 := fun h => hβ0 (congrArg Subtype.val h)
  have hn : Algebra.norm ℤ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb0
  have hcast : ((Algebra.norm ℤ b : ℤ) : ℚ) = Algebra.norm ℚ β := Algebra.coe_norm_int b
  rw [← hcast, Int.norm_cast_rat, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

/-- **Liouville's inequality.** -/
theorem one_le_norm_mul_house_pow {β : K} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) (σ : K →+* ℂ) :
    1 ≤ ‖σ β‖ * house β ^ (Module.finrank ℚ K - 1) :=
  (one_le_norm_algebraNorm_of_integral hβ hβ0).trans (norm_norm_le_norm_mul_house_pow β σ)

end StrongSix

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The extrapolation step

Let `F = expPoly c μ` with `‖μ i‖ ≤ B`, vanishing on a finite set `Z` of points of norm `≤ r`.
If `ζ` (with `‖ζ‖ ≤ r`) is such that `D • F ζ = σ β` for an algebraic integer `β` of a number
field `K` with `house β ≤ H`, then `F ζ = 0` as soon as

  `D * ((∑ ‖c i‖) * exp (7 B r)) * (1/3) ^ #Z * H ^ ([K:ℚ] - 1) < 1`.

Analytic upper bound: Schwarz on the circle of radius `7r`, where `2r / (7r - r) = 1/3`.
Arithmetic lower bound: Liouville's inequality.
-/

open Complex NumberField

namespace StrongSix

theorem expPoly_eq_zero_of_small {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (c μ : ι → ℂ) {B : ℝ} (hB : ∀ i, ‖μ i‖ ≤ B)
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, expPoly c μ z = 0) {r : ℝ} (hr : 0 < r)
    (hZr : ∀ z ∈ Z, ‖z‖ ≤ r) {ζ : ℂ} (hζ : ‖ζ‖ ≤ r)
    {β : K} (hβ : IsIntegral ℤ β) {D : ℝ} (hD : 0 < D) (hβζ : σ β = D * expPoly c μ ζ)
    {H : ℝ} (hH : house β ≤ H)
    (hsmall : D * ((∑ i, ‖c i‖) * Real.exp (B * (7 * r))) * (1 / 3 : ℝ) ^ Z.card *
      H ^ (Module.finrank ℚ K - 1) < 1) :
    expPoly c μ ζ = 0 := by
  by_contra hne
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [map_zero] at hβζ
    exact hne ((mul_eq_zero.mp hβζ.symm).resolve_left (by exact_mod_cast hD.ne'))
  -- analytic upper bound
  set M := (∑ i, ‖c i‖) * Real.exp (B * (7 * r)) with hM
  have hcirc : ∀ w : ℂ, ‖w‖ = 7 * r → ‖expPoly c μ w‖ ≤ M := by
    intro w hw
    have := norm_expPoly_le c μ hB w
    rwa [hw] at this
  have hF : ‖expPoly c μ ζ‖ ≤ M * (1 / 3 : ℝ) ^ Z.card := by
    have h := norm_le_of_zeros (expPoly c μ) (differentiable_expPoly c μ) Z hZ hr.le
      (by linarith : r < 7 * r) hZr hcirc hζ
    have h13 : 2 * r / (7 * r - r) = 1 / 3 := by field_simp; ring
    rwa [h13] at h
  -- arithmetic lower bound
  have hL := one_le_norm_mul_house_pow hβ hβ0 σ
  have hHn : house β ^ (Module.finrank ℚ K - 1) ≤ H ^ (Module.finrank ℚ K - 1) :=
    pow_le_pow_left₀ (house_nonneg _) hH _
  have hσ : ‖σ β‖ ≤ D * (M * (1 / 3 : ℝ) ^ Z.card) := by
    rw [hβζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]
    exact mul_le_mul_of_nonneg_left hF hD.le
  have hH0 : 0 ≤ H := (house_nonneg _).trans hH
  have : (1 : ℝ) ≤ D * M * (1 / 3 : ℝ) ^ Z.card * H ^ (Module.finrank ℚ K - 1) := by
    calc (1 : ℝ) ≤ ‖σ β‖ * house β ^ (Module.finrank ℚ K - 1) := hL
      _ ≤ (D * (M * (1 / 3 : ℝ) ^ Z.card)) * H ^ (Module.finrank ℚ K - 1) :=
          mul_le_mul hσ hHn (pow_nonneg (house_nonneg _) _) (by positivity)
      _ = D * M * (1 / 3 : ℝ) ^ Z.card * H ^ (Module.finrank ℚ K - 1) := by ring
  linarith

end StrongSix

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Six exponentials: choice of parameters

With `S = n²`, `L = 2n³` and `Hξ = C (1 + C L² G^{6LS})` (Siegel's bound), the smallness
condition of the extrapolation step,

  `G^{6LT} · (L² Hξ · e^{2LX · 7 · 3TY}) · (1/3)^{T³} · (L² Hξ G^{6LT})^{h-1} < 1`,

holds for every `T ≥ n²` once `n` is large (depending on `h, C, G, X, Y` only).
Every exponent other than `T³` is `O(n³ T) = O(T³ / n)`.
-/

open Real

namespace StrongSix.SixExp

/-- `x^m = exp (m log x)` for `x > 0`. -/
theorem pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (m : ℕ) : x ^ m = exp (m * log x) := by
  rw [← exp_log (pow_pos hx m), log_pow]

theorem one_third_pow_le_exp_neg (N : ℕ) : (1 / 3 : ℝ) ^ N ≤ exp (-(N : ℝ)) := by
  have h3 : exp 1 ≤ 3 := (exp_one_lt_d9.le).trans (by norm_num)
  rw [exp_neg, ← exp_one_pow, one_div, inv_pow]
  apply inv_anti₀ (pow_pos (exp_pos 1) N)
  exact pow_le_pow_left₀ (exp_pos 1).le h3 N

theorem nat_le_exp (L : ℝ) : L ≤ exp L := by linarith [add_one_le_exp L]

set_option maxHeartbeats 1000000 in
/-- The main parameter inequality. -/
theorem params_exist (h : ℕ) (hh : 1 ≤ h) {C G X Y : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G)
    (hX : 0 ≤ X) (hY : 1 ≤ Y) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ T : ℕ, n ^ 2 ≤ T →
      G ^ (6 * (2 * n ^ 3) * T) *
          (((2 * n ^ 3 : ℕ) : ℝ) ^ 2 * (C * (1 + C * ((2 * n ^ 3 : ℕ) : ℝ) ^ 2 *
              G ^ (6 * (2 * n ^ 3) * n ^ 2))) *
            exp (2 * ((2 * n ^ 3 : ℕ) : ℝ) * X * (7 * (3 * T * Y)))) *
          (1 / 3 : ℝ) ^ (T ^ 3) *
          (((2 * n ^ 3 : ℕ) : ℝ) ^ 2 * (C * (1 + C * ((2 * n ^ 3 : ℕ) : ℝ) ^ 2 *
              G ^ (6 * (2 * n ^ 3) * n ^ 2))) * G ^ (6 * (2 * n ^ 3) * T)) ^ (h - 1) < 1 := by
  set a : ℝ := 1 + C with ha
  have ha1 : 1 ≤ a := by linarith
  have hG0 : 0 < G := by linarith
  have hlogG : 0 ≤ log G := log_nonneg hG
  have hloga : 0 ≤ log a := log_nonneg ha1
  set κ : ℝ := 4 * h + 12 * h * log G + 42 * X * Y with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * h * log a + 4 * κ)
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  refine ⟨n, hn1, fun T hT => ?_⟩
  -- abbreviations
  set L : ℕ := 2 * n ^ 3 with hL
  set S : ℕ := n ^ 2 with hS
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
    have : 1 ≤ L := by rw [hL]; have := Nat.one_le_pow 3 n hn1; omega
    exact_mod_cast this
  have hT1 : (1 : ℝ) ≤ T := by
    have : 1 ≤ T := le_trans (Nat.one_le_pow _ _ hn1) hT
    exact_mod_cast this
  have hST : S ≤ T := hT
  -- Step A: Siegel's bound
  set Hξ : ℝ := C * (1 + C * (L : ℝ) ^ 2 * G ^ (6 * L * S)) with hHξ
  have hGS1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 * G ^ (6 * L * S) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hG)
  have hHξ0 : 0 ≤ Hξ := by positivity
  have hHξ_le : Hξ ≤ a * (a * ((L : ℝ) ^ 2 * G ^ (6 * L * S))) := by
    have h1 : C ≤ a := by linarith
    have h2 : 1 + C * (L : ℝ) ^ 2 * G ^ (6 * L * S) ≤ a * ((L : ℝ) ^ 2 * G ^ (6 * L * S)) := by
      rw [ha]; nlinarith
    exact mul_le_mul h1 h2 (by positivity) (by linarith)
  have hGST : G ^ (6 * L * S) ≤ G ^ (6 * L * T) :=
    pow_le_pow_right₀ hG (Nat.mul_le_mul_left _ hST)
  -- P := a² L⁴ G^{6LT} bounds L² Hξ
  set P : ℝ := a ^ 2 * (L : ℝ) ^ 4 * G ^ (6 * L * T) with hP
  have hLH : (L : ℝ) ^ 2 * Hξ ≤ P := by
    calc (L : ℝ) ^ 2 * Hξ ≤ (L : ℝ) ^ 2 * (a * (a * ((L : ℝ) ^ 2 * G ^ (6 * L * S)))) :=
          mul_le_mul_of_nonneg_left hHξ_le (by positivity)
      _ = a ^ 2 * (L : ℝ) ^ 4 * G ^ (6 * L * S) := by ring
      _ ≤ P := by
          rw [hP]; exact mul_le_mul_of_nonneg_left hGST (by positivity)
  set E : ℝ := exp (2 * (L : ℝ) * X * (7 * (3 * T * Y))) with hE
  set Q : ℝ := (1 / 3 : ℝ) ^ (T ^ 3) with hQ
  have hE0 : 0 ≤ E := (exp_pos _).le
  have hQ0 : 0 ≤ Q := by positivity
  -- Step B: replace by the cruder bound
  have hstepB : G ^ (6 * L * T) * ((L : ℝ) ^ 2 * Hξ * E) * Q *
        ((L : ℝ) ^ 2 * Hξ * G ^ (6 * L * T)) ^ (h - 1) ≤
      G ^ (6 * L * T) * (P * E) * Q * (P * G ^ (6 * L * T)) ^ (h - 1) := by
    gcongr
  -- the crude bound as a single exponential
  have hcrude : G ^ (6 * L * T) * (P * E) * Q * (P * G ^ (6 * L * T)) ^ (h - 1) ≤
      exp (2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T - T ^ 3) := by
    -- algebraic regrouping: everything is (a²L⁴)^h G^{12 h L T} E Q
    have hregroup : G ^ (6 * L * T) * (P * E) * Q * (P * G ^ (6 * L * T)) ^ (h - 1) =
        (a ^ 2) ^ h * ((L : ℝ) ^ 4) ^ h * G ^ (12 * h * L * T) * E * Q := by
      obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
      simp only [Nat.add_sub_cancel, hP]
      have : 12 * (m + 1) * L * T = 6 * L * T + 6 * L * T + m * (6 * L * T + 6 * L * T) := by ring
      rw [this, pow_add, pow_add, pow_mul, mul_pow, mul_pow, mul_pow, pow_succ (a ^ 2),
        pow_succ ((L : ℝ) ^ 4)]
      ring
    rw [hregroup]
    have hA : (a ^ 2) ^ h = exp (2 * h * log a) := by
      rw [← pow_mul, pow_eq_exp_mul_log (by linarith : (0 : ℝ) < a)]
      congr 1; push_cast; ring
    have hB : ((L : ℝ) ^ 4) ^ h ≤ exp (4 * h * L) := by
      rw [← pow_mul]
      calc (L : ℝ) ^ (4 * h) ≤ (exp L) ^ (4 * h) :=
            pow_le_pow_left₀ (by positivity) (nat_le_exp _) _
        _ = exp (4 * h * L) := by rw [← exp_nat_mul]; push_cast; ring_nf
    have hC' : G ^ (12 * h * L * T) = exp (12 * h * L * T * log G) := by
      rw [pow_eq_exp_mul_log hG0]; push_cast; ring_nf
    have hD : Q ≤ exp (-(T : ℝ) ^ 3) := by
      have := one_third_pow_le_exp_neg (T ^ 3)
      rw [hQ]; push_cast at this; exact this
    calc (a ^ 2) ^ h * ((L : ℝ) ^ 4) ^ h * G ^ (12 * h * L * T) * E * Q
        ≤ exp (2 * h * log a) * exp (4 * h * L) * exp (12 * h * L * T * log G) * E *
            exp (-(T : ℝ) ^ 3) := by
          rw [hA, hC']
          gcongr
      _ = exp (2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T -
            T ^ 3) := by
          rw [hE, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
          congr 1; ring
  -- Step D: the exponent is negative
  have hexp : 2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T -
      (T : ℝ) ^ 3 < 0 := by
    have hLr : (L : ℝ) = 2 * (n : ℝ) ^ 3 := by rw [hL]; push_cast; ring
    have hTn : (n : ℝ) ^ 2 ≤ T := by exact_mod_cast hT
    have hT2 : (n : ℝ) ^ 4 ≤ (T : ℝ) ^ 2 := by
      calc (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (T : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hTn 2
    -- the κ-part
    have hLT : (L : ℝ) ≤ L * T := le_mul_of_one_le_right (by positivity) hT1
    have hκpart : 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T ≤ κ * L * T := by
      have e : κ * L * T = 4 * h * (L * T) + 12 * h * L * T * log G + 42 * L * X * Y * T := by
        rw [hκ]; ring
      have : 4 * (h : ℝ) * L ≤ 4 * h * (L * T) :=
        mul_le_mul_of_nonneg_left hLT (by positivity)
      linarith
    have hloga4 : 0 ≤ 4 * (h : ℝ) * log a := by positivity
    have h4κ : 4 * κ ≤ n := by linarith
    have hκT : κ * L * T ≤ (T : ℝ) ^ 3 / 2 := by
      rw [hLr]
      have hT0 : (0 : ℝ) ≤ T := by linarith
      have hn3T : 0 ≤ (n : ℝ) ^ 3 * T := by positivity
      calc κ * (2 * (n : ℝ) ^ 3) * T = (2 * κ) * ((n : ℝ) ^ 3 * T) := by ring
        _ ≤ ((n : ℝ) / 2) * ((n : ℝ) ^ 3 * T) :=
            mul_le_mul_of_nonneg_right (by linarith) hn3T
        _ = (n : ℝ) ^ 4 * T / 2 := by ring
        _ ≤ (T : ℝ) ^ 2 * T / 2 := by gcongr
        _ = (T : ℝ) ^ 3 / 2 := by ring
    have hapart : 2 * h * log a < (T : ℝ) ^ 3 / 2 := by
      have h1 : 2 * (h : ℝ) * log a < (n : ℝ) / 2 := by linarith
      have h2 : (n : ℝ) ≤ (T : ℝ) ^ 3 := by
        calc (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnr (by norm_num)
          _ ≤ T := hTn
          _ ≤ (T : ℝ) ^ 3 := le_self_pow₀ hT1 (by norm_num)
      linarith
    linarith
  have hfin : exp (2 * h * log a + 4 * h * L + 12 * h * L * T * log G + 42 * L * X * Y * T -
      (T : ℝ) ^ 3) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.mpr hexp
  exact lt_of_le_of_lt (hstepB.trans hcrude) hfin

end StrongSix.SixExp

end

section

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The six exponentials theorem

Proof (Lang, Ramachandra), following the classical Schneider-type argument:

1. Siegel's lemma gives `F(z) = ∑_k ξ_k e^{μ_k z}` (`ξ_k` algebraic integers, not all `0`)
   vanishing at `γ_s` for `s ∈ [0,S)³`.
2. Extrapolation: for every `T ≥ S`, `F` vanishes at `γ_s` for `s ∈ [0,T)³`
   (Schwarz + Liouville + the parameter inequality).
3. `F ≢ 0` (linear independence of exponentials), but Schwarz with `T → ∞` forces `F ≡ 0`.
-/

open Complex Finset NumberField

namespace StrongSix.SixExp

theorem wt_le_of_le {L T : ℕ} (k : Fin 2 → ℕ) (s : Fin 3 → ℕ) (hk : ∀ i, k i ≤ L)
    (hs : ∀ j, s j ≤ T) : wt k s ≤ 6 * L * T := by
  unfold wt
  have h1 : ∑ i, k i ≤ 2 * L := by
    calc ∑ i, k i ≤ ∑ _i : Fin 2, L := sum_le_sum fun i _ => hk i
      _ = 2 * L := by simp
  have h2 : ∑ j, s j ≤ 3 * T := by
    calc ∑ j, s j ≤ ∑ _j : Fin 3, T := sum_le_sum fun j _ => hs j
      _ = 3 * T := by simp
  calc (∑ i, k i) * ∑ j, s j ≤ (2 * L) * (3 * T) := Nat.mul_le_mul h1 h2
    _ = 6 * L * T := by ring

theorem fin_vec_coe_injective {n m : ℕ} :
    Function.Injective (fun k : Fin n → Fin m => (fun i => ((k i : ℕ)))) := by
  intro k k' h
  funext i
  exact Fin.ext (congrFun h i)

set_option maxHeartbeats 1000000 in
/-- **Core of the six exponentials theorem**, in a fixed number field. -/
theorem six_exp_core {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {x : Fin 2 → ℂ} {y : Fin 3 → ℂ} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (a : Fin 2 → Fin 3 → K) (ha : ∀ i j, σ (a i j) = exp (x i * y j))
    (d : ℕ) (hd : 1 ≤ d) (hint : ∀ i j, IsIntegral ℤ ((d : K) * a i j))
    {A : ℝ} (hA1 : 1 ≤ A) (hA : ∀ i j, house (a i j) ≤ A) : False := by
  classical
  obtain ⟨C, hC0, hsiegel⟩ := siegel_six d hd a hint hA1 hA
  -- size constants
  set X : ℝ := ‖x 0‖ + ‖x 1‖ with hXdef
  set Y : ℝ := 1 + (‖y 0‖ + ‖y 1‖ + ‖y 2‖) with hYdef
  have hX0 : 0 ≤ X := by positivity
  have hY1 : 1 ≤ Y := by
    have : 0 ≤ ‖y 0‖ + ‖y 1‖ + ‖y 2‖ := by positivity
    linarith
  have hxX : ∀ i, ‖x i‖ ≤ X := by
    intro i
    fin_cases i <;> simp <;> linarith [norm_nonneg (x 0), norm_nonneg (x 1)]
  have hyY : ∀ j, ‖y j‖ ≤ Y := by
    intro j
    fin_cases j <;> simp <;> linarith [norm_nonneg (y 0), norm_nonneg (y 1), norm_nonneg (y 2)]
  set h := Module.finrank ℚ K with hhdef
  have hh : 1 ≤ h := Module.finrank_pos
  set G : ℝ := (d : ℝ) * A with hGdef
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le hd1 hA1
  obtain ⟨n, hn1, hpar⟩ := params_exist h hh hC0 hG hX0 hY1
  set L : ℕ := 2 * n ^ 3 with hL
  set S : ℕ := n ^ 2 with hS
  have hS0 : 0 < S := by positivity
  have hLS : 2 * S ^ 3 ≤ L ^ 2 := by
    rw [hS, hL]; ring_nf; omega
  obtain ⟨ξ, hξ0, hξvan, hξb⟩ := hsiegel L S hS0 hLS
  set Hξ : ℝ := C * (1 + C * (L : ℝ) ^ 2 * ((d : ℝ) * A) ^ (6 * L * S)) with hHξ
  -- the auxiliary function
  set c : (Fin 2 → Fin L) → ℂ := fun k => σ (ξ k : K) with hc
  set μ : (Fin 2 → Fin L) → ℂ := fun k => comb x (fun i => (k i : ℕ)) with hμ
  have hμB : ∀ k, ‖μ k‖ ≤ 2 * L * X := by
    intro k
    have := norm_comb_le x (fun i => (k i : ℕ)) hxX (N := L) (fun i => (k i).isLt.le)
    simpa using this
  have hcard : Fintype.card (Fin 2 → Fin L) = L ^ 2 := by simp
  have hcsum : ∑ k, ‖c k‖ ≤ (L : ℝ) ^ 2 * Hξ := by
    calc ∑ k, ‖c k‖ ≤ ∑ _k : Fin 2 → Fin L, Hξ :=
          sum_le_sum fun k _ => (norm_embedding_le_house _ σ).trans (hξb k)
      _ = (L : ℝ) ^ 2 * Hξ := by
          rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast; ring
  have hFval : ∀ s : Fin 3 → ℕ, expPoly c μ (comb y s) =
      σ (∑ k, (ξ k : K) * val a (fun i => (k i : ℕ)) s) := by
    intro s
    simp only [expPoly, map_sum, map_mul, map_val σ ha, hc, hμ]
  have hγ_inj : Function.Injective
      (fun t : Fin 3 → ℕ => comb y t) := comb_injective hy
  -- Step 2: vanishing at all lattice points
  have hvan : ∀ T, S ≤ T → ∀ s : Fin 3 → Fin T,
      expPoly c μ (comb y (fun j => (s j : ℕ))) = 0 := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base =>
      intro s
      rw [hFval, hξvan s, map_zero]
    | succ T hST ih =>
      intro s
      set Z : Finset ℂ :=
        Finset.univ.image (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) with hZdef
      have hZcard : Z.card = T ^ 3 := by
        have hinjT : Function.Injective (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) :=
          fun t t' h => fin_vec_coe_injective (hγ_inj h)
        rw [hZdef, Finset.card_image_of_injective _ hinjT]
        simp
      have hZ : ∀ z ∈ Z, expPoly c μ z = 0 := by
        intro z hz
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
        exact ih t
      have hT1 : (1 : ℝ) ≤ T := by
        have : 1 ≤ T := le_trans hS0 hST
        exact_mod_cast this
      set r : ℝ := 3 * T * Y with hr
      have hr0 : 0 < r := by positivity
      have hZr : ∀ z ∈ Z, ‖z‖ ≤ r := by
        intro z hz
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
        have := norm_comb_le y (fun j => (t j : ℕ)) hyY (N := T) (fun j => (t j).isLt.le)
        simpa [hr] using this
      have hsT : ∀ j, ((s j : ℕ)) ≤ T := fun j => Nat.lt_succ_iff.mp (s j).isLt
      have hζ : ‖comb y (fun j => (s j : ℕ))‖ ≤ r := by
        have := norm_comb_le y (fun j => (s j : ℕ)) hyY (N := T) hsT
        simpa [hr] using this
      set E : ℕ := 6 * L * T with hE
      set β : K := ∑ k, (ξ k : K) * ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ))
        with hβ
      have hwt : ∀ k : Fin 2 → Fin L, wt (fun i => (k i : ℕ)) (fun j => (s j : ℕ)) ≤ E :=
        fun k => wt_le_of_le _ _ (fun i => (k i).isLt.le) hsT
      have hβint : IsIntegral ℤ β := by
        have hmem : β ∈ integralClosure ℤ K := by
          refine Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ ?_ ?_
          · exact (ξ k).2
          · exact ival_integral d hint _ _ _
        exact hmem
      have hβσ : σ β = ((d : ℝ) ^ E : ℝ) * expPoly c μ (comb y (fun j => (s j : ℕ))) := by
        rw [hFval, hβ, map_sum, map_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [ival_eq d a _ _ (hwt k), map_mul, map_mul, map_mul, map_pow, map_natCast]
        push_cast
        ring
      have hβH : house β ≤ (L : ℝ) ^ 2 * Hξ * G ^ E := by
        calc house β ≤ ∑ k : Fin 2 → Fin L,
              house ((ξ k : K) * ival d a E (fun i => (k i : ℕ)) (fun j => (s j : ℕ))) :=
              house_sum_le_sum_house _ _
          _ ≤ ∑ _k : Fin 2 → Fin L, Hξ * G ^ E := by
              refine sum_le_sum fun k _ => (house_mul_le _ _).trans ?_
              exact mul_le_mul (hξb k) (house_ival_le d hd a hA1 hA _ _ (hwt k))
                (house_nonneg _) ((house_nonneg _).trans (hξb k))
          _ = (L : ℝ) ^ 2 * Hξ * G ^ E := by
              rw [sum_const, card_univ, hcard, nsmul_eq_mul]; push_cast; ring
      have hDpos : (0 : ℝ) < (d : ℝ) ^ E := by positivity
      refine expPoly_eq_zero_of_small σ c μ hμB Z hZ hr0 hZr hζ hβint hDpos hβσ hβH ?_
      -- the smallness condition, from the parameter inequality
      have hpT := hpar T hST
      have hdG : (d : ℝ) ^ E ≤ G ^ E :=
        pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hA1) _
      have hHξ0 : 0 ≤ Hξ := le_trans (house_nonneg _) (hξb (fun _ => ⟨0, by positivity⟩))
      rw [hZcard]
      calc (d : ℝ) ^ E * ((∑ k, ‖c k‖) * Real.exp (2 * L * X * (7 * r))) * (1 / 3 : ℝ) ^ (T ^ 3) *
            ((L : ℝ) ^ 2 * Hξ * G ^ E) ^ (h - 1)
          ≤ G ^ E * (((L : ℝ) ^ 2 * Hξ) * Real.exp (2 * L * X * (7 * r))) *
              (1 / 3 : ℝ) ^ (T ^ 3) * ((L : ℝ) ^ 2 * Hξ * G ^ E) ^ (h - 1) := by
            gcongr
        _ < 1 := by
            simpa [hr, hE, hHξ, hGdef, hL, hS, mul_assoc] using hpT
  -- Step 3: `F ≢ 0`
  obtain ⟨k₀, hk₀⟩ : ∃ k, ξ k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hξ0 (funext hcon)
  have hμinj : Function.Injective μ := (comb_injective hx).comp fin_vec_coe_injective
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, expPoly c μ z₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hc0 := congrFun (eq_zero_of_expPoly_eq_zero hμinj hcon) k₀
    simp only [hc, Pi.zero_apply, map_eq_zero_iff σ σ.injective] at hc0
    exact hk₀ (by exact_mod_cast hc0)
  -- Step 4: Schwarz at `z₀` with `T` large
  set P : ℝ := max 1 ((L : ℝ) ^ 2 * Hξ) with hP
  have hP1 : 1 ≤ P := le_max_left _ _
  set f0 : ℝ := ‖expPoly c μ z₀‖ with hf0
  have hf0pos : 0 < f0 := norm_pos_iff.mpr hz₀
  set Qc : ℝ := |Real.log P| + |Real.log f0| + 42 * L * X * Y + ‖z₀‖ + S + 1 with hQc
  obtain ⟨T, hTQ⟩ := exists_nat_gt Qc
  have hQ1 : 1 ≤ Qc := by
    have : 0 ≤ |Real.log P| + |Real.log f0| + 42 * L * X * Y + ‖z₀‖ + S := by positivity
    linarith
  have hTr : (1 : ℝ) ≤ T := by linarith
  have hST : S ≤ T := by
    have : (S : ℝ) < T := by
      have : (S : ℝ) ≤ Qc := by
        have : 0 ≤ |Real.log P| + |Real.log f0| + 42 * L * X * Y + ‖z₀‖ := by positivity
        linarith
      linarith
    exact_mod_cast this.le
  set Z : Finset ℂ :=
    Finset.univ.image (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) with hZdef
  have hZcard : Z.card = T ^ 3 := by
    have hinjT : Function.Injective (fun t : Fin 3 → Fin T => comb y (fun j => (t j : ℕ))) :=
      fun t t' h => fin_vec_coe_injective (hγ_inj h)
    rw [hZdef, Finset.card_image_of_injective _ hinjT]
    simp
  have hZ : ∀ z ∈ Z, expPoly c μ z = 0 := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    exact hvan T hST t
  set r : ℝ := 3 * T * Y with hr
  have hr0 : 0 < r := by positivity
  have hZr : ∀ z ∈ Z, ‖z‖ ≤ r := by
    intro z hz
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
    have := norm_comb_le y (fun j => (t j : ℕ)) hyY (N := T) (fun j => (t j).isLt.le)
    simpa [hr] using this
  have hz0r : ‖z₀‖ ≤ r := by
    have h1 : ‖z₀‖ ≤ T := by
      have : ‖z₀‖ ≤ Qc := by
        have : 0 ≤ |Real.log P| + |Real.log f0| + 42 * L * X * Y + (S : ℝ) + 1 := by positivity
        linarith
      linarith
    have h2 : (T : ℝ) ≤ 3 * T * Y := by nlinarith
    linarith
  have hcirc : ∀ w : ℂ, ‖w‖ = 7 * r → ‖expPoly c μ w‖ ≤ P * Real.exp (2 * L * X * (7 * r)) := by
    intro w hw
    have := norm_expPoly_le c μ hμB w
    rw [hw] at this
    exact this.trans (mul_le_mul_of_nonneg_right (hcsum.trans (le_max_right _ _))
      (Real.exp_pos _).le)
  have hschw := norm_le_of_zeros (expPoly c μ) (differentiable_expPoly c μ) Z hZ hr0.le
    (by linarith : r < 7 * r) hZr hcirc hz0r
  have h13 : 2 * r / (7 * r - r) = 1 / 3 := by field_simp; ring
  rw [h13, hZcard] at hschw
  -- `(1/3)^{T³} ≤ exp(-T³)` and the exponent is too negative
  have hthird := one_third_pow_le_exp_neg (T ^ 3)
  have hbound : f0 ≤ Real.exp (Real.log P + 42 * L * X * Y * T - (T : ℝ) ^ 3) := by
    calc f0 ≤ P * Real.exp (2 * L * X * (7 * r)) * (1 / 3 : ℝ) ^ (T ^ 3) := hschw
      _ ≤ P * Real.exp (2 * L * X * (7 * r)) * Real.exp (-((T ^ 3 : ℕ) : ℝ)) := by
          gcongr
      _ = Real.exp (Real.log P) * Real.exp (2 * L * X * (7 * r)) *
            Real.exp (-((T ^ 3 : ℕ) : ℝ)) := by
          rw [Real.exp_log (by linarith : (0 : ℝ) < P)]
      _ = Real.exp (Real.log P + 2 * L * X * (7 * r) + -((T ^ 3 : ℕ) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (Real.log P + 42 * L * X * Y * T - (T : ℝ) ^ 3) := by
          congr 1; rw [hr]; push_cast; ring
  have hexp_lt : Real.log P + 42 * L * X * Y * T - (T : ℝ) ^ 3 < Real.log f0 := by
    have hT3 : (T : ℝ) * T ≤ (T : ℝ) ^ 3 := by nlinarith
    have hTQ' : (T : ℝ) * Qc ≤ T * T := mul_le_mul_of_nonneg_left hTQ.le (by linarith)
    have hlin : Real.log P - Real.log f0 + 42 * L * X * Y * T < (T : ℝ) * Qc := by
      have e1 : Real.log P ≤ |Real.log P| := le_abs_self _
      have e2 : -Real.log f0 ≤ |Real.log f0| := neg_le_abs _
      have e3 : |Real.log P| ≤ T * |Real.log P| := le_mul_of_one_le_left (abs_nonneg _) hTr
      have e4 : |Real.log f0| ≤ T * |Real.log f0| := le_mul_of_one_le_left (abs_nonneg _) hTr
      have e5 : 0 ≤ (T : ℝ) * (‖z₀‖ + S) := by positivity
      have e6 : (T : ℝ) * Qc = T * |Real.log P| + T * |Real.log f0| + 42 * L * X * Y * T +
          T * (‖z₀‖ + S) + T := by rw [hQc]; ring
      linarith
    linarith
  have := hbound.trans_lt (Real.exp_lt_exp.mpr hexp_lt)
  rw [Real.exp_log hf0pos] at this
  exact lt_irrefl _ this

/-- **The six exponentials theorem** (Lang 1966, Ramachandra 1968). -/
theorem six_exponentials : SixExponentials := by
  intro x y hx hy
  by_contra hcon
  push Not at hcon
  -- all six numbers are algebraic
  have halg : ∀ i j, IsAlgebraic ℚ (exp (x i * y j)) := by
    intro i j
    have := hcon i j
    rwa [Transcendental, not_not] at this
  -- the number field they generate
  set Sset : Set ℂ := Set.range (fun p : Fin 2 × Fin 3 => exp (x p.1 * y p.2)) with hSset
  set K := IntermediateField.adjoin ℚ Sset with hK
  have hint' : ∀ z ∈ Sset, IsIntegral ℚ z := by
    rintro z ⟨⟨i, j⟩, rfl⟩
    exact (halg i j).isIntegral
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hint'
  have : NumberField K := ⟨⟩
  let a : Fin 2 → Fin 3 → K := fun i j =>
    ⟨exp (x i * y j), IntermediateField.subset_adjoin ℚ Sset ⟨(i, j), rfl⟩⟩
  let σ : K →+* ℂ := algebraMap K ℂ
  have ha : ∀ i j, σ (a i j) = exp (x i * y j) := fun i j => rfl
  -- a common denominator
  classical
  obtain ⟨m, hm0, hm⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image (fun p : Fin 2 × Fin 3 => a p.1 p.2))
  set d : ℕ := m.natAbs with hd
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hm0)
  have hdint : ∀ i j, IsIntegral ℤ ((d : K) * a i j) := by
    intro i j
    have hmem := hm (a i j) (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    rw [zsmul_eq_mul] at hmem
    rcases Int.natAbs_eq m with h | h
    · have : (d : K) = (m : K) := by rw [hd, ← Int.cast_natCast, ← h]
      rw [this]; exact hmem
    · have : (d : K) = -(m : K) := by
        rw [hd, ← Int.cast_natCast]
        have h' : (m.natAbs : ℤ) = -m := by omega
        rw [h']; push_cast; ring
      rw [this, neg_mul]; exact hmem.neg
  -- a bound for the houses
  set A : ℝ := 1 + ∑ p : Fin 2 × Fin 3, house (a p.1 p.2) with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ ∑ p : Fin 2 × Fin 3, house (a p.1 p.2) :=
      sum_nonneg fun p _ => house_nonneg _
    linarith
  have hAb : ∀ i j, house (a i j) ≤ A := by
    intro i j
    have := single_le_sum (f := fun p : Fin 2 × Fin 3 => house (a p.1 p.2))
      (fun p _ => house_nonneg _) (Finset.mem_univ (i, j))
    simp only at this
    linarith
  exact six_exp_core σ hx hy a ha d hd1 hdint hA1 hAb

end StrongSix.SixExp

end

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — m × n Exponential Matrix Transcendence Threshold (∀ ℚ-Independent x₁..x_m, y₁..y_n With m, n ≥ 2 and m · n ≥ C, Some exp(x_i y_j) Is Transcendental!) (`exponential-grid-transcendence-product-cap`):
    Minimum grid size C = m * n (m, n >= 2) guaranteeing at least one transcendental exponential exp(x_i * y_j). -/
def ExponentialGridTranscendenceProductCapBound (C : ℝ) : Prop :=
  4 ≤ C ∧
  ∀ (m n : ℕ) (x : Fin m → ℂ) (y : Fin n → ℂ),
    2 ≤ m → 2 ≤ n → C ≤ ((m * n : ℕ) : ℝ) →
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ (i : Fin m) (j : Fin n), Transcendental ℚ (Complex.exp (x i * y j))

end SharpBounds

namespace SharpBounds
theorem target_bound : ExponentialGridTranscendenceProductCapBound (4.000000000001 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro m n x y hm hn hcard hx hy
  have hlarge : 3 ≤ m ∨ 3 ≤ n := by
    by_contra! h
    have em : m = 2 := by omega
    have en : n = 2 := by omega
    norm_num [em, en] at hcard
  rcases hlarge with hm' | hn'
  · let ey := Fin.castLEEmb hn
    let ex := Fin.castLEEmb hm'
    obtain ⟨i, j, h⟩ := StrongSix.SixExp.six_exponentials
      (y ∘ ey) (x ∘ ex) (hy.comp ey ey.injective) (hx.comp ex ex.injective)
    exact ⟨ex j, ey i, by simpa only [Function.comp_apply, mul_comm] using h⟩
  · let ex := Fin.castLEEmb hm
    let ey := Fin.castLEEmb hn'
    obtain ⟨i, j, h⟩ := StrongSix.SixExp.six_exponentials
      (x ∘ ex) (y ∘ ey) (hx.comp ex ex.injective) (hy.comp ey ey.injective)
    exact ⟨ex i, ey j, h⟩
example : ExponentialGridTranscendenceProductCapBound ((4000000000001 : ℝ) / 1000000000000) := by
  convert target_bound using 1 <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
