import JohnsonLindenstraussDag.Specs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-
Adapted from claytomode's Gaussian projection development and the locally verified CrowdSharp summit proof. The export below uses the exact DAG matrix-existence type.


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
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/








/-!
# The Gaussian random projection

This file defines the Johnson–Lindenstrauss random projection

`jlMap k n A x = (1/√k) • (A.mulVec x)`,

where `A : Matrix (Fin k) (Fin n) ℝ` is the (random) matrix of i.i.d. `N(0,1)`
entries, and proves the **deterministic row-product reduction**

`‖f x‖² = (1/k) · Σ_i (Aᵢ · x)²`,

expressing the squared norm of the projection as `1/k` times a sum of squared
row–vector products. Under the Gaussian law on `A`, each `Aᵢ · x` is `N(0, ‖x‖²)`
(Gaussian rotation invariance), so `k · ‖f x‖² / ‖x‖²` has the chi-squared law of
`JL.ChiSquared`; that probabilistic reduction is the one ingredient consumed as a
labeled hypothesis by the existence theorem.
-/



open scoped BigOperators

namespace JL

/-- The Johnson–Lindenstrauss random projection `f x = (1/√k) • (A.mulVec x)`. -/
noncomputable def jlMap (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) : Fin k → ℝ :=
  (Real.sqrt k)⁻¹ • A.mulVec x

@[simp] lemma jlMap_apply (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin k) :
    jlMap k n A x i = (Real.sqrt k)⁻¹ * ∑ j, A i j * x j := by
  simp [jlMap, Matrix.mulVec, dotProduct]

/-- **Deterministic row-product reduction.** The squared Euclidean norm of the
projection equals `1/k` times the sum of squared row–vector products. -/
theorem jlMap_sq_norm (k n : ℕ) (A : Matrix (Fin k) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, (jlMap k n A x i) ^ 2 = (1 / (k : ℝ)) * ∑ i, (∑ j, A i j * x j) ^ 2 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  simp only [jlMap_apply, mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  rw [inv_pow, Real.sq_sqrt hk0, one_div]

end JL
end

section
/-
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/







/-!
# The Johnson–Lindenstrauss embedding-existence theorem

The distributional norm-preservation bound (`JL.NormPreservation`) controls the
distortion of a *single* fixed vector. The JL lemma upgrades this to a *single*
realization of the random projection that simultaneously preserves **all** pairwise
distances of a finite point set, via the probabilistic method: a union bound over the
`< n²` pairs shows the total failure probability is `< 1`, so a good realization
exists.

`exists_avoiding` is the abstract probabilistic-method core; `johnson_lindenstrauss`
specializes it to pairwise-distance preservation. The per-pair concentration
hypothesis `hpair` is exactly the norm-preservation bound applied to each difference
vector `Q a - Q b` (Gaussian rotation invariance turns each into the chi-squared law),
and `hcard` is the union-bound counting condition implied by
`k ≥ ⌈8 · log n / (ε² − ε³)⌉`.
-/



open MeasureTheory ProbabilityTheory Real

namespace JL

/-- **Probabilistic method / union bound.** In a probability space, if the total
measure of a finite family of "bad" events is `< 1`, then some point avoids all of
them. -/
theorem exists_avoiding {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (B : ι → Set Ω)
    (hsum : ∑ i ∈ s, μ.real (B i) < 1) :
    ∃ ω, ∀ i ∈ s, ω ∉ B i := by
  by_contra hcon
  push Not at hcon
  have hcover : (Set.univ : Set Ω) ⊆ ⋃ i ∈ s, B i := by
    intro ω _
    obtain ⟨i, hi, hω⟩ := hcon ω
    exact Set.mem_biUnion hi hω
  have h1 : (1 : ℝ) ≤ μ.real (⋃ i ∈ s, B i) := by
    have hmono := measureReal_mono hcover (measure_ne_top μ _)
    have huniv : μ.real (Set.univ : Set Ω) = 1 := by simp [measureReal_def, measure_univ]
    rwa [huniv] at hmono
  have h2 := measureReal_biUnion_finset_le (μ := μ) s B
  linarith

/-- **Johnson–Lindenstrauss (existence form).** Given target squared distances
`D a b` and the realized squared projected distances `r a b ω`, if every pair's
distortion exceeds `ε · D a b` with probability at most `C`, and the union-bound
condition `n² · C < 1` holds, then there is a single realization `ω` that preserves
**all** pairwise (squared) distances within a factor `1 ± ε`. -/
theorem johnson_lindenstrauss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {ε C : ℝ}
    (r : Fin n → Fin n → Ω → ℝ) (D : Fin n → Fin n → ℝ)
    (hpair : ∀ a b, a ≠ b →
      μ.real {ω | ε * D a b ≤ |r a b ω - D a b|} ≤ C)
    (hC : 0 ≤ C) (hcard : (n : ℝ) ^ 2 * C < 1) :
    ∃ ω, ∀ a b, a ≠ b → |r a b ω - D a b| < ε * D a b := by
  classical
  set s : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2) with hs
  set B : Fin n × Fin n → Set Ω := fun p => {ω | ε * D p.1 p.2 ≤ |r p.1 p.2 ω - D p.1 p.2|}
    with hB
  have hsum : ∑ p ∈ s, μ.real (B p) < 1 := by
    calc ∑ p ∈ s, μ.real (B p)
        ≤ ∑ _p ∈ s, C :=
          Finset.sum_le_sum (fun p hp => hpair p.1 p.2 (Finset.mem_filter.mp hp).2)
      _ = (s.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ 2 * C := by
          apply mul_le_mul_of_nonneg_right _ hC
          have hcard_le : s.card ≤ n ^ 2 := by
            calc s.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
              _ = n ^ 2 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
          exact_mod_cast hcard_le
      _ < 1 := hcard
  obtain ⟨ω, hω⟩ := exists_avoiding (μ := μ) s B hsum
  refine ⟨ω, fun a b hab => ?_⟩
  have hmem := hω (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  simp only [hB, Set.mem_ofPred_eq, not_le] at hmem
  exact hmem

end JL
end

section
/-
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/




/-!
# The moment generating function of a squared standard Gaussian

This file proves the flagship analytic lemma of the development:
if `Z ~ N(0,1)` then for `t < 1/2`,
`E[exp (t · Z²)] = (1 - 2t)^(-1/2)`.

We phrase the right-hand side as `(√(1 - 2t))⁻¹`, which is `(1-2t)^(-1/2)`,
and which raises cleanly to the `k`-th power for the chi-squared MGF.

The proof reduces the moment generating function to a Gaussian integral via
`integral_gaussianReal_eq_integral_smul` and then evaluates it with
mathlib's `integral_gaussian`.
-/



open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace JL

/-- The standard Gaussian measure `N(0,1)` on `ℝ`. -/
noncomputable def stdGaussian : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdGaussian := by
  unfold stdGaussian; infer_instance

/-- The density of the standard Gaussian, written out. -/
lemma stdGaussian_pdf (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  rw [gaussianPDFReal]
  norm_num

/-- **Squared-Gaussian MGF.** For `t < 1/2`, the moment generating function of `Z²`
with `Z ~ N(0,1)` is `(1 - 2t)^(-1/2) = (√(1 - 2t))⁻¹`. -/
theorem sqGaussian_mgf {t : ℝ} (ht : t < 1 / 2) :
    mgf (fun x => x ^ 2) stdGaussian t = (√(1 - 2 * t))⁻¹ := by
  have hb : (0 : ℝ) < 1 / 2 - t := by linarith
  -- Unfold the MGF as a Gaussian integral.
  rw [mgf, stdGaussian, integral_gaussianReal_eq_integral_smul (by norm_num)]
  -- Rewrite the integrand as a constant times a Gaussian `exp (-(1/2 - t) x²)`.
  have hexp : ∀ x : ℝ, -x ^ 2 / 2 + t * x ^ 2 = -(1 / 2 - t) * x ^ 2 := fun x => by ring
  have hint : (fun x : ℝ => gaussianPDFReal 0 1 x • rexp (t * x ^ 2))
      = (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-(1 / 2 - t) * x ^ 2)) := by
    funext x
    rw [stdGaussian_pdf, smul_eq_mul, mul_assoc, ← Real.exp_add, hexp]
  rw [hint, integral_const_mul, integral_gaussian]
  -- Now simplify `(√(2π))⁻¹ * √(π / (1/2 - t)) = (√(1 - 2t))⁻¹`.
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hb' : (1 / 2 - t) ≠ 0 := ne_of_gt hb
  field_simp

end JL
end

section
/-
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/




/-!
# Chi-squared moment generating function and concentration

Building on `sqGaussian_mgf`, this file constructs the sum of `k` i.i.d. squared
standard Gaussians as the coordinate sum under the product measure
`gaussianVec k = Measure.pi (fun _ : Fin k => stdGaussian)`, computes its moment
generating function

`mgf (chiSq k) (gaussianVec k) t = ((1 - 2t)^(-1/2))^k`,

and derives two-sided **chi-squared tail bounds** via mathlib's Chernoff bound,
optimised at the Dasgupta–Gupta choice of `t`:

* upper: `P(S ≥ (1+ε)k) ≤ exp(-(ε² - ε³) k / 4)`,
* lower: `P(S ≤ (1-ε)k) ≤ exp(-(ε² - ε³) k / 4)`.

The analytic crux is reduced to two scalar logarithmic inequalities, proven by
the monotonicity of an explicit auxiliary function.
-/



open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace JL

/-! ## Scalar logarithmic inequalities -/

/-- `log (1 + ε) ≤ ε - ε²/2 + ε³/2` for `ε ≥ 0`. -/
lemma log_one_add_le {ε : ℝ} (hε : 0 ≤ ε) :
    Real.log (1 + ε) ≤ ε - ε ^ 2 / 2 + ε ^ 3 / 2 := by
  have hderiv : ∀ x : ℝ, -1 < x →
      HasDerivAt (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 + y))
        (1 - x + 3 / 2 * x ^ 2 - 1 / (1 + x)) x := by
    intro x hx
    have hx0 : (1 : ℝ) + x ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log hx0
    have hcomb := (((hasDerivAt_id' (x := x)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 2)).sub hlog
    exact hcomb.congr_deriv (by push_cast; ring)
  have hcont : ContinuousOn (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 + y))
      (Set.Ici 0) := fun x hx =>
    (hderiv x (by simp only [Set.mem_Ici] at hx; linarith)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 + y))
      (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    exact fun x hx =>
      (hderiv x (by simp only [Set.mem_Ioi] at hx; linarith)).differentiableAt
        |>.differentiableWithinAt
  have hmono : MonotoneOn (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 + y))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
    rw [interior_Ici]
    intro x hx
    simp only [Set.mem_Ioi] at hx
    rw [(hderiv x (by linarith)).deriv]
    have hb : (0 : ℝ) < 1 + x := by linarith
    rw [show 1 - x + 3 / 2 * x ^ 2 - 1 / (1 + x)
        = (1 / 2 * x ^ 2 + 3 / 2 * x ^ 3) / (1 + x) by field_simp; ring]
    apply div_nonneg _ hb.le
    have h2 := pow_nonneg hx.le 2
    have h3 := pow_nonneg hx.le 3
    linarith
  have key := hmono Set.self_mem_Ici (Set.mem_Ici.mpr hε) hε
  have lhs0 : (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 + y)) 0 = 0 := by simp
  have rhsε : (fun y : ℝ => y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 + y)) ε
      = ε - ε ^ 2 / 2 + ε ^ 3 / 2 - Real.log (1 + ε) := rfl
  rw [lhs0, rhsε] at key
  linarith

/-- `log (1 - ε) ≤ -ε - ε²/2 + ε³/2` for `0 ≤ ε < 1`. -/
lemma log_one_sub_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    Real.log (1 - ε) ≤ -ε - ε ^ 2 / 2 + ε ^ 3 / 2 := by
  have hderiv : ∀ x : ℝ, x < 1 →
      HasDerivAt (fun y : ℝ => -y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 - y))
        (-1 - x + 3 / 2 * x ^ 2 + 1 / (1 - x)) x := by
    intro x hx
    have hx0 : (1 : ℝ) - x ≠ 0 := by linarith
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub (1 : ℝ)).log hx0
    have hcomb := ((((hasDerivAt_id' (x := x)).neg).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 2)).sub hlog
    exact hcomb.congr_deriv (by push_cast; ring)
  have hcont : ContinuousOn (fun y : ℝ => -y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 - y))
      (Set.Ico 0 1) := fun x hx =>
    (hderiv x (Set.mem_Ico.mp hx).2).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun y : ℝ => -y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 - y))
      (interior (Set.Ico 0 1)) := by
    rw [interior_Ico]
    exact fun x hx =>
      (hderiv x (Set.mem_Ioo.mp hx).2).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (fun y : ℝ => -y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 - y))
      (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont hdiff
    rw [interior_Ico]
    intro x hx
    simp only [Set.mem_Ioo] at hx
    rw [(hderiv x hx.2).deriv]
    have hb : (0 : ℝ) < 1 - x := by linarith
    rw [show -1 - x + 3 / 2 * x ^ 2 + 1 / (1 - x)
        = (5 / 2 * x ^ 2 - 3 / 2 * x ^ 3) / (1 - x) by field_simp; ring]
    apply div_nonneg _ hb.le
    nlinarith [mul_nonneg (sq_nonneg x) (show (0 : ℝ) ≤ 5 - 3 * x by linarith), sq_nonneg x]
  have key := hmono (Set.mem_Ico.mpr ⟨le_refl 0, by norm_num⟩) (Set.mem_Ico.mpr ⟨hε, hε1⟩) hε
  have lhs0 : (fun y : ℝ => -y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 - y)) 0 = 0 := by simp
  have rhsε : (fun y : ℝ => -y - y ^ 2 / 2 + y ^ 3 / 2 - Real.log (1 - y)) ε
      = -ε - ε ^ 2 / 2 + ε ^ 3 / 2 - Real.log (1 - ε) := rfl
  rw [lhs0, rhsε] at key
  linarith

/-- The base scalar inequality controlling the upper chi-squared tail. -/
lemma scalar_upper {ε : ℝ} (h0 : 0 < ε) :
    rexp (-(ε / 2)) * √(1 + ε) ≤ rexp (-(ε ^ 2 - ε ^ 3) / 4) := by
  have hb : (0 : ℝ) < 1 + ε := by linarith
  rw [← Real.exp_log (show (0 : ℝ) < rexp (-(ε / 2)) * √(1 + ε) by positivity)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_ne_zero'.mpr hb), Real.log_exp,
    Real.log_sqrt hb.le]
  have := log_one_add_le h0.le
  linarith

/-- The base scalar inequality controlling the lower chi-squared tail. -/
lemma scalar_lower {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    rexp (ε / 2) * √(1 - ε) ≤ rexp (-(ε ^ 2 - ε ^ 3) / 4) := by
  have hb : (0 : ℝ) < 1 - ε := by linarith
  rw [← Real.exp_log (show (0 : ℝ) < rexp (ε / 2) * √(1 - ε) by positivity)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_ne_zero'.mpr hb), Real.log_exp,
    Real.log_sqrt hb.le]
  have := log_one_sub_le h0.le h1
  linarith

/-! ## The chi-squared random variable and its MGF -/

/-- The product Gaussian measure on `Fin k → ℝ`: `k` i.i.d. `N(0,1)` coordinates. -/
noncomputable def gaussianVec (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => stdGaussian)

instance (k : ℕ) : IsProbabilityMeasure (gaussianVec k) := by
  unfold gaussianVec; infer_instance

/-- The chi-squared random variable with `k` degrees of freedom: the sum of the
squared coordinates. -/
noncomputable def chiSq (k : ℕ) : (Fin k → ℝ) → ℝ := fun ω => ∑ i, (ω i) ^ 2

/-- **Chi-squared MGF.** For `t < 1/2`, `E[exp (t · S)] = ((1 - 2t)^(-1/2))^k`. -/
theorem chiSq_mgf (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    mgf (chiSq k) (gaussianVec k) t = ((√(1 - 2 * t))⁻¹) ^ k := by
  have hpi : gaussianVec k = Measure.pi (fun _ : Fin k => stdGaussian) := rfl
  have hsum : chiSq k = ∑ i, (fun ω : Fin k → ℝ => (ω i) ^ 2) := by
    funext ω; simp [chiSq, Finset.sum_apply]
  have hmeas : ∀ i : Fin k, Measurable (fun ω : Fin k → ℝ => (ω i) ^ 2) := fun i => by fun_prop
  have hlaw : ∀ i : Fin k, (gaussianVec k).map (fun ω => (ω i) ^ 2)
      = stdGaussian.map (fun x : ℝ => x ^ 2) := by
    intro i
    have hev : (gaussianVec k).map (fun a : Fin k → ℝ => a i) = stdGaussian := by
      have h := (measurePreserving_eval (μ := fun _ : Fin k => stdGaussian) i).map_eq
      rw [hpi]; simpa [Function.eval] using h
    calc (gaussianVec k).map (fun ω => (ω i) ^ 2)
        = (gaussianVec k).map ((fun x : ℝ => x ^ 2) ∘ (fun a => a i)) := rfl
      _ = ((gaussianVec k).map (fun a => a i)).map (fun x : ℝ => x ^ 2) :=
          (Measure.map_map (g := fun x : ℝ => x ^ 2) (by fun_prop) (measurable_pi_apply i)).symm
      _ = stdGaussian.map (fun x : ℝ => x ^ 2) := by rw [hev]
  have hmgf_single : ∀ i : Fin k,
      mgf (fun ω => (ω i) ^ 2) (gaussianVec k) t = (√(1 - 2 * t))⁻¹ := by
    intro i
    have hAE : AEMeasurable (fun ω : Fin k → ℝ => (ω i) ^ 2) (gaussianVec k) :=
      (hmeas i).aemeasurable
    have hAE2 : AEMeasurable (fun x : ℝ => x ^ 2) stdGaussian := by fun_prop
    rw [← mgf_id_map hAE, hlaw i, mgf_id_map hAE2, sqGaussian_mgf ht]
  have hindep : iIndepFun (fun (i : Fin k) (ω : Fin k → ℝ) => (ω i) ^ 2) (gaussianVec k) :=
    iIndepFun_pi (fun _ => (by fun_prop : AEMeasurable (fun x : ℝ => x ^ 2) stdGaussian))
  have hident : ∀ i : Fin k, ∀ j : Fin k,
      IdentDistrib (fun ω => (ω i) ^ 2) (fun ω => (ω j) ^ 2) (gaussianVec k) (gaussianVec k) := by
    intro i j
    exact ⟨(hmeas i).aemeasurable, (hmeas j).aemeasurable, by rw [hlaw i, hlaw j]⟩
  rw [hsum]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [mgf_sum_of_identDistrib hmeas hindep (fun i _ j _ => hident i j)
      (Finset.mem_univ (⟨0, hk⟩ : Fin k)) t, hmgf_single, Finset.card_univ, Fintype.card_fin]

/-- Integrability of `exp (t · Z²)` against `N(0,1)` for `t < 1/2`. -/
lemma integrable_exp_mul_sq {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => rexp (t * x ^ 2)) stdGaussian := by
  have hb : (0 : ℝ) < 1 / 2 - t := by linarith
  rw [stdGaussian, gaussianReal_of_var_ne_zero _ (show (1 : ℝ≥0) ≠ 0 by norm_num),
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))]
  have heq : (fun x : ℝ => (gaussianPDF 0 1 x).toReal • rexp (t * x ^ 2))
      = (fun x : ℝ => (√(2 * π))⁻¹ * rexp (-(1 / 2 - t) * x ^ 2)) := by
    funext x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
      stdGaussian_pdf, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- Integrability of `exp (t · S)` for `t < 1/2`. -/
theorem integrable_exp_mul_chiSq (k : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun ω => rexp (t * chiSq k ω)) (gaussianVec k) := by
  have hfac : (fun ω => rexp (t * chiSq k ω))
      = (fun ω : Fin k → ℝ => ∏ i, rexp (t * (ω i) ^ 2)) := by
    funext ω
    rw [chiSq, Finset.mul_sum, Real.exp_sum]
  rw [hfac]
  exact Integrable.fintype_prod (f := fun _ x => rexp (t * x ^ 2))
    (fun _ => integrable_exp_mul_sq ht)

/-! ## Two-sided chi-squared tail bounds -/

/-- **Upper chi-squared tail.** `P(S ≥ (1+ε)k) ≤ exp(-(ε² - ε³) k / 4)`. -/
theorem chiSq_upper_tail (k : ℕ) {ε : ℝ} (h0 : 0 < ε) :
    (gaussianVec k).real {ω | (1 + ε) * (k : ℝ) ≤ chiSq k ω}
      ≤ rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4) := by
  have hε1 : (0 : ℝ) < 1 + ε := by linarith
  set t : ℝ := ε / (2 * (1 + ε)) with ht_def
  have ht0 : 0 ≤ t := by rw [ht_def]; exact div_nonneg h0.le (by linarith)
  have ht_half : t < 1 / 2 := by
    rw [ht_def, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + ε))]; linarith
  have hmgf_eq : (√(1 - 2 * t))⁻¹ = √(1 + ε) := by
    rw [show (1 : ℝ) - 2 * t = (1 + ε)⁻¹ by rw [ht_def]; field_simp; ring,
      Real.sqrt_inv, inv_inv]
  have hcher := measure_ge_le_exp_mul_mgf (X := chiSq k) (μ := gaussianVec k)
    ((1 + ε) * (k : ℝ)) ht0 (integrable_exp_mul_chiSq k ht_half)
  rw [chiSq_mgf k ht_half, hmgf_eq] at hcher
  refine hcher.trans ?_
  have hexp1 : -t * ((1 + ε) * (k : ℝ)) = (k : ℝ) * (-(ε / 2)) := by
    rw [ht_def]; field_simp
  have hexp2 : -(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4 = (k : ℝ) * (-(ε ^ 2 - ε ^ 3) / 4) := by ring
  rw [hexp1, hexp2, Real.exp_nat_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (scalar_upper h0) k

/-- **Lower chi-squared tail.** `P(S ≤ (1-ε)k) ≤ exp(-(ε² - ε³) k / 4)`. -/
theorem chiSq_lower_tail (k : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (gaussianVec k).real {ω | chiSq k ω ≤ (1 - ε) * (k : ℝ)}
      ≤ rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4) := by
  have hε1 : (0 : ℝ) < 1 - ε := by linarith
  set t : ℝ := -(ε / (2 * (1 - ε))) with ht_def
  have ht_neg : t ≤ 0 := by
    rw [ht_def, neg_nonpos]; exact div_nonneg h0.le (by linarith)
  have ht_half : t < 1 / 2 := lt_of_le_of_lt ht_neg (by norm_num)
  have hmgf_eq : (√(1 - 2 * t))⁻¹ = √(1 - ε) := by
    rw [show (1 : ℝ) - 2 * t = (1 - ε)⁻¹ by rw [ht_def]; field_simp; ring,
      Real.sqrt_inv, inv_inv]
  have hcher := measure_le_le_exp_mul_mgf (X := chiSq k) (μ := gaussianVec k)
    ((1 - ε) * (k : ℝ)) ht_neg (integrable_exp_mul_chiSq k ht_half)
  rw [chiSq_mgf k ht_half, hmgf_eq] at hcher
  refine hcher.trans ?_
  have hexp1 : -t * ((1 - ε) * (k : ℝ)) = (k : ℝ) * (ε / 2) := by
    rw [ht_def]; field_simp
  have hexp2 : -(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4 = (k : ℝ) * (-(ε ^ 2 - ε ^ 3) / 4) := by ring
  rw [hexp1, hexp2, Real.exp_nat_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (scalar_lower h0 h1) k

end JL
end

section
/-
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/




/-!
# Distributional Johnson–Lindenstrauss norm preservation

Combining the two one-sided chi-squared tail bounds of `JL.ChiSquared` via a union
bound gives the **two-sided distributional JL guarantee**, stated here in its core
chi-squared form: with `S = ∑ gᵢ²` a sum of `k` i.i.d. squared standard Gaussians,

`P( S ∉ ((1-ε)k, (1+ε)k) ) ≤ 2·exp(-(ε² - ε³) k / 4)`.

Since `‖f x‖² / ‖x‖² = S / k` for the Gaussian random projection `f` (Gaussian
rotation invariance), this is exactly the statement that `f` preserves the squared
norm of any fixed vector to within a factor `1 ± ε`, except with the stated failure
probability.
-/



open MeasureTheory ProbabilityTheory Real

namespace JL

/-- **Two-sided chi-squared concentration / JL norm preservation.**
The probability that the chi-squared sum leaves the window `((1-ε)k, (1+ε)k)` is at
most `2·exp(-(ε² - ε³) k / 4)`. -/
theorem chiSq_concentration (k : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (gaussianVec k).real
        {ω | (1 + ε) * (k : ℝ) ≤ chiSq k ω ∨ chiSq k ω ≤ (1 - ε) * (k : ℝ)}
      ≤ 2 * rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4) := by
  rw [Set.ofPred_or]
  refine (measureReal_union_le _ _).trans ?_
  have hu := chiSq_upper_tail k h0
  have hl := chiSq_lower_tail k h0 h1
  linarith

/-- The same guarantee phrased through the normalised squared norm `S / k`: the
relative deviation `|S/k - 1|` reaches `ε` with probability at most
`2·exp(-(ε² - ε³) k / 4)`. -/
theorem jl_norm_preservation (k : ℕ) (hk : 0 < k) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (gaussianVec k).real {ω | ε ≤ |chiSq k ω / (k : ℝ) - 1|}
      ≤ 2 * rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hset : {ω : Fin k → ℝ | ε ≤ |chiSq k ω / (k : ℝ) - 1|}
      = {ω | (1 + ε) * (k : ℝ) ≤ chiSq k ω ∨ chiSq k ω ≤ (1 - ε) * (k : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hrw : chiSq k ω / (k : ℝ) - 1 = (chiSq k ω - (k : ℝ)) / (k : ℝ) := by
      rw [sub_div, div_self hkne]
    rw [hrw, abs_div, abs_of_pos hkR, le_div_iff₀ hkR, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
  rw [hset]
  exact chiSq_concentration k h0 h1

end JL
end

section
/-
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/








/-!
# Gaussian rotation invariance: the projection ↔ chi-squared link

This file closes the substantive gap between the abstract chi-squared concentration of
`JL.NormPreservation` and the *actual* Gaussian random projection `jlMap` of
`JL.Projection`.

The key probabilistic fact is **Gaussian rotation invariance**: if the entries of the
matrix `A : Matrix (Fin k) (Fin n) ℝ` are i.i.d. `N(0,1)`, then for a fixed unit vector
`u` (`∑ⱼ uⱼ² = 1`) the `k` row–vector products `Aᵢ · u` are themselves i.i.d. `N(0,1)`.
Concretely, the i.i.d. Gaussian matrix measure pushes forward under `A ↦ A.mulVec u` to
`gaussianVec k`:

`(gaussianMatrix k n).map (fun A i ↦ ∑ⱼ Aᵢⱼ uⱼ) = gaussianVec k`.

The single-coordinate version (`map_dotProduct_gaussianReal`) is proven through mathlib's
multivariate-Gaussian machinery (`ProbabilityTheory.stdGaussian`, its invariance and dual
variance lemmas); the `k`-fold independence is assembled with `Measure.pi_map_pi`.

Combining this with the deterministic identity `‖jlMap A x‖² = (1/k)·∑ᵢ(Aᵢ·x)²`
(`jlMap_sq_norm`) transports `jl_norm_preservation` to a genuine concentration bound on
the projected squared norm `∑ᵢ (jlMap A w i)²` of any fixed `w ≠ 0` (`jlMap_concentration`).
-/



open MeasureTheory ProbabilityTheory Real

namespace JL

/-! ## Single-coordinate rotation invariance -/

/-- **Single-coordinate Gaussian rotation invariance.** For a unit vector `u`
(`∑ⱼ uⱼ² = 1`), the linear form `row ↦ ∑ⱼ rowⱼ · uⱼ` pushes the i.i.d. standard Gaussian
product measure forward to the standard normal `N(0,1)`. -/
theorem map_dotProduct_gaussianReal {n : ℕ} (u : Fin n → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    (gaussianVec n).map (fun row : Fin n → ℝ => ∑ j, row j * u j) = gaussianReal 0 1 := by
  classical
  set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u with hy
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ y with hL
  have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by fun_prop
  have hLmeas : Measurable (⇑L) := L.continuous.measurable
  have hcomp : (fun row : Fin n → ℝ => ∑ j, row j * u j)
      = (⇑L) ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    funext row
    change ∑ j, row j * u j = L (WithLp.toLp 2 row)
    rw [hL, innerSL_apply_apply, hy, PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hpiStd : (gaussianVec n).map (WithLp.toLp 2)
      = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    have hpi : gaussianVec n = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := rfl
    rw [hpi]; exact map_pi_eq_stdGaussian
  have hgl : HasGaussianLaw (⇑L) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    IsGaussian.hasGaussianLaw_id.map L
  have hLsq : ‖L‖ ^ 2 = 1 := by
    rw [hL, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
    simpa [hy] using hu
  calc (gaussianVec n).map (fun row : Fin n → ℝ => ∑ j, row j * u j)
      = (gaussianVec n).map ((⇑L) ∘ (WithLp.toLp 2)) := by rw [hcomp]
    _ = ((gaussianVec n).map (WithLp.toLp 2)).map (⇑L) := (Measure.map_map hLmeas htoLp).symm
    _ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).map (⇑L) := by rw [hpiStd]
    _ = gaussianReal 0 1 := by
        rw [hgl.map_eq_gaussianReal, integral_strongDual_stdGaussian L,
          variance_dual_stdGaussian L, hLsq, Real.toNNReal_one]

/-! ## The i.i.d. Gaussian matrix and the multi-row link -/

/-- The i.i.d. `N(0,1)` matrix measure on `Fin k → Fin n → ℝ`: every entry is an
independent standard Gaussian. -/
noncomputable def gaussianMatrix (k n : ℕ) : Measure (Fin k → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin k => gaussianVec n)

instance (k n : ℕ) : IsProbabilityMeasure (gaussianMatrix k n) := by
  unfold gaussianMatrix; infer_instance

/-- **Projection ↔ chi-squared link.** For a unit vector `u`, the i.i.d. Gaussian matrix
pushes forward under `A ↦ A.mulVec u` to `gaussianVec k`: the `k` row–vector products are
i.i.d. `N(0,1)`. -/
theorem gaussianMatrix_map_dotProduct {k n : ℕ} (u : Fin n → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    (gaussianMatrix k n).map (fun A i => ∑ j, A i j * u j) = gaussianVec k := by
  have hAE : AEMeasurable (fun row : Fin n → ℝ => ∑ j, row j * u j) (gaussianVec n) :=
    (by fun_prop : Measurable (fun row : Fin n → ℝ => ∑ j, row j * u j)).aemeasurable
  have hrow := map_dotProduct_gaussianReal u hu
  have : IsProbabilityMeasure ((gaussianVec n).map (fun row : Fin n → ℝ => ∑ j, row j * u j)) := by
    rw [hrow]; infer_instance
  have e1 : (Measure.pi (fun _ : Fin k => gaussianVec n)).map
        (fun A i => (fun row : Fin n → ℝ => ∑ j, row j * u j) (A i))
      = Measure.pi
          (fun _ : Fin k => (gaussianVec n).map (fun row : Fin n → ℝ => ∑ j, row j * u j)) :=
    Measure.pi_map_pi (μ := fun _ : Fin k => gaussianVec n)
      (f := fun _ : Fin k => fun row : Fin n → ℝ => ∑ j, row j * u j) (fun _ => hAE)
  calc (gaussianMatrix k n).map (fun A i => ∑ j, A i j * u j)
      = Measure.pi
          (fun _ : Fin k => (gaussianVec n).map (fun row : Fin n → ℝ => ∑ j, row j * u j)) :=
        e1
    _ = Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by simp only [hrow]
    _ = gaussianVec k := rfl

/-! ## Projection-level norm-preservation -/

/-- **Distributional norm preservation of the Gaussian projection.** For any fixed nonzero
vector `w`, the squared norm `∑ᵢ (jlMap A w i)²` of its Gaussian projection deviates from
`‖w‖² = ∑ⱼ wⱼ²` by a relative factor `ε` with probability at most
`2·exp(-(ε² - ε³) k / 4)`. This is `jl_norm_preservation` transported to the real
projection via Gaussian rotation invariance. -/
theorem jlMap_concentration {k n : ℕ} (hk : 0 < k) (w : Fin n → ℝ)
    (hw : ∑ j, w j ^ 2 ≠ 0) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (gaussianMatrix k n).real
        {A | ε * (∑ j, w j ^ 2) ≤ |(∑ i, (jlMap k n A w i) ^ 2) - (∑ j, w j ^ 2)|}
      ≤ 2 * rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4) := by
  classical
  have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set Nw : ℝ := ∑ j, w j ^ 2 with hNw
  have hNwpos : 0 < Nw := lt_of_le_of_ne (by positivity) (Ne.symm hw)
  have hNwne : Nw ≠ 0 := hNwpos.ne'
  set u : Fin n → ℝ := fun j => (Real.sqrt Nw)⁻¹ * w j with hu_def
  have hu : ∑ j, u j ^ 2 = 1 := by
    simp only [hu_def, mul_pow]
    rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hNwpos.le, ← hNw, inv_mul_cancel₀ hNwne]
  set gmap : (Fin k → Fin n → ℝ) → (Fin k → ℝ) := fun A i => ∑ j, A i j * u j with hgmap
  have hrow_eq : ∀ (A : Fin k → Fin n → ℝ) (i : Fin k),
      gmap A i = (Real.sqrt Nw)⁻¹ * ∑ j, A i j * w j := by
    intro A i
    simp only [hgmap, hu_def, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hkey : ∀ A : Fin k → Fin n → ℝ,
      chiSq k (gmap A) = Nw⁻¹ * ∑ i, (∑ j, A i j * w j) ^ 2 := by
    intro A
    simp only [chiSq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hrow_eq, mul_pow, inv_pow, Real.sq_sqrt hNwpos.le]
  have hPeq : ∀ A : Fin k → Fin n → ℝ,
      ∑ i, (∑ j, A i j * w j) ^ 2 = (k : ℝ) * ∑ i, (jlMap k n A w i) ^ 2 := by
    intro A
    rw [jlMap_sq_norm k n A w]
    field_simp
  have hchidiv : ∀ A : Fin k → Fin n → ℝ,
      chiSq k (gmap A) / (k : ℝ) = Nw⁻¹ * ∑ i, (jlMap k n A w i) ^ 2 := by
    intro A
    rw [hkey, hPeq]
    field_simp
  have hSmeas : MeasurableSet {ω : Fin k → ℝ | ε ≤ |chiSq k ω / (k : ℝ) - 1|} := by
    apply measurableSet_le measurable_const
    have : Measurable (fun ω : Fin k → ℝ => chiSq k ω) := by unfold chiSq; fun_prop
    fun_prop
  have hgmeas : Measurable gmap := by simp only [hgmap]; fun_prop
  have hsetEq : {A : Fin k → Fin n → ℝ | ε * Nw ≤ |(∑ i, (jlMap k n A w i) ^ 2) - Nw|}
      = gmap ⁻¹' {ω : Fin k → ℝ | ε ≤ |chiSq k ω / (k : ℝ) - 1|} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hchidiv,
      show Nw⁻¹ * (∑ i, (jlMap k n A w i) ^ 2) - 1
          = ((∑ i, (jlMap k n A w i) ^ 2) - Nw) / Nw by field_simp,
      abs_div, abs_of_pos hNwpos, le_div_iff₀ hNwpos]
  have hreal : (gaussianMatrix k n).real
        {A | ε * Nw ≤ |(∑ i, (jlMap k n A w i) ^ 2) - Nw|}
      = (gaussianVec k).real {ω : Fin k → ℝ | ε ≤ |chiSq k ω / (k : ℝ) - 1|} := by
    rw [measureReal_def, measureReal_def, hsetEq, ← Measure.map_apply hgmeas hSmeas]
    simp only [hgmap]
    rw [gaussianMatrix_map_dotProduct u hu]
  rw [hreal]
  exact jl_norm_preservation k hk h0 h1

end JL
end

section
/-
Copyright (c) 2026 claytomode. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: claytomode
-/







/-!
# The end-to-end Gaussian Johnson–Lindenstrauss theorem

This file assembles the complete Johnson–Lindenstrauss statement for an *arbitrary finite
point set* in a Euclidean space, with the target dimension `k` **explicitly bounded** (not
merely assumed via an abstract counting hypothesis):

> For any `m` points `p : Fin m → EuclideanSpace ℝ (Fin d)` and any
> `0 < ε < 1`, if the projection dimension satisfies
> `4 · log (2 m²) < (ε² − ε³) · k`, then there EXISTS a Gaussian random projection matrix
> `A : Fin k → Fin d → ℝ` such that *every* pairwise squared distance is preserved within a
> relative factor `1 ± ε`.

The proof combines:

* `jlMap_concentration` (`JL.Rotation`): the per-vector concentration bound for the *real*
  Gaussian projection, obtained through Gaussian rotation invariance;
* `card_condition`: the elementary derivation that the dimension bound on `k` discharges the
  union-bound counting condition `m² · C < 1` with `C = 2·exp(-(ε²−ε³)k/4)`;
* `johnson_lindenstrauss` (`JL.Lemma`): the abstract probabilistic-method union bound, which
  is kept as a standalone lemma.
-/



open MeasureTheory ProbabilityTheory Real

namespace JL

/-- **Dimension bound discharges the counting condition.** If
`4·log(2 m²) < (ε²−ε³)·k`, then the union-bound condition `m²·C < 1` holds for the JL
failure probability `C = 2·exp(-(ε²−ε³)k/4)`. -/
theorem card_condition {m k : ℕ} {ε : ℝ}
    (hdim : 4 * Real.log (2 * (m : ℝ) ^ 2) < (ε ^ 2 - ε ^ 3) * (k : ℝ)) :
    (m : ℝ) ^ 2 * (2 * rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4)) < 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
    have h2m : 0 < 2 * (m : ℝ) ^ 2 := by positivity
    have hlog : Real.log (2 * (m : ℝ) ^ 2) < (ε ^ 2 - ε ^ 3) * (k : ℝ) / 4 := by linarith
    have hrw : (m : ℝ) ^ 2 * (2 * rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4))
        = rexp (Real.log (2 * (m : ℝ) ^ 2) + -(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4) := by
      rw [Real.exp_add, Real.exp_log h2m]; ring
    rw [hrw, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith

/-- **Johnson–Lindenstrauss (end-to-end Gaussian form).** For an arbitrary set of `m`
distinct points in `EuclideanSpace ℝ (Fin d)`, any `0 < ε < 1`, and any target dimension
`k` with `4·log(2 m²) < (ε²−ε³)·k`, there exists a Gaussian projection matrix
`A : Fin k → Fin d → ℝ` whose induced map `jlMap k d A` preserves all pairwise squared
distances to within a factor `1 ± ε`. -/
theorem johnson_lindenstrauss_pointset {m d k : ℕ} (hk : 0 < k)
    (p : Fin m → EuclideanSpace ℝ (Fin d)) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hp : ∀ a b, a ≠ b → p a ≠ p b)
    (hdim : 4 * Real.log (2 * (m : ℝ) ^ 2) < (ε ^ 2 - ε ^ 3) * (k : ℝ)) :
    ∃ A : Fin k → Fin d → ℝ, ∀ a b, a ≠ b →
      |(∑ i, (jlMap k d A (fun j => (p a - p b) j) i) ^ 2) - ‖p a - p b‖ ^ 2|
        < ε * ‖p a - p b‖ ^ 2 := by
  apply johnson_lindenstrauss (μ := gaussianMatrix k d)
    (C := 2 * rexp (-(ε ^ 2 - ε ^ 3) * (k : ℝ) / 4))
    (r := fun a b A => ∑ i, (jlMap k d A (fun j => (p a - p b) j) i) ^ 2)
    (D := fun a b => ‖p a - p b‖ ^ 2)
  · intro a b hab
    have hne : p a - p b ≠ 0 := sub_ne_zero.mpr (hp a b hab)
    have hwne : ∑ j, ((p a - p b) j) ^ 2 ≠ 0 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hnorm : ∑ j, ((p a - p b) j) ^ 2 = ‖p a - p b‖ ^ 2 :=
      (EuclideanSpace.real_norm_sq_eq _).symm
    have hconc := jlMap_concentration hk (fun j => (p a - p b) j) hwne h0 h1
    rw [hnorm] at hconc
    exact hconc
  · positivity
  · exact card_condition hdim

end JL
end

/- Namespace adapter for CrowdSharp record 4034, contributed by albenweeks. -/
namespace JohnsonLindenstraussDag.UnionBoundRademacherJlExistenceWitness

theorem union_bound_jl_exist_ok : Specs.UnionBoundRademacherJlExistenceWitnessSpec := by
  classical
  intro n D k X ε hn hD hk he₀ he₁ hdim
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hnR
  have hlog : Real.log (2 * (n : ℝ)^2) = Real.log 2 + 2 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  have hdim' : 4 * Real.log (2 * (n : ℝ)^2) < (ε^2-ε^3)*(k : ℝ) := by
    have hh := (div_le_iff₀ (sq_pos_of_pos he₀)).mp hdim
    have hgap := mul_pos (show 0 < 1/2-ε by linarith) (mul_pos (sq_pos_of_pos he₀) hkR)
    nlinarith [hgap]
  let w := fun u v j => X u j - X v j
  let q := fun u v => ∑ j, (w u v j)^2
  let dist := fun u v => if q u v = 0 then (1 : ℝ) else q u v
  let projected := fun u v (A : Matrix (Fin k) (Fin D) ℝ) =>
    if q u v = 0 then (1 : ℝ) else ∑ i, (JL.jlMap k D A (w u v) i)^2
  let c := 2 * Real.exp (-(ε^2-ε^3)*(k : ℝ)/4)
  have ht := JL.card_condition hdim'
  have hmatch : ∃ A : Matrix (Fin k) (Fin D) ℝ,
      ∀ u v, u ≠ v → |projected u v A - dist u v| < ε * dist u v :=
    JL.johnson_lindenstrauss (μ := JL.gaussianMatrix k D)
    (C := c) projected dist (by
      intro u v _
      by_cases hv : q u v = 0
      · simp [dist,projected,hv,c,show ¬ ε ≤ 0 from not_le_of_gt he₀] <;> positivity
      · simpa only [dist,projected,hv,ite_false,q,c] using
          JL.jlMap_concentration (show 0 < k by omega) (w u v) hv he₀ (by linarith))
    (by dsimp [c]; positivity) ht
  obtain ⟨A,hA⟩ := hmatch
  refine ⟨fun i j => (Real.sqrt k)⁻¹ * A i j, ?_⟩
  intro u v
  by_cases hv : q u v = 0
  · have hzero (j : Fin D) : w u v j = 0 :=
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) => sq_nonneg (w u v i))).mp hv j (Finset.mem_univ _))
    have hz (j : Fin D) : X u j - X v j = 0 := hzero j
    simp [hz]
  · have huv : u ≠ v := by
      intro h
      subst v
      apply hv
      simp [q,w]
    have habs := hA u v huv
    simp only [dist,projected,hv,ite_false] at habs
    have h := abs_lt.mp habs
    have hlin : ∀ i : Fin k, (∑ j, ((Real.sqrt k)⁻¹ * A i j) * w u v j) =
        JL.jlMap k D A (w u v) i := by
      intro i
      rw [JL.jlMap_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change (1-ε)*q u v ≤ (∑ i, (∑ j, ((Real.sqrt k)⁻¹*A i j)*w u v j)^2) ∧
      (∑ i, (∑ j, ((Real.sqrt k)⁻¹*A i j)*w u v j)^2) ≤ (1+ε)*q u v
    simp only [hlin]
    constructor <;> linarith [h.1,h.2]

#print axioms union_bound_jl_exist_ok
end JohnsonLindenstraussDag.UnionBoundRademacherJlExistenceWitness
