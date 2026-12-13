import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Polyrith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

section
/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19PomeranceAmicableUpperBound (α : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19PomeranceAmicableUpperBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under po/b19-pomerance-amicable-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Pomerance (2015) amicable-number upper-density exponent `α`:
    there exists `c > 0` and `x₀ ≥ 16` such that `A(x) ≤ x * exp(-c * (log x)^α)` (`α = 1/2`). -/
def B19PomeranceAmicableUpperBound (α : ℝ) : Prop :=
  let s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d
  let isAmicable (n : ℕ) : Prop := 1 ≤ n ∧ s n ≠ n ∧ s (s n) = n
  ∃ c x0 : ℝ, 0 < c ∧ 16 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
    (((Finset.Icc 1 (Nat.floor x)).filter (fun n => isAmicable n)).card : ℝ) ≤
      x * Real.exp (-c * (Real.log x) ^ α)

end SharpBounds
end

section
/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22AmicableDensityPomeranceExpBound (θ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22AmicableDensityPomeranceExpBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under am/b22-amicable-density-pomerance-exp/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Pomerance (2015) upper bound on the count `A(x)` of amicable
    numbers `≤ x`: for every `ε > 0`, eventually `A(x) ≤ x * exp(-(log x)^(1 - θ - ε))`
    (Pomerance 2015: `exp(-√(log x))`, i.e., `θ = 1/2`). -/
def B22AmicableDensityPomeranceExpBound (θ : ℝ) : Prop :=
  let s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d
  let isAmicable (n : ℕ) : Prop := 1 ≤ n ∧ s n ≠ n ∧ s (s n) = n
  ∀ ε : ℝ, 0 < ε → ∃ x0 : ℝ, 16 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x →
    (((Finset.Icc 1 (Nat.floor x)).filter (fun n => isAmicable n)).card : ℝ) ≤
      x * Real.exp (-((Real.log x) ^ (1 - θ - ε)))

end SharpBounds
end




/-
Adapted from https://github.com/twonth/amicable-numbers-lean/tree/cf43f38c7e1ba46c7825a5d2a2f0ebe85865089c

MIT License

Copyright (c) 2026 Paul Pollack

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
/-
PrimeNumberTheoremAnd\LICENSE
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


/- Reconstruction -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


/-!
Checked components of the amicable-number manuscript audit.
This file does NOT prove the asymptotic counting theorem.
It imports only the Lean standard library, not any analytic assumptions.
-/

namespace AmicableAudit

theorem eliminatePrime (m m' p p' s s' a a' : Int)
    (h1 : m' * p' = p * s + a)
    (h2 : m * p = p' * s' + a') :
    p' * (m * m' - s * s') = m * a + s * a' := by
  grind

theorem eliminatePrimeWithDivisor (m p D M s a b c : Int)
    (hs : s = a - m)
    (h1 : D * M = p * s + a)
    (h2 : b * c = p * m + D * M) :
    s * b * c = a * D * M - m * a := by
  grind

theorem reducedDenominatorsEqual (a₁ a₂ r₁ r₂ u₁ v₁ u₂ v₂ : Int)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbez₁ : u₁ * a₁ + v₁ * r₁ = 1)
    (hbez₂ : u₂ * a₂ + v₂ * r₂ = 1)
    (hcross : a₁ * r₂ = a₂ * r₁) : r₁ = r₂ := by
  have hd₁ : r₁ ∣ r₂ := by
    refine ⟨u₁ * a₂ + v₁ * r₂, ?_⟩
    grind
  have hd₂ : r₂ ∣ r₁ := by
    refine ⟨u₂ * a₁ + v₂ * r₁, ?_⟩
    grind
  exact Int.dvd_antisymm (by omega) (by omega) hd₁ hd₂

theorem determinantDivisible (s m V a₁ a₂ r₁ r₂ u v : Int)
    (hinv : u * s + v * V = 1)
    (h₁ : V ∣ s * a₁ - m * r₁)
    (h₂ : V ∣ s * a₂ - m * r₂) :
    V ∣ a₁ * r₂ - a₂ * r₁ := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  refine ⟨u * (k₁ * r₂ - k₂ * r₁) + v * (a₁ * r₂ - a₂ * r₁), ?_⟩
  grind

theorem smallMultipleIsZero (V z : Int) (hV : 0 < V)
    (hd : V ∣ z) (hlo : -V < z) (hhi : z < V) : z = 0 := by
  obtain ⟨k, hk⟩ := hd
  have : k = 0 := by
    by_cases hneg : k < 0
    · have hmul := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ V by omega)
      have : V * k ≤ -V := by simpa using hmul
      omega
    · by_cases hpos : 0 < k
      · have hmul := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ V by omega)
        have : V ≤ V * k := by simpa using hmul
        omega
      · omega
  grind

theorem reconstructionUnique (s m V a₁ a₂ r₁ r₂ u v u₁ v₁ u₂ v₂ : Int)
    (hV : 0 < V) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hinv : u * s + v * V = 1)
    (hbez₁ : u₁ * a₁ + v₁ * r₁ = 1)
    (hbez₂ : u₂ * a₂ + v₂ * r₂ = 1)
    (h₁ : V ∣ s * a₁ - m * r₁)
    (h₂ : V ∣ s * a₂ - m * r₂)
    (hlo : -V < a₁ * r₂ - a₂ * r₁)
    (hhi : a₁ * r₂ - a₂ * r₁ < V) : r₁ = r₂ := by
  have hd := determinantDivisible s m V a₁ a₂ r₁ r₂ u v hinv h₁ h₂
  have hz := smallMultipleIsZero V (a₁ * r₂ - a₂ * r₁) hV hd hlo hhi
  exact reducedDenominatorsEqual a₁ a₂ r₁ r₂ u₁ v₁ u₂ v₂ hr₁ hr₂
    hbez₁ hbez₂ (by omega)

theorem cancelCoprimeFactor (D a b : Int) (hg : Int.gcd D a = 1)
    (hd : D ∣ a * b) : D ∣ b := by
  have h := Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  simpa [hg] using h

theorem reducedDenominatorsEqualGcd (a₁ a₂ r₁ r₂ : Int)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hg₁ : Int.gcd r₁ a₁ = 1) (hg₂ : Int.gcd r₂ a₂ = 1)
    (hcross : a₁ * r₂ = a₂ * r₁) : r₁ = r₂ := by
  have hd₁ : r₁ ∣ a₁ * r₂ := by
    refine ⟨a₂, ?_⟩
    grind
  have hd₂ : r₂ ∣ a₂ * r₁ := by
    refine ⟨a₁, ?_⟩
    grind
  exact Int.dvd_antisymm (by omega) (by omega)
    (cancelCoprimeFactor r₁ a₁ r₂ hg₁ hd₁)
    (cancelCoprimeFactor r₂ a₂ r₁ hg₂ hd₂)

/-- The reduced-ratio reconstruction argument in both cases of the manuscript.
Take s = sigma(m), a_i = sigma(r_i). All hypotheses are displayed explicitly. -/
theorem reconstructionUniqueGcd (s m V a₁ a₂ r₁ r₂ : Int)
    (hV : 0 < V) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hs : Int.gcd V s = 1)
    (hg₁ : Int.gcd r₁ a₁ = 1) (hg₂ : Int.gcd r₂ a₂ = 1)
    (h₁ : V ∣ s * a₁ - m * r₁)
    (h₂ : V ∣ s * a₂ - m * r₂)
    (hlo : -V < a₁ * r₂ - a₂ * r₁)
    (hhi : a₁ * r₂ - a₂ * r₁ < V) : r₁ = r₂ := by
  have hd : V ∣ s * (a₁ * r₂ - a₂ * r₁) := by
    obtain ⟨k₁, hk₁⟩ := h₁
    obtain ⟨k₂, hk₂⟩ := h₂
    refine ⟨k₁ * r₂ - k₂ * r₁, ?_⟩
    grind
  have hz := smallMultipleIsZero V (a₁ * r₂ - a₂ * r₁) hV
    (cancelCoprimeFactor V s _ hs hd) hlo hhi
  exact reducedDenominatorsEqualGcd a₁ a₂ r₁ r₂ hr₁ hr₂ hg₁ hg₂ (by omega)

/-- The prime-variable reconstruction in Case I, expressed without primality:
coprimality of the coefficient and a single residue interval suffice. -/
theorem linearResidueUnique (p s a R₁ R₂ : Int)
    (hp : 0 < p) (hcop : Int.gcd p s = 1)
    (h₁ : p ∣ s * R₁ + a) (h₂ : p ∣ s * R₂ + a)
    (hl₁ : 0 ≤ R₁) (hl₂ : 0 ≤ R₂)
    (hu₁ : R₁ < p) (hu₂ : R₂ < p) : R₁ = R₂ := by
  have hd : p ∣ s * (R₁ - R₂) := by
    obtain ⟨k₁, hk₁⟩ := h₁
    obtain ⟨k₂, hk₂⟩ := h₂
    refine ⟨k₁ - k₂, ?_⟩
    grind
  have hz := smallMultipleIsZero p (R₁ - R₂) hp
    (cancelCoprimeFactor p s _ hcop hd) (by omega) (by omega)
  omega

theorem reducedRatioFromPartner (r a s m n : Int)
    (hn : n = s * a - m * r) (hcop : Int.gcd r n = 1) :
    Int.gcd r a = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro c hcr hca
  have hcn : c ∣ n := by
    obtain ⟨j, hj⟩ := hcr
    obtain ⟨k, hk⟩ := hca
    refine ⟨s * k - m * j, ?_⟩
    grind
  exact Int.gcd_eq_one_iff.mp hcop c hcr hcn

theorem invertibleCoefficientFromPartner (V s a m r : Int)
    (hcong : V ∣ s * a - m * r) (hcop : Int.gcd V (m * r) = 1) :
    Int.gcd V s = 1 := by
  apply Int.gcd_eq_one_iff.mpr
  intro c hcV hcs
  have hcmr : c ∣ m * r := by
    obtain ⟨j, hj⟩ := hcV
    obtain ⟨k, hk⟩ := hcs
    obtain ⟨l, hl⟩ := hcong
    refine ⟨k * a - j * l, ?_⟩
    grind
  exact Int.gcd_eq_one_iff.mp hcop c hcV hcmr

#print axioms eliminatePrime
#print axioms eliminatePrimeWithDivisor
#print axioms reducedDenominatorsEqual
#print axioms determinantDivisible
#print axioms smallMultipleIsZero
#print axioms reconstructionUnique
#print axioms cancelCoprimeFactor
#print axioms reducedDenominatorsEqualGcd
#print axioms reconstructionUniqueGcd
#print axioms linearResidueUnique
#print axioms reducedRatioFromPartner
#print axioms invertibleCoefficientFromPartner

end AmicableAudit

end


/- ManuscriptArithmetic -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


/-!
Definitions and arithmetic identities for the actual manuscript.
The final bound is DEFINED as a proposition, not asserted or proved here.
-/
namespace AmicableManuscript

def sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n
def s (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

def Amicable (n n' : ℕ) : Prop :=
  0 < n ∧ 0 < n' ∧ n ≠ n' ∧ s n = n' ∧ s n' = n

noncomputable def A (x : ℝ) : ℕ := by
  classical
  exact ((Finset.range (⌊x⌋₊ + 1)).filter (fun n => ∃ n', Amicable n n')).card

noncomputable def S (x : ℝ) : ℝ :=
  Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)

noncomputable def L (x : ℝ) : ℝ := Real.exp (S x)

/-- The requested final result. This definition is NOT a proof of the proposition. -/
def MainBound : Prop :=
  ∀ c : ℝ, c < 1 / 2 → ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    (A x : ℝ) ≤ x * Real.exp (-c * S x)

theorem sigma_eq_s_add_self (n : ℕ) : sigma n = s n + n := by
  exact (ArithmeticFunction.sigma_one_apply n).trans
    Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem sigma_eq_sum_divisors (n : ℕ) : sigma n = ∑ d ∈ n.divisors, d :=
  ArithmeticFunction.sigma_one_apply n

theorem sigma_mul {m n : ℕ} (h : m.Coprime n) :
    sigma (m * n) = sigma m * sigma n :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma p = p + 1 := by
  simpa [sigma] using (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)

theorem s_mul_prime {p m : ℕ} (hp : p.Prime) (hpm : p.Coprime m) :
    s (p * m) = p * s m + sigma m := by
  have hmul := sigma_mul hpm
  rw [sigma_prime hp] at hmul
  have hparts := sigma_eq_s_add_self (p * m)
  have hm := sigma_eq_s_add_self m
  nlinarith

theorem amicable_sigma {n n' : ℕ} (h : Amicable n n') :
    sigma n = n + n' ∧ sigma n' = n + n' := by
  obtain ⟨_, _, _, hs, hs'⟩ := h
  constructor <;> simp [sigma_eq_s_add_self, hs, hs', Nat.add_comm]

theorem amicable_partner_unique {n n₁ n₂ : ℕ}
    (h₁ : Amicable n n₁) (h₂ : Amicable n n₂) : n₁ = n₂ := by
  exact h₁.2.2.2.1.symm.trans h₂.2.2.2.1

theorem amicable_symmetric {n n' : ℕ} (h : Amicable n n') : Amicable n' n := by
  obtain ⟨hn, hn', hne, hs, hs'⟩ := h
  exact ⟨hn', hn, Ne.symm hne, hs', hs⟩

theorem caseOnePartnerEquation {n n' p m : ℕ}
    (h : Amicable n n') (hn : n = p * m)
    (hp : p.Prime) (hpm : p.Coprime m) :
    n' = p * s m + sigma m := by
  rw [← h.2.2.2.1, hn, s_mul_prime hp hpm]

theorem unitaryPartnerEquationInt {m R : ℕ} (h : m.Coprime R) :
    (s (m * R) : ℤ) = (sigma m : ℤ) * (sigma R : ℤ) - (m : ℤ) * (R : ℤ) := by
  have hmul : (sigma (m * R) : ℤ) = (sigma m : ℤ) * (sigma R : ℤ) := by
    exact_mod_cast sigma_mul h
  have hparts : (sigma (m * R) : ℤ) = (s (m * R) : ℤ) + (m : ℤ) * (R : ℤ) := by
    exact_mod_cast sigma_eq_s_add_self (m * R)
  omega

/-- The reconstruction step with the actual divisor-sum function. The determinant
size inequality is an explicit hypothesis; its asymptotic proof is not hidden here. -/
theorem divisorSumReconstruction {m V R₁ R₂ : ℕ}
    (hV : 0 < V) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hm₁ : m.Coprime R₁) (hm₂ : m.Coprime R₂)
    (hcross₁ : R₁.Coprime (s (m * R₁)))
    (hcross₂ : R₂.Coprime (s (m * R₂)))
    (hVmR : V.Coprime (m * R₁))
    (hdiv₁ : V ∣ s (m * R₁)) (hdiv₂ : V ∣ s (m * R₂))
    (hsize : |(sigma R₁ : ℤ) * (R₂ : ℤ) - (sigma R₂ : ℤ) * (R₁ : ℤ)| < (V : ℤ)) :
    R₁ = R₂ := by
  have heq₁ := unitaryPartnerEquationInt hm₁
  have heq₂ := unitaryPartnerEquationInt hm₂
  have hc₁ : Int.gcd (R₁ : ℤ) (s (m * R₁) : ℤ) = 1 := by
    simpa [Int.gcd] using hcross₁
  have hc₂ : Int.gcd (R₂ : ℤ) (s (m * R₂) : ℤ) = 1 := by
    simpa [Int.gcd] using hcross₂
  have hVmR' : Int.gcd (V : ℤ) ((m : ℤ) * (R₁ : ℤ)) = 1 := by
    simpa [Int.gcd, Int.natAbs_mul] using hVmR
  have hd₁ : (V : ℤ) ∣ (sigma m : ℤ) * (sigma R₁ : ℤ) - (m : ℤ) * (R₁ : ℤ) := by
    rw [← heq₁]
    exact_mod_cast hdiv₁
  have hd₂ : (V : ℤ) ∣ (sigma m : ℤ) * (sigma R₂ : ℤ) - (m : ℤ) * (R₂ : ℤ) := by
    rw [← heq₂]
    exact_mod_cast hdiv₂
  have hred₁ := AmicableAudit.reducedRatioFromPartner R₁ (sigma R₁) (sigma m) m
    (s (m * R₁)) heq₁ hc₁
  have hred₂ := AmicableAudit.reducedRatioFromPartner R₂ (sigma R₂) (sigma m) m
    (s (m * R₂)) heq₂ hc₂
  have hinv := AmicableAudit.invertibleCoefficientFromPartner V (sigma m) (sigma R₁)
    m R₁ hd₁ hVmR'
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hsize
  have hz := AmicableAudit.reconstructionUniqueGcd (sigma m) m V (sigma R₁) (sigma R₂)
    R₁ R₂ (by exact_mod_cast hV) (by exact_mod_cast hR₁) (by exact_mod_cast hR₂)
    hinv hred₁ hred₂ hd₁ hd₂ hlo hhi
  exact_mod_cast hz

theorem averagingGapPositive (e : ℝ) (he : 0 < e) (hu : e < 1 / 10) :
    (1 / 2 - e) * (1 - 2 * e - 3 * e ^ 2) >
      1 / 2 - 3 * e + e ^ 2 := by
  have he2 : 0 ≤ e ^ 2 := sq_nonneg e
  have he3 : 0 ≤ e ^ 3 := by positivity
  nlinarith

theorem caseTwoSavingIdentity (e : ℝ) :
    (1 / 2 - e) * (2 * e + 4 * e ^ 2) = e - 4 * e ^ 3 := by ring

/-- The real, finite weighted averaging step, before specializing to logarithms. -/
theorem weightedSelection {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (cost weight : ι → ℝ) (c : ℝ)
    (h : ∑ i ∈ I, cost i ≤ c * ∑ i ∈ I, weight i) :
    ∃ i ∈ I, cost i ≤ c * weight i := by
  by_contra! hnone
  have hstrict : ∑ i ∈ I, c * weight i < ∑ i ∈ I, cost i := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact le_of_lt (hnone i hi)
    · obtain ⟨i, hi⟩ := hI
      exact ⟨i, hi, hnone i hi⟩
  rw [← Finset.mul_sum] at hstrict
  linarith

#print axioms sigma_eq_s_add_self
#print axioms sigma_eq_sum_divisors
#print axioms sigma_mul
#print axioms sigma_prime
#print axioms s_mul_prime
#print axioms amicable_sigma
#print axioms amicable_partner_unique
#print axioms amicable_symmetric
#print axioms caseOnePartnerEquation
#print axioms unitaryPartnerEquationInt
#print axioms divisorSumReconstruction
#print axioms averagingGapPositive
#print axioms caseTwoSavingIdentity
#print axioms weightedSelection

end AmicableManuscript

end


/- Squarefull -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSquarefull
open scoped BigOperators

def Squarefull (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p

theorem exponentDecomposition {e : ℕ} (he : 2 ≤ e) :
    e = 2 * (e / 2 - e % 2) + 3 * (e % 2) := by omega

theorem squarefullRepresentation {n : ℕ} (hn : Squarefull n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = a ^ 2 * b ^ 3 := by
  let a := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2 - n.factorization p % 2)
  let b := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  · exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  · have hbase : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.1
    rw [← hbase]
    change (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2 - n.factorization p % 2)) ^ 2 *
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)) ^ 3
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have hh := exponentDecomposition (hn.2 p hp)
    omega

theorem representationBounds {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : n = a ^ 2 * b ^ 3) : a ≤ n ∧ b ≤ n := by
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  have ha2 : a ≤ a ^ 2 := by nlinarith
  have hb3 : b ≤ b ^ 3 := by nlinarith [sq_nonneg (b : ℤ)]
  constructor
  · calc
      a ≤ a ^ 2 := ha2
      _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hb _)
      _ = n := hn.symm
  · calc
      b ≤ b ^ 3 := hb3
      _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (pow_pos ha _)
      _ = n := hn.symm

theorem positiveCardBound (B : Finset ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hB : ∀ a ∈ B, 0 < a ∧ (a : ℝ) ≤ T) : (B.card : ℝ) ≤ T := by
  have hsub : B ⊆ Finset.Icc 1 ⌊T⌋₊ := by
    intro a ha
    exact Finset.mem_Icc.mpr ⟨(hB a ha).1, (Nat.le_floor_iff hT).mpr (hB a ha).2⟩
  have hh := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le hT)

theorem pairFirstBound {a b N : ℕ} (hb : 0 < b) (h : a ^ 2 * b ^ 3 ≤ N) :
    (a : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hh : (a : ℝ) ^ 2 ≤ (N : ℝ) / (b : ℝ) ^ 3 := by
    apply (le_div_iff₀ (pow_pos hb0 _)).mpr
    exact_mod_cast h
  have hh' := Real.rpow_le_rpow (sq_nonneg (a : ℝ)) hh (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg a)] at hh'
  norm_num at hh'
  rw [Real.div_rpow (Nat.cast_nonneg N) (pow_nonneg hb0.le _),
    ← Real.rpow_natCast_mul hb0.le] at hh'
  norm_num at hh'
  simpa only [Real.rpow_neg hb0.le, div_eq_mul_inv] using hh'

noncomputable def countConstant : ℝ := ∑' b : ℕ, (b : ℝ) ^ (-(3 / 2 : ℝ))

theorem squarefullCount (B : Finset ℕ) (N : ℕ)
    (hB : ∀ n ∈ B, Squarefull n ∧ n ≤ N) :
    (B.card : ℝ) ≤ countConstant * (N : ℝ) ^ (1 / 2 : ℝ) := by
  classical
  let I := Finset.Icc 1 N
  let F := (I ×ˢ I).filter (fun ba : ℕ × ℕ => ba.2 ^ 2 * ba.1 ^ 3 ≤ N)
  have hsub : B ⊆ F.image (fun ba => ba.2 ^ 2 * ba.1 ^ 3) := by
    intro n hn
    obtain ⟨a, b, ha, hb, heq⟩ := squarefullRepresentation (hB n hn).1
    obtain ⟨han, hbn⟩ := representationBounds ha hb heq
    apply Finset.mem_image.mpr
    refine ⟨(b, a), ?_, heq.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb, hbn.trans (hB n hn).2⟩,
        Finset.mem_Icc.mpr ⟨ha, han.trans (hB n hn).2⟩⟩, heq ▸ (hB n hn).2⟩
  have hcard : B.card ≤ F.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hsplit : F.card = ∑ b ∈ I, (I.filter (fun a => a ^ 2 * b ^ 3 ≤ N)).card := by
    simp only [F, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have hrow : ∀ b ∈ I, ((I.filter (fun a => a ^ 2 * b ^ 3 ≤ N)).card : ℝ) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro b hb
    apply positiveCardBound _ (by positivity)
    intro a ha
    obtain ⟨haI, hab⟩ := Finset.mem_filter.mp ha
    exact ⟨(Finset.mem_Icc.mp haI).1,
      pairFirstBound (Finset.mem_Icc.mp hb).1 hab⟩
  calc
    (B.card : ℝ) ≤ F.card := Nat.cast_le.mpr hcard
    _ = ∑ b ∈ I, ((I.filter (fun a => a ^ 2 * b ^ 3 ≤ N)).card : ℝ) := by
      rw [hsplit, Nat.cast_sum]
    _ ≤ ∑ b ∈ I, (N : ℝ) ^ (1 / 2 : ℝ) * (b : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Finset.sum_le_sum hrow
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * countConstant := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Summable.sum_le_tsum I (fun b _ => Real.rpow_nonneg (Nat.cast_nonneg b) _)
        (Real.summable_nat_rpow.mpr (by norm_num))
    _ = _ := mul_comm _ _

theorem squarefullCountReal (B : Finset ℕ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hB : ∀ n ∈ B, Squarefull n ∧ (n : ℝ) ≤ Z) :
    (B.card : ℝ) ≤ countConstant * Z ^ (1 / 2 : ℝ) := by
  have hh := squarefullCount B ⌊Z⌋₊ (fun n hn =>
    ⟨(hB n hn).1, (Nat.le_floor_iff hZ).mpr (hB n hn).2⟩)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hZ) (by norm_num))
    (tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)))

theorem dyadicShellBound (B : Finset ℕ) {T : ℝ} (hT : 0 < T) (k : ℕ)
    (hB : ∀ n ∈ B, Squarefull n ∧ (2 : ℝ) ^ k * T ≤ n ∧
      (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) * T) :
    ∑ n ∈ B, (1 : ℝ) / n ≤
      countConstant * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
  have hcard := squarefullCountReal B (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1) * T)
    (fun n hn => ⟨(hB n hn).1, (hB n hn).2.2⟩)
  have hsum : ∑ n ∈ B, (1 : ℝ) / n ≤ (B.card : ℝ) / ((2 : ℝ) ^ k * T) := by
    calc
      _ ≤ ∑ n ∈ B, (1 : ℝ) / ((2 : ℝ) ^ k * T) := Finset.sum_le_sum (by
        intro n hn
        exact one_div_le_one_div_of_le (by positivity) (hB n hn).2.1)
      _ = _ := by simp [div_eq_mul_inv]
  refine hsum.trans ((div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by positivity) hT.le, Real.rpow_neg hT.le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [div_eq_mul_inv, mul_inv_rev, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have htwo : (2 : ℝ) ^ ((k + 1 : ℕ) * (1 / 2 : ℝ)) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [htwo]
  have htinv : T ^ (1 / 2 : ℝ) * T⁻¹ = (T ^ (1 / 2 : ℝ))⁻¹ := by
    have hh : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add hT]; norm_num
    field_simp
    nlinarith [hh]
  have hk : (2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) * ((2 : ℝ) ^ k)⁻¹ =
      ((2 : ℝ) ^ ((1 / 2 : ℝ) * k))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  calc
    _ = countConstant * (2 : ℝ) ^ (1 / 2 : ℝ) *
        (T ^ (1 / 2 : ℝ) * T⁻¹) *
        ((2 : ℝ) ^ ((k : ℝ) * (1 / 2 : ℝ)) * ((2 : ℝ) ^ k)⁻¹) := by ring
    _ = _ := by rw [htinv, hk]

noncomputable def tailConstant : ℝ :=
  countConstant * (2 : ℝ) ^ (1 / 2 : ℝ) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹

theorem squarefullReciprocalTail (B : Finset ℕ) {T : ℝ} (hT : 0 < T)
    (hB : ∀ n ∈ B, Squarefull n ∧ T < (n : ℝ)) :
    ∑ n ∈ B, (1 : ℝ) / n ≤ tailConstant * T ^ (-(1 / 2 : ℝ)) := by
  classical
  have hcover : ∀ n ∈ B, ∃ k : ℕ,
      (2 : ℝ) ^ k * T ≤ n ∧ (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) * T := by
    intro n hn
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near
      ((le_div_iff₀ hT).mpr (by simpa using (hB n hn).2.le))
      (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, (le_div_iff₀ hT).mp hk1, ((div_lt_iff₀ hT).mp hk2).le⟩
  choose! idx hidx using hcover
  let K := B.image idx
  have hsplit : ∑ n ∈ B, (1 : ℝ) / n =
      ∑ k ∈ K, ∑ n ∈ B.filter (fun n => idx n = k), (1 : ℝ) / n := by
    exact (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem idx hn)
      (fun n : ℕ => (1 : ℝ) / n)).symm
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hr1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hc0 : 0 ≤ countConstant * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
    unfold countConstant
    positivity
  calc
    _ = ∑ k ∈ K, ∑ n ∈ B.filter (fun n => idx n = k), (1 : ℝ) / n := hsplit
    _ ≤ ∑ k ∈ K, countConstant * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      apply dyadicShellBound _ hT k
      intro n hn
      obtain ⟨hnB, hnk⟩ := Finset.mem_filter.mp hn
      exact ⟨(hB n hnB).1, hnk ▸ hidx n hnB⟩
    _ ≤ countConstant * (2 : ℝ) ^ (1 / 2 : ℝ) * T ^ (-(1 / 2 : ℝ)) *
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc0
      have hh := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum K
        (fun k _ => pow_nonneg hr0 k)
      rwa [tsum_geometric_of_lt_one hr0 hr1] at hh
    _ = _ := by unfold tailConstant; ring

theorem largeSquarefullDivisorCount (B : Finset ℕ) (Z : ℕ) {T : ℝ} (hT : 0 < T)
    (hB : ∀ n ∈ B, 0 < n ∧ n ≤ Z ∧ ∃ q : ℕ, Squarefull q ∧ q ∣ n ∧ T < (q : ℝ)) :
    (B.card : ℝ) ≤ (Z : ℝ) * tailConstant * T ^ (-(1 / 2 : ℝ)) := by
  classical
  let Q := (Finset.range (Z + 1)).filter (fun q => Squarefull q ∧ T < (q : ℝ))
  let F := fun q => (Finset.range (Z + 1)).filter (fun n => n ≠ 0 ∧ q ∣ n)
  have hsub : B ⊆ Q.biUnion F := by
    intro n hn
    obtain ⟨hn0, hnZ, q, hq, hqn, hqT⟩ := hB n hn
    apply Finset.mem_biUnion.mpr
    refine ⟨q, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_dvd hn0 hqn).trans hnZ)), hq, hqT⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnZ), hn0.ne', hqn⟩
  have hcard : B.card ≤ ∑ q ∈ Q, Z / q := by
    have hh := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simpa only [F, Nat.card_multiples'] using hh
  have htail := squarefullReciprocalTail Q hT (fun q hq => (Finset.mem_filter.mp hq).2)
  calc
    (B.card : ℝ) ≤ ∑ q ∈ Q, ((Z / q : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ q ∈ Q, (Z : ℝ) * (1 / q) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := Nat.pos_of_ne_zero (Finset.mem_filter.mp hq).2.1.1
      have hh := Nat.div_mul_le_self Z q
      have hh' : ((Z / q : ℕ) : ℝ) * q ≤ Z := by exact_mod_cast hh
      simpa [div_eq_mul_inv] using
        (le_div_iff₀ (by exact_mod_cast hqpos : (0 : ℝ) < q)).mpr hh'
    _ ≤ (Z : ℝ) * (tailConstant * T ^ (-(1 / 2 : ℝ))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg Z)
    _ = _ := by ring

#print axioms largeSquarefullDivisorCount
#print axioms squarefullReciprocalTail
#print axioms squarefullCountReal
#print axioms dyadicShellBound
#print axioms positiveCardBound
#print axioms pairFirstBound
#print axioms squarefullCount
#print axioms squarefullRepresentation
#print axioms representationBounds
end AmicableSquarefull

end


/- SquarefullDecomposition -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSquarefull

 theorem squarefullMul {a b : ℕ} (ha : Squarefull a) (hb : Squarefull b) : Squarefull (a * b) := by
  refine ⟨Nat.mul_ne_zero ha.1 hb.1, ?_⟩
  intro p hp
  rw [Nat.factorization_mul ha.1 hb.1, Finsupp.add_apply]
  rw [Nat.primeFactors_mul ha.1 hb.1] at hp
  rcases Finset.mem_union.mp hp with hp | hp
  · have := ha.2 p hp; omega
  · have := hb.2 p hp; omega

theorem squarefullPrimePower {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : Squarefull (p ^ e) := by
  refine ⟨pow_ne_zero _ hp.ne_zero, ?_⟩
  intro q hq
  rw [Nat.primeFactors_prime_pow (by omega : e ≠ 0) hp, Finset.mem_singleton] at hq
  subst q
  simpa [hp.factorization_pow] using he

theorem squarefullOne : Squarefull 1 := by simp [Squarefull]

theorem squarefreeSquarefullDecomposition (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, n = a * b ∧ Squarefree a ∧ Squarefull b ∧ a.Coprime b := by
  have hall : ∀ n : ℕ, 0 < n → ∃ a b : ℕ, n = a * b ∧ Squarefree a ∧ Squarefull b ∧ a.Coprime b := by
    apply Nat.recOnPrimePow
    · intro h; omega
    · intro _; exact ⟨1, 1, by norm_num, squarefree_one, squarefullOne, Nat.coprime_one_left 1⟩
    · intro m p e hp hpm he ih hpos
      have hmpos : 0 < m := by
        by_contra h
        have hm : m = 0 := by omega
        simp [hm] at hpos
      obtain ⟨a, b, hm, ha, hb, hab⟩ := ih hmpos
      have hpc : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
      rw [hm, Nat.coprime_mul_iff_right] at hpc
      by_cases he1 : e = 1
      · subst e
        refine ⟨p * a, b, ?_, ?_, hb, ?_⟩
        · simp [hm, mul_assoc]
        · exact (Nat.squarefree_mul hpc.1).mpr ⟨hp.squarefree, ha⟩
        · exact hpc.2.mul_left hab
      · refine ⟨a, p ^ e * b, ?_, ha, squarefullMul (squarefullPrimePower hp (by omega)) hb, ?_⟩
        · simp [hm]; ring
        · exact hpc.1.symm.pow_right e |>.mul_right hab
  exact hall n hn

#print axioms squarefullMul
#print axioms squarefullPrimePower
#print axioms squarefreeSquarefullDecomposition
end AmicableSquarefull

end


/- RankinFinite -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


/-! Finite versions of the first steps of the technical lemma. These avoid any
unproved convergence assertion for the infinite Euler product. -/
namespace AmicableRankin

open scoped BigOperators

theorem squarefreePrimeFactorsInjective (B : Finset ℕ)
    (hB : ∀ b ∈ B, Squarefree b) :
    Set.InjOn Nat.primeFactors (↑B : Set ℕ) := by
  intro a ha b hb hab
  rw [← Nat.prod_primeFactors_of_squarefree (hB a ha),
    ← Nat.prod_primeFactors_of_squarefree (hB b hb), hab]

theorem finiteSquarefreeEulerBound (B P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hB : ∀ b ∈ B, Squarefree b)
    (hP : ∀ b ∈ B, b.primeFactors ⊆ P) :
    ∑ b ∈ B, (∏ p ∈ b.primeFactors, w p) ≤ ∏ p ∈ P, (1 + w p) := by
  classical
  rw [Finset.prod_one_add]
  have heq : ∑ b ∈ B, (∏ p ∈ b.primeFactors, w p) =
      ∑ T ∈ B.image Nat.primeFactors, ∏ p ∈ T, w p := by
    rw [Finset.sum_image]
    exact squarefreePrimeFactorsInjective B hB
  rw [heq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_powerset.mpr (hP b hb)
  · intro T _ _
    exact Finset.prod_nonneg (fun p _ => hw p)

theorem finiteEulerExpBound (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) :
    ∏ p ∈ P, (1 + w p) ≤ Real.exp (∑ p ∈ P, w p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    linarith [hw p]
  · intro p _
    linarith [Real.add_one_le_exp (w p)]

/-- Rankin's inequality in precisely the form used before expanding the
squarefree Euler product: every counted b is at most Y and has weight > K. -/
theorem finiteRankin (B : Finset ℕ) (H : ℕ → ℝ)
    (Y K eta delta : ℝ) (hY : 0 < Y) (hK : 0 < K)
    (heta : 0 < eta) (hdelta : 0 < delta)
    (hB : ∀ b ∈ B, 0 < b ∧ (b : ℝ) ≤ Y ∧ K < H b) :
    (B.card : ℝ) ≤ Y ^ (1 + delta) * K ^ (-eta) *
      ∑ b ∈ B, (H b) ^ eta / (b : ℝ) ^ (1 + delta) := by
  have hfac : 0 ≤ Y ^ (1 + delta) * K ^ (-eta) := by positivity
  calc
    (B.card : ℝ) = ∑ _b ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ b ∈ B, Y ^ (1 + delta) * K ^ (-eta) *
        ((H b) ^ eta / (b : ℝ) ^ (1 + delta)) := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hbpos, hbY, hbH⟩ := hB b hb
      have hbpos' : (0 : ℝ) < b := by exact_mod_cast hbpos
      have hp : (b : ℝ) ^ (1 + delta) ≤ Y ^ (1 + delta) :=
        Real.rpow_le_rpow (le_of_lt hbpos') hbY (by linarith)
      have hq : K ^ eta ≤ (H b) ^ eta :=
        Real.rpow_le_rpow (le_of_lt hK) (le_of_lt hbH) (le_of_lt heta)
      rw [Real.rpow_neg (le_of_lt hK)]
      have hbp : 0 < (b : ℝ) ^ (1 + delta) := Real.rpow_pos_of_pos hbpos' _
      have hkp : 0 < K ^ eta := Real.rpow_pos_of_pos hK _
      have hcross : (b : ℝ) ^ (1 + delta) * K ^ eta ≤
          Y ^ (1 + delta) * (H b) ^ eta :=
        mul_le_mul hp hq (le_of_lt hkp) (by positivity)
      calc
        1 ≤ (Y ^ (1 + delta) * (H b) ^ eta) /
            ((b : ℝ) ^ (1 + delta) * K ^ eta) := by
          apply (le_div_iff₀ (mul_pos hbp hkp)).mpr
          simpa using hcross
        _ = _ := by ring
    _ = _ := by rw [Finset.mul_sum]

#print axioms squarefreePrimeFactorsInjective
#print axioms finiteSquarefreeEulerBound
#print axioms finiteEulerExpBound
#print axioms finiteRankin
end AmicableRankin

end


/- WeightArithmetic -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableWeight
open scoped BigOperators
open AmicableManuscript

noncomputable def primeWeight (y : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ y then (p : ℝ) else y

noncomputable def H (y : ℝ) (n : ℕ) : ℝ :=
  n.factorization.prod fun p e => (primeWeight y p) ^ e

noncomputable def smallPart (y : ℝ) (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => if (p : ℝ) ≤ y then p ^ e else 1

noncomputable def roughOmega (y : ℝ) (n : ℕ) : ℕ :=
  n.factorization.sum fun p e => if (p : ℝ) ≤ y then 0 else e

theorem H_eq_smallPart_mul (y : ℝ) (n : ℕ) :
    H y n = (smallPart y n : ℝ) * y ^ roughOmega y n := by
  unfold H smallPart roughOmega Finsupp.prod Finsupp.sum
  rw [Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold primeWeight
  dsimp only
  split_ifs <;> simp

theorem H_one (y : ℝ) : H y 1 = 1 := by simp [H]

theorem H_mul (y : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    H y (m * n) = H y m * H y n := by
  unfold H
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem H_pos {y : ℝ} (hy : 0 < y) (n : ℕ) : 0 < H y n := by
  unfold H Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  apply pow_pos
  unfold primeWeight
  split_ifs <;> assumption

theorem smallPart_pos (y : ℝ) (n : ℕ) : 0 < smallPart y n := by
  unfold smallPart Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  dsimp only
  split_ifs
  · exact pow_pos hprime.pos _
  · exact Nat.one_pos

theorem log_H {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.log (H y n) = Real.log (smallPart y n) +
      Real.log y * (roughOmega y n : ℝ) := by
  rw [H_eq_smallPart_mul, Real.log_mul (by exact_mod_cast (smallPart_pos y n).ne')
    (pow_ne_zero _ hy.ne'), Real.log_pow]
  ring

theorem H_prime (y : ℝ) {p : ℕ} (hp : p.Prime) :
    H y p = primeWeight y p := by
  simp [H, hp.factorization]

theorem H_prod {ι : Type*} (I : Finset ι) (f : ι → ℕ) (y : ℝ)
    (hf : ∀ i ∈ I, f i ≠ 0) :
    H y (∏ i ∈ I, f i) = ∏ i ∈ I, H y (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [H_one]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, H_mul y]
    · rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    · exact hf i (Finset.mem_insert_self _ _)
    · exact Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem sigma_squarefree {b : ℕ} (hb : Squarefree b) :
    sigma b = ∏ q ∈ b.primeFactors, (q + 1) := by
  calc
    sigma b = ∏ q ∈ b.primeFactors, sigma q :=
      (ArithmeticFunction.isMultiplicative_sigma.prod_primeFactors hb).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro q hq
      exact sigma_prime (Nat.prime_of_mem_primeFactors hq)

theorem H_sigma_squarefree (y : ℝ) {b : ℕ} (hb : Squarefree b) :
    H y (sigma b) = ∏ q ∈ b.primeFactors, H y (q + 1) := by
  rw [sigma_squarefree hb, H_prod]
  intro q _
  omega

theorem weightedSigmaProduct {y : ℝ} (hy : 0 < y) (eta t : ℝ)
    {b : ℕ} (hb : Squarefree b) :
    H y (sigma b) ^ eta / (b : ℝ) ^ t =
      ∏ q ∈ b.primeFactors, H y (q + 1) ^ eta / (q : ℝ) ^ t := by
  rw [Finset.prod_div_distrib,
    Real.finsetProd_rpow _ _ (fun q _ => (H_pos hy (q + 1)).le),
    Real.finsetProd_rpow _ _ (fun q _ => Nat.cast_nonneg q),
    ← H_sigma_squarefree y hb, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hb]

theorem weightedSigmaEulerBound {y : ℝ} (hy : 0 < y)
    (B P : Finset ℕ) (eta t : ℝ)
    (hB : ∀ b ∈ B, Squarefree b) (hP : ∀ b ∈ B, b.primeFactors ⊆ P) :
    ∑ b ∈ B, H y (sigma b) ^ eta / (b : ℝ) ^ t ≤
      Real.exp (∑ q ∈ P, H y (q + 1) ^ eta / (q : ℝ) ^ t) := by
  let w : ℕ → ℝ := fun q => H y (q + 1) ^ eta / (q : ℝ) ^ t
  have hw : ∀ q, 0 ≤ w q := by
    intro q
    exact div_nonneg (Real.rpow_nonneg (H_pos hy _).le _)
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  calc
    _ = ∑ b ∈ B, ∏ q ∈ b.primeFactors, w q := by
      apply Finset.sum_congr rfl
      intro b hb
      exact weightedSigmaProduct hy eta t (hB b hb)
    _ ≤ ∏ q ∈ P, (1 + w q) :=
      AmicableRankin.finiteSquarefreeEulerBound B P w hw hB hP
    _ ≤ _ := AmicableRankin.finiteEulerExpBound P w hw

theorem weightedSigmaRankinFinite {y : ℝ} (hy : 0 < y)
    (B P : Finset ℕ) (Y K eta delta : ℝ)
    (hY : 0 < Y) (hK : 0 < K) (heta : 0 < eta) (hdelta : 0 < delta)
    (hB : ∀ b ∈ B, Squarefree b ∧ (b : ℝ) ≤ Y ∧ K < H y (sigma b))
    (hP : ∀ b ∈ B, b.primeFactors ⊆ P) :
    (B.card : ℝ) ≤ Y ^ (1 + delta) * K ^ (-eta) *
      Real.exp (∑ q ∈ P, H y (q + 1) ^ eta / (q : ℝ) ^ (1 + delta)) := by
  have hr := AmicableRankin.finiteRankin B (fun b => H y (sigma b))
    Y K eta delta hY hK heta hdelta (fun b hb =>
      ⟨Nat.pos_of_ne_zero (hB b hb).1.ne_zero, (hB b hb).2⟩)
  exact hr.trans (mul_le_mul_of_nonneg_left
    (weightedSigmaEulerBound hy B P eta (1 + delta) (fun b hb => (hB b hb).1) hP)
    (by positivity))

#print axioms H_one
#print axioms H_eq_smallPart_mul
#print axioms H_mul
#print axioms H_pos
#print axioms smallPart_pos
#print axioms log_H
#print axioms H_prime
#print axioms H_prod
#print axioms sigma_squarefree
#print axioms H_sigma_squarefree
#print axioms weightedSigmaProduct
#print axioms weightedSigmaEulerBound
#print axioms weightedSigmaRankinFinite
end AmicableWeight

end


/- DivisorAllocation -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableAllocation
open scoped BigOperators

/-- Distribute a divisor of a finite product among its factors. The distributed
factors need not be coprime, and factors equal to one are allowed. -/
theorem distributeDivisor {ι : Type*} (I : Finset ι) (f : ι → ℕ) {d : ℕ}
    (hd : d ∣ ∏ i ∈ I, f i) :
    ∃ e : ι → ℕ, (∀ i ∈ I, e i ∣ f i) ∧ ∏ i ∈ I, e i = d := by
  classical
  induction I using Finset.induction_on generalizing d with
  | empty =>
    have hd1 : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact ⟨fun _ => 1, by simp, by simp [hd1]⟩
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi] at hd
    obtain ⟨d₁, d₂, hd₁, hd₂, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨e, he, heprod⟩ := ih hd₂
    refine ⟨Function.update e i d₁, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using hd₁
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using he j hj
    · rw [Finset.prod_insert hi, Function.update_self]
      have hprod : ∏ j ∈ I, Function.update e i d₁ j = ∏ j ∈ I, e j := by
        apply Finset.prod_congr rfl
        intro j hj
        exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
      rw [hprod, heprod]
      exact heq.symm

/-- Removing the gcd with one factor leaves a divisor of the other factor. -/
theorem quotientGcdDivides {a b c : ℕ} (ha : 0 < a) (hd : a ∣ b * c) :
    a / Nat.gcd a b ∣ c := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hac : (a / Nat.gcd a b).Coprime (b / Nat.gcd a b) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hdiv : a / Nat.gcd a b ∣ (b / Nat.gcd a b) * c := by
    obtain ⟨k, hk⟩ := hd
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      Nat.gcd a b * ((b / Nat.gcd a b) * c) = b * c := by
        rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
      _ = a * k := hk
      _ = Nat.gcd a b * ((a / Nat.gcd a b) * k) := by
        rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  exact hac.dvd_of_dvd_mul_left hdiv

#print axioms distributeDivisor
#print axioms quotientGcdDivides
end AmicableAllocation

end


/- DivisorSelection -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSelection
open scoped BigOperators

theorem productCrossing {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (U B : ℝ) (hU : 1 ≤ U) (hB : ∀ i ∈ I, 0 ≤ f i ∧ f i ≤ B)
    (hprod : U < ∏ i ∈ I, f i) :
    ∃ J ⊆ I, U < ∏ i ∈ J, f i ∧ ∏ i ∈ J, f i ≤ U * B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hprod; linarith
  | @insert i I hi ih =>
    by_cases htail : U < ∏ j ∈ I, f j
    · obtain ⟨J, hJ, hj1, hj2⟩ := ih (fun j hj => hB j (Finset.mem_insert_of_mem hj)) htail
      exact ⟨J, hJ.trans (Finset.subset_insert _ _), hj1, hj2⟩
    · refine ⟨insert i I, Finset.Subset.rfl, hprod, ?_⟩
      rw [Finset.prod_insert hi]
      have hu0 : 0 ≤ U := by linarith
      have hfi := hB i (Finset.mem_insert_self _ _)
      calc
        f i * ∏ j ∈ I, f j ≤ f i * U := mul_le_mul_of_nonneg_left (le_of_not_gt htail) hfi.1
        _ ≤ B * U := mul_le_mul_of_nonneg_right hfi.2 hu0
        _ = U * B := mul_comm _ _

theorem squarefreeDivisorCrossing {a : ℕ} (ha : Squarefree a) {U B : ℝ}
    (hU : 1 ≤ U) (haU : U < (a : ℝ))
    (hprime : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ B) :
    ∃ D : ℕ, D ∣ a ∧ U < (D : ℝ) ∧ (D : ℝ) ≤ U * B := by
  classical
  have hprod : U < ∏ p ∈ a.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree ha]
    exact haU
  obtain ⟨J, hJ, hlow, hupp⟩ := productCrossing a.primeFactors (fun p => (p : ℝ)) U B
    hU (fun p hp => ⟨Nat.cast_nonneg _, hprime p hp⟩) hprod
  refine ⟨∏ p ∈ J, p, ?_, ?_, ?_⟩
  · rw [← Nat.prod_primeFactors_of_squarefree ha]
    exact Finset.prod_dvd_prod_of_subset J a.primeFactors (fun p => p) hJ
  · simpa only [Nat.cast_prod] using hlow
  · simpa only [Nat.cast_prod] using hupp

#print axioms productCrossing
#print axioms squarefreeDivisorCrossing
end AmicableSelection


end


/- CoprimeDivisor -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCoprimeDivisor
open scoped BigOperators
open AmicableManuscript

/-- Descending-prime selection used in Pollack's preliminary lemma. -/
theorem oddPrimeSelection (I : Finset ℕ)
    (hI : ∀ p ∈ I, p.Prime ∧ p ≠ 2) :
    ∃ D : Finset ℕ, D ⊆ I ∧
      (∀ p ∈ D, ∀ q ∈ D, ¬ p ∣ q + 1) ∧
      (∀ p ∈ I, p ∉ D → p ∣ ∏ q ∈ D, (q + 1)) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hne : I.Nonempty
    · let p := I.max' hne
      have hpI : p ∈ I := Finset.max'_mem I hne
      have hp := (hI p hpI).1
      have hpodd := hp.eq_two_or_odd.resolve_left (hI p hpI).2
      let J := I.filter (fun q => q ≠ p ∧ ¬q ∣ p + 1)
      have hJI : J ⊆ I := Finset.filter_subset _ _
      have hpJ : p ∉ J := by simp [J]
      have hJlt : J ⊂ I := (Finset.ssubset_iff_subset_ne).mpr ⟨hJI, by
        intro heq
        exact hpJ (heq.symm ▸ hpI)⟩
      obtain ⟨D, hDJ, hDgood, hDrest⟩ := ih J hJlt (fun q hq => hI q (hJI hq))
      have hpD : p ∉ D := fun h => hpJ (hDJ h)
      have hpnot : ∀ q ∈ D, ¬p ∣ q + 1 := by
        intro q hq hdiv
        have hqJ := hDJ hq
        have hqI := hJI hqJ
        have hqne := (Finset.mem_filter.mp hqJ).2.1
        have hqle : q ≤ p := Finset.le_max' I q hqI
        have hqodd := (hI q hqI).1.eq_two_or_odd.resolve_left (hI q hqI).2
        have hple : p ≤ q + 1 := Nat.le_of_dvd (by omega) hdiv
        omega
      refine ⟨insert p D, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hpI (hDJ.trans hJI)
      · intro q hq r hr
        rcases Finset.mem_insert.mp hq with rfl | hq
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · intro h
            have : p ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl p)).mpr (by simpa [Nat.add_comm] using h)
            exact hp.not_dvd_one this
          · exact hpnot r hr
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact (Finset.mem_filter.mp (hDJ hq)).2.2
          · exact hDgood q hq r hr
      · intro q hq hqD
        have hqp : q ≠ p := by intro h; subst q; exact hqD (Finset.mem_insert_self _ _)
        rw [Finset.prod_insert hpD]
        by_cases hqdiv : q ∣ p + 1
        · exact dvd_mul_of_dvd_left hqdiv _
        · exact dvd_mul_of_dvd_right (hDrest q (Finset.mem_filter.mpr ⟨hq, hqp, hqdiv⟩)
            (fun h => hqD (Finset.mem_insert_of_mem h))) _
    · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst I
      exact ⟨∅, by simp, by simp, by simp⟩

theorem oddSquarefreeDivisor {n : ℕ} (hn : Squarefree n) (hodd : ¬2 ∣ n) :
    ∃ d : ℕ, d ∣ n ∧ d.Coprime (sigma d) ∧ n / d ∣ sigma d := by
  classical
  obtain ⟨D, hDI, hDgood, hDrest⟩ := oddPrimeSelection n.primeFactors (by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    intro heq
    exact hodd (heq ▸ Nat.dvd_of_mem_primeFactors hp))
  let d := ∏ p ∈ D, p
  have hdvd : d ∣ n := (Finset.prod_dvd_prod_of_subset D n.primeFactors (fun p : ℕ => p) hDI).trans
    (Nat.prod_primeFactors_dvd n)
  have hdsf := hn.squarefree_of_dvd hdvd
  have hdp : d.primeFactors = D := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hDI hp))
  have hsig : sigma d = ∏ p ∈ D, (p + 1) := by rw [AmicableWeight.sigma_squarefree hdsf, hdp]
  have hcop : d.Coprime (sigma d) := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hps
    have hpD : p ∈ D := hdp ▸ Nat.mem_primeFactors.mpr ⟨hp, hpd, hdsf.ne_zero⟩
    rw [hsig] at hps
    obtain ⟨q, hqD, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hps
    exact hDgood p hpD q hqD hpq
  refine ⟨d, hdvd, hcop, ?_⟩
  rw [← Nat.prod_primeFactors_sdiff_of_squarefree hn hDI]
  have hsigpos : sigma d ≠ 0 := by rw [hsig]; exact Finset.prod_ne_zero_iff.mpr (by intros; omega)
  let E := n.primeFactors \ D
  have hEp : (∏ p ∈ E, p).primeFactors = E := Nat.primeFactors_prod (fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)
  have hrad : ∏ p ∈ (∏ q ∈ E, q).primeFactors, p = ∏ p ∈ E, p := by rw [hEp]
  rw [← hrad, Nat.prod_primeFactors_dvd_iff hsigpos, hEp]
  intro p hp
  obtain ⟨hpI, hpD⟩ := Finset.mem_sdiff.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpI,
    hsig ▸ hDrest p hpI hpD, hsigpos⟩

#print axioms oddPrimeSelection
#print axioms oddSquarefreeDivisor
end AmicableCoprimeDivisor


namespace AmicableCoprimeDivisor
open AmicableManuscript

theorem squarefreeDivisorFinite {n : ℕ} (hn : Squarefree n) :
    ∃ d : ℕ, d ∣ n ∧ d.Coprime (sigma d) ∧ n ≤ 2 * d * sigma d := by
  by_cases h2 : 2 ∣ n
  · have hn2 : n = 2 * (n / 2) := (Nat.mul_div_cancel' h2).symm
    have hsf : Squarefree (n / 2) := hn.squarefree_of_dvd (Nat.div_dvd_of_dvd h2)
    have hcop : Nat.Coprime 2 (n / 2) := Nat.coprime_of_squarefree_mul (hn2 ▸ hn)
    have hodd : ¬2 ∣ n / 2 := Nat.prime_two.coprime_iff_not_dvd.mp hcop
    obtain ⟨d, hd, hc, ht⟩ := oddSquarefreeDivisor hsf hodd
    have hdpos : 0 < d := Nat.pos_of_ne_zero (hsf.squarefree_of_dvd hd).ne_zero
    have hnpos : 0 < n / 2 := Nat.pos_of_ne_zero hsf.ne_zero
    have hquotpos : 0 < (n / 2) / d := Nat.div_pos (Nat.le_of_dvd hnpos hd) hdpos
    have hquot := Nat.le_of_dvd (by rw [sigma_eq_s_add_self]; omega) ht
    have heq : d * ((n / 2) / d) = n / 2 := Nat.mul_div_cancel' hd
    refine ⟨d, hd.trans (Nat.div_dvd_of_dvd h2), hc, ?_⟩
    nlinarith
  · obtain ⟨d, hd, hc, ht⟩ := oddSquarefreeDivisor hn h2
    have hdpos : 0 < d := Nat.pos_of_ne_zero (hn.squarefree_of_dvd hd).ne_zero
    have hquot := Nat.le_of_dvd (by rw [sigma_eq_s_add_self]; omega) ht
    have heq : d * (n / d) = n := Nat.mul_div_cancel' hd
    refine ⟨d, hd, hc, ?_⟩
    nlinarith

#print axioms squarefreeDivisorFinite
end AmicableCoprimeDivisor

end


/- DivisorBound -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableDivisors
open Filter
open scoped Topology

theorem exponentFactorBound {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, (a : ℝ) + 1 ≤ C * ((2 : ℝ) ^ e) ^ a := by
  let c := e * Real.log 2
  have hc : 0 < c := mul_pos he (Real.log_pos (by norm_num))
  have h1 : Tendsto (fun t : ℝ => t * Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  have h0 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  have hlim : Tendsto (fun a : ℕ => ((a : ℝ) + 1) * Real.exp (-c * a))
      atTop (𝓝 0) := by
    simpa [add_mul, Function.comp_def] using (h1.add h0).comp tendsto_natCast_atTop_atTop
  obtain ⟨C, hC⟩ := hlim.bddAbove_range
  refine ⟨max C 1, le_max_right _ _, fun a => ?_⟩
  have ha : ((a : ℝ) + 1) * Real.exp (-c * a) ≤ max C 1 :=
    (hC (Set.mem_range_self a)).trans (le_max_left _ _)
  have hh := mul_le_mul_of_nonneg_right ha (Real.exp_pos (c * a)).le
  have hexp : Real.exp (-c * a) * Real.exp (c * a) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [mul_assoc, hexp, mul_one] at hh
  convert hh using 1
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
  congr 2
  dsimp [c]
  ring

theorem largePrimeFactorBound {e : ℝ} {p a : ℕ} (hp : 2 ≤ (p : ℝ) ^ e) :
    (a : ℝ) + 1 ≤ ((p : ℝ) ^ e) ^ a := by
  have ha : a + 1 ≤ 2 ^ a := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      rw [pow_succ]
      omega
  exact (by exact_mod_cast ha : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a).trans
    (pow_le_pow_left₀ (by norm_num) hp _)

theorem divisorPowerBound {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ K * (n : ℝ) ^ e := by
  classical
  obtain ⟨C, hC1, hC⟩ := exponentFactorBound he
  have hpow : Tendsto (fun p : ℕ => (p : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually (eventually_ge_atTop 2))
  refine ⟨C ^ N, pow_pos (by linarith) _, fun n hn => ?_⟩
  let F := n.primeFactors
  have hpbound : ∀ p ∈ F, (n.factorization p : ℝ) + 1 ≤
      (if p < N then C else 1) * ((p : ℝ) ^ e) ^ n.factorization p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with hsmall
    · exact (hC _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) hp2 he.le) _) (by linarith))
    · rw [one_mul]
      exact largePrimeFactorBound (hN p (by omega))
  have hprod := Finset.prod_le_prod₀ (fun p (_ : p ∈ F) => by positivity) hpbound
  have hcard : ((F.filter (fun p => p < N)).card) ≤ N := by
    calc
      _ ≤ (Finset.range N).card := Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = N := Finset.card_range N
  have hfac : ∏ p ∈ F, ((p : ℝ) ^ e) ^ n.factorization p = (n : ℝ) ^ e := by
    have heq : ∀ p : ℕ, ((p : ℝ) ^ e) ^ n.factorization p =
        ((p : ℝ) ^ n.factorization p) ^ e := by
      intro p
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
        mul_comm e, Real.rpow_natCast_mul (Nat.cast_nonneg p)]
    simp_rw [heq]
    rw [Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _)]
    have hbase : ∏ p ∈ F, (p : ℝ) ^ n.factorization p = (n : ℝ) := by
      have hh := Nat.prod_factorization_pow_eq_self hn.ne'
      simp only [Finsupp.prod, Nat.support_factorization] at hh
      exact_mod_cast hh
    rw [hbase]
  have hconst : ∏ p ∈ F, (if p < N then C else 1) ≤ C ^ N := by
    rw [← Finset.prod_filter]
    simp only [Finset.prod_const]
    exact pow_le_pow_right₀ hC1 hcard
  have hleft : (n.divisors.card : ℝ) = ∏ p ∈ F, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn.ne']
    push_cast
    rfl
  rw [hleft]
  refine hprod.trans ?_
  rw [Finset.prod_mul_distrib, hfac]
  exact mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem sigmaDivisorCountUniform {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ x * Real.log x →
      ((AmicableManuscript.sigma m).divisors.card : ℝ) ≤ x ^ e := by
  obtain ⟨K, hK, hbound⟩ := divisorPowerBound (by linarith : 0 < e / 8)
  filter_upwards [(tendsto_rpow_atTop (by linarith : 0 < e / 2)).eventually
    (eventually_ge_atTop K), eventually_gt_atTop (1 : ℝ)] with x hxK hx
  intro m hm
  by_cases hm0 : m = 0
  · subst m
    simp [AmicableManuscript.sigma, Real.rpow_nonneg (by linarith : 0 ≤ x) e]
  have hspos : 0 < AmicableManuscript.sigma m := by
    rw [AmicableManuscript.sigma_eq_s_add_self]
    omega
  have hmX : (m : ℝ) ≤ x ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < x)
    have hh := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ x)
    nlinarith
  have hsX : (AmicableManuscript.sigma m : ℝ) ≤ x ^ 4 := by
    have hs : (AmicableManuscript.sigma m : ℝ) ≤ (m : ℝ) ^ 2 := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 m
    have hh := sq_le_sq₀ (Nat.cast_nonneg m) (sq_nonneg x) |>.mpr hmX
    nlinarith
  calc
    _ ≤ K * (AmicableManuscript.sigma m : ℝ) ^ (e / 8) := hbound _ hspos
    _ ≤ K * (x ^ 4) ^ (e / 8) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hsX (by linarith)) hK.le
    _ = K * x ^ (e / 2) := by
      rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ x)]
      congr 2
      ring
    _ ≤ x ^ (e / 2) * x ^ (e / 2) := mul_le_mul_of_nonneg_right hxK
      (Real.rpow_nonneg (by linarith) _)
    _ = x ^ e := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      congr 1
      ring

#print axioms sigmaDivisorCountUniform
#print axioms divisorPowerBound
#print axioms exponentFactorBound
#print axioms largePrimeFactorBound
end AmicableDivisors




end


/- LargeCoprimeDivisor -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCoprimeDivisor
open AmicableManuscript Filter
open scoped Topology BigOperators

theorem sigmaCardBound (n : ℕ) : sigma n ≤ n * n.divisors.card := by
  rw [sigma_eq_sum_divisors]
  calc
    _ ≤ ∑ _ ∈ n.divisors, n := Finset.sum_le_sum (fun d hd => Nat.divisor_le hd)
    _ = _ := by simp [Nat.mul_comm]

/-- Pollack's large coprime divisor lemma, with its quantifiers explicit. -/
theorem largeCoprimeDivisor {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Squarefree n →
      ∃ d : ℕ, d ∣ n ∧ d.Coprime (sigma d) ∧ (n : ℝ) ^ (1 / 2 - e) ≤ d := by
  obtain ⟨K, hK, hdivisor⟩ := AmicableDivisors.divisorPowerBound he
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (2 * K)))
  refine ⟨max N 1, ?_⟩
  intro n hn hsf
  obtain ⟨d, hd, hc, hsize⟩ := squarefreeDivisorFinite hsf
  have hnpos : 0 < n := by omega
  have hdpos : 0 < d := Nat.pos_of_ne_zero (hsf.squarefree_of_dvd hd).ne_zero
  have hdle : d ≤ n := Nat.le_of_dvd hnpos hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have htau := hdivisor d hdpos
  have hsigma : (sigma d : ℝ) ≤ (d : ℝ) * (d.divisors.card : ℝ) := by exact_mod_cast sigmaCardBound d
  have hsizeR : (n : ℝ) ≤ 2 * (d : ℝ) * sigma d := by exact_mod_cast hsize
  have hnK := hN n (by omega)
  have hpow := Real.rpow_le_rpow hdR.le (show (d : ℝ) ≤ (n : ℝ) by exact_mod_cast hdle) he.le
  have hs : (n : ℝ) ≤ (d : ℝ) ^ 2 * ((n : ℝ) ^ e) ^ 2 := calc
    _ ≤ 2 * (d : ℝ) * sigma d := hsizeR
    _ ≤ 2 * (d : ℝ) * ((d : ℝ) * (K * (d : ℝ) ^ e)) :=
      mul_le_mul_of_nonneg_left (hsigma.trans (mul_le_mul_of_nonneg_left htau hdR.le)) (by positivity)
    _ ≤ 2 * (d : ℝ) * ((d : ℝ) * (K * (n : ℝ) ^ e)) := by gcongr
    _ ≤ (d : ℝ) ^ 2 * ((n : ℝ) ^ e) ^ 2 := by
      have hh := mul_le_mul_of_nonneg_right hnK (show 0 ≤ (d : ℝ) ^ 2 * (n : ℝ) ^ e by positivity)
      nlinarith
  refine ⟨d, hd, hc, ?_⟩
  by_contra h
  have hdsmall : (d : ℝ) < (n : ℝ) ^ (1 / 2 - e) := lt_of_not_ge h
  have hsquare : (d : ℝ) ^ 2 < ((n : ℝ) ^ (1 / 2 - e)) ^ 2 :=
    (sq_lt_sq₀ hdR.le (Real.rpow_nonneg hnR.le _)).mpr hdsmall
  have hstrict := mul_lt_mul_of_pos_right hsquare (sq_pos_of_pos (Real.rpow_pos_of_pos hnR e))
  have hid : ((n : ℝ) ^ (1 / 2 - e)) ^ 2 * ((n : ℝ) ^ e) ^ 2 = n := by
    rw [← Real.rpow_mul_natCast hnR.le, ← Real.rpow_mul_natCast hnR.le, ← Real.rpow_add hnR]
    norm_num [show (1 / 2 - e) * 2 + e * 2 = (1 : ℝ) by ring]
  rw [hid] at hstrict
  linarith

#print axioms sigmaCardBound
#print axioms largeCoprimeDivisor
end AmicableCoprimeDivisor

end


/- GcdDecomposition -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePollack
open AmicableManuscript AmicableSquarefull
open scoped BigOperators

theorem gcdSquarefreePart {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    Nat.gcd (a * b) (sigma (a * b)) ≤ Nat.gcd a (sigma a) * b ^ 3 := by
  have hsa : 0 < sigma a := by
    rw [sigma_eq_s_add_self]; omega
  have hsb : 0 < sigma b := by
    rw [sigma_eq_s_add_self]; omega
  rw [sigma_mul hab, hab.mul_gcd]
  have h1 : Nat.gcd a (sigma a * sigma b) ≤ Nat.gcd a (sigma a) * sigma b := by
    have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ ha))
      (Nat.gcd_mul_right_dvd_mul_gcd a (sigma a) (sigma b))
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.gcd_le_right a hsb))
  have h2 := Nat.gcd_le_left (sigma a * sigma b) hb
  have h3 : sigma b ≤ b ^ 2 :=
    (AmicableCoprimeDivisor.sigmaCardBound b).trans (by
      simpa [pow_two] using Nat.mul_le_mul_left b (Nat.card_divisors_le_self b))
  calc
    Nat.gcd a (sigma a * sigma b) * Nat.gcd b (sigma a * sigma b)
      ≤ (Nat.gcd a (sigma a) * sigma b) * b := Nat.mul_le_mul h1 h2
    _ ≤ (Nat.gcd a (sigma a) * b ^ 2) * b := by gcongr
    _ = _ := by ring

theorem gcdDecomposition (n : ℕ) (hn : 0 < n) {G : ℝ} (hG : 0 < G)
    (hg : G < (Nat.gcd n (sigma n) : ℝ)) :
    ∃ a b : ℕ, n = a * b ∧ Squarefree a ∧ Squarefull b ∧ a.Coprime b ∧
      (G ^ (1 / 4 : ℝ) < b ∨ G ^ (1 / 4 : ℝ) < (Nat.gcd a (sigma a) : ℝ)) := by
  obtain ⟨a, b, hnab, ha, hb, hab⟩ := squarefreeSquarefullDecomposition n hn
  refine ⟨a, b, hnab, ha, hb, hab, ?_⟩
  by_cases hbig : G ^ (1 / 4 : ℝ) < (b : ℝ)
  · exact Or.inl hbig
  right
  by_contra hsmall
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb.1
  have ha0 : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
  have hh : (Nat.gcd n (sigma n) : ℝ) ≤ (Nat.gcd a (sigma a) : ℝ) * (b : ℝ) ^ 3 := by
    rw [hnab]
    exact_mod_cast gcdSquarefreePart ha0 hb0 hab
  have hh' : (Nat.gcd a (sigma a) : ℝ) * (b : ℝ) ^ 3 ≤
      G ^ (1 / 4 : ℝ) * (G ^ (1 / 4 : ℝ)) ^ 3 := by
    gcongr
    · exact le_of_not_gt hsmall
    · exact le_of_not_gt hbig
  have hid : G ^ (1 / 4 : ℝ) * (G ^ (1 / 4 : ℝ)) ^ 3 = G := by
    rw [← pow_succ', ← Real.rpow_mul_natCast hG.le]
    norm_num
  linarith

theorem squarefullReciprocalBound (B : Finset ℕ)
    (hB : ∀ b ∈ B, Squarefull b) :
    ∑ b ∈ B, (1 : ℝ) / b ≤ 1 + tailConstant := by
  classical
  have ht := squarefullReciprocalTail (B.erase 1) (by norm_num : (0 : ℝ) < 1) (by
    intro b hb
    obtain ⟨hb1, hbB⟩ := Finset.mem_erase.mp hb
    refine ⟨hB b hbB, ?_⟩
    have hb0 := (hB b hbB).1
    exact_mod_cast (show 1 < b by omega))
  simp only [Real.one_rpow, mul_one] at ht
  by_cases h1 : 1 ∈ B
  · rw [← Finset.add_sum_erase B (fun b => (1 : ℝ) / b) h1]
    simpa only [Nat.cast_one, div_one, one_div, add_le_add_iff_left] using ht
  · rw [Finset.erase_eq_of_notMem h1] at ht
    linarith

#print axioms gcdSquarefreePart
#print axioms gcdDecomposition
#print axioms squarefullReciprocalBound
end AmicablePollack


end


/- FactorizationCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePartitions
open scoped BigOperators

noncomputable def factorsOfAssignment {J h : ℕ} (v : Fin J → ℕ) (f : Fin J → Fin h) (j : Fin h) : ℕ :=
  ∏ i, if f i = j then v i else 1

theorem primeProductAllocation (J h : ℕ) (v : Fin J → ℕ) (hv : ∀ i, (v i).Prime)
    (g : Fin h → ℕ) (hg : ∏ j, g j = ∏ i, v i) :
    ∃ f : Fin J → Fin h, ∀ j, factorsOfAssignment v f j = g j := by
  classical
  induction J generalizing g with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro j
    have hg1 : ∏ j, g j = 1 := by simpa using hg
    have hj := (Finset.prod_eq_one_iff.mp hg1) j (Finset.mem_univ j)
    simpa [factorsOfAssignment] using hj.symm
  | succ J ih =>
    have hp := hv 0
    have hpdiv : v 0 ∣ ∏ j, g j := by rw [hg, Fin.prod_univ_succ]; exact dvd_mul_right _ _
    obtain ⟨j, _, hj⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpdiv
    let g' := Function.update g j (g j / v 0)
    have hg' : ∏ k, g' k = ∏ i : Fin J, v i.succ := by
      have hupdate : ∏ k, g' k = (g j / v 0) * ∏ k ∈ Finset.univ.erase j, g k := by
        simpa only [Finset.sdiff_singleton_eq_erase] using
          Finset.prod_update_of_mem (Finset.mem_univ j) g (g j / v 0)
      have hprod : ∏ k, g k = g j * ∏ k ∈ Finset.univ.erase j, g k :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      have hdiv := Nat.mul_div_cancel' hj
      rw [hprod, Fin.prod_univ_succ] at hg
      rw [hupdate]
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, hdiv]
      exact hg
    obtain ⟨f, hf⟩ := ih (fun i => v i.succ) (fun i => hv i.succ) g' hg'
    refine ⟨Fin.cons j f, ?_⟩
    intro k
    simp only [factorsOfAssignment, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change (if j = k then v 0 else 1) * factorsOfAssignment (fun i : Fin J => v i.succ) f k = g k
    rw [hf]
    by_cases hkj : k = j
    · subst k
      simp only [ite_true, g', Function.update_self]
      exact Nat.mul_div_cancel' hj
    · simp [g', Function.update_of_ne hkj, Ne.symm hkj]

theorem orderedFactorizationsBound {J h : ℕ} (v : Fin J → ℕ) (hv : ∀ i, (v i).Prime)
    (B : Finset (Fin h → ℕ)) (hB : ∀ g ∈ B, ∏ j, g j = ∏ i, v i) :
    B.card ≤ h ^ J := by
  classical
  have hsub : B ⊆ Finset.univ.image (fun f : Fin J → Fin h => factorsOfAssignment v f) := by
    intro g hg
    obtain ⟨f, hf⟩ := primeProductAllocation J h v hv g (hB g hg)
    exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, funext hf⟩
  exact (Finset.card_le_card hsub).trans (by simpa using
    (Finset.card_image_le (s := Finset.univ) (f := fun f : Fin J → Fin h => factorsOfAssignment v f)))

#print axioms primeProductAllocation
#print axioms orderedFactorizationsBound
end AmicablePartitions


namespace AmicablePartitions
open scoped BigOperators

theorem factorListLength {J : ℕ} (v : Fin J → ℕ) (hv : ∀ i, (v i).Prime)
    (l : List ℕ) (hl : ∀ a ∈ l, 1 < a) (hprod : l.prod = ∏ i, v i) : l.length ≤ J := by
  have hg : ∏ j : Fin l.length, l.get j = ∏ i, v i := by
    rw [← List.prod_ofFn, List.ofFn_get]
    exact hprod
  obtain ⟨f, hf⟩ := primeProductAllocation J l.length v hv l.get hg
  have hsurj : Function.Surjective f := by
    intro j
    by_contra h
    have hnone : ∀ i, f i ≠ j := by simpa only [not_exists] using h
    have hval : factorsOfAssignment v f j = 1 := by simp [factorsOfAssignment, hnone]
    have hgt := hl (l.get j) (List.get_mem l j)
    rw [hf] at hval
    omega
  simpa using Fintype.card_le_of_surjective f hsurj

noncomputable def paddedFactors (J : ℕ) (l : List ℕ) (i : Fin J) : ℕ := l.getD i.val 1

theorem paddedProduct (J : ℕ) (l : List ℕ) (hl : l.length ≤ J) :
    ∏ i, paddedFactors J l i = l.prod := by
  induction J generalizing l with
  | zero =>
    have heq : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [paddedFactors]
  | succ J ih =>
    cases l with
    | nil => simp [paddedFactors]
    | cons a l =>
      have hlen : l.length ≤ J := by simpa using hl
      rw [Fin.prod_univ_succ]
      simpa [paddedFactors] using congrArg (fun n : ℕ => a * n) (ih l hlen)

theorem paddedInjective (J : ℕ) (l k : List ℕ)
    (hl : l.length ≤ J) (hk : k.length ≤ J)
    (hl1 : ∀ a ∈ l, 1 < a) (hk1 : ∀ a ∈ k, 1 < a)
    (heq : paddedFactors J l = paddedFactors J k) : l = k := by
  induction J generalizing l k with
  | zero =>
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    have hk0 : k = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hl0, hk0]
  | succ J ih =>
    cases l with
    | nil =>
      cases k with
      | nil => rfl
      | cons b k =>
        have hh := congrFun heq 0
        simp [paddedFactors] at hh
        have hb := hk1 b (by simp)
        omega
    | cons a l =>
      cases k with
      | nil =>
        have hh := congrFun heq 0
        simp [paddedFactors] at hh
        have ha := hl1 a (by simp)
        omega
      | cons b k =>
        have hab : a = b := by simpa [paddedFactors] using congrFun heq 0
        have htail : paddedFactors J l = paddedFactors J k := by
          funext i
          simpa [paddedFactors] using congrFun heq i.succ
        have hlk := ih l k (by simpa using hl) (by simpa using hk)
          (fun a ha => hl1 a (by simp [ha])) (fun b hb => hk1 b (by simp [hb])) htail
        simp [hab, hlk]

/-- Includes all possible numbers of factors; no fixed-length hypothesis is needed. -/
theorem allFactorListsBound {J : ℕ} (v : Fin J → ℕ) (hv : ∀ i, (v i).Prime)
    (B : Finset (List ℕ)) (hB : ∀ l ∈ B, (∀ a ∈ l, 1 < a) ∧ l.prod = ∏ i, v i) :
    B.card ≤ J ^ J := by
  classical
  have hlen := fun l hl => factorListLength v hv l (hB l hl).1 (hB l hl).2
  have hinj : Set.InjOn (paddedFactors J) B := by
    intro l hl k hk h
    exact paddedInjective J l k (hlen l hl) (hlen k hk) (hB l hl).1 (hB k hk).1 h
  rw [← Finset.card_image_of_injOn hinj]
  apply orderedFactorizationsBound v hv
  intro g hg
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hg
  rw [paddedProduct J l (hlen l hl)]
  exact (hB l hl).2

#print axioms factorListLength
#print axioms paddedProduct
#print axioms paddedInjective
#print axioms allFactorListsBound
end AmicablePartitions

namespace AmicablePartitions
open scoped BigOperators

theorem factorListLengthNat {d : ℕ} (hd : 0 < d) (l : List ℕ)
    (hl : ∀ a ∈ l, 1 < a) (hprod : l.prod = d) : l.length ≤ ArithmeticFunction.cardFactors d := by
  let v := d.primeFactorsList.get
  have hv : ∀ i, (v i).Prime := fun i => Nat.prime_of_mem_primeFactorsList (List.get_mem _ i)
  have hp : l.prod = ∏ i, v i := by
    rw [← List.prod_ofFn, List.ofFn_get, Nat.prod_primeFactorsList hd.ne']
    exact hprod
  exact factorListLength v hv l hl hp

theorem allFactorListsBoundNat {d : ℕ} (hd : 0 < d) (B : Finset (List ℕ))
    (hB : ∀ l ∈ B, (∀ a ∈ l, 1 < a) ∧ l.prod = d) :
    B.card ≤ (ArithmeticFunction.cardFactors d) ^ (ArithmeticFunction.cardFactors d) := by
  let v := d.primeFactorsList.get
  have hv : ∀ i, (v i).Prime := fun i => Nat.prime_of_mem_primeFactorsList (List.get_mem _ i)
  apply allFactorListsBound v hv B
  intro l hl
  refine ⟨(hB l hl).1, ?_⟩
  rw [← List.prod_ofFn, List.ofFn_get, Nat.prod_primeFactorsList hd.ne']
  exact (hB l hl).2

#print axioms factorListLengthNat
#print axioms allFactorListsBoundNat
end AmicablePartitions

end


/- PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.AuxResults -/
section
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset


namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

theorem prod_factors_of_mult (f : ArithmeticFunction ℝ)
    (h_mult : ArithmeticFunction.IsMultiplicative f) {l : ℕ} (hl : Squarefree l) :
    ∏ a ∈ l.primeFactors, f a = f l := by
  rw [←IsMultiplicative.map_prod_of_subset_primeFactors h_mult l _ Finset.Subset.rfl,
    Nat.prod_primeFactors_of_squarefree hl]

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]--
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)


theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

-- Lemma 3.1 in Heath-Brown's notes
theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ -- do we need this one?
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP


end Aux

end
end


/- PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.Basic -/
section
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

-- S = ∑_{l|P, l≤√y} g(l)
-- Used in statement of the simple form of the selberg bound
def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - (BoundingSieve.nu (self := s)) p))


theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = (BoundingSieve.nu (self := s)) d * ∏ p ∈ d.primeFactors, 1/(1 - (BoundingSieve.nu (self := s)) p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem nu_ne_zero_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors (BoundingSieve.prodPrimes (self := s))) : (BoundingSieve.nu (self := s)) d ≠ 0 := by
  apply _root_.ne_of_gt
  rw [mem_divisors] at hd
  apply nu_pos_of_dvd_prodPrimes hd.left

def delta (n : ℕ) : ℝ := if n=1 then 1 else 0


theorem siftedSum_as_delta : siftedSum (s := s) = ∑ d ∈ s.support, (BoundingSieve.weights (self := s)) d * (delta) (Nat.gcd (BoundingSieve.prodPrimes (self := s)) d) :=
  by
  rw [siftedSum_eq_sum_support_mul_ite]
  simp only [delta]

-- Unused ?
theorem nu_lt_self_of_dvd_prodPrimes (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) (hd_ne_one : d ≠ 1) : (BoundingSieve.nu (self := s)) d < 1 :=
  nu_lt_one_of_dvd_prodPrimes hdP hd_ne_one

-- Facts about g
@[aesop safe]
theorem selbergTerms_pos (l : ℕ) (hl : l ∣ (BoundingSieve.prodPrimes (self := s))) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ (BoundingSieve.prodPrimes (self := s)) := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : (BoundingSieve.nu (self := s)) l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * ((BoundingSieve.nu (self := s)) d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * ((BoundingSieve.nu (self := s)) e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree (BoundingSieve.nu (self := s)) s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose!
  exact multiplicative_zero_of_zero_dvd (BoundingSieve.nu (self := s)) s.nu_mult hl hd_dvd

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    ((BoundingSieve.nu (self := s)) d)⁻¹ = ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {n | n ∣ (BoundingSieve.prodPrimes (self := s))} (fun _ _ hmn hn => hmn.trans hn)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * ((BoundingSieve.nu (self := s)) y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ (BoundingSieve.prodPrimes (self := s))) :
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by
  calc
    (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => (SelbergSieve.selbergTerms s) x,
        Nat.sum_divisorsAntidiagonal' fun x _ => (SelbergSieve.selbergTerms s) x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * ((BoundingSieve.nu (self := s)) d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem upper_bound_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), μPlus d * multSum (s := s) d :=
  siftedSum_le_sum_of_upperMoebius _ μPlus.hμPlus

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ (BoundingSieve.totalMass (self := s)) * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

-- Results about Lambda Squared Sieves
section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

-- set_option quotPrecheck false
-- variable (s : Sieve)

-- local notation3 "ν" => Sieve.nu s
-- local notation3 "P" => Sieve.prodPrimes s
-- local notation3 "a" => Sieve.weights s
-- local notation3 "X" => Sieve.totalMass s
-- local notation3 "R" => Sieve.rem s
-- local notation3 "g" => Sieve.selbergTerms s

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        (BoundingSieve.nu (self := s)) d1 * w d1 * (BoundingSieve.nu (self := s)) d2 * w d2 * ((BoundingSieve.nu (self := s)) (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if d = d1.lcm d2 then w d1 * w d2 * (BoundingSieve.nu (self := s)) d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ (BoundingSieve.prodPrimes (self := s)) :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := s))) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := s)), if l ∣ d then (BoundingSieve.nu (self := s)) d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)), (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)),
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ (BoundingSieve.prodPrimes (self := s)) := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d1 ∈ divisors (BoundingSieve.prodPrimes (self := s)), ∑ d2 ∈ divisors (BoundingSieve.prodPrimes (self := s)),
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * ((BoundingSieve.nu (self := s)) d1 * w d1) * ((BoundingSieve.nu (self := s)) d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve

end
end


/- PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.Selberg -/
section
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/

/-!
# The Selberg Sieve

This file proves `selberg_bound_simple`, the main theorem of the Selberg.
-/


noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0


theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))) then
    ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
  else 0

-- This notation traditionally uses λ, which is unavailable in lean

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ (SelbergSieve.level (self := s))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

@[aesop safe]
theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · change 0 ≤ ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹
    exact inv_nonneg.mpr (le_of_lt (nu_pos_of_dvd_prodPrimes hdP))
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

--Important facts about the selberg weights
theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if d ∣ l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0 := by
  by_cases h_dvd : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  -- change of variables l=m*d
  apply symm
  rw [sum_mul_subst d (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans (((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k ^ 2 ≤ (SelbergSieve.level (self := s)) then
            (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) l (fun _ => if l^2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)


theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ (SelbergSieve.level (self := s))) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ (SelbergSieve.level (self := s)) _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

-- proved for general lambda squared sieves
theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
        1 / (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l *
          (∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if l ∣ d then (BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), (if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) (hm : m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    k * m ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))) ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ↔
    (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), ∑ l ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k = d.gcd l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))),
          if k ∣ d then
            (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if k ∣ d
          then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * ((BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))) d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (∑ m ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d*m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧
      Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]


theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s)))) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      (BoundingSieve.totalMass (self := SelbergSieve.toBoundingSieve (self := s))) / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors (BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))), if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ (BoundingSieve.totalMass (self := SelbergSieve.toBoundingSieve (self := s))) * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve

end
end


/- PrimeNumberTheoremAnd.Mathlib.NumberTheory.Sieve.SelbergBounds -/
section
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/

/-!
# Bounds for the Selberg sieve
This file proves a number of results to help bound `Sieve.selbergSum`

## Main Results
* `selbergBoundingSum_ge_sum_div`: If `ν` is completely multiplicative then `S ≥ ∑_{n ≤ √y}, ν n`
* `boundingSum_ge_log`: If `ν n = 1 / n` then `S ≥ log y / 2`
* `rem_sum_le_of_const`: If `R_d ≤ C` then the error term is at most `C * y * (1 + log y)^3`
-/


open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

theorem zeta_pos_of_prime : ∀ (p : ℕ), Nat.Prime p → (0:ℝ) < (↑ζ:ArithmeticFunction ℝ) p := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.Prime.ne_zero hp)]
  norm_num

theorem zeta_lt_self_of_prime : ∀ (p : ℕ), Nat.Prime p → (↑ζ:ArithmeticFunction ℝ) p < (p:ℝ) := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg (Nat.Prime.ne_zero hp)]
  norm_num;
  exact Nat.succ_le_iff.mp (Nat.Prime.two_le hp)

theorem prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ Finset.filter Nat.Prime (Finset.range (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [prime_dvd_prime_iff_eq (Nat.Prime.prime hp) (Nat.Prime.prime hq.1.2)] at hq
    rw [hq.2]
    exact Nat.lt_succ_iff.mp hq.1.1
  · intro h
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr h, hp⟩

theorem siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (Nat.floor z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [Finset.card_eq_sum_ones, ←Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [Finset.mem_filter] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Nat.Prime.coprime_iff_not_dvd hpp]
        apply Nat.Coprime.coprime_dvd_left _ hd.2
        rw [prime_dvd_primorial_iff _ _ hpp]
        apply Nat.le_floor hpy
    · intro h
      rw [Finset.mem_filter] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(Nat.floor z)
      · norm_cast
      · apply Nat.floor_le
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply hw x hx.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem id : CompletelyMultiplicative ArithmeticFunction.id := by
    constructor <;> simp

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem pdiv {f g : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [pdiv_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dif_neg hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    constructor; constructor
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dif_pos hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dif_neg hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dif_pos hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp]
    · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

lemma sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

lemma Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

/-
Proposed generalisation :

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve)
    (hnu : CompletelyMultiplicative s.nuDivSelf) (hnu_nonneg : ∀ n, 0 ≤ s.nuDivSelf n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nuDivSelf p < 1):
    s.selbergBoundingSum ≥ ∑ m in
      (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes),
      s.nu m
-/

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve) (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · apply hP p <| Nat.prime_of_mem_primeFactors hp
          trans (m:ℝ)
          · exact_mod_cast Nat.le_of_mem_primeFactors hp
          trans (Real.sqrt s.level)
          · exact hm.2
          apply sqrt_le_self s.level s.one_le_level
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem boundingSum_ge_sum (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ) := by
  trans ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), (ζ : ArithmeticFunction ℝ).pdiv .id m
  · rw[←hnu]
    apply selbergBoundingSum_ge_sum_div
    · intro p hpp hple
      apply hP p hpp hple
    · rw[hnu]
      exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
    · intro n
      rw[hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp[h]
      simp
    · intro p hpp _
      rw[hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [if_neg, one_div]
      · apply inv_lt_one_of_one_lt₀; norm_cast
        exact hpp.one_lt
      exact hpp.ne_zero
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
    ArithmeticFunction.id_apply];

theorem boundingSum_ge_log (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)  :
    s.selbergBoundingSum ≥ Real.log (s.level) / 2 := by
  trans (∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ))
  · exact boundingSum_ge_sum s hnu hP
  trans (Real.log <| Real.sqrt s.level)
  · rw [ge_iff_le]; simp_rw[one_div]
    apply Aux.log_le_sum_inv (Real.sqrt s.level)
    rw [Real.le_sqrt] <;> linarith[s.one_le_level]
  · apply ge_of_eq
    refine Real.log_sqrt ?h.hx
    linarith[s.one_le_level]

open ArithmeticFunction

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end Sieve
end

end


/- HarmonicCoprime -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableHarmonic
open scoped BigOperators

theorem removeMultiples (F : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (hpos : ∀ n ∈ F, 0 < n)
    (hclosed : ∀ n ∈ F, p ∣ n → n / p ∈ F) :
    (1 - (1 : ℝ) / p) * ∑ n ∈ F, (1 : ℝ) / n ≤
      ∑ n ∈ F.filter (fun n => ¬p ∣ n), (1 : ℝ) / n := by
  classical
  let D := F.filter (fun n => p ∣ n)
  have hinj : Set.InjOn (fun n : ℕ => n / p) D := by
    intro n hn m hm hnm
    have hn' := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    have hm' := Nat.div_mul_cancel (Finset.mem_filter.mp hm).2
    change n / p = m / p at hnm
    rw [hnm] at hn'
    omega
  have hsub : D.image (fun n => n / p) ⊆ F := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    exact hclosed n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  have hdiv : ∑ n ∈ D, (1 : ℝ) / n ≤ (1 / p) * ∑ n ∈ F, (1 : ℝ) / n := by
    calc
      _ = (1 / p : ℝ) * ∑ n ∈ D, (1 : ℝ) / (n / p : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
        have hncast : ((n / p : ℕ) : ℝ) * p = n := by exact_mod_cast hn'
        rw [← hncast, one_div_mul_one_div]
        congr 1
        ring
      _ = (1 / p : ℝ) * ∑ a ∈ D.image (fun n => n / p), (1 : ℝ) / a := by
        rw [Finset.sum_image hinj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)) (by positivity)
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun n => p ∣ n) (fun n => (1 : ℝ) / n)
  change (∑ n ∈ D, (1 : ℝ) / n) + _ = _ at hsplit
  nlinarith

theorem sieveHarmonicLower (P : Finset ℕ) (N : ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - (1 : ℝ) / p)) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬p ∣ n), (1 : ℝ) / n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hprime := hP p (Finset.mem_insert_self _ _)
    have hP' := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let F := (Finset.Icc 1 N).filter (fun n => ∀ q ∈ P, ¬q ∣ n)
    have hpos : ∀ n ∈ F, 0 < n := fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hclosed : ∀ n ∈ F, p ∣ n → n / p ∈ F := by
      intro n hn hpn
      obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
      have hn0 := (Finset.mem_Icc.mp hnI).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hn0 hpn) hprime.pos
      · exact (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hnI).2
      · intro q hq hqd
        exact hnP q hq (hqd.trans (Nat.div_dvd_of_dvd hpn))
    have hr := removeMultiples F hprime.pos hpos hclosed
    have hnonneg : 0 ≤ 1 - (1 : ℝ) / p := by
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
      have hh := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
      norm_num at hh
      simpa only [one_div] using sub_nonneg.mpr hh
    rw [Finset.prod_insert hp, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih hP') hnonneg).trans ?_
    convert hr using 1
    congr 1
    ext n
    simp [F, and_assoc, and_left_comm, and_comm]

theorem totientRatioProduct {d : ℕ} (hd : 0 < d) :
    (d.totient : ℝ) / d = ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / p) := by
  have hh := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at hh
  rw [hh]
  field_simp

theorem coprimePrimeFactors {d n : ℕ} (hd : d ≠ 0) :
    (∀ p ∈ d.primeFactors, ¬p ∣ n) ↔ n.Coprime d := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨p, hp, hpn, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd⟩) hpn
  · intro h p hp hpn
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, Nat.prime_of_mem_primeFactors hp, hpn, Nat.dvd_of_mem_primeFactors hp⟩) h

theorem coprimeHarmonicLower (N d : ℕ) (hd : 0 < d) :
    ((d.totient : ℝ) / d) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime d), (1 : ℝ) / n := by
  rw [totientRatioProduct hd]
  simpa only [coprimePrimeFactors hd.ne'] using
    sieveHarmonicLower d.primeFactors N (fun p hp => Nat.prime_of_mem_primeFactors hp)

#print axioms totientRatioProduct
#print axioms coprimePrimeFactors
#print axioms coprimeHarmonicLower
#print axioms removeMultiples
#print axioms sieveHarmonicLower
end AmicableHarmonic


end


/- SieveSupport -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/

/-
Adapted from Arend Mellendijk's SelbergBounds.lean in PrimeNumberTheoremAnd,
commit 650d31264be65f4cd6e70c45d8b25d86d482a761, Apache-2.0.
The modification restricts the lower sum to integers supported on the sieving primes.
-/

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
open BoundingSieve SelbergSieve Sieve
namespace AmicableSieve

theorem sieveDenominatorSupport (s : SelbergSieve)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ s.prodPrimes), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p ∈ m.primeFactors, p ∣ s.prodPrimes), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    obtain ⟨hm, hsupport⟩ := Finset.mem_filter.mp hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · exact hsupport p hp
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi


theorem sieveDenominatorCoprime (s : SelbergSieve) (d : ℕ) (hd : 0 < d)
    (hnu : s.nu = (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id)
    (hP : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ s.level → ¬p ∣ d → p ∣ s.prodPrimes) :
    (d.totient : ℝ) / d * (Real.log s.level / 2) ≤ s.selbergBoundingSum := by
  classical
  let I := Finset.Icc 1 ⌊Real.sqrt s.level⌋₊
  let C := I.filter (fun m => m.Coprime d)
  let F := I.filter (fun m => ∀ p ∈ m.primeFactors, p ∣ s.prodPrimes)
  have hCF : C ⊆ F := by
    intro m hm
    obtain ⟨hmI, hmC⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hmI, fun p hp => ?_⟩
    apply hP p (Nat.prime_of_mem_primeFactors hp)
    · have hpm : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_mem_primeFactors hp
      have hmlevel : (m : ℝ) ≤ Real.sqrt s.level :=
        (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (Finset.mem_Icc.mp hmI).2
      exact hpm.trans (hmlevel.trans (Sieve.sqrt_le_self _ s.one_le_level))
    · intro hpd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp, hpd⟩) hmC
  have hcomp : CompletelyMultiplicative s.nu := by
    rw [hnu]
    exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
  have hnonneg : ∀ n, 0 ≤ s.nu n := by
    intro n
    rw [hnu]
    apply div_nonneg
    · by_cases hn : n = 0 <;> simp [hn]
    · simp
  have hlt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1 := s.nu_lt_one_of_prime
  have hden := sieveDenominatorSupport s hcomp hnonneg hlt
  have heq : ∀ m ∈ F, s.nu m = 1 / (m : ℝ) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have hh := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      omega
    simp [hnu, ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply_ne hm0]
  have hsum : ∑ m ∈ C, (1 : ℝ) / m ≤ s.selbergBoundingSum := by
    calc
      _ ≤ ∑ m ∈ F, (1 : ℝ) / m := Finset.sum_le_sum_of_subset_of_nonneg hCF
        (fun _ _ _ => by positivity)
      _ = ∑ m ∈ F, s.nu m := Finset.sum_congr rfl (fun m hm => (heq m hm).symm)
      _ ≤ _ := hden
  have hh := AmicableHarmonic.coprimeHarmonicLower ⌊Real.sqrt s.level⌋₊ d hd
  have hsqrt : 1 ≤ Real.sqrt s.level := by
    rw [Real.le_sqrt (by norm_num) (by linarith [s.one_le_level])]
    simpa using s.one_le_level
  have hlog := Aux.log_le_sum_inv (Real.sqrt s.level) hsqrt
  have hlog' : Real.log s.level / 2 ≤ ∑ n ∈ I, (1 : ℝ) / n := by
    rw [Real.log_sqrt (by linarith [s.one_le_level])] at hlog
    simpa only [one_div] using hlog
  exact ((mul_le_mul_of_nonneg_left hlog' (by positivity)).trans hh).trans hsum

#print axioms sieveDenominatorCoprime
#print axioms sieveDenominatorSupport
#print axioms SelbergSieve.selberg_bound_simple
#print axioms Sieve.rem_sum_le_of_const
end AmicableSieve

end


/- ProgressionSieve -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableProgressions
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.omega
open BoundingSieve SelbergSieve

theorem countResidueError (N d a : ℕ) (hd : 0 < d) :
    |(((Finset.range N).filter (fun n => Nat.ModEq d n a)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have hdivlo : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  have hdivhi : (N : ℝ) / d < (N / d : ℕ) + 1 := by
    apply (div_lt_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    have hh := Nat.mod_lt N hd
    have heq := Nat.div_add_mod N d
    have hh' : N < (N / d + 1) * d := by nlinarith
    exact_mod_cast hh'
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card N hd a]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem congruenceIntersection {d q a n : ℕ} (hc : d.Coprime q) :
    (d ∣ n ∧ Nat.ModEq q n a) ↔ Nat.ModEq (d * q) n (Nat.chineseRemainder hc 0 a) := by
  constructor
  · rintro ⟨hd, hq⟩
    exact Nat.chineseRemainder_modEq_unique hc (Nat.modEq_zero_iff_dvd.mpr hd) hq
  · intro h
    have h1 := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
    refine ⟨Nat.modEq_zero_iff_dvd.mp ?_, ?_⟩
    · exact h1.1.trans (Nat.chineseRemainder hc 0 a).property.1
    · exact h1.2.trans (Nat.chineseRemainder hc 0 a).property.2

noncomputable def sievingPrimes (q : ℕ) (z : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊z⌋₊).filter (fun p => ¬p ∣ q)

noncomputable def primeProduct (q : ℕ) (z : ℝ) : ℕ := ∏ p ∈ sievingPrimes q z, p

theorem primeProductSquarefree (q : ℕ) (z : ℝ) : Squarefree (primeProduct q z) := by
  apply (squarefree_primorial ⌊z⌋₊).squarefree_of_dvd
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem primeProductCoprime (q : ℕ) (z : ℝ) : (primeProduct q z).Coprime q := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  obtain ⟨hpP, hpq⟩ := Finset.mem_filter.mp hp
  exact (Nat.prime_of_mem_primesLE hpP).coprime_iff_not_dvd.mpr hpq

noncomputable def progressionSieve (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := (Finset.range N).filter (fun n => Nat.ModEq q n a)
  prodPrimes := primeProduct q z
  prodPrimes_squarefree := primeProductSquarefree q z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (N : ℝ) / q
  nu := (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ => by
    simp [ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply_ne hp.ne_zero,
      Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ => by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply_ne hp.ne_zero, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  level := z
  one_le_level := hz

theorem progressionRemainder (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) (hq : 0 < q)
    {d : ℕ} (hd : d ∣ primeProduct q z) :
    |(progressionSieve N q a z hz).rem d| ≤ 1 := by
  classical
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (primeProductSquarefree q z).ne_zero.bot_lt
  have hc : d.Coprime q := (primeProductCoprime q z).of_dvd_left hd
  let v := Nat.chineseRemainder hc 0 a
  have hmult : (progressionSieve N q a z hz).multSum d =
      (((Finset.range N).filter (fun n => Nat.ModEq (d * q) n v)).card : ℝ) := by
    simp only [multSum, progressionSieve]
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hset : ((Finset.range N).filter (fun n => Nat.ModEq q n a ∧ d ∣ n)) =
        (Finset.range N).filter (fun n => Nat.ModEq (d * q) n v) := by
      ext n
      simp only [Finset.mem_filter]
      rw [(and_comm : Nat.ModEq q n a ∧ d ∣ n ↔ d ∣ n ∧ Nat.ModEq q n a), congruenceIntersection hc]
    rw [hset]
    simp
  have hh := countResidueError N (d * q) v (mul_pos hd0 hq)
  rw [rem, hmult]
  have hnu : (progressionSieve N q a z hz).nu d = (1 : ℝ) / d := by
    simp [progressionSieve, ArithmeticFunction.pdiv_apply, ArithmeticFunction.zeta_apply_ne hd0.ne']
  rw [hnu]
  change |(_ : ℝ) - (1 / d) * ((N : ℝ) / q)| ≤ 1
  convert hh using 2 <;> push_cast <;> ring

theorem progressionDenominator (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) (hq : 0 < q) :
    (q.totient : ℝ) / q * (Real.log z / 2) ≤
      (progressionSieve N q a z hz).selbergBoundingSum := by
  apply AmicableSieve.sieveDenominatorCoprime (progressionSieve N q a z hz) q hq rfl
  intro p hp hpz hpq
  change p ∣ ∏ r ∈ sievingPrimes q z, r
  apply Finset.dvd_prod_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨?_, hpq⟩
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr hpz, hp⟩

theorem progressionErrorSum (N q a : ℕ) (z : ℝ) (hz : 1 ≤ z) (hq : 0 < q) :
    ∑ d ∈ (primeProduct q z).divisors,
      (if (d : ℝ) ≤ z then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
        |(progressionSieve N q a z hz).rem d| else 0) ≤ z * (1 + Real.log z) ^ 3 := by
  calc
    _ ≤ ∑ d ∈ (primeProduct q z).divisors,
        if (d : ℝ) ≤ z then (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs
      · exact mul_le_of_le_one_right (by positivity)
          (progressionRemainder N q a z hz hq (Nat.dvd_of_mem_divisors hd))
      · rfl
    _ ≤ _ := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow z hz (primeProductSquarefree q z)

theorem progressionSiftedBound (N q a : ℕ) (z : ℝ) (hz : 1 < z) (hq : 0 < q) :
    (progressionSieve N q a z hz.le).siftedSum ≤
      2 * N / ((q.totient : ℝ) * Real.log z) + z * (1 + Real.log z) ^ 3 := by
  have hden := progressionDenominator N q a z hz.le hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hlower : 0 < (q.totient : ℝ) / q * (Real.log z / 2) := by positivity
  have hmain : ((N : ℝ) / q) / (progressionSieve N q a z hz.le).selbergBoundingSum ≤
      2 * N / ((q.totient : ℝ) * Real.log z) := by
    calc
      _ ≤ ((N : ℝ) / q) / ((q.totient : ℝ) / q * (Real.log z / 2)) :=
        div_le_div_of_nonneg_left (by positivity) hlower hden
      _ = _ := by field_simp
  exact (SelbergSieve.selberg_bound_simple (progressionSieve N q a z hz.le)).trans
    (add_le_add hmain (progressionErrorSum N q a z hz.le hq))

theorem primeDivisorProductSmall {q p : ℕ} {z : ℝ} (hp : p.Prime)
    (hpd : p ∣ primeProduct q z) : p ≤ ⌊z⌋₊ := by
  have hm : p ∈ (primeProduct q z).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpd, (primeProductSquarefree q z).ne_zero⟩
  have hprod : (primeProduct q z).primeFactors = sievingPrimes q z :=
    Nat.primeFactors_prod (fun r hr => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hr).1)
  rw [hprod] at hm
  exact (Nat.mem_primesLE.mp (Finset.mem_filter.mp hm).1).1

noncomputable def primeCount (N q a : ℕ) : ℕ :=
  (((Finset.range N).filter (fun n => Nat.ModEq q n a)).filter Nat.Prime).card

theorem progressionPrimeBound (N q a : ℕ) (z : ℝ) (hz : 1 < z) (hq : 0 < q) :
    (primeCount N q a : ℝ) ≤
      2 * N / ((q.totient : ℝ) * Real.log z) + 3 * z * (1 + Real.log z) ^ 3 := by
  classical
  let A := (Finset.range N).filter (fun n => Nat.ModEq q n a)
  let C := A.filter (fun n => (primeProduct q z).Coprime n)
  have hsub : A.filter Nat.Prime ⊆ C ∪ Finset.range (⌊z⌋₊ + 1) := by
    intro p hp
    obtain ⟨hpA, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hpd : p ∣ primeProduct q z
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (primeDivisorProductSmall hprime hpd)))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hpA, (hprime.coprime_iff_not_dvd.mpr hpd).symm⟩)
  have hcard : primeCount N q a ≤ C.card + (⌊z⌋₊ + 1) := by
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_union_le C (Finset.range (⌊z⌋₊ + 1)))
  have hsift : (C.card : ℝ) = (progressionSieve N q a z hz.le).siftedSum := by
    change (C.card : ℝ) = ∑ n ∈ A, if (primeProduct q z).Coprime n then (1 : ℝ) else 0
    rw [← Finset.sum_filter]
    simp [C]
  have hz0 : 0 ≤ z := by linarith
  have hsmall : (⌊z⌋₊ : ℝ) + 1 ≤ 2 * z := by linarith [Nat.floor_le hz0]
  have hpow : 1 ≤ (1 + Real.log z) ^ 3 := one_le_pow₀ (by linarith [Real.log_pos hz])
  have herr : 2 * z ≤ 2 * z * (1 + Real.log z) ^ 3 := le_mul_of_one_le_right (by positivity) hpow
  have hcast : (primeCount N q a : ℝ) ≤ C.card + ((⌊z⌋₊ : ℝ) + 1) := by exact_mod_cast hcard
  rw [hsift] at hcast
  have hb := progressionSiftedBound N q a z hz hq
  linarith

#print axioms primeDivisorProductSmall
#print axioms progressionPrimeBound
#print axioms progressionErrorSum
#print axioms progressionSiftedBound
#print axioms progressionRemainder
#print axioms progressionDenominator
#print axioms countResidueError
#print axioms congruenceIntersection
#print axioms primeProductSquarefree
#print axioms primeProductCoprime
end AmicableProgressions





end


/- ResidueCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableResidues
open scoped BigOperators

theorem oneResidueCard (B : Finset ℕ) (N d a : ℕ)
    (hB : ∀ n ∈ B, n ≤ N ∧ n % d = a) : B.card ≤ N / d + 1 := by
  classical
  have hinj : Set.InjOn (fun n : ℕ => n / d) B := by
    intro n hn m hm hnm
    have hnmod := (hB n hn).2
    have hmmod := (hB m hm).2
    have h1 := Nat.mod_add_div n d
    have h2 := Nat.mod_add_div m d
    change n / d = m / d at hnm
    rw [hnmod, hnm] at h1
    rw [hmmod] at h2
    omega
  calc
    B.card = (B.image (fun n => n / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / d + 1)).card := Finset.card_le_card (by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB n hn).1)))
    _ = N / d + 1 := Finset.card_range _

theorem oneResidueRealBound (B : Finset ℕ) {T : ℝ} {d a : ℕ}
    (hd : 0 < d) (hT : 0 ≤ T)
    (hB : ∀ n ∈ B, (n : ℝ) ≤ T ∧ n % d = a) :
    (B.card : ℝ) ≤ 1 + T / d := by
  have hh := oneResidueCard B ⌊T⌋₊ d a (fun n hn =>
    ⟨(Nat.le_floor_iff hT).mpr (hB n hn).1, (hB n hn).2⟩)
  have hdiv : ((⌊T⌋₊ / d : ℕ) : ℝ) ≤ T / d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    have hh : (⌊T⌋₊ / d) * d ≤ ⌊T⌋₊ := Nat.div_mul_le_self _ _
    exact (by exact_mod_cast hh : (⌊T⌋₊ / d : ℕ) * (d : ℝ) ≤ ⌊T⌋₊).trans (Nat.floor_le hT)
  have hcast : (B.card : ℝ) ≤ (⌊T⌋₊ / d : ℕ) + 1 := by exact_mod_cast hh
  linarith

theorem oneResidueBelowModulus (B : Finset ℕ) {d a : ℕ}
    (hB : ∀ n ∈ B, n < d ∧ n % d = a) : B.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro n hn m hm
  have hn' := (hB n hn).2
  have hm' := (hB m hm).2
  rw [Nat.mod_eq_of_lt (hB n hn).1] at hn'
  rw [Nat.mod_eq_of_lt (hB m hm).1] at hm'
  exact hn'.trans hm'.symm

#print axioms oneResidueCard
#print axioms oneResidueRealBound
#print axioms oneResidueBelowModulus
end AmicableResidues


end


/- SieveAsymptotics -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableProgressions
open Filter
open scoped Topology

noncomputable def normalizedError (u : ℝ) : ℝ :=
  3 * u * (1 + u / 2) ^ 3 * Real.exp (-u / 2)

theorem normalizedError_tendsto : Tendsto normalizedError atTop (𝓝 0) := by
  have hk (k : ℕ) : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u / 2)) atTop (𝓝 0) := by
    have hh := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (1 / 2) (by norm_num)
    simpa only [Real.rpow_natCast, neg_mul, one_div_mul_eq_div, neg_div] using hh
  have hh := (((hk 1).const_mul 3).add ((hk 2).const_mul (9 / 2))).add
    (((hk 3).const_mul (9 / 4)).add ((hk 4).const_mul (3 / 8)))
  convert hh using 1
  · ext u
    unfold normalizedError
    ring
  · norm_num

theorem sieveErrorEventually : ∀ᶠ u : ℝ in atTop,
    0 < u ∧ 3 * Real.exp (u / 2) * (1 + u / 2) ^ 3 ≤ Real.exp u / u := by
  filter_upwards [normalizedError_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with u hu hu0
  refine ⟨hu0, (le_div_iff₀ hu0).mpr ?_⟩
  have he : Real.exp (-u / 2) * Real.exp u = Real.exp (u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = normalizedError u * Real.exp u := by unfold normalizedError; rw [mul_assoc _ _ (Real.exp u), he]; ring
    _ ≤ 1 * Real.exp u := mul_le_mul_of_nonneg_right hu.le (Real.exp_pos u).le
    _ = _ := one_mul _

theorem progressionTrivialBound (N q a : ℕ) (hq : 0 < q) :
    (primeCount N q a : ℝ) ≤ 1 + (N : ℝ) / q := by
  apply AmicableResidues.oneResidueRealBound _ hq (Nat.cast_nonneg N)
  intro n hn
  obtain ⟨hnA, _⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnN, hnmod⟩ := Finset.mem_filter.mp hnA
  exact ⟨Nat.cast_le.mpr (Finset.mem_range.mp hnN).le, hnmod⟩

theorem brunTitchmarshUniform : ∃ C : ℝ, 0 < C ∧
    ∀ N q a : ℕ, 0 < q → q < N → (primeCount N q a : ℝ) ≤
      C * N / ((q.totient : ℝ) * Real.log ((N : ℝ) / q)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp sieveErrorEventually
  let C : ℝ := max 5 (2 * max U 1)
  have hC5 : 5 ≤ C := le_max_left _ _
  have hCU : 2 * max U 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun N q a hq hqN => ?_⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hq.trans hqN
  have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hphiQ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  let t : ℝ := (N : ℝ) / q
  let u : ℝ := Real.log t
  let Z : ℝ := (N : ℝ) / ((q.totient : ℝ) * u)
  have ht1 : 1 < t := (one_lt_div hqR).mpr (by exact_mod_cast hqN)
  have hu : 0 < u := Real.log_pos ht1
  have ht : Real.exp u = t := Real.exp_log (by linarith)
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hratio : t / u ≤ Z := by
    have hh := div_le_div_of_nonneg_left hNR.le hphi hphiQ
    have hh' := div_le_div_of_nonneg_right hh hu.le
    simpa only [t, Z, div_div] using hh'
  change (primeCount N q a : ℝ) ≤ C * N / ((q.totient : ℝ) * u)
  suffices (primeCount N q a : ℝ) ≤ C * Z by simpa [Z, mul_div_assoc] using this
  by_cases hlarge : U ≤ u
  · have herr := (hU u hlarge).2
    have hz : 1 < Real.exp (u / 2) := Real.one_lt_exp_iff.mpr (by linarith)
    have hb := progressionPrimeBound N q a (Real.exp (u / 2)) hz hq
    rw [Real.log_exp] at hb
    have hmain : 2 * (N : ℝ) / ((q.totient : ℝ) * (u / 2)) = 4 * Z := by
      dsimp [Z]
      field_simp
      ring
    rw [hmain] at hb
    rw [ht] at herr
    have htotal : (primeCount N q a : ℝ) ≤ 5 * Z := by linarith [herr.trans hratio]
    exact htotal.trans (mul_le_mul_of_nonneg_right hC5 hZ0)
  · have hb := progressionTrivialBound N q a hq
    have huU : u ≤ max U 1 := (le_of_not_ge hlarge).trans (le_max_left _ _)
    have hCu : 2 * u ≤ C := by linarith
    calc
      (primeCount N q a : ℝ) ≤ 1 + t := hb
      _ ≤ 2 * t := by linarith
      _ = 2 * u * (t / u) := by field_simp
      _ ≤ C * (t / u) := mul_le_mul_of_nonneg_right hCu (by positivity)
      _ ≤ C * Z := mul_le_mul_of_nonneg_left hratio hC0.le

#print axioms brunTitchmarshUniform
#print axioms normalizedError_tendsto
#print axioms sieveErrorEventually
#print axioms progressionTrivialBound
end AmicableProgressions



end


/- PrimeReciprocals -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePrimeReciprocals
open AmicableProgressions
open scoped BigOperators

theorem shellReciprocalBound {C : ℝ} (hC : 0 < C)
    (hBT : ∀ N q a : ℕ, 0 < q → q < N → (primeCount N q a : ℝ) ≤
      C * N / ((q.totient : ℝ) * Real.log ((N : ℝ) / q)))
    (P : Finset ℕ) (d a k : ℕ) (hd : 0 < d)
    (hP : ∀ p ∈ P, p.Prime ∧ Nat.ModEq d p a ∧ d * 2 ^ k ≤ p ∧ p < d * 2 ^ (k + 1)) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ (2 * C / ((d.totient : ℝ) * Real.log 2)) * (1 / ((k : ℝ) + 1)) := by
  classical
  let N := d * 2 ^ (k + 1)
  have hsub : P ⊆ (((Finset.range N).filter (fun n => Nat.ModEq d n a)).filter Nat.Prime) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hP p hp).2.2.2, (hP p hp).2.1⟩, (hP p hp).1⟩
  have hdN : d < N := by
    have hh : 1 < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    dsimp [N]
    nlinarith
  have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hBT N d a hd hdN)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hkR : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log ((N : ℝ) / d) = (k + 1 : ℕ) * Real.log 2 := by
    dsimp [N]
    push_cast
    rw [mul_div_cancel_left₀ _ hdR.ne', Real.log_pow]
    push_cast
    rfl
  have hsum : ∑ p ∈ P, (1 : ℝ) / p ≤ (P.card : ℝ) / ((d : ℝ) * 2 ^ k) := by
    calc
      _ ≤ ∑ p ∈ P, (1 : ℝ) / ((d : ℝ) * 2 ^ k) := Finset.sum_le_sum (by
        intro p hp
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hP p hp).2.2.1))
      _ = _ := by simp [div_eq_mul_inv]
  refine hsum.trans ((div_le_div_of_nonneg_right hcard (by positivity)).trans_eq ?_)
  rw [hlogN]
  dsimp [N]
  push_cast
  rw [pow_succ]
  field_simp

theorem reciprocalAboveModulus {C : ℝ} (hC : 0 < C)
    (hBT : ∀ N q a : ℕ, 0 < q → q < N → (primeCount N q a : ℝ) ≤
      C * N / ((q.totient : ℝ) * Real.log ((N : ℝ) / q)))
    (P : Finset ℕ) (d a N : ℕ) (hd : 0 < d) (hN : 1 ≤ N)
    (hP : ∀ p ∈ P, p.Prime ∧ Nat.ModEq d p a ∧ d ≤ p ∧ p ≤ N) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ (2 * C / ((d.totient : ℝ) * Real.log 2)) *
      ∑ k ∈ Finset.range (⌊Real.log N / Real.log 2⌋₊ + 1), (1 : ℝ) / (k + 1) := by
  classical
  let K := ⌊Real.log N / Real.log 2⌋₊
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcover : ∀ p ∈ P, ∃ k : ℕ, k ≤ K ∧ d * 2 ^ k ≤ p ∧ p < d * 2 ^ (k + 1) := by
    intro p hp
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := (p : ℝ) / d)
      ((one_le_div hdR).mpr (by exact_mod_cast (hP p hp).2.2.1))
      (by norm_num : (1 : ℝ) < 2)
    have hklo : (d : ℝ) * 2 ^ k ≤ p := by
      have hh := (le_div_iff₀ hdR).mp hk1
      linarith
    have hkhi : (p : ℝ) < (d : ℝ) * 2 ^ (k + 1) := by
      have hh := (div_lt_iff₀ hdR).mp hk2
      linarith
    refine ⟨k, ?_, by exact_mod_cast hklo, by exact_mod_cast hkhi⟩
    have hpowN : (2 : ℝ) ^ k ≤ N := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hpN : (p : ℝ) ≤ N := by exact_mod_cast (hP p hp).2.2.2
      have hpow : 0 ≤ (2 : ℝ) ^ k := by positivity
      nlinarith
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) hpowN
    rw [Real.log_pow] at hh
    apply Nat.le_floor
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hh
  choose! idx hidx using hcover
  have hsplit := Finset.sum_fiberwise_of_maps_to
    (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx p hp).1))
    (fun p : ℕ => (1 : ℝ) / p)
  rw [← hsplit]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply shellReciprocalBound hC hBT _ d a k hd
  intro p hp
  obtain ⟨hpP, hpk⟩ := Finset.mem_filter.mp hp
  exact ⟨(hP p hpP).1, (hP p hpP).2.1, hpk ▸ (hidx p hpP).2⟩

theorem shiftedHarmonicBound (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1) ≤ 1 + Real.log (K + 1 : ℕ) := by
  have heq : ∑ k ∈ Finset.range (K + 1), (1 : ℝ) / (k + 1) =
      ∑ j ∈ Finset.Icc 1 (K + 1), (1 : ℝ) / j := by
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk l hl h
      omega
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      push_cast
      rfl
  rw [heq]
  simpa only [one_div] using Aux.sum_inv_le_log (K + 1) (by omega)

noncomputable def harmonicConstant : ℝ := 1 + Real.log (1 + 1 / Real.log 2)

theorem harmonicConstant_pos : 0 < harmonicConstant := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have harg : 1 < 1 + 1 / Real.log 2 := by linarith [one_div_pos.mpr hlog]
  unfold harmonicConstant
  linarith [Real.log_pos harg]

theorem dyadicHarmonicBound (N : ℕ) (hN : 3 ≤ N) :
    ∑ k ∈ Finset.range (⌊Real.log N / Real.log 2⌋₊ + 1), (1 : ℝ) / (k + 1) ≤
      harmonicConstant * (1 + Real.log (Real.log N)) := by
  let K := ⌊Real.log N / Real.log 2⌋₊
  let D : ℝ := 1 + 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : 1 < Real.log (N : ℝ) := by
    have hh := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN))
    simpa only [Real.log_exp] using hh
  have hD : 1 < D := by dsimp [D]; linarith [one_div_pos.mpr hlog2]
  have hupper : (K + 1 : ℕ) ≤ D * Real.log N := by
    have hh := Nat.floor_le (div_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) hlog2.le)
    change (K : ℝ) ≤ _ at hh
    push_cast
    calc
      (K : ℝ) + 1 ≤ Real.log N / Real.log 2 + 1 := by linarith
      _ ≤ Real.log N / Real.log 2 + Real.log N := by linarith
      _ = _ := by dsimp [D]; ring
  have hlogs := Real.log_le_log (by positivity : (0 : ℝ) < (K + 1 : ℕ)) hupper
  rw [Real.log_mul (by linarith : D ≠ 0) (by linarith : Real.log (N : ℝ) ≠ 0)] at hlogs
  have hlogD : 0 ≤ Real.log D := (Real.log_pos hD).le
  have hloglog : 0 ≤ Real.log (Real.log (N : ℝ)) := (Real.log_pos hlogN).le
  have hh := shiftedHarmonicBound K
  change _ ≤ (1 + Real.log D) * (1 + Real.log (Real.log N))
  nlinarith [mul_nonneg hlogD hloglog]

#print axioms shiftedHarmonicBound
#print axioms harmonicConstant_pos
#print axioms dyadicHarmonicBound
#print axioms shellReciprocalBound
#print axioms reciprocalAboveModulus
end AmicablePrimeReciprocals



namespace AmicablePrimeReciprocals

theorem belowModulus (P : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hP : ∀ p ∈ P, p.Prime ∧ d ∣ p + 1 ∧ p < d) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ 2 / (d.totient : ℝ) := by
  classical
  have hsub : P ⊆ {d - 1} := by
    intro p hp
    have hpd := (hP p hp).2.2
    have heq : p + 1 = d := Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) (hP p hp).2.1)
    simpa only [Finset.mem_singleton] using (show p = d - 1 by omega)
  by_cases he : P = ∅
  · simp only [he, Finset.sum_empty]
    positivity
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
  have hp2 := (hP p hp).1.two_le
  have hpd : p = d - 1 := by simpa only [Finset.mem_singleton] using hsub hp
  have hd2 : 2 ≤ d := by have := (hP p hp).2.2; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdm : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (show 0 < d - 1 by omega)
  calc
    _ ≤ ∑ p ∈ ({d - 1} : Finset ℕ), (1 : ℝ) / p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1 / (d - 1 : ℕ) := by simp
    _ ≤ 2 / (d : ℝ) := by
      apply (div_le_div_iff₀ hdm hdR).mpr
      have hh : d ≤ 2 * (d - 1) := by omega
      simpa only [one_mul] using (show (d : ℝ) ≤ 2 * (d - 1 : ℕ) by exact_mod_cast hh)
    _ ≤ 2 / (d.totient : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hphi (by exact_mod_cast Nat.totient_le d)

theorem minusOneResidue (p d : ℕ) (hd : 0 < d) (h : d ∣ p + 1) :
    Nat.ModEq d p (d - 1) := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hd]
  exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)).symm
theorem primeReciprocalUniform : ∃ K : ℝ, 0 < K ∧
    ∀ (N d : ℕ) (P : Finset ℕ), 3 ≤ N → 0 < d →
    (∀ p ∈ P, p.Prime ∧ p ≤ N ∧ d ∣ p + 1) →
    ∑ p ∈ P, (1 : ℝ) / p ≤ K * (1 + Real.log (Real.log N)) / d.totient := by
  classical
  obtain ⟨C, hC, hBT⟩ := AmicableProgressions.brunTitchmarshUniform
  let K := 2 + 2 * C * harmonicConstant / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhc := harmonicConstant_pos
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro N d P hN hd hP
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlogN : 1 < Real.log (N : ℝ) := by
    have hh := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN))
    simpa only [Real.log_exp] using hh
  have hloglog : 0 ≤ Real.log (Real.log (N : ℝ)) := (Real.log_pos hlogN).le
  have hlo := belowModulus (P.filter (· < d)) d hd (by
    intro p hp
    obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp hp
    exact ⟨(hP p hp).1, (hP p hp).2.2, hpd⟩)
  have hhi := reciprocalAboveModulus hC hBT (P.filter (fun p => ¬ p < d)) d (d - 1) N hd
    (by omega) (by
      intro p hp
      obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp hp
      exact ⟨(hP p hp).1, minusOneResidue p d hd (hP p hp).2.2, by omega, (hP p hp).2.1⟩)
  have hhi' := hhi.trans (mul_le_mul_of_nonneg_left (dyadicHarmonicBound N hN) (by positivity))
  have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p => p < d) (fun p => (1 : ℝ) / p)
  calc
    _ ≤ 2 / (d.totient : ℝ) + (2 * C / ((d.totient : ℝ) * Real.log 2)) *
        (harmonicConstant * (1 + Real.log (Real.log N))) := by linarith
    _ ≤ K * (1 + Real.log (Real.log N)) / d.totient := by
      dsimp [K]
      field_simp
      nlinarith [mul_nonneg hlog2.le hloglog]

#print axioms belowModulus
#print axioms minusOneResidue
#print axioms primeReciprocalUniform
end AmicablePrimeReciprocals


end


/- SigmaCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaCounting
open scoped BigOperators
open AmicableManuscript

/-- A factorization of d, together with the associated distinct prime factors of V. -/
def Witness (d V : ℕ) (l : List ℕ) : Prop :=
  (∀ a ∈ l, 1 < a) ∧ l.prod = d ∧
  ∃ q : Fin l.length → ℕ, (∀ i, (q i).Prime ∧ l.get i ∣ q i + 1 ∧ q i ≤ V) ∧
    (∏ i, q i) ∣ V

theorem existsWitness {d V : ℕ} (hd : 0 < d) (hV : Squarefree V) (hdiv : d ∣ sigma V) :
    ∃ l : List ℕ, Witness d V l := by
  classical
  rw [AmicableWeight.sigma_squarefree hV] at hdiv
  obtain ⟨e, he, heprod⟩ := AmicableAllocation.distributeDivisor V.primeFactors (fun q => q + 1) hdiv
  let T := V.primeFactors.filter (fun q => e q ≠ 1)
  have hepos : ∀ q ∈ V.primeFactors, 0 < e q := by
    intro q hq
    have hh := he q hq
    exact Nat.pos_of_dvd_of_pos hh (by omega)
  let E : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let a := fun i : Fin (Fintype.card T) => e (E i).val
  let q := fun i : Fin (Fintype.card T) => (E i).val
  have haprod : ∏ i, a i = d := by
    rw [show (∏ i, a i) = ∏ t : T, e t.val from E.prod_comp (fun t : T => e t.val)]
    change (∏ t ∈ T.attach, e t.val) = d
    rw [Finset.prod_attach T e]
    simpa [T, Finset.prod_filter_ne_one] using heprod
  have haq : ∀ i, 1 < a i ∧ (q i).Prime ∧ a i ∣ q i + 1 ∧ q i ≤ V := by
    intro i
    have ht := (E i).property
    obtain ⟨hpf, hne⟩ := Finset.mem_filter.mp ht
    exact ⟨by have := hepos _ hpf; dsimp [a]; omega,
      Nat.prime_of_mem_primeFactors hpf, he _ hpf,
      Nat.le_of_dvd (Nat.pos_of_ne_zero hV.ne_zero) (Nat.dvd_of_mem_primeFactors hpf)⟩
  have hqprod : (∏ i, q i) ∣ V := by
    rw [show (∏ i, q i) = ∏ t : T, t.val from E.prod_comp (fun t : T => t.val)]
    change (∏ t ∈ T.attach, t.val) ∣ V
    rw [Finset.prod_attach T (fun p : ℕ => p)]
    exact (Finset.prod_dvd_prod_of_subset T V.primeFactors (fun p : ℕ => p) (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd V)
  refine ⟨List.ofFn a, ?_⟩
  unfold Witness
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact (haq i).1
  · rw [List.prod_ofFn]
    exact haprod
  · let E' : Fin (List.ofFn a).length ≃ Fin (Fintype.card T) := finCongr List.length_ofFn
    refine ⟨fun i => q (E' i), ?_, ?_⟩
    · intro i
      have hg : (List.ofFn a).get i = a (E' i) := List.get_ofFn a i
      rw [hg]
      exact (haq (E' i)).2
    · rw [E'.prod_comp q]
      exact hqprod

theorem multiplesCard (F : Finset ℕ) (N d : ℕ) (hd : 0 < d)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N ∧ d ∣ n) :
    (F.card : ℝ) ≤ (N : ℝ) / d := by
  classical
  have hsub : F ⊆ (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hF n hn).2.1; omega),
      (hF n hn).1.ne', (hF n hn).2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_multiples'] at hcard
  have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  exact (Nat.cast_le.mpr hcard).trans hdiv

theorem fixedFactorizationCount (F : Finset ℕ) (N M : ℕ) (l : List ℕ)
    (hF : ∀ V ∈ F, 0 < V ∧ V ≤ N ∧
      ∃ q : Fin l.length → ℕ, (∀ i, (q i).Prime ∧ l.get i ∣ q i + 1 ∧ q i ≤ M) ∧
        (∏ i, q i) ∣ V) :
    (F.card : ℝ) ≤ (N : ℝ) * ∏ i : Fin l.length,
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ l.get i ∣ p + 1), (1 : ℝ) / p := by
  classical
  let P := fun i : Fin l.length => (Finset.range (M + 1)).filter (fun p => p.Prime ∧ l.get i ∣ p + 1)
  choose! q hq hqdiv using fun V hV => (hF V hV).2.2
  have hmaps : ∀ V ∈ F, q V ∈ Fintype.piFinset P := by
    intro V hV
    simp only [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hq V hV i).2.2; omega),
      (hq V hV i).1, (hq V hV i).2.1⟩
  have hsplit := Finset.sum_fiberwise_of_maps_to hmaps (fun _ : ℕ => (1 : ℝ))
  calc
    (F.card : ℝ) = ∑ f ∈ Fintype.piFinset P, ((F.filter (fun V => q V = f)).card : ℝ) := by
      simpa using hsplit.symm
    _ ≤ ∑ f ∈ Fintype.piFinset P, (N : ℝ) / ∏ i, (f i : ℝ) := by
      apply Finset.sum_le_sum
      intro f hf
      have hfP : ∀ i, f i ∈ P i := Fintype.mem_piFinset.mp hf
      have hpos : 0 < ∏ i, f i := Finset.prod_pos (fun i _ =>
        (Finset.mem_filter.mp (hfP i)).2.1.pos)
      simpa only [Nat.cast_prod] using multiplesCard (F.filter (fun V => q V = f)) N (∏ i, f i) hpos (by
        intro V hV
        obtain ⟨hVF, hqf⟩ := Finset.mem_filter.mp hV
        exact ⟨(hF V hVF).1, (hF V hVF).2.1, hqf ▸ hqdiv V hVF⟩)
    _ = _ := by
      rw [Finset.prod_univ_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.prod_div_distrib]
      simp [div_eq_mul_inv]

#print axioms existsWitness
#print axioms multiplesCard
#print axioms fixedFactorizationCount
end AmicableSigmaCounting


end


/- TotientBounds -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableTotient
open scoped BigOperators

theorem primeHalf {p : ℕ} (hp : p.Prime) : p ≤ 2 * p.totient := by
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

theorem primeListHalf (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    l.prod ≤ 2 ^ l.length * l.prod.totient := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have htail := ih (fun q hq => hl q (by simp [hq]))
    simp only [List.prod_cons, List.length_cons]
    calc
      p * l.prod ≤ (2 * p.totient) * (2 ^ l.length * l.prod.totient) :=
        Nat.mul_le_mul (primeHalf hp) htail
      _ = 2 ^ (l.length + 1) * (p.totient * l.prod.totient) := by ring
      _ ≤ 2 ^ (l.length + 1) * (p * l.prod).totient :=
        Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative p l.prod)

theorem totientHalf (n : ℕ) : n ≤ 2 ^ (ArithmeticFunction.cardFactors n) * n.totient := by
  by_cases hn : n = 0
  · simp [hn]
  have hh := primeListHalf n.primeFactorsList (fun p hp => Nat.prime_of_mem_primeFactorsList hp)
  simpa only [Nat.prod_primeFactorsList hn, ArithmeticFunction.cardFactors_apply] using hh

theorem factorTotientBound (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) :
    l.prod ≤ 2 ^ (ArithmeticFunction.cardFactors l.prod) * (l.map Nat.totient).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have htail := ih (fun b hb => hl b (by simp [hb]))
    have hlpos : 0 < l.prod := List.prod_pos (by intro b hb; exact hl b (by simp [hb]))
    simp only [List.prod_cons, List.map_cons]
    rw [ArithmeticFunction.cardFactors_mul ha.ne' hlpos.ne']
    calc
      a * l.prod ≤ (2 ^ ArithmeticFunction.cardFactors a * a.totient) *
          (2 ^ ArithmeticFunction.cardFactors l.prod * (l.map Nat.totient).prod) :=
        Nat.mul_le_mul (totientHalf a) htail
      _ = _ := by rw [pow_add]; ring

#print axioms primeHalf
#print axioms primeListHalf
#print axioms totientHalf
#print axioms factorTotientBound
end AmicableTotient

end


/- SigmaCountBound -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaCounting
open scoped BigOperators
open AmicableManuscript

theorem fixedWitnessBound (F : Finset ℕ) (N M d : ℕ) (l : List ℕ) (K : ℝ)
    (hK : 1 ≤ K) (hd : 0 < d) (hNM : N ≤ M)
    (hl : (∀ a ∈ l, 1 < a) ∧ l.prod = d)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ V ∈ F, 0 < V ∧ V ≤ N ∧ Witness d V l) :
    (F.card : ℝ) ≤ (N : ℝ) * (2 * K) ^ ArithmeticFunction.cardFactors d / d := by
  have hcount := fixedFactorizationCount F N M l (by
    intro V hV
    obtain ⟨q, hq, hqd⟩ := (hF V hV).2.2.2.2
    exact ⟨(hF V hV).1, (hF V hV).2.1, q,
      fun i => ⟨(hq i).1, (hq i).2.1, ((hq i).2.2.trans (hF V hV).2.1).trans hNM⟩, hqd⟩)
  have hlen := AmicablePartitions.factorListLengthNat hd l hl.1 hl.2
  let T := (l.map Nat.totient).prod
  have hTpos : 0 < T := List.prod_pos (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact Nat.totient_pos.mpr (by have := hl.1 b hb; omega))
  have hprodT : (∏ i : Fin l.length, ((l.get i).totient : ℝ)) = T := by
    rw [← Nat.cast_prod, ← List.prod_ofFn]
    congr 1
    change (List.ofFn (Nat.totient ∘ l.get)).prod = T
    rw [← List.map_ofFn, List.ofFn_get]
  have hcost : (∏ i : Fin l.length,
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ l.get i ∣ p + 1), (1 : ℝ) / p)
      ≤ (2 * K) ^ ArithmeticFunction.cardFactors d / d := by
    calc
      _ ≤ ∏ i : Fin l.length, K / (l.get i).totient := Finset.prod_le_prod₀
        (by intros; positivity) (fun i _ => hprime _ (by have := hl.1 _ (List.get_mem l i); omega))
      _ = K ^ l.length / T := by rw [Finset.prod_div_distrib, hprodT]; simp
      _ ≤ K ^ ArithmeticFunction.cardFactors d / T := div_le_div_of_nonneg_right
        (pow_le_pow_right₀ hK hlen) (Nat.cast_nonneg T)
      _ ≤ (2 * K) ^ ArithmeticFunction.cardFactors d / d := by
        apply (div_le_div_iff₀ (by exact_mod_cast hTpos : (0 : ℝ) < T)
          (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
        have ht := AmicableTotient.factorTotientBound l (fun a ha => by have := hl.1 a ha; omega)
        rw [hl.2] at ht
        have htR : (d : ℝ) ≤ (2 : ℝ) ^ ArithmeticFunction.cardFactors d * T := by exact_mod_cast ht
        have hh := mul_le_mul_of_nonneg_left htR (pow_nonneg (by linarith : 0 ≤ K) (ArithmeticFunction.cardFactors d))
        rw [mul_pow]
        nlinarith
  exact hcount.trans (by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg N))

theorem sigmaDivisibilityBound (F : Finset ℕ) (N M d : ℕ) (K : ℝ)
    (hK : 1 ≤ K) (hd : 0 < d) (hNM : N ≤ M)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ V ∈ F, Squarefree V ∧ V ≤ N ∧ d ∣ sigma V) :
    (F.card : ℝ) ≤ (N : ℝ) * (2 * K) ^ ArithmeticFunction.cardFactors d *
      (ArithmeticFunction.cardFactors d : ℝ) ^ ArithmeticFunction.cardFactors d / d := by
  classical
  choose! l hl using fun V hV => existsWitness hd (hF V hV).1 (hF V hV).2.2
  let B := F.image l
  have hB : ∀ a ∈ B, (∀ b ∈ a, 1 < b) ∧ a.prod = d := by
    intro a ha
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨(hl V hV).1, (hl V hV).2.1⟩
  have hcardB := AmicablePartitions.allFactorListsBoundNat hd B hB
  have hsplit := Finset.sum_fiberwise_of_maps_to (s := F) (t := B) (fun V hV => Finset.mem_image_of_mem l hV)
    (fun _ : ℕ => (1 : ℝ))
  have hbound : (F.card : ℝ) ≤ (B.card : ℝ) * ((N : ℝ) * (2 * K) ^ ArithmeticFunction.cardFactors d / d) := by
    calc
      _ = ∑ a ∈ B, ((F.filter (fun V => l V = a)).card : ℝ) := by simpa [B] using hsplit.symm
      _ ≤ ∑ _ ∈ B, (N : ℝ) * (2 * K) ^ ArithmeticFunction.cardFactors d / d := by
        apply Finset.sum_le_sum
        intro a ha
        apply fixedWitnessBound _ N M d a K hK hd hNM (hB a ha) hprime
        intro V hV
        obtain ⟨hVF, hla⟩ := Finset.mem_filter.mp hV
        exact ⟨Nat.pos_of_ne_zero (hF V hVF).1.ne_zero, (hF V hVF).2.1, hla ▸ hl V hVF⟩
      _ = _ := by simp
  have hcardR : (B.card : ℝ) ≤ (ArithmeticFunction.cardFactors d : ℝ) ^ ArithmeticFunction.cardFactors d := by
    exact_mod_cast hcardB
  have hh := mul_le_mul_of_nonneg_right hcardR (show 0 ≤ (N : ℝ) * (2 * K) ^ ArithmeticFunction.cardFactors d / d by positivity)
  exact hbound.trans (hh.trans_eq (by ring))

#print axioms fixedWitnessBound
#print axioms sigmaDivisibilityBound
end AmicableSigmaCounting

end


/- ReciprocalTails -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableTails
open scoped BigOperators

theorem inverseSquareStep {t : ℝ} (ht : 0 < t) :
    1 / (t + 1) ^ 2 ≤ 1 / t - 1 / (t + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  field_simp
  nlinarith

theorem reciprocalSquareTailNat (F : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hF : ∀ n ∈ F, N < n) :
    ∑ n ∈ F, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  classical
  let M := F.sup id
  have hsub : F ⊆ Finset.Ico (N + 1) (M + 1) := by
    intro n hn
    exact Finset.mem_Ico.mpr ⟨by have := hF n hn; omega,
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
  calc
    _ ≤ ∑ n ∈ Finset.Ico (N + 1) (M + 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = ∑ k ∈ Finset.range (M + 1 - (N + 1)), (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 :=
      Finset.sum_Ico_eq_sum_range _ _ _
    _ ≤ ∑ k ∈ Finset.range (M + 1 - (N + 1)), ((1 : ℝ) / (N + k : ℕ) - 1 / (N + (k + 1) : ℕ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hh := inverseSquareStep (t := (N + k : ℕ)) (by exact_mod_cast (show 0 < N + k by omega))
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hh
    _ = 1 / (N : ℝ) - 1 / (N + (M + 1 - (N + 1)) : ℕ) := by
      simpa using Finset.sum_range_sub' (fun k => (1 : ℝ) / (N + k : ℕ)) (M + 1 - (N + 1))
    _ ≤ _ := sub_le_self _ (one_div_nonneg.mpr (Nat.cast_nonneg _))

theorem reciprocalSquareTail (F : Finset ℕ) (T : ℝ) (hT : 2 ≤ T)
    (hF : ∀ n ∈ F, T < (n : ℝ)) :
    ∑ n ∈ F, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / T := by
  have hfloor : 1 ≤ ⌊T⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ T)).mpr (by norm_num; linarith)
  have hNpos : 0 < ⌊T⌋₊ := by omega
  have hh := reciprocalSquareTailNat F ⌊T⌋₊ hNpos (by
    intro n hn
    have hle := Nat.floor_le (by linarith : 0 ≤ T)
    have hlt := hF n hn
    exact_mod_cast (lt_of_le_of_lt hle hlt))
  refine hh.trans ?_
  apply (div_le_div_iff₀ (by exact_mod_cast hNpos : (0 : ℝ) < ⌊T⌋₊) (by linarith : 0 < T)).mpr
  have hlt := Nat.lt_floor_add_one T
  have hfloorR : (1 : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hfloor
  nlinarith

#print axioms inverseSquareStep
#print axioms reciprocalSquareTailNat
#print axioms reciprocalSquareTail
end AmicableTails

end


/- GcdReduction -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableGcdReduction
open AmicableManuscript Filter
open scoped Topology

theorem sigmaComplement {n d : ℕ} (hn : Squarefree n) (hd : d ∣ n)
    (hc : d.Coprime (sigma d)) (hs : d ∣ sigma n) : d ∣ sigma (n / d) := by
  have heq : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hcop : d.Coprime (n / d) := Nat.coprime_of_squarefree_mul (heq ▸ hn)
  rw [heq, sigma_mul hcop] at hs
  exact hc.dvd_of_dvd_mul_left hs

theorem primeSigmaComplement {n p : ℕ} (hn : Squarefree n) (hp : p.Prime)
    (hd : p ∣ n) (hs : p ∣ sigma n) : p ∣ sigma (n / p) := by
  apply sigmaComplement hn hd _ hs
  rw [sigma_prime hp, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right p

/-- The two alternatives at the start of Pollack's squarefree gcd estimate. -/
theorem squarefreeGcdAlternatives : ∀ᶠ A : ℝ in atTop, ∀ n : ℕ,
    Squarefree n → A < (Nat.gcd n (sigma n) : ℝ) →
    (∃ p : ℕ, p.Prime ∧ A ^ (1 / 2 : ℝ) < p ∧ p ∣ n ∧ p ∣ sigma (n / p)) ∨
    (∃ d : ℕ, A ^ (1 / 6 : ℝ) < d ∧ (d : ℝ) ≤ A ∧ d ∣ n ∧
      d.Coprime (sigma d) ∧ d ∣ sigma (n / d)) := by
  obtain ⟨N, hN⟩ := AmicableCoprimeDivisor.largeCoprimeDivisor (e := (1 / 6 : ℝ)) (by norm_num)
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (eventually_ge_atTop (N : ℝ)), eventually_gt_atTop (1 : ℝ)] with A hAN hA
  intro n hn hg
  let G := Nat.gcd n (sigma n)
  have hGsf : Squarefree G := hn.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  by_cases hlarge : ∃ p ∈ G.primeFactors, A ^ (1 / 2 : ℝ) < (p : ℝ)
  · obtain ⟨p, hpG, hpA⟩ := hlarge
    have hp := Nat.prime_of_mem_primeFactors hpG
    have hpn := (Nat.dvd_of_mem_primeFactors hpG).trans (Nat.gcd_dvd_left _ _)
    have hps := (Nat.dvd_of_mem_primeFactors hpG).trans (Nat.gcd_dvd_right _ _)
    exact Or.inl ⟨p, hp, hpA, hpn, primeSigmaComplement hn hp hpn hps⟩
  · have hAsqrt : 1 ≤ A ^ (1 / 2 : ℝ) := Real.one_le_rpow hA.le (by norm_num)
    have hrootA : A ^ (1 / 2 : ℝ) ≤ A := by
      conv_rhs => rw [← Real.rpow_one A]
      exact Real.rpow_le_rpow_of_exponent_le hA.le (by norm_num)
    obtain ⟨D, hDG, hAD, hDA⟩ := AmicableSelection.squarefreeDivisorCrossing hGsf hAsqrt
      (hrootA.trans_lt hg) (by
        intro p hp
        by_contra h
        exact hlarge ⟨p, hp, lt_of_not_ge h⟩)
    have hDA' : (D : ℝ) ≤ A := by
      simpa only [← Real.rpow_add (by linarith : 0 < A), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.rpow_one] using hDA
    have hDN : N ≤ D := by exact_mod_cast (hAN.trans hAD.le)
    have hDsf : Squarefree D := hGsf.squarefree_of_dvd hDG
    obtain ⟨d, hdD, hc, hdlower⟩ := hN D hDN hDsf
    have hdn := hdD.trans (hDG.trans (Nat.gcd_dvd_left _ _))
    have hds := hdD.trans (hDG.trans (Nat.gcd_dvd_right _ _))
    refine Or.inr ⟨d, ?_, ?_, hdn, hc, sigmaComplement hn hdn hc hds⟩
    · have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith : 0 ≤ A) _) hAD (by norm_num : (0 : ℝ) < 1 / 3)
      rw [← Real.rpow_mul (by linarith : 0 ≤ A)] at hh
      norm_num at hh hdlower
      exact hh.trans_le hdlower
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hDsf.ne_zero) hdD)).trans hDA'

#print axioms sigmaComplement
#print axioms primeSigmaComplement
#print axioms squarefreeGcdAlternatives
end AmicableGcdReduction

end


/- GcdCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableGcdCounting
open scoped BigOperators
open AmicableManuscript

noncomputable def factorCost (K : ℝ) (d : ℕ) : ℝ :=
  (2 * K) ^ ArithmeticFunction.cardFactors d *
    (ArithmeticFunction.cardFactors d : ℝ) ^ ArithmeticFunction.cardFactors d

theorem fixedDivisorCount (F : Finset ℕ) (N d : ℕ) (K : ℝ) (hK : 1 ≤ K) (hd : 0 < d)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ n ∈ F, Squarefree n ∧ n ≤ N ∧ d ∣ n ∧ d ∣ sigma (n / d)) :
    (F.card : ℝ) ≤ (N : ℝ) * factorCost K d / (d : ℝ) ^ 2 := by
  classical
  let B := F.image (fun n => n / d)
  have hinj : Set.InjOn (fun n => n / d) F := by
    intro n hn m hm heq
    have hn' := Nat.mul_div_cancel' (hF n hn).2.2.1
    have hm' := Nat.mul_div_cancel' (hF m hm).2.2.1
    change n / d = m / d at heq
    rw [heq] at hn'
    omega
  have hB : ∀ b ∈ B, Squarefree b ∧ b ≤ N / d ∧ d ∣ sigma b := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨(hF n hn).1.squarefree_of_dvd (Nat.div_dvd_of_dvd (hF n hn).2.2.1),
      Nat.div_le_div_right (hF n hn).2.1, (hF n hn).2.2.2⟩
  have hh := AmicableSigmaCounting.sigmaDivisibilityBound B (N / d) N d K hK hd (Nat.div_le_self N d) hprime hB
  have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  have hcost : 0 ≤ factorCost K d := by unfold factorCost; positivity
  calc
    (F.card : ℝ) = B.card := by rw [Finset.card_image_of_injOn hinj]
    _ ≤ ((N / d : ℕ) : ℝ) * factorCost K d / d := by simpa only [factorCost, mul_assoc] using hh
    _ ≤ ((N : ℝ) / d) * factorCost K d / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hcost) (Nat.cast_nonneg d)
    _ = _ := by ring

theorem divisorFamilyCount (F D : Finset ℕ) (N : ℕ) (K : ℝ) (hK : 1 ≤ K)
    (hD : ∀ d ∈ D, 0 < d)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ n ∈ F, Squarefree n ∧ n ≤ N ∧ ∃ d ∈ D, d ∣ n ∧ d ∣ sigma (n / d)) :
    (F.card : ℝ) ≤ (N : ℝ) * ∑ d ∈ D, factorCost K d / (d : ℝ) ^ 2 := by
  classical
  choose! d hd hddiv hdsig using fun n hn => (hF n hn).2.2
  have hsplit := Finset.sum_fiberwise_of_maps_to hd (fun _ : ℕ => (1 : ℝ))
  calc
    (F.card : ℝ) = ∑ a ∈ D, ((F.filter (fun n => d n = a)).card : ℝ) := by simpa using hsplit.symm
    _ ≤ ∑ a ∈ D, (N : ℝ) * factorCost K a / (a : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      apply fixedDivisorCount _ N a K hK (hD a ha) hprime
      intro n hn
      obtain ⟨hnF, hda⟩ := Finset.mem_filter.mp hn
      exact ⟨(hF n hnF).1, (hF n hnF).2.1, hda ▸ hddiv n hnF, hda ▸ hdsig n hnF⟩
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem primeDivisorFamilyCount (F D : Finset ℕ) (N : ℕ) (K T : ℝ) (hK : 1 ≤ K) (hT : 2 ≤ T)
    (hD : ∀ p ∈ D, p.Prime ∧ T < (p : ℝ))
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ n ∈ F, Squarefree n ∧ n ≤ N ∧ ∃ p ∈ D, p ∣ n ∧ p ∣ sigma (n / p)) :
    (F.card : ℝ) ≤ 4 * K * N / T := by
  have hh := divisorFamilyCount F D N K hK (fun p hp => (hD p hp).1.pos) hprime hF
  have heq : ∑ p ∈ D, factorCost K p / (p : ℝ) ^ 2 =
      2 * K * ∑ p ∈ D, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp [factorCost, ArithmeticFunction.cardFactors_apply_prime (hD p hp).1]
    ring
  rw [heq] at hh
  have ht := AmicableTails.reciprocalSquareTail D T hT (fun p hp => (hD p hp).2)
  have hh' := mul_le_mul_of_nonneg_left ht (show 0 ≤ (N : ℝ) * (2 * K) by positivity)
  exact hh.trans (by rw [← mul_assoc]; exact hh'.trans_eq (by ring))

#print axioms fixedDivisorCount
#print axioms divisorFamilyCount
#print axioms primeDivisorFamilyCount
end AmicableGcdCounting

namespace AmicableGcdCounting
open scoped BigOperators
open AmicableManuscript

theorem boundedCostFamilyCount (F D : Finset ℕ) (N : ℕ) (K T B : ℝ)
    (hK : 1 ≤ K) (hT : 2 ≤ T) (hB : 0 ≤ B)
    (hD : ∀ d ∈ D, T < (d : ℝ) ∧ factorCost K d ≤ B)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ n ∈ F, Squarefree n ∧ n ≤ N ∧ ∃ d ∈ D, d ∣ n ∧ d ∣ sigma (n / d)) :
    (F.card : ℝ) ≤ 2 * (N : ℝ) * B / T := by
  have hh := divisorFamilyCount F D N K hK (by
    intro d hd
    have := (hD d hd).1
    have hdR : (0 : ℝ) < d := by linarith
    exact_mod_cast hdR) hprime hF
  have hs : ∑ d ∈ D, factorCost K d / (d : ℝ) ^ 2 ≤ B * ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (hD d hd).2 (sq_nonneg (d : ℝ))
  have ht := AmicableTails.reciprocalSquareTail D T hT (fun d hd => (hD d hd).1)
  have hb := hs.trans (mul_le_mul_of_nonneg_left ht hB)
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N)).trans_eq (by ring))

#print axioms boundedCostFamilyCount
end AmicableGcdCounting

end


/- MertensUpper -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in vendor-licenses/PrimeGapsLib-LICENSE.
Authors: Axiom Math

Extracted Mertens upper-bound dependency for the amicable manuscript audit.
Sources and pinned upstream revision are recorded in vendor-provenance.json.
Only the needed statements have been extracted; compatibility changes are recorded there.
-/

open ArithmeticFunction Real
open scoped Nat
namespace PrimeGaps

/-- Log-factorial identity: `∑_{1 ≤ n ≤ N} log n = ∑_{1 ≤ d ≤ N} Λ(d) · ⌊N/d⌋`. -/
theorem sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n = ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h := sum_Ioc_mul_zeta_eq_sum vonMangoldt N
  aesop

/-- Key floating bound: `|∑_{d≤N} Λd·⌊N/d⌋ − N·T| ≤ ψ(N)` where `T = ∑_{d≤N} Λd/d`. -/
theorem abs_sum_vonMangoldt_div_sub (N : ℕ) :
    |(∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ)) - (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, Λ d / d| ≤
      ∑ d ∈ Finset.Ioc 0 N, Λ d := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hbound : ∀ d ∈ Finset.Ioc 0 N, |Λ d * ((N / d : ℕ) : ℝ) - (N : ℝ) * (Λ d / d)| ≤ Λ d := by
    intro d hd
    obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
    have hdpos : (0 : ℝ) < d := by positivity
    have hLnn : 0 ≤ Λ d := vonMangoldt_nonneg
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
    have hdm : (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) = N := by
      exact_mod_cast congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod N d)
    have hmod : ((N % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast Nat.mod_lt N hd0
    have hlt : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hdpos]
      linarith
    have heq : (N : ℝ) * (Λ d / d) = Λ d * ((N : ℝ) / d) := by ring
    rw [heq, ← mul_sub, abs_mul, abs_of_nonneg hLnn]
    have habs : |((N / d : ℕ) : ℝ) - (N : ℝ) / d| ≤ 1 := by grind
    exact mul_le_of_le_one_right hLnn habs
  calc |∑ d ∈ Finset.Ioc 0 N, (Λ d * ((N / d : ℕ) : ℝ) - (N : ℝ) * (Λ d / d))|
      ≤ ∑ d ∈ Finset.Ioc 0 N, |Λ d * ((N / d : ℕ) : ℝ) - (N : ℝ) * (Λ d / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ioc 0 N, Λ d := Finset.sum_le_sum hbound

/-- `∑_{n∈Ioc 0 N} Real.log n = Real.log (N !)`. -/
theorem sum_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, Real.log n = Real.log (N ! : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    grind

/-- Bounds on `∑_{n∈Ioc 0 N} log n`: within `N` of `N log N`, for `N ≥ 1`. -/
theorem abs_sum_log_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |(∑ n ∈ Finset.Ioc 0 N, Real.log n) - (N : ℝ) * Real.log N| ≤ (N : ℝ) := by
  have hNe : N ≠ 0 := by omega
  rw [sum_log_eq_log_factorial]
  have hup : Real.log (N ! : ℝ) ≤ (N : ℝ) * Real.log N := by
    rw [← sum_log_eq_log_factorial]
    calc ∑ n ∈ Finset.Ioc 0 N, Real.log n
        ≤ ∑ n ∈ Finset.Ioc 0 N, Real.log N :=
          Finset.sum_le_sum fun n hn ↦ Real.log_le_log (mod_cast (Finset.mem_Ioc.mp hn).1)
            (mod_cast (Finset.mem_Ioc.mp hn).2)
      _ = (N : ℝ) * Real.log N := by aesop
  have hlow := Stirling.le_log_factorial_stirling hNe
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2pi : 0 ≤ Real.log (2 * π) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  grind

/-- ψ-bound in the `Ioc 0 N` form: `∑_{d∈Ioc 0 N} Λ d ≤ (log 4 + 4)·N`. -/
theorem sum_vonMangoldt_Ioc_le (N : ℕ) :
    ∑ d ∈ Finset.Ioc 0 N, Λ d ≤ (Real.log 4 + 4) * (N : ℝ) := by
  have hpsi : Chebyshev.psi (N : ℝ) = ∑ n ∈ Finset.Icc 0 N, Λ n := by
    simp [Chebyshev.psi_eq_sum_Icc]
  have hIcc : ∑ n ∈ Finset.Icc 0 N, Λ n = ∑ d ∈ Finset.Ioc 0 N, Λ d := by
    rw [show Finset.Icc 0 N = insert 0 (Finset.Ioc 0 N) from ?_]
    · exact Finset.sum_insert_of_eq_zero_if_notMem fun _ ↦ ArithmeticFunction.map_zero
    · grind
  have hle := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
  grind

/-- **Integer von-Mangoldt Mertens:** `|T_N − log N| ≤ log 4 + 5` where
`T_N = ∑_{d∈Ioc 0 N} Λd/d`, for `N ≥ 1`. -/
theorem abs_sum_vonMangoldt_div_sub_log {N : ℕ} (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.Ioc 0 N, Λ d / d) - Real.log N| ≤ Real.log 4 + 5 := by
  have hNpos : (0 : ℝ) < N := by positivity
  set T := ∑ d ∈ Finset.Ioc 0 N, Λ d / d with hT
  have hid := sum_log_eq_sum_vonMangoldt_mul_div N
  have hfloat := abs_sum_vonMangoldt_div_sub N
  rw [← hT] at hfloat
  have hpsi := sum_vonMangoldt_Ioc_le N
  have hstir := abs_sum_log_sub_le hN
  have hcomb : |(N : ℝ) * T - (N : ℝ) * Real.log N| ≤ (Real.log 4 + 5) * (N : ℝ) := by grind
  rw [← mul_sub, abs_mul, abs_of_pos hNpos] at hcomb
  have hcomb' : (N : ℝ) * |T - Real.log N| ≤ (N : ℝ) * (Real.log 4 + 5) := by grind
  exact le_of_mul_le_mul_left hcomb' hNpos

end PrimeGaps

open scoped Topology Interval
open ArithmeticFunction Finset Real
namespace AmicableMertens
/-- **Von Mangoldt average, coefficient exactly 1.**
`∑_{n ≤ x} Λ(n)/n ≤ log x + C₂` for an absolute constant `C₂`, all `x ≥ 2`; the
coefficient on `log x` is exactly `1`. Proved from the Mertens-type bound
`PrimeGaps.abs_sum_vonMangoldt_div_sub_log` at `N = ⌊x⌋₊`, together with
`log ⌊x⌋₊ ≤ log x`. -/
theorem sum_vonMangoldt_div_le : ∃ C₂ : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / n ≤ Real.log x + C₂ := by
  refine ⟨Real.log 4 + 5, ?_⟩
  intro x hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ x))
  have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hN1
  have hkey := PrimeGaps.abs_sum_vonMangoldt_div_sub_log hN1
  rw [abs_le] at hkey
  have hfloor : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
  linarith [hkey.2, Real.log_le_log hNpos hfloor]

/-- **Drop prime powers.** `∑_{p ≤ x} (log p)/p ≤ log x + C₃` for `x ≥ 2`.
Since `Λ(p) = log p` on primes and `Λ(n)/n ≥ 0`, the prime sum is dominated by the
full von Mangoldt average `∑_{n ≤ x} Λ(n)/n` (`sum_vonMangoldt_div_le`) via
`Finset.sum_le_sum_of_subset_of_nonneg`, so one may take `C₃ = C₂`. -/
theorem sum_log_div_prime_le : ∃ C₃ : ℝ, ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log p / p ≤ Real.log x + C₃ := by
  obtain ⟨C₂, hC₂⟩ := sum_vonMangoldt_div_le
  refine ⟨C₂, fun x hx ↦ ?_⟩
  have hrw : ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log p / p =
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Λ p / p :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesBelow hp)]
  rw [hrw]
  have hsub : Nat.primesBelow (⌊x⌋₊ + 1) ⊆ Finset.Ioc 0 ⌊x⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesBelow] at hp
    exact Finset.mem_Ioc.mpr ⟨hp.2.pos, Nat.lt_succ_iff.mp hp.1⟩
  have hnonneg : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      n ∉ Nat.primesBelow (⌊x⌋₊ + 1) → 0 ≤ Λ n / n :=
    fun n _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  calc ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Λ p / p
      ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _ ≤ Real.log x + C₂ := hC₂ x hx

/-- A globally differentiable extension of `t ↦ (log t)⁻¹`: it agrees with `(log t)⁻¹` on
`[2, ∞)` and is continued below `2` by the tangent line at `2`. -/
private noncomputable def invLogExt (t : ℝ) : ℝ :=
  if t ≤ 2 then (Real.log 2)⁻¹ + (-(2 * (Real.log 2) ^ 2)⁻¹) * (t - 2) else (Real.log t)⁻¹

/-- The derivative of `invLogExt`: `-(t (log t)²)⁻¹` read at `max t 2`, so it is
`-(t (log t)²)⁻¹` above `2` and constant below. -/
private noncomputable def invLogExtDeriv (t : ℝ) : ℝ :=
  -(max t 2 * (Real.log (max t 2)) ^ 2)⁻¹

/-- `invLogExt` agrees with `(log t)⁻¹` on `[2, ∞)`. -/
private lemma invLogExt_eq_inv_log {t : ℝ} (ht : 2 ≤ t) : invLogExt t = (Real.log t)⁻¹ := by
  rcases eq_or_lt_of_le ht with h | h
  · simp only [invLogExt]; rw [if_pos (le_of_eq h.symm), ← h]; ring
  · simp only [invLogExt]; rw [if_neg (by linarith)]

/-- Above `2`, `invLogExtDeriv t` is `-(t (log t)²)⁻¹`. -/
private lemma invLogExtDeriv_of_two_lt {t : ℝ} (ht : 2 < t) :
    invLogExtDeriv t = -(t * (Real.log t) ^ 2)⁻¹ := by
  rw [invLogExtDeriv, max_eq_left ht.le]

/-- `t ↦ (log t)⁻¹` has derivative `-(t (log t)²)⁻¹` at every `t > 1`. -/
private lemma hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s ↦ (Real.log s)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t := by
  refine (Real.hasDerivAt_inv_log (by linarith : (0 : ℝ) < t).ne' ht.ne'
    (by linarith : (-1 : ℝ) < t).ne').congr_deriv ?_
  rw [neg_div, neg_inj, div_eq_mul_inv, mul_inv_rev, mul_comm]

/-- `invLogExtDeriv` is continuous: `max t 2` stays above `2`, where the logarithm is positive and
the denominator therefore nonzero. -/
private lemma continuous_invLogExtDeriv : Continuous invLogExtDeriv := by
  have hmax : ∀ t : ℝ, (2 : ℝ) ≤ max t 2 := fun t ↦ le_max_right _ _
  have hm : Continuous fun t : ℝ ↦ max t 2 := continuous_id.max continuous_const
  have hlog : Continuous fun t : ℝ ↦ Real.log (max t 2) :=
    hm.log fun t ↦ by linarith [hmax t]
  refine ((hm.mul (hlog.pow 2)).inv₀ fun t ↦ ?_).neg
  have hpos : 0 < Real.log (max t 2) := Real.log_pos (by linarith [hmax t])
  exact (mul_pos (by linarith [hmax t]) (pow_pos hpos 2)).ne'

/-- `invLogExt` is differentiable on all of `ℝ`, with derivative `invLogExtDeriv`. -/
private lemma hasDerivAt_invLogExt (y : ℝ) : HasDerivAt invLogExt (invLogExtDeriv y) y := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hne : ∀ y : ℝ, y ≠ 2 → HasDerivAt invLogExt (invLogExtDeriv y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hda : HasDerivAt (fun t ↦ (Real.log 2)⁻¹ + (-(2 * (Real.log 2) ^ 2)⁻¹) * (t - 2))
          (-(2 * (Real.log 2) ^ 2)⁻¹) y := by
        have := ((hasDerivAt_id y).sub_const (2 : ℝ)).const_mul (-(2 * (Real.log 2) ^ 2)⁻¹)
        simpa using (this.const_add ((Real.log 2)⁻¹))
      have heq : invLogExt =ᶠ[𝓝 y]
          (fun t ↦ (Real.log 2)⁻¹ + (-(2 * (Real.log 2) ^ 2)⁻¹) * (t - 2)) := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        simp only [invLogExt]; rw [if_pos (le_of_lt ht)]
      rw [invLogExtDeriv, max_eq_right hlt.le]
      exact hda.congr_of_eventuallyEq heq
    · have hd := hasDerivAt_inv_log (t := y) (by linarith)
      have heq : invLogExt =ᶠ[𝓝 y] (fun s ↦ (Real.log s)⁻¹) := by
        filter_upwards [eventually_gt_nhds hgt] with t ht
        simp only [invLogExt]; rw [if_neg (by linarith)]
      rw [invLogExtDeriv, max_eq_left hgt.le]
      exact hd.congr_of_eventuallyEq heq
  rcases eq_or_ne y 2 with rfl | hy
  · apply hasDerivAt_of_hasDerivAt_of_ne (fun z hz ↦ hne z hz)
    · have hcont_le : ContinuousWithinAt invLogExt (Set.Iic 2) 2 := by
        apply ContinuousWithinAt.congr
          (f := fun t ↦ (Real.log 2)⁻¹ + (-(2 * (Real.log 2) ^ 2)⁻¹) * (t - 2))
        · fun_prop
        · intro t ht; simp only [invLogExt]; rw [if_pos (Set.mem_Iic.mp ht)]
        · simp only [invLogExt]; rw [if_pos le_rfl]
      have hcont_ge : ContinuousWithinAt invLogExt (Set.Ici 2) 2 := by
        apply ContinuousWithinAt.congr (f := fun t ↦ (Real.log t)⁻¹)
        · exact ((Real.continuousAt_log (by norm_num)).continuousWithinAt).inv₀ hl2
        · intro t ht; exact invLogExt_eq_inv_log (Set.mem_Ici.mp ht)
        · simp only [invLogExt]; rw [if_pos le_rfl]; ring
      have hu : ContinuousWithinAt invLogExt (Set.Iic 2 ∪ Set.Ici 2) 2 := hcont_le.union hcont_ge
      rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
    · exact continuous_invLogExtDeriv.continuousAt
  · exact hne y hy

/-- **Abel/partial summation identity.** For `x ≥ e`, with partial sums
`A(t) = ∑_{p ≤ t} (log p)/p`, the inverse-prime sum is recovered by partial summation
against the C¹ weight `f(t) = 1/log t`:
  `∑_{p ≤ x} 1/p = A(x)/log x + ∫₂ˣ A(t)/(t (log t)²) dt`.
This applies `sum_mul_eq_sub_integral_mul` (`Mathlib.NumberTheory.AbelSummation`) with
weight `c k = if k.Prime then (log k)/k else 0`. Since `1/log t` is not differentiable
at `t ∈ {0, 1}`, it is replaced by a function `g` agreeing with `1/log t` on `[2, ∞)`
and differentiable on all of `[0, x]`; this is harmless because `A(t) = 0` for `t < 2`,
so the integrand vanishes where `g` and `1/log t` differ. -/
theorem abel_sum_inv_prime : ∀ x : ℝ, rexp 1 ≤ x →
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / p =
        (∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log p / p) / Real.log x + ∫ t in Set.Ioc (2 : ℝ) x,
              (∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p) / (t * (Real.log t) ^ 2) := by
  intro x hx
  have he2 : (2 : ℝ) < rexp 1 := by have := Real.exp_one_gt_d9; linarith
  have hx2 : (2 : ℝ) ≤ x := he2.le.trans hx
  have hxgt2 : (2 : ℝ) < x := he2.trans_le hx
  set g : ℝ → ℝ := invLogExt
  set dg : ℝ → ℝ := invLogExtDeriv
  set c : ℕ → ℝ := fun k ↦ if k.Prime then Real.log k / k else 0 with hcdef
  have hg_eq : ∀ t : ℝ, 2 ≤ t → g t = (Real.log t)⁻¹ := fun _ ht ↦ invLogExt_eq_inv_log ht
  have g_hasDeriv : ∀ y : ℝ, HasDerivAt g (dg y) y := hasDerivAt_invLogExt
  have hderiv_g : ∀ y, deriv g y = dg y := fun y ↦ (g_hasDeriv y).deriv
  have dg_cont : Continuous dg := continuous_invLogExtDeriv
  have hf' : MeasureTheory.IntegrableOn (deriv g) (Set.Icc 0 x) MeasureTheory.volume := by
    have hdgeq : deriv g = dg := funext hderiv_g
    rw [hdgeq]
    exact (dg_cont.continuousOn).integrableOn_compact isCompact_Icc
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) x, DifferentiableAt ℝ g t :=
    fun t _ ↦ (g_hasDeriv t).differentiableAt
  have hb : (0 : ℝ) ≤ x := by linarith
  have habel := sum_mul_eq_sub_integral_mul c hb hf hf'
  have recon : ∀ (m : ℕ) (v : ℕ → ℝ),
      ∑ k ∈ Finset.Icc 0 m, (if k.Prime then v k else 0) = ∑ p ∈ Nat.primesBelow (m + 1), v p := by
    intro m v
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    exact ⟨fun h ↦ ⟨by omega, h.2⟩, fun h ↦ ⟨⟨Nat.zero_le _, by omega⟩, h.2⟩⟩
  have hAdisc : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      ∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p :=
    fun t ↦ by rw [hcdef]; exact recon ⌊t⌋₊ fun k ↦ Real.log k / k
  have hLHS : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, g ↑k * c k =
      ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), (1 : ℝ) / p := by
    rw [← recon ⌊x⌋₊ (fun k ↦ (1 : ℝ) / k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcdef]; simp only
    by_cases hp : k.Prime
    · rw [if_pos hp, if_pos hp]
      have hk2 : 2 ≤ k := hp.two_le
      have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [hg_eq k hkr]
      have hlogk : Real.log k ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < (k : ℝ))).ne'
      field_simp
    · rw [if_neg hp, if_neg hp, mul_zero]
  have hgx : g x = (Real.log x)⁻¹ := hg_eq x hx2
  have hInt : (∫ (t : ℝ) in Set.Ioc 0 x, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = -
      ∫ t in Set.Ioc (2 : ℝ) x,
          (∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p) / (t * (Real.log t) ^ 2) := by
    have hrw : (∫ (t : ℝ) in Set.Ioc 0 x, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
        ∫ (t : ℝ) in Set.Ioc 0 x, dg t * (∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro t _; dsimp only; rw [hderiv_g, hAdisc t]
    rw [hrw]
    set A : ℝ → ℝ := fun t ↦ ∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p with hAdef
    have hA0 : ∀ t, t < 2 → A t = 0 := by
      intro t ht
      rw [hAdef]; simp only
      apply Finset.sum_eq_zero
      intro p hp
      rw [Nat.mem_primesBelow] at hp
      have hfloor : ⌊t⌋₊ ≤ 1 := by
        rcases lt_or_ge t 0 with h0 | h0
        · rw [Nat.floor_eq_zero.mpr (by linarith)]; omega
        · have := (Nat.floor_lt h0).mpr (by exact_mod_cast ht : t < ((2 : ℕ) : ℝ)); omega
      exact absurd hp.2.two_le (by omega)
    have hdg : ∀ t, 2 < t → dg t = -(t * (Real.log t) ^ 2)⁻¹ :=
      fun _ ht ↦ invLogExtDeriv_of_two_lt ht
    have hinter : Set.Ioc (0 : ℝ) x ∩ Set.Ioc (2 : ℝ) x = Set.Ioc (2 : ℝ) x := by
      rw [Set.inter_eq_right]; intro t ht; rw [Set.mem_Ioc] at ht ⊢; exact ⟨by linarith, ht.2⟩
    have step1 : (∫ t in Set.Ioc (0 : ℝ) x, dg t * A t) = ∫ t in Set.Ioc (0 : ℝ) x,
          (Set.Ioc (2 : ℝ) x).indicator (fun t ↦ -(A t / (t * (Real.log t) ^ 2))) t := by
      apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
      have hne : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ≠ 2 := by
        rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with t htne hmem
      rw [Set.mem_Ioc] at hmem
      rcases lt_trichotomy t 2 with hlt | heq | hgt
      · rw [hA0 t hlt, mul_zero, Set.indicator_of_notMem]
        rw [Set.mem_Ioc]; rintro ⟨h, _⟩; linarith
      · exact absurd heq htne
      · rw [Set.indicator_of_mem (by rw [Set.mem_Ioc]; exact ⟨hgt, hmem.2⟩), hdg t hgt]
        field_simp
    rw [step1, MeasureTheory.setIntegral_indicator measurableSet_Ioc, hinter,
      MeasureTheory.integral_neg]
  rw [hLHS] at habel
  rw [habel, hgx, hInt, hAdisc x]
  ring

/-- On `[2, x]` the function `t ↦ k / (t (log t)ⁿ)` is continuous: the denominator is a product
of continuous factors and is bounded away from `0`, since `t ≥ 2` gives `log t > 0`. -/
private lemma continuousOn_const_div_mul_log_pow (k : ℝ) (n : ℕ) {x : ℝ} (hx2 : (2 : ℝ) ≤ x) :
    ContinuousOn (fun t ↦ k / (t * (Real.log t) ^ n)) ([[2, x]]) := by
  rw [Set.uIcc_of_le hx2]
  apply ContinuousOn.div continuousOn_const
  · apply continuousOn_id.mul
    apply ContinuousOn.pow
    exact (Real.continuousOn_log.mono (by
      intro t ht; simp only [Set.mem_Icc] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]))
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have h1 : (0 : ℝ) < t := by linarith [ht.1]
    have h2 : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (mul_pos h1 (pow_pos h2 n)).ne'

/-- **Integral bound via the antiderivative `log log t`.** Using `A(t) ≤ log t + C₃`
(from `sum_log_div_prime_le`) and the antiderivatives `d/dt log log t = 1/(t log t)`
and `d/dt (-1/log t) = 1/(t (log t)²)`, the Abel integral of `A(t)/(t (log t)²)` over
`[2, x]` is bounded by `log log x` plus an absolute constant `C₄`, for `x ≥ e`:
  `∫_2^x A(t)/(t (log t)²) dt ≤ ∫_2^x (log t + C₃)/(t (log t)²) dt
     = (log log x - log log 2) + C₃ (1/log 2 - 1/log x)
     ≤ log log x + C₄`.
The two explicit integrals are evaluated by the Fundamental Theorem of Calculus; the
constant `C₄` is chosen existentially. -/
theorem abel_integral_bound (C₃ : ℝ)
    (hC₃ : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ Nat.primesBelow (⌊x⌋₊ + 1), Real.log p / p ≤ Real.log x + C₃) :
    ∃ C₄ : ℝ, ∀ x : ℝ, rexp 1 ≤ x → (∫ t in Set.Ioc (2 : ℝ) x,
          (∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p) / (t * (Real.log t) ^ 2)) ≤
        Real.log (Real.log x) + C₄ := by
  set A : ℝ → ℝ := fun t ↦ ∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p
  have hAmeas : Measurable A := by
    have : A = (fun n : ℕ ↦ ∑ p ∈ Nat.primesBelow (n + 1), Real.log p / p) ∘ (fun t : ℝ ↦ ⌊t⌋₊) :=
      rfl
    rw [this]
    exact (measurable_from_nat).comp Nat.measurable_floor
  refine ⟨(max C₃ 0) / Real.log 2 - Real.log (Real.log 2), ?_⟩
  intro x hx
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2e : (2 : ℝ) ≤ rexp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx2 : (2 : ℝ) ≤ x := le_trans h2e hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx1 : (1 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (by positivity) hx
  have hlogxpos : (0 : ℝ) < Real.log x := by linarith
  set g : ℝ → ℝ := fun t ↦ 1 / (t * Real.log t) + C₃ / (t * (Real.log t) ^ 2) with hg
  have huicc : [[(2 : ℝ), x]] = Set.Icc 2 x := Set.uIcc_of_le hx2
  have hcont1 : ContinuousOn (fun t ↦ 1 / (t * Real.log t)) ([[2, x]]) := by
    simpa only [pow_one] using continuousOn_const_div_mul_log_pow 1 1 hx2
  have hcont2 : ContinuousOn (fun t ↦ C₃ / (t * (Real.log t) ^ 2)) ([[2, x]]) :=
    continuousOn_const_div_mul_log_pow C₃ 2 hx2
  have hgcont : ContinuousOn g ([[2, x]]) := hcont1.add hcont2
  have hgint : IntervalIntegrable g MeasureTheory.volume 2 x := hgcont.intervalIntegrable
  set f : ℝ → ℝ := fun t ↦ A t / (t * (Real.log t) ^ 2) with hf
  have hfmeas : Measurable f :=
    hAmeas.div (measurable_id.mul ((Real.measurable_log.comp measurable_id).pow_const 2))
  have hbound : ∀ t ∈ Set.Icc (2 : ℝ) x, f t ≤ g t := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlt : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
    have hAle : A t ≤ Real.log t + C₃ := hC₃ t ht.1
    change A t / (t * (Real.log t) ^ 2) ≤ 1 / (t * Real.log t) + C₃ / (t * (Real.log t) ^ 2)
    have hden : (0 : ℝ) < t * (Real.log t) ^ 2 := by positivity
    have e1 : 1 / (t * Real.log t) = Real.log t / (t * (Real.log t) ^ 2) := by field_simp
    rw [e1, ← add_div, div_le_div_iff_of_pos_right hden]
    linarith
  have hfnonneg : ∀ t ∈ Set.Icc (2 : ℝ) x, 0 ≤ f t := by
    intro t ht
    simp only [Set.mem_Icc] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlt : (0 : ℝ) < Real.log t := Real.log_pos (by linarith [ht.1])
    have hAn : 0 ≤ A t := Finset.sum_nonneg fun p hp ↦ by
      have : (0 : ℝ) ≤ Real.log p :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
      positivity
    change 0 ≤ A t / (t * (Real.log t) ^ 2)
    positivity
  have hfint : IntervalIntegrable f MeasureTheory.volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx2]
    have hginton : MeasureTheory.IntegrableOn g (Set.Ioc 2 x) MeasureTheory.volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hx2]; exact hgint
    refine (hginton.mono' hfmeas.aestronglyMeasurable ?_)
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    rw [Set.mem_Ioc] at ht
    have htmem : t ∈ Set.Icc (2 : ℝ) x := Set.mem_Icc.mpr ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnonneg t htmem)]
    exact hbound t htmem
  rw [← intervalIntegral.integral_of_le hx2]
  calc ∫ t in (2 : ℝ)..x, f t
      ≤ ∫ t in (2 : ℝ)..x, g t := intervalIntegral.integral_mono_on hx2 hfint hgint hbound
    _ = (Real.log (Real.log x) - Real.log (Real.log 2)) +
          C₃ * ((Real.log 2)⁻¹ - (Real.log x)⁻¹) := by
        rw [hg]
        rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable]
        congr 1
        · have hderiv : ∀ t ∈ [[(2 : ℝ), x]],
              HasDerivAt (fun s ↦ Real.log (Real.log s)) (1 / (t * Real.log t)) t := by
            intro t ht
            rw [Set.uIcc_of_le hx2, Set.mem_Icc] at ht
            have htne : t ≠ 0 := by linarith [ht.1]
            have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
            refine (Real.hasDerivAt_log_log htne (by linarith [ht.1] : (1 : ℝ) < t).ne'
              (by linarith [ht.1] : (-1 : ℝ) < t).ne').congr_deriv ?_
            field_simp
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont1.intervalIntegrable]
        · have hderiv : ∀ t ∈ [[(2 : ℝ), x]],
              HasDerivAt (fun s ↦ -(Real.log s)⁻¹) (1 / (t * (Real.log t) ^ 2)) t := by
            intro t ht
            rw [Set.uIcc_of_le hx2, Set.mem_Icc] at ht
            have htne : t ≠ 0 := by linarith [ht.1]
            have hlt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos (by linarith [ht.1]))
            have h2 := Real.hasDerivAt_inv_log htne (by linarith [ht.1] : t ≠ 1)
              (by linarith [ht.1] : t ≠ -1)
            refine h2.neg.congr_deriv ?_
            rw [neg_div, neg_neg]
            field_simp [htne, pow_ne_zero 2 hlt]
          have hcont2' : ContinuousOn (fun t ↦ 1 / (t * (Real.log t) ^ 2)) ([[2, x]]) :=
            continuousOn_const_div_mul_log_pow 1 2 hx2
          have key : ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2) =
              (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              hcont2'.intervalIntegrable]; ring
          rw [show (fun t ↦ C₃ / (t * (Real.log t) ^ 2)) =
            (fun t ↦ C₃ * (1 / (t * (Real.log t) ^ 2))) from by funext t; ring]
          rw [intervalIntegral.integral_const_mul, key]
    _ ≤ Real.log (Real.log x) + (max C₃ 0 / Real.log 2 - Real.log (Real.log 2)) := by
        have hxinv : (0 : ℝ) < (Real.log x)⁻¹ := by positivity
        have hdiff : (Real.log 2)⁻¹ - (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := by linarith
        have hdiffpos : (0 : ℝ) ≤ (Real.log 2)⁻¹ - (Real.log x)⁻¹ := by
          have hle : (Real.log x)⁻¹ ≤ (Real.log 2)⁻¹ := by
            have hlog2x : Real.log 2 ≤ Real.log x := by
              apply Real.log_le_log (by norm_num)
              exact le_trans h2e hx
            gcongr
          linarith
        have hCmax : C₃ ≤ max C₃ 0 := le_max_left _ _
        have hmaxnn : (0 : ℝ) ≤ max C₃ 0 := le_max_right _ _
        have hterm : C₃ * ((Real.log 2)⁻¹ - (Real.log x)⁻¹) ≤ max C₃ 0 / Real.log 2 := by
          rcases lt_or_ge C₃ 0 with hC | hC
          · have hle0 : C₃ * ((Real.log 2)⁻¹ - (Real.log x)⁻¹) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (le_of_lt hC) hdiffpos
            have hge0 : (0 : ℝ) ≤ max C₃ 0 / Real.log 2 := by positivity
            linarith
          · have h1' : C₃ * ((Real.log 2)⁻¹ - (Real.log x)⁻¹) ≤ C₃ * (Real.log 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hdiff hC
            have h2' : C₃ * (Real.log 2)⁻¹ ≤ max C₃ 0 * (Real.log 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hCmax (le_of_lt (by positivity))
            rw [div_eq_mul_inv]; linarith
        linarith

/-- **Endpoint reconciliation for `2 ≤ z ≤ e`.** On `[2, e]` we have `⌊z⌋₊ = 2` (since
`e < 3`), so `Nat.primesBelow (⌊z⌋₊ + 1) = {2}` and the sum is exactly `1/2`. As
`log log z` is increasing and minimized at `z = 2` on this range, the bound
`∑_{p ≤ z} 1/p ≤ log log z + B₀` holds with the absolute constant
`B₀ = 1/2 - log log 2` (note `log log 2 < 0`). -/
theorem sum_inv_prime_le_endpoint : ∃ B₀ : ℝ, ∀ z : ℝ, 2 ≤ z → z ≤ rexp 1 →
      ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / p ≤ Real.log (Real.log z) + B₀ := by
  refine ⟨1 / 2 - Real.log (Real.log 2), ?_⟩
  intro z hz2 hze
  have hz3 : z < 3 := by have := Real.exp_one_lt_d9; linarith
  have hfloor : ⌊z⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast hz2, by push_cast; linarith⟩
  rw [hfloor]
  have hprimes : Nat.primesBelow 3 = {2} := by decide
  rw [hprimes, Finset.sum_singleton]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogle : Real.log 2 ≤ Real.log z := Real.log_le_log (by norm_num) hz2
  have hloglog : Real.log (Real.log 2) ≤ Real.log (Real.log z) := Real.log_le_log hlog2pos hlogle
  norm_num
  linarith

/-- **Mertens' second theorem (upper bound).** `∑_{p ≤ z} 1/p ≤ log log z + B₁` for an
absolute constant `B₁`, valid for all `z ≥ 2`; the coefficient on `log log z` is exactly
`1`. For `z ≥ e` this combines the Abel identity (`abel_sum_inv_prime`) with the integral
bound (`abel_integral_bound`); the endpoint range `[2, e]` is handled by
`sum_inv_prime_le_endpoint`. -/
theorem sum_inv_prime_le : ∃ B₁ : ℝ, ∀ z : ℝ, 2 ≤ z →
      ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / p ≤ Real.log (Real.log z) + B₁ := by
  obtain ⟨C₃, hC₃⟩ := sum_log_div_prime_le
  obtain ⟨B₀, hB₀⟩ := sum_inv_prime_le_endpoint
  obtain ⟨C₄, hintb⟩ := abel_integral_bound C₃ hC₃
  refine ⟨max (1 + max C₃ 0 + C₄) B₀, ?_⟩
  intro z hz
  rcases le_or_gt (rexp 1) z with hze | hze
  · have hlogz : (1 : ℝ) ≤ Real.log z := by
      have : Real.log (rexp 1) ≤ Real.log z := Real.log_le_log (Real.exp_pos 1) hze
      rwa [Real.log_exp] at this
    have hAle : (∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Real.log p / p) ≤ Real.log z + C₃ :=
      hC₃ z (by linarith [Real.add_one_le_exp (1 : ℝ)] )
    have hAnn : 0 ≤ (∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Real.log p / p) :=
      Finset.sum_nonneg fun p hp ↦ by
        have : (0 : ℝ) ≤ Real.log p :=
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
        positivity
    have hterm1 : (∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Real.log p / p) / Real.log z ≤
        1 + max C₃ 0 := by
      rw [div_le_iff₀ (by linarith)]
      have hmax : C₃ ≤ max C₃ 0 := le_max_left _ _
      have hmax0 : (0 : ℝ) ≤ max C₃ 0 := le_max_right _ _
      nlinarith [hAle, hAnn, hlogz, hmax, hmax0]
    have hident := abel_sum_inv_prime z hze
    have hintbz := hintb z hze
    rw [hident]
    calc (∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Real.log p / p) / Real.log z +
            (∫ t in Set.Ioc (2 : ℝ) z,
                  (∑ p ∈ Nat.primesBelow (⌊t⌋₊ + 1), Real.log p / p) / (t * (Real.log t) ^ 2)) ≤
          (1 + max C₃ 0) + (Real.log (Real.log z) + C₄) := add_le_add hterm1 hintbz
      _ ≤ Real.log (Real.log z) + (1 + max C₃ 0 + C₄) := by linarith
      _ ≤ Real.log (Real.log z) + max (1 + max C₃ 0 + C₄) B₀ := by
            have := le_max_left (1 + max C₃ 0 + C₄) B₀; linarith
  · have := hB₀ z hz (le_of_lt hze)
    calc ∑ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 : ℝ) / p ≤ Real.log (Real.log z) + B₀ := this
      _ ≤ Real.log (Real.log z) + max (1 + max C₃ 0 + C₄) B₀ := by
          have := le_max_right (1 + max C₃ 0 + C₄) B₀; linarith


#print axioms sum_inv_prime_le
#print axioms PrimeGaps.abs_sum_vonMangoldt_div_sub_log
end AmicableMertens

end


/- ZetaBounds -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableZeta
open ArithmeticFunction
open Filter
open scoped Topology


theorem logSummand_nonneg (s : ℝ) (n : ℕ) :
    0 ≤ vonMangoldt n / ((n : ℝ) ^ s * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact div_nonneg vonMangoldt_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.log_nonneg hn1))

theorem logSummand_le (s : ℝ) (n : ℕ) :
    vonMangoldt n / ((n : ℝ) ^ s * Real.log n) ≤ 1 / (n : ℝ) ^ s := by
  by_cases hn0 : n = 0
  · simp [hn0]; positivity
  by_cases hn1 : n = 1
  · simp [hn1]
  have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnp : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) _
  have hlog : 0 < Real.log n := Real.log_pos hn
  rw [div_le_div_iff₀ (mul_pos hnp hlog) hnp]
  nlinarith [mul_le_mul_of_nonneg_right (vonMangoldt_le_log (n := n)) hnp.le]

theorem logSummand_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => vonMangoldt n / ((n : ℝ) ^ s * Real.log n)) :=
  Summable.of_nonneg_of_le (logSummand_nonneg s) (logSummand_le s)
    (Real.summable_one_div_nat_rpow.mpr hs)

theorem primeSum_le_log_zeta {s : ℝ} (hs : 1 < s) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, 1 / (p : ℝ) ^ s ≤ Real.log (riemannZeta (s : ℂ)).re := by
  rw [log_riemannZeta_eq hs]
  have heq : ∑ p ∈ P, 1 / (p : ℝ) ^ s =
      ∑ p ∈ P, vonMangoldt p / ((p : ℝ) ^ s * Real.log p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (hP p hp)]
    have hl : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (hP p hp).one_lt)).ne'
    field_simp
  rw [heq]
  exact (logSummand_summable hs).sum_le_tsum P (fun n _ => logSummand_nonneg s n)

theorem realZeta_eq {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ s := by
  have hcomplex : riemannZeta (s : ℂ) =
      ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hs), Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [hcomplex]
  simp

/-- The standard estimate log zeta(1+delta) <= log(1/delta)+O(1),
with the O(1) replaced by the explicit constant log 2 sufficiently near zero. -/
theorem log_zeta_near_one :
    ∀ᶠ delta : ℝ in 𝓝[>] 0,
      Real.log (riemannZeta ((1 + delta : ℝ) : ℂ)).re ≤
        Real.log (1 / delta) + Real.log 2 := by
  have hshift : Tendsto (fun delta : ℝ => 1 + delta) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun delta : ℝ => (1 : ℝ) + delta) := by fun_prop
      have ht0 : Tendsto (fun delta : ℝ => (1 : ℝ) + delta) (𝓝 0) (𝓝 1) := by
        convert hc.continuousAt.tendsto (x := 0) using 1 <;> norm_num
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with delta hd
      simpa using hd
  have ht := tendsto_sub_mul_tsum_nat_rpow.comp hshift
  have hb : ∀ᶠ delta : ℝ in 𝓝[>] 0,
      delta * (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + delta)) < 2 := by
    simpa using ht.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hb, self_mem_nhdsWithin] with delta hbd hd
  have hdpos : 0 < delta := hd
  have hs : 1 < 1 + delta := by linarith
  rw [realZeta_eq hs]
  have hzpos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (1 + delta) := by
    rw [← realZeta_eq hs]
    exact riemannZeta_re_pos_of_one_lt hs
  have hzle : (∑' n : ℕ, 1 / (n : ℝ) ^ (1 + delta)) ≤ 2 / delta := by
    apply (le_div_iff₀ hdpos).mpr
    nlinarith
  calc
    _ ≤ Real.log (2 / delta) := Real.log_le_log hzpos hzle
    _ = Real.log (1 / delta) + Real.log 2 := by
      rw [Real.log_div (by norm_num) hdpos.ne', Real.log_div (by norm_num) hdpos.ne']
      simp
      ring

#print axioms logSummand_nonneg
#print axioms logSummand_le
#print axioms logSummand_summable
#print axioms primeSum_le_log_zeta
#print axioms realZeta_eq
#print axioms log_zeta_near_one
end AmicableZeta

end


/- AnalyticInputs -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableAnalytic
open scoped BigOperators Topology
open Filter

/-- Mertens' upper bound for an arbitrary finite set of primes below y,
with an absolute constant independent of that set. -/
theorem finiteMertens : ∃ C : ℝ, ∀ (y : ℝ) (P : Finset ℕ),
    2 ≤ y → (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ y) →
      ∑ p ∈ P, (1 : ℝ) / p ≤ Real.log (Real.log y) + C := by
  obtain ⟨C, hC⟩ := AmicableMertens.sum_inv_prime_le
  refine ⟨C, ?_⟩
  intro y P hy hP
  apply le_trans _ (hC y hy)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    apply Nat.mem_primesBelow.mpr
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor (hP p hp).2), (hP p hp).1⟩
  · intro p _ _
    positivity

/-- The second prime sum in the manuscript, uniformly over its finite prime set. -/
theorem finitePrimePowersNearOne : ∀ᶠ delta : ℝ in 𝓝[>] 0,
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) →
      ∑ p ∈ P, 1 / (p : ℝ) ^ (1 + delta) ≤
        Real.log (1 / delta) + Real.log 2 := by
  filter_upwards [AmicableZeta.log_zeta_near_one, self_mem_nhdsWithin] with delta hd hdpos
  intro P hP
  exact (AmicableZeta.primeSum_le_log_zeta (by simpa using hdpos) P hP).trans hd

#print axioms finiteMertens
#print axioms finitePrimePowersNearOne
end AmicableAnalytic

end


/- OmegaMoment -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableOmega
open scoped BigOperators

theorem subsetDivisorCount (F P : Finset ℕ) (N : ℕ)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N) (hP : ∀ p ∈ P, p.Prime) :
    (((F.filter (fun n => P ⊆ n.primeFactors)).card) : ℝ) ≤
      (N : ℝ) / ∏ p ∈ P, (p : ℝ) := by
  classical
  let d := ∏ p ∈ P, p
  have hdpos : 0 < d := Finset.prod_pos (fun p hp => (hP p hp).pos)
  have hsub : F.filter (fun n => P ⊆ n.primeFactors) ⊆
      (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    intro n hn
    obtain ⟨hnF, hPn⟩ := Finset.mem_filter.mp hn
    have hdvd : d ∣ n := (Finset.prod_dvd_prod_of_subset P n.primeFactors (fun p : ℕ => p) hPn).trans
      (Nat.prod_primeFactors_dvd n)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hF n hnF).2; omega),
      (hF n hnF).1.ne', hdvd⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_multiples'] at hcard
  have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ (show (0 : ℝ) < d by exact_mod_cast hdpos)).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  simpa only [d, Nat.cast_prod] using (Nat.cast_le.mpr hcard).trans hdiv

theorem omegaExpansion (P : Finset ℕ) (n : ℕ) (z : ℝ)
    (hnP : n.primeFactors ⊆ P) :
    z ^ n.primeFactors.card =
      ∑ T ∈ P.powerset, if T ⊆ n.primeFactors then (z - 1) ^ T.card else 0 := by
  classical
  have heq : z ^ n.primeFactors.card = ∑ T ∈ n.primeFactors.powerset, (z - 1) ^ T.card := by
    have hh := Finset.prod_one_add (R := ℝ) (f := fun _ : ℕ => z - 1) n.primeFactors
    simpa using hh
  rw [heq, ← Finset.sum_filter]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => ⟨h.trans hnP, h⟩, fun h => h.2⟩

theorem omegaMoment (F P : Finset ℕ) (N : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N)
    (hP : ∀ p ∈ P, p.Prime) (hcover : ∀ n ∈ F, n.primeFactors ⊆ P) :
    ∑ n ∈ F, z ^ n.primeFactors.card ≤
      (N : ℝ) * Real.exp ((z - 1) * ∑ p ∈ P, (1 : ℝ) / p) := by
  classical
  have heq : ∑ n ∈ F, z ^ n.primeFactors.card =
      ∑ T ∈ P.powerset, ((F.filter (fun n => T ⊆ n.primeFactors)).card : ℝ) * (z - 1) ^ T.card := by
    calc
      _ = ∑ n ∈ F, ∑ T ∈ P.powerset, if T ⊆ n.primeFactors then (z - 1) ^ T.card else 0 :=
        Finset.sum_congr rfl (fun n hn => omegaExpansion P n z (hcover n hn))
      _ = ∑ T ∈ P.powerset, ∑ n ∈ F, if T ⊆ n.primeFactors then (z - 1) ^ T.card else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [← Finset.sum_filter]
        simp
  rw [heq]
  calc
    _ ≤ ∑ T ∈ P.powerset, ((N : ℝ) / ∏ p ∈ T, (p : ℝ)) * (z - 1) ^ T.card := by
      apply Finset.sum_le_sum
      intro T hT
      exact mul_le_mul_of_nonneg_right (subsetDivisorCount F T N hF
        (fun p hp => hP p (Finset.mem_powerset.mp hT hp))) (pow_nonneg (by linarith) _)
    _ = (N : ℝ) * ∏ p ∈ P, (1 + (z - 1) / p) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.prod_div_distrib]
      simp only [Finset.prod_const]
      ring
    _ ≤ _ := by
      have hh := AmicableRankin.finiteEulerExpBound P (fun p : ℕ => (z - 1) / p)
        (fun p => div_nonneg (by linarith) (Nat.cast_nonneg p))
      have hsum : ∑ p ∈ P, (z - 1) / (p : ℝ) = (z - 1) * ∑ p ∈ P, (1 : ℝ) / p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        ring
      rw [hsum] at hh
      exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg N)

#print axioms subsetDivisorCount
#print axioms omegaExpansion
#print axioms omegaMoment
end AmicableOmega

namespace AmicableOmega
open scoped BigOperators

theorem omegaTailFinite (F P : Finset ℕ) (N : ℕ) (z t M : ℝ) (hz : 1 < z)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N ∧ t ≤ (n.primeFactors.card : ℝ))
    (hP : ∀ p ∈ P, p.Prime) (hcover : ∀ n ∈ F, n.primeFactors ⊆ P)
    (hM : ∑ p ∈ P, (1 : ℝ) / p ≤ M) :
    (F.card : ℝ) ≤ (N : ℝ) * Real.exp ((z - 1) * M - t * Real.log z) := by
  have hmoment := omegaMoment F P N z hz.le (fun n hn => ⟨(hF n hn).1, (hF n hn).2.1⟩) hP hcover
  have hpow : (F.card : ℝ) * Real.exp (t * Real.log z) ≤ ∑ n ∈ F, z ^ n.primeFactors.card := by
    calc
      _ = ∑ _ ∈ F, Real.exp (t * Real.log z) := by simp
      _ ≤ _ := Finset.sum_le_sum (by
        intro n hn
        rw [← Real.exp_log (pow_pos (by linarith : 0 < z) _), Real.log_pow]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hF n hn).2.2 (Real.log_pos hz).le))
  have hupper : (F.card : ℝ) * Real.exp (t * Real.log z) ≤ (N : ℝ) * Real.exp ((z - 1) * M) :=
    hpow.trans (hmoment.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM (by linarith))) (Nat.cast_nonneg N)))
  have hh := (le_div_iff₀ (Real.exp_pos (t * Real.log z))).mpr hupper
  simpa only [Real.exp_sub, mul_div_assoc] using hh

#print axioms omegaTailFinite
end AmicableOmega

end


/- RankinParameters -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableParameters
open Filter
open scoped Topology

/-! The variable t is log_2 x. Keeping it separate makes the exact error terms
visible; no unspecified o(1) is introduced as an assumption. -/
noncomputable def paramA (t : ℝ) : ℝ := t / (Real.log t) ^ 2
noncomputable def eta (t : ℝ) : ℝ := Real.log (paramA t) / t
noncomputable def delta (t : ℝ) : ℝ := 1 / t

theorem paramA_pos {t : ℝ} (ht : 1 < t) : 0 < paramA t := by
  exact div_pos (by linarith) (sq_pos_of_pos (Real.log_pos ht))

theorem paramA_tendsto : Tendsto paramA atTop atTop := by
  have hz : Tendsto (fun t : ℝ => (Real.log t) ^ 2 / t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (s := 1) 2 (by norm_num)).tendsto_div_nhds_zero
  have hz' : Tendsto (fun t : ℝ => (Real.log t) ^ 2 / t) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hz, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_pos (sq_pos_of_pos (Real.log_pos ht)) (by linarith)
  change Tendsto (fun t : ℝ => t / (Real.log t) ^ 2) atTop atTop
  apply hz'.inv_tendsto_nhdsGT_zero.congr
  intro t
  change ((Real.log t) ^ 2 / t)⁻¹ = t / (Real.log t) ^ 2
  rw [inv_div]

theorem delta_tendsto : Tendsto delta atTop (𝓝[>] 0) := by
  change Tendsto (fun t : ℝ => 1 / t) atTop (𝓝[>] 0)
  simpa only [one_div] using (tendsto_inv_atTop_nhdsGT_zero :
    Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[>] 0))

theorem eta_identity {t : ℝ} (ht : 1 < t) :
    eta t = (Real.log t - 2 * Real.log (Real.log t)) / t := by
  unfold eta paramA
  rw [Real.log_div (by linarith) (pow_ne_zero _ (Real.log_pos ht).ne'), Real.log_pow]
  norm_num

theorem eta_tendsto : Tendsto eta atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hll : Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) :=
    hl.comp Real.tendsto_log_atTop
  have hprod := hll.mul hl
  have hprod0 : Tendsto (fun t : ℝ => (Real.log (Real.log t) / Real.log t) *
      (Real.log t / t)) atTop (𝓝 0) := by simpa using hprod
  have hll' : Tendsto (fun t : ℝ => Real.log (Real.log t) / t) atTop (𝓝 0) := by
    apply hprod0.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    field_simp
  have hout := hl.sub (hll'.const_mul 2)
  have hout0 : Tendsto (fun t : ℝ => Real.log t / t - 2 * (Real.log (Real.log t) / t))
      atTop (𝓝 0) := by simpa using hout
  apply hout0.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  rw [eta_identity ht]
  ring

theorem eta_eventually_admissible : ∀ᶠ t : ℝ in atTop, 0 < eta t ∧ eta t ≤ 1 / 4 := by
  filter_upwards [paramA_tendsto.eventually_gt_atTop 1,
    eta_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_gt_atTop (1 : ℝ)] with t hA he ht
  exact ⟨div_pos (Real.log_pos hA) (by linarith), he.le⟩

theorem exp_rpow_eta {t : ℝ} (ht : 1 < t) :
    (Real.exp t) ^ eta t = paramA t := by
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
  unfold eta
  rw [mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  exact Real.exp_log (paramA_pos ht)

theorem momentExponentRatio (C K : ℝ) :
    Tendsto (fun t : ℝ => (paramA t * (2 * Real.log t + C) + K) / t)
      atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have ht : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun t : ℝ => 2 * (Real.log t)⁻¹ +
      C * ((Real.log t)⁻¹) ^ 2 + K * t⁻¹) atTop (𝓝 0) := by
    simpa using ((hl.const_mul 2).add ((hl.pow 2).const_mul C)).add (ht.const_mul K)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have ht0 : t ≠ 0 := by linarith
  have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  unfold paramA
  field_simp

theorem momentExponent_eventually (C K : ℝ) :
    ∀ᶠ t : ℝ in atTop, paramA t * (2 * Real.log t + C) + K ≤ t / 2 := by
  filter_upwards [(momentExponentRatio C K).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop (0 : ℝ)]
    with t h ht
  have hh := (div_lt_iff₀ ht).mp h
  linarith

noncomputable def scale (t : ℝ) : ℝ := Real.exp t * Real.log t / t

noncomputable def error (k t : ℝ) : ℝ :=
  2 * k * (Real.log (Real.log t) / Real.log t) +
    (1 + t * Real.exp (-t)) / Real.log t +
    3 * (t * Real.exp (-(1 / 2 : ℝ) * t)) / Real.log t

theorem error_tendsto (k : ℝ) : Tendsto (error k) atTop (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hll : Tendsto (fun t : ℝ => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hexp1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)
  have hexp2 : Tendsto (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2) (by norm_num)
  have hlim := ((hll.const_mul (2 * k)).add
    (((tendsto_const_nhds (x := (1 : ℝ))).add hexp1).mul hl)).add ((hexp2.const_mul 3).mul hl)
  change Tendsto (fun t : ℝ => error k t) atTop (𝓝 0)
  simpa [error, div_eq_mul_inv] using hlim

theorem exponentIdentity {t : ℝ} (ht : 1 < t) (k : ℝ) :
    (Real.exp t + t) / t - k * Real.exp t * eta t + 3 * Real.exp (t / 2) =
      (-k + error k t) * scale t := by
  have ht0 : t ≠ 0 := by linarith
  have hl0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have he1 : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have he2 : Real.exp (-(1 / 2 : ℝ) * t) * Real.exp t = Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [eta_identity ht]
  unfold error scale
  field_simp
  have he2' : Real.exp (-(t / 2)) * Real.exp t = Real.exp (t / 2) := by
    convert he2 using 1 <;> congr 2 <;> ring
  linear_combination -t * he1 - 3 * t * he2'

#print axioms exponentIdentity
#print axioms momentExponentRatio
#print axioms momentExponent_eventually
#print axioms error_tendsto

#print axioms paramA_pos
#print axioms paramA_tendsto
#print axioms delta_tendsto
#print axioms eta_identity
#print axioms eta_tendsto
#print axioms eta_eventually_admissible
#print axioms exp_rpow_eta
end AmicableParameters


end


/- OmegaTail -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableOmega
open Filter
open scoped Topology BigOperators

noncomputable def tailRate (c C u : ℝ) : ℝ :=
    -c * (1 - 2 * Real.log (Real.log u) / Real.log u) +
      1 / Real.log u + C / (Real.log u) ^ 2

theorem tailRate_tendsto (c C : ℝ) : Tendsto (tailRate c C) atTop (𝓝 (-c)) := by
  have hinv : Tendsto (fun u : ℝ => (Real.log u)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hll : Tendsto (fun u : ℝ => Real.log (Real.log u) / Real.log u) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hll.const_mul 2)).const_mul (-c)).add hinv
  have hh' := hh.add ((hinv.pow 2).const_mul C)
  change Tendsto (fun u => tailRate c C u) atTop (𝓝 (-c))
  simpa [tailRate, div_eq_mul_inv, inv_pow, mul_assoc] using hh'

theorem tailExponent (c C u : ℝ) (hu : 1 < u) :
    -(c * u / Real.log u) * Real.log (AmicableParameters.paramA u) +
      AmicableParameters.paramA u * (Real.log u + C) = tailRate c C u * u := by
  have hu0 : u ≠ 0 := by linarith
  have hl0 : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  unfold AmicableParameters.paramA tailRate
  rw [Real.log_div hu0 (pow_ne_zero _ hl0), Real.log_pow]
  push_cast
  field_simp
  ring

/-- A uniform form strong enough for Pollack's interval of divisors.
The cutoff for omega is set by A, while the counted integers may lie below any N<=A. -/
theorem omegaTailUniform {c : ℝ} (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, ∀ (N : ℕ) (F : Finset ℕ), (N : ℝ) ≤ A →
      (∀ n ∈ F, 0 < n ∧ n ≤ N ∧ c * Real.log A / Real.log (Real.log A) ≤ (n.primeFactors.card : ℝ)) →
      (F.card : ℝ) ≤ (N : ℝ) * A ^ (-c / 2) := by
  classical
  obtain ⟨C, hC⟩ := AmicableAnalytic.finiteMertens
  have hrate : ∀ᶠ u : ℝ in atTop, tailRate c C u ≤ -c / 2 := by
    filter_upwards [(tailRate_tendsto c C).eventually (gt_mem_nhds (by linarith : -c < -c / 2))]
      with u hu
    exact hu.le
  have hlogC : ∀ᶠ u : ℝ in atTop, 0 ≤ Real.log u + C := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (-C))] with u hu
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually hrate,
    Real.tendsto_log_atTop.eventually hlogC,
    (AmicableParameters.paramA_tendsto.comp Real.tendsto_log_atTop).eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with A hr hM hz hu hA
  intro N F hNA hF
  let P := Nat.primesBelow (N + 1)
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesBelow.mp hp).2
  have hcover : ∀ n ∈ F, n.primeFactors ⊆ P := by
    intro n hn p hp
    apply Nat.mem_primesBelow.mpr
    exact ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (hF n hn).1 (Nat.dvd_of_mem_primeFactors hp)).trans
      (hF n hn).2.1), Nat.prime_of_mem_primeFactors hp⟩
  have hprimeBound := hC A P hA (by
    intro p hp
    exact ⟨hpP p hp, (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hp).1)).trans hNA⟩)
  have hh := omegaTailFinite F P N (AmicableParameters.paramA (Real.log A))
    (c * Real.log A / Real.log (Real.log A)) (Real.log (Real.log A) + C) hz hF hpP hcover hprimeBound
  have hexp : (AmicableParameters.paramA (Real.log A) - 1) * (Real.log (Real.log A) + C) -
      (c * Real.log A / Real.log (Real.log A)) * Real.log (AmicableParameters.paramA (Real.log A)) ≤
      (-c / 2) * Real.log A := by
    have hid := tailExponent c C (Real.log A) hu
    have hmul := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ Real.log A)
    nlinarith
  refine hh.trans ?_
  rw [Real.rpow_def_of_pos (by linarith : 0 < A)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hexp])) (Nat.cast_nonneg N)

#print axioms tailRate_tendsto
#print axioms tailExponent
#print axioms omegaTailUniform
end AmicableOmega

end


/- PartialSummation -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePartialSummation
open scoped BigOperators

theorem reciprocalFromCount (F : Finset ℕ) (N : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N)
    (hcount : ∀ T : ℕ, 1 ≤ T → (((F.filter (· ≤ T)).card) : ℝ) ≤ E * T) :
    ∑ n ∈ F, (1 : ℝ) / n ≤ 2 * E * (⌊Real.log N / Real.log 2⌋₊ + 1 : ℕ) := by
  classical
  let K := ⌊Real.log N / Real.log 2⌋₊
  have hcover : ∀ n ∈ F, ∃ k : ℕ, k ≤ K ∧ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
    intro n hn
    obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near (x := (n : ℝ))
      (by exact_mod_cast (hF n hn).1) (by norm_num : (1 : ℝ) < 2)
    refine ⟨k, ?_, by exact_mod_cast hklo, by exact_mod_cast hkhi⟩
    have hh := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k)
      (hklo.trans (show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast (hF n hn).2))
    rw [Real.log_pow] at hh
    exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hh)
  choose! idx hidx using hcover
  have hsplit := Finset.sum_fiberwise_of_maps_to
    (fun n hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (hidx n hn).1)) (fun n : ℕ => (1 : ℝ) / n)
  rw [← hsplit]
  calc
    _ ≤ ∑ k ∈ Finset.range (K + 1), 2 * E := by
      apply Finset.sum_le_sum
      intro k hk
      let B := F.filter (fun n => idx n = k)
      have hsub : B ⊆ F.filter (· ≤ 2 ^ (k + 1)) := by
        intro n hn
        obtain ⟨hnF, hnidx⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hnF, (hnidx ▸ (hidx n hnF).2.2).le⟩
      have hcard := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount (2 ^ (k + 1)) (by exact Nat.one_le_pow _ _ (by omega)))
      calc
        _ ≤ ∑ _ ∈ B, (1 : ℝ) / 2 ^ k := Finset.sum_le_sum (by
          intro n hn
          obtain ⟨hnF, hnidx⟩ := Finset.mem_filter.mp hn
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (hnidx ▸ (hidx n hnF).2.1)))
        _ = (B.card : ℝ) / 2 ^ k := by simp [div_eq_mul_inv]
        _ ≤ (E * (2 ^ (k + 1) : ℕ)) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right hcard (by positivity)
        _ = 2 * E := by push_cast; rw [pow_succ]; field_simp
    _ = _ := by simp; ring

#print axioms reciprocalFromCount
end AmicablePartialSummation

end


/- AsymptoticAbsorption -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableAbsorption
open Filter
open scoped Topology

theorem constantLogAbsorb (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, C * (1 + Real.log x) ≤ x ^ r := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => (x ^ r)⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hr).inv_tendsto_atTop
  have hlim : Tendsto (fun x : ℝ => C * (1 + Real.log x) / x ^ r) atTop (𝓝 0) := by
    have hh := (hinv.add hlog).const_mul C
    simpa [div_eq_mul_inv, add_mul, mul_add, mul_assoc] using hh
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 r)).mp hx
  simpa using hh.le

theorem dyadicCountAbsorb {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, 2 * (⌊Real.log ⌊x⌋₊ / Real.log 2⌋₊ + 1 : ℕ) ≤ x ^ r := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [constantLogAbsorb (2 * (1 + 1 / Real.log 2)) hr,
    eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hfloor1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mpr (by norm_num; linarith)
  have hfloorR : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfloor1
  have hlf0 : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg hfloorR
  have hlf : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith : 0 ≤ x))
  have hK := Nat.floor_le (div_nonneg hlf0 hlog2.le)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hratio := (div_le_div_of_nonneg_right hlf hlog2.le)
  have hrec : 0 < 1 / Real.log 2 := one_div_pos.mpr hlog2
  have hbound : (⌊Real.log ⌊x⌋₊ / Real.log 2⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := hK.trans hratio
  have heq : Real.log x / Real.log 2 = Real.log x * (1 / Real.log 2) := by ring
  rw [heq] at hbound
  push_cast
  nlinarith

#print axioms constantLogAbsorb
#print axioms dyadicCountAbsorb
end AmicableAbsorption

namespace AmicableAbsorption
open Filter
open scoped Topology

theorem constantLogPowerAbsorb (C r : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, C * (1 + (Real.log x) ^ r) ≤ x ^ s := by
  have hlog : Tendsto (fun x : ℝ => (Real.log x) ^ r / x ^ s) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => (x ^ s)⁻¹) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hs).inv_tendsto_atTop
  have hlim : Tendsto (fun x : ℝ => C * (1 + (Real.log x) ^ r) / x ^ s) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, add_mul, mul_add, mul_assoc] using (hinv.add hlog).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hx0 s)).mp hx
  simpa using hh.le

#print axioms constantLogPowerAbsorb
end AmicableAbsorption

end


/- ManyPrimeDivisors -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableGcdCounting
open AmicableManuscript Filter
open scoped Topology BigOperators

theorem divisorMultipleFamilyCount (F D : Finset ℕ) (N : ℕ)
    (hD : ∀ d ∈ D, 0 < d)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N ∧ ∃ d ∈ D, d ∣ n) :
    (F.card : ℝ) ≤ (N : ℝ) * ∑ d ∈ D, (1 : ℝ) / d := by
  classical
  choose! d hd hddiv using fun n hn => (hF n hn).2.2
  have hsplit := Finset.sum_fiberwise_of_maps_to hd (fun _ : ℕ => (1 : ℝ))
  calc
    (F.card : ℝ) = ∑ a ∈ D, ((F.filter (fun n => d n = a)).card : ℝ) := by simpa using hsplit.symm
    _ ≤ ∑ a ∈ D, (N : ℝ) / a := by
      apply Finset.sum_le_sum
      intro a ha
      apply AmicableSigmaCounting.multiplesCard _ N a (hD a ha)
      intro n hn
      obtain ⟨hnF, hda⟩ := Finset.mem_filter.mp hn
      exact ⟨(hF n hnF).1, (hF n hnF).2.1, hda ▸ hddiv n hnF⟩
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

theorem manyPrimeDivisorCount {c : ℝ} (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, ∀ (N : ℕ) (F : Finset ℕ),
      (∀ n ∈ F, 0 < n ∧ n ≤ N ∧ ∃ d : ℕ, d ∣ n ∧ 0 < d ∧ (d : ℝ) ≤ A ∧
        c * Real.log A / Real.log (Real.log A) ≤ (d.primeFactors.card : ℝ)) →
      (F.card : ℝ) ≤ (N : ℝ) * A ^ (-c / 3) := by
  classical
  filter_upwards [AmicableOmega.omegaTailUniform hc,
    AmicableAbsorption.dyadicCountAbsorb (by linarith : 0 < c / 6),
    eventually_ge_atTop (2 : ℝ)] with A htail habs hA
  intro N F hF
  choose! d hddiv hdpos hdA hdomega using fun n hn => (hF n hn).2.2
  let D := F.image d
  have hD : ∀ a ∈ D, 0 < a ∧ (a : ℝ) ≤ A ∧
      c * Real.log A / Real.log (Real.log A) ≤ (a.primeFactors.card : ℝ) := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨hdpos n hn, hdA n hn, hdomega n hn⟩
  have hpre : ∀ T : ℕ, 1 ≤ T → ((D.filter (· ≤ T)).card : ℝ) ≤ A ^ (-c / 2) * T := by
    intro T hT
    by_cases hTA : (T : ℝ) ≤ A
    · have hh := htail T (D.filter (· ≤ T)) hTA (by
        intro a ha
        obtain ⟨haD, haT⟩ := Finset.mem_filter.mp ha
        exact ⟨(hD a haD).1, haT, (hD a haD).2.2⟩)
      simpa only [mul_comm] using hh
    · have hh := htail ⌊A⌋₊ D (Nat.floor_le (by linarith : 0 ≤ A)) (by
        intro a ha
        exact ⟨(hD a ha).1, Nat.le_floor (hD a ha).2.1, (hD a ha).2.2⟩)
      have hTfloor : (⌊A⌋₊ : ℝ) ≤ T := (Nat.floor_le (by linarith : 0 ≤ A)).trans (le_of_not_ge hTA)
      have hcard : ((D.filter (· ≤ T)).card : ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      exact hcard.trans (hh.trans (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hTfloor (Real.rpow_nonneg (by linarith : 0 ≤ A) (-c / 2))))
  have hrec := AmicablePartialSummation.reciprocalFromCount D ⌊A⌋₊ (A ^ (-c / 2))
    (Real.rpow_nonneg (by linarith) _) (fun a ha => ⟨(hD a ha).1, Nat.le_floor (hD a ha).2.1⟩) hpre
  have hrec' : ∑ a ∈ D, (1 : ℝ) / a ≤ A ^ (-c / 3) := by
    have hh := mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg (by linarith : 0 ≤ A) (-c / 2))
    have hid : A ^ (-c / 2) * A ^ (c / 6) = A ^ (-c / 3) := by
      rw [← Real.rpow_add (by linarith : 0 < A)]
      congr 1
      ring
    rw [hid] at hh
    exact hrec.trans (by convert hh using 1 <;> ring)
  have hcount := divisorMultipleFamilyCount F D N (fun a ha => (hD a ha).1) (by
    intro n hn
    exact ⟨(hF n hn).1, (hF n hn).2.1, d n, Finset.mem_image_of_mem d hn, hddiv n hn⟩)
  exact hcount.trans (mul_le_mul_of_nonneg_left hrec' (Nat.cast_nonneg N))

#print axioms divisorMultipleFamilyCount
#print axioms manyPrimeDivisorCount
end AmicableGcdCounting

end


/- GcdCost -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableGcdCost
open AmicableGcdCounting
open scoped BigOperators

noncomputable def smallConstant (beta : ℝ) : ℝ := 1 / (24 * (2 + 1 / beta))

theorem smallConstant_pos {beta : ℝ} (hb : 0 < beta) : 0 < smallConstant beta := by
  unfold smallConstant
  positivity

theorem costBound {beta C t u : ℝ} (hb : 0 < beta) (hC : 1 ≤ C)
    (ht : Real.exp 1 ≤ t) (hCt : 4 * C ≤ t) (hu : 0 ≤ u) (hut : u ≤ t ^ (1 / beta))
    (d : ℕ) (hJ : (ArithmeticFunction.cardFactors d : ℝ) ≤ smallConstant beta * t / Real.log t) :
    factorCost (C * (1 + u)) d ≤ Real.exp (t / 24) := by
  let J := ArithmeticFunction.cardFactors d
  have ht1 : 1 < t := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans_le ht
  have ht0 : 0 < t := by linarith
  have hlog : 1 ≤ Real.log t := by
    have hh := Real.log_le_log (Real.exp_pos 1) ht
    simpa only [Real.log_exp] using hh
  have hc : 0 < smallConstant beta := smallConstant_pos hb
  have hc1 : smallConstant beta ≤ 1 := by
    unfold smallConstant
    have hbInv : 0 < 1 / beta := one_div_pos.mpr hb
    apply (div_le_iff₀ (by positivity : 0 < 24 * (2 + 1 / beta))).mpr
    nlinarith
  have hJt : (J : ℝ) ≤ t := by
    have hh := (le_div_iff₀ (by linarith : 0 < Real.log t)).mp hJ
    have hj0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hcT := mul_le_mul_of_nonneg_right hc1 ht0.le
    dsimp [J]
    nlinarith
  have htpow : 1 ≤ t ^ (1 / beta) := Real.one_le_rpow ht1.le (by positivity)
  have hbase : 2 * (C * (1 + u)) * J ≤ t ^ (2 + 1 / beta) := by
    calc
      _ ≤ 2 * (C * (1 + u)) * t := mul_le_mul_of_nonneg_left hJt (by positivity)
      _ ≤ 2 * (C * (2 * t ^ (1 / beta))) * t := by gcongr; linarith
      _ = 4 * C * t ^ (1 / beta) * t := by ring
      _ ≤ t * t ^ (1 / beta) * t := by gcongr
      _ = _ := by
        calc
          t * t ^ (1 / beta) * t = t ^ (1 : ℝ) * t ^ (1 / beta) * t ^ (1 : ℝ) := by simp
          _ = t ^ (2 + 1 / beta) := by
            rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
            congr 1
            ring
  by_cases hJ0 : J = 0
  · simp only [factorCost, show ArithmeticFunction.cardFactors d = 0 from hJ0, pow_zero, mul_one]
    exact Real.one_le_exp (by linarith)
  have hJpos : 0 < J := Nat.pos_of_ne_zero hJ0
  have hbasepos : 0 < 2 * (C * (1 + u)) * (J : ℝ) := by positivity
  have hcost : factorCost (C * (1 + u)) d = (2 * (C * (1 + u)) * (J : ℝ)) ^ J := by
    simp only [factorCost, mul_pow, J]
  rw [hcost, ← Real.exp_log (pow_pos hbasepos J), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hlogbase := Real.log_le_log hbasepos hbase
  rw [Real.log_rpow ht0] at hlogbase
  have hmul := mul_le_mul_of_nonneg_left hlogbase (Nat.cast_nonneg J)
  have hcut := (le_div_iff₀ (by linarith : 0 < Real.log t)).mp hJ
  have hmulcut := mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2 + 1 / beta by positivity)
  have hid : (2 + 1 / beta) * smallConstant beta = 1 / 24 := by
    unfold smallConstant
    field_simp
  dsimp [J] at hmul
  nlinarith [hid]

#print axioms smallConstant_pos
#print axioms costBound
end AmicableGcdCost

namespace AmicableGcdCost

theorem omegaSquarefree {d : ℕ} (hd : Squarefree d) :
    ArithmeticFunction.cardFactors d = d.primeFactors.card := by
  have hh := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hd.ne_zero).mpr hd
  simpa only [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors,
    List.card_toFinset] using hh.symm

#print axioms omegaSquarefree
end AmicableGcdCost

end


/- SigmaReciprocals -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaCounting
open scoped BigOperators
open AmicableManuscript

theorem sigmaReciprocalBound (F : Finset ℕ) (M d : ℕ) (K : ℝ)
    (hK : 1 ≤ K) (hd : 0 < d)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ V ∈ F, Squarefree V ∧ V ≤ M ∧ d ∣ sigma V) :
    ∑ V ∈ F, (1 : ℝ) / V ≤
      2 * ((2 * K) ^ ArithmeticFunction.cardFactors d *
      (ArithmeticFunction.cardFactors d : ℝ) ^ ArithmeticFunction.cardFactors d / d) *
      (⌊Real.log M / Real.log 2⌋₊ + 1 : ℕ) := by
  let E := (2 * K) ^ ArithmeticFunction.cardFactors d *
      (ArithmeticFunction.cardFactors d : ℝ) ^ ArithmeticFunction.cardFactors d / d
  have hE : 0 ≤ E := by dsimp [E]; positivity
  apply AmicablePartialSummation.reciprocalFromCount F M E hE
    (fun V hV => ⟨Nat.pos_of_ne_zero (hF V hV).1.ne_zero, (hF V hV).2.1⟩)
  intro T hT
  by_cases hTM : T ≤ M
  · have hh := sigmaDivisibilityBound (F.filter (· ≤ T)) T M d K hK hd hTM hprime (by
      intro V hV
      obtain ⟨hVF, hVT⟩ := Finset.mem_filter.mp hV
      exact ⟨(hF V hVF).1, hVT, (hF V hVF).2.2⟩)
    simpa only [E, mul_div_assoc, mul_assoc, mul_comm] using hh
  · have hh := sigmaDivisibilityBound F M M d K hK hd le_rfl hprime hF
    have hcard : (((F.filter (· ≤ T)).card) : ℝ) ≤ (F.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hh' : (F.card : ℝ) ≤ E * M := by simpa only [E, mul_div_assoc, mul_assoc, mul_comm] using hh
    exact hcard.trans (hh'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (le_of_not_ge hTM)) hE))

theorem primeReciprocalInput : ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℕ, 3 ≤ M → ∀ a : ℕ, 0 < a →
    ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤
      (C * (1 + Real.log (Real.log M))) / a.totient := by
  classical
  obtain ⟨C, hC, hbound⟩ := AmicablePrimeReciprocals.primeReciprocalUniform
  refine ⟨max C 1, le_max_right _ _, ?_⟩
  intro M hM a ha
  have hh := hbound M a ((Finset.range (M + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1)) hM ha (by
    intro p hp
    obtain ⟨hpM, hpp, hpa⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp, Nat.le_of_lt_succ (Finset.mem_range.mp hpM), hpa⟩)
  have hlogM : 1 < Real.log (M : ℝ) := by
    have ht := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (show (3 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM))
    simpa only [Real.log_exp] using ht
  have hll : 0 ≤ 1 + Real.log (Real.log (M : ℝ)) := by have := Real.log_pos hlogM; linarith
  exact hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hll)
    (Nat.cast_nonneg a.totient))

#print axioms sigmaReciprocalBound
#print axioms primeReciprocalInput
end AmicableSigmaCounting

end


/- SquarefreeGcd -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePollack
open AmicableManuscript AmicableGcdCounting AmicableGcdCost Filter
open scoped Topology BigOperators

/-- Uniform squarefree gcd estimate. The ambient cutoff enters only through log log N. -/
theorem squarefreeGcdBound {beta : ℝ} (hb : 0 < beta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ A : ℝ in atTop, ∀ (N : ℕ) (F : Finset ℕ),
      3 ≤ N → Real.log (Real.log N) ≤ (Real.log A) ^ (1 / beta) →
      (∀ n ∈ F, Squarefree n ∧ n ≤ N ∧ A < (Nat.gcd n (sigma n) : ℝ)) →
      (F.card : ℝ) ≤ (N : ℝ) * A ^ (-rho) := by
  classical
  obtain ⟨C, hC, hprimeC⟩ := AmicableSigmaCounting.primeReciprocalInput
  let c := smallConstant beta
  have hc : 0 < c := smallConstant_pos hb
  let rho := min (1 / 16 : ℝ) (c / 6)
  have hrho : 0 < rho := lt_min (by norm_num) (by positivity)
  refine ⟨rho, hrho, ?_⟩
  filter_upwards [AmicableGcdReduction.squarefreeGcdAlternatives,
    manyPrimeDivisorCount hc,
    AmicableAbsorption.constantLogPowerAbsorb (4 * C) (1 / beta) (by norm_num : (0 : ℝ) < 1 / 8),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (Real.exp 1) (4 * C))),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually (eventually_ge_atTop (2 : ℝ)),
    (tendsto_rpow_atTop hrho).eventually (eventually_ge_atTop (4 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with A hAlt hMany hAbs hLog hRoot hFour hA
  intro N F hN hu hF
  let K := C * (1 + Real.log (Real.log (N : ℝ)))
  let H := c * Real.log A / Real.log (Real.log A)
  have hlogN : 1 < Real.log (N : ℝ) := by
    have hh := Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans_le (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN))
    simpa only [Real.log_exp] using hh
  have hu0 : 0 ≤ Real.log (Real.log (N : ℝ)) := (Real.log_pos hlogN).le
  have hK : 1 ≤ K := by dsimp [K]; nlinarith
  have hprime := hprimeC N hN
  have hKupper : 4 * K ≤ A ^ (1 / 8 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (add_le_add_left hu 1) (show 0 ≤ 4 * C by positivity)
    dsimp [K]
    nlinarith
  have hrootHalf : 2 ≤ A ^ (1 / 2 : ℝ) := hRoot.trans
    (Real.rpow_le_rpow_of_exponent_le hA.le (by norm_num))
  let P := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ A ^ (1 / 2 : ℝ) < p ∧ p ∣ n ∧ p ∣ sigma (n / p)
  let Q := fun n : ℕ => ∃ d : ℕ, A ^ (1 / 6 : ℝ) < d ∧ (d : ℝ) ≤ A ∧ Squarefree d ∧
    (d.primeFactors.card : ℝ) ≤ H ∧ d ∣ n ∧ d ∣ sigma (n / d)
  let F1 := F.filter P
  let F2 := F.filter Q
  let F3 := F.filter (fun n => ¬P n ∧ ¬Q n)
  have hcover : F ⊆ F1 ∪ F2 ∪ F3 := by
    intro n hn
    by_cases hp : P n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, hp⟩))
    by_cases hq : Q n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hq⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hp, hq⟩)
  have hcard : (F.card : ℝ) ≤ (F1.card : ℝ) + F2.card + F3.card := by
    have hc0 := Finset.card_le_card hcover
    have hc1 : (F1 ∪ F2).card ≤ F1.card + F2.card := Finset.card_union_le _ _
    have hc2 : (F1 ∪ F2 ∪ F3).card ≤ (F1 ∪ F2).card + F3.card := Finset.card_union_le _ _
    exact_mod_cast (show F.card ≤ F1.card + F2.card + F3.card by omega)
  have hF1 : (F1.card : ℝ) ≤ (N : ℝ) * A ^ (-(3 / 8 : ℝ)) := by
    let D := (Nat.primesBelow (N + 1)).filter (fun p : ℕ => A ^ (1 / 2 : ℝ) < (p : ℝ))
    have hh := primeDivisorFamilyCount F1 D N K (A ^ (1 / 2 : ℝ)) hK hrootHalf (by
      intro p hp
      obtain ⟨hpN, hpA⟩ := Finset.mem_filter.mp hp
      exact ⟨(Nat.mem_primesBelow.mp hpN).2, hpA⟩) hprime (by
        intro n hn
        obtain ⟨hnF, p, hp, hpA, hpn, hps⟩ := Finset.mem_filter.mp hn
        refine ⟨(hF n hnF).1, (hF n hnF).2.1, p, ?_, hpn, hps⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr
          ⟨Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero (hF n hnF).1.ne_zero) hpn).trans (hF n hnF).2.1), hp⟩, hpA⟩)
    have hmult := mul_le_mul_of_nonneg_right hKupper (Nat.cast_nonneg N)
    have hh' := div_le_div_of_nonneg_right hmult (Real.rpow_nonneg (by linarith : 0 ≤ A) (1 / 2 : ℝ))
    have hid : A ^ (1 / 8 : ℝ) * (N : ℝ) / A ^ (1 / 2 : ℝ) = (N : ℝ) * A ^ (-(3 / 8 : ℝ)) := by
      rw [mul_comm, mul_div_assoc, ← Real.rpow_sub (by linarith : 0 < A)]
      norm_num
    exact hh.trans (hid ▸ hh')
  have hF2 : (F2.card : ℝ) ≤ 2 * (N : ℝ) * A ^ (-(1 / 8 : ℝ)) := by
    let D := (Finset.range (⌊A⌋₊ + 1)).filter (fun d : ℕ => A ^ (1 / 6 : ℝ) < (d : ℝ) ∧
      Squarefree d ∧ (d.primeFactors.card : ℝ) ≤ H)
    have hh := boundedCostFamilyCount F2 D N K (A ^ (1 / 6 : ℝ)) (A ^ (1 / 24 : ℝ))
      hK hRoot (Real.rpow_nonneg (by linarith : 0 ≤ A) _) (by
        intro d hd
        obtain ⟨hdA, hdT, hdsf, hdH⟩ := Finset.mem_filter.mp hd
        refine ⟨hdT, ?_⟩
        have hcst := costBound hb hC (le_max_left _ _ |>.trans hLog) (le_max_right _ _ |>.trans hLog)
          hu0 hu d (by simpa only [omegaSquarefree hdsf] using hdH)
        simpa only [K, Real.rpow_def_of_pos (by linarith : 0 < A), div_eq_mul_inv, one_mul] using hcst)
      hprime (by
        intro n hn
        obtain ⟨hnF, d, hdT, hdA, hdsf, hdH, hdn, hds⟩ := Finset.mem_filter.mp hn
        exact ⟨(hF n hnF).1, (hF n hnF).2.1, d,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hdA)), hdT, hdsf, hdH⟩, hdn, hds⟩)
    have hid : 2 * (N : ℝ) * A ^ (1 / 24 : ℝ) / A ^ (1 / 6 : ℝ) =
        2 * (N : ℝ) * A ^ (-(1 / 8 : ℝ)) := by
      rw [mul_div_assoc, ← Real.rpow_sub (by linarith : 0 < A)]
      norm_num
    exact hid ▸ hh
  have hF3 : (F3.card : ℝ) ≤ (N : ℝ) * A ^ (-c / 3) := by
    apply hMany N F3
    intro n hn
    obtain ⟨hnF, hnP, hnQ⟩ := Finset.mem_filter.mp hn
    obtain hlarge | ⟨d, hdT, hdA, hdn, hdcop, hds⟩ := hAlt n (hF n hnF).1 (hF n hnF).2.2
    · exact False.elim (hnP hlarge)
    have hdsf := (hF n hnF).1.squarefree_of_dvd hdn
    have hdH : H < (d.primeFactors.card : ℝ) := by
      by_contra h
      exact hnQ ⟨d, hdT, hdA, hdsf, le_of_not_gt h, hdn, hds⟩
    exact ⟨Nat.pos_of_ne_zero (hF n hnF).1.ne_zero, (hF n hnF).2.1, d, hdn,
      Nat.pos_of_ne_zero hdsf.ne_zero, hdA, hdH.le⟩
  have hr1 : rho ≤ 1 / 16 := min_le_left _ _
  have hr2 : rho ≤ c / 6 := min_le_right _ _
  have hp1 := Real.rpow_le_rpow_of_exponent_le hA.le (show -(3 / 8 : ℝ) ≤ -2 * rho by linarith)
  have hp2 := Real.rpow_le_rpow_of_exponent_le hA.le (show -(1 / 8 : ℝ) ≤ -2 * rho by linarith)
  have hp3 := Real.rpow_le_rpow_of_exponent_le hA.le (show -c / 3 ≤ -2 * rho by linarith)
  have hsum : (F.card : ℝ) ≤ 4 * (N : ℝ) * A ^ (-2 * rho) := by
    have h1 := mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg N)
    have h2 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ 2 * (N : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_left hp3 (Nat.cast_nonneg N)
    linarith
  have hfin := mul_le_mul_of_nonneg_right hFour (show 0 ≤ (N : ℝ) * A ^ (-2 * rho) by positivity)
  have hid : A ^ rho * ((N : ℝ) * A ^ (-2 * rho)) = (N : ℝ) * A ^ (-rho) := by
    rw [← mul_assoc, mul_comm (A ^ rho), mul_assoc, ← Real.rpow_add (by linarith : 0 < A)]
    congr 2
    ring
  exact hsum.trans (by simpa only [hid, mul_assoc] using hfin)

#print axioms squarefreeGcdBound
end AmicablePollack


end


/- GcdLift -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePollack
open AmicableManuscript AmicableSquarefull
open scoped BigOperators

theorem squarefreeFactorCount (F : Finset ℕ) (N : ℕ) (T E : ℝ) (hE : 0 ≤ E)
    (hcount : ∀ (M : ℕ) (B : Finset ℕ), M ≤ N →
      (∀ a ∈ B, Squarefree a ∧ a ≤ M ∧ T < (Nat.gcd a (sigma a) : ℝ)) →
      (B.card : ℝ) ≤ M * E)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N ∧ ∃ a b : ℕ,
      n = a * b ∧ Squarefree a ∧ Squarefull b ∧ T < (Nat.gcd a (sigma a) : ℝ)) :
    (F.card : ℝ) ≤ (N : ℝ) * E * (1 + tailConstant) := by
  classical
  let D := (Finset.range (N + 1)).filter Squarefull
  let B := fun b : ℕ => (Finset.range (N / b + 1)).filter
    (fun a : ℕ => Squarefree a ∧ T < (Nat.gcd a (sigma a) : ℝ))
  have hsub : F ⊆ D.biUnion (fun b => (B b).image (fun a => a * b)) := by
    intro n hn
    obtain ⟨hn0, hnN, a, b, hnab, ha, hb, hg⟩ := hF n hn
    have hbpos := Nat.pos_of_ne_zero hb.1
    have hapos := Nat.pos_of_ne_zero ha.ne_zero
    refine Finset.mem_biUnion.mpr ⟨b, ?_, Finset.mem_image.mpr ⟨a, ?_, hnab.symm⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_mul_of_pos_left b hapos).trans (hnab ▸ hnN))), hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hbpos).mpr (hnab ▸ hnN))), ha, hg⟩
  have hB : ∀ b ∈ D, ((B b).card : ℝ) ≤ (N : ℝ) * E * (1 / b) := by
    intro b hb
    have hbpos := Nat.pos_of_ne_zero (Finset.mem_filter.mp hb).2.1
    have hh := hcount (N / b) (B b) (Nat.div_le_self N b) (by
      intro a ha
      obtain ⟨haN, hasf, hag⟩ := Finset.mem_filter.mp ha
      exact ⟨hasf, Nat.le_of_lt_succ (Finset.mem_range.mp haN), hag⟩)
    have hdiv : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / b := by
      apply (le_div_iff₀ (by exact_mod_cast hbpos : (0 : ℝ) < b)).mpr
      exact_mod_cast Nat.div_mul_le_self N b
    exact hh.trans ((mul_le_mul_of_nonneg_right hdiv hE).trans_eq (by ring))
  have hc : F.card ≤ ∑ b ∈ D, (B b).card :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun b _ => Finset.card_image_le)))
  calc
    (F.card : ℝ) ≤ ∑ b ∈ D, ((B b).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ b ∈ D, (N : ℝ) * E * (1 / b) := Finset.sum_le_sum hB
    _ = (N : ℝ) * E * ∑ b ∈ D, (1 : ℝ) / b := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (squarefullReciprocalBound D (fun b hb => (Finset.mem_filter.mp hb).2)) (by positivity)

theorem gcdLift (F : Finset ℕ) (N : ℕ) {G E : ℝ} (hG : 0 < G) (hE : 0 ≤ E)
    (hcount : ∀ (M : ℕ) (B : Finset ℕ), M ≤ N →
      (∀ a ∈ B, Squarefree a ∧ a ≤ M ∧ G ^ (1 / 4 : ℝ) < (Nat.gcd a (sigma a) : ℝ)) →
      (B.card : ℝ) ≤ M * E)
    (hF : ∀ n ∈ F, 0 < n ∧ n ≤ N ∧ G < (Nat.gcd n (sigma n) : ℝ)) :
    (F.card : ℝ) ≤ (N : ℝ) * tailConstant * G ^ (-(1 / 8 : ℝ)) +
      (N : ℝ) * E * (1 + tailConstant) := by
  classical
  let P := fun n : ℕ => ∃ b : ℕ, Squarefull b ∧ b ∣ n ∧ G ^ (1 / 4 : ℝ) < (b : ℝ)
  let F1 := F.filter P
  let F2 := F.filter (fun n => ¬ P n)
  have h1 := largeSquarefullDivisorCount F1 N (Real.rpow_pos_of_pos hG _) (by
    intro n hn
    obtain ⟨hnF, hp⟩ := Finset.mem_filter.mp hn
    exact ⟨(hF n hnF).1, (hF n hnF).2.1, hp⟩)
  have h2 := squarefreeFactorCount F2 N (G ^ (1 / 4 : ℝ)) E hE hcount (by
    intro n hn
    obtain ⟨hnF, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨a, b, hnab, ha, hb, hab, hbig | hsmall⟩ :=
      gcdDecomposition n (hF n hnF).1 hG (hF n hnF).2.2
    · exact False.elim (hnP ⟨b, hb, hnab ▸ dvd_mul_left b a, hbig⟩)
    · exact ⟨(hF n hnF).1, (hF n hnF).2.1, a, b, hnab, ha, hb, hsmall⟩)
  have hc : F1.card + F2.card = F.card := Finset.card_filter_add_card_filter_not P
  have hid : (G ^ (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = G ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_mul hG.le]; norm_num
  rw [hid] at h1
  have hc' : (F1.card : ℝ) + (F2.card : ℝ) = F.card := by exact_mod_cast hc
  linarith

#print axioms squarefreeFactorCount
#print axioms gcdLift
end AmicablePollack



end


/- PollackUniform -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePollack
open AmicableManuscript AmicableSquarefull Filter
open scoped Topology BigOperators

theorem gcdUniform {beta : ℝ} (hb : 0 < beta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ G : ℝ in atTop, ∀ (N : ℕ) (F : Finset ℕ),
      3 ≤ N → Real.log (Real.log N) ≤ (Real.log G / 4) ^ (1 / beta) →
      (∀ n ∈ F, 0 < n ∧ n ≤ N ∧ G < (Nat.gcd n (sigma n) : ℝ)) →
      (F.card : ℝ) ≤ (N : ℝ) * G ^ (-rho) := by
  classical
  obtain ⟨r, hr, hsf⟩ := squarefreeGcdBound hb
  let rho := min (1 / 16 : ℝ) (r / 8)
  have hrho : 0 < rho := lt_min (by norm_num) (by positivity)
  refine ⟨rho, hrho, ?_⟩
  have ht0 : 0 ≤ tailConstant := by
    have hh := squarefullReciprocalTail ∅ (by norm_num : (0 : ℝ) < 1) (by simp)
    simpa using hh
  have htend := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [htend.eventually hsf,
    htend.eventually (eventually_ge_atTop (3 : ℝ)),
    (tendsto_rpow_atTop hrho).eventually (eventually_ge_atTop (1 + 2 * tailConstant)),
    eventually_gt_atTop (1 : ℝ)] with G hsfG hroot hconst hG
  intro N F hN hu hF
  have hG0 : 0 < G := by linarith
  have hlogG : Real.log (G ^ (1 / 4 : ℝ)) = Real.log G / 4 := by
    rw [Real.log_rpow hG0]; ring
  have hcount : ∀ (M : ℕ) (B : Finset ℕ), M ≤ N →
      (∀ a ∈ B, Squarefree a ∧ a ≤ M ∧ G ^ (1 / 4 : ℝ) < (Nat.gcd a (sigma a) : ℝ)) →
      (B.card : ℝ) ≤ M * (G ^ (1 / 4 : ℝ)) ^ (-r) := by
    intro M B hMN hB
    by_cases hM : 3 ≤ M
    · apply hsfG M B hM _ hB
      rw [hlogG]
      apply le_trans _ hu
      apply Real.log_le_log
      · exact Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      · exact Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) (by exact_mod_cast hMN)
    · have hempty : B = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨hasf, haM, hag⟩ := hB a ha
        have hh := Nat.gcd_le_left (sigma a) (Nat.pos_of_ne_zero hasf.ne_zero)
        have hh' : (Nat.gcd a (sigma a) : ℝ) ≤ M := by exact_mod_cast hh.trans haM
        have hM' : (M : ℝ) < 3 := by exact_mod_cast (show M < 3 by omega)
        linarith
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  have hh := gcdLift F N hG0 (Real.rpow_nonneg (by positivity) (-r)) hcount hF
  have hid : (G ^ (1 / 4 : ℝ)) ^ (-r) = G ^ (-r / 4) := by
    rw [← Real.rpow_mul hG0.le]; congr 1; ring
  rw [hid] at hh
  have hr1 : rho ≤ 1 / 16 := min_le_left _ _
  have hr2 : rho ≤ r / 8 := min_le_right _ _
  have hp1 := Real.rpow_le_rpow_of_exponent_le hG.le (show -(1 / 8 : ℝ) ≤ -2 * rho by linarith)
  have hp2 := Real.rpow_le_rpow_of_exponent_le hG.le (show -r / 4 ≤ -2 * rho by linarith)
  have hsum : (F.card : ℝ) ≤ (N : ℝ) * (1 + 2 * tailConstant) * G ^ (-2 * rho) := by
    have h1 := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (N : ℝ) * tailConstant by positivity)
    have h2 := mul_le_mul_of_nonneg_left hp2 (show 0 ≤ (N : ℝ) * (1 + tailConstant) by positivity)
    nlinarith [Real.rpow_nonneg hG0.le (-2 * rho)]
  calc
    (F.card : ℝ) ≤ (N : ℝ) * (1 + 2 * tailConstant) * G ^ (-2 * rho) := hsum
    _ ≤ (N : ℝ) * G ^ rho * G ^ (-2 * rho) := by gcongr
    _ = (N : ℝ) * G ^ (-rho) := by
      rw [mul_assoc, ← Real.rpow_add hG0]
      congr 2
      ring

#print axioms gcdUniform
end AmicablePollack


end


/- PollackTheorem -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicablePollack
open AmicableManuscript Filter
open scoped Topology

/-- Pollack's gcd estimate in the uniform form used in the manuscript. -/
theorem pollack {beta : ℝ} (hb : 0 < beta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ X : ℝ in atTop, ∀ G : ℝ,
      Real.exp ((Real.log (Real.log X)) ^ beta) < G → ∀ F : Finset ℕ,
      (∀ n ∈ F, 0 < n ∧ (n : ℝ) ≤ X ∧ G < (Nat.gcd n (sigma n) : ℝ)) →
      (F.card : ℝ) ≤ X / G ^ rho := by
  classical
  obtain ⟨rho, hrho, hevent⟩ := gcdUniform (show 0 < beta / 2 by positivity)
  obtain ⟨G0, hG0⟩ := eventually_atTop.mp hevent
  refine ⟨rho, hrho, ?_⟩
  have ht : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hpow := (tendsto_rpow_atTop hb).comp ht
  have hexp := Real.tendsto_exp_atTop.comp hpow
  have hhalf := (tendsto_rpow_atTop (show 0 < beta / 2 by positivity)).comp ht
  filter_upwards [hexp.eventually (eventually_ge_atTop G0),
    hhalf.eventually (eventually_ge_atTop (4 : ℝ)),
    ht.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_ge_atTop (3 : ℝ)] with X hXG hXhalf hXt hX
  intro G hG F hF
  have hG0pos : 0 < G := (Real.exp_pos _).trans hG
  have hlogG : (Real.log (Real.log X)) ^ beta < Real.log G := by
    have hh := Real.log_lt_log (Real.exp_pos _) hG
    simpa only [Real.log_exp] using hh
  have hparam : Real.log (Real.log X) ≤ (Real.log G / 4) ^ (1 / (beta / 2)) := by
    let u := Real.log (Real.log X)
    have hu : 0 < u := hXt
    have hid : (u ^ (beta / 2)) ^ 2 = u ^ beta := by
      rw [← Real.rpow_mul_natCast hu.le]
      congr 1
      push_cast
      ring
    have hbase : u ^ (beta / 2) ≤ Real.log G / 4 := by
      have hprod := mul_le_mul_of_nonneg_right hXhalf (Real.rpow_nonneg hu.le (beta / 2))
      change 4 * u ^ (beta / 2) ≤ u ^ (beta / 2) * u ^ (beta / 2) at hprod
      nlinarith [hid]
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hu.le (beta / 2)) hbase
      (show 0 ≤ 1 / (beta / 2) by positivity)
    have hid2 : (u ^ (beta / 2)) ^ (1 / (beta / 2)) = u := by
      rw [← Real.rpow_mul hu.le]
      have he : beta / 2 * (1 / (beta / 2)) = 1 := by field_simp
      rw [he, Real.rpow_one]
    rw [hid2] at hh
    exact hh
  have hN : 3 ≤ ⌊X⌋₊ := Nat.le_floor hX
  have hlogN : Real.log (Real.log (⌊X⌋₊ : ℝ)) ≤ Real.log (Real.log X) := by
    apply Real.log_le_log
    · exact Real.log_pos (by exact_mod_cast (show 1 < ⌊X⌋₊ by omega))
    · exact Real.log_le_log (by exact_mod_cast (show 0 < ⌊X⌋₊ by omega)) (Nat.floor_le (by linarith))
  have hh := hG0 G (hXG.trans hG.le) ⌊X⌋₊ F hN (hlogN.trans hparam) (by
    intro n hn
    exact ⟨(hF n hn).1, Nat.le_floor (hF n hn).2.1, (hF n hn).2.2⟩)
  calc
    (F.card : ℝ) ≤ (⌊X⌋₊ : ℝ) * G ^ (-rho) := hh
    _ ≤ X * G ^ (-rho) := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
    _ = X / G ^ rho := by rw [Real.rpow_neg hG0pos.le, div_eq_mul_inv]

#print axioms pollack
end AmicablePollack


end


/- ScaleBounds -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableScale
open AmicableManuscript AmicableParameters Filter
open scoped Topology

theorem scale_tendsto : Tendsto scale atTop atTop := by
  have hh := (tendsto_exp_div_rpow_atTop (1 : ℝ)).atTop_mul_atTop₀ Real.tendsto_log_atTop
  change Tendsto (fun t : ℝ => Real.exp t * Real.log t / t) atTop atTop
  simpa only [Real.rpow_one, div_mul_eq_mul_div] using hh

theorem S_tendsto : Tendsto S atTop atTop := by
  have hh := scale_tendsto.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply, scale, S, Real.exp_log (Real.log_pos hx)]

theorem S_div_log_tendsto : Tendsto (fun x => S x / Real.log x) atTop (𝓝 0) := by
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  dsimp [S]
  field_simp [(Real.log_pos hx).ne']

theorem loglog_div_S_tendsto :
    Tendsto (fun x => Real.log (Real.log x) / S x) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
  have hi := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hh : Tendsto (fun t : ℝ => t / scale t) atTop (𝓝 0) := by
    have hp := he.mul hi
    apply (show Tendsto (fun t : ℝ => (t ^ 2 * Real.exp (-t)) * (Real.log t)⁻¹)
      atTop (𝓝 0) by simpa using hp).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    dsimp [scale]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos t).ne', (Real.log_pos ht).ne', (by linarith : t ≠ 0)]
  have hout := hh.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  apply hout.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Function.comp_apply, scale, S, Real.exp_log (Real.log_pos hx)]

theorem L_power_subpower (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, L x ^ C ≤ x ^ e := by
  have hh := S_div_log_tendsto.const_mul C
  filter_upwards [hh.eventually (gt_mem_nhds (by simpa using he)), eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hxlog := Real.log_pos hx1
  have hprod : C * S x ≤ e * Real.log x := by
    have h := (div_lt_iff₀ hxlog).mp (show C * S x / Real.log x < e by simpa [mul_div_assoc] using hx)
    exact h.le
  unfold L
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos (by linarith : 0 < x)]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem log_power_L_subpower (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ k ≤ L x ^ e := by
  have hh := loglog_div_S_tendsto.const_mul k
  filter_upwards [hh.eventually (gt_mem_nhds (by simpa using he)), S_tendsto.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (1 : ℝ)] with x hx hS hx1
  have hprod : k * Real.log (Real.log x) ≤ e * S x := by
    have h := (div_lt_iff₀ hS).mp
      (show k * Real.log (Real.log x) / S x < e by simpa [mul_div_assoc] using hx)
    exact h.le
  unfold L
  rw [Real.rpow_def_of_pos (Real.log_pos hx1),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  exact Real.exp_le_exp.mpr (by nlinarith)

#print axioms scale_tendsto
#print axioms S_tendsto
#print axioms S_div_log_tendsto
#print axioms loglog_div_S_tendsto
#print axioms L_power_subpower
#print axioms log_power_L_subpower
end AmicableScale


end


/- MomentWeight -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableMoment
open AmicableWeight

noncomputable def term (y eta delta : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else H y n ^ eta / (n : ℝ) ^ (1 + delta)

theorem term_zero (y eta delta : ℝ) : term y eta delta 0 = 0 := by simp [term]

theorem term_of_pos (y eta delta : ℝ) {n : ℕ} (hn : 0 < n) :
    term y eta delta n = H y n ^ eta / (n : ℝ) ^ (1 + delta) := by
  simp [term, hn.ne']

theorem term_nonneg {y : ℝ} (hy : 0 < y) (eta delta : ℝ) (n : ℕ) :
    0 ≤ term y eta delta n := by
  unfold term
  split_ifs
  · positivity
  · exact div_nonneg (Real.rpow_nonneg (H_pos hy _).le _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

noncomputable def termHom {y : ℝ} (hy : 0 < y) (eta delta : ℝ) : ℕ →*₀ ℝ where
  toFun := term y eta delta
  map_zero' := term_zero y eta delta
  map_one' := by simp [term, H_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm, term_zero]
    by_cases hn : n = 0
    · simp [hn, term_zero]
    simp only [term, hm, hn, mul_eq_zero, or_self, ite_false]
    rw [H_mul y hm hn, Real.mul_rpow (H_pos hy m).le (H_pos hy n).le,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

theorem primeWeight_le {y : ℝ} (hy : 0 < y) (p : ℕ) :
    primeWeight y p ≤ (p : ℝ) := by
  unfold primeWeight
  split_ifs with h
  · rfl
  · linarith

theorem primeWeight_le_y (y : ℝ) (p : ℕ) : primeWeight y p ≤ y := by
  unfold primeWeight
  split_ifs with h
  · exact h
  · rfl

theorem term_prime_le_rpow {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) (he : eta ≤ 1 / 4) (hd : 0 ≤ delta)
    {p : ℕ} (hp : p.Prime) :
    term y eta delta p ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) := by
  rw [term_of_pos y eta delta hp.pos, H_prime y hp]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  calc
    _ ≤ (p : ℝ) ^ eta / (p : ℝ) ^ (1 + delta) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hp0.le _)
      apply Real.rpow_le_rpow _ (primeWeight_le hy p) he0
      unfold primeWeight
      split_ifs <;> positivity
    _ = (p : ℝ) ^ (eta - (1 + delta)) := (Real.rpow_sub hp0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

theorem term_prime_lt_one {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) (he : eta ≤ 1 / 4) (hd : 0 ≤ delta)
    {p : ℕ} (hp : p.Prime) :
    ‖termHom hy eta delta p‖ < 1 := by
  change ‖term y eta delta p‖ < 1
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg hy eta delta p)]
  apply (term_prime_le_rpow hy he0 he hd hp).trans_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)

theorem term_prime_le_y_rpow {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) {p : ℕ} (hp : p.Prime) :
    term y eta delta p ≤ y ^ eta / (p : ℝ) ^ (1 + delta) := by
  rw [term_of_pos y eta delta hp.pos, H_prime y hp]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply Real.rpow_le_rpow _ (primeWeight_le_y y p) he0
  unfold primeWeight
  split_ifs <;> positivity

theorem term_prime_le_y_rpow_div {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) (hd : 0 ≤ delta) {p : ℕ} (hp : p.Prime) :
    term y eta delta p ≤ y ^ eta / (p : ℝ) := by
  apply (term_prime_le_y_rpow hy he0 hp).trans
  apply div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) (by exact_mod_cast hp.pos)
  conv_lhs => rw [← Real.rpow_one (p : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

theorem primeTermSquareSumBound {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) (he : eta ≤ 1 / 4) (hd : 0 ≤ delta)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (term y eta delta p) ^ 2 ≤
      ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ p ∈ P, (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hh := term_prime_le_rpow hy he0 he hd (hP p hp)
      have hsquare := pow_le_pow_left₀ (term_nonneg hy eta delta p) hh 2
      have hpow : ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
        norm_num
      exact hpow ▸ hsquare
    _ ≤ _ := hsum.sum_le_tsum P (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem primeTermUniformLtOne {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) (he : eta ≤ 1 / 4) (hd : 0 ≤ delta)
    {p : ℕ} (hp : p.Prime) :
    term y eta delta p ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
  apply (term_prime_le_rpow hy he0 he hd hp).trans
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)

#print axioms term_zero
#print axioms term_of_pos
#print axioms term_nonneg
#print axioms termHom
#print axioms primeWeight_le
#print axioms primeWeight_le_y
#print axioms term_prime_le_rpow
#print axioms term_prime_lt_one
#print axioms term_prime_le_y_rpow
#print axioms term_prime_le_y_rpow_div
#print axioms primeTermSquareSumBound
#print axioms primeTermUniformLtOne
end AmicableMoment

end


/- GeometricBounds -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableGeometric
open scoped BigOperators

theorem neg_log_one_sub_le {u theta : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ theta) (ht : theta < 1) :
    -Real.log (1 - u) ≤ u + u ^ 2 / (1 - theta) := by
  have h1u : 0 < 1 - u := by linarith
  have h1t : 0 < 1 - theta := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hfrac : (1 - u)⁻¹ - 1 = u + u ^ 2 / (1 - u) := by
    field_simp
    ring
  rw [hfrac] at hlog
  apply hlog.trans
  gcongr

theorem finiteGeometricBound {ι : Type*} (P : Finset ι) (f : ι → ℝ)
    (theta B C : ℝ) (ht : theta < 1)
    (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ theta)
    (hB : ∑ p ∈ P, f p ≤ B) (hC : ∑ p ∈ P, (f p) ^ 2 ≤ C) :
    ∏ p ∈ P, (1 - f p)⁻¹ ≤ Real.exp (B + C / (1 - theta)) := by
  have heach : ∀ p ∈ P, (1 - f p)⁻¹ ≤
      Real.exp (f p + (f p) ^ 2 / (1 - theta)) := by
    intro p hp
    have hpos : 0 < (1 - f p)⁻¹ := inv_pos.mpr (by linarith [(hf p hp).2])
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_inv]
    exact neg_log_one_sub_le (hf p hp).1 (hf p hp).2 ht
  calc
    _ ≤ ∏ p ∈ P, Real.exp (f p + (f p) ^ 2 / (1 - theta)) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (by linarith [(hf p hp).2])
      · exact heach
    _ = Real.exp (∑ p ∈ P, (f p + (f p) ^ 2 / (1 - theta))) :=
      (Real.exp_sum _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      exact add_le_add hB (div_le_div_of_nonneg_right hC (by linarith))

#print axioms neg_log_one_sub_le
#print axioms finiteGeometricBound
end AmicableGeometric

end


/- MomentEuler -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableMoment
open scoped BigOperators Topology
open Filter

noncomputable def theta : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
noncomputable def quadraticConstant : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) / (1 - theta)

theorem exactEulerProduct {y eta delta : ℝ} (hy : 0 < y)
    (hs : Summable (term y eta delta)) :
    ∏' p : Nat.Primes, (1 - term y eta delta p)⁻¹ =
      ∑' n : ℕ, term y eta delta n := by
  have hn : Summable (fun n => ‖term y eta delta n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (term_nonneg hy eta delta _)] using hs
  exact EulerProduct.eulerProduct_completely_multiplicative_tprod
    (f := termHom hy eta delta) hn

theorem theta_lt_one : theta < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem prefixGeometricBound (f : ℕ →* ℝ) (hf : ∀ n, 0 ≤ f n)
    (hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n ≤
      ∏ p ∈ (N + 1).primesBelow, (1 - f p)⁻¹ := by
  classical
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hp
    (N + 1)).2
  have hmem : ∀ n ∈ Finset.Icc 1 N, n ∈ (N + 1).smoothNumbers := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  rw [← Finset.sum_subtype_of_mem f hmem]
  exact sum_le_hasSum _ (fun n _ => hf n) hsum

theorem primeTermSumBound {y eta delta : ℝ} (hy : 0 < y)
    (he0 : 0 ≤ eta) (hd : 0 ≤ delta)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (C D : ℝ)
    (hsmall : ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ y), (1 : ℝ) / p ≤ C)
    (hlarge : ∑ p ∈ P.filter (fun p : ℕ => y < (p : ℝ)),
        1 / (p : ℝ) ^ (1 + delta) ≤ D) :
    ∑ p ∈ P, term y eta delta p ≤ y ^ eta * (C + D) := by
  classical
  have hsplit : ∑ p ∈ P, term y eta delta p =
      (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ y), term y eta delta p) +
      ∑ p ∈ P.filter (fun p : ℕ => y < (p : ℝ)), term y eta delta p := by
    simpa using (Finset.sum_filter_add_sum_filter_not P
      (fun p : ℕ => (p : ℝ) ≤ y) (fun p => term y eta delta p)).symm
  rw [hsplit, mul_add]
  apply add_le_add
  · calc
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ y), y ^ eta / (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact term_prime_le_y_rpow_div hy he0 hd (hP p (Finset.mem_filter.mp hp).1)
      _ = y ^ eta * ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) ≤ y), (1 : ℝ) / p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hy.le _)
  · calc
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => y < (p : ℝ)), y ^ eta / (p : ℝ) ^ (1 + delta) := by
        apply Finset.sum_le_sum
        intro p hp
        exact term_prime_le_y_rpow hy he0 (hP p (Finset.mem_filter.mp hp).1)
      _ = y ^ eta * ∑ p ∈ P.filter (fun p : ℕ => y < (p : ℝ)),
          (1 : ℝ) / (p : ℝ) ^ (1 + delta) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlarge (Real.rpow_nonneg hy.le _)

theorem uniformPrefixMomentBound : ∃ C : ℝ,
    ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ y eta : ℝ,
      2 ≤ y → 0 ≤ eta → eta ≤ 1 / 4 → ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, term y eta delta n ≤
        Real.exp (y ^ eta * (Real.log (Real.log y) + C +
          Real.log (1 / delta) + Real.log 2) + quadraticConstant) := by
  obtain ⟨C, hC⟩ := AmicableAnalytic.finiteMertens
  refine ⟨C, ?_⟩
  filter_upwards [AmicableAnalytic.finitePrimePowersNearOne, self_mem_nhdsWithin]
    with delta hd hdpos
  intro y eta hy he0 he N
  have hypos : 0 < y := by linarith
  have hdelta : 0 ≤ delta := le_of_lt hdpos
  let P := (N + 1).primesBelow
  have hP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesBelow hp
  have hsmall := hC y (P.filter (fun p : ℕ => (p : ℝ) ≤ y)) hy (by
    intro p hp
    obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
    exact ⟨hP p hpP, hpy⟩)
  have hlarge := hd (P.filter (fun p : ℕ => y < (p : ℝ))) (by
    intro p hp
    exact hP p (Finset.mem_filter.mp hp).1)
  have hlinear := primeTermSumBound hypos he0 hdelta P hP
    (Real.log (Real.log y) + C) (Real.log (1 / delta) + Real.log 2) hsmall hlarge
  have hquad := primeTermSquareSumBound hypos he0 he hdelta P hP
  have hgeom := AmicableGeometric.finiteGeometricBound P (term y eta delta)
    theta (y ^ eta * ((Real.log (Real.log y) + C) + (Real.log (1 / delta) + Real.log 2)))
    (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) theta_lt_one
    (fun p hp => ⟨term_nonneg hypos eta delta p,
      primeTermUniformLtOne hypos he0 he hdelta (hP p hp)⟩) hlinear hquad
  have hprefix := prefixGeometricBound (termHom hypos eta delta).toMonoidHom
    (term_nonneg hypos eta delta) (fun {p} hp => term_prime_lt_one hypos he0 he hdelta hp) N
  exact hprefix.trans (by simpa [P, termHom, quadraticConstant, add_assoc] using hgeom)

theorem uniformMomentBound : ∃ C : ℝ,
    ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ y eta : ℝ,
      2 ≤ y → 0 ≤ eta → eta ≤ 1 / 4 →
      Summable (term y eta delta) ∧
      (∑' n : ℕ, term y eta delta n) ≤
        Real.exp (y ^ eta * (Real.log (Real.log y) + C +
          Real.log (1 / delta) + Real.log 2) + quadraticConstant) := by
  obtain ⟨C, hC⟩ := uniformPrefixMomentBound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with delta hd
  intro y eta hy he0 he
  have hypos : 0 < y := by linarith
  have hprefix := hd y eta hy he0 he
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, term y eta delta n ≤
      Real.exp (y ^ eta * (Real.log (Real.log y) + C +
        Real.log (1 / delta) + Real.log 2) + quadraticConstant) := by
    intro N
    by_cases hN : N = 0
    · simp [hN]
      positivity
    rw [Finset.sum_range_eq_add_Ico _ (Nat.pos_of_ne_zero hN), term_zero, zero_add]
    apply le_trans _ (hprefix N)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Ico.mp hn
      exact Finset.mem_Icc.mpr ⟨hn1, hnN.le⟩
    · intro n _ _
      exact term_nonneg hypos eta delta n
  exact ⟨summable_of_sum_range_le (term_nonneg hypos eta delta) hrange,
    Real.tsum_le_of_sum_range_le (term_nonneg hypos eta delta) hrange⟩

theorem primeShiftBound {y eta delta : ℝ} (hy : 0 < y) (hd : 0 ≤ delta)
    (hsum : Summable (term y eta delta)) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime) :
    ∑ q ∈ P, AmicableWeight.H y (q + 1) ^ eta / (q : ℝ) ^ (1 + delta) ≤
      (2 : ℝ) ^ (1 + delta) * ∑' n : ℕ, term y eta delta n := by
  have heach : ∀ q ∈ P,
      AmicableWeight.H y (q + 1) ^ eta / (q : ℝ) ^ (1 + delta) ≤
        (2 : ℝ) ^ (1 + delta) * term y eta delta (q + 1) := by
    intro q hq
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (hP q hq).pos
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast (hP q hq).one_le
    have hqpow : 0 < (q : ℝ) ^ (1 + delta) := Real.rpow_pos_of_pos hqpos _
    have hqspow : 0 < ((q + 1 : ℕ) : ℝ) ^ (1 + delta) := by positivity
    have hpow : ((q + 1 : ℕ) : ℝ) ^ (1 + delta) ≤
        (2 : ℝ) ^ (1 + delta) * (q : ℝ) ^ (1 + delta) := by
      rw [← Real.mul_rpow (by norm_num) hqpos.le]
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      push_cast
      linarith
    rw [term_of_pos y eta delta (Nat.succ_pos q), ← mul_div_assoc]
    apply (div_le_div_iff₀ hqpow hqspow).mpr
    have hH : 0 ≤ AmicableWeight.H y (q + 1) ^ eta :=
      Real.rpow_nonneg (AmicableWeight.H_pos hy _).le _
    nlinarith [mul_le_mul_of_nonneg_left hpow hH]
  calc
    _ ≤ ∑ q ∈ P, (2 : ℝ) ^ (1 + delta) * term y eta delta (q + 1) :=
      Finset.sum_le_sum heach
    _ = (2 : ℝ) ^ (1 + delta) * ∑ q ∈ P, term y eta delta (q + 1) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hi : Set.InjOn (fun q : ℕ => q + 1) (↑P : Set ℕ) := by
        intro a _ b _ hab
        change a + 1 = b + 1 at hab
        omega
      rw [← Finset.sum_image hi]
      exact hsum.sum_le_tsum _ (fun n _ => term_nonneg hy eta delta n)

#print axioms prefixGeometricBound
#print axioms primeTermSumBound
#print axioms theta_lt_one
#print axioms uniformPrefixMomentBound
#print axioms uniformMomentBound
#print axioms primeShiftBound
end AmicableMoment

end


/- TechnicalLemma -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableTechnical
open Filter AmicableWeight AmicableMoment AmicableParameters AmicableManuscript
open scoped Topology BigOperators

theorem shiftedPrimeMoment : ∀ᶠ t : ℝ in atTop,
    ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime) →
      ∑ q ∈ P, H (Real.exp t) (q + 1) ^ eta t / (q : ℝ) ^ (1 + delta t) ≤
        3 * Real.exp (t / 2) := by
  obtain ⟨C, hC⟩ := uniformMomentBound
  have hpow : Tendsto (fun t : ℝ => (2 : ℝ) ^ (1 + delta t)) atTop (𝓝 2) := by
    have hc : Continuous (fun u : ℝ => (2 : ℝ) ^ (1 + u)) := by fun_prop
    have hh := hc.continuousAt.tendsto.comp (delta_tendsto.mono_right nhdsWithin_le_nhds)
    simpa only [Function.comp_def, add_zero, Real.rpow_one] using hh
  filter_upwards [delta_tendsto.eventually hC, eta_eventually_admissible,
    momentExponent_eventually (C + Real.log 2) quadraticConstant,
    hpow.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
    eventually_gt_atTop (1 : ℝ)] with t htM hteta htE ht2 ht
  intro P hP
  have hy : 2 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hd : 0 ≤ delta t := by unfold delta; positivity
  obtain ⟨hsum, hbound⟩ := htM (Real.exp t) (eta t) hy hteta.1.le hteta.2
  have hbound' : (∑' n : ℕ, term (Real.exp t) (eta t) (delta t) n) ≤
      Real.exp (t / 2) := by
    apply hbound.trans
    apply Real.exp_le_exp.mpr
    rw [exp_rpow_eta ht, Real.log_exp]
    simp only [delta, one_div, inv_inv]
    convert htE using 1 <;> ring
  have hshift := primeShiftBound (Real.exp_pos t) hd hsum P hP
  exact hshift.trans (mul_le_mul ht2.le hbound'
    (tsum_nonneg (term_nonneg (Real.exp_pos t) (eta t) (delta t))) (by norm_num))

theorem finiteExceptionalBound (k : ℝ) : ∀ᶠ t : ℝ in atTop,
    ∀ (Y : ℝ) (B : Finset ℕ), 0 < Y → Y ≤ Real.exp (Real.exp t + t) →
      (∀ b ∈ B, Squarefree b ∧ (b : ℝ) ≤ Y ∧
        k * Real.exp t < Real.log (H (Real.exp t) (sigma b))) →
      (B.card : ℝ) ≤ Y * Real.exp ((-k + error k t) * scale t) := by
  filter_upwards [shiftedPrimeMoment, eta_eventually_admissible,
    eventually_gt_atTop (1 : ℝ)] with t htM hteta ht
  intro Y B hY hYX hB
  let P := B.biUnion Nat.primeFactors
  have hP : ∀ b ∈ B, b.primeFactors ⊆ P := by
    intro b hb q hq
    exact Finset.mem_biUnion.mpr ⟨b, hb, hq⟩
  have hPprime : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨b, hb, hqb⟩ := Finset.mem_biUnion.mp hq
    exact Nat.prime_of_mem_primeFactors hqb
  have hd : 0 < delta t := by unfold delta; positivity
  have hRK := weightedSigmaRankinFinite (Real.exp_pos t) B P Y
    (Real.exp (k * Real.exp t)) (eta t) (delta t) hY
    (Real.exp_pos _) hteta.1 hd (fun b hb => ⟨(hB b hb).1,
      (hB b hb).2.1, by
        have hh := Real.exp_lt_exp.mpr (hB b hb).2.2
        rwa [Real.exp_log (H_pos (Real.exp_pos t) _)] at hh⟩) hP
  have hlogY : Real.log Y ≤ Real.exp t + t := by
    have hh := Real.log_le_log hY hYX
    simpa only [Real.log_exp] using hh
  have hYpow : Y ^ (1 + delta t) = Y * Real.exp (Real.log Y / t) := by
    rw [Real.rpow_add hY, Real.rpow_one, Real.rpow_def_of_pos hY]
    congr 2
    unfold delta
    ring
  have hKpow : (Real.exp (k * Real.exp t)) ^ (-eta t) =
      Real.exp (-k * Real.exp t * eta t) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  rw [hYpow, hKpow] at hRK
  have hm := htM P hPprime
  calc
    (B.card : ℝ) ≤ Y * Real.exp (Real.log Y / t) *
        Real.exp (-k * Real.exp t * eta t) *
        Real.exp (∑ q ∈ P, H (Real.exp t) (q + 1) ^ eta t /
          (q : ℝ) ^ (1 + delta t)) := hRK
    _ = Y * Real.exp (Real.log Y / t - k * Real.exp t * eta t +
        ∑ q ∈ P, H (Real.exp t) (q + 1) ^ eta t /
          (q : ℝ) ^ (1 + delta t)) := by
      rw [mul_assoc Y, ← Real.exp_add, mul_assoc Y, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Y * Real.exp ((Real.exp t + t) / t - k * Real.exp t * eta t +
        3 * Real.exp (t / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hY.le
      apply Real.exp_le_exp.mpr
      have hh := div_le_div_of_nonneg_right hlogY (by linarith : 0 ≤ t)
      linarith
    _ = _ := by rw [exponentIdentity ht]

noncomputable def exceptionalSet (k x Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Y⌋₊ + 1)).filter (fun b => Squarefree b ∧
    k * Real.log x < Real.log (smallPart (Real.log x) (sigma b)) +
      Real.log (Real.log x) * (roughOmega (Real.log x) (sigma b) : ℝ))

noncomputable def errorX (k x : ℝ) : ℝ := error k (Real.log (Real.log x))

theorem errorX_tendsto (k : ℝ) : Tendsto (errorX k) atTop (𝓝 0) :=
  (error_tendsto k).comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

theorem technicalLemma (k : ℝ) : ∀ᶠ x : ℝ in atTop,
    ∀ Y : ℝ, 1 ≤ Y → Y ≤ x * Real.log x →
      ((exceptionalSet k x Y).card : ℝ) ≤
        Y * L x ^ (-k + errorX k x) := by
  have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [htend.eventually (finiteExceptionalBound k),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  intro Y hY hYX
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have he : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log hlogx
  have hupper : x * Real.log x =
      Real.exp (Real.exp (Real.log (Real.log x)) + Real.log (Real.log x)) := by
    rw [he, Real.exp_add, Real.exp_log hx0, Real.exp_log hlogx]
  have hs : scale (Real.log (Real.log x)) = S x := by
    unfold scale S
    rw [he]
  have hbound := hx Y (exceptionalSet k x Y) (by linarith) (by rwa [← hupper])
  have hB : ∀ b ∈ exceptionalSet k x Y,
      Squarefree b ∧ (b : ℝ) ≤ Y ∧
        k * Real.exp (Real.log (Real.log x)) <
          Real.log (H (Real.exp (Real.log (Real.log x))) (sigma b)) := by
    intro b hb
    simp only [exceptionalSet, Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨hb.2.1, ?_, ?_⟩
    · exact (Nat.cast_le.mpr (by omega : b ≤ ⌊Y⌋₊)).trans (Nat.floor_le (by linarith))
    · rw [he, log_H hlogx]
      exact hb.2.2
  have hh := hbound hB
  rw [hs] at hh
  unfold L
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  convert hh using 1 <;> unfold errorX <;> ring

#print axioms errorX_tendsto
#print axioms technicalLemma
#print axioms finiteExceptionalBound
#print axioms shiftedPrimeMoment
end AmicableTechnical


end


/- TechnicalExceptionalCount -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableTechnical
open AmicableManuscript AmicableWeight Filter
open scoped Topology BigOperators

theorem exceptionalMultiples (k : ℝ) : ∀ᶠ x : ℝ in atTop,
    ∀ F : Finset ℕ,
      (∀ n ∈ F, 0 < n ∧ (n : ℝ) ≤ x * Real.log x ∧ ∃ b : ℕ, b ∣ n ∧ Squarefree b ∧
        k * Real.log x < Real.log (smallPart (Real.log x) (sigma b)) +
          Real.log (Real.log x) * (roughOmega (Real.log x) (sigma b) : ℝ)) →
      (F.card : ℝ) ≤ (x * Real.log x) *
        (2 * L x ^ (-k + errorX k x) * (⌊Real.log ⌊x * Real.log x⌋₊ / Real.log 2⌋₊ + 1 : ℕ)) := by
  classical
  filter_upwards [technicalLemma k, eventually_gt_atTop (3 : ℝ)] with x hx hx3
  intro F hF
  let X := x * Real.log x
  let N := ⌊X⌋₊
  let D := exceptionalSet k x X
  let E := L x ^ (-k + errorX k x)
  have hX : 1 ≤ X := by
    have hlog : 1 < Real.log x := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans hx3)
    dsimp [X]; nlinarith
  have hE : 0 ≤ E := Real.rpow_nonneg (Real.exp_pos _).le _
  have hD : ∀ b ∈ D, 0 < b ∧ b ≤ N := by
    intro b hb
    obtain ⟨hbN, hbsf, _⟩ := Finset.mem_filter.mp hb
    exact ⟨Nat.pos_of_ne_zero hbsf.ne_zero, Nat.le_of_lt_succ (Finset.mem_range.mp hbN)⟩
  have hrec := AmicablePartialSummation.reciprocalFromCount D N E hE hD (by
    intro T hT
    by_cases hTN : T ≤ N
    · have hTX : (T : ℝ) ≤ X := (by exact_mod_cast hTN : (T : ℝ) ≤ N).trans (Nat.floor_le (by linarith))
      have hsub : D.filter (· ≤ T) ⊆ exceptionalSet k x T := by
        intro b hb
        obtain ⟨hbD, hbT⟩ := Finset.mem_filter.mp hb
        obtain ⟨_, hbad⟩ := Finset.mem_filter.mp hbD
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le hbT), hbad⟩
      have hc : ((D.filter (· ≤ T)).card : ℝ) ≤ (exceptionalSet k x T).card := Nat.cast_le.mpr (Finset.card_le_card hsub)
      exact hc.trans (by simpa [E, mul_comm] using hx T (by exact_mod_cast hT) hTX)
    · have hsub : D.filter (· ≤ T) ⊆ D := Finset.filter_subset _ _
      have hN1 : 1 ≤ N := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X by simpa using hX)
      have hDN : D = exceptionalSet k x N := by
        ext b
        simp only [D, exceptionalSet, Nat.floor_natCast, N]
      have hc := hx N (by exact_mod_cast hN1) (Nat.floor_le (by linarith : 0 ≤ X))
      rw [← hDN] at hc
      have hh : (N : ℝ) ≤ T := by exact_mod_cast (le_of_not_ge hTN)
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (hc.trans (by simpa [E, mul_comm] using mul_le_mul_of_nonneg_right hh hE)))
  have hmult := AmicableGcdCounting.divisorMultipleFamilyCount F D N (fun b hb => (hD b hb).1) (by
    intro n hn
    obtain ⟨hn0, hnX, b, hbn, hbsf, hbad⟩ := hF n hn
    refine ⟨hn0, Nat.le_floor hnX, b, ?_, hbn⟩
    have hbX : (b : ℝ) ≤ X := (by exact_mod_cast Nat.le_of_dvd hn0 hbn : (b : ℝ) ≤ n).trans hnX
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hbX)), hbsf, hbad⟩)
  exact hmult.trans (mul_le_mul (Nat.floor_le (by linarith : 0 ≤ X)) hrec
    (Finset.sum_nonneg (fun _ _ => by positivity)) (by linarith))

#print axioms exceptionalMultiples
end AmicableTechnical


end


/- LogarithmicFactors -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableScale
open AmicableManuscript Filter
open scoped Topology

theorem constantLogPowerL (C k : ℝ) (hC : 0 ≤ C) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ k ≤ L x ^ a := by
  have htL : Tendsto L atTop atTop := Real.tendsto_exp_atTop.comp S_tendsto
  filter_upwards [log_power_L_subpower k (show 0 < a / 2 by positivity),
    ((tendsto_rpow_atTop (show 0 < a / 2 by positivity)).comp htL).eventually (eventually_ge_atTop C)]
      with x hx hCbound
  change C ≤ L x ^ (a / 2) at hCbound
  have hL0 : 0 < L x := Real.exp_pos (S x)
  calc
    C * (Real.log x) ^ k ≤ C * L x ^ (a / 2) := mul_le_mul_of_nonneg_left hx hC
    _ ≤ L x ^ (a / 2) * L x ^ (a / 2) := mul_le_mul_of_nonneg_right hCbound (Real.rpow_nonneg hL0.le _)
    _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring

theorem dyadicLogBound {M : ℕ} {x : ℝ} (hM : 1 ≤ M) (hx : 1 ≤ Real.log x)
    (hMx : (M : ℝ) ≤ x ^ 2) (hx0 : 0 < x) :
    2 * (⌊Real.log M / Real.log 2⌋₊ + 1 : ℕ) ≤ (4 / Real.log 2 + 2) * (1 + Real.log x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log x := by
    have hh := Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hMx
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hf := Nat.floor_le (div_nonneg hlogM0 hlog2.le)
  have hh := div_le_div_of_nonneg_right hlogM hlog2.le
  have hi : 0 < 1 / Real.log 2 := one_div_pos.mpr hlog2
  push_cast
  simp only [div_eq_mul_inv, one_mul] at hf hh hi ⊢
  nlinarith

theorem logarithmicFactorL {a : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop,
    Real.log x * (2 * (⌊Real.log ⌊x * Real.log x⌋₊ / Real.log 2⌋₊ + 1 : ℕ)) ≤ L x ^ a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ 2 * (4 / Real.log 2 + 2) := by positivity
  filter_upwards [constantLogPowerL (2 * (4 / Real.log 2 + 2)) 2 hC ha,
    eventually_gt_atTop (3 : ℝ)] with x hx hx3
  have hx0 : 0 < x := by linarith
  have hlog : 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans hx3)
  have hX0 : 0 ≤ x * Real.log x := by positivity
  have hM : 1 ≤ ⌊x * Real.log x⌋₊ := Nat.le_floor (by norm_num; nlinarith)
  have hMx : (⌊x * Real.log x⌋₊ : ℝ) ≤ x ^ 2 := by
    have hh := Nat.floor_le hX0
    have hlogx := Real.log_le_sub_one_of_pos hx0
    nlinarith
  have hd := dyadicLogBound hM hlog.le hMx hx0
  have hh := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ Real.log x)
  have hcoef : 0 < 4 / Real.log 2 + 2 := by positivity
  have hmid : Real.log x * ((4 / Real.log 2 + 2) * (1 + Real.log x)) ≤
      2 * (4 / Real.log 2 + 2) * (Real.log x) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hprod := mul_nonneg hcoef.le (show 0 ≤ (Real.log x) ^ 2 - Real.log x by nlinarith)
    nlinarith
  exact hh.trans (hmid.trans hx)

#print axioms constantLogPowerL
#print axioms dyadicLogBound
#print axioms logarithmicFactorL
end AmicableScale

namespace AmicableTechnical
open AmicableManuscript AmicableWeight Filter
open scoped Topology

theorem exceptionalMultiplesSaving (k c : ℝ) (hc : c < k) : ∀ᶠ x : ℝ in atTop,
    ∀ F : Finset ℕ,
      (∀ n ∈ F, 0 < n ∧ (n : ℝ) ≤ x * Real.log x ∧ ∃ b : ℕ, b ∣ n ∧ Squarefree b ∧
        k * Real.log x < Real.log (smallPart (Real.log x) (sigma b)) +
          Real.log (Real.log x) * (roughOmega (Real.log x) (sigma b) : ℝ)) →
      (F.card : ℝ) ≤ x * L x ^ (-c) := by
  filter_upwards [exceptionalMultiples k,
    AmicableScale.logarithmicFactorL (show 0 < (k - c) / 2 by linarith),
    (errorX_tendsto k).eventually (gt_mem_nhds (show 0 < (k - c) / 2 by linarith)),
    AmicableScale.S_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_gt_atTop (1 : ℝ)] with x hx hlog herr hS hx1
  intro F hF
  have hL : 1 ≤ L x := Real.one_le_exp_iff.mpr hS
  have hL0 : 0 < L x := Real.exp_pos _
  have hp := Real.rpow_le_rpow_of_exponent_le hL (show -k + errorX k x + (k - c) / 2 ≤ -c by linarith)
  have hh := hx F hF
  calc
    (F.card : ℝ) ≤ x * (Real.log x * (2 * (⌊Real.log ⌊x * Real.log x⌋₊ / Real.log 2⌋₊ + 1 : ℕ))) *
        L x ^ (-k + errorX k x) := by convert hh using 1 <;> ring
    _ ≤ x * L x ^ ((k - c) / 2) * L x ^ (-k + errorX k x) := by gcongr
    _ = x * L x ^ (-k + errorX k x + (k - c) / 2) := by
      rw [mul_assoc, ← Real.rpow_add hL0]; congr 2; ring
    _ ≤ x * L x ^ (-c) := mul_le_mul_of_nonneg_left hp (by linarith)

#print axioms exceptionalMultiplesSaving
end AmicableTechnical


end


/- SigmaBounds -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaBounds
open AmicableManuscript
open scoped BigOperators

theorem primePowerRatio (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range (e + 1), (p : ℝ) ^ i) / (p : ℝ) ^ e ≤
      (1 - (1 : ℝ) / p)⁻¹ := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hden : 0 < 1 - (1 : ℝ) / p := by
    have hh := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hpR
    simp only [one_div_one, one_div] at hh
    simpa only [one_div, inv_one] using sub_pos.mpr hh
  apply (div_le_iff₀ (pow_pos (by linarith) e)).mpr
  rw [mul_comm ((1 - (1 : ℝ) / p)⁻¹), ← div_eq_mul_inv]
  apply (le_div_iff₀ hden).mpr
  have hh := geom_sum_mul (p : ℝ) (e + 1)
  rw [pow_succ] at hh
  have heq : (∑ i ∈ Finset.range (e + 1), (p : ℝ) ^ i) * (1 - 1 / (p : ℝ)) =
      (p : ℝ) ^ e - 1 / p := by
    field_simp
    nlinarith
  rw [heq]
  linarith [one_div_nonneg.mpr (show (0 : ℝ) ≤ p by positivity)]

theorem sigmaRatioEuler {n : ℕ} (hn : 0 < n) :
    (sigma n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / p)⁻¹ := by
  have hnprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have hh := Nat.prod_factorization_pow_eq_self hn.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using (congrArg (fun n : ℕ => (n : ℝ)) hh).symm
  have hsprod : (sigma n : ℝ) = ∏ p ∈ n.primeFactors,
      ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℝ) ^ i := by
    simp only [sigma, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne',
      mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  rw [hsprod, hnprod, ← Finset.prod_div_distrib]
  exact Finset.prod_le_prod₀ (by intros; positivity)
    (fun p hp => primePowerRatio p _ (Nat.prime_of_mem_primeFactors hp).two_le)

theorem primeFactorCard {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have hh : 2 ^ n.primeFactors.card ≤ n := calc
    _ = ∏ _ ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hhR : (2 : ℝ) ^ n.primeFactors.card ≤ n := by exact_mod_cast hh
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n.primeFactors.card) hhR
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog

theorem primeFactorReciprocals : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ Real.log (n : ℝ) →
    ∑ p ∈ n.primeFactors, (1 : ℝ) / p ≤ Real.log (Real.log (Real.log n)) + C := by
  classical
  obtain ⟨C, hC⟩ := AmicableAnalytic.finiteMertens
  refine ⟨C + 1 / Real.log 2, ?_⟩
  intro n hn
  have hnpos : 0 < n := by
    by_contra h
    have heq : n = 0 := by omega
    norm_num [heq] at hn
  let P := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.log n)
  let Q := n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.log n)
  have hsmall := hC (Real.log n) P hn (by
    intro p hp
    obtain ⟨hp, hple⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, hple⟩)
  have hlarge : ∑ p ∈ Q, (1 : ℝ) / p ≤ 1 / Real.log 2 := by
    calc
      _ ≤ ∑ _ ∈ Q, (1 : ℝ) / Real.log n := Finset.sum_le_sum (by
        intro p hp
        exact one_div_le_one_div_of_le (by linarith) (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hp).2)))
      _ = (Q.card : ℝ) / Real.log n := by simp [div_eq_mul_inv]
      _ ≤ (n.primeFactors.card : ℝ) / Real.log n := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by linarith)
      _ ≤ (Real.log n / Real.log 2) / Real.log n :=
        div_le_div_of_nonneg_right (primeFactorCard hnpos) (by linarith)
      _ = _ := by field_simp
  have hsplit := Finset.sum_filter_add_sum_filter_not n.primeFactors
    (fun p : ℕ => (p : ℝ) ≤ Real.log n) (fun p => (1 : ℝ) / p)
  dsimp [P, Q] at hsmall hlarge
  linarith

#print axioms primePowerRatio
#print axioms sigmaRatioEuler
#print axioms primeFactorCard
#print axioms primeFactorReciprocals
end AmicableSigmaBounds


namespace AmicableSigmaBounds
open AmicableManuscript

theorem primeReciprocalSquares (P : Finset ℕ) :
    ∑ p ∈ P, ((1 : ℝ) / p) ^ 2 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ)) := by
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have heq : ∀ n : ℕ, ((1 : ℝ) / n) ^ 2 = (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
    simp [one_div, inv_pow]
  simp_rw [heq]
  exact hsum.sum_le_tsum P (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem sigmaLogLogLarge : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ Real.log (n : ℝ) →
    (sigma n : ℝ) ≤ C * n * Real.log (Real.log n) := by
  obtain ⟨C, hC⟩ := primeFactorReciprocals
  let T := ∑' n : ℕ, (n : ℝ) ^ (-(2 : ℝ))
  refine ⟨Real.exp (C + 2 * T), Real.exp_pos _, ?_⟩
  intro n hn
  have hnpos : 0 < n := by
    by_contra h
    have heq : n = 0 := by omega
    norm_num [heq] at hn
  have hh := AmicableGeometric.finiteGeometricBound n.primeFactors (fun p : ℕ => (1 : ℝ) / p)
    (1 / 2) (Real.log (Real.log (Real.log n)) + C) T (by norm_num) (by
      intro p hp
      constructor
      · positivity
      · exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le))
    (hC n hn) (primeReciprocalSquares _)
  have hbound := (sigmaRatioEuler hnpos).trans hh
  have heq : Real.exp (Real.log (Real.log (Real.log n)) + C + T / (1 - 1 / 2)) =
      Real.exp (C + 2 * T) * Real.log (Real.log n) := by
    rw [show Real.log (Real.log (Real.log n)) + C + T / (1 - 1 / 2) =
      (C + 2 * T) + Real.log (Real.log (Real.log n)) by ring, Real.exp_add,
      Real.exp_log (Real.log_pos (by linarith))]
  rw [heq] at hbound
  have hh' := (div_le_iff₀ (show (0 : ℝ) < n by exact_mod_cast hnpos)).mp hbound
  nlinarith

theorem sigmaLogLog : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (sigma n : ℝ) ≤ C * n * Real.log (Real.log (3 * n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := sigmaLogLogLarge
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    have hh := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
    simpa only [Real.log_exp] using hh
  have hll3 : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3
  let D := C + Real.exp 2 / Real.log (Real.log (3 : ℝ))
  have hCD : C ≤ D := by
    dsimp [D]
    linarith [div_pos (Real.exp_pos (2 : ℝ)) hll3]
  have hD : 0 < D := lt_of_lt_of_le hC hCD
  refine ⟨D, hD, ?_⟩
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp [sigma]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
  have hnpos : (0 : ℝ) < n := by linarith
  have hll : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (3 * n : ℝ)) := by
    apply Real.log_le_log (by linarith)
    exact Real.log_le_log (by norm_num) (by linarith)
  by_cases hn : 2 ≤ Real.log (n : ℝ)
  · have hmono : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (3 * n : ℝ)) := by
      apply Real.log_le_log (by linarith)
      exact Real.log_le_log hnpos (by linarith)
    exact (hbound n hn).trans (mul_le_mul (mul_le_mul_of_nonneg_right hCD hnpos.le)
      hmono (Real.log_pos (by linarith)).le (by positivity))
  · have hnexp : (n : ℝ) ≤ Real.exp 2 := by
      rw [← Real.exp_log hnpos]
      exact Real.exp_le_exp.mpr (le_of_not_ge hn)
    have hcrude : (sigma n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n
    have hDlog : Real.exp 2 ≤ D * Real.log (Real.log (3 : ℝ)) := by
      dsimp [D]
      field_simp
      nlinarith
    calc
      _ ≤ (n : ℝ) ^ 2 := hcrude
      _ ≤ n * Real.exp 2 := by nlinarith
      _ ≤ n * (D * Real.log (Real.log (3 : ℝ))) := mul_le_mul_of_nonneg_left hDlog hnpos.le
      _ ≤ D * n * Real.log (Real.log (3 * n : ℝ)) := by
        simpa only [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left hll (mul_nonneg hnpos.le hD.le)

#print axioms primeReciprocalSquares
#print axioms sigmaLogLogLarge
#print axioms sigmaLogLog
end AmicableSigmaBounds


end


/- StructuralParameters -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

theorem X_tendsto : Tendsto (fun x : ℝ => x * Real.log x) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop

theorem sigmaBelowX : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ x →
    (sigma n : ℝ) ≤ x * Real.log x := by
  obtain ⟨C,hC,hbound⟩ := AmicableSigmaBounds.sigmaLogLog
  have hll : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hi : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hlim : Tendsto (fun x : ℝ => C * (Real.log 2 + Real.log (Real.log x)) / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, add_mul, mul_add, mul_assoc] using ((hi.const_mul (Real.log 2)).add hll).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (3 : ℝ)] with x hxlim hx
  intro n hn
  by_cases hn0 : n = 0
  · simp only [hn0, sigma]
    simpa using mul_nonneg (show 0 ≤ x by linarith) (Real.log_nonneg (show 1 ≤ x by linarith))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hboundlog : Real.log (Real.log (3 * (n : ℝ))) ≤ Real.log 2 + Real.log (Real.log x) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hlogn : 0 < Real.log (3 * (n : ℝ)) := Real.log_pos (by linarith)
    have hnx : 3 * (n : ℝ) ≤ x ^ 2 := by nlinarith
    have hh := Real.log_le_log (by positivity : 0 < 3 * (n : ℝ)) hnx
    rw [Real.log_pow] at hh
    have hhh := Real.log_le_log hlogn hh
    norm_num only [Nat.cast_ofNat] at hhh
    simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hlogx.ne'] using hhh
  have hcoef : C * (Real.log 2 + Real.log (Real.log x)) ≤ Real.log x :=
    by simpa only [one_mul] using ((div_lt_iff₀ hlogx).mp hxlim).le
  calc
    (sigma n : ℝ) ≤ C * n * Real.log (Real.log (3 * (n : ℝ))) := hbound n
    _ ≤ C * n * (Real.log 2 + Real.log (Real.log x)) := by gcongr
    _ ≤ (n : ℝ) * Real.log x := by nlinarith [mul_le_mul_of_nonneg_left hcoef hnpos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hlogx.le

theorem partnerBelowX : ∀ᶠ x : ℝ in atTop, ∀ n n' : ℕ, Amicable n n' →
    (n : ℝ) ≤ x → (n : ℝ) ≤ x * Real.log x ∧ (n' : ℝ) ≤ x * Real.log x := by
  filter_upwards [sigmaBelowX, eventually_gt_atTop (Real.exp 1)] with x hx hxlarge
  intro n n' hpair hn
  have hlog : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 1) hxlarge
    simpa using hh
  have hx0 : 0 < x := (Real.exp_pos 1).trans hxlarge
  constructor
  · nlinarith
  · have hsig := hx n hn
    have hh := (amicable_sigma hpair).1
    have hle : n' ≤ sigma n := by omega
    exact (by exact_mod_cast hle : (n' : ℝ) ≤ sigma n).trans hsig

theorem pollackThreshold {rho : ℝ} (hrho : 0 < rho) : ∀ᶠ x : ℝ in atTop,
    Real.exp ((Real.log (Real.log (x * Real.log x))) ^ (1 / 2 : ℝ)) < L x ^ (1 / (2 * rho)) := by
  have hC : 0 < 1 / (2 * rho) := by positivity
  filter_upwards [AmicableScale.constantLogPowerL 4 1 (by norm_num) hC,
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp X_tendsto).eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (Real.exp 2)] with x hL ht1 hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 2 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 2) hx
    simpa using hh
  have hlogX : Real.log (x * Real.log x) ≤ 2 * Real.log x := by
    rw [Real.log_mul hx0.ne' (by linarith : Real.log x ≠ 0)]
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)
    linarith
  have hlogXlo : 2 < Real.log (x * Real.log x) := by
    have hh := Real.log_le_log hx0 (show x ≤ x * Real.log x by nlinarith)
    linarith
  have hsqrt : (Real.log (Real.log (x * Real.log x))) ^ (1 / 2 : ℝ) ≤
      Real.log (Real.log (x * Real.log x)) := by
    calc
      _ ≤ (Real.log (Real.log (x * Real.log x))) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      _ = _ := Real.rpow_one _
  have hexp := Real.exp_le_exp.mpr hsqrt
  rw [Real.exp_log (by linarith : 0 < Real.log (x * Real.log x))] at hexp
  have hlogpow : 4 * Real.log x ≤ L x ^ (1 / (2 * rho)) := by simpa only [Real.rpow_one] using hL
  exact (hexp.trans hlogX).trans_lt ((mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ) < 4)
    (by linarith : 0 < Real.log x)).trans_le hlogpow)

#print axioms pollackThreshold
#print axioms sigmaBelowX
#print axioms partnerBelowX
end AmicableStructure


end


/- StructuralExceptional -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript AmicableSquarefull Filter
open scoped Topology

def BasicGood (x rho : ℝ) (n : ℕ) : Prop :=
  x * Real.log x / L x ^ (1 / 2 : ℝ) < (n : ℝ) ∧
  (Nat.gcd n (sigma n) : ℝ) ≤ L x ^ (1 / (2 * rho)) ∧
  ∀ q : ℕ, Squarefull q → q ∣ n → (q : ℝ) ≤ L x

theorem basicExceptional : ∃ rho : ℝ, 0 < rho ∧ ∀ c : ℝ, c < 1 / 2 →
    ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
      (∀ n ∈ F, 0 < n ∧ (n : ℝ) ≤ x * Real.log x ∧ ¬ BasicGood x rho n) →
      (F.card : ℝ) ≤ x * L x ^ (-c) := by
  classical
  obtain ⟨rho,hrho,hpol⟩ := AmicablePollack.pollack (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨rho,hrho,?_⟩
  intro c hc
  let K := 2 + |tailConstant|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  filter_upwards [X_tendsto.eventually hpol, pollackThreshold hrho,
    AmicableScale.constantLogPowerL K 1 hK (show 0 < 1 / 2 - c by linarith),
    eventually_gt_atTop (1 : ℝ)] with x hpoll hthreshold hlog hx
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx
  have hX0 : 0 ≤ x * Real.log x := by positivity
  have hL0 : 0 < L x := Real.exp_pos _
  let T := x * Real.log x / L x ^ (1 / 2 : ℝ)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  intro F hF
  let P := fun n : ℕ => (n : ℝ) ≤ T
  let Q := fun n : ℕ => L x ^ (1 / (2 * rho)) < (Nat.gcd n (sigma n) : ℝ)
  let F1 := F.filter P
  let F2 := (F.filter (fun n => ¬ P n)).filter Q
  let F3 := (F.filter (fun n => ¬ P n)).filter (fun n => ¬ Q n)
  have h1 : (F1.card : ℝ) ≤ T := positiveCardBound F1 hT (by
    intro n hn
    exact ⟨(hF n (Finset.mem_filter.mp hn).1).1,(Finset.mem_filter.mp hn).2⟩)
  have h2 : (F2.card : ℝ) ≤ T := by
    have hh := hpoll (L x ^ (1 / (2 * rho))) hthreshold F2 (by
      intro n hn
      obtain ⟨hnrest,hnQ⟩ := Finset.mem_filter.mp hn
      have hnF := (Finset.mem_filter.mp hnrest).1
      exact ⟨(hF n hnF).1,(hF n hnF).2.1,hnQ⟩)
    have heq : (L x ^ (1 / (2 * rho))) ^ rho = L x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      field_simp
    simpa only [heq] using hh
  have h3 : (F3.card : ℝ) ≤ |tailConstant| * T := by
    have hh := largeSquarefullDivisorCount F3 ⌊x * Real.log x⌋₊ hL0 (by
      intro n hn
      obtain ⟨hnrest,hnQ⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnF,hnP⟩ := Finset.mem_filter.mp hnrest
      have hf := hF n hnF
      refine ⟨hf.1,Nat.le_floor hf.2.1,?_⟩
      have hfail : ¬ ∀ q : ℕ, Squarefull q → q ∣ n → (q : ℝ) ≤ L x := by
        intro hfull
        exact hf.2.2 ⟨lt_of_not_ge hnP,le_of_not_gt hnQ,hfull⟩
      push_neg at hfail
      exact hfail)
    calc
      (F3.card : ℝ) ≤ (⌊x * Real.log x⌋₊ : ℝ) * tailConstant * L x ^ (-(1 / 2 : ℝ)) := hh
      _ ≤ (x * Real.log x) * |tailConstant| * L x ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (Nat.floor_le hX0) (abs_nonneg _))
      _ = |tailConstant| * T := by dsimp [T]; rw [Real.rpow_neg hL0.le]; ring
  have hcard : F.card = F1.card + F2.card + F3.card := by
    have hh1 := Finset.card_filter_add_card_filter_not (s := F) P
    have hh2 := Finset.card_filter_add_card_filter_not (s := F.filter (fun n => ¬ P n)) Q
    dsimp [F1,F2,F3]
    omega
  have hsum : (F.card : ℝ) ≤ K * T := by rw [hcard]; push_cast; dsimp [K]; nlinarith
  have hlog' : K * Real.log x ≤ L x ^ (1 / 2 - c) := by simpa only [Real.rpow_one] using hlog
  calc
    (F.card : ℝ) ≤ K * T := hsum
    _ = x * (K * Real.log x) / L x ^ (1 / 2 : ℝ) := by dsimp [T]; ring
    _ ≤ x * L x ^ (1 / 2 - c) / L x ^ (1 / 2 : ℝ) := by gcongr
    _ = x * L x ^ (-c) := by rw [mul_div_assoc, ← Real.rpow_sub hL0]; congr 2; ring

#print axioms basicExceptional
end AmicableStructure

end


/- StructuralFactorization -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript AmicableSquarefull

/-- The manuscript's squarefree unitary factor, after removing shared primes. -/
theorem structuralFactorization {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') :
    ∃ a B b : ℕ, n = B * a ∧ Squarefree a ∧ a.Coprime B ∧ a.Coprime n' ∧
      Squarefull b ∧ b ∣ n ∧ B ≤ b * Nat.gcd n n' := by
  obtain ⟨a0, b, hnab, ha0, hb, hab⟩ := squarefreeSquarefullDecomposition n hn
  let c := Nat.gcd a0 n'
  let a := a0 / c
  have hca : c ∣ a0 := Nat.gcd_dvd_left _ _
  have hac : a * c = a0 := Nat.div_mul_cancel hca
  have had : a ∣ a0 := Nat.div_dvd_of_dvd hca
  have ha : Squarefree a := ha0.squarefree_of_dvd had
  have hacop : a.Coprime c := Nat.coprime_of_squarefree_mul (hac ▸ ha0)
  have habcop : a.Coprime b := hab.of_dvd_left had
  refine ⟨a, b * c, b, ?_, ha, habcop.mul_right hacop, ?_, hb, ?_, ?_⟩
  · rw [hnab, ← hac]; ring
  · exact Nat.coprime_div_gcd_of_squarefree ha0
  · rw [hnab]; exact dvd_mul_left _ _
  · apply Nat.mul_le_mul_left
    apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn)
    apply Nat.dvd_gcd
    · exact hca.trans (hnab ▸ dvd_mul_right _ _)
    · exact Nat.gcd_dvd_right _ _

theorem boundedStructuralFactorization {n n' : ℕ} {H G : ℝ}
    (hn : 0 < n) (hn' : 0 < n')
    (hfull : ∀ b : ℕ, Squarefull b → b ∣ n → (b : ℝ) ≤ H)
    (hg : (Nat.gcd n n' : ℝ) ≤ G) :
    ∃ a B : ℕ, n = B * a ∧ Squarefree a ∧ a.Coprime B ∧ a.Coprime n' ∧
      (B : ℝ) ≤ H * G := by
  obtain ⟨a, B, b, hnB, ha, hab, han', hb, hbn, hB⟩ := structuralFactorization hn hn'
  refine ⟨a, B, hnB, ha, hab, han', ?_⟩
  have hcast : (B : ℝ) ≤ (b : ℝ) * (Nat.gcd n n' : ℝ) := by exact_mod_cast hB
  exact hcast.trans (mul_le_mul (hfull b hb hbn) hg (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) (hfull b hb hbn)))

/-- Involutivity converts a bound for exceptional members into a bound for pairs. -/
theorem amicablePartnerInjective (F : Finset ℕ)
    (hF : ∀ n ∈ F, ∃ n', Amicable n n') : Set.InjOn s F := by
  intro n hn m hm heq
  obtain ⟨n', hn'⟩ := hF n hn
  obtain ⟨m', hm'⟩ := hF m hm
  have hsn : s (s n) = n := by rw [hn'.2.2.2.1]; exact hn'.2.2.2.2
  have hsm : s (s m) = m := by rw [hm'.2.2.2.1]; exact hm'.2.2.2.2
  rw [← hsn, heq, hsm]

#print axioms structuralFactorization
#print axioms boundedStructuralFactorization
#print axioms amicablePartnerInjective
end AmicableStructure

end


/- UnitaryFactors -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript

theorem unitarySquarefreeDivisor {n B a R : ℕ} (hn : n = B * a)
    (hsf : Squarefree a) (hBA : B.Coprime a) (hRa : R ∣ a) :
    ∃ m : ℕ, n = m * R ∧ m.Coprime R ∧ sigma R ∣ sigma n := by
  let m := B * (a / R)
  have heq : n = m * R := by dsimp [m]; rw [mul_assoc, Nat.div_mul_cancel hRa, hn]
  have hcop : m.Coprime R := (hBA.of_dvd_right hRa).mul_left
    (Nat.coprime_of_squarefree_mul (show Squarefree (a / R * R) by rw [Nat.div_mul_cancel hRa]; exact hsf))
  refine ⟨m, heq, hcop, ?_⟩
  rw [heq, sigma_mul hcop]
  exact dvd_mul_left _ _

theorem primeUnitaryFactor {n B a p : ℕ} (hn : n = B * a)
    (hsf : Squarefree a) (hBA : B.Coprime a) (hp : p.Prime) (hpa : p ∣ a) :
    ∃ m : ℕ, n = p * m ∧ p.Coprime m ∧ p + 1 ∣ sigma n := by
  obtain ⟨m, heq, hcop, hsig⟩ := unitarySquarefreeDivisor hn hsf hBA hpa
  rw [sigma_prime hp] at hsig
  exact ⟨m, by simpa only [mul_comm] using heq, hcop.symm, hsig⟩

theorem maxPrimesDistinct {a a' : ℕ} (ha : 1 < a) (ha' : 1 < a')
    (hcop : a.Coprime a') : a.maxPrimeFac ≠ a'.maxPrimeFac := by
  intro heq
  have hp := Nat.prime_maxPrimeFac_of_one_lt ha
  have hdiv : a.maxPrimeFac ∣ Nat.gcd a a' :=
    Nat.dvd_gcd Nat.maxPrimeFac_dvd (heq ▸ Nat.maxPrimeFac_dvd)
  rw [hcop.gcd_eq_one] at hdiv
  exact hp.not_dvd_one hdiv

#print axioms unitarySquarefreeDivisor
#print axioms primeUnitaryFactor
#print axioms maxPrimesDistinct
end AmicableStructure

end


/- SigmaUniform -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaBounds
open AmicableManuscript Filter
open scoped Topology

theorem sigmaUniformRatio {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ x * Real.log x →
      (sigma n : ℝ) ≤ (n : ℝ) * x ^ e := by
  obtain ⟨C, hC, hbound⟩ := sigmaLogLog
  filter_upwards [AmicableAbsorption.constantLogAbsorb (3 * C) he,
    eventually_ge_atTop (3 : ℝ)] with x hxC hx
  intro n hn
  by_cases hn0 : n = 0
  · simp [hn0, sigma]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn0)
  have hx0 : 0 < x := by linarith
  have hn0R : (0 : ℝ) < n := by linarith
  have hlog3n : 0 < Real.log (3 * (n : ℝ)) := Real.log_pos (by linarith)
  have hll : Real.log (Real.log (3 * (n : ℝ))) ≤ Real.log (3 * (n : ℝ)) :=
    (Real.log_le_sub_one_of_pos hlog3n).trans (by linarith)
  have hnxx : (n : ℝ) ≤ x ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos hx0
    nlinarith
  have hlog : Real.log (3 * (n : ℝ)) ≤ 3 * Real.log x := by
    have hh := Real.log_le_log (by positivity : 0 < 3 * (n : ℝ))
      (show 3 * (n : ℝ) ≤ 3 * x ^ 2 by nlinarith)
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx0.ne'), Real.log_pow] at hh
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    norm_num at hh
    linarith
  calc
    (sigma n : ℝ) ≤ C * n * Real.log (Real.log (3 * (n : ℝ))) := hbound n
    _ ≤ C * n * (3 * Real.log x) := mul_le_mul_of_nonneg_left (hll.trans hlog) (by positivity)
    _ ≤ (n : ℝ) * x ^ e := by
      have hh := mul_le_mul_of_nonneg_left hxC hn0R.le
      nlinarith

/-- The determinant estimate used in both reconstruction arguments. -/
theorem determinantUniform {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, ∀ (R1 R2 : ℕ) (U : ℝ),
      0 < U → (R1 : ℝ) ≤ U → (R2 : ℝ) ≤ U → U ≤ x * Real.log x →
      |(sigma R1 : ℤ) * (R2 : ℤ) - (sigma R2 : ℤ) * (R1 : ℤ)| <
        U ^ 2 * x ^ (2 * e) := by
  filter_upwards [sigmaUniformRatio he, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  intro R1 R2 U hUpos hR1 hR2 hU
  have h1 := hx R1 (hR1.trans hU)
  have h2 := hx R2 (hR2.trans hU)
  have hb : |(sigma R1 : ℝ) * R2 - (sigma R2 : ℝ) * R1| ≤ U ^ 2 * x ^ e := by
    have hu1 : (sigma R1 : ℝ) * R2 ≤ U ^ 2 * x ^ e := by
      calc
        _ ≤ ((R1 : ℝ) * x ^ e) * R2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = ((R1 : ℝ) * R2) * x ^ e := by ring
        _ ≤ (U * U) * x ^ e := by gcongr
        _ = _ := by ring
    have hu2 : (sigma R2 : ℝ) * R1 ≤ U ^ 2 * x ^ e := by
      calc
        _ ≤ ((R2 : ℝ) * x ^ e) * R1 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        _ = ((R2 : ℝ) * R1) * x ^ e := by ring
        _ ≤ (U * U) * x ^ e := by gcongr
        _ = _ := by ring
    apply abs_le.mpr
    constructor <;> nlinarith [
      mul_nonneg (Nat.cast_nonneg (sigma R1) : (0 : ℝ) ≤ _) (Nat.cast_nonneg R2),
      mul_nonneg (Nat.cast_nonneg (sigma R2) : (0 : ℝ) ≤ _) (Nat.cast_nonneg R1)]
  have hp : x ^ e < x ^ (2 * e) := Real.rpow_lt_rpow_of_exponent_lt hx1 (by linarith)
  have hlt := hb.trans_lt (mul_lt_mul_of_pos_left hp (sq_pos_of_pos hUpos))
  exact_mod_cast hlt

#print axioms sigmaUniformRatio
#print axioms determinantUniform
end AmicableSigmaBounds



end


/- RegularPair -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

/-- The uniform quantitative content of Proposition 3, for one chosen ordering. -/
structure RegularPair (x C : ℝ) (n n' : ℕ) : Prop where
  pair : Amicable n n'
  bound : (n : ℝ) ≤ x * Real.log x
  bound' : (n' : ℝ) ≤ x * Real.log x
  factors : ∃ a a' B B' : ℕ,
    n = B * a ∧ n' = B' * a' ∧ Squarefree a ∧ Squarefree a' ∧
    B.Coprime a ∧ B'.Coprime a' ∧ a.Coprime n' ∧ a'.Coprime n ∧
    x / L x ^ C ≤ (a : ℝ) ∧ x / L x ^ C ≤ (a' : ℝ) ∧
    (B : ℝ) ≤ L x ^ C ∧ (B' : ℝ) ≤ L x ^ C ∧
    a'.maxPrimeFac < a.maxPrimeFac ∧ (a.maxPrimeFac : ℝ) ≤ x ^ (4 / 5 : ℝ)

theorem regularSizeBounds (C : ℝ) {eta : ℝ} (heta : 0 < eta) (heta1 : eta < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ a B : ℕ,
      x / L x ^ C ≤ (a : ℝ) → (a : ℝ) ≤ x * Real.log x →
      (B : ℝ) ≤ L x ^ C → 0 < B →
      1 < a ∧ (1 - eta) * Real.log x ≤ Real.log (a : ℝ) ∧
      Real.log (a : ℝ) ≤ (1 + eta) * Real.log x ∧
      Real.log (sigma B : ℝ) ≤ eta * Real.log x := by
  filter_upwards [AmicableScale.L_power_subpower C (show 0 < eta / 2 by positivity),
    AmicableSigmaBounds.sigmaUniformRatio (show 0 < eta / 2 by positivity),
    AmicableAbsorption.constantLogAbsorb 1 heta,
    eventually_gt_atTop (Real.exp 1)] with x hL hsigma hlog hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 1) hx
    simpa using hh
  have hlog0 : 0 < Real.log x := by linarith
  have hL0 : 0 < L x ^ C := Real.rpow_pos_of_pos (Real.exp_pos _) _
  intro a B halower haupper hB hBpos
  have halo : x ^ (1 - eta / 2) ≤ (a : ℝ) := by
    calc
      _ = x / x ^ (eta / 2) := by rw [Real.rpow_sub hx0, Real.rpow_one]
      _ ≤ x / L x ^ C := div_le_div_of_nonneg_left hx0.le hL0 hL
      _ ≤ _ := halower
  have haone : 1 < a := by
    have hh := Real.one_lt_rpow hx1 (show 0 < 1 - eta / 2 by linarith)
    exact_mod_cast hh.trans_le halo
  have hapos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hBpow : (B : ℝ) ≤ x ^ (eta / 2) := hB.trans hL
  have hBX : (B : ℝ) ≤ x * Real.log x := by
    have hp : x ^ (eta / 2) ≤ x := by
      calc
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
        _ = x := Real.rpow_one x
    nlinarith
  refine ⟨haone, ?_, ?_, ?_⟩
  · have hh := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) halo
    rw [Real.log_rpow hx0] at hh
    nlinarith
  · have hh : (a : ℝ) ≤ x ^ (1 + eta) := by
      calc
        _ ≤ x * Real.log x := haupper
        _ ≤ x * x ^ eta := by gcongr; linarith
        _ = x ^ (1 + eta) := by rw [Real.rpow_add hx0, Real.rpow_one]
    have hhl := Real.log_le_log hapos hh
    simpa only [Real.log_rpow hx0] using hhl
  · have hh : (sigma B : ℝ) ≤ x ^ eta := by
      calc
        _ ≤ (B : ℝ) * x ^ (eta / 2) := hsigma _ hBX
        _ ≤ x ^ (eta / 2) * x ^ (eta / 2) := by gcongr
        _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring
    have hspos : (0 : ℝ) < sigma B := by
      exact_mod_cast (show 0 < sigma B by rw [sigma_eq_s_add_self]; omega)
    simpa only [Real.log_rpow hx0] using Real.log_le_log hspos hh

#print axioms regularSizeBounds
end AmicableStructure

end


/- PreparedPair -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

structure PreparedPair (x C : ℝ) (n n' : ℕ) : Prop where
  pair : Amicable n n'
  bound : (n : ℝ) ≤ x * Real.log x
  bound' : (n' : ℝ) ≤ x * Real.log x
  factors : ∃ a a' B B' : ℕ,
    n = B * a ∧ n' = B' * a' ∧ Squarefree a ∧ Squarefree a' ∧
    B.Coprime a ∧ B'.Coprime a' ∧ a.Coprime n' ∧ a'.Coprime n ∧
    x / L x ^ C ≤ (a : ℝ) ∧ x / L x ^ C ≤ (a' : ℝ) ∧
    (B : ℝ) ≤ L x ^ C ∧ (B' : ℝ) ≤ L x ^ C ∧ a'.maxPrimeFac < a.maxPrimeFac

theorem basicFactorization {rho : ℝ} (hrho : 0 < rho) :
    ∀ᶠ x : ℝ in atTop, ∀ n n' : ℕ, Amicable n n' → BasicGood x rho n →
      ∃ a B : ℕ, n = B * a ∧ Squarefree a ∧ B.Coprime a ∧ a.Coprime n' ∧
        x / L x ^ (2 + 1 / (2 * rho)) ≤ (a : ℝ) ∧
        (B : ℝ) ≤ L x ^ (2 + 1 / (2 * rho)) := by
  filter_upwards [AmicableScale.S_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_gt_atTop (Real.exp 1)] with x hS hx
  have hL0 : 0 < L x := Real.exp_pos _
  have hL1 : 1 ≤ L x := Real.one_le_exp_iff.mpr hS
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hlog : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 1) hx
    simpa using hh
  intro n n' hp hg
  have hgcd : (Nat.gcd n n' : ℝ) ≤ L x ^ (1 / (2 * rho)) := by
    have hh := hg.2.1
    rw [(amicable_sigma hp).1, Nat.gcd_self_add_right] at hh
    exact hh
  obtain ⟨a,B,hn,ha,haB,han',hB⟩ := boundedStructuralFactorization hp.1 hp.2.1 hg.2.2 hgcd
  have hBpow : (B : ℝ) ≤ L x ^ (1 + 1 / (2 * rho)) := by
    simpa only [Real.rpow_add hL0, Real.rpow_one] using hB
  have hBfinal : (B : ℝ) ≤ L x ^ (2 + 1 / (2 * rho)) :=
    hBpow.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  refine ⟨a,B,hn,ha,haB.symm,han',?_,hBfinal⟩
  have hBY : (B : ℝ) * L x ^ (1 / 2 : ℝ) ≤ L x ^ (2 + 1 / (2 * rho)) := by
    calc
      _ ≤ L x ^ (1 + 1 / (2 * rho)) * L x ^ (1 / 2 : ℝ) := by gcongr
      _ = L x ^ (1 + 1 / (2 * rho) + 1 / 2) := (Real.rpow_add hL0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hnlo := (div_lt_iff₀ (Real.rpow_pos_of_pos hL0 (1 / 2))).mp hg.1
  have hnreal : (n : ℝ) = (B : ℝ) * a := by exact_mod_cast hn
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
  have hmult := mul_le_mul_of_nonneg_left hBY (Nat.cast_nonneg a)
  rw [hnreal] at hnlo
  nlinarith

theorem preparePair {rho : ℝ} (hrho : 0 < rho) :
    ∀ᶠ x : ℝ in atTop, ∀ n n' : ℕ, Amicable n n' →
      (n : ℝ) ≤ x * Real.log x → (n' : ℝ) ≤ x * Real.log x →
      BasicGood x rho n → BasicGood x rho n' →
      PreparedPair x (2 + 1 / (2 * rho)) n n' ∨ PreparedPair x (2 + 1 / (2 * rho)) n' n := by
  let C := 2 + 1 / (2 * rho)
  filter_upwards [basicFactorization hrho,
    AmicableScale.L_power_subpower C (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (1 : ℝ)] with x hfactor hL hx
  intro n n' hp hnX hn'X hnG hn'G
  obtain ⟨a,B,hn,ha,hBA,han',halo,hB⟩ := hfactor n n' hp hnG
  obtain ⟨a',B',hn',ha',hBA',ha'n,ha'lo,hB'⟩ := hfactor n' n (amicable_symmetric hp) hn'G
  have hlower : 1 < x / L x ^ C := by
    have hx0 : 0 < x := by linarith
    calc
      1 < x ^ (1 / 2 : ℝ) := Real.one_lt_rpow hx (by norm_num)
      _ = x / x ^ (1 / 2 : ℝ) := by
        simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_one] using Real.rpow_sub hx0 (1 : ℝ) (1 / 2 : ℝ)
      _ ≤ _ := div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos (Real.exp_pos _) _) hL
  have haone : 1 < a := by exact_mod_cast hlower.trans_le halo
  have ha'one : 1 < a' := by exact_mod_cast hlower.trans_le ha'lo
  have hacop : a.Coprime a' := han'.of_dvd_right (hn' ▸ dvd_mul_left _ _)
  have hne := maxPrimesDistinct haone ha'one hacop
  rcases lt_or_gt_of_ne hne with hh | hh
  · right
    exact ⟨amicable_symmetric hp,hn'X,hnX,a',a,B',B,hn',hn,ha',ha,hBA',hBA,ha'n,han',ha'lo,halo,hB',hB,hh⟩
  · left
    exact ⟨hp,hnX,hn'X,a,a',B,B',hn,hn',ha,ha',hBA,hBA',han',ha'n,halo,ha'lo,hB,hB',hh⟩

#print axioms basicFactorization
#print axioms preparePair
end AmicableStructure

end


/- CountFibres -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCounting
open scoped BigOperators

theorem countFibres {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (M : Finset β) (f : α → β) (B : ℝ)
    (hmap : ∀ n ∈ F, f n ∈ M)
    (hbound : ∀ m ∈ M, ((F.filter (fun n => f n = m)).card : ℝ) ≤ B) :
    (F.card : ℝ) ≤ (M.card : ℝ) * B := by
  have hid := Finset.sum_fiberwise_of_maps_to hmap (fun _ : α => (1 : ℝ))
  calc
    (F.card : ℝ) = ∑ m ∈ M, ((F.filter (fun n => f n = m)).card : ℝ) := by
      simpa using hid.symm
    _ ≤ ∑ _ ∈ M, B := Finset.sum_le_sum hbound
    _ = _ := by simp

theorem countImageFibres {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (f : α → β) (B : ℝ)
    (hbound : ∀ m ∈ F.image f, ((F.filter (fun n => f n = m)).card : ℝ) ≤ B) :
    (F.card : ℝ) ≤ ((F.image f).card : ℝ) * B :=
  countFibres F (F.image f) f B (fun n hn => Finset.mem_image_of_mem f hn) hbound

/-- Count m, then d, then V, with reconstruction giving uniqueness in each final fibre. -/
theorem threeWitnessCount (F : Finset ℕ) (m d V : ℕ → ℕ) (M : ℕ) (T Q : ℝ)
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hm : ∀ n ∈ F, 0 < m n ∧ m n ≤ M)
    (hd : ∀ j ∈ F.image m,
      (((F.filter (fun n => m n = j)).image d).card : ℝ) ≤ T)
    (hV : ∀ j ∈ F.image m, ∀ k ∈ (F.filter (fun n => m n = j)).image d,
      (((F.filter (fun n => m n = j ∧ d n = k)).image V).card : ℝ) ≤ Q)
    (hunique : ∀ n1 ∈ F, ∀ n2 ∈ F, m n1 = m n2 → V n1 = V n2 → n1 = n2) :
    (F.card : ℝ) ≤ (M : ℝ) * T * Q := by
  classical
  have hMcard : (F.image m).card ≤ M := by
    calc
      _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card (by
        intro j hj
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_Icc.mpr ⟨hm n hn |>.1, hm n hn |>.2⟩)
      _ = M := by simp
  have hfirst := countImageFibres F m (T * Q) (by
    intro j hj
    let Fj := F.filter (fun n => m n = j)
    have hsecond := countImageFibres Fj d Q (by
      intro k hk
      let Fjk := Fj.filter (fun n => d n = k)
      have hid : Fjk = F.filter (fun n => m n = j ∧ d n = k) := by
        ext n; simp [Fjk, Fj, and_assoc]
      have hinj : Set.InjOn V Fjk := by
        intro n1 hn1 n2 hn2 heq
        have h1 := Finset.mem_filter.mp hn1
        have h2 := Finset.mem_filter.mp hn2
        have hh1 := Finset.mem_filter.mp h1.1
        have hh2 := Finset.mem_filter.mp h2.1
        exact hunique n1 hh1.1 n2 hh2.1 (hh1.2.trans hh2.2.symm) heq
      have hh := hV j hj k hk
      rw [← hid, Finset.card_image_of_injOn hinj] at hh
      exact hh)
    exact hsecond.trans (mul_le_mul_of_nonneg_right (hd j hj) hQ))
  have hcast : ((F.image m).card : ℝ) ≤ M := by exact_mod_cast hMcard
  exact hfirst.trans ((mul_le_mul_of_nonneg_right hcast (mul_nonneg hT hQ)).trans_eq (by ring))

#print axioms countFibres
#print axioms countImageFibres
#print axioms threeWitnessCount
end AmicableCounting

end


/- SmallProductCount -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript
open scoped BigOperators

theorem smallProductCount (F : Finset ℕ) (m m' : ℕ → ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hpos : ∀ n ∈ F, 0 < m n ∧ 0 < m' n)
    (hprod : ∀ n ∈ F, (m n : ℝ) * m' n ≤ T)
    (huniq : ∀ n1 ∈ F, ∀ n2 ∈ F, m n1 = m n2 → m' n1 = m' n2 → n1 = n2) :
    (F.card : ℝ) ≤ 2 * T * (⌊Real.log ⌊T⌋₊ / Real.log 2⌋₊ + 1 : ℕ) := by
  classical
  let I := Finset.Icc 1 ⌊T⌋₊
  have hmap : ∀ n ∈ F, m n ∈ I := by
    intro n hn
    have hmn : (m n : ℝ) ≤ T := by
      have hm' : (1 : ℝ) ≤ m' n := by exact_mod_cast (hpos n hn).2
      have hh := mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (m n))
      nlinarith [hprod n hn]
    exact Finset.mem_Icc.mpr ⟨(hpos n hn).1, Nat.le_floor hmn⟩
  have hfibre : ∀ j ∈ I, ((F.filter (fun n => m n = j)).card : ℝ) ≤ T / j := by
    intro j hj
    have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
    let B := F.filter (fun n => m n = j)
    have hinj : Set.InjOn m' B := by
      intro n1 hn1 n2 hn2 heq
      obtain ⟨hn1F,hm1⟩ := Finset.mem_filter.mp hn1
      obtain ⟨hn2F,hm2⟩ := Finset.mem_filter.mp hn2
      exact huniq n1 hn1F n2 hn2F (hm1.trans hm2.symm) heq
    have hsub : B.image m' ⊆ Finset.Icc 1 ⌊T / j⌋₊ := by
      intro k hk
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hnF,hmj⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_Icc.mpr ⟨(hpos n hnF).2, Nat.le_floor ?_⟩
      apply (le_div_iff₀ (by exact_mod_cast hjpos : (0 : ℝ) < j)).mpr
      have hh := hprod n hnF
      rw [hmj] at hh
      nlinarith
    have hh := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hh
    simpa using (Nat.cast_le.mpr hh : (B.card : ℝ) ≤ (Finset.Icc 1 ⌊T / j⌋₊).card) |>.trans
      (by simpa using Nat.floor_le (div_nonneg hT (Nat.cast_nonneg j)))
  have hrec := AmicablePartialSummation.reciprocalFromCount I ⌊T⌋₊ 1 (by norm_num)
    (fun j hj => ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩) (by
      intro Z hZ
      have hsub : I.filter (· ≤ Z) ⊆ Finset.Icc 1 Z := by
        intro j hj
        obtain ⟨hjI,hjZ⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hjI).1,hjZ⟩
      have hh := Finset.card_le_card hsub
      simpa using (Nat.cast_le.mpr hh : ((I.filter (· ≤ Z)).card : ℝ) ≤ (Finset.Icc 1 Z).card))
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun _ : ℕ => (1 : ℝ))
  calc
    (F.card : ℝ) = ∑ j ∈ I, ((F.filter (fun n => m n = j)).card : ℝ) := by simpa using hsum.symm
    _ ≤ ∑ j ∈ I, T / j := Finset.sum_le_sum hfibre
    _ = T * ∑ j ∈ I, (1 : ℝ) / j := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ _ := by have hh := mul_le_mul_of_nonneg_left hrec hT; nlinarith

theorem pairPrimeReconstruction {m m' p1 p2 q1 q2 : ℕ}
    (hm : 0 < m) (hp1 : p1.Prime) (hp2 : p2.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hpm1 : p1.Coprime m) (hpm2 : p2.Coprime m)
    (hqm1 : q1.Coprime m') (hqm2 : q2.Coprime m')
    (h1 : Amicable (p1 * m) (q1 * m')) (h2 : Amicable (p2 * m) (q2 * m')) : p1 = p2 := by
  have he11 := h1.2.2.2.1
  have he12 := h1.2.2.2.2
  have he21 := h2.2.2.2.1
  have he22 := h2.2.2.2.2
  rw [s_mul_prime hp1 hpm1] at he11
  rw [s_mul_prime hq1 hqm1] at he12
  rw [s_mul_prime hp2 hpm2] at he21
  rw [s_mul_prime hq2 hqm2] at he22
  have hsig : 0 < sigma m := by rw [sigma_eq_s_add_self]; omega
  have he1 : (q1 : ℤ) * ((m : ℤ) * m' - (s m : ℤ) * s m') =
      (m : ℤ) * sigma m + (s m : ℤ) * sigma m' :=
    AmicableAudit.eliminatePrime m m' p1 q1 (s m) (s m') (sigma m) (sigma m')
      (by exact_mod_cast (show m' * q1 = p1 * s m + sigma m by nlinarith))
      (by exact_mod_cast (show m * p1 = q1 * s m' + sigma m' by nlinarith))
  have he2 : (q2 : ℤ) * ((m : ℤ) * m' - (s m : ℤ) * s m') =
      (m : ℤ) * sigma m + (s m : ℤ) * sigma m' :=
    AmicableAudit.eliminatePrime m m' p2 q2 (s m) (s m') (sigma m) (sigma m')
      (by exact_mod_cast (show m' * q2 = p2 * s m + sigma m by nlinarith))
      (by exact_mod_cast (show m * p2 = q2 * s m' + sigma m' by nlinarith))
  have hpositive : (0 : ℤ) < (m : ℤ) * sigma m + (s m : ℤ) * sigma m' := by positivity
  have hcoef : (m : ℤ) * m' - (s m : ℤ) * s m' ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at he1
    omega
  have hqeq : q1 = q2 := by
    exact_mod_cast (mul_right_cancel₀ hcoef (he1.trans he2.symm))
  rw [hqeq] at he12
  nlinarith

#print axioms smallProductCount
#print axioms pairPrimeReconstruction
end AmicableStructure

end


/- PreparedPrimeData -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

structure PreparedPrimeData (x C : ℝ) (n n' m m' p p' a B : ℕ) : Prop where
  pair : Amicable n n'
  bound : (n : ℝ) ≤ x * Real.log x
  bound' : (n' : ℝ) ≤ x * Real.log x
  mpos : 0 < m
  m'pos : 0 < m'
  prime : p.Prime
  prime' : p'.Prime
  eqn : n = p * m
  eqn' : n' = p' * m'
  cop : p.Coprime m
  cop' : p'.Coprime m'
  eqna : n' = B * a
  sf : Squarefree a
  copBa : B.Coprime a
  cross : a.Coprime n
  lower : x ^ (1 / 2 : ℝ) < (a : ℝ)
  primes : ∀ q ∈ a.primeFactors, q ≤ p'
  large : x ^ (4 / 5 : ℝ) < (p : ℝ)

theorem preparedPrimeData (C : ℝ) : ∀ᶠ x : ℝ in atTop, ∀ n n' : ℕ,
    PreparedPair x C n n' → ¬ RegularPair x C n n' →
    ∃ m m' p p' a B : ℕ, PreparedPrimeData x C n n' m m' p p' a B := by
  filter_upwards [AmicableScale.L_power_subpower C (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_gt_atTop (1 : ℝ)] with x hL hx
  intro n n' hprep hnot
  obtain ⟨a,a',B,B',hn,hn',hsf,hsf',hBA,hBA',han',ha'n,halo,ha'lo,hB,hB',horder⟩ := hprep.factors
  have hlower : x ^ (1 / 2 : ℝ) < x / L x ^ C := by
    have hx0 : 0 < x := by linarith
    calc
      _ < x ^ (3 / 4 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)
      _ = x / x ^ (1 / 4 : ℝ) := by
        simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.rpow_one] using Real.rpow_sub hx0 (1 : ℝ) (1 / 4 : ℝ)
      _ ≤ _ := div_le_div_of_nonneg_left hx0.le (Real.rpow_pos_of_pos (Real.exp_pos _) _) hL
  have hhalf : 1 ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx.le (by norm_num)
  have ha1 : 1 < a := by exact_mod_cast hhalf.trans_lt (hlower.trans_le halo)
  have ha'1 : 1 < a' := by exact_mod_cast hhalf.trans_lt (hlower.trans_le ha'lo)
  let p := a.maxPrimeFac
  let p' := a'.maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt ha1
  have hp' : p'.Prime := Nat.prime_maxPrimeFac_of_one_lt ha'1
  obtain ⟨m,hnp,hcop,hsig⟩ := primeUnitaryFactor hn hsf hBA hp Nat.maxPrimeFac_dvd
  obtain ⟨m',hnp',hcop',hsig'⟩ := primeUnitaryFactor hn' hsf' hBA' hp' Nat.maxPrimeFac_dvd
  have hm : 0 < m := by
    by_contra hh
    have : m = 0 := by omega
    have hh := hprep.pair.1
    simp [hnp,this] at hh
  have hm' : 0 < m' := by
    by_contra hh
    have : m' = 0 := by omega
    have hh := hprep.pair.2.1
    simp [hnp',this] at hh
  have hlarge : x ^ (4 / 5 : ℝ) < (p : ℝ) := by
    by_contra hh
    exact hnot ⟨hprep.pair,hprep.bound,hprep.bound',a,a',B,B',hn,hn',hsf,hsf',hBA,hBA',han',ha'n,
      halo,ha'lo,hB,hB',horder,le_of_not_gt hh⟩
  refine ⟨m,m',p,p',a',B',hprep.pair,hprep.bound,hprep.bound',hm,hm',hp,hp',hnp,hnp',hcop,hcop',
    hn',hsf',hBA',ha'n,hlower.trans_le ha'lo,?_,hlarge⟩
  intro q hq
  exact Nat.le_maxPrimeFac hsf'.ne_zero (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

#print axioms preparedPrimeData
end AmicableStructure

end


/- LinearCongruenceCount -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableResidues
open AmicableManuscript
open scoped BigOperators

theorem linearCongruenceCount (F : Finset ℕ) {q c a : ℕ} {T : ℝ}
    (hq : 0 < q) (hT : 0 ≤ T)
    (hF : ∀ n ∈ F, (n : ℝ) ≤ T ∧ Nat.ModEq q (c * n) a) :
    (F.card : ℝ) ≤ 1 + T * (Nat.gcd q c : ℝ) / q := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨n0, hn0⟩ := hne
    let g := Nat.gcd q c
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
    have hgd : g ∣ q := Nat.gcd_dvd_left _ _
    have hquot : 0 < q / g := Nat.div_pos (Nat.le_of_dvd hq hgd) hg
    have hh := oneResidueRealBound F hquot hT (by
      intro n hn
      refine ⟨(hF n hn).1, ?_⟩
      exact ((hF n hn).2.trans (hF n0 hn0).2.symm).cancel_left_div_gcd hq)
    have hcast : ((q / g : ℕ) : ℝ) = (q : ℝ) / g := Nat.cast_div hgd (by exact_mod_cast hg.ne')
    have hid : T / ((q / g : ℕ) : ℝ) = T * (g : ℝ) / q := by rw [hcast, div_div_eq_mul_div]
    simpa only [hid] using hh
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

theorem structuralCongruenceCount (F : Finset ℕ) (D m : ℕ) {X : ℝ}
    (hD : 0 < D) (hm : 0 < m) (hX : 0 ≤ X) (hcop : D.Coprime (AmicableManuscript.sigma D))
    (hF : ∀ M ∈ F, (M : ℝ) ≤ X / D ∧
      Nat.ModEq (AmicableManuscript.sigma D) (AmicableManuscript.sigma m * D * M)
        (m * AmicableManuscript.sigma m)) :
    (F.card : ℝ) ≤ 1 + X * AmicableManuscript.sigma m / (D : ℝ) ^ 2 := by
  have hsd : D ≤ sigma D := by rw [sigma_eq_s_add_self]; omega
  have hsm : m ≤ AmicableManuscript.sigma m := by rw [AmicableManuscript.sigma_eq_s_add_self]; omega
  have hsigD : 0 < AmicableManuscript.sigma D := hD.trans_le hsd
  have hsigm : 0 < AmicableManuscript.sigma m := hm.trans_le hsm
  have hh := linearCongruenceCount F hsigD (div_nonneg hX (Nat.cast_nonneg D)) hF
  have hg : Nat.gcd (AmicableManuscript.sigma D) (AmicableManuscript.sigma m * D) =
      Nat.gcd (AmicableManuscript.sigma D) (AmicableManuscript.sigma m) :=
    hcop.gcd_mul_right_cancel_right _
  rw [hg] at hh
  have hgl : (Nat.gcd (AmicableManuscript.sigma D) (AmicableManuscript.sigma m) : ℝ) ≤
      AmicableManuscript.sigma m := by exact_mod_cast Nat.gcd_le_right _ hsigm
  have hDsig : (D : ℝ) ≤ AmicableManuscript.sigma D := by exact_mod_cast hsd
  have hfrac : X / (D : ℝ) * Nat.gcd (AmicableManuscript.sigma D) (AmicableManuscript.sigma m) /
      AmicableManuscript.sigma D ≤ X * AmicableManuscript.sigma m / (D : ℝ) ^ 2 := by
    calc
      _ ≤ (X / (D : ℝ) * AmicableManuscript.sigma m) / AmicableManuscript.sigma D := by gcongr
      _ ≤ (X / (D : ℝ) * AmicableManuscript.sigma m) / D := by gcongr
      _ = _ := by ring
  linarith

#print axioms linearCongruenceCount
#print axioms structuralCongruenceCount
end AmicableResidues




end


/- StructuralLargePrime -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript AmicableSelection

theorem structuralEliminationCongruence {n n' p m D M : ℕ}
    (hpair : Amicable n n') (hn : n = p * m) (hn' : n' = D * M)
    (hp : p.Prime) (hpm : p.Coprime m) (hDM : D.Coprime M) :
    Nat.ModEq (sigma D) (sigma m * D * M) (m * sigma m) := by
  have h1 : D * M = p * s m + sigma m := by
    rw [← hn', ← hpair.2.2.2.1, hn, s_mul_prime hp hpm]
  have h2 : sigma D * sigma M = p * m + D * M := by
    rw [← sigma_mul hDM, ← hn', (amicable_sigma hpair).2, hn, hn']
  have heq : sigma m * D * M = s m * sigma D * sigma M + m * sigma m := by
    have hh := sigma_eq_s_add_self m
    nlinarith
  rw [heq]
  exact (Nat.ModEq.refl (m * sigma m)).add_left (s m * sigma D * sigma M) |>.trans (by
    simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod])

theorem structuralLargePrimeWitness {x Y : ℝ} {n n' p p' m m' a' B' : ℕ}
    (hx : 1 < x) (hY : 0 < Y) (hYupper : Y ≤ x ^ (1 / 200 : ℝ))
    (hlog : Real.log x ≤ x ^ (1 / 200 : ℝ))
    (hpair : Amicable n n') (hnX : (n : ℝ) ≤ x * Real.log x) (hn'X : (n' : ℝ) ≤ x * Real.log x)
    (hn : n = p * m) (hn' : n' = p' * m') (hna : n' = B' * a')
    (hp : p.Prime) (hpm : p.Coprime m)
    (hsf : Squarefree a') (hBA : B'.Coprime a') (hacross : a'.Coprime n)
    (hprimes : ∀ q ∈ a'.primeFactors, q ≤ p')
    (ha : x ^ (1 / 2 : ℝ) < (a' : ℝ))
    (hprod : x * Real.log x / Y < (m : ℝ) * m')
    (hpbig : x ^ (4 / 5 : ℝ) < (p : ℝ)) :
    (m : ℝ) ≤ x ^ (21 / 100 : ℝ) ∧
    ∃ D M : ℕ, n' = D * M ∧ x ^ (1 / 2 : ℝ) < (D : ℝ) ∧
      (D : ℝ) ≤ x ^ (71 / 100 : ℝ) ∧ (M : ℝ) ≤ x * Real.log x / D ∧
      D.Coprime (sigma D) ∧ Nat.ModEq (sigma D) (sigma m * D * M) (m * sigma m) := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hmpos : 0 < m := by
    by_contra hh
    have : m = 0 := by omega
    have hh := hpair.1
    simp [hn,this] at hh
  have hm'pos : 0 < m' := by
    by_contra hh
    have : m' = 0 := by omega
    have hh := hpair.2.1
    simp [hn',this] at hh
  have hnreal : (n : ℝ) = (p : ℝ) * m := by exact_mod_cast hn
  have hn'real : (n' : ℝ) = (p' : ℝ) * m' := by exact_mod_cast hn'
  have hmupper : (m : ℝ) ≤ x ^ (41 / 200 : ℝ) := by
    calc
      (m : ℝ) ≤ x * Real.log x / p := (le_div_iff₀ hp0).mpr (by nlinarith)
      _ ≤ x * x ^ (1 / 200 : ℝ) / x ^ (4 / 5 : ℝ) := by gcongr
      _ = _ := by
        calc
          _ = x ^ (1 : ℝ) * x ^ (1 / 200 : ℝ) / x ^ (4 / 5 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_sub hx0]; norm_num
  have hp'upper : (p' : ℝ) ≤ x ^ (21 / 100 : ℝ) := by
    have hprod' := (div_lt_iff₀ hY).mp hprod
    have hpp : (p' : ℝ) ≤ Y * m := by
      have hm'R : (0 : ℝ) < m' := by exact_mod_cast hm'pos
      nlinarith
    calc
      _ ≤ Y * m := hpp
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (41 / 200 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  refine ⟨hmupper.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)), ?_⟩
  obtain ⟨D,hDa,hDlo,hDhi⟩ := squarefreeDivisorCrossing hsf
    (Real.one_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 1 / 2)) ha (by
      intro q hq
      exact (by exact_mod_cast hprimes q hq : (q : ℝ) ≤ p').trans hp'upper)
  obtain ⟨M,hneq,hcop,hsigdiv⟩ := unitarySquarefreeDivisor hna hsf hBA hDa
  have hnDM : n' = D * M := by simpa only [mul_comm] using hneq
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDa (Nat.pos_of_ne_zero hsf.ne_zero)
  have hcross : D.Coprime n := hacross.of_dvd_left hDa
  have hDcop : D.Coprime (sigma D) := by
    have hDn' : D ∣ n' := hnDM ▸ dvd_mul_right _ _
    have hh : D.Coprime (sigma n') := by
      rw [(amicable_sigma hpair).2, Nat.add_comm]
      exact (Nat.coprime_add_iff_right hDn').mpr hcross
    exact hh.of_dvd_right hsigdiv
  refine ⟨D,M,hnDM,hDlo,?_,?_,hDcop,structuralEliminationCongruence hpair hn hnDM hp hpm hcop.symm⟩
  · simpa only [← Real.rpow_add hx0, show (1 / 2 : ℝ) + 21 / 100 = 71 / 100 by norm_num] using hDhi
  · apply (le_div_iff₀ (by exact_mod_cast hDpos : (0 : ℝ) < D)).mpr
    have heq : (n' : ℝ) = (D : ℝ) * M := by exact_mod_cast hnDM
    nlinarith

#print axioms structuralEliminationCongruence
#print axioms structuralLargePrimeWitness
end AmicableStructure

end


/- SigmaAverage -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaAverage
open AmicableManuscript
open scoped BigOperators

theorem sumSigmaBound (Z : ℕ) : ∑ n ∈ Finset.range (Z + 1), sigma n ≤ Z * (Z + 1) := by
  classical
  have heq : ∀ n ∈ Finset.range (Z + 1), sigma n =
      ∑ d ∈ Finset.range (Z + 1), if n ≠ 0 ∧ d ∣ n then d else 0 := by
    intro n hn
    rw [sigma_eq_sum_divisors]
    have hset : n.divisors = (Finset.range (Z + 1)).filter (fun d => n ≠ 0 ∧ d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hd, hn0⟩
        exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd)
          (Finset.mem_range.mp hn), hn0, hd⟩
      · rintro ⟨_, hn0, hd⟩
        exact ⟨hd, hn0⟩
    rw [hset, Finset.sum_filter]
  calc
    _ = ∑ n ∈ Finset.range (Z + 1), ∑ d ∈ Finset.range (Z + 1),
        if n ≠ 0 ∧ d ∣ n then d else 0 := Finset.sum_congr rfl heq
    _ = ∑ d ∈ Finset.range (Z + 1), ∑ n ∈ Finset.range (Z + 1),
        if n ≠ 0 ∧ d ∣ n then d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.range (Z + 1), (Z / d) * d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_multiples']
    _ ≤ ∑ d ∈ Finset.range (Z + 1), Z := Finset.sum_le_sum
      (fun d _ => Nat.div_mul_le_self Z d)
    _ = Z * (Z + 1) := by simp [mul_comm]

theorem sumSigmaRealBound (Z : ℕ) :
    ∑ n ∈ Finset.range (Z + 1), (sigma n : ℝ) ≤ (Z : ℝ) * (Z + 1) := by
  exact_mod_cast sumSigmaBound Z

#print axioms sumSigmaBound
#print axioms sumSigmaRealBound
end AmicableSigmaAverage

end


/- StructuralCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript AmicableResidues
open scoped BigOperators

/-- The double sum at the end of Proposition 3, with explicit parameters. -/
theorem structuralDoubleSum (Z W : ℕ) {X H : ℝ} (hX : 0 ≤ X) (hH : 2 ≤ H) :
    ∑ m ∈ Finset.Icc 1 Z, ∑ D ∈ (Finset.Icc 1 W).filter (fun D : ℕ => H < (D : ℝ)),
      (1 + X * sigma m / (D : ℝ) ^ 2) ≤
      (Z : ℝ) * W + 2 * X * Z * (Z + 1) / H := by
  classical
  let Ds := (Finset.Icc 1 W).filter (fun D : ℕ => H < (D : ℝ))
  have hcard : (Ds.card : ℝ) ≤ W := by
    have hh := Finset.card_le_card (Finset.filter_subset (fun D : ℕ => H < (D : ℝ)) (Finset.Icc 1 W))
    simpa using (Nat.cast_le.mpr hh : (Ds.card : ℝ) ≤ (Finset.Icc 1 W).card)
  have htail : ∑ D ∈ Ds, (1 : ℝ) / (D : ℝ) ^ 2 ≤ 2 / H :=
    AmicableTails.reciprocalSquareTail Ds H hH (fun D hD => (Finset.mem_filter.mp hD).2)
  have hsigma : ∑ m ∈ Finset.Icc 1 Z, (sigma m : ℝ) ≤ (Z : ℝ) * (Z + 1) := by
    apply le_trans _ (AmicableSigmaAverage.sumSigmaRealBound Z)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
    · intros; positivity
  calc
    _ = (Z : ℝ) * Ds.card + X * (∑ m ∈ Finset.Icc 1 Z, (sigma m : ℝ)) *
        (∑ D ∈ Ds, (1 : ℝ) / (D : ℝ) ^ 2) := by
      simp only [Ds, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp_rw [div_eq_mul_inv]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      simp [mul_assoc]
    _ ≤ (Z : ℝ) * W + X * ((Z : ℝ) * (Z + 1)) * (2 / H) := by gcongr
    _ = _ := by ring

/-- Counting actual values s(DM) from the structural congruence. -/
theorem structuralCongruenceTotal (F : Finset ℕ) (m D M : ℕ → ℕ)
    (Z W : ℕ) {X H : ℝ} (hX : 0 ≤ X) (hH : 2 ≤ H)
    (hm : ∀ n ∈ F, 0 < m n ∧ m n ≤ Z)
    (hD : ∀ n ∈ F, H < (D n : ℝ) ∧ D n ≤ W)
    (hM : ∀ n ∈ F, (M n : ℝ) ≤ X / D n)
    (hcop : ∀ n ∈ F, (D n).Coprime (sigma (D n)))
    (hcong : ∀ n ∈ F, Nat.ModEq (sigma (D n)) (sigma (m n) * D n * M n) (m n * sigma (m n)))
    (hn : ∀ n ∈ F, n = s (D n * M n)) :
    (F.card : ℝ) ≤ (Z : ℝ) * W + 2 * X * Z * (Z + 1) / H := by
  classical
  let Ds := (Finset.Icc 1 W).filter (fun D : ℕ => H < (D : ℝ))
  let I := (Finset.Icc 1 Z).product Ds
  have hmap : ∀ n ∈ F, (m n, D n) ∈ I := by
    intro n hnF
    have hDpos : 1 ≤ D n := by
      have hh := (hD n hnF).1
      have : (1 : ℝ) ≤ D n := by linarith
      exact_mod_cast this
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(hm n hnF).1, (hm n hnF).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hDpos, (hD n hnF).2⟩, (hD n hnF).1⟩⟩
  have hfibre : ∀ j ∈ I, ((F.filter (fun n => (m n, D n) = j)).card : ℝ) ≤
      1 + X * sigma j.1 / (j.2 : ℝ) ^ 2 := by
    rintro ⟨m0,D0⟩ hj
    let B := F.filter (fun n => (m n, D n) = (m0,D0))
    by_cases hne : B.Nonempty
    · obtain ⟨n0, hn0⟩ := hne
      obtain ⟨hn0F, heq0⟩ := Finset.mem_filter.mp hn0
      have hm0 := congrArg Prod.fst heq0
      have hD0 := congrArg Prod.snd heq0
      simp only [Prod.fst, Prod.snd] at hm0 hD0
      have hDpos : 0 < D0 := by
        have hh := (hD n0 hn0F).1
        rw [hD0] at hh
        exact_mod_cast (show (0 : ℝ) < D0 by linarith)
      have hinj : Set.InjOn M B := by
        intro n1 hn1 n2 hn2 heq
        obtain ⟨hn1F, heq1⟩ := Finset.mem_filter.mp hn1
        obtain ⟨hn2F, heq2⟩ := Finset.mem_filter.mp hn2
        have hd1 := congrArg Prod.snd heq1
        have hd2 := congrArg Prod.snd heq2
        simp only [Prod.snd] at hd1 hd2
        rw [hn n1 hn1F, hn n2 hn2F, hd1, hd2, heq]
      have hc := structuralCongruenceCount (B.image M) D0 m0 hDpos
        (hm0 ▸ (hm n0 hn0F).1) hX (hD0 ▸ hcop n0 hn0F) (by
          intro v hv
          obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hnF, heq⟩ := Finset.mem_filter.mp hnB
          obtain ⟨hmj, hDj⟩ := Prod.mk.inj heq
          exact ⟨hDj ▸ hM n hnF, hmj ▸ hDj ▸ hcong n hnF⟩)
      rw [Finset.card_image_of_injOn hinj] at hc
      exact hc
    · have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change (B.card : ℝ) ≤ _
      rw [hB, Finset.card_empty, Nat.cast_zero]
      positivity
  have hsum := Finset.sum_fiberwise_of_maps_to hmap (fun _ : ℕ => (1 : ℝ))
  calc
    (F.card : ℝ) = ∑ j ∈ I, ((F.filter (fun n => (m n, D n) = j)).card : ℝ) := by simpa using hsum.symm
    _ ≤ ∑ j ∈ I, (1 + X * sigma j.1 / (j.2 : ℝ) ^ 2) := Finset.sum_le_sum hfibre
    _ = ∑ m ∈ Finset.Icc 1 Z, ∑ D ∈ Ds, (1 + X * sigma m / (D : ℝ) ^ 2) := Finset.sum_product _ _ _
    _ ≤ _ := structuralDoubleSum Z W hX hH

#print axioms structuralDoubleSum
#print axioms structuralCongruenceTotal
end AmicableStructure


end


/- StructuralPowerCount -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

theorem structuralPowerCount : ∀ᶠ x : ℝ in atTop, ∀ (F : Finset ℕ) (m D M : ℕ → ℕ),
    (∀ n ∈ F, 0 < m n ∧ (m n : ℝ) ≤ x ^ (21 / 100 : ℝ)) →
    (∀ n ∈ F, x ^ (1 / 2 : ℝ) < (D n : ℝ) ∧ (D n : ℝ) ≤ x ^ (71 / 100 : ℝ)) →
    (∀ n ∈ F, (M n : ℝ) ≤ x * Real.log x / D n) →
    (∀ n ∈ F, (D n).Coprime (sigma (D n))) →
    (∀ n ∈ F, Nat.ModEq (sigma (D n)) (sigma (m n) * D n * M n) (m n * sigma (m n))) →
    (∀ n ∈ F, n = s (D n * M n)) → (F.card : ℝ) ≤ x ^ (19 / 20 : ℝ) := by
  filter_upwards [AmicableAbsorption.constantLogAbsorb 5 (by norm_num : (0 : ℝ) < 3 / 100),
    AmicableAbsorption.constantLogAbsorb 2 (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_gt_atTop (1 : ℝ)] with x hlog htwo hx
  intro F m D M hm hD hM hcop hcong hn
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx
  have hH : 2 ≤ x ^ (1 / 2 : ℝ) := by nlinarith
  have hh := structuralCongruenceTotal F m D M ⌊x ^ (21 / 100 : ℝ)⌋₊ ⌊x ^ (71 / 100 : ℝ)⌋₊
    (by positivity : 0 ≤ x * Real.log x) hH
    (fun n hn => ⟨(hm n hn).1,Nat.le_floor (hm n hn).2⟩)
    (fun n hn => ⟨(hD n hn).1,Nat.le_floor (hD n hn).2⟩) hM hcop hcong hn
  have hZ : (⌊x ^ (21 / 100 : ℝ)⌋₊ : ℝ) ≤ x ^ (21 / 100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hW : (⌊x ^ (71 / 100 : ℝ)⌋₊ : ℝ) ≤ x ^ (71 / 100 : ℝ) := Nat.floor_le (Real.rpow_nonneg hx0.le _)
  have hZone : 1 ≤ x ^ (21 / 100 : ℝ) := Real.one_le_rpow hx.le (by norm_num)
  have hZ1 : (⌊x ^ (21 / 100 : ℝ)⌋₊ : ℝ) + 1 ≤ 2 * x ^ (21 / 100 : ℝ) := by linarith
  have hnum : (⌊x ^ (21 / 100 : ℝ)⌋₊ : ℝ) * ⌊x ^ (71 / 100 : ℝ)⌋₊ +
      2 * (x * Real.log x) * ⌊x ^ (21 / 100 : ℝ)⌋₊ * (⌊x ^ (21 / 100 : ℝ)⌋₊ + 1) / x ^ (1 / 2 : ℝ) ≤
      (1 + 4 * Real.log x) * x ^ (23 / 25 : ℝ) := by
    calc
      _ ≤ x ^ (21 / 100 : ℝ) * x ^ (71 / 100 : ℝ) +
          2 * (x * Real.log x) * x ^ (21 / 100 : ℝ) * (2 * x ^ (21 / 100 : ℝ)) / x ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by
        have h1 : x ^ (21 / 100 : ℝ) * x ^ (71 / 100 : ℝ) = x ^ (23 / 25 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        have h2 : x * x ^ (21 / 100 : ℝ) * x ^ (21 / 100 : ℝ) / x ^ (1 / 2 : ℝ) = x ^ (23 / 25 : ℝ) := by
          calc
            _ = x ^ (1 : ℝ) * x ^ (21 / 100 : ℝ) * x ^ (21 / 100 : ℝ) / x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]; norm_num
        calc
          _ = x ^ (21 / 100 : ℝ) * x ^ (71 / 100 : ℝ) + 4 * Real.log x *
              (x * x ^ (21 / 100 : ℝ) * x ^ (21 / 100 : ℝ) / x ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [h1,h2]; ring
  calc
    (F.card : ℝ) ≤ (1 + 4 * Real.log x) * x ^ (23 / 25 : ℝ) := hh.trans hnum
    _ ≤ x ^ (3 / 100 : ℝ) * x ^ (23 / 25 : ℝ) := by gcongr; linarith
    _ = x ^ (19 / 20 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num

#print axioms structuralPowerCount
end AmicableStructure

end


/- SmallProductSaving -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

theorem smallProductSaving (c : ℝ) (hc : c < 1 / 2) : ∀ᶠ x : ℝ in atTop,
    ∀ (F : Finset ℕ) (m m' : ℕ → ℕ),
      (∀ n ∈ F, 0 < m n ∧ 0 < m' n) →
      (∀ n ∈ F, (m n : ℝ) * m' n ≤ x * Real.log x / L x ^ (1 / 2 : ℝ)) →
      (∀ n1 ∈ F, ∀ n2 ∈ F, m n1 = m n2 → m' n1 = m' n2 → n1 = n2) →
      (F.card : ℝ) ≤ x * L x ^ (-c) := by
  filter_upwards [AmicableScale.logarithmicFactorL (show 0 < 1 / 2 - c by linarith),
    AmicableScale.L_power_subpower (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2),
    AmicableScale.S_tendsto.eventually (eventually_ge_atTop (0 : ℝ)),
    eventually_gt_atTop (Real.exp 1)] with x hlog hL hS hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 1) hx
    simpa using hh
  have hL0 : 0 < L x := Real.exp_pos _
  have hL1 : 1 ≤ L x := Real.one_le_exp_iff.mpr hS
  let T := x * Real.log x / L x ^ (1 / 2 : ℝ)
  have hT1 : 1 ≤ T := by
    have hpow : x ^ (1 / 2 : ℝ) ≤ x := by
      calc
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        _ = _ := Real.rpow_one x
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).mpr
    nlinarith
  have hTX : T ≤ x * Real.log x := by
    apply div_le_self (by positivity) (Real.one_le_rpow hL1 (by norm_num))
  have hfloorT : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT1)
  have hlogs : Real.log (⌊T⌋₊ : ℝ) ≤ Real.log (⌊x * Real.log x⌋₊ : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊T⌋₊ by omega)) (Nat.cast_le.mpr (Nat.floor_mono hTX))
  have hK : ⌊Real.log ⌊T⌋₊ / Real.log 2⌋₊ + 1 ≤ ⌊Real.log ⌊x * Real.log x⌋₊ / Real.log 2⌋₊ + 1 :=
    Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hlogs (Real.log_pos (by norm_num)).le)) 1
  intro F m m' hpos hprod huniq
  have hh := smallProductCount F m m' (by linarith : 0 ≤ T) hpos hprod huniq
  calc
    (F.card : ℝ) ≤ 2 * T * (⌊Real.log ⌊x * Real.log x⌋₊ / Real.log 2⌋₊ + 1 : ℕ) :=
      hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (by positivity))
    _ = x * (Real.log x * (2 * (⌊Real.log ⌊x * Real.log x⌋₊ / Real.log 2⌋₊ + 1 : ℕ))) / L x ^ (1 / 2 : ℝ) := by dsimp [T]; ring
    _ ≤ x * L x ^ (1 / 2 - c) / L x ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hL0]; congr 2; ring

#print axioms smallProductSaving
end AmicableStructure

end


/- SavingComparison -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableScale
open AmicableManuscript Filter
open scoped Topology

theorem powerSavingL (c : ℝ) {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - eta) ≤ x * L x ^ (-c) := by
  filter_upwards [L_power_subpower c heta, eventually_gt_atTop (0 : ℝ)] with x hL hx
  have hL0 : 0 < L x := Real.exp_pos _
  calc
    x ^ (1 - eta) = x / x ^ eta := by rw [Real.rpow_sub hx, Real.rpow_one]
    _ ≤ x / L x ^ c := div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos (Real.exp_pos _) _) hL
    _ = x * L x ^ (-c) := by rw [Real.rpow_neg hL0.le, div_eq_mul_inv]

theorem constantLAbsorb (C : ℝ) (hC : 0 < C) {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ x : ℝ in atTop, C ≤ L x ^ eta := by
  filter_upwards [S_tendsto.eventually (eventually_ge_atTop (Real.log C / eta))] with x hx
  have hh : Real.log C ≤ S x * eta := (div_le_iff₀ heta).mp hx
  have he := Real.exp_le_exp.mpr hh
  simpa only [Real.exp_log hC, L, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] using he

theorem combineSavings {c c' : ℝ} (hc : c < c') (K : ℝ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * (x * L x ^ (-c')) ≤ x * L x ^ (-c) := by
  filter_upwards [constantLAbsorb K hK (show 0 < c' - c by linarith),
    eventually_gt_atTop (0 : ℝ)] with x hKx hx
  have hL0 : 0 < L x := Real.exp_pos _
  calc
    _ ≤ L x ^ (c' - c) * (x * L x ^ (-c')) := mul_le_mul_of_nonneg_right hKx (by positivity)
    _ = x * L x ^ (-c) := by
      rw [mul_left_comm, ← mul_assoc, mul_assoc x, ← Real.rpow_add hL0]
      congr 2
      ring

#print axioms powerSavingL
#print axioms constantLAbsorb
#print axioms combineSavings
end AmicableScale

end


/- PreparedExceptional -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableStructure
open AmicableManuscript Filter
open scoped Topology

theorem preparedExceptional (C c : ℝ) (hc : c < 1 / 2) :
    ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
      (∀ n ∈ F, PreparedPair x C n (s n) ∧ ¬ RegularPair x C n (s n)) →
      (F.card : ℝ) ≤ x * L x ^ (-c) := by
  classical
  let c' := (c + 1 / 2) / 2
  have hcc : c < c' := by dsimp [c']; linarith
  have hc' : c' < 1 / 2 := by dsimp [c']; linarith
  filter_upwards [preparedPrimeData C, smallProductSaving c' hc', structuralPowerCount,
    AmicableScale.L_power_subpower (1 / 2) (by norm_num : (0 : ℝ) < 1 / 200),
    AmicableAbsorption.constantLogAbsorb 1 (by norm_num : (0 : ℝ) < 1 / 200),
    AmicableScale.powerSavingL c' (by norm_num : (0 : ℝ) < 1 / 20),
    AmicableScale.combineSavings hcc 2 (by norm_num),
    eventually_gt_atTop (1 : ℝ)] with x hdata hsmall hlarge hY hlog hpower hcombine hx
  intro F hF
  have hchoice : ∀ n ∈ F, ∃ m m' p p' a B : ℕ, PreparedPrimeData x C n (s n) m m' p p' a B := by
    intro n hn
    exact hdata n (s n) (hF n hn).1 (hF n hn).2
  choose! m m' p p' a B hw using hchoice
  let P := fun n => (m n : ℝ) * m' n ≤ x * Real.log x / L x ^ (1 / 2 : ℝ)
  let F1 := F.filter P
  let F2 := F.filter (fun n => ¬ P n)
  have h1 : (F1.card : ℝ) ≤ x * L x ^ (-c') := by
    apply hsmall F1 m m'
    · intro n hn
      have h := hw n (Finset.mem_filter.mp hn).1
      exact ⟨h.mpos,h.m'pos⟩
    · intro n hn
      exact (Finset.mem_filter.mp hn).2
    · intro n1 hn1 n2 hn2 heqm heqm'
      have h1 := hw n1 (Finset.mem_filter.mp hn1).1
      have h2 := hw n2 (Finset.mem_filter.mp hn2).1
      have hpairs1 : Amicable (p n1 * m n1) (p' n1 * m' n1) := by
        rw [← h1.eqn, ← h1.eqn']; exact h1.pair
      have hpairs2 : Amicable (p n2 * m n1) (p' n2 * m' n1) := by
        rw [heqm,heqm',← h2.eqn,← h2.eqn']; exact h2.pair
      have hpeq := pairPrimeReconstruction h1.mpos h1.prime h2.prime h1.prime' h2.prime'
        h1.cop (heqm ▸ h2.cop) h1.cop' (heqm' ▸ h2.cop') hpairs1 hpairs2
      rw [h1.eqn,h2.eqn,hpeq,heqm]
  have h2 : (F2.card : ℝ) ≤ x * L x ^ (-c') := by
    have hchoice2 : ∀ n ∈ F2, ∃ D M : ℕ, (m n : ℝ) ≤ x ^ (21 / 100 : ℝ) ∧
        s n = D * M ∧ x ^ (1 / 2 : ℝ) < (D : ℝ) ∧ (D : ℝ) ≤ x ^ (71 / 100 : ℝ) ∧
        (M : ℝ) ≤ x * Real.log x / D ∧ D.Coprime (sigma D) ∧
        Nat.ModEq (sigma D) (sigma (m n) * D * M) (m n * sigma (m n)) := by
      intro n hn
      obtain ⟨hnF,hnP⟩ := Finset.mem_filter.mp hn
      have h := hw n hnF
      have hL0 : 0 < L x := Real.exp_pos _
      obtain ⟨hm,D,M,hs,hDlo,hDhi,hM,hcop,hcong⟩ := structuralLargePrimeWitness hx
        (Real.rpow_pos_of_pos hL0 _) hY (by linarith : Real.log x ≤ x ^ (1 / 200 : ℝ))
        h.pair h.bound h.bound' h.eqn h.eqn' h.eqna h.prime h.cop h.sf h.copBa h.cross h.primes h.lower
        (lt_of_not_ge hnP) h.large
      exact ⟨D,M,hm,hs,hDlo,hDhi,hM,hcop,hcong⟩
    choose! D M hm hsn hDlo hDhi hM hcop hcong using hchoice2
    have hh := hlarge F2 m D M
      (fun n hn => ⟨(hw n (Finset.mem_filter.mp hn).1).mpos,hm n hn⟩)
      (fun n hn => ⟨hDlo n hn,hDhi n hn⟩) hM hcop hcong (by
        intro n hn
        have hp := (hw n (Finset.mem_filter.mp hn).1).pair
        rw [← hsn n hn]
        exact hp.2.2.2.2.symm)
    have hid : (19 / 20 : ℝ) = 1 - 1 / 20 := by norm_num
    rw [hid] at hh
    exact hh.trans hpower
  have hcard := Finset.card_filter_add_card_filter_not (s := F) P
  have hsum : (F.card : ℝ) ≤ 2 * (x * L x ^ (-c')) := by
    have hh : (F1.card : ℝ) + F2.card = F.card := by exact_mod_cast hcard
    linarith
  exact hsum.trans hcombine

#print axioms preparedExceptional
end AmicableStructure

end


/- CaseReconstruction -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript Filter
open scoped Topology

theorem primeReconstruction {m p R1 R2 : ℕ} (hp : p.Prime)
    (hR1 : R1.Prime) (hR2 : R2.Prime)
    (hm1 : R1.Coprime m) (hm2 : R2.Coprime m)
    (hpm : p.Coprime m) (hd1 : p ∣ s (m * R1)) (hd2 : p ∣ s (m * R2))
    (hsmall1 : R1 < p) (hsmall2 : R2 < p) : R1 = R2 := by
  have heq1 : s (m * R1) = R1 * s m + sigma m := by
    rw [Nat.mul_comm]; exact s_mul_prime hR1 hm1
  have heq2 : s (m * R2) = R2 * s m + sigma m := by
    rw [Nat.mul_comm]; exact s_mul_prime hR2 hm2
  have hcop : p.Coprime (s m) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hps
    have hpsig : p ∣ sigma m := by
      rw [heq1] at hd1
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hps R1)).mpr hd1
    have hpmm : p ∣ m := by
      rw [sigma_eq_s_add_self] at hpsig
      exact (Nat.dvd_add_iff_right hps).mpr hpsig
    exact hp.not_dvd_one (hpm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpmm)
  have hc : Int.gcd (p : ℤ) (s m : ℤ) = 1 := by simpa [Int.gcd] using hcop
  have hdiv1 : (p : ℤ) ∣ (s m : ℤ) * R1 + sigma m := by
    rw [heq1] at hd1
    exact_mod_cast (show p ∣ s m * R1 + sigma m by simpa [Nat.mul_comm] using hd1)
  have hdiv2 : (p : ℤ) ∣ (s m : ℤ) * R2 + sigma m := by
    rw [heq2] at hd2
    exact_mod_cast (show p ∣ s m * R2 + sigma m by simpa [Nat.mul_comm] using hd2)
  have hh := AmicableAudit.linearResidueUnique p (s m) (sigma m) R1 R2
    (by exact_mod_cast hp.pos) hc hdiv1 hdiv2 (by positivity) (by positivity)
    (by exact_mod_cast hsmall1) (by exact_mod_cast hsmall2)
  exact_mod_cast hh

theorem reconstructionPowerGap {u v : ℝ} (hu : u ≤ 1) (hgap : 2 * u < v) :
    ∀ᶠ x : ℝ in atTop, ∀ m V R1 R2 : ℕ,
      0 < R1 → 0 < R2 → (R1 : ℝ) ≤ x ^ u → (R2 : ℝ) ≤ x ^ u →
      x ^ v ≤ (V : ℝ) →
      m.Coprime R1 → m.Coprime R2 →
      R1.Coprime (s (m * R1)) → R2.Coprime (s (m * R2)) →
      V.Coprime (m * R1) → V ∣ s (m * R1) → V ∣ s (m * R2) → R1 = R2 := by
  let e := (v - 2 * u) / 4
  have he : 0 < e := by dsimp [e]; linarith
  filter_upwards [AmicableSigmaBounds.determinantUniform he,
    eventually_gt_atTop (Real.exp 1)] with x hx hxexp
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans hxexp
  have hx0 : 0 < x := by linarith
  have hlog : 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hxexp
  intro m V R1 R2 hR1 hR2 hb1 hb2 hV hm1 hm2 hc1 hc2 hVm hd1 hd2
  have hU : x ^ u ≤ x * Real.log x := by
    have hh := Real.rpow_le_rpow_of_exponent_le hx1.le hu
    rw [Real.rpow_one] at hh
    nlinarith
  have hdet := hx R1 R2 (x ^ u) (Real.rpow_pos_of_pos hx0 _) hb1 hb2 hU
  have hid : (x ^ u) ^ 2 * x ^ (2 * e) = x ^ (2 * u + 2 * e) := by
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  rw [hid] at hdet
  have hexp : 2 * u + 2 * e < v := by dsimp [e]; linarith
  have hsize := hdet.trans_le ((Real.rpow_lt_rpow_of_exponent_lt hx1 hexp).le.trans hV)
  have hVpos : 0 < V := by
    have hh := (Real.rpow_pos_of_pos hx0 v).trans_le hV
    exact_mod_cast hh
  apply divisorSumReconstruction hVpos hR1 hR2 hm1 hm2 hc1 hc2 hVm hd1 hd2
  exact_mod_cast hsize

#print axioms primeReconstruction
#print axioms reconstructionPowerGap
end AmicableCases


end


/- CaseOneCount -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript Filter
open scoped Topology

theorem twoKindsCard (F : Finset ℕ) (P Q : ℕ → Prop)
    (hcover : ∀ R ∈ F, P R ∨ Q R)
    (hP : ∀ R1 ∈ F, ∀ R2 ∈ F, P R1 → P R2 → R1 = R2)
    (hQ : ∀ R1 ∈ F, ∀ R2 ∈ F, Q R1 → Q R2 → R1 = R2) : F.card ≤ 2 := by
  classical
  have h1 : (F.filter P).card ≤ 1 := Finset.card_le_one.mpr (by
    intro R1 h1 R2 h2
    obtain ⟨h1F, h1P⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2F, h2P⟩ := Finset.mem_filter.mp h2
    exact hP R1 h1F R2 h2F h1P h2P)
  have h2 : (F.filter (fun R => ¬ P R)).card ≤ 1 := Finset.card_le_one.mpr (by
    intro R1 h1 R2 h2
    obtain ⟨h1F, h1P⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2F, h2P⟩ := Finset.mem_filter.mp h2
    exact hQ R1 h1F R2 h2F ((hcover R1 h1F).resolve_left h1P)
      ((hcover R2 h2F).resolve_left h2P))
  have hh := Finset.card_filter_add_card_filter_not (s := F) P
  omega

theorem caseOneRCount {e : ℝ} (he : 0 < e) (he1 : e < 1 / 10) :
    ∀ᶠ x : ℝ in atTop, ∀ (m p : ℕ) (F : Finset ℕ),
      p.Prime → x ^ (e ^ 2) ≤ (p : ℝ) →
      (∀ R ∈ F, 0 < R ∧ m.Coprime R ∧ p.Coprime (m * R) ∧
        R.Coprime (s (m * R)) ∧ p ∣ s (m * R) ∧
        ((R.Prime ∧ R < p) ∨ (R : ℝ) ≤ x ^ (e ^ 2 / 5))) → F.card ≤ 2 := by
  have hu : e ^ 2 / 5 ≤ (1 : ℝ) := by nlinarith
  have hgap : 2 * (e ^ 2 / 5) < e ^ 2 := by nlinarith [sq_pos_of_pos he]
  filter_upwards [reconstructionPowerGap hu hgap] with x hx
  intro m p F hp hpX hF
  apply twoKindsCard F (fun R => R.Prime ∧ R < p) (fun R => (R : ℝ) ≤ x ^ (e ^ 2 / 5))
  · intro R hR; exact (hF R hR).2.2.2.2.2
  · intro R1 h1 R2 h2 hR1 hR2
    exact primeReconstruction hp hR1.1 hR2.1 (hF R1 h1).2.1.symm (hF R2 h2).2.1.symm
      ((hF R1 h1).2.2.1.of_dvd_right (dvd_mul_right _ _))
      (hF R1 h1).2.2.2.2.1 (hF R2 h2).2.2.2.2.1 hR1.2 hR2.2
  · intro R1 h1 R2 h2 hR1 hR2
    exact hx m p R1 R2 (hF R1 h1).1 (hF R2 h2).1 hR1 hR2 hpX
      (hF R1 h1).2.1 (hF R2 h2).2.1 (hF R1 h1).2.2.2.1 (hF R2 h2).2.2.2.1
      (hF R1 h1).2.2.1 (hF R1 h1).2.2.2.2.1 (hF R2 h2).2.2.2.2.1

theorem shiftedDivisorResidue {p d : ℕ} (hd : 0 < d) (hdiv : d ∣ p + 1) :
    p % d = d - 1 := by
  have hh : (p + 1) % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hmod := Nat.mod_lt p hd
  have heq := Nat.add_mod p 1 d
  by_cases hd1 : d = 1
  · simpa only [hd1, Nat.sub_self] using Nat.mod_one p
  have h1 : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, hh] at heq
  have hsmall : p % d + 1 ≤ d := by omega
  have hdiv' : d ∣ p % d + 1 := Nat.dvd_of_mod_eq_zero heq.symm
  have hh' := Nat.le_of_dvd (by omega : 0 < p % d + 1) hdiv'
  omega

theorem caseOnePrimeCount (F : Finset ℕ) {P U : ℝ} {d : ℕ}
    (hP : 0 ≤ P) (hU : 1 ≤ U) (hd : 0 < d)
    (hdsize : P / (2 * U) ^ (9 / 10 : ℝ) ≤ d)
    (hF : ∀ p ∈ F, (p : ℝ) ≤ 2 * P ∧ d ∣ p + 1) :
    (F.card : ℝ) ≤ 1 + 2 * (2 * U) ^ (9 / 10 : ℝ) := by
  have hh := AmicableResidues.oneResidueRealBound F hd (show 0 ≤ 2 * P by positivity)
    (fun p hp => ⟨(hF p hp).1, shiftedDivisorResidue hd (hF p hp).2⟩)
  have hpow : 0 < (2 * U) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hpd : P ≤ (d : ℝ) * (2 * U) ^ (9 / 10 : ℝ) := (div_le_iff₀ hpow).mp hdsize
  have hfrac : 2 * P / (d : ℝ) ≤ 2 * (2 * U) ^ (9 / 10 : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
    nlinarith
  linarith

#print axioms twoKindsCard
#print axioms caseOneRCount
#print axioms shiftedDivisorResidue
#print axioms caseOnePrimeCount
end AmicableCases


end


/- CountMultiplicity -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCounting
open scoped BigOperators

theorem threeWitnessMultiplicity (F : Finset ℕ) (m d p : ℕ → ℕ) (M : ℕ) (T Q Z : ℝ)
    (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hm : ∀ n ∈ F, 0 < m n ∧ m n ≤ M)
    (hd : ∀ j ∈ F.image m,
      (((F.filter (fun n => m n = j)).image d).card : ℝ) ≤ T)
    (hp : ∀ j ∈ F.image m, ∀ k ∈ (F.filter (fun n => m n = j)).image d,
      (((F.filter (fun n => m n = j ∧ d n = k)).image p).card : ℝ) ≤ Q)
    (hfinal : ∀ j k q : ℕ,
      ((F.filter (fun n => m n = j ∧ d n = k ∧ p n = q)).card : ℝ) ≤ Z) :
    (F.card : ℝ) ≤ (M : ℝ) * T * Q * Z := by
  classical
  have hMcard : (F.image m).card ≤ M := by
    calc
      _ ≤ (Finset.Icc 1 M).card := Finset.card_le_card (by
        intro j hj
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_Icc.mpr ⟨(hm n hn).1, (hm n hn).2⟩)
      _ = M := by simp
  have hfirst := countImageFibres F m (T * (Q * Z)) (by
    intro j hj
    let Fj := F.filter (fun n => m n = j)
    have hsecond := countImageFibres Fj d (Q * Z) (by
      intro k hk
      let Fjk := Fj.filter (fun n => d n = k)
      have hid : Fjk = F.filter (fun n => m n = j ∧ d n = k) := by
        ext n; simp [Fjk, Fj, and_assoc]
      have hthird := countImageFibres Fjk p Z (by
        intro q hq
        have hid3 : Fjk.filter (fun n => p n = q) =
            F.filter (fun n => m n = j ∧ d n = k ∧ p n = q) := by
          ext n; simp [Fjk, Fj, and_assoc]
        rw [hid3]
        exact hfinal j k q)
      have hpcard := hp j hj k hk
      rw [← hid] at hpcard
      exact hthird.trans (mul_le_mul_of_nonneg_right hpcard hZ))
    exact hsecond.trans (mul_le_mul_of_nonneg_right (hd j hj) (mul_nonneg hQ hZ)))
  have hcast : ((F.image m).card : ℝ) ≤ M := by exact_mod_cast hMcard
  exact hfirst.trans ((mul_le_mul_of_nonneg_right hcast (by positivity)).trans_eq (by ring))

#print axioms threeWitnessMultiplicity
end AmicableCounting

end


/- CaseOneRange -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableCounting Filter
open scoped Topology

structure CaseOneData (x e : ℝ) (n m R d p : ℕ) : Prop where
  mpos : 0 < m
  Rpos : 0 < R
  eqn : n = m * R
  nbound : (n : ℝ) ≤ x * Real.log x
  pprime : p.Prime
  pbound : (p : ℝ) ≤ x * Real.log x
  plower : x ^ (e ^ 2) ≤ (p : ℝ)
  Rlower : x ^ (e ^ 2 / 10) < (R : ℝ)
  coprime : m.Coprime R
  crossR : R.Coprime (s n)
  crossp : p.Coprime n
  partner : p ∣ s n
  types : (R.Prime ∧ R < p) ∨ (R : ℝ) ≤ x ^ (e ^ 2 / 5)
  dpos : 0 < d
  dm : d ∣ sigma m
  dp : d ∣ p + 1
  dsize : (p : ℝ) / (R : ℝ) ^ (9 / 10 : ℝ) < d

theorem caseOneRange {e a : ℝ} (he : 0 < e) (he1 : e < 1 / 10) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ (F : Finset ℕ) (P U : ℝ), 0 ≤ P → 1 ≤ U →
      (∀ n ∈ F, ∃ m R d p : ℕ, CaseOneData x e n m R d p ∧
        P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ U ≤ (R : ℝ) ∧ (R : ℝ) ≤ 2 * U) →
      (F.card : ℝ) ≤ (x * Real.log x / U) * x ^ a *
        (1 + 2 * (2 * U) ^ (9 / 10 : ℝ)) * 2 := by
  classical
  filter_upwards [caseOneRCount he he1, AmicableDivisors.sigmaDivisorCountUniform ha,
    eventually_gt_atTop (1 : ℝ)] with x hRcount hdiv hx
  intro F P U hP hU hF
  choose! m R d p hw hranges using hF
  let M := ⌊x * Real.log x / U⌋₊
  have hU0 : 0 < U := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have hmX : ∀ n ∈ F, (m n : ℝ) ≤ x * Real.log x := by
    intro n hn
    have hh : m n ≤ n := (Nat.le_mul_of_pos_right _ (hw n hn).Rpos).trans_eq (hw n hn).eqn.symm
    exact (by exact_mod_cast hh : (m n : ℝ) ≤ n).trans (hw n hn).nbound
  have hmM : ∀ n ∈ F, 0 < m n ∧ m n ≤ M := by
    intro n hn
    refine ⟨(hw n hn).mpos, Nat.le_floor ?_⟩
    apply (le_div_iff₀ hU0).mpr
    have heq : (n : ℝ) = (m n : ℝ) * R n := by exact_mod_cast (hw n hn).eqn
    have hh := mul_le_mul_of_nonneg_left (hranges n hn).2.2.1 (Nat.cast_nonneg (m n))
    nlinarith [(hw n hn).nbound]
  have hdcount : ∀ j ∈ F.image m,
      (((F.filter (fun n => m n = j)).image d).card : ℝ) ≤ x ^ a := by
    intro j hj
    obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hj
    have hspos : 0 < sigma (m n0) := by rw [sigma_eq_s_add_self]; have := (hw n0 hn0).mpos; omega
    have hsub : (F.filter (fun n => m n = m n0)).image d ⊆ (sigma (m n0)).divisors := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hnF, heqm⟩ := Finset.mem_filter.mp hn
      exact Nat.mem_divisors.mpr ⟨heqm ▸ (hw n hnF).dm, hspos.ne'⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hdiv _ (hmX n0 hn0))
  have hpcount : ∀ j ∈ F.image m, ∀ k ∈ (F.filter (fun n => m n = j)).image d,
      (((F.filter (fun n => m n = j ∧ d n = k)).image p).card : ℝ) ≤
        1 + 2 * (2 * U) ^ (9 / 10 : ℝ) := by
    intro j hj k hk
    obtain ⟨n0, hn0, heq0⟩ := Finset.mem_image.mp hk
    have hn0F := (Finset.mem_filter.mp hn0).1
    have hdpos : 0 < k := heq0 ▸ (hw n0 hn0F).dpos
    have hdsize : P / (2 * U) ^ (9 / 10 : ℝ) ≤ (k : ℝ) := by
      have hlow := (hw n0 hn0F).dsize
      have hRpos : (0 : ℝ) < R n0 := by exact_mod_cast (hw n0 hn0F).Rpos
      have hh := (div_lt_iff₀ (Real.rpow_pos_of_pos hRpos _)).mp hlow
      have hpR := Real.rpow_le_rpow hRpos.le (hranges n0 hn0F).2.2.2 (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have hm := mul_le_mul_of_nonneg_left hpR (Nat.cast_nonneg (d n0))
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < 2 * U) _)).mpr
      rw [← heq0]
      nlinarith [(hranges n0 hn0F).1]
    apply caseOnePrimeCount _ hP hU hdpos hdsize
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hnF, hmj, hdk⟩ := Finset.mem_filter.mp hn
    exact ⟨(hranges n hnF).2.1, hdk ▸ (hw n hnF).dp⟩
  have hfinal : ∀ j k q : ℕ,
      ((F.filter (fun n => m n = j ∧ d n = k ∧ p n = q)).card : ℝ) ≤ 2 := by
    intro j k q
    let B := F.filter (fun n => m n = j ∧ d n = k ∧ p n = q)
    by_cases hne : B.Nonempty
    · obtain ⟨n0, hn0⟩ := hne
      obtain ⟨hn0F, hm0, hd0, hp0⟩ := Finset.mem_filter.mp hn0
      have hinj : Set.InjOn R B := by
        intro n1 hn1 n2 hn2 heq
        obtain ⟨hn1F, hm1, _, _⟩ := Finset.mem_filter.mp hn1
        obtain ⟨hn2F, hm2, _, _⟩ := Finset.mem_filter.mp hn2
        rw [(hw n1 hn1F).eqn, (hw n2 hn2F).eqn, hm1, hm2, heq]
      have hh := hRcount j q (B.image R) (hp0 ▸ (hw n0 hn0F).pprime)
        (hp0 ▸ (hw n0 hn0F).plower) (by
          intro S hS
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hS
          obtain ⟨hnF, hmj, hdk, hpq⟩ := Finset.mem_filter.mp hn
          have heqn : n = j * R n := by simpa only [hmj] using (hw n hnF).eqn
          refine ⟨(hw n hnF).Rpos, hmj ▸ (hw n hnF).coprime, ?_, ?_, ?_, ?_⟩
          · simpa only [← heqn, hpq] using (hw n hnF).crossp
          · simpa only [← heqn] using (hw n hnF).crossR
          · simpa only [← heqn, hpq] using (hw n hnF).partner
          · simpa only [hpq] using (hw n hnF).types)
      rw [Finset.card_image_of_injOn hinj] at hh
      exact_mod_cast hh
    · have hB := Finset.not_nonempty_iff_eq_empty.mp hne
      simp only [show F.filter (fun n => m n = j ∧ d n = k ∧ p n = q) = B from rfl, hB,
        Finset.card_empty, Nat.cast_zero]
      norm_num
  have hc := threeWitnessMultiplicity F m d p M (x ^ a)
    (1 + 2 * (2 * U) ^ (9 / 10 : ℝ)) 2 (by positivity) (by positivity) (by norm_num)
    hmM hdcount hpcount hfinal
  exact hc.trans (by gcongr; exact Nat.floor_le (by positivity))

#print axioms caseOneRange
end AmicableCases

end


/- GoodPrimeProduct -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight
open scoped BigOperators

/-- The lower bound for r_0 in Case I, before the asymptotic substitutions. -/
theorem goodPrimeProduct (I : Finset ℕ) (e : ℕ → ℕ)
    (hI : ∀ q ∈ I, q.Prime) (he : ∀ q ∈ I, 0 < e q) :
    (∏ q ∈ I, (q : ℝ)) / (∏ q ∈ I, (e q : ℝ)) ^ (10 / 9 : ℝ) ≤
      ∏ q ∈ I.filter (fun q => (e q : ℝ) ≤ (q : ℝ) ^ (9 / 10 : ℝ)), (q : ℝ) := by
  classical
  let J := I.filter (fun q => (e q : ℝ) ≤ (q : ℝ) ^ (9 / 10 : ℝ))
  let K := I \ J
  have hK : ∀ q ∈ K, (q : ℝ) ≤ (e q : ℝ) ^ (10 / 9 : ℝ) := by
    intro q hq
    obtain ⟨hqI, hqJ⟩ := Finset.mem_sdiff.mp hq
    have hbad : (q : ℝ) ^ (9 / 10 : ℝ) < (e q : ℝ) := by
      by_contra hh
      exact hqJ (Finset.mem_filter.mpr ⟨hqI, le_of_not_gt hh⟩)
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg q) _) hbad.le (by norm_num : (0 : ℝ) ≤ 10 / 9)
    rw [← Real.rpow_mul (Nat.cast_nonneg q)] at hh
    norm_num at hh
    exact hh
  have hsmall : ∏ q ∈ K, (e q : ℝ) ≤ ∏ q ∈ I, (e q : ℝ) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.sdiff_subset) (fun q _ => Nat.cast_nonneg _)
      (fun q hq _ => by exact_mod_cast he q hq)
  have hbadprod : ∏ q ∈ K, (q : ℝ) ≤ (∏ q ∈ I, (e q : ℝ)) ^ (10 / 9 : ℝ) := by
    calc
      _ ≤ ∏ q ∈ K, (e q : ℝ) ^ (10 / 9 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hK
      _ = (∏ q ∈ K, (e q : ℝ)) ^ (10 / 9 : ℝ) :=
        Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _
      _ ≤ _ := Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hsmall (by norm_num)
  have hsplit : (∏ q ∈ J, (q : ℝ)) * (∏ q ∈ K, (q : ℝ)) = ∏ q ∈ I, (q : ℝ) := by
    simpa only [mul_comm] using (Finset.prod_sdiff (f := fun q : ℕ => (q : ℝ)) (Finset.filter_subset (fun q => (e q : ℝ) ≤ (q : ℝ) ^ (9 / 10 : ℝ)) I))
  have hden : 0 < (∏ q ∈ I, (e q : ℝ)) ^ (10 / 9 : ℝ) :=
    Real.rpow_pos_of_pos (Finset.prod_pos (fun q hq => by exact_mod_cast he q hq)) _
  apply (div_le_iff₀ hden).mpr
  rw [← hsplit]
  exact mul_le_mul_of_nonneg_left hbadprod (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))

theorem selectedAllocationProduct (I J : Finset ℕ) (e : ℕ → ℕ)
    (hJ : J ⊆ I) (hgood : ∀ q ∈ J, (e q : ℝ) ≤ (q : ℝ) ^ (9 / 10 : ℝ)) :
    (∏ q ∈ J, (e q : ℝ)) ≤ (∏ q ∈ J, (q : ℝ)) ^ (9 / 10 : ℝ) := by
  calc
    _ ≤ ∏ q ∈ J, (q : ℝ) ^ (9 / 10 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hgood
    _ = _ := Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _

#print axioms goodPrimeProduct
#print axioms selectedAllocationProduct
end AmicableCases



end


/- CaseOneSelection -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open scoped BigOperators

theorem caseOneSelectR {r0 p : ℕ} (hsf : Squarefree r0) {U : ℝ}
    (hU : 1 ≤ U) (hr0 : U < (r0 : ℝ))
    (hp : ∀ q ∈ r0.primeFactors, q < p) :
    ∃ R : ℕ, R ∣ r0 ∧ U < (R : ℝ) ∧ ((R.Prime ∧ R < p) ∨ (R : ℝ) ≤ U ^ 2) := by
  classical
  by_cases hlarge : ∃ q ∈ r0.primeFactors, U < (q : ℝ)
  · obtain ⟨q, hq, hqU⟩ := hlarge
    exact ⟨q, Nat.dvd_of_mem_primeFactors hq, hqU,
      Or.inl ⟨Nat.prime_of_mem_primeFactors hq, hp q hq⟩⟩
  · have hsmall : ∀ q ∈ r0.primeFactors, (q : ℝ) ≤ U := by
      intro q hq
      by_contra hh
      exact hlarge ⟨q, hq, lt_of_not_ge hh⟩
    obtain ⟨R, hR, hRU, hRupper⟩ := AmicableSelection.squarefreeDivisorCrossing hsf hU hr0 hsmall
    exact ⟨R, hR, hRU, Or.inr (by simpa [pow_two] using hRupper)⟩

/-- The numerical margin 1 - (4/5)(10/9) > 1/10 used for r_0. -/
theorem goodProductPowerLower {a r r0 x : ℝ} (hx : 1 < x) (hr : 0 < r)
    (hr0 : a / r ^ (10 / 9 : ℝ) ≤ r0)
    (ha : x ^ (199 / 200 : ℝ) ≤ a) (hrx : r ≤ x ^ (161 / 200 : ℝ)) :
    x ^ (1 / 10 : ℝ) < r0 := by
  have hx0 : 0 < x := by linarith
  have hden := Real.rpow_le_rpow hr.le hrx (by norm_num : (0 : ℝ) ≤ 10 / 9)
  have hratio : x ^ (199 / 200 : ℝ) / (x ^ (161 / 200 : ℝ)) ^ (10 / 9 : ℝ) ≤ a / r ^ (10 / 9 : ℝ) := by
    have ha0 : 0 ≤ a := (Real.rpow_nonneg hx0.le (199 / 200 : ℝ)).trans ha
    exact div_le_div₀ ha0 ha (Real.rpow_pos_of_pos hr _) hden
  have hid : x ^ (199 / 200 : ℝ) / (x ^ (161 / 200 : ℝ)) ^ (10 / 9 : ℝ) =
      x ^ (181 / 1800 : ℝ) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_sub hx0]
    norm_num
  rw [hid] at hratio
  exact (Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num : (1 / 10 : ℝ) < 181 / 1800)).trans_le
    (hratio.trans hr0)

#print axioms caseOneSelectR
#print axioms goodProductPowerLower
end AmicableCases


end


/- ComplementaryDivisor -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight AmicableAllocation
open scoped BigOperators

/-- Removing the factors assigned to R leaves the divisor of sigma(m) used in Case I. -/
theorem complementaryDivisor {a B R g r p : ℕ} (ha : Squarefree a) (hR : R ∣ a)
    (hBA : B.Coprime a) (hg : g ∣ sigma B) (hp : p + 1 = g * r)
    (e : ℕ → ℕ) (he : ∀ q ∈ a.primeFactors, e q ∣ q + 1)
    (heprod : ∏ q ∈ a.primeFactors, e q = r)
    (hgood : ∀ q ∈ R.primeFactors, (e q : ℝ) ≤ (q : ℝ) ^ (9 / 10 : ℝ)) :
    ∃ d : ℕ, d ∣ sigma (B * (a / R)) ∧ d * (∏ q ∈ R.primeFactors, e q) = p + 1 ∧
      (p : ℝ) / (R : ℝ) ^ (9 / 10 : ℝ) < d := by
  classical
  have hRsf := ha.squarefree_of_dvd hR
  have hRp : R.primeFactors ⊆ a.primeFactors := by
    intro q hq
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans hR, ha.ne_zero⟩
  let K := a.primeFactors \ R.primeFactors
  let d := g * ∏ q ∈ K, e q
  have hprodK : ∏ q ∈ K, q = a / R := by
    simpa only [Nat.prod_primeFactors_of_squarefree hRsf] using
      Nat.prod_primeFactors_sdiff_of_squarefree ha hRp
  have hKpf : (a / R).primeFactors = K := by
    rw [← hprodK]
    exact Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
  have hsig : sigma (a / R) = ∏ q ∈ K, (q + 1) := by
    rw [sigma_squarefree (ha.squarefree_of_dvd (Nat.div_dvd_of_dvd hR)), hKpf]
  have hddiv : d ∣ sigma (B * (a / R)) := by
    rw [sigma_mul (hBA.of_dvd_right (Nat.div_dvd_of_dvd hR)), hsig]
    exact mul_dvd_mul hg (Finset.prod_dvd_prod_of_dvd e (fun q => q + 1) (fun q hq => he q (Finset.mem_sdiff.mp hq).1))
  have heq : d * (∏ q ∈ R.primeFactors, e q) = p + 1 := by
    dsimp [d, K]
    rw [mul_assoc, Finset.prod_sdiff hRp, heprod, ← hp]
  have hbound := selectedAllocationProduct a.primeFactors R.primeFactors e hRp hgood
  have hRprod : (∏ q ∈ R.primeFactors, (q : ℝ)) = (R : ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hRsf)
  rw [hRprod] at hbound
  have heqR : (d : ℝ) * (∏ q ∈ R.primeFactors, (e q : ℝ)) = (p : ℝ) + 1 := by exact_mod_cast heq
  have hprod := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg d)
  refine ⟨d, hddiv, heq, ?_⟩
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hRsf.ne_zero) _)).mpr
  nlinarith

#print axioms complementaryDivisor
end AmicableCases



end


/- CaseOneWitness -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight AmicableAllocation Filter
open scoped BigOperators Topology

/-- Case I's construction from the amicable pair and its squarefree unitary factor. -/
theorem caseOneWitness {e : ℝ} (he : 0 < e) (he1 : e < 1 / 10) :
    ∀ᶠ x : ℝ in atTop, ∀ (n n' a B p : ℕ), Amicable n n' →
      (n : ℝ) ≤ x * Real.log x → (n' : ℝ) ≤ x * Real.log x →
      n' = B * a → Squarefree a → B.Coprime a → a.Coprime n →
      x ^ (199 / 200 : ℝ) ≤ (a : ℝ) →
      p.Prime → p ∣ n → p.Coprime n' → p + 1 ∣ sigma n →
      x ^ (e ^ 2) ≤ (p : ℝ) → (p : ℝ) ≤ x ^ (4 / 5 : ℝ) →
      (∀ q ∈ a.primeFactors, q < p) →
      ∃ m R d : ℕ, CaseOneData x e n' m R d p := by
  classical
  filter_upwards [AmicableAbsorption.constantLogAbsorb 2 (by norm_num : (0 : ℝ) < 1 / 200),
    eventually_gt_atTop (1 : ℝ)] with x htwo hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos hx
  intro n n' a B p hpair hnX hn'X hn' hsf hBA han halower hp hpn hpn' hpsigma hplower hpupper hprimes
  have hnpos := hpair.1
  have hn'pos := hpair.2.1
  have hapos : 0 < a := Nat.pos_of_ne_zero hsf.ne_zero
  have hBpos : 0 < B := by
    by_contra hh
    have hB0 : B = 0 := by omega
    simp [hn', hB0] at hn'pos
  have hsB : 0 < sigma B := by rw [sigma_eq_s_add_self]; omega
  have hdiv : p + 1 ∣ sigma B * sigma a := by
    have hs := amicable_sigma hpair
    rw [hs.1, ← hs.2, hn', sigma_mul hBA] at hpsigma
    exact hpsigma
  let g := Nat.gcd (p + 1) (sigma B)
  let r := (p + 1) / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgdiv : g ∣ p + 1 := Nat.gcd_dvd_left _ _
  have hgr : g * r = p + 1 := Nat.mul_div_cancel' hgdiv
  have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hgdiv) hg
  have hrdiv : r ∣ sigma a := quotientGcdDivides (by omega) hdiv
  have hrg : r ≤ p + 1 := Nat.div_le_self _ _
  have hrupper : (r : ℝ) ≤ x ^ (161 / 200 : ℝ) := by
    have hh2 : 2 ≤ x ^ (1 / 200 : ℝ) := by nlinarith
    have hp1 : 1 ≤ x ^ (4 / 5 : ℝ) := Real.one_le_rpow hx.le (by norm_num)
    calc
      (r : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hrg
      _ ≤ 2 * x ^ (4 / 5 : ℝ) := by linarith
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (4 / 5 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hx0]; norm_num
  rw [sigma_squarefree hsf] at hrdiv
  obtain ⟨f, hfdiv, hfprod⟩ := distributeDivisor a.primeFactors (fun q => q + 1) hrdiv
  have hfpos : ∀ q ∈ a.primeFactors, 0 < f q := by
    intro q hq
    exact Nat.pos_of_dvd_of_pos (hfdiv q hq) (by omega)
  let J := a.primeFactors.filter (fun q => (f q : ℝ) ≤ (q : ℝ) ^ (9 / 10 : ℝ))
  let r0 := ∏ q ∈ J, q
  have hJ : J ⊆ a.primeFactors := Finset.filter_subset _ _
  have hr0div : r0 ∣ a := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact Finset.prod_dvd_prod_of_subset J a.primeFactors (fun q => q) hJ
  have hr0sf := hsf.squarefree_of_dvd hr0div
  have hr0pf : r0.primeFactors = J := Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (hJ hq))
  have hgood := goodPrimeProduct a.primeFactors f (fun q hq => Nat.prime_of_mem_primeFactors hq) hfpos
  have hprodA : (∏ q ∈ a.primeFactors, (q : ℝ)) = (a : ℝ) := by
    simpa only [Nat.cast_prod] using congrArg (fun z : ℕ => (z : ℝ)) (Nat.prod_primeFactors_of_squarefree hsf)
  have hprodf : (∏ q ∈ a.primeFactors, (f q : ℝ)) = (r : ℝ) := by exact_mod_cast hfprod
  rw [hprodA, hprodf] at hgood
  have hgood' : (a : ℝ) / (r : ℝ) ^ (10 / 9 : ℝ) ≤ (r0 : ℝ) := by simpa only [r0, J, Nat.cast_prod] using hgood
  have hr0lower := goodProductPowerLower hx (by exact_mod_cast hrpos) hgood' halower hrupper
  have hU : 1 ≤ x ^ (e ^ 2 / 10) := Real.one_le_rpow hx.le (by positivity)
  have hU0 : x ^ (e ^ 2 / 10) < (r0 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (by nlinarith [sq_nonneg (e - 1 / 10)] : e ^ 2 / 10 ≤ 1 / 10)).trans_lt hr0lower
  obtain ⟨R, hRr0, hRlower, hRtypes⟩ := caseOneSelectR hr0sf hU hU0 (by
    intro q hq
    rw [hr0pf] at hq
    exact hprimes q (hJ hq))
  have hRa : R ∣ a := hRr0.trans hr0div
  have hRsf := hsf.squarefree_of_dvd hRa
  have hRpos : 0 < R := Nat.pos_of_ne_zero hRsf.ne_zero
  obtain ⟨d, hddiv, hdprod, hdsize⟩ := complementaryDivisor hsf hRa hBA
    (Nat.gcd_dvd_right _ _) hgr.symm f hfdiv hfprod (by
      intro q hq
      have hqr0 : q ∈ r0.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, (Nat.dvd_of_mem_primeFactors hq).trans hRr0, hr0sf.ne_zero⟩
      rw [hr0pf] at hqr0
      exact (Finset.mem_filter.mp hqr0).2)
  let m := B * (a / R)
  have hmR : n' = m * R := by dsimp [m]; rw [mul_assoc, Nat.div_mul_cancel hRa, hn']
  have hmpos : 0 < m := by
    by_contra hh
    have hm0 : m = 0 := by omega
    simp [hmR, hm0] at hn'pos
  have hcop : m.Coprime R := (hBA.of_dvd_right hRa).mul_left
    (Nat.coprime_of_squarefree_mul (show Squarefree (a / R * R) by rw [Nat.div_mul_cancel hRa]; exact hsf))
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (hdprod ▸ dvd_mul_right d (∏ q ∈ R.primeFactors, f q)) (by omega)
  refine ⟨m, R, d, hmpos, hRpos, hmR, hn'X, hp, ?_, hplower, hRlower,
    hcop, ?_, hpn', ?_, ?_, hdpos, hddiv, ?_, hdsize⟩
  · exact (by exact_mod_cast Nat.le_of_dvd hnpos hpn : (p : ℝ) ≤ n).trans hnX
  · rw [hpair.2.2.2.2]
    exact han.of_dvd_left hRa
  · rw [hpair.2.2.2.2]
    exact hpn
  · rcases hRtypes with hh | hh
    · exact Or.inl hh
    · right
      rw [← Real.rpow_mul_natCast hx0.le] at hh
      convert hh using 1 <;> ring
  · exact hdprod ▸ dvd_mul_right d (∏ q ∈ R.primeFactors, f q)

#print axioms caseOneWitness
end AmicableCases

end


/- DivisorPartition -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSelection
open scoped BigOperators

/-- Successively multiply primes until the prescribed threshold is first exceeded. -/
theorem squarefreePartition (a : ℕ) (ha : Squarefree a) {U B : ℝ} (hU : 1 ≤ U)
    (hprime : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ B) :
    ∃ V0 : ℕ, ∃ Vs : List ℕ, a = V0 * Vs.prod ∧ (V0 : ℝ) ≤ U ∧
      ∀ V ∈ Vs, U < (V : ℝ) ∧ (V : ℝ) ≤ U * B := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hsmall : (a : ℝ) ≤ U
    · exact ⟨a, [], by simp, hsmall, by simp⟩
    obtain ⟨D, hDa, hDU, hDB⟩ := squarefreeDivisorCrossing ha hU (lt_of_not_ge hsmall) hprime
    have hD1 : 1 < D := by
      have hh : (1 : ℝ) < D := hU.trans_lt hDU
      exact_mod_cast hh
    have hapos : 0 < a := Nat.pos_of_ne_zero ha.ne_zero
    have hrest : a / D < a := Nat.div_lt_self hapos hD1
    have hrestD : a / D ∣ a := Nat.div_dvd_of_dvd hDa
    obtain ⟨V0, Vs, heq, hV0, hVs⟩ := ih (a / D) hrest
      (ha.squarefree_of_dvd hrestD) (by
        intro p hp
        exact hprime p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hrestD, ha.ne_zero⟩))
    refine ⟨V0, D :: Vs, ?_, hV0, ?_⟩
    · have hh := Nat.mul_div_cancel' hDa
      rw [heq] at hh
      simpa only [List.prod_cons, mul_assoc, mul_left_comm] using hh.symm
    · intro V hV
      rcases List.mem_cons.mp hV with rfl | hV
      · exact ⟨hDU, hDB⟩
      · exact hVs V hV

#print axioms squarefreePartition
end AmicableSelection

end


/- RoughParts -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableWeight
open AmicableManuscript
open scoped BigOperators

noncomputable def roughPart (y : ℝ) (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => if (p : ℝ) ≤ y then 1 else p ^ e

theorem roughPart_pos (y : ℝ) (n : ℕ) : 0 < roughPart y n := by
  unfold roughPart Finsupp.prod
  apply Finset.prod_pos
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  dsimp only
  split_ifs
  · exact Nat.one_pos
  · exact pow_pos hprime.pos _

theorem small_mul_rough (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    smallPart y n * roughPart y n = n := by
  unfold smallPart roughPart Finsupp.prod
  rw [← Finset.prod_mul_distrib]
  have hh : (∏ p ∈ n.factorization.support,
      (if (p : ℝ) ≤ y then p ^ n.factorization p else 1) *
      (if (p : ℝ) ≤ y then 1 else p ^ n.factorization p)) =
      ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
    apply Finset.prod_congr rfl
    intro p hp
    split_ifs <;> simp
  rw [hh]
  exact Nat.prod_factorization_pow_eq_self hn

theorem roughPart_dvd (y : ℝ) {n : ℕ} (hn : n ≠ 0) : roughPart y n ∣ n := by
  exact (dvd_mul_left (roughPart y n) (smallPart y n)).trans (small_mul_rough y hn).dvd

theorem roughPart_primes (y : ℝ) (n : ℕ) {p : ℕ} (hp : p.Prime) (hpn : p ∣ roughPart y n) :
    y < (p : ℝ) := by
  classical
  unfold roughPart Finsupp.prod at hpn
  obtain ⟨q, hq, hpq⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpn
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (by simpa using hq)
  dsimp only at hpq
  split_ifs at hpq with hsmall
  · exact False.elim (hp.not_dvd_one hpq)
  · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp (hp.dvd_of_dvd_pow hpq)
    simpa only [heq] using lt_of_not_ge hsmall

theorem omegaProduct {ι : Type*} (I : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ I, f i ≠ 0) :
    ArithmeticFunction.cardFactors (∏ i ∈ I, f i) = ∑ i ∈ I, ArithmeticFunction.cardFactors (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ArithmeticFunction.cardFactors_mul
      (hf i (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr (fun j hj => hf j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

theorem omegaRoughPart (y : ℝ) (n : ℕ) :
    ArithmeticFunction.cardFactors (roughPart y n) = roughOmega y n := by
  unfold roughPart roughOmega Finsupp.prod Finsupp.sum
  rw [omegaProduct _ _ (by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    dsimp only
    split_ifs <;> simp_all [hpp.ne_zero])]
  apply Finset.sum_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  dsimp only
  split_ifs <;> simp [ArithmeticFunction.cardFactors_apply_prime_pow hpp]

theorem omegaDivisor {d n : ℕ} (hn : n ≠ 0) (hdn : d ∣ n) :
    ArithmeticFunction.cardFactors d ≤ ArithmeticFunction.cardFactors n := by
  have hd : d ≠ 0 := ne_zero_of_dvd_ne_zero hn hdn
  have heq := Nat.mul_div_cancel' hdn
  have hquot : n / d ≠ 0 := by
    intro h0
    simp [h0] at heq
    exact hn heq.symm
  rw [← heq, ArithmeticFunction.cardFactors_mul hd hquot]
  omega

theorem omegaLogBound {d : ℕ} (hd : 0 < d) {y : ℝ} (hy : 1 < y)
    (hprimes : ∀ p ∈ d.primeFactors, y ≤ (p : ℝ)) :
    (ArithmeticFunction.cardFactors d : ℝ) ≤ Real.log d / Real.log y := by
  have hsum : ArithmeticFunction.cardFactors d = ∑ p ∈ d.primeFactors, d.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp only [Finsupp.sum, Nat.support_factorization]
  have hpower : y ^ ArithmeticFunction.cardFactors d ≤ (d : ℝ) := by
    rw [hsum, ← Finset.prod_pow_eq_pow_sum]
    have hh : (∏ p ∈ d.primeFactors, (p : ℝ) ^ d.factorization p) = (d : ℝ) := by
      have heq := Nat.prod_factorization_pow_eq_self hd.ne'
      simp only [Finsupp.prod, Nat.support_factorization] at heq
      exact_mod_cast heq
    rw [← hh]
    exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (by linarith) _)
      (fun p hp => pow_le_pow_left₀ (by linarith) (hprimes p hp) _)
  have hh := Real.log_le_log (pow_pos (by linarith : 0 < y) _) hpower
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ (Real.log_pos hy)).mpr hh

#print axioms roughPart_pos
#print axioms small_mul_rough
#print axioms roughPart_dvd
#print axioms roughPart_primes
#print axioms omegaProduct
#print axioms omegaRoughPart
#print axioms omegaDivisor
#print axioms omegaLogBound
end AmicableWeight



end


/- IndexedPartition -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSelection
open AmicableManuscript AmicableWeight
open scoped BigOperators

theorem indexedSquarefreePartition (a : ℕ) (ha : Squarefree a) {U B : ℝ} (hU : 1 ≤ U)
    (hprime : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ B) :
    ∃ k : ℕ, ∃ V : Fin (k + 1) → ℕ, (∏ i, V i) = a ∧ (V 0 : ℝ) ≤ U ∧
      ∀ i, i ≠ 0 → U < (V i : ℝ) ∧ (V i : ℝ) ≤ U * B := by
  obtain ⟨V0, Vs, heq, hV0, hVs⟩ := squarefreePartition a ha hU hprime
  refine ⟨Vs.length, (fun i => Fin.cases V0 Vs.get i), ?_, ?_, ?_⟩
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    rw [← List.prod_ofFn, List.ofFn_get]
    exact heq.symm
  · simpa only [Fin.cases_zero] using hV0
  · intro i hi
    refine Fin.cases (fun h => False.elim (h rfl)) (fun j _ => ?_) i hi
    exact hVs (Vs.get j) (List.get_mem Vs j)

theorem sigmaProductSquarefree {ι : Type*} (I : Finset ι) (f : ι → ℕ)
    (hsf : Squarefree (∏ i ∈ I, f i)) : sigma (∏ i ∈ I, f i) = ∏ i ∈ I, sigma (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [sigma]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi] at hsf ⊢
    rw [sigma_mul (Nat.coprime_of_squarefree_mul hsf), Finset.prod_insert hi,
      ih (hsf.squarefree_of_dvd (dvd_mul_left _ _))]

theorem partitionAllocation {ι : Type*} (I : Finset ι) (V : ι → ℕ) {a r : ℕ}
    (ha : Squarefree a) (hprod : ∏ i ∈ I, V i = a) (hr : r ∣ sigma a) :
    ∃ d : ι → ℕ, (∏ i ∈ I, d i) = r ∧ ∀ i ∈ I, d i ∣ sigma (V i) := by
  have heq : sigma a = ∏ i ∈ I, sigma (V i) := by
    rw [← hprod]
    exact sigmaProductSquarefree I V (hprod ▸ ha)
  rw [heq] at hr
  obtain ⟨d, hd, hdprod⟩ := AmicableAllocation.distributeDivisor I (fun i => sigma (V i)) hr
  exact ⟨d, hdprod, hd⟩

theorem partitionCostSum {ι : Type*} (I : Finset ι) (V d : ι → ℕ) {a r : ℕ} (t : ℝ)
    (hV : ∀ i ∈ I, 0 < V i) (hd : ∀ i ∈ I, 0 < d i)
    (ha : ∏ i ∈ I, V i = a) (hr : ∏ i ∈ I, d i = r) :
    ∑ i ∈ I, (Real.log ((V i : ℝ) / d i) + t * (ArithmeticFunction.cardFactors (d i) : ℝ)) =
      Real.log ((a : ℝ) / r) + t * (ArithmeticFunction.cardFactors r : ℝ) := by
  have hapos : 0 < a := ha ▸ Finset.prod_pos hV
  have hrpos : 0 < r := hr ▸ Finset.prod_pos hd
  have hlogV : ∑ i ∈ I, Real.log (V i : ℝ) = Real.log (a : ℝ) := by
    rw [← Real.log_prod (fun i hi => by exact_mod_cast (hV i hi).ne'), ← Nat.cast_prod, ha]
  have hlogd : ∑ i ∈ I, Real.log (d i : ℝ) = Real.log (r : ℝ) := by
    rw [← Real.log_prod (fun i hi => by exact_mod_cast (hd i hi).ne'), ← Nat.cast_prod, hr]
  have homega : (∑ i ∈ I, (ArithmeticFunction.cardFactors (d i) : ℝ)) =
      (ArithmeticFunction.cardFactors r : ℝ) := by
    have hh := omegaProduct I d (fun i hi => (hd i hi).ne')
    rw [hr] at hh
    exact_mod_cast hh.symm
  calc
    _ = ∑ i ∈ I, (Real.log (V i : ℝ) - Real.log (d i : ℝ) + t * (ArithmeticFunction.cardFactors (d i) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Real.log_div (by exact_mod_cast (hV i hi).ne') (by exact_mod_cast (hd i hi).ne')]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlogV, hlogd, homega,
        Real.log_div (by exact_mod_cast hapos.ne') (by exact_mod_cast hrpos.ne')]

#print axioms indexedSquarefreePartition
#print axioms sigmaProductSquarefree
#print axioms partitionAllocation
#print axioms partitionCostSum
end AmicableSelection

end


/- CaseTwoSelection -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript
open scoped BigOperators

noncomputable def selectionGap (e : ℝ) : ℝ :=
  (1 / 2 - e) * (1 - 2 * e - 3 * e ^ 2) - (1 / 2 - 3 * e + e ^ 2)

theorem selectionGap_pos {e : ℝ} (he : 0 < e) (he1 : e < 1 / 10) : 0 < selectionGap e :=
  sub_pos.mpr (averagingGapPositive e he he1)

/-- The averaging argument, including the discarded term indexed by zero. -/
theorem caseTwoSelectIndex {ι : Type*} (I : Finset ι) (hI : I.Nonempty)
    (cost weight : ι → ℝ) (cost0 e E delta : ℝ)
    (he : 0 < e) (he1 : e < 1 / 10) (hE : 0 < E)
    (hd0 : 0 ≤ delta) (hd : delta ≤ selectionGap e / 4)
    (hzero : -delta * E ≤ cost0)
    (hcost : cost0 + ∑ i ∈ I, cost i ≤ (1 / 2 - 3 * e + e ^ 2 + delta) * E)
    (hweight : (1 - 2 * e - 3 * e ^ 2 - delta) * E ≤ ∑ i ∈ I, weight i) :
    ∃ i ∈ I, cost i ≤ (1 / 2 - e) * weight i := by
  apply weightedSelection I hI cost weight (1 / 2 - e)
  have hc : 0 < 1 / 2 - e := by linarith
  have hupper : ∑ i ∈ I, cost i ≤ (1 / 2 - 3 * e + e ^ 2 + 2 * delta) * E := by
    nlinarith
  have hlower := mul_le_mul_of_nonneg_left hweight hc.le
  have hgap := selectionGap_pos he he1
  have hcoef : 1 / 2 - 3 * e + e ^ 2 + 2 * delta ≤
      (1 / 2 - e) * (1 - 2 * e - 3 * e ^ 2 - delta) := by
    dsimp [selectionGap] at hd hgap
    nlinarith
  have hmid := mul_le_mul_of_nonneg_right hcoef hE.le
  nlinarith

theorem caseTwoBudgetFromLog {x e : ℝ} {V d : ℕ}
    (hx : 1 < x) (he : 0 < e) (he1 : e < 1 / 10) (hV : 1 < V) (hd : 0 < d)
    (hVupper : (V : ℝ) ≤ x ^ (2 * e + 4 * e ^ 2))
    (hcost : Real.log ((V : ℝ) / d) + Real.log (Real.log x) * (ArithmeticFunction.cardFactors d : ℝ) ≤
      (1 / 2 - e) * Real.log (V : ℝ)) :
    1 < d ∧ ((V : ℝ) / d) *
      Real.exp ((ArithmeticFunction.cardFactors d : ℝ) * Real.log (Real.log x)) ≤ x ^ (e - 4 * e ^ 3) := by
  have hVpos : (0 : ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hx0 : 0 < x := by linarith
  have hc : 0 < 1 / 2 - e := by linarith
  constructor
  · by_contra hh
    have hd1 : d = 1 := by omega
    rw [hd1] at hcost
    simp only [Nat.cast_one, div_one, ArithmeticFunction.cardFactors_one, Nat.cast_zero, mul_zero, add_zero] at hcost
    have hlV : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast hV)
    nlinarith
  · have hlogV := Real.log_le_log hVpos hVupper
    rw [Real.log_rpow hx0] at hlogV
    have hmult := mul_le_mul_of_nonneg_left hlogV hc.le
    have hbound : Real.log ((V : ℝ) / d) +
        (ArithmeticFunction.cardFactors d : ℝ) * Real.log (Real.log x) ≤
        Real.log x * (e - 4 * e ^ 3) := by
      have hid := caseTwoSavingIdentity e
      nlinarith
    have hh := Real.exp_le_exp.mpr hbound
    rw [Real.exp_add, Real.exp_log (div_pos hVpos hdpos), ← Real.rpow_def_of_pos hx0] at hh
    exact hh

#print axioms selectionGap_pos
#print axioms caseTwoSelectIndex
#print axioms caseTwoBudgetFromLog
end AmicableCases

end


/- CaseTwoSelectedDivisor -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight AmicableSelection Filter
open scoped BigOperators Topology

/-- Selection from the actual divisor partition, including the term indexed by zero. -/
theorem caseTwoSelectedDivisor {e delta : ℝ} (he : 0 < e) (he1 : e < 1 / 10)
    (hd0 : 0 < delta) (hd : delta ≤ selectionGap e / 4) :
    ∀ᶠ x : ℝ in atTop, ∀ (k : ℕ) (V d : Fin (k + 1) → ℕ) (a r : ℕ),
      (∀ i, 0 < V i) → (∀ i, 0 < d i) →
      (∏ i, V i) = a → (∏ i, d i) = r →
      (∀ i, d i ∣ sigma (V i)) →
      (∀ i, (V i : ℝ) ≤ x * Real.log x) →
      (V 0 : ℝ) ≤ x ^ (2 * e + 3 * e ^ 2) →
      (∀ i, i ≠ 0 → x ^ (2 * e + 3 * e ^ 2) < (V i : ℝ) ∧
        (V i : ℝ) ≤ x ^ (2 * e + 4 * e ^ 2)) →
      (1 - delta) * Real.log x ≤ Real.log (a : ℝ) →
      Real.log ((a : ℝ) / r) + Real.log (Real.log x) * (ArithmeticFunction.cardFactors r : ℝ) ≤
        (1 / 2 - 3 * e + e ^ 2 + delta) * Real.log x →
      (∀ q ∈ r.primeFactors, Real.log x ≤ (q : ℝ)) →
      ∃ i, i ≠ 0 ∧ 1 < d i ∧
        (ArithmeticFunction.cardFactors (d i) : ℝ) ≤ Real.log x / Real.log (Real.log x) ∧
        ((V i : ℝ) / d i) * Real.exp ((ArithmeticFunction.cardFactors (d i) : ℝ) * Real.log (Real.log x)) ≤
          x ^ (e - 4 * e ^ 3) := by
  classical
  filter_upwards [AmicableSigmaBounds.sigmaUniformRatio hd0,
    AmicableSigmaBounds.sigmaUniformRatio (by norm_num : (0 : ℝ) < 1 / 10),
    eventually_gt_atTop (Real.exp 2)] with x hsigma hsigma1 hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hlog1 : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 2) hx
    rw [Real.log_exp] at hh
    linarith
  have ht : 0 ≤ Real.log (Real.log x) := (Real.log_pos hlog1).le
  intro k V d a r hVpos hdpos hVa hdr hdV hVX hV0 hVr halog htotal hprimes
  let I := Finset.univ.erase (0 : Fin (k + 1))
  let cost := fun i => Real.log ((V i : ℝ) / d i) +
    Real.log (Real.log x) * (ArithmeticFunction.cardFactors (d i) : ℝ)
  let weight := fun i => Real.log (V i : ℝ)
  have hapos : 0 < a := hVa ▸ Finset.prod_pos (fun i _ => hVpos i)
  have hrpos : 0 < r := hdr ▸ Finset.prod_pos (fun i _ => hdpos i)
  have hsum : cost 0 + ∑ i ∈ I, cost i =
      Real.log ((a : ℝ) / r) + Real.log (Real.log x) * (ArithmeticFunction.cardFactors r : ℝ) := by
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact partitionCostSum Finset.univ V d _ (fun i _ => hVpos i) (fun i _ => hdpos i) hVa hdr
  have hweight : (1 - 2 * e - 3 * e ^ 2 - delta) * Real.log x ≤ ∑ i ∈ I, weight i := by
    have hlogs : ∑ i, weight i = Real.log (a : ℝ) := by
      dsimp [weight]
      rw [← Real.log_prod (fun i _ => by exact_mod_cast (hVpos i).ne'), ← Nat.cast_prod, hVa]
    have hzero := Real.log_le_log (by exact_mod_cast hVpos 0 : (0 : ℝ) < V 0) hV0
    rw [Real.log_rpow hx0] at hzero
    have hsplit : (∑ i ∈ I, weight i) + weight 0 = Real.log (a : ℝ) := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      exact hlogs
    dsimp [weight] at hsplit
    nlinarith
  have hzero : -delta * Real.log x ≤ cost 0 := by
    have hdle : (d 0 : ℝ) ≤ (V 0 : ℝ) * x ^ delta :=
      (show (d 0 : ℝ) ≤ sigma (V 0) by exact_mod_cast Nat.le_of_dvd (show 0 < sigma (V 0) by rw [sigma_eq_s_add_self]; have := hVpos 0; omega) (hdV 0)).trans
        (hsigma _ (hVX 0))
    have hh := Real.log_le_log (by exact_mod_cast hdpos 0 : (0 : ℝ) < d 0) hdle
    rw [Real.log_mul (by exact_mod_cast (hVpos 0).ne') (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at hh
    dsimp [cost]
    rw [Real.log_div (by exact_mod_cast (hVpos 0).ne') (by exact_mod_cast (hdpos 0).ne')]
    have hnon := mul_nonneg ht (Nat.cast_nonneg (ArithmeticFunction.cardFactors (d 0)))
    linarith
  have hI : I.Nonempty := by
    by_contra hh
    have hnil : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    rw [hnil, Finset.sum_empty] at hweight
    have hgapupper : selectionGap e < 1 := by dsimp [selectionGap]; nlinarith [sq_nonneg e, mul_nonneg he.le (sq_nonneg e)]
    have hcoef : 0 < 1 - 2 * e - 3 * e ^ 2 - delta := by nlinarith [sq_nonneg (e - 1 / 10)]
    exact (not_le_of_gt (mul_pos hcoef hlog)) hweight
  obtain ⟨i, hi, hcost⟩ := caseTwoSelectIndex I hI cost weight (cost 0) e (Real.log x) delta
    he he1 hlog hd0.le hd hzero (hsum ▸ htotal) hweight
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hVone : 1 < V i := by
    have hp : 1 ≤ x ^ (2 * e + 3 * e ^ 2) := Real.one_le_rpow hx1.le (by positivity)
    exact_mod_cast hp.trans_lt (hVr i hi0).1
  obtain ⟨hdone, hbudget⟩ := caseTwoBudgetFromLog hx1 he he1 hVone (hdpos i) (hVr i hi0).2 hcost
  refine ⟨i, hi0, hdone, ?_, hbudget⟩
  have hdir : d i ∣ r := by
    rw [← hdr]
    exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hpdi : ∀ q ∈ (d i).primeFactors, Real.log x ≤ (q : ℝ) := by
    intro q hq
    exact hprimes q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans hdir, hrpos.ne'⟩)
  have hO := omegaLogBound (hdpos i) hlog1 hpdi
  have hdX : (d i : ℝ) ≤ x := by
    have hdle : (d i : ℝ) ≤ sigma (V i) := by
      exact_mod_cast Nat.le_of_dvd (show 0 < sigma (V i) by rw [sigma_eq_s_add_self]; have := hVpos i; omega) (hdV i)
    calc
      _ ≤ (V i : ℝ) * x ^ (1 / 10 : ℝ) := hdle.trans (hsigma1 _ (hVX i))
      _ ≤ x ^ (2 * e + 4 * e ^ 2) * x ^ (1 / 10 : ℝ) := by gcongr; exact (hVr i hi0).2
      _ = x ^ (2 * e + 4 * e ^ 2 + 1 / 10) := (Real.rpow_add hx0 _ _).symm
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by nlinarith [sq_nonneg (e - 1 / 10)])
      _ = x := Real.rpow_one x
  exact hO.trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hdpos i) hdX) ht)

#print axioms caseTwoSelectedDivisor
end AmicableCases

end


/- SharpFactorCost -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableGcdCounting
open AmicableManuscript

/-- The cancellation of log log log in the manuscript's multiplicative-partition count. -/
theorem sharpFactorCost {K C t : ℝ} (hK : 0 ≤ K) (hC : 1 ≤ C) (ht : 0 < t)
    (hKt : K ≤ C * t) (d : ℕ)
    (hJ : (ArithmeticFunction.cardFactors d : ℝ) ≤ Real.exp t / t) :
    factorCost K d ≤ Real.exp ((ArithmeticFunction.cardFactors d : ℝ) * t +
      Real.log (2 * C) * Real.exp t / t) := by
  let J := ArithmeticFunction.cardFactors d
  have hbase : 2 * K * (J : ℝ) ≤ 2 * C * Real.exp t := by
    have h1 := mul_le_mul_of_nonneg_right hKt (show 0 ≤ 2 * (J : ℝ) by positivity)
    have h2 := (le_div_iff₀ ht).mp hJ
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C by positivity)
    nlinarith
  have hp : (2 * K * (J : ℝ)) ^ J ≤ (2 * C * Real.exp t) ^ J := by
    gcongr
  have hid : (2 * C * Real.exp t) ^ J = Real.exp ((Real.log (2 * C) + t) * J) := by
    rw [mul_comm (Real.log (2 * C) + t), Real.exp_nat_mul, Real.exp_add,
      Real.exp_log (by positivity : 0 < 2 * C)]
  have hlog : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have he : (Real.log (2 * C) + t) * (J : ℝ) ≤
      (J : ℝ) * t + Real.log (2 * C) * Real.exp t / t := by
    have hh := mul_le_mul_of_nonneg_left hJ hlog
    change Real.log (2 * C) * (J : ℝ) ≤ Real.log (2 * C) * (Real.exp t / t) at hh
    rw [← mul_div_assoc] at hh
    nlinarith
  calc
    factorCost K d = (2 * K * (J : ℝ)) ^ J := by simp only [factorCost, J, mul_pow]
    _ ≤ (2 * C * Real.exp t) ^ J := hp
    _ = Real.exp ((Real.log (2 * C) + t) * J) := hid
    _ ≤ _ := Real.exp_le_exp.mpr he

#print axioms sharpFactorCost
end AmicableGcdCounting




end


/- CaseTwoBudget -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableSigmaCounting AmicableGcdCounting
open scoped BigOperators

/-- The last reciprocal-sum calculation of Case II, with its error term explicit. -/
theorem caseTwoBudgetCount (F : Finset ℕ) (M d : ℕ) (K C t B : ℝ)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (ht : 0 < t) (hB : 0 ≤ B)
    (hKt : K ≤ C * t) (hd : 0 < d)
    (hJ : (ArithmeticFunction.cardFactors d : ℝ) ≤ Real.exp t / t)
    (hprime : ∀ a : ℕ, 0 < a →
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ a ∣ p + 1), (1 : ℝ) / p ≤ K / a.totient)
    (hF : ∀ V ∈ F, Squarefree V ∧ V ≤ M ∧ d ∣ sigma V ∧
      ((V : ℝ) / d) * Real.exp ((ArithmeticFunction.cardFactors d : ℝ) * t) ≤ B) :
    (F.card : ℝ) ≤ 2 * B * Real.exp (Real.log (2 * C) * Real.exp t / t) *
      (⌊Real.log M / Real.log 2⌋₊ + 1 : ℕ) := by
  let J := ArithmeticFunction.cardFactors d
  let E := Real.exp ((J : ℝ) * t)
  let T := B * d / E
  have hE : 0 < E := Real.exp_pos _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hsize : ∀ V ∈ F, (V : ℝ) ≤ T := by
    intro V hV
    apply (le_div_iff₀ hE).mpr
    have hh := (hF V hV).2.2.2
    change ((V : ℝ) / d) * E ≤ B at hh
    rw [div_mul_eq_mul_div] at hh
    exact (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mp hh
  have hsum := sigmaReciprocalBound F M d K hK hd hprime (fun V hV =>
    ⟨(hF V hV).1, (hF V hV).2.1, (hF V hV).2.2.1⟩)
  have hcard : (F.card : ℝ) ≤ T * ∑ V ∈ F, (1 : ℝ) / V := by
    rw [Finset.mul_sum]
    calc
      (F.card : ℝ) = ∑ _ ∈ F, (1 : ℝ) := by simp
      _ ≤ ∑ V ∈ F, T * (1 / V) := by
        apply Finset.sum_le_sum
        intro V hV
        have hpos : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero (hF V hV).1.ne_zero
        simpa [div_eq_mul_inv] using (le_div_iff₀ hpos).mpr (by simpa using hsize V hV)
  have hcost := sharpFactorCost (show 0 ≤ K by linarith) hC ht hKt d hJ
  have hs' : ∑ V ∈ F, (1 : ℝ) / V ≤
      2 * (Real.exp ((J : ℝ) * t + Real.log (2 * C) * Real.exp t / t) / d) *
        (⌊Real.log M / Real.log 2⌋₊ + 1 : ℕ) := by
    apply hsum.trans
    change 2 * (factorCost K d / d) * _ ≤ _
    gcongr
  have hfin := hcard.trans (mul_le_mul_of_nonneg_left hs' hT)
  convert hfin using 1
  dsimp [T, E]
  rw [Real.exp_add]
  field_simp [(Real.exp_pos ((J : ℝ) * t)).ne', (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)]
  <;> ring

#print axioms caseTwoBudgetCount
end AmicableCases

end


/- PrimeInputUniform -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableSigmaCounting
open Filter
open scoped Topology BigOperators

theorem primeInputUniform : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    1 ≤ Real.log (Real.log x) ∧ ∀ M : ℕ, 3 ≤ M → (M : ℝ) ≤ x * Real.log x →
    ∀ d : ℕ, 0 < d →
      ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime ∧ d ∣ p + 1), (1 : ℝ) / p ≤
        (C * Real.log (Real.log x)) / d.totient := by
  obtain ⟨C, hC, hc⟩ := primeReciprocalInput
  refine ⟨3 * C, by linarith, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (1 : ℝ)), eventually_gt_atTop (1 : ℝ)] with x ht hx
  change 1 ≤ Real.log (Real.log x) at ht
  refine ⟨ht, ?_⟩
  intro M hM hMX d hd
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hMxx : (M : ℝ) ≤ x ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos hx0
    nlinarith
  have hlog : Real.log (M : ℝ) ≤ 2 * Real.log x := by
    have hh := Real.log_le_log hm0 hMxx
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hll : Real.log (Real.log (M : ℝ)) ≤ 2 * Real.log (Real.log x) := by
    have hh := Real.log_le_log hlogM hlog
    rw [Real.log_mul (by norm_num) (Real.log_pos hx).ne'] at hh
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  apply (hc M hM d hd).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith

theorem partitionErrorAbsorb (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (Real.log (2 * C) * Real.log x / Real.log (Real.log x)) ≤ x ^ a := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hz : Tendsto (fun x : ℝ => Real.log (2 * C) / Real.log (Real.log x)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ht.inv_tendsto_atTop.const_mul (Real.log (2 * C))
  filter_upwards [hz.eventually (gt_mem_nhds ha), eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_right hx.le (Real.log_pos hx1).le
  convert hh using 1 <;> ring

#print axioms primeInputUniform
#print axioms partitionErrorAbsorb
end AmicableSigmaCounting


end


/- CaseTwoUniform -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableSigmaCounting Filter
open scoped Topology BigOperators

theorem caseTwoBudgetUniform {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ (F : Finset ℕ) (d : ℕ) (B : ℝ),
      0 < d → 0 ≤ B →
      (ArithmeticFunction.cardFactors d : ℝ) ≤ Real.log x / Real.log (Real.log x) →
      (∀ V ∈ F, Squarefree V ∧ (V : ℝ) ≤ x * Real.log x ∧ d ∣ sigma V ∧
        ((V : ℝ) / d) * Real.exp ((ArithmeticFunction.cardFactors d : ℝ) * Real.log (Real.log x)) ≤ B) →
      (F.card : ℝ) ≤ B * x ^ a := by
  classical
  obtain ⟨C, hC, hprime⟩ := primeInputUniform
  filter_upwards [hprime, partitionErrorAbsorb C (show 0 < a / 2 by positivity),
    AmicableAbsorption.constantLogAbsorb (4 / Real.log 2 + 2) (show 0 < a / 2 by positivity),
    eventually_gt_atTop (3 : ℝ)] with x hxprime hxerr hxdy hx3
  intro F d B hd hB hJ hF
  let M := ⌊x * Real.log x⌋₊
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have ht : 0 < Real.log (Real.log x) := by linarith [hxprime.1]
  have hlog1 : 1 < Real.log x := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans hx3)
  have hX : (3 : ℝ) ≤ x * Real.log x := by nlinarith
  have hM : 3 ≤ M := Nat.le_floor hX
  have hMX : (M : ℝ) ≤ x * Real.log x := Nat.floor_le (by positivity)
  let K := C * Real.log (Real.log x)
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [hxprime.1]
  have hbound := caseTwoBudgetCount F M d K C (Real.log (Real.log x)) B hK hC ht hB le_rfl hd
    (by simpa only [Real.exp_log (Real.log_pos hx1)] using hJ)
    (hxprime.2 M hM hMX) (by
      intro V hV
      exact ⟨(hF V hV).1, Nat.le_floor (hF V hV).2.1, (hF V hV).2.2⟩)
  rw [Real.exp_log (Real.log_pos hx1)] at hbound
  -- Bound the dyadic factor at M <= x^2 by twice its counterpart at floor(x),
  -- or directly by a constant times log x.
  have hMxx : (M : ℝ) ≤ x ^ 2 := by
    have hh := Real.log_le_sub_one_of_pos hx0
    nlinarith
  have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log x := by
    have hh := Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hMxx
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hD : 2 * (⌊Real.log M / Real.log 2⌋₊ + 1 : ℕ) ≤
      (4 / Real.log 2 + 2) * (1 + Real.log x) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have hf := Nat.floor_le (div_nonneg hlogM0 hlog2.le)
    have hh := div_le_div_of_nonneg_right hlogM hlog2.le
    have hi : 0 < 1 / Real.log 2 := one_div_pos.mpr hlog2
    push_cast
    simp only [div_eq_mul_inv, one_mul] at hf hh hi ⊢
    nlinarith
  -- This constant is absorbed separately below, without an error depending on d.
  have hfinal : (F.card : ℝ) ≤ B * x ^ (a / 2) *
      ((4 / Real.log 2 + 2) * (1 + Real.log x)) := by
    have hh := mul_le_mul_of_nonneg_left hxerr (show 0 ≤ 2 * B by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (⌊Real.log M / Real.log 2⌋₊ + 1))
    have hD' := mul_le_mul_of_nonneg_left hD (show 0 ≤ B * x ^ (a / 2) by positivity)
    nlinarith
  -- Filled by the uniform constant-log absorption chosen before fixing F,d,B.
  exact hfinal.trans (by
    have hneeded : (4 / Real.log 2 + 2) * (1 + Real.log x) ≤ x ^ (a / 2) := by
      exact hxdy
    calc
      _ ≤ B * x ^ (a / 2) * x ^ (a / 2) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring)

#print axioms caseTwoBudgetUniform
end AmicableCases



end


/- CaseTwoCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableCounting Filter
open scoped Topology

/-- Data supplied by the divisor selection in Case II; this is a predicate, not an axiom. -/
structure CaseTwoData (x e : ℝ) (n m R d V : ℕ) : Prop where
  mpos : 0 < m
  Rpos : 0 < R
  eqn : n = m * R
  nbound : (n : ℝ) ≤ x * Real.log x
  Rlower : x ^ e ≤ (R : ℝ)
  Rupper : (R : ℝ) ≤ x ^ (e + e ^ 2)
  coprime : m.Coprime R
  crossR : R.Coprime (s n)
  crossV : V.Coprime n
  partner : V ∣ s n
  squarefree : Squarefree V
  Vbound : (V : ℝ) ≤ x * Real.log x
  Vlower : x ^ (2 * e + 3 * e ^ 2) ≤ (V : ℝ)
  dpos : 0 < d
  dm : d ∣ sigma m
  dV : d ∣ sigma V
  omega : (ArithmeticFunction.cardFactors d : ℝ) ≤ Real.log x / Real.log (Real.log x)
  budget : ((V : ℝ) / d) * Real.exp ((ArithmeticFunction.cardFactors d : ℝ) * Real.log (Real.log x)) ≤
    x ^ (e - 4 * e ^ 3)

/-- All sums in the final paragraph of Case II, including reconstruction and divisor choices. -/
theorem caseTwoCounting {e a : ℝ} (he : 0 < e) (he1 : e < 1 / 10) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
      (∀ n ∈ F, ∃ m R d V : ℕ, CaseTwoData x e n m R d V) →
      (F.card : ℝ) ≤ x ^ (1 - 4 * e ^ 3 + a) := by
  classical
  have hu : e + e ^ 2 ≤ (1 : ℝ) := by nlinarith
  have hgap : 2 * (e + e ^ 2) < 2 * e + 3 * e ^ 2 := by nlinarith [sq_pos_of_pos he]
  filter_upwards [caseTwoBudgetUniform (show 0 < a / 4 by positivity),
    AmicableDivisors.sigmaDivisorCountUniform (show 0 < a / 4 by positivity),
    reconstructionPowerGap hu hgap,
    AmicableAbsorption.constantLogAbsorb 1 (show 0 < a / 2 by positivity),
    eventually_gt_atTop (1 : ℝ)] with x hbudget hdiv hrec hlog hx
  intro F hF
  choose! m R d V hw using hF
  let M := ⌊x * Real.log x / x ^ e⌋₊
  have hx0 : 0 < x := by linarith
  have hpow : 0 < x ^ e := Real.rpow_pos_of_pos hx0 e
  have hmX : ∀ n ∈ F, (m n : ℝ) ≤ x * Real.log x := by
    intro n hn
    have hh : m n ≤ n := (Nat.le_mul_of_pos_right _ (hw n hn).Rpos).trans_eq (hw n hn).eqn.symm
    exact (by exact_mod_cast hh : (m n : ℝ) ≤ n).trans (hw n hn).nbound
  have hmM : ∀ n ∈ F, 0 < m n ∧ m n ≤ M := by
    intro n hn
    refine ⟨(hw n hn).mpos, Nat.le_floor ?_⟩
    apply (le_div_iff₀ hpow).mpr
    have heq : (n : ℝ) = (m n : ℝ) * R n := by exact_mod_cast (hw n hn).eqn
    have hh := mul_le_mul_of_nonneg_left (hw n hn).Rlower (Nat.cast_nonneg (m n))
    nlinarith [(hw n hn).nbound]
  have hdcount : ∀ j ∈ F.image m,
      (((F.filter (fun n => m n = j)).image d).card : ℝ) ≤ x ^ (a / 4) := by
    intro j hj
    obtain ⟨n0, hn0, heq0⟩ := Finset.mem_image.mp hj
    subst j
    have hspos : 0 < sigma (m n0) := by rw [sigma_eq_s_add_self]; have := (hw n0 hn0).mpos; omega
    have hsub : (F.filter (fun n => m n = m n0)).image d ⊆ (sigma (m n0)).divisors := by
      intro k hk
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hnF, heqm⟩ := Finset.mem_filter.mp hn
      exact Nat.mem_divisors.mpr ⟨heqm ▸ (hw n hnF).dm, hspos.ne'⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hdiv (m n0) (hmX n0 hn0))
  have hVcount : ∀ j ∈ F.image m, ∀ k ∈ (F.filter (fun n => m n = j)).image d,
      (((F.filter (fun n => m n = j ∧ d n = k)).image V).card : ℝ) ≤
        x ^ (e - 4 * e ^ 3 + a / 4) := by
    intro j hj k hk
    obtain ⟨n0, hn0, heq0⟩ := Finset.mem_image.mp hk
    have hn0F := (Finset.mem_filter.mp hn0).1
    have hh := hbudget ((F.filter (fun n => m n = j ∧ d n = k)).image V) k
      (x ^ (e - 4 * e ^ 3)) (heq0 ▸ (hw n0 hn0F).dpos) (by positivity)
      (heq0 ▸ (hw n0 hn0F).omega) (by
        intro W hW
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨hnF, hmj, hdk⟩ := Finset.mem_filter.mp hn
        refine ⟨(hw n hnF).squarefree, (hw n hnF).Vbound, ?_, ?_⟩
        · exact hdk ▸ (hw n hnF).dV
        · exact hdk ▸ (hw n hnF).budget)
    simpa only [← Real.rpow_add hx0] using hh
  have huniq : ∀ n1 ∈ F, ∀ n2 ∈ F, m n1 = m n2 → V n1 = V n2 → n1 = n2 := by
    intro n1 hn1 n2 hn2 hm hV
    have hR : R n1 = R n2 := by
      apply hrec (m n1) (V n1) (R n1) (R n2) (hw n1 hn1).Rpos (hw n2 hn2).Rpos
        (hw n1 hn1).Rupper (hw n2 hn2).Rupper (hw n1 hn1).Vlower (hw n1 hn1).coprime
      · simpa only [hm] using (hw n2 hn2).coprime
      · simpa only [← (hw n1 hn1).eqn] using (hw n1 hn1).crossR
      · simpa only [hm, ← (hw n2 hn2).eqn] using (hw n2 hn2).crossR
      · simpa only [← (hw n1 hn1).eqn] using (hw n1 hn1).crossV
      · simpa only [← (hw n1 hn1).eqn] using (hw n1 hn1).partner
      · simpa only [hm, hV, ← (hw n2 hn2).eqn] using (hw n2 hn2).partner
    rw [(hw n1 hn1).eqn, (hw n2 hn2).eqn, hm, hR]
  have hc := threeWitnessCount F m d V M (x ^ (a / 4)) (x ^ (e - 4 * e ^ 3 + a / 4))
    (by positivity) (by positivity) hmM hdcount hVcount huniq
  have hlogpos := Real.log_pos hx
  have hM : (M : ℝ) ≤ x * Real.log x / x ^ e := Nat.floor_le (by positivity)
  have hcalc : (x * Real.log x / x ^ e) * x ^ (a / 4) * x ^ (e - 4 * e ^ 3 + a / 4) =
      Real.log x * x ^ (1 - 4 * e ^ 3 + a / 2) := by
    have hp : x * x ^ (-e) * x ^ (a / 4) * x ^ (e - 4 * e ^ 3 + a / 4) =
        x ^ (1 - 4 * e ^ 3 + a / 2) := by
      calc
        _ = x ^ (1 : ℝ) * x ^ (-e) * x ^ (a / 4) * x ^ (e - 4 * e ^ 3 + a / 4) := by rw [Real.rpow_one]
        _ = x ^ (1 - 4 * e ^ 3 + a / 2) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
          congr 1
          ring
    calc
      _ = Real.log x * (x * x ^ (-e) * x ^ (a / 4) * x ^ (e - 4 * e ^ 3 + a / 4)) := by
        rw [Real.rpow_neg hx0.le]
        ring
      _ = _ := by rw [hp]
  calc
    (F.card : ℝ) ≤ (M : ℝ) * x ^ (a / 4) * x ^ (e - 4 * e ^ 3 + a / 4) := hc
    _ ≤ (x * Real.log x / x ^ e) * x ^ (a / 4) * x ^ (e - 4 * e ^ 3 + a / 4) := by gcongr
    _ = Real.log x * x ^ (1 - 4 * e ^ 3 + a / 2) := hcalc
    _ ≤ x ^ (a / 2) * x ^ (1 - 4 * e ^ 3 + a / 2) := by
      gcongr
      linarith
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring

#print axioms caseTwoCounting
end AmicableCases


end


/- CommonDivisor -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight

structure CommonDivisorData (y : ℝ) (a b B r g : ℕ) : Prop where
  rpos : 0 < r
  gpos : 0 < g
  product : g * r = roughPart y (sigma b)
  dividesA : r ∣ sigma a
  dividesB : r ∣ sigma b
  gbound : g ≤ sigma B
  primes : ∀ p ∈ r.primeFactors, y < (p : ℝ)
  omega : ArithmeticFunction.cardFactors r ≤ roughOmega y (sigma b)

theorem commonDivisorExists (y : ℝ) {a b B : ℕ} (hb : 0 < b) (hB : 0 < B)
    (hdiv : sigma b ∣ sigma B * sigma a) : ∃ r g : ℕ, CommonDivisorData y a b B r g := by
  let v := roughPart y (sigma b)
  let g := Nat.gcd v (sigma B)
  let r := v / g
  have hv : 0 < v := roughPart_pos _ _
  have hsB : 0 < sigma B := by rw [sigma_eq_s_add_self]; omega
  have hsb : 0 < sigma b := by rw [sigma_eq_s_add_self]; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have hgv : g ∣ v := Nat.gcd_dvd_left _ _
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hv hgv) hg
  have hrv : r ∣ v := Nat.div_dvd_of_dvd hgv
  have hvb : v ∣ sigma b := roughPart_dvd _ hsb.ne'
  refine ⟨r, g, hr, hg, Nat.mul_div_cancel' hgv,
    AmicableAllocation.quotientGcdDivides hv (hvb.trans hdiv), hrv.trans hvb,
    Nat.gcd_le_right _ hsB, ?_, ?_⟩
  · intro p hp
    exact roughPart_primes y (sigma b) (Nat.prime_of_mem_primeFactors hp)
      ((Nat.dvd_of_mem_primeFactors hp).trans hrv)
  · have hh := omegaDivisor hv.ne' hrv
    simpa only [v, omegaRoughPart] using hh

theorem commonDivisorCost {y t : ℝ} {a b B r g : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hB : 0 < B) (ht : 0 ≤ t)
    (h : CommonDivisorData y a b B r g) :
    Real.log ((a : ℝ) / r) + t * (ArithmeticFunction.cardFactors r : ℝ) ≤
      Real.log ((a : ℝ) / b) + Real.log (sigma B : ℝ) +
        Real.log (smallPart y (sigma b) : ℝ) + t * (roughOmega y (sigma b) : ℝ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hrR : 0 < (r : ℝ) := by exact_mod_cast h.rpos
  have hgR : 0 < (g : ℝ) := by exact_mod_cast h.gpos
  have hspos : 0 < sigma b := by rw [sigma_eq_s_add_self]; omega
  have hsmall : 0 < (smallPart y (sigma b) : ℝ) := by exact_mod_cast smallPart_pos y (sigma b)
  have heq : (sigma b : ℝ) = (smallPart y (sigma b) : ℝ) * ((g : ℝ) * r) := by
    have hh := small_mul_rough y hspos.ne'
    rw [← h.product] at hh
    exact_mod_cast hh.symm
  have hlogeq : Real.log (sigma b : ℝ) = Real.log (smallPart y (sigma b) : ℝ) +
      Real.log (g : ℝ) + Real.log (r : ℝ) := by
    rw [heq, Real.log_mul hsmall.ne' (mul_pos hgR hrR).ne', Real.log_mul hgR.ne' hrR.ne']
    ring
  have hlogb : Real.log (b : ℝ) ≤ Real.log (sigma b : ℝ) := by
    apply Real.log_le_log hbR
    exact_mod_cast (show b ≤ sigma b by rw [sigma_eq_s_add_self]; omega)
  have hlogg := Real.log_le_log hgR (show (g : ℝ) ≤ sigma B by exact_mod_cast h.gbound)
  have homega := mul_le_mul_of_nonneg_left (show (ArithmeticFunction.cardFactors r : ℝ) ≤ roughOmega y (sigma b)
    by exact_mod_cast h.omega) ht
  rw [Real.log_div haR.ne' hrR.ne', Real.log_div haR.ne' hbR.ne']
  linarith

#print axioms commonDivisorExists
#print axioms commonDivisorCost
end AmicableCases

end


/- CaseTwoWitness -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight AmicableSelection Filter
open scoped BigOperators Topology

/-- The construction of the witnesses counted in Case II. The explicit logarithmic
    hypotheses are the bounds obtained from the structural proposition and Lemma 2. -/
theorem caseTwoWitness {e delta : ℝ} (he : 0 < e) (he1 : e < 1 / 10)
    (hd0 : 0 < delta) (hd : delta ≤ selectionGap e / 4) :
    ∀ᶠ x : ℝ in atTop, ∀ (n m R b a B : ℕ),
      0 < m → 0 < R → 0 < b → 0 < B →
      n = m * R → (n : ℝ) ≤ x * Real.log x →
      x ^ e ≤ (R : ℝ) → (R : ℝ) ≤ x ^ (e + e ^ 2) →
      m.Coprime R → R.Coprime (s n) → a.Coprime n →
      Squarefree a → (a : ℝ) ≤ x * Real.log x → a ∣ s n →
      (∀ p ∈ a.primeFactors, (p : ℝ) ≤ x ^ (e ^ 2)) →
      sigma b ∣ sigma m → sigma b ∣ sigma B * sigma a →
      (1 - delta) * Real.log x ≤ Real.log (a : ℝ) →
      Real.log ((a : ℝ) / b) + Real.log (sigma B : ℝ) ≤
        (e + e ^ 2 + delta) * Real.log x →
      Real.log (smallPart (Real.log x) (sigma b) : ℝ) +
        Real.log (Real.log x) * (roughOmega (Real.log x) (sigma b) : ℝ) ≤
          (1 / 2 - 4 * e) * Real.log x →
      ∃ d V : ℕ, CaseTwoData x e n m R d V := by
  classical
  filter_upwards [caseTwoSelectedDivisor he he1 hd0 hd,
    eventually_gt_atTop (Real.exp 2)] with x hselect hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 2) hx
    rw [Real.log_exp] at hh
    linarith
  have ht : 0 ≤ Real.log (Real.log x) := (Real.log_pos hlog1).le
  intro n m R b a B hm hR hb hB hn hnX hRlo hRhi hcop hcrossR hcrossa
    hsf haX hadiv hprimes hbm hba halog hratio hmass
  have hapos : 0 < a := Nat.pos_of_ne_zero hsf.ne_zero
  obtain ⟨r, g, hcommon⟩ := commonDivisorExists (Real.log x) hb hB hba
  have hcost := commonDivisorCost hapos hb hB ht hcommon
  have htotal : Real.log ((a : ℝ) / r) +
      Real.log (Real.log x) * (ArithmeticFunction.cardFactors r : ℝ) ≤
        (1 / 2 - 3 * e + e ^ 2 + delta) * Real.log x := by nlinarith
  have hU : 1 ≤ x ^ (2 * e + 3 * e ^ 2) := Real.one_le_rpow hx1.le (by positivity)
  obtain ⟨k, V, hprod, hzero, hVs⟩ := indexedSquarefreePartition a hsf hU hprimes
  have hVdiv : ∀ i, V i ∣ a := by
    intro i
    rw [← hprod]
    exact Finset.dvd_prod_of_mem V (Finset.mem_univ i)
  have hVpos : ∀ i, 0 < V i := fun i => Nat.pos_of_dvd_of_pos (hVdiv i) hapos
  have hVX : ∀ i, (V i : ℝ) ≤ x * Real.log x := by
    intro i
    exact (by exact_mod_cast Nat.le_of_dvd hapos (hVdiv i) : (V i : ℝ) ≤ a).trans haX
  obtain ⟨d, hdprod, hdV⟩ := partitionAllocation Finset.univ V hsf hprod hcommon.dividesA
  have hdir : ∀ i, d i ∣ r := by
    intro i
    rw [← hdprod]
    exact Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have hdpos : ∀ i, 0 < d i := fun i => Nat.pos_of_dvd_of_pos (hdir i) hcommon.rpos
  have hVs' : ∀ i, i ≠ 0 → x ^ (2 * e + 3 * e ^ 2) < (V i : ℝ) ∧
      (V i : ℝ) ≤ x ^ (2 * e + 4 * e ^ 2) := by
    intro i hi
    refine ⟨(hVs i hi).1, ?_⟩
    have hh := (hVs i hi).2
    rw [← Real.rpow_add hx0] at hh
    convert hh using 1 <;> ring
  obtain ⟨i, hi, hdi, homega, hbudget⟩ := hselect k V d a r hVpos hdpos hprod hdprod
    (fun i => hdV i (Finset.mem_univ _)) hVX hzero hVs' halog htotal
    (fun q hq => (hcommon.primes q hq).le)
  refine ⟨d i, V i, hm, hR, hn, hnX, hRlo, hRhi, hcop, hcrossR,
    hcrossa.of_dvd_left (hVdiv i), (hVdiv i).trans hadiv,
    hsf.squarefree_of_dvd (hVdiv i), hVX i, (hVs' i hi).1.le,
    hdpos i, (hdir i).trans (hcommon.dividesB.trans hbm),
    hdV i (Finset.mem_univ _), homega, hbudget⟩

#print axioms caseTwoWitness
end AmicableCases

end


/- CaseTwoPairWitness -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableWeight AmicableSelection Filter
open scoped Topology

theorem caseTwoPairWitness {e delta : ℝ} (he : 0 < e) (he1 : e < 1 / 10)
    (hd0 : 0 < delta) (hd : delta ≤ selectionGap e / 4) :
    ∀ᶠ x : ℝ in atTop, ∀ (n n' a a' B B' : ℕ), Amicable n n' →
      n = B * a → n' = B' * a' → Squarefree a → Squarefree a' →
      B.Coprime a → B'.Coprime a' → a.Coprime n' → a'.Coprime n →
      (n : ℝ) ≤ x * Real.log x → (n' : ℝ) ≤ x * Real.log x →
      (∀ p ∈ a.primeFactors, (p : ℝ) ≤ x ^ (e ^ 2)) →
      (∀ p ∈ a'.primeFactors, (p : ℝ) ≤ x ^ (e ^ 2)) →
      (1 - delta / 4) * Real.log x ≤ Real.log (a : ℝ) →
      (1 - delta / 4) * Real.log x ≤ Real.log (a' : ℝ) →
      Real.log (a' : ℝ) ≤ (1 + delta / 4) * Real.log x →
      Real.log (sigma B' : ℝ) ≤ delta / 4 * Real.log x →
      (∃ b : ℕ, b ∣ n ∧ b ∈ AmicableTechnical.exceptionalSet (1 / 2 - 4 * e) x (x * Real.log x)) ∨
      ∃ m R d V : ℕ, CaseTwoData x e n m R d V := by
  classical
  filter_upwards [caseTwoWitness he he1 hd0 hd, eventually_gt_atTop (Real.exp 2)] with x hwitness hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  intro n n' a a' B B' hpair hn hn' hsf hsf' hBA hBA' han' ha'n hnX hn'X
    hprimes hprimes' halog ha'log ha'upper hB'log
  have hapos : 0 < a := Nat.pos_of_ne_zero hsf.ne_zero
  have ha'pos : 0 < a' := Nat.pos_of_ne_zero hsf'.ne_zero
  have hBpos : 0 < B := by
    by_contra hh
    have : B = 0 := by omega
    have hnpos := hpair.1
    simp [hn, this] at hnpos
  have hB'pos : 0 < B' := by
    by_contra hh
    have : B' = 0 := by omega
    have hnpos := hpair.2.1
    simp [hn', this] at hnpos
  have hU : 1 ≤ x ^ e := Real.one_le_rpow hx1.le he.le
  have hgapupper : selectionGap e < 1 := by dsimp [selectionGap]; nlinarith [sq_nonneg e, mul_nonneg he.le (sq_nonneg e)]
  have haU : x ^ e < (a : ℝ) := by
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 _) (by exact_mod_cast hapos)).mp
    rw [Real.log_rpow hx0]
    have hc : e < 1 - delta / 4 := by nlinarith
    nlinarith
  obtain ⟨R, hRa, hRlo, hRhi⟩ := squarefreeDivisorCrossing hsf hU haU hprimes
  have hRpos : 0 < R := Nat.pos_of_dvd_of_pos hRa hapos
  let b := a / R
  let m := B * b
  have hab : b * R = a := Nat.div_mul_cancel hRa
  have hbdiv : b ∣ a := Nat.div_dvd_of_dvd hRa
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbdiv hapos
  have hmpos : 0 < m := Nat.mul_pos hBpos hbpos
  have hbn : b ∣ n := hbdiv.trans (hn ▸ dvd_mul_left a B)
  have heqn : n = m * R := by dsimp [m]; rw [mul_assoc, hab, hn]
  have hcopbR : b.Coprime R := Nat.coprime_of_squarefree_mul (hab ▸ hsf)
  have hcopmR : m.Coprime R := (hBA.of_dvd_right hRa).mul_left hcopbR
  have hsbm : sigma b ∣ sigma m := by
    dsimp [m]
    rw [sigma_mul (hBA.of_dvd_right hbdiv)]
    exact dvd_mul_left _ _
  have hsbn : sigma b ∣ sigma n := by
    rw [heqn, sigma_mul hcopmR]
    exact hsbm.trans (dvd_mul_right _ _)
  have hsba : sigma b ∣ sigma B' * sigma a' := by
    have hs := amicable_sigma hpair
    rw [hs.1, ← hs.2, hn', sigma_mul hBA'] at hsbn
    exact hsbn
  have hbX : (b : ℝ) ≤ x * Real.log x :=
    (by exact_mod_cast Nat.le_of_dvd hpair.1 hbn : (b : ℝ) ≤ n).trans hnX
  by_cases hbad : b ∈ AmicableTechnical.exceptionalSet (1 / 2 - 4 * e) x (x * Real.log x)
  · exact Or.inl ⟨b, hbn, hbad⟩
  right
  have hmass : Real.log (smallPart (Real.log x) (sigma b) : ℝ) +
      Real.log (Real.log x) * (roughOmega (Real.log x) (sigma b) : ℝ) ≤
        (1 / 2 - 4 * e) * Real.log x := by
    by_contra hh
    apply hbad
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_floor hbX; omega),
      hsf.squarefree_of_dvd hbdiv, lt_of_not_ge hh⟩
  have hRhi' : (R : ℝ) ≤ x ^ (e + e ^ 2) := by simpa only [← Real.rpow_add hx0] using hRhi
  have ha'X : (a' : ℝ) ≤ x * Real.log x :=
    (by exact_mod_cast Nat.le_mul_of_pos_left a' hB'pos : (a' : ℝ) ≤ B' * a').trans (by simpa only [hn', Nat.cast_mul] using hn'X)
  have hratio : Real.log ((a' : ℝ) / b) + Real.log (sigma B' : ℝ) ≤
      (e + e ^ 2 + delta) * Real.log x := by
    have hlogR := Real.log_le_log (by exact_mod_cast hRpos : (0 : ℝ) < R) hRhi'
    rw [Real.log_rpow hx0] at hlogR
    have hloga : Real.log (b : ℝ) + Real.log (R : ℝ) = Real.log (a : ℝ) := by
      rw [← Real.log_mul (by exact_mod_cast hbpos.ne') (by exact_mod_cast hRpos.ne')]
      exact congrArg Real.log (by exact_mod_cast hab)
    rw [Real.log_div (by exact_mod_cast ha'pos.ne') (by exact_mod_cast hbpos.ne')]
    nlinarith
  obtain ⟨d,V,hw⟩ := hwitness n m R b a' B' hmpos hRpos hbpos hB'pos heqn hnX hRlo.le hRhi' hcopmR
    (by rw [hpair.2.2.2.1]; exact han'.of_dvd_left hRa) ha'n hsf' ha'X
    (by rw [hpair.2.2.2.1, hn']; exact dvd_mul_left _ _) hprimes' hsbm hsba
    (by nlinarith) hratio hmass
  exact ⟨m,R,d,V,hw⟩

#print axioms caseTwoPairWitness
end AmicableCases

end


/- RegularAlternatives -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableStructure Filter
open scoped Topology

theorem regularAlternatives (C : ℝ) {e : ℝ} (he : 0 < e) (he1 : e < 1 / 10) :
    ∀ᶠ x : ℝ in atTop, ∀ n n' : ℕ, RegularPair x C n n' →
      (∃ m R d p : ℕ, CaseOneData x e n' m R d p) ∨
      (∃ b : ℕ, b ∣ n ∧ b ∈ AmicableTechnical.exceptionalSet (1 / 2 - 4 * e) x (x * Real.log x)) ∨
      ∃ m R d V : ℕ, CaseTwoData x e n m R d V := by
  let delta := selectionGap e / 8
  have hdpos : 0 < delta := by dsimp [delta]; exact div_pos (selectionGap_pos he he1) (by norm_num)
  have hd : delta ≤ selectionGap e / 4 := by dsimp [delta]; nlinarith [selectionGap_pos he he1]
  have hgapupper : selectionGap e < 1 := by dsimp [selectionGap]; nlinarith [sq_nonneg e, mul_nonneg he.le (sq_nonneg e)]
  have heta : 0 < delta / 4 := by positivity
  have heta1 : delta / 4 < 1 := by dsimp [delta]; linarith
  filter_upwards [caseOneWitness he he1, caseTwoPairWitness he he1 hdpos hd,
    regularSizeBounds C heta heta1,
    AmicableScale.L_power_subpower C (by norm_num : (0 : ℝ) < 1 / 200),
    eventually_gt_atTop (1 : ℝ)] with x hcaseI hcaseII hsize hL hx
  intro n n' hreg
  obtain ⟨a,a',B,B',hn,hn',hsf,hsf',hBA,hBA',han',ha'n,halo,ha'lo,hB,hB',hporder,hpupper⟩ := hreg.factors
  have hapos : 0 < a := Nat.pos_of_ne_zero hsf.ne_zero
  have ha'pos : 0 < a' := Nat.pos_of_ne_zero hsf'.ne_zero
  have hBpos : 0 < B := by
    by_contra hh
    have : B = 0 := by omega
    have hnp := hreg.pair.1
    simp [hn,this] at hnp
  have hB'pos : 0 < B' := by
    by_contra hh
    have : B' = 0 := by omega
    have hnp := hreg.pair.2.1
    simp [hn',this] at hnp
  have haX : (a : ℝ) ≤ x * Real.log x :=
    (by exact_mod_cast Nat.le_mul_of_pos_left a hBpos : (a : ℝ) ≤ B * a).trans
      (by simpa only [hn, Nat.cast_mul] using hreg.bound)
  have ha'X : (a' : ℝ) ≤ x * Real.log x :=
    (by exact_mod_cast Nat.le_mul_of_pos_left a' hB'pos : (a' : ℝ) ≤ B' * a').trans
      (by simpa only [hn', Nat.cast_mul] using hreg.bound')
  have hsa := hsize a B halo haX hB hBpos
  have hsa' := hsize a' B' ha'lo ha'X hB' hB'pos
  let p := a.maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hsa.1
  have hpa : p ∣ a := Nat.maxPrimeFac_dvd
  by_cases hlarge : x ^ (e ^ 2) < (p : ℝ)
  · left
    have ha'power : x ^ (199 / 200 : ℝ) ≤ (a' : ℝ) := by
      calc
        _ = x / x ^ (1 / 200 : ℝ) := by
          simpa only [show (1 : ℝ) - 1 / 200 = 199 / 200 by norm_num, Real.rpow_one] using
            Real.rpow_sub (by linarith : 0 < x) (1 : ℝ) (1 / 200 : ℝ)
        _ ≤ x / L x ^ C := div_le_div_of_nonneg_left (by linarith)
          (Real.rpow_pos_of_pos (Real.exp_pos _) _) hL
        _ ≤ _ := ha'lo
    obtain ⟨m0,hnp,hpcop,hpsigma⟩ := primeUnitaryFactor hn hsf hBA hp hpa
    obtain ⟨m,R,d,hw⟩ := hcaseI n n' a' B' p hreg.pair hreg.bound hreg.bound' hn' hsf' hBA' ha'n
      ha'power hp (hpa.trans (hn ▸ dvd_mul_left _ _)) (han'.of_dvd_left hpa) hpsigma
      hlarge.le hpupper (by
        intro q hq
        exact (Nat.le_maxPrimeFac hsf'.ne_zero (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).trans_lt hporder)
    exact ⟨m,R,d,p,hw⟩
  · right
    have hsmall : (p : ℝ) ≤ x ^ (e ^ 2) := le_of_not_gt hlarge
    apply hcaseII n n' a a' B B' hreg.pair hn hn' hsf hsf' hBA hBA' han' ha'n hreg.bound hreg.bound'
    · intro q hq
      exact (by exact_mod_cast Nat.le_maxPrimeFac hsf.ne_zero (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq) : (q : ℝ) ≤ p).trans hsmall
    · intro q hq
      have hqp := (Nat.le_maxPrimeFac hsf'.ne_zero (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).trans hporder.le
      exact (by exact_mod_cast hqp : (q : ℝ) ≤ p).trans hsmall
    · exact hsa.2.1
    · exact hsa'.2.1
    · exact hsa'.2.2.1
    · exact hsa'.2.2.2

#print axioms regularAlternatives
end AmicableCases

end


/- DyadicRanges -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCounting
open scoped BigOperators

theorem dyadicRange {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * (2 : ℝ) ^ Nat.log 2 n := by
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  · have hh := (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) n).le
    rw [pow_succ] at hh
    rw [mul_comm] at hh
    exact_mod_cast hh

theorem dyadicIndexBound {n : ℕ} {X : ℝ} (hn : 0 < n) (hnX : (n : ℝ) ≤ X) :
    Nat.log 2 n < ⌊Real.log X / Real.log 2⌋₊ + 1 := by
  have hp : 0 < (2 : ℝ) ^ Nat.log 2 n := by positivity
  have hh := Real.log_le_log hp ((dyadicRange hn).1.trans hnX)
  rw [Real.log_pow] at hh
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle := Nat.le_floor ((le_div_iff₀ hl).mpr hh)
  omega

theorem dyadicPairsCount (F : Finset ℕ) (p R : ℕ → ℕ) (X B : ℝ)
    (hpos : ∀ n ∈ F, 0 < p n ∧ 0 < R n)
    (hbound : ∀ n ∈ F, (p n : ℝ) ≤ X ∧ (R n : ℝ) ≤ X)
    (hfibre : ∀ j k : ℕ,
      ((F.filter (fun n => Nat.log 2 (p n) = j ∧ Nat.log 2 (R n) = k)).card : ℝ) ≤ B) :
    (F.card : ℝ) ≤ (⌊Real.log X / Real.log 2⌋₊ + 1 : ℕ) ^ 2 * B := by
  classical
  let K := ⌊Real.log X / Real.log 2⌋₊ + 1
  have hh := countFibres F ((Finset.range K).product (Finset.range K))
    (fun n => (Nat.log 2 (p n), Nat.log 2 (R n))) B (by
      intro n hn
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (dyadicIndexBound (hpos n hn).1 (hbound n hn).1),
        Finset.mem_range.mpr (dyadicIndexBound (hpos n hn).2 (hbound n hn).2)⟩) (by
      rintro ⟨j,k⟩ _
      simpa only [Prod.mk.injEq] using hfibre j k)
  simpa [K, Finset.card_product, pow_two] using hh

open Filter
open scoped Topology

theorem dyadicPairsAbsorb {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop,
      (⌊Real.log (x * Real.log x) / Real.log 2⌋₊ + 1 : ℕ) ^ 2 ≤ x ^ a := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 2 + 8 / (Real.log 2) ^ 2
  filter_upwards [AmicableAbsorption.constantLogPowerAbsorb C 2 ha,
    eventually_gt_atTop (Real.exp 1)] with x hc hx
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 1 < Real.log x := by
    have hh := Real.log_lt_log (Real.exp_pos 1) hx
    simpa using hh
  have hX : 1 ≤ x * Real.log x := by nlinarith
  have hlogX : Real.log (x * Real.log x) ≤ 2 * Real.log x := by
    rw [Real.log_mul hx0.ne' (by linarith : Real.log x ≠ 0)]
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log x)
    linarith
  have hfloor := Nat.floor_le (div_nonneg (Real.log_nonneg hX) hl2.le)
  have hK : (⌊Real.log (x * Real.log x) / Real.log 2⌋₊ + 1 : ℕ) ≤
      2 * Real.log x / Real.log 2 + 1 := by
    push_cast
    simpa only [add_comm] using add_le_add_right (hfloor.trans (div_le_div_of_nonneg_right hlogX hl2.le)) 1
  have hK0 : (0 : ℝ) ≤ (⌊Real.log (x * Real.log x) / Real.log 2⌋₊ + 1 : ℕ) := by positivity
  have hs := pow_le_pow_left₀ hK0 hK 2
  have hc' : C * (1 + (Real.log x) ^ 2) ≤ x ^ a := by simpa only [Real.rpow_two] using hc
  apply le_trans hs
  apply le_trans _ hc'
  dsimp [C]
  have hsquare := sq_nonneg (2 * Real.log x / Real.log 2 - 1)
  have hden : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hl2
  field_simp
  nlinarith [sq_nonneg (2 * Real.log x - Real.log 2),
    mul_nonneg (sq_nonneg (Real.log 2)) (sq_nonneg (Real.log x))]

#print axioms dyadicRange
#print axioms dyadicIndexBound
#print axioms dyadicPairsCount
#print axioms dyadicPairsAbsorb
end AmicableCounting

end


/- CaseOneCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableCounting Filter
open scoped Topology

theorem caseOneCounting {e : ℝ} (he : 0 < e) (he1 : e < 1 / 10) :
    ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
      (∀ n ∈ F, ∃ m R d p : ℕ, CaseOneData x e n m R d p) →
      (F.card : ℝ) ≤ x ^ (1 - e ^ 2 / 400) := by
  classical
  let a := e ^ 2 / 1200
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [caseOneRange he he1 ha, dyadicPairsAbsorb ha,
    AmicableAbsorption.constantLogAbsorb 10 ha,
    AmicableAbsorption.constantLogAbsorb 2 (show 0 < e ^ 2 / 20 by positivity),
    eventually_gt_atTop (1 : ℝ)] with x hrange hdyadic hlog htwo hx
  intro F hF
  choose! m R d p hw using hF
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos hx
  have hRbound : ∀ n ∈ F, (R n : ℝ) ≤ x * Real.log x := by
    intro n hn
    have hh : R n ≤ n := (Nat.le_mul_of_pos_left _ (hw n hn).mpos).trans_eq (hw n hn).eqn.symm
    exact (by exact_mod_cast hh : (R n : ℝ) ≤ n).trans (hw n hn).nbound
  have hblocks : ∀ j k : ℕ,
      ((F.filter (fun n => Nat.log 2 (p n) = j ∧ Nat.log 2 (R n) = k)).card : ℝ) ≤
        x ^ (1 - e ^ 2 / 200 + 2 * a) := by
    intro j k
    let B := F.filter (fun n => Nat.log 2 (p n) = j ∧ Nat.log 2 (R n) = k)
    by_cases hne : B.Nonempty
    · obtain ⟨n0, hn0⟩ := hne
      obtain ⟨hn0F, hp0, hR0⟩ := Finset.mem_filter.mp hn0
      let P : ℝ := 2 ^ j
      let U : ℝ := 2 ^ k
      have hU : 1 ≤ U := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hUpos : 0 < U := by linarith
      have hP : 0 ≤ P := by positivity
      have hranges : ∀ n ∈ B, ∃ m' R' d' p' : ℕ, CaseOneData x e n m' R' d' p' ∧
          P ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ 2 * P ∧ U ≤ (R' : ℝ) ∧ (R' : ℝ) ≤ 2 * U := by
        intro n hn
        obtain ⟨hnF, hpj, hRk⟩ := Finset.mem_filter.mp hn
        have hp := dyadicRange (hw n hnF).pprime.pos
        have hR := dyadicRange (hw n hnF).Rpos
        rw [hpj] at hp
        rw [hRk] at hR
        exact ⟨m n, R n, d n, p n, hw n hnF, hp.1, hp.2, hR.1, hR.2⟩
      have hc := hrange B P U hP hU hranges
      have hUlower : x ^ (e ^ 2 / 20) ≤ U := by
        have hRupper := (dyadicRange (hw n0 hn0F).Rpos).2
        rw [hR0] at hRupper
        have hRlower := (hw n0 hn0F).Rlower
        have htwo' : 2 ≤ x ^ (e ^ 2 / 20) := by nlinarith
        have hpow : x ^ (e ^ 2 / 10) = (x ^ (e ^ 2 / 20)) ^ 2 := by
          rw [← Real.rpow_mul_natCast hx0.le]
          congr 1
          ring
        rw [hpow] at hRlower
        dsimp [U]
        nlinarith
      have hU9 : 1 ≤ U ^ (9 / 10 : ℝ) := Real.one_le_rpow hU (by norm_num)
      have h2 : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hfactor : 1 + 2 * (2 * U) ^ (9 / 10 : ℝ) ≤ 5 * U ^ (9 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hUpos.le]
        nlinarith [Real.rpow_nonneg hUpos.le (9 / 10 : ℝ)]
      have hden : x ^ (e ^ 2 / 200) ≤ U ^ (1 / 10 : ℝ) := by
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hUlower (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_mul hx0.le] at hh
        convert hh using 1 <;> ring
      have hpower : U ^ (9 / 10 : ℝ) / U = 1 / U ^ (1 / 10 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one U]
        rw [← Real.rpow_sub hUpos]
        norm_num
        rw [Real.rpow_neg hUpos.le, one_div]
      calc
        (B.card : ℝ) ≤ (x * Real.log x / U) * x ^ a * (5 * U ^ (9 / 10 : ℝ)) * 2 := by
          exact hc.trans (by gcongr)
        _ = (10 * Real.log x) * x * x ^ a / U ^ (1 / 10 : ℝ) := by
          have hh := hpower
          field_simp at hh ⊢
          nlinarith
        _ ≤ (10 * Real.log x) * x * x ^ a / x ^ (e ^ 2 / 200) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx0 _) hden
        _ ≤ x ^ a * x * x ^ a / x ^ (e ^ 2 / 200) := by gcongr; nlinarith
        _ = x ^ (1 - e ^ 2 / 200 + 2 * a) := by
          calc
            _ = x ^ a * x ^ (1 : ℝ) * x ^ a / x ^ (e ^ 2 / 200) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]; congr 1; ring
    · have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change (B.card : ℝ) ≤ _
      rw [hB, Finset.card_empty, Nat.cast_zero]
      positivity
  have hc := dyadicPairsCount F p R (x * Real.log x) _
    (fun n hn => ⟨(hw n hn).pprime.pos, (hw n hn).Rpos⟩)
    (fun n hn => ⟨(hw n hn).pbound, hRbound n hn⟩) hblocks
  calc
    (F.card : ℝ) ≤ x ^ a * x ^ (1 - e ^ 2 / 200 + 2 * a) := hc.trans (by gcongr)
    _ = x ^ (1 - e ^ 2 / 400) := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [a]
      ring

#print axioms caseOneCounting
end AmicableCases

end


/- RegularCounting -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableStructure AmicableWeight Filter
open scoped Topology

/-- The complete main counting argument, conditional only on the conclusion of Proposition 3. -/
theorem regularCounting (C : ℝ) {e c : ℝ} (he : 0 < e) (he1 : e < 1 / 10)
    (hc : c < 1 / 2 - 4 * e) :
    ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
      (∀ n ∈ F, ∃ n', RegularPair x C n n') →
      (F.card : ℝ) ≤ x * L x ^ (-c) := by
  classical
  let c' := (c + (1 / 2 - 4 * e)) / 2
  have hcc : c < c' := by dsimp [c']; linarith
  have hck : c' < 1 / 2 - 4 * e := by dsimp [c']; linarith
  filter_upwards [regularAlternatives C he he1, caseOneCounting he he1,
    caseTwoCounting he he1 (show 0 < 2 * e ^ 3 by positivity),
    AmicableTechnical.exceptionalMultiplesSaving (1 / 2 - 4 * e) c' hck,
    AmicableScale.powerSavingL c' (show 0 < e ^ 2 / 400 by positivity),
    AmicableScale.powerSavingL c' (show 0 < 2 * e ^ 3 by positivity),
    AmicableScale.combineSavings hcc 3 (by norm_num)] with x halt hI hII hbad hpowerI hpowerII hcombine
  intro F hF
  let PI := fun n => ∃ m R d p : ℕ, CaseOneData x e (s n) m R d p
  let PB := fun n => ∃ b : ℕ, b ∣ n ∧ b ∈ AmicableTechnical.exceptionalSet (1 / 2 - 4 * e) x (x * Real.log x)
  let FI := F.filter PI
  let FB := (F.filter (fun n => ¬ PI n)).filter PB
  let FII := (F.filter (fun n => ¬ PI n)).filter (fun n => ¬ PB n)
  have hFI : (FI.card : ℝ) ≤ x * L x ^ (-c') := by
    have hinj := amicablePartnerInjective FI (by
      intro n hn
      obtain ⟨n',hr⟩ := hF n (Finset.mem_filter.mp hn).1
      exact ⟨n',hr.pair⟩)
    have hh := hI (FI.image s) (by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hn).2)
    rw [Finset.card_image_of_injOn hinj] at hh
    exact hh.trans hpowerI
  have hFB : (FB.card : ℝ) ≤ x * L x ^ (-c') := by
    apply hbad FB
    intro n hn
    obtain ⟨hnrest,hbn⟩ := Finset.mem_filter.mp hn
    have hnF := (Finset.mem_filter.mp hnrest).1
    obtain ⟨n',hr⟩ := hF n hnF
    obtain ⟨b,hbn,hb⟩ := hbn
    have hcond := (Finset.mem_filter.mp hb).2
    exact ⟨hr.pair.1,hr.bound,b,hbn,hcond.1,hcond.2⟩
  have hFII : (FII.card : ℝ) ≤ x * L x ^ (-c') := by
    have hh := hII FII (by
      intro n hn
      obtain ⟨hnrest,hnotB⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnF,hnotI⟩ := Finset.mem_filter.mp hnrest
      obtain ⟨n',hr⟩ := hF n hnF
      rcases halt n n' hr with hi | hb | hii
      · exact False.elim (hnotI (by simpa only [PI, hr.pair.2.2.2.1] using hi))
      · exact False.elim (hnotB hb)
      · exact hii)
    have hid : 1 - 4 * e ^ 3 + 2 * e ^ 3 = 1 - 2 * e ^ 3 := by ring
    rw [hid] at hh
    exact hh.trans hpowerII
  have hcard : F.card = FI.card + FB.card + FII.card := by
    have hh1 := Finset.card_filter_add_card_filter_not (s := F) PI
    have hh2 := Finset.card_filter_add_card_filter_not (s := F.filter (fun n => ¬ PI n)) PB
    dsimp [FI, FB, FII]
    omega
  have hsum : (F.card : ℝ) ≤ 3 * (x * L x ^ (-c')) := by
    rw [hcard]
    push_cast
    linarith
  exact hsum.trans hcombine

#print axioms regularCounting
end AmicableCases

end


/- FinalReduction -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableManuscript
open AmicableStructure AmicableCases Filter
open scoped Topology

/-- The remaining structural proposition. This definition is not an assumption or axiom. -/
def StructuralReduction : Prop :=
  ∃ C : ℝ, ∀ c : ℝ, c < 1 / 2 → ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
    (∀ n ∈ F, (n : ℝ) ≤ x ∧ ∃ n', Amicable n n') →
    (∀ n ∈ F, ¬ RegularPair x C n (s n) ∧ ¬ RegularPair x C (s n) n) →
    (F.card : ℝ) ≤ x * L x ^ (-c)

/-- All of the main theorem after Proposition 3, including orientation and the limit in epsilon.
    The premise remains to be proved; this is not a certificate of MainBound by itself. -/
theorem mainBoundOfStructuralReduction (hstruct : StructuralReduction) : MainBound := by
  classical
  obtain ⟨C,hstruct⟩ := hstruct
  intro c hc
  let c' := (c + 1 / 2) / 2
  have hcc : c < c' := by dsimp [c']; linarith
  have hc' : c' < 1 / 2 := by dsimp [c']; linarith
  let e := min (1 / 20 : ℝ) ((1 / 2 - c') / 8)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e < 1 / 10 := (min_le_left _ _).trans_lt (by norm_num)
  have hegap : c' < 1 / 2 - 4 * e := by
    have hh : e ≤ (1 / 2 - c') / 8 := min_le_right _ _
    linarith
  have hevent : ∀ᶠ x : ℝ in atTop, (A x : ℝ) ≤ x * L x ^ (-c) := by
    filter_upwards [hstruct c' hc', regularCounting C he he1 hegap,
      AmicableScale.combineSavings hcc 3 (by norm_num)] with x hbad hgood hcombine
    let F := (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ∃ n', Amicable n n')
    let G := F.filter (fun n => RegularPair x C n (s n))
    let H := (F.filter (fun n => ¬ RegularPair x C n (s n))).filter (fun n => RegularPair x C (s n) n)
    let E := (F.filter (fun n => ¬ RegularPair x C n (s n))).filter (fun n => ¬ RegularPair x C (s n) n)
    have hF : ∀ n ∈ F, (n : ℝ) ≤ x ∧ ∃ n', Amicable n n' := by
      intro n hn
      obtain ⟨hnrange,hnpair⟩ := Finset.mem_filter.mp hn
      refine ⟨?_, hnpair⟩
      obtain ⟨n',hp⟩ := hnpair
      have hnat : n ≤ ⌊x⌋₊ := by have := Finset.mem_range.mp hnrange; omega
      have hx0 : 0 ≤ x := by
        by_contra hh
        have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [hfloor] at hnat
        have := hp.1
        omega
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hx0)
    have hG : (G.card : ℝ) ≤ x * L x ^ (-c') := hgood G (by
      intro n hn
      exact ⟨s n,(Finset.mem_filter.mp hn).2⟩)
    have hH : (H.card : ℝ) ≤ x * L x ^ (-c') := by
      have hinj := amicablePartnerInjective H (by
        intro n hn
        exact (hF n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2)
      have hh := hgood (H.image s) (by
        intro v hv
        obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
        exact ⟨n,(Finset.mem_filter.mp hn).2⟩)
      rwa [Finset.card_image_of_injOn hinj] at hh
    have hE : (E.card : ℝ) ≤ x * L x ^ (-c') := hbad E (by
      intro n hn
      exact hF n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1) (by
      intro n hn
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2,(Finset.mem_filter.mp hn).2⟩)
    have hcard : F.card = G.card + H.card + E.card := by
      have hh1 := Finset.card_filter_add_card_filter_not (s := F) (fun n => RegularPair x C n (s n))
      have hh2 := Finset.card_filter_add_card_filter_not (s := F.filter (fun n => ¬ RegularPair x C n (s n)))
        (fun n => RegularPair x C (s n) n)
      dsimp [G,H,E]
      omega
    have hsum : (A x : ℝ) ≤ 3 * (x * L x ^ (-c')) := by
      change (F.card : ℝ) ≤ _
      rw [hcard]
      push_cast
      linarith
    exact hsum.trans hcombine
  obtain ⟨x0,hx0⟩ := eventually_atTop.1 hevent
  refine ⟨x0,fun x hx => ?_⟩
  have hh := hx0 x hx
  have hpow : L x ^ (-c) = Real.exp (-c * S x) := by
    rw [L, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  simpa only [hpow] using hh

#print axioms mainBoundOfStructuralReduction
end AmicableManuscript

end


/- StructuralReduction -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableManuscript
open AmicableStructure Filter
open scoped Topology

/-- Proposition 3, with a single uniform constant in the size bounds. -/
theorem structuralReduction : StructuralReduction := by
  classical
  obtain ⟨rho,hrho,hbasic⟩ := basicExceptional
  let C := 2 + 1 / (2 * rho)
  refine ⟨C,?_⟩
  intro c hc
  let c' := (c + 1 / 2) / 2
  have hcc : c < c' := by dsimp [c']; linarith
  have hc' : c' < 1 / 2 := by dsimp [c']; linarith
  filter_upwards [hbasic c' hc', preparedExceptional C c' hc', preparePair hrho, partnerBelowX,
    AmicableScale.combineSavings hcc 4 (by norm_num)] with x hbasicx hprepared hprepare hpartner hcombine
  intro F hF hnot
  have hpairs : ∀ n ∈ F, Amicable n (s n) := by
    intro n hn
    obtain ⟨n',hp⟩ := (hF n hn).2
    simpa only [hp.2.2.2.1] using hp
  have hbnds : ∀ n ∈ F, (n : ℝ) ≤ x * Real.log x ∧ (s n : ℝ) ≤ x * Real.log x := by
    intro n hn
    exact hpartner n (s n) (hpairs n hn) (hF n hn).1
  let P := fun n => BasicGood x rho n
  let Q := fun n => BasicGood x rho (s n)
  let R := fun n => PreparedPair x C n (s n)
  let G := F.filter P
  let H := G.filter Q
  let F1 := F.filter (fun n => ¬ P n)
  let F2 := G.filter (fun n => ¬ Q n)
  let F3 := H.filter R
  let F4 := H.filter (fun n => ¬ R n)
  have h1 : (F1.card : ℝ) ≤ x * L x ^ (-c') := hbasicx F1 (by
    intro n hn
    obtain ⟨hnF,hnP⟩ := Finset.mem_filter.mp hn
    exact ⟨(hpairs n hnF).1,(hbnds n hnF).1,hnP⟩)
  have h2 : (F2.card : ℝ) ≤ x * L x ^ (-c') := by
    have hinj := amicablePartnerInjective F2 (by
      intro n hn
      exact ⟨s n,hpairs n (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1⟩)
    have hh := hbasicx (F2.image s) (by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hnG,hnQ⟩ := Finset.mem_filter.mp hn
      have hnF := (Finset.mem_filter.mp hnG).1
      exact ⟨(hpairs n hnF).2.1,(hbnds n hnF).2,hnQ⟩)
    rwa [Finset.card_image_of_injOn hinj] at hh
  have h3 : (F3.card : ℝ) ≤ x * L x ^ (-c') := hprepared F3 (by
    intro n hn
    obtain ⟨hnH,hnR⟩ := Finset.mem_filter.mp hn
    have hnF := (Finset.mem_filter.mp (Finset.mem_filter.mp hnH).1).1
    exact ⟨hnR,(hnot n hnF).1⟩)
  have h4 : (F4.card : ℝ) ≤ x * L x ^ (-c') := by
    have hinj := amicablePartnerInjective F4 (by
      intro n hn
      exact ⟨s n,hpairs n (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1⟩)
    have hh := hprepared (F4.image s) (by
      intro v hv
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hnH,hnR⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnG,hnQ⟩ := Finset.mem_filter.mp hnH
      obtain ⟨hnF,hnP⟩ := Finset.mem_filter.mp hnG
      have hp := hpairs n hnF
      have hprep : PreparedPair x C (s n) n := by
        rcases hprepare n (s n) hp (hbnds n hnF).1 (hbnds n hnF).2 hnP hnQ with hh | hh
        · exact False.elim (hnR hh)
        · exact hh
      rw [hp.2.2.2.2]
      exact ⟨hprep,(hnot n hnF).2⟩)
    rwa [Finset.card_image_of_injOn hinj] at hh
  have hcard : F.card = F1.card + F2.card + F3.card + F4.card := by
    have hh1 := Finset.card_filter_add_card_filter_not (s := F) P
    have hh2 := Finset.card_filter_add_card_filter_not (s := G) Q
    have hh3 := Finset.card_filter_add_card_filter_not (s := H) R
    dsimp [G,H,F1,F2,F3,F4] at *
    omega
  have hsum : (F.card : ℝ) ≤ 4 * (x * L x ^ (-c')) := by
    rw [hcard]
    push_cast
    linarith
  exact hsum.trans hcombine

/-- The upper bound with exponent 1/2, for the actual counting function A. -/
theorem amicableUpperBound : MainBound := mainBoundOfStructuralReduction structuralReduction

#print axioms structuralReduction
#print axioms amicableUpperBound
end AmicableManuscript

end


/- CaseOneCountingSharp -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableCases
open AmicableManuscript AmicableCounting Filter
open scoped Topology

theorem caseOneCountingSharp {e z : ℝ} (he : 0 < e) (he1 : e < 1 / 10) (hz : 0 < z) :
    ∀ᶠ x : ℝ in atTop, ∀ F : Finset ℕ,
      (∀ n ∈ F, ∃ m R d p : ℕ, CaseOneData x e n m R d p) →
      (F.card : ℝ) ≤ x ^ (1 - e ^ 2 / 100 + z) := by
  classical
  let a := z / 3
  have ha : 0 < a := by dsimp [a]; positivity
  filter_upwards [caseOneRange he he1 ha, dyadicPairsAbsorb ha,
    AmicableAbsorption.constantLogAbsorb 20 ha,
    eventually_gt_atTop (1 : ℝ)] with x hrange hdyadic hlog hx
  intro F hF
  choose! m R d p hw using hF
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos hx
  have hRbound : ∀ n ∈ F, (R n : ℝ) ≤ x * Real.log x := by
    intro n hn
    have hh : R n ≤ n := (Nat.le_mul_of_pos_left _ (hw n hn).mpos).trans_eq (hw n hn).eqn.symm
    exact (by exact_mod_cast hh : (R n : ℝ) ≤ n).trans (hw n hn).nbound
  have hblocks : ∀ j k : ℕ,
      ((F.filter (fun n => Nat.log 2 (p n) = j ∧ Nat.log 2 (R n) = k)).card : ℝ) ≤
        x ^ (1 - e ^ 2 / 100 + 2 * a) := by
    intro j k
    let B := F.filter (fun n => Nat.log 2 (p n) = j ∧ Nat.log 2 (R n) = k)
    by_cases hne : B.Nonempty
    · obtain ⟨n0, hn0⟩ := hne
      obtain ⟨hn0F, hp0, hR0⟩ := Finset.mem_filter.mp hn0
      let P : ℝ := 2 ^ j
      let U : ℝ := 2 ^ k
      have hU : 1 ≤ U := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hUpos : 0 < U := by linarith
      have hP : 0 ≤ P := by positivity
      have hranges : ∀ n ∈ B, ∃ m' R' d' p' : ℕ, CaseOneData x e n m' R' d' p' ∧
          P ≤ (p' : ℝ) ∧ (p' : ℝ) ≤ 2 * P ∧ U ≤ (R' : ℝ) ∧ (R' : ℝ) ≤ 2 * U := by
        intro n hn
        obtain ⟨hnF, hpj, hRk⟩ := Finset.mem_filter.mp hn
        have hp := dyadicRange (hw n hnF).pprime.pos
        have hR := dyadicRange (hw n hnF).Rpos
        rw [hpj] at hp
        rw [hRk] at hR
        exact ⟨m n, R n, d n, p n, hw n hnF, hp.1, hp.2, hR.1, hR.2⟩
      have hc := hrange B P U hP hU hranges
      have hUlower : x ^ (e ^ 2 / 10) ≤ 2 * U := by
        have hh := (dyadicRange (hw n0 hn0F).Rpos).2
        rw [hR0] at hh
        exact (hw n0 hn0F).Rlower.le.trans hh
      have hU9 : 1 ≤ U ^ (9 / 10 : ℝ) := Real.one_le_rpow hU (by norm_num)
      have h2 : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hfactor : 1 + 2 * (2 * U) ^ (9 / 10 : ℝ) ≤ 5 * U ^ (9 / 10 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hUpos.le]
        nlinarith [Real.rpow_nonneg hUpos.le (9 / 10 : ℝ)]
      have hden : x ^ (e ^ 2 / 100) / 2 ≤ U ^ (1 / 10 : ℝ) := by
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hUlower (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_mul hx0.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hUpos.le] at hh
        have htwo : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
          calc
            _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = _ := Real.rpow_one _
        have heq : e ^ 2 / 10 * (1 / 10) = e ^ 2 / 100 := by ring
        rw [heq] at hh
        have hmul := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hUpos.le (1 / 10))
        linarith
      have hpower : U ^ (9 / 10 : ℝ) / U = 1 / U ^ (1 / 10 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one U]
        rw [← Real.rpow_sub hUpos]
        norm_num
        rw [Real.rpow_neg hUpos.le, one_div]
      calc
        (B.card : ℝ) ≤ (x * Real.log x / U) * x ^ a * (5 * U ^ (9 / 10 : ℝ)) * 2 := by
          exact hc.trans (by gcongr)
        _ = (10 * Real.log x) * x * x ^ a / U ^ (1 / 10 : ℝ) := by
          have hh := hpower
          field_simp at hh ⊢
          nlinarith
        _ ≤ (10 * Real.log x) * x * x ^ a / (x ^ (e ^ 2 / 100) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (20 * Real.log x) * x * x ^ a / x ^ (e ^ 2 / 100) := by ring
        _ ≤ x ^ a * x * x ^ a / x ^ (e ^ 2 / 100) := by gcongr; nlinarith
        _ = x ^ (1 - e ^ 2 / 100 + 2 * a) := by
          calc
            _ = x ^ a * x ^ (1 : ℝ) * x ^ a / x ^ (e ^ 2 / 100) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]; congr 1; ring
    · have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change (B.card : ℝ) ≤ _
      rw [hB, Finset.card_empty, Nat.cast_zero]
      positivity
  have hc := dyadicPairsCount F p R (x * Real.log x) _
    (fun n hn => ⟨(hw n hn).pprime.pos, (hw n hn).Rpos⟩)
    (fun n hn => ⟨(hw n hn).pbound, hRbound n hn⟩) hblocks
  calc
    (F.card : ℝ) ≤ x ^ a * x ^ (1 - e ^ 2 / 100 + 2 * a) := hc.trans (by gcongr)
    _ = x ^ (1 - e ^ 2 / 100 + z) := by
      rw [← Real.rpow_add hx0]
      congr 1
      dsimp [a]
      ring

#print axioms caseOneCountingSharp
end AmicableCases


end


/- FineTotientBound -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


namespace AmicableTotient
open scoped BigOperators

theorem roughPrimeTotient {p : ℕ} (hp : p.Prime) {y : ℝ} (hy : 2 ≤ y) (hyp : y ≤ (p : ℝ)) :
    (p : ℝ) ≤ Real.exp (2 / y) * p.totient := by
  have hp2 := hp.two_le
  have hphi : (p.totient : ℝ) = (p : ℝ) - 1 := by rw [Nat.totient_prime hp, Nat.cast_sub (by omega), Nat.cast_one]
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hz : 1 / ((p : ℝ) - 1) ≤ 2 / y := by
    apply (div_le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1) (by linarith : 0 < y)).mpr
    nlinarith
  have he := Real.add_one_le_exp (2 / y)
  have hm := mul_le_mul_of_nonneg_right (show 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (2 / y) by linarith)
    (show 0 ≤ (p : ℝ) - 1 by linarith)
  have hid : (1 + 1 / ((p : ℝ) - 1)) * ((p : ℝ) - 1) = p := by
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    ring
  rw [hid] at hm
  simpa only [hphi] using hm

theorem roughPrimeListTotient (l : List ℕ) {y : ℝ} (hy : 2 ≤ y)
    (hl : ∀ p ∈ l, p.Prime ∧ y ≤ (p : ℝ)) :
    (l.prod : ℝ) ≤ Real.exp (2 * l.length / y) * l.prod.totient := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have ht := ih (fun q hq => hl q (by simp [hq]))
    have hprime := roughPrimeTotient hp.1 hy hp.2
    have hsuper : (p.totient : ℝ) * l.prod.totient ≤ (p * l.prod).totient := by
      exact_mod_cast Nat.totient_super_multiplicative p l.prod
    simp only [List.prod_cons, List.length_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (Real.exp (2 / y) * p.totient) * (Real.exp (2 * l.length / y) * l.prod.totient) :=
        mul_le_mul hprime ht (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (2 * ((l.length : ℝ) + 1) / y) * ((p.totient : ℝ) * l.prod.totient) := by
        rw [show 2 * ((l.length : ℝ) + 1) / y = 2 / y + 2 * l.length / y by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsuper (Real.exp_pos _).le

theorem roughTotient {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 2 ≤ y)
    (hprimes : ∀ p ∈ n.primeFactors, y ≤ (p : ℝ)) :
    (n : ℝ) ≤ Real.exp (2 * (ArithmeticFunction.cardFactors n : ℝ) / y) * n.totient := by
  have hh := roughPrimeListTotient n.primeFactorsList hy (by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactorsList hp,hprimes p (by simpa using hp)⟩)
  simpa only [Nat.prod_primeFactorsList hn.ne', ArithmeticFunction.cardFactors_apply] using hh

theorem roughFactorTotient (l : List ℕ) {y : ℝ} (hy : 2 ≤ y)
    (hl : ∀ a ∈ l, 0 < a)
    (hprimes : ∀ p ∈ l.prod.primeFactors, y ≤ (p : ℝ)) :
    (l.prod : ℝ) ≤ Real.exp (2 * (ArithmeticFunction.cardFactors l.prod : ℝ) / y) * (l.map Nat.totient).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    have hlpos : 0 < l.prod := List.prod_pos (fun b hb => hl b (by simp [hb]))
    have hleft : ∀ p ∈ a.primeFactors, y ≤ (p : ℝ) := by
      intro p hp
      exact hprimes p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right a l.prod), by simpa only [List.prod_cons] using mul_ne_zero ha.ne' hlpos.ne'⟩)
    have hright : ∀ p ∈ l.prod.primeFactors, y ≤ (p : ℝ) := by
      intro p hp
      exact hprimes p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left l.prod a), by simpa only [List.prod_cons] using mul_ne_zero ha.ne' hlpos.ne'⟩)
    have ht := ih (fun b hb => hl b (by simp [hb])) hright
    have hh := roughTotient ha hy hleft
    simp only [List.prod_cons, List.map_cons, ArithmeticFunction.cardFactors_mul ha.ne' hlpos.ne', Nat.cast_add, Nat.cast_mul]
    calc
      _ ≤ (Real.exp (2 * (ArithmeticFunction.cardFactors a : ℝ) / y) * a.totient) *
          (Real.exp (2 * (ArithmeticFunction.cardFactors l.prod : ℝ) / y) * (l.map Nat.totient).prod) :=
        mul_le_mul hh ht (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [show 2 * ((ArithmeticFunction.cardFactors a : ℝ) + ArithmeticFunction.cardFactors l.prod) / y =
          2 * (ArithmeticFunction.cardFactors a : ℝ) / y + 2 * (ArithmeticFunction.cardFactors l.prod : ℝ) / y by ring, Real.exp_add]; ring

#print axioms roughPrimeTotient
#print axioms roughPrimeListTotient
#print axioms roughTotient
#print axioms roughFactorTotient
end AmicableTotient

end


/- Certificate -/
section
/-
Copyright (c) 2026 Paul Pollack. All rights reserved.
Released under the MIT license as described in the file LICENSE.
Authors: ChatGPT Astra
Formalization generated by ChatGPT Astra for Paul Pollack.
Responsible maintainer: Paul Pollack
-/


/-!
# Certificate for the exponent-1/2 amicable-number bound

This is the entry point. `verify.ps1` rebuilds its entire local dependency chain.
No structural or analytic theorem is a premise of the result below.

The manuscript's asymptotic assertion is expressed without an unspecified error
function: every fixed coefficient strictly below 1/2 is valid eventually.

`s n` is the sum of the proper positive divisors of n, as defined in
ManuscriptArithmetic.lean. The predicate in the count is expanded below so that
positivity, distinctness, and both amicable equations are visible in the statement.
-/

namespace AmicableCertificate
open AmicableManuscript

theorem amicable_count_upper_bound (c : ℝ) (hc : c < 1 / 2) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (A x : ℝ) ≤ x * Real.exp (-c * (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) :=
  amicableUpperBound c hc

noncomputable def amicableCountExplicit (x : ℝ) : ℕ := by
  classical
  exact ((Finset.range (⌊x⌋₊ + 1)).filter (fun n => ∃ m : ℕ,
    0 < n ∧ 0 < m ∧ n ≠ m ∧ s n = m ∧ s m = n)).card

theorem explicit_count_upper_bound (c : ℝ) (hc : c < 1 / 2) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (amicableCountExplicit x : ℝ) ≤
        x * Real.exp (-c * (Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x))) := by
  classical
  obtain ⟨x0,hx0⟩ := amicable_count_upper_bound c hc
  refine ⟨x0,fun x hx => ?_⟩
  have heq : amicableCountExplicit x = A x := by
    unfold amicableCountExplicit A
    congr 1
  rw [heq]
  exact hx0 x hx

#print axioms amicable_count_upper_bound
#print axioms explicit_count_upper_bound
#print axioms AmicableTechnical.technicalLemma
#print axioms AmicablePollack.pollack
#print axioms AmicableProgressions.brunTitchmarshUniform
#print axioms AmicablePrimeReciprocals.primeReciprocalUniform
end AmicableCertificate

end


#print axioms AmicableCertificate.amicable_count_upper_bound



namespace Mode5AmicableBounds

open Filter
open scoped Topology

private theorem count_agrees (x : ℝ) :
    AmicableCertificate.amicableCountExplicit x =
      ((Finset.Icc 1 (Nat.floor x)).filter (fun n =>
        1 ≤ n ∧ AmicableManuscript.s n ≠ n ∧
          AmicableManuscript.s (AmicableManuscript.s n) = n)).card := by
  unfold AmicableCertificate.amicableCountExplicit
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hn, m, hn0, _, hnm, rfl, hm⟩
    exact ⟨⟨hn0, hn⟩, hn0, Ne.symm hnm, hm⟩
  · rintro ⟨⟨hn0, hn⟩, _, hne, heq⟩
    refine ⟨hn, AmicableManuscript.s n, hn0, ?_, hne.symm, rfl, heq⟩
    by_contra! hnzero
    have hzero : AmicableManuscript.s n = 0 := by omega
    rw [hzero, show AmicableManuscript.s 0 = 0 by simp [AmicableManuscript.s]] at heq
    omega

private theorem logscale_dominates (α : ℝ) (ha : α < 1) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ α ≤
      Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) := by
  have h₁ := Real.tendsto_log_atTop
  have h₂ := h₁.comp h₁
  have h₃ := h₁.comp h₂
  have hb : ∀ᶠ z : ℝ in atTop, ‖Real.log z‖ ≤ 1 * ‖z ^ (1 - α)‖ :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).bound (show 0 < (1 : ℝ) by norm_num)
  have hs := h₁.eventually hb
  filter_upwards [h₁.eventually_ge_atTop 1, h₂.eventually_ge_atTop 1,
      h₃.eventually_ge_atTop 1, hs] with x hx hlog hlog3 hlittle
  change ‖Real.log (Real.log x)‖ ≤ 1 * ‖(Real.log x) ^ (1 - α)‖ at hlittle
  have hz : 0 < Real.log x := by linarith
  have hlogpos : 0 < Real.log (Real.log x) := by simpa only [Function.comp_apply] using (zero_lt_one.trans_le hlog)
  have hlog3' : 1 ≤ Real.log (Real.log (Real.log x)) := hlog3
  rw [Real.norm_of_nonneg hlogpos.le, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _), one_mul] at hlittle
  apply (le_div_iff₀ hlogpos).mpr
  calc
    _ ≤ (Real.log x) ^ α * (Real.log x) ^ (1 - α) :=
      mul_le_mul_of_nonneg_left hlittle (Real.rpow_nonneg hz.le _)
    _ = Real.log x := by rw [← Real.rpow_add hz, show α + (1 - α) = 1 by ring, Real.rpow_one]
    _ ≤ _ := le_mul_of_one_le_right hz.le hlog3'

theorem coefficient (α : ℝ) (ha : α < 1) : SharpBounds.B19PomeranceAmicableUpperBound α := by
  have hfourth : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨X, hX⟩ := AmicableCertificate.explicit_count_upper_bound _ hfourth
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (logscale_dominates α ha)
  refine ⟨1 / 4, max 16 (max X Y), by norm_num, le_max_left _ _, ?_⟩
  intro x hx
  have hx' : max X Y ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 16).trans ((le_max_left _ _).trans hx)
  change ((Finset.Icc 1 (Nat.floor x)).filter (fun n => 1 ≤ n ∧
    AmicableManuscript.s n ≠ n ∧ AmicableManuscript.s (AmicableManuscript.s n) = n)).card
        ≤ x * Real.exp (-(1 / 4 : ℝ) * (Real.log x) ^ α)
  rw [← count_agrees]
  refine (hX x ((le_max_left _ _).trans hx')).trans ?_
  apply mul_le_mul_of_nonneg_left _ hx0
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (hY x ((le_max_right _ _).trans hx')) (by norm_num)

theorem epsilon_form (θ : ℝ) (hθ : 0 < θ) : SharpBounds.B22AmicableDensityPomeranceExpBound θ := by
  intro ε hε
  obtain ⟨c, X, hc, hX16, hX⟩ := coefficient (1 - θ) (by linarith)
  let Y := Real.exp (max 1 ((1 / c) ^ (1 / ε)))
  refine ⟨max X Y, hX16.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hxX := (le_max_left _ _).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) (hX16.trans hxX)
  have hL : max 1 ((1 / c) ^ (1 / ε)) ≤ Real.log x := by
    have ht : Y ≤ x := (le_max_right _ _).trans hx
    exact (Real.le_log_iff_exp_le hxpos).mpr ht
  have hz : 0 < Real.log x := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ (1 / c : ℝ)) _)
      ((le_max_right _ _).trans hL) hε.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ (1 / c : ℝ)),
      show 1 / ε * ε = 1 by field_simp, Real.rpow_one] at hp
  have hce : 1 ≤ c * (Real.log x) ^ ε := (div_le_iff₀ hc).mp hp |>.trans_eq (mul_comm _ _)
  have hbound : (Real.log x) ^ (1 - θ - ε) ≤ c * (Real.log x) ^ (1 - θ) := by
    calc
      _ ≤ (c * (Real.log x) ^ ε) * (Real.log x) ^ (1 - θ - ε) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hce (Real.rpow_nonneg hz.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hz, show ε + (1 - θ - ε) = 1 - θ by ring]
  exact (hX x hxX).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hbound])) hxpos.le)

theorem alpha_99 : SharpBounds.B19PomeranceAmicableUpperBound (99 / 100 : ℝ) :=
  coefficient _ (by norm_num)

theorem theta_01 : SharpBounds.B22AmicableDensityPomeranceExpBound (1 / 100 : ℝ) :=
  epsilon_form _ (by norm_num)

#print axioms theta_01

end Mode5AmicableBounds

#print axioms Mode5AmicableBounds.alpha_99

    namespace SharpBounds
    
    theorem target_bound : B22AmicableDensityPomeranceExpBound (1 / 100 : ℝ) :=
      Mode5AmicableBounds.theta_01
    
    end SharpBounds
    
    set_option pp.fullNames true in
    #print axioms SharpBounds.target_bound
