import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Order.Interval.Set.Monotone
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/- Zeta certificates from zeta-lab, commit b09fa4dd2f2182cf14b248e7ffc64ff03df2c534,
   https://github.com/teal-sea/zeta-lab . Copyright 2026 Thomas Lince, MIT.
   Bundled source uses the compatibility adaptations published by RSBounds. -/

/-
MIT License

Copyright (c) 2026 Thomas Lince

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

/- Apache-2.0 terms for the Zeta23 and PrimeNumberTheoremAnd portions.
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

noncomputable section

/- Source module RHHeight.Statement. -/
section ZetaCertificateFile0

/-!
# The target of hunt #137 (`rh_height_lean`): RH to height `T` for Mathlib's zeta

`RHUpToHeight T` says: every zero `ρ` of Mathlib's own `riemannZeta` in the open critical
strip with `0 < Im ρ ≤ T` lies on the critical line and is simple. The first target is
`RHHeight50 = RHUpToHeight 50`, where there are exactly ten such zeros; the second is
`RHHeight100`, with twenty-nine. Nothing in this file is proved about zeta: it holds the
statements as `Prop`s and the elementary facts that pin down what they say.

**Which multiplicity.** "Simple" is `analyticOrderAt riemannZeta ρ = 1`. This is the
multiplicity that the vendored `zeta23` count `Zeta23.Ncount` sums: there
`Zeta23.zeroMult ρ := (analyticOrderAt riemannZeta ρ).toNat`
(`lean/vendor/zeta23/Zeta23/Statement.lean`), and `toNat_analyticOrderAt_eq_one_iff` below
shows that `zeroMult ρ = 1` and `analyticOrderAt riemannZeta ρ = 1` are the same condition.
The window is the one `Zeta23.zerosIn 0 T` uses: `riemannZeta ρ = 0`, `0 < Re ρ < 1`
(`Zeta23.IsNontrivialZero`) and `0 < Im ρ ≤ T` (positive ordinates, not `|Im ρ|`).

**What this does not say.** It is a statement about finitely many zeros. It says nothing
above height `T` and nothing about the Riemann hypothesis (`docs/08`); like every
finite-height check it cannot tell zeta from the Davenport-Heilbronn function below that
function's first off-line zero (height 85.699, as `MISSION.md` records). The statement is
not vacuous: hunt #133 (`hunts/hardy_ten_zeros`) proves ten distinct zeros on the line with
ordinates in `(0, 50)`.

The proof plan is `hunts/rh_height_lean/PLAN.md`.
-/

open Complex

namespace RHHeight

/-- **RH to height `T`, with simplicity**, for Mathlib's `riemannZeta`: every zero `ρ` with
`0 < Re ρ < 1` and `0 < Im ρ ≤ T` has `Re ρ = 1/2` and analytic order exactly `1`. -/
def RHUpToHeight (T : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ T →
    ρ.re = 1 / 2 ∧ analyticOrderAt riemannZeta ρ = 1

/-- **The first target of hunt #137**: RH with simplicity to height 50. -/
def RHHeight50 : Prop := RHUpToHeight 50

/-- The second target: RH with simplicity to height 100. -/
def RHHeight100 : Prop := RHUpToHeight 100

/-- The zeros the statement quantifies over: `riemannZeta ρ = 0`, `0 < Re ρ < 1`,
`0 < Im ρ ≤ T`. As a set this is `Zeta23.zerosIn 0 T`. -/
def stripZerosUpTo (T : ℝ) : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T}

/-- A companion statement: exactly `n` distinct zeros in the window up to height `T`.
(`Set.ncard` of an infinite set is `0`, so for `n ≠ 0` this also asserts finiteness.)
The planned proof of `RHHeight50` yields `ZeroCountUpTo 50 10` on the way. -/
def ZeroCountUpTo (T : ℝ) (n : ℕ) : Prop := (stripZerosUpTo T).ncard = n

/-- `zeta23`'s multiplicity condition `zeroMult ρ = 1`, written out, is the simplicity
condition of `RHUpToHeight`: `ℕ∞.toNat` sends `⊤` to `0`, so `toNat = 1` forces order `1`. -/
theorem toNat_analyticOrderAt_eq_one_iff (ρ : ℂ) :
    (analyticOrderAt riemannZeta ρ).toNat = 1 ↔ analyticOrderAt riemannZeta ρ = 1 :=
  -- `ENat.toNat_eq_iff` at `n = 1`
  ENat.toNat_eq_iff one_ne_zero

theorem mem_stripZerosUpTo {T : ℝ} {ρ : ℂ} :
    ρ ∈ stripZerosUpTo T ↔
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T :=
  Iff.rfl

/-- `RHUpToHeight T` restated over the window set. -/
theorem rhUpToHeight_iff (T : ℝ) :
    RHUpToHeight T ↔
      ∀ ρ ∈ stripZerosUpTo T, ρ.re = 1 / 2 ∧ analyticOrderAt riemannZeta ρ = 1 := by
  constructor
  · rintro h ρ ⟨h0, h1, h2, h3, h4⟩
    exact h ρ h0 h1 h2 h3 h4
  · intro h ρ h0 h1 h2 h3 h4
    exact h ρ ⟨h0, h1, h2, h3, h4⟩

/-- A larger height gives the statement at every smaller height. -/
theorem RHUpToHeight.mono {T T' : ℝ} (hT : T' ≤ T) (h : RHUpToHeight T) : RHUpToHeight T' :=
  fun ρ h0 h1 h2 h3 h4 => h ρ h0 h1 h2 h3 (h4.trans hT)

/-- The second target implies the first. -/
theorem RHHeight100.toRHHeight50 (h : RHHeight100) : RHHeight50 :=
  RHUpToHeight.mono (by norm_num) h

end RHHeight

end ZetaCertificateFile0

/- Source module Zeta23.Defs. -/
section ZetaCertificateFile1

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/










open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set


namespace Zeta23

/-! ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/

/-- Paper Fourier transform / h_f :  paperFT f z = ∫ u, f u * exp (I * z * u)  for complex z
([Notation]; [subsec:weil] "h_f(z) := f̂(z) = ∫ f(u)e^{izu} du"). -/
def paperFT (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u : ℝ, f u * Complex.exp (Complex.I * z * (u : ℂ))

/-! ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/

/-- l := log(T/2π)  [Notation]. -/
def l (T : ℝ) : ℝ := Real.log (T / (2 * Real.pi))

/-- ℓ₁ := l + 2 log 2 − 1, "so that N(T,2T) = Tℓ₁/2π + O(l)"  [Notation]. -/
def ell1 (T : ℝ) : ℝ := l T + 2 * Real.log 2 - 1

/-- H(λ) := 2 − 1/λ − λ/3  [eq:Fdef]; H(1) = 2/3. -/
def Hfun (x : ℝ) : ℝ := 2 - 1 / x - x / 3

/-- F(λ) := λ / (1 + λ²/3)  [eq:Fdef]; F(1) = 3/4. -/
def Ffun (x : ℝ) : ℝ := x / (1 + x ^ 2 / 3)

/-- D₀ := T^{1/2}  [eq:D0]. -/
def D0 (T : ℝ) : ℝ := Real.sqrt T

/-- I := [T, 2T]  [Notation]. -/
def Iwin (T : ℝ) : Set ℝ := Icc T (2 * T)

/-- I' := (T − D₀, 2T + D₀]  [eq:D0]. -/
def Iprime (T : ℝ) : Set ℝ := Ioc (T - D0 T) (2 * T + D0 T)

lemma Hfun_one : Hfun 1 = 2 / 3 := by norm_num [Hfun]
lemma Ffun_one : Ffun 1 = 3 / 4 := by norm_num [Ffun]

/-! ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/

/-- μ(τ) := (1/2π)·Re (Γ'/Γ)(1/4 + iτ/2) − log π /(2π)   [eq:mudef].
Complex.digamma = logDeriv Gamma = Γ'/Γ (Mathlib Gamma/Digamma.lean). -/
def mu (τ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (Complex.digamma (1 / 4 + Complex.I * τ / 2)).re
    - Real.log Real.pi / (2 * Real.pi)

/-- Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π)·Re((X^s − 1)/s),  s = 1/2 + iτ  [eq:Pidef]
("the terms h_k(±i/2) coming from the pole of ζ … rewritten as the density Π_X"). -/
def PiX (X : ℝ) (τ : ℝ) : ℝ :=
  let s : ℂ := 1 / 2 + Complex.I * τ
  1 / (2 * Real.pi * (1 / 4 + τ ^ 2)) + (1 / Real.pi) * (((X : ℂ) ^ s - 1) / s).re

/-- P_X(τ) := −(1/π) Σ_{n ≤ X} Λ(n) n^{−1/2} cos(τ log n)  [eq:Pdef]. Sum over n ∈ Finset.Ioc 0 ⌊X⌋₊
(same indexing as Mathlib's Chebyshev.psi; Λ vanishes off prime powers; the n = 1 term is 0). -/
def PX (X : ℝ) (τ : ℝ) : ℝ :=
  -(1 / Real.pi) * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, (Λ n) / Real.sqrt n * Real.cos (τ * Real.log n)

/-- ν_X := μ + Π_X + P_X  [eq:nudef]. -/
def nuX (X : ℝ) (τ : ℝ) : ℝ := mu τ + PiX X τ + PX X τ

/-! ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/

/-- γ_ρ := (ρ − 1/2)/i = γ − i(β − 1/2), "so that ρ = 1/2 + iγ_ρ, |Im γ_ρ| < 1/2, and γ_ρ ∈ ℝ iff
β = 1/2"  [Notation]. -/
def gammaOf (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

/-- The reflection ρ ↦ 1 − ρ̄ (same ordinate γ, mirrored β)  [subsec:weil]. -/
def reflect (ρ : ℂ) : ℂ := 1 - (starRingEnd ℂ) ρ

/-- An abstract zero configuration: a set (carrier) of DISTINCT points ρ = β+iγ in the closed
strip 0 ≤ β ≤ 1 (the instances built from the zeros of ζ and of L(s,χ) lie in the open strip) with
multiplicities mult ρ ≥ 1, locally finite in the ordinate, and
invariant under ρ ↦ 1−ρ̄ with equal multiplicity. Paper §4 (after prop:zeroside), verbatim:
"Inequalities (eq:zeroside) hold for every locally finite multiset of points in the strip 0<β<1
that is invariant under ρ ↦ 1−ρ̄ and satisfies N(t+1)−N(t) ≪ log(t+3); they contain no
arithmetic."  [subsec:weil]: "The multiset {(γ_ρ,m_ρ)} is invariant under γ ↦ γ̄ (i.e. ρ ↦ 1−ρ̄;
multiplicities agree …)".  The quantitative local count N(t+1)−N(t) ≤ A₀ log(t+3) is not part of
this structure; it is a field of PaperInputs (H-RvM) in Zeta23/Hypotheses.lean.
Distinct points (the set) and multiplicities (the function) are deliberately separate objects. -/
structure ZeroConfig where
  /-- the set 𝒵 of distinct zeros -/
  carrier : Set ℂ
  /-- multiplicity m_ρ (value irrelevant off carrier) -/
  mult : ℂ → ℕ
  one_le_mult : ∀ ρ ∈ carrier, 1 ≤ mult ρ
  strip : ∀ ρ ∈ carrier, 0 ≤ ρ.re ∧ ρ.re ≤ 1
  reflect_mem : ∀ ρ ∈ carrier, reflect ρ ∈ carrier
  mult_reflect : ∀ ρ ∈ carrier, mult (reflect ρ) = mult ρ
  /-- local finiteness in the ordinate: finitely many zeros with T₁ < γ ≤ T₂ -/
  finite_window : ∀ T₁ T₂ : ℝ, (carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

namespace ZeroConfig

variable (Z : ZeroConfig)

/-- {ρ ∈ 𝒵 : T₁ < γ ≤ T₂}, γ = Im ρ (positive-ordinate window convention of [Results]; NOT |γ|). -/
def window (T₁ T₂ : ℝ) : Set ℂ := Z.carrier ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- on-line points: β = 1/2. -/
def onLine : Set ℂ := {ρ | ρ.re = 1 / 2}

/-- simple points: m_ρ = 1. -/
def simple : Set ℂ := {ρ | Z.mult ρ = 1}

/-- N(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} counted WITH multiplicity  [Results]. -/
def N (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂, Z.mult ρ

/-- N_d(T₁,T₂) := same, each distinct point counted once  [Results]. -/
def Nd (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂).ncard

/-- N₀(T₁,T₂) := zeros on the critical line with T₁ < γ ≤ T₂, WITH multiplicity  [Results]. -/
def N0 (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ Z.window T₁ T₂ ∩ onLine, Z.mult ρ

/-- N₀*(T₁,T₂) := zeros on the critical line with T₁ < γ ≤ T₂, WITHOUT multiplicity  [Results]. -/
def N0star (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ onLine).ncard

/-- N₀ˢ(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂, β = 1/2, m_ρ = 1}  [Results]. -/
def N0s (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ onLine ∩ Z.simple).ncard

/-- Nˢ(T₁,T₂) := number of simple zeros (any β) with T₁ < γ ≤ T₂  [Results]. -/
def Ns (T₁ T₂ : ℝ) : ℕ := (Z.window T₁ T₂ ∩ Z.simple).ncard

/-- Summand of Weil's form: m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ))  [eq:Wdef]. -/
def Wsummand (f g : ℝ → ℂ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * paperFT f (gammaOf ρ) * (starRingEnd ℂ) (paperFT g ((starRingEnd ℂ) (gammaOf ρ)))

/-- W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)), "Σ_ρ runs over the DISTINCT nontrivial zeros (of
either sign of γ) and the multiplicity is written explicitly"  [eq:Wdef]. As a tsum over the
subtype of carrier; absolute convergence is part of hypothesis H-EF. -/
def W (f g : ℝ → ℂ) : ℂ := ∑' ρ : Z.carrier, Z.Wsummand f g ρ

end ZeroConfig

/-! ## 4. The test family  [subsec:family] -/

/-- "Fix once and for all a nondecreasing function ϱ ∈ C³(ℝ) with ϱ = 0 on (−∞,0] and ϱ = 1 on
[1,∞)"  [subsec:family]. -/
structure TaperProfile (ϱ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ϱ
  monotone : Monotone ϱ
  eq_zero : ∀ x ≤ 0, ϱ x = 0
  eq_one : ∀ x ≥ 1, ϱ x = 1

/-- Fixed (T-independent) parameters: the profile ϱ, the exponent λ (lam; X = (T/2π)^λ), and the
ramp width w ([eq:wrange]: 1 ≤ w ≤ L/8; §6 takes w := 1). T is always a separate argument. -/
structure Params where
  ϱ : ℝ → ℝ
  lam : ℝ
  w : ℝ

/-- Standing assumptions on the fixed parameters: ϱ a taper profile, 0 < λ ≤ 1, w ≥ 1.
(The upper bound w ≤ L/8 of [eq:wrange] depends on T and is stated where used.) -/
structure Params.Valid (P : Params) : Prop where
  taper : TaperProfile P.ϱ
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w

namespace Params

variable (P : Params) (T : ℝ)

/-- L := λ·l  [Notation]. -/
def L : ℝ := P.lam * l T

/-- X := e^L = (T/2π)^λ  [Notation]. -/
def X : ℝ := Real.exp (P.L T)

/-- λ₁ := L/ℓ₁ = λ + O(1/l)  [Notation], [eq:ratio]. Not the same as λ. -/
def lam1 : ℝ := P.L T / ell1 T

/-- grid step h := 2π/L  [eq:fk]. -/
def hgrid : ℝ := 2 * Real.pi / P.L T

/-- d := ⌊T/h⌋ = ⌊LT/2π⌋  [eq:fk]. -/
def d : ℕ := ⌊P.L T * T / (2 * Real.pi)⌋₊

/-- τ_k := T + k h (k ∈ ℤ)  [eq:fk]. -/
def tau (k : ℤ) : ℝ := T + k * P.hgrid T

/-- the taper φ(u) := ϱ((L/2 − |u|)/w)  [eq:phidef]; supp φ = [−L/2, L/2] exactly. -/
def phi (u : ℝ) : ℝ := P.ϱ ((P.L T / 2 - |u|) / P.w)

/-- a := L⁻¹ ∫ φ²  [eq:abdef]. -/
def a : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 2

/-- b := L⁻¹ ∫ φ⁴  [eq:abdef]. -/
def b : ℝ := (P.L T)⁻¹ * ∫ u : ℝ, (P.phi T u) ^ 4

/-- φ̂(z) for complex z (paper convention, = h_φ(z)). -/
def phiHat (z : ℂ) : ℂ := paperFT (fun u => (P.phi T u : ℂ)) z

/-- φ̂ on the real line as a real number ("φ̂ and Φ are real, even, entire"); = Re of phiHat.
That the imaginary part vanishes is proved in Taper.lean, not assumed. -/
def phiHatR (r : ℝ) : ℝ := (P.phiHat T (r : ℂ)).re

/-- Φ := (φ²)^  [eq:PhigA], complex argument. -/
def Phi (z : ℂ) : ℂ := paperFT (fun u => (((P.phi T u) ^ 2 : ℝ) : ℂ)) z

/-- Φ on the real line as a real number; Φ(0) = aL. -/
def PhiR (r : ℝ) : ℝ := (P.Phi T (r : ℂ)).re

/-- (v ⋆ v)(y) := ∫ v(u) v(u+y) du  [eq:PhigA]. -/
def autocorr (v : ℝ → ℝ) (y : ℝ) : ℝ := ∫ u : ℝ, v u * v (u + y)

/-- g := φ² ⋆ φ²  [eq:PhigA]; Φ² = ĝ on ℝ, g(0) = bL. -/
def g (y : ℝ) : ℝ := autocorr (fun u => (P.phi T u) ^ 2) y

/-- A_φ := φ ⋆ φ  [eq:PhigA]; φ̂² = (A_φ)^. -/
def Aphi (y : ℝ) : ℝ := autocorr (P.phi T) y

/-- c_ϱ := 4‖ϱ'‖_∞ + 4‖ϱ''‖₁ (≥ 4)  [eq:phinorms]. -/
def crho : ℝ :=
  4 * (⨆ x : ℝ, |deriv P.ϱ x|) + 4 * ∫ x : ℝ, |deriv (deriv P.ϱ) x|

/-- ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))  [eq:psidef]; at r = 0 the paper's value is L (2/0 = ∞), which
Lean's 2/0 = 0 would get wrong, hence the explicit case. -/
def psi (r : ℝ) : ℝ := if r = 0 then P.L T else min (P.L T) (min (2 / |r|) (P.crho / (P.w * r ^ 2)))

/-- f_k(u) := φ(u) e^{−iτ_k u}  [eq:fk]; h_{f_k}(z) = φ̂(z − τ_k). -/
def fk (k : ℤ) (u : ℝ) : ℂ := (P.phi T u : ℂ) * Complex.exp (-(Complex.I * P.tau T k * u))

/-- ℰ_T := w/L + (l² + X) log l /(T l) + T^{λ/2 − 1}  [thm:traces]. -/
def calE : ℝ :=
  P.w / P.L T + (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) + T ^ (P.lam / 2 - 1)

/-! ### The prime-side matrix (second expression in [eq:Gdef]) -/

/-- G_{kl} via the PRIME side: ∫_ℝ φ̂(τ−τ_k) φ̂(τ−τ_l) ν_X(τ) dτ, X = e^L  [eq:Gdef, 2nd expression],
for arbitrary integer indices k, l. Real-valued. -/
def Gentry (k l : ℤ) : ℝ :=
  ∫ τ : ℝ, P.phiHatR T (τ - P.tau T k) * P.phiHatR T (τ - P.tau T l) * nuX (P.X T) τ

/-- The d×d prime-side matrix G = (G_{kl})_{0≤k,l<d} as a complex matrix (entries are real;
complex so that RHLinalg's RCLike lemmas and the zero-side matrix share one type). -/
def Gp : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => (P.Gentry T (k : ℤ) (l : ℤ) : ℂ)

/-- tr G̃ as the real number L⁻¹ Σ_{k<d} G_{kk} (what §5 computes)  [prop:trace]. -/
def trGtilde : ℝ := (P.L T)⁻¹ * ∑ k : Fin (P.d T), P.Gentry T k k

/-- tr G̃² = Σ_{k,l<d} G̃_{kl}² (= ‖G̃‖_F², G real symmetric)  [sec:prime intro]. -/
def trGtildeSq : ℝ := (P.L T)⁻¹ ^ 2 * ∑ k : Fin (P.d T), ∑ l : Fin (P.d T), P.Gentry T k l ^ 2

/-- scaling to tilde units M ↦ M/L  [eq:Gdef], [eq:AE]  (G̃, Ã, Ẽ). -/
def tilde {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.L T)⁻¹ : ℂ) • M

/-- scaling to hat units M ↦ M/(aL²)  [eq:hatunits]  (Ĝ, Â, Ê). Not to be mixed with tilde
units. -/
def hat {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ := ((P.a T * P.L T ^ 2)⁻¹ : ℂ) • M

end Params

/-! ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig

/-- zero-side summand m_ρ φ̂(γ_ρ − τ_k) φ̂(γ_ρ − τ_l). -/
def Gsummand (Z : ZeroConfig) (P : Params) (T : ℝ) (k l : ℤ) (ρ : ℂ) : ℂ :=
  (Z.mult ρ : ℂ) * P.phiHat T (gammaOf ρ - P.tau T k) * P.phiHat T (gammaOf ρ - P.tau T l)

/-- G_{kl} := W(f_k,f_l) = Σ_ρ m_ρ φ̂(γ_ρ−τ_k) φ̂(γ_ρ−τ_l)  [eq:Gdef, 1st expression] (zero side;
tsum over all distinct zeros). H-EF gives Z.Gz P T = P.Gp T. -/
def Gz (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑' ρ : Z.carrier, Z.Gsummand P T k l ρ

/-- 𝒵(I') := distinct zeros with ordinate γ ∈ I' = (T−D₀, 2T+D₀]  [§4 Block structure]. -/
def ZIprime (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.window (T - D0 T) (2 * T + D0 T)

/-- A_{kl} := Σ_{ρ : γ ∈ I'} m_ρ φ̂(γ_ρ−τ_k) φ̂(γ_ρ−τ_l)  [eq:AE] (a FINITE sum, finsum). -/
def Az (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => ∑ᶠ ρ ∈ Z.ZIprime T, Z.Gsummand P T k l ρ

/-- E := G − A  [eq:AE] (the tail: zeros with γ ∉ I', INCLUDING negative ordinates). -/
def Ez (Z : ZeroConfig) (P : Params) (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  Z.Gz P T - Z.Az P T

/-- 𝒮₁: β = 1/2 and m_ρ = 1, within 𝒵(I'). s₁ := #𝒮₁  [§4 Block structure]. -/
def S1 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ Z.simple
/-- 𝒮₂: β = 1/2 and m_ρ ≥ 2, within 𝒵(I'). s₂ := #𝒮₂. -/
def S2 (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ onLine ∩ {ρ | 2 ≤ Z.mult ρ}
/-- off-line points of 𝒵(I') (β ≠ 1/2); 𝒫 = unordered pairs {ρ, 1−ρ̄} of these, #offLine = 2p. -/
def offLine (Z : ZeroConfig) (T : ℝ) : Set ℂ := Z.ZIprime T ∩ {ρ | ρ.re ≠ 1 / 2}

/-- s₁ := #𝒮₁. -/
def s1 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S1 T).ncard
/-- s₂ := #𝒮₂. -/
def s2 (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.S2 T).ncard
/-- p := number of unordered off-line pairs {ρ,1−ρ̄} in 𝒵(I'); #offLine = 2p. -/
def p (Z : ZeroConfig) (T : ℝ) : ℕ := (Z.offLine T).ncard / 2

/-- N(I') := N(T−D₀, 2T+D₀)  [eq:Ncount]. -/
def NIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N (T - D0 T) (2 * T + D0 T)
/-- N_on(I') := Σ_{ρ ∈ 𝒮₁ ∪ 𝒮₂} m_ρ  [§4]. -/
def NonIprime (Z : ZeroConfig) (T : ℝ) : ℕ := Z.N0 (T - D0 T) (2 * T + D0 T)

end ZeroConfig

end Zeta23

end ZetaCertificateFile1

/- Source module Zeta23.Hypotheses. -/
section ZetaCertificateFile2

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
unproved declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/




open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set


namespace Zeta23

/-! ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/

/-- **H-EF** [prop:EF]/[eq:EF], verbatim: "Let f,g ∈ C_c²(ℝ) with supp f, supp g ⊂ [−L/2, L/2]. Then
    W(f,g) = ∫_ℝ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,   X = e^L."
where [eq:Wdef] "W(f,g) := Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)) … converges absolutely; here and below
Σ_ρ runs over the distinct nontrivial zeros (of either sign of γ) and the multiplicity is written
explicitly", h_f = paperFT f, and ν_X = μ + Π_X + P_X is Zeta23.nuX [eq:mudef]–[eq:nudef].
Source: Weil 1952 via [IK04, Theorem 5.12]; the paper's Appendix A [app:EF] derives this exact
normalisation from the literature form [eq:EFstd]. Zeta23/ExplicitFormula.lean proves
(literature form) → ExplicitFormulaPaper.
Shape notes: (i) quantified over every L > 0 (so X = e^L > 1 as the paper requires); (ii) the support
hypothesis is carried explicitly (without it the statement is false); (iii) the
absolute convergence of W and of the right-hand integral ("all integrals absolutely convergent",
App. A) are asserted as part of the package, since Lean's tsum/integral of a non-convergent
expression is 0; (iv) C_c² is rendered as ContDiff ℝ 2 + tsupport ⊆ [−L/2, L/2] (compact). -/
def ExplicitFormulaPaper (Z : ZeroConfig) : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (f g : ℝ → ℂ), ContDiff ℝ 2 f → ContDiff ℝ 2 g →
    tsupport f ⊆ Icc (-(L / 2)) (L / 2) → tsupport g ⊆ Icc (-(L / 2)) (L / 2) →
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)

/-! ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/

/-- **H-RvM**.
* main [eq:RvM], verbatim: "By the Riemann–von Mangoldt formula, with l := log(T/2π),
  N(T,2T) = (T/2π)(l + 2 log 2 − 1) + O(log T)."  (ell1 T = l T + 2 log 2 − 1.) Source: [Tit86, Thm 9.4].
* local_count [prop:tail]: "Let A₀ ≥ 1 be an absolute constant such that N(t+1) − N(t) ≤ A₀ log(t+3)
  for all t ≥ 0" — "classical [Tit86, Theorem 9.2]".
  Deviation (deliberate): stated two-sided, for all real t with
  log(|t|+3), i.e. also for windows of negative ordinate. The paper's proof of prop:tail bounds the
  zeros with γ ≤ 0 using the γ ↦ −γ symmetry of the zero set, which it states in [subsec:weil] but
  which is not a field of ZeroConfig; the two-sided local count is an equally classical consequence
  of [Tit86, 9.2] + that symmetry and removes the extra seam obligation. -/
structure RiemannVonMangoldt (Z : ZeroConfig) : Prop where
  main : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T
  local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)

/-! ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/

/-- **H-cheb** [lem:cheb], verbatim: "For x ≥ 2,
  Σ_{n≤x} Λ(n) ≪ x,  Σ_{n≤x} Λ(n)/√n ≤ 3√x (x ≥ x₀),  Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,
  Σ_{n≤x} Λ(n)² ≪ x log x,                                                          [eq:cheb1]
  Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),  Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).
                                                                                    [eq:cheb2]"
Source: [MV07, §2.2] (Chebyshev, Mertens; partial summation). Sums are over n ∈ Finset.Ioc 0 ⌊x⌋₊
(Mathlib's Chebyshev.psi indexing); Λ = ArithmeticFunction.vonMangoldt; the n = 1 terms vanish
(Λ 1 = 0; in cheb1c Lean reads 0/0 as 0). Each ≪ / O(·) is an ∃ C; cheb1b keeps the paper's
literal constant 3 with threshold x₀. Zeta23/Chebyshev.lean proves these fields. -/
structure ChebyshevMertens : Prop where
  cheb1a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ≤ C * x
  cheb1b : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / Real.sqrt n ≤ 3 * Real.sqrt x
  cheb1c : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (Real.sqrt n * Real.log n) ≤ C * Real.sqrt x / Real.log x
  cheb1d : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 ≤ C * x * Real.log x
  cheb2a : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n - Real.log x ^ 2 / 2| ≤ C * Real.log x
  cheb2b : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n ^ 2 / n * (Real.log x - Real.log n) - Real.log x ^ 3 / 6|
      ≤ C * Real.log x ^ 2

/-! ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/

/-- The weighted ("generalised") Hilbert inequality with constant C [lem:MV], verbatim:
"Let λ_1,…,λ_R be distinct real numbers, δ_r := min_{s≠r} |λ_r − λ_s|, and x_r, z_r ∈ ℂ. Then
  |Σ_{r≠s} x_r conj(z_s)/(λ_r − λ_s)| ≤ (3π/2) (Σ_r |x_r|²/δ_r)^{1/2} (Σ_r |z_r|²/δ_r)^{1/2}."
Source: [MV74, Theorem 2] for z = x (the paper citation); the bilinear form is derived in the paper by a
3-line operator-norm argument. "Any absolute constant in place of 3π/2 would suffice below."
Shape notes: index set = any Fintype ι with DecidableEq; distinctness = injectivity of freq; instead
of δ_r := min_{s≠r}|λ_r−λ_s| (undefined for R = 1) we allow ANY admissible weights 0 < δ_r ≤
|λ_r − λ_s| (s ≠ r) — equivalent to the paper's statement since the right side is antitone in δ.
The bilinear (x,z) form is assumed directly (it is what prop:PP/prop:cross consume). -/
def MVHilbert (C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (freq δ : ι → ℝ) (x z : ι → ℂ),
    Function.Injective freq → (∀ r, 0 < δ r) → (∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) →
    ‖∑ r, ∑ s, if r = s then (0 : ℂ) else x r * conj (z s) / ((freq r - freq s : ℝ) : ℂ)‖
      ≤ C * Real.sqrt (∑ r, ‖x r‖ ^ 2 / δ r) * Real.sqrt (∑ r, ‖z r‖ ^ 2 / δ r)

/-! ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/

/-- **H-Γ** [eq:mufacts], verbatim: "μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1,
  μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²),  μ'(τ) ≪ |τ|⁻¹  (|τ| ≥ 1)"
("(eq:mufacts) is Stirling's formula and Re Γ'/Γ(σ+it) = −γ_E + Σ_{n≥0}(1/(n+1) − (n+σ)/((n+σ)²+t²))"),
and the pure-Γ halves of [eq:muints]:
  "∫_T^{2T} μ(τ) dτ = Tℓ₁/(2π) + O(1/T)",   "∫_T^{2T} μ(τ)² dτ = (Tℓ₁²/4π²)(1 + O(l⁻²))".
(The remaining clause of [eq:muints], "= N(T,2T) + O(l)", is [eq:RvM] and is NOT restated here.)
Source: Stirling for Γ'/Γ (e.g. [MV07, App. C]). This structure only STATES the facts; they are
proved in Zeta23/GammaFacts/Complete.lean (`gammaFacts : GammaFacts`, via the digamma series and a
vertical-line Stirling estimate in Zeta23/GammaFacts/*). "increasing" is rendered as MonotoneOn on [0,∞)
(nondecreasing), which is all prop:trace's Riemann-sum comparison uses. -/
structure GammaFacts : Prop where
  even : ∀ τ : ℝ, mu (-τ) = mu τ
  smooth : ContDiff ℝ ∞ mu
  monotoneOn : MonotoneOn mu (Ici 0)
  mu_zero_le : ∀ τ : ℝ, mu 0 ≤ mu τ
  neg_one_lt_mu_zero : -1 < mu 0
  stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2
  deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv mu τ| ≤ C / |τ|
  int_mu : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ C / T
  int_mu_sq : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(∫ τ in T..(2 * T), mu τ ^ 2) - T * ell1 T ^ 2 / (4 * Real.pi ^ 2)|
      ≤ C * (T * ell1 T ^ 2 / (4 * Real.pi ^ 2)) / l T ^ 2

/-! ## The bundle -/

/-- The published analytic inputs of the paper ([thm:A]: "besides these it uses only Weil's explicit
formula, Stirling's formula for Γ'/Γ, the Riemann–von Mangoldt formula (eq:RvM) and the bound
N(t+1)−N(t) ≪ log(t+3)" + "Chebyshev–Mertens estimates … and the Montgomery–Vaughan generalised
Hilbert inequality"), stated for an abstract zero configuration Z. Every headline theorem takes
(H : PaperInputs Z) explicitly. -/
structure PaperInputs (Z : ZeroConfig) : Prop where
  /-- H-EF  [prop:EF]/[eq:EF] -/
  EF : ExplicitFormulaPaper Z
  /-- H-RvM [eq:RvM] + local count [prop:tail] -/
  RvM : RiemannVonMangoldt Z
  /-- H-cheb [lem:cheb] -/
  cheb : ChebyshevMertens
  /-- H-MV [lem:MV], ∃ absolute constant -/
  MV : ∃ C : ℝ, 0 < C ∧ MVHilbert C
  /-- H-Γ [eq:mufacts] + Γ-halves of [eq:muints] -/
  Gamma : GammaFacts

end Zeta23

end ZetaCertificateFile2

/- Source module Zeta23.Defs.Counting. -/
section ZetaCertificateFile3

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs/Counting.lean — elementary counting facts for an abstract ZeroConfig.
[eq:trivialchain] at the abstract level; Statement.lean transfers it to ζ.
-/


open Set


namespace Zeta23.ZeroConfig

variable (Z : ZeroConfig) (T₁ T₂ : ℝ)

lemma window_finite : (Z.window T₁ T₂).Finite := Z.finite_window T₁ T₂

lemma window_subset_carrier : Z.window T₁ T₂ ⊆ Z.carrier := inter_subset_left

/-- For s inside a window: #s ≤ Σ_{ρ∈s} m_ρ (since m_ρ ≥ 1). -/
lemma ncard_le_finsum_mult {s : Set ℂ} (hs : s ⊆ Z.window T₁ T₂) :
    s.ncard ≤ ∑ᶠ ρ ∈ s, Z.mult ρ := by
  have hfin : s.Finite := (Z.window_finite T₁ T₂).subset hs
  rw [Set.ncard_eq_toFinset_card s hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro ρ hρ
  exact Z.one_le_mult ρ (Z.window_subset_carrier T₁ T₂ (hs (hfin.mem_toFinset.mp hρ)))

/-- Monotonicity of Σ m_ρ over finite subsets of a window. -/
lemma finsum_mult_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) :
    ∑ᶠ ρ ∈ s, Z.mult ρ ≤ ∑ᶠ ρ ∈ t, Z.mult ρ := by
  have htf : t.Finite := (Z.window_finite T₁ T₂).subset ht
  have hsf : s.Finite := htf.subset hst
  rw [finsum_mem_eq_finite_toFinset_sum _ hsf, finsum_mem_eq_finite_toFinset_sum _ htf]
  apply Finset.sum_le_sum_of_subset
  exact Set.Finite.toFinset_subset_toFinset.mpr hst

lemma ncard_mono {s t : Set ℂ} (hst : s ⊆ t) (ht : t ⊆ Z.window T₁ T₂) : s.ncard ≤ t.ncard :=
  Set.ncard_le_ncard hst ((Z.window_finite T₁ T₂).subset ht)

/-- [eq:trivialchain] for an abstract zero configuration:
N₀ˢ ≤ N₀* ≤ N₀ ≤ N and N₀ˢ ≤ Nˢ ≤ N_d ≤ N. -/
theorem trivial_chain :
    Z.N0s T₁ T₂ ≤ Z.N0star T₁ T₂ ∧ Z.N0star T₁ T₂ ≤ Z.N0 T₁ T₂ ∧ Z.N0 T₁ T₂ ≤ Z.N T₁ T₂ ∧
    Z.N0s T₁ T₂ ≤ Z.Ns T₁ T₂ ∧ Z.Ns T₁ T₂ ≤ Z.Nd T₁ T₂ ∧ Z.Nd T₁ T₂ ≤ Z.N T₁ T₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Z.ncard_mono T₁ T₂ inter_subset_left inter_subset_left
  · exact Z.ncard_le_finsum_mult T₁ T₂ inter_subset_left
  · exact Z.finsum_mult_mono T₁ T₂ inter_subset_left subset_rfl
  · exact Z.ncard_mono T₁ T₂ (inter_subset_inter_left _ inter_subset_left) inter_subset_left
  · exact Z.ncard_mono T₁ T₂ inter_subset_left subset_rfl
  · exact Z.ncard_le_finsum_mult T₁ T₂ subset_rfl

/-- N_d ≤ N on any window (distinct ≤ with multiplicity). -/
lemma Nd_le_N : Z.Nd T₁ T₂ ≤ Z.N T₁ T₂ := (Z.trivial_chain T₁ T₂).2.2.2.2.2

/-- N₀* ≤ N_d. -/
lemma N0star_le_Nd : Z.N0star T₁ T₂ ≤ Z.Nd T₁ T₂ :=
  Z.ncard_mono T₁ T₂ inter_subset_left subset_rfl

end Zeta23.ZeroConfig

end ZetaCertificateFile3

/- Source module Zeta23.Statement. -/
section ZetaCertificateFile4

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement.lean — the statement layer.

Canonical text: the paper, §1 [Results], [eq:trivialchain], [thm:A], [thm:B], [thm:C].

It (1) defines nontrivial zeros, multiplicity (via analyticOrderAt) and the six counting functions of
§1 directly against Mathlib; (2) packages the "seam" facts needed to view them as an abstract
Zeta23.ZeroConfig (structure ZetaSeam — classical facts about ζ, established from Mathlib elsewhere in
the repository, not paper inputs); (3) states Theorems A, B, C in ε-form (fixed λ ∈ (0,1) with
constant H(λ), F(λ), then the 2/3, 1/2, 3/4 liminf wrappers via λ → 1⁻);
(4) proves the sanity anchors connecting to Mathlib's RiemannHypothesis and [eq:trivialchain].
-/





open scoped BigOperators ComplexConjugate
open Complex Set


namespace Zeta23

/-! ## 1. Nontrivial zeros and multiplicity, against Mathlib -/

/-- ρ is a nontrivial zero of ζ: "ρ = β + iγ runs over the nontrivial zeros of ζ(s)" [Results],
rendered as ζ(ρ) = 0 with 0 < Re ρ < 1 (the critical strip). Mathlib's RiemannHypothesis phrases
"nontrivial" as "not of the form −2(n+1) and ≠ 1"; every strip zero is nontrivial in that sense
(lemma IsNontrivialZero.not_trivial below); the converse (all such zeros lie in the open strip) is
classical (nonvanishing on Re s ≥ 1 and, via the functional equation, on Re s ≤ 0) and is not
needed for the statements. -/
def IsNontrivialZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- m_ρ, "the multiplicity of ρ" [Results]: the order of vanishing of ζ at ρ, via Mathlib's
analyticOrderAt (ℕ∞-valued; toNat sends ⊤ to 0, so 1 ≤ zeroMult ρ encodes BOTH "ζ is not locally
identically zero at ρ" and "ρ is a zero" — see ZetaSeam.one_le_mult). -/
def zeroMult (ρ : ℂ) : ℕ := (analyticOrderAt riemannZeta ρ).toNat

/-- {ρ nontrivial zero : T₁ < γ ≤ T₂}, γ = Im ρ  [Results] (positive-ordinate window; NOT |γ|). -/
def zerosIn (T₁ T₂ : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ T₁ < ρ.im ∧ ρ.im ≤ T₂}

/-- N(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} "(counted with multiplicity)"  [Results]. -/
def Ncount (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂, zeroMult ρ

/-- N_d(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂} "(each distinct point counted once)"  [Results]. -/
def Ndist (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂).ncard

/-- N₀(T₁,T₂) := "the number of zeros on the critical line with T₁ < γ ≤ T₂ counted with …
multiplicity"  [Results]. -/
def N0 (T₁ T₂ : ℝ) : ℕ := ∑ᶠ ρ ∈ zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2}, zeroMult ρ

/-- N₀*(T₁,T₂) := same "without multiplicity"  [Results]. This is what Theorem A bounds. -/
def N0star (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2}).ncard

/-- N₀ˢ(T₁,T₂) := #{ρ : T₁ < γ ≤ T₂, β = 1/2, m_ρ = 1}  [Results]. -/
def N0simple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2} ∩ {ρ | zeroMult ρ = 1}).ncard

/-- Nˢ(T₁,T₂) := "the number of simple zeros" with T₁ < γ ≤ T₂  [Results]. -/
def Nsimple (T₁ T₂ : ℝ) : ℕ := (zerosIn T₁ T₂ ∩ {ρ | zeroMult ρ = 1}).ncard

/-! ## 2. The seam: ζ's zeros as an abstract ZeroConfig -/

/-- Classical facts about ζ needed to instantiate Zeta23.ZeroConfig; these are established from
Mathlib elsewhere in the repository (identity theorem + ζ(2) ≠ 0 for one_le_mult; functional equation
riemannZeta_one_sub / completedRiemannZeta_one_sub + Γ-nonvanishing + conjugation symmetry at the
level of analyticOrderAt for the reflection facts; isolated zeros + the pole at 1 for finiteness),
and are not inputs of the paper. Paper [subsec:weil]: "The multiset {(γ_ρ,m_ρ)} is invariant under
γ ↦ γ̄ (i.e. ρ ↦ 1−ρ̄; multiplicities agree because conj ξ(conj s) = ξ(s) = ξ(1−s))". -/
structure ZetaSeam : Prop where
  /-- H-fin: at a nontrivial zero the analytic order is finite and ≥ 1. -/
  one_le_mult : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ
  /-- H-symm (set): ρ ↦ 1 − conj ρ preserves nontrivial zeros. -/
  reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ)
  /-- H-symm (multiplicity). -/
  mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ
  /-- local finiteness: finitely many nontrivial zeros with T₁ < γ ≤ T₂. -/
  finite_window : ∀ T₁ T₂ : ℝ, ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite

/-- The nontrivial zeros of ζ with their multiplicities, as an abstract zero configuration.
carrier := {ρ | IsNontrivialZero ρ} exactly, mult := zeroMult exactly (seam requirement: H-EF's
W then ranges over exactly the nontrivial zeros weighted by exactly the analytic order). -/
def zetaZeros (hs : ZetaSeam) : ZeroConfig where
  carrier := {ρ | IsNontrivialZero ρ}
  mult := zeroMult
  one_le_mult := hs.one_le_mult
  strip := fun _ h => ⟨h.2.1.le, h.2.2.le⟩
  reflect_mem := hs.reflect_zero
  mult_reflect := hs.mult_reflect
  finite_window := hs.finite_window

section seam_rfl
variable (hs : ZetaSeam) (T₁ T₂ : ℝ)

@[simp] lemma zetaZeros_carrier : (zetaZeros hs).carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeros_mult : (zetaZeros hs).mult = zeroMult := rfl
@[simp] lemma zetaZeros_simple : (zetaZeros hs).simple = {ρ | zeroMult ρ = 1} := rfl

lemma zetaZeros_window : (zetaZeros hs).window T₁ T₂ = zerosIn T₁ T₂ := by
  ext ρ; simp [ZeroConfig.window, zerosIn]

@[simp] lemma zetaZeros_N : (zetaZeros hs).N T₁ T₂ = Ncount T₁ T₂ := by
  simp [ZeroConfig.N, Ncount, zetaZeros_window]
@[simp] lemma zetaZeros_Nd : (zetaZeros hs).Nd T₁ T₂ = Ndist T₁ T₂ := by
  simp [ZeroConfig.Nd, Ndist, zetaZeros_window]
@[simp] lemma zetaZeros_N0 : (zetaZeros hs).N0 T₁ T₂ = N0 T₁ T₂ := by
  simp [ZeroConfig.N0, N0, zetaZeros_window, ZeroConfig.onLine]
@[simp] lemma zetaZeros_N0star : (zetaZeros hs).N0star T₁ T₂ = N0star T₁ T₂ := by
  simp [ZeroConfig.N0star, N0star, zetaZeros_window, ZeroConfig.onLine]
@[simp] lemma zetaZeros_N0s : (zetaZeros hs).N0s T₁ T₂ = N0simple T₁ T₂ := by
  simp [ZeroConfig.N0s, N0simple, zetaZeros_window, ZeroConfig.onLine]
@[simp] lemma zetaZeros_Ns : (zetaZeros hs).Ns T₁ T₂ = Nsimple T₁ T₂ := by
  simp [ZeroConfig.Ns, Nsimple, zetaZeros_window]

end seam_rfl

/-! ## 3. Sanity anchors (connection to Mathlib's existing statement of RH) -/

/-- A strip zero is a "nontrivial zero" in the sense inlined in Mathlib's RiemannHypothesis:
not a trivial zero −2(n+1) (those have real part ≤ −2) and not the pole 1. -/
lemma IsNontrivialZero.not_trivial {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (¬∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    have := h.2.1
    simp at this
    linarith
  · rintro rfl
    simpa using h.2.2

/-- Mathlib's RiemannHypothesis puts every nontrivial zero (in our sense) on the critical line. -/
theorem RH_implies_on_line (hRH : RiemannHypothesis) {ρ : ℂ} (h : IsNontrivialZero ρ) :
    ρ.re = 1 / 2 :=
  hRH ρ h.1 h.not_trivial.1 h.not_trivial.2

/-- Sanity anchor 1: under Mathlib's RiemannHypothesis all counted zeros are on the
line, so the on-line counts equal the full counts, with and without multiplicity. No other
hypotheses. -/
theorem RH_implies_all_on_line (hRH : RiemannHypothesis) (T₁ T₂ : ℝ) :
    N0 T₁ T₂ = Ncount T₁ T₂ ∧ N0star T₁ T₂ = Ndist T₁ T₂ := by
  have hset : zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2} = zerosIn T₁ T₂ := by
    ext ρ
    simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
    exact fun hρ => RH_implies_on_line hRH hρ.1
  unfold N0 Ncount N0star Ndist
  rw [hset]
  exact ⟨rfl, rfl⟩

/-- Sanity anchor 2 [eq:trivialchain], verbatim: "trivially N₀ˢ ≤ N₀* ≤ N₀ ≤ N,
N₀ˢ ≤ Nˢ ≤ N_d ≤ N". Needs the seam facts (finiteness of the window; m_ρ ≥ 1), nothing from the
paper. -/
theorem trivial_chain (hs : ZetaSeam) (T₁ T₂ : ℝ) :
    N0simple T₁ T₂ ≤ N0star T₁ T₂ ∧ N0star T₁ T₂ ≤ N0 T₁ T₂ ∧ N0 T₁ T₂ ≤ Ncount T₁ T₂ ∧
    N0simple T₁ T₂ ≤ Nsimple T₁ T₂ ∧ Nsimple T₁ T₂ ≤ Ndist T₁ T₂ ∧ Ndist T₁ T₂ ≤ Ncount T₁ T₂ := by
  simpa using (zetaZeros hs).trivial_chain T₁ T₂

/-! ## 4. Theorems A, B, C

The headline theorems Zeta23.thmA, thmA_cumulative, thmA_lam, thmB, thmB_cumulative, thmB_lam, thmC,
thmC_cumulative, thmC_lam are proved in Zeta23/Final.lean (their types display the full trust base:
literature explicit formula, Riemann–von Mangoldt, Montgomery–Vaughan, Γ-facts), on top of the
versions Zeta23.thmA_of_traces etc. in Zeta23/Main.lean (thm:traces as an explicit hypothesis). This file
stays light (definitions + anchors) so that it can be read and imported cheaply.

Paper [thm:A], verbatim: "Let 0 < λ ≤ 1 be fixed. There are constants c(λ) > 0 and T₀(λ) such that
for all T ≥ T₀(λ)   N₀*(T,2T) ≥ (H(λ) − c(λ) loglogT/logT) N(T,2T),
and for λ < 1 the factor loglog T may be omitted. In particular
  liminf_{T→∞} N₀*(T,2T)/N(T,2T) ≥ 2/3,   liminf_{T→∞} N₀*(T)/N(T) ≥ 2/3".
Formal target: the ε-forms, for each fixed λ ∈ (0,1) with constant
H(λ) (resp. 2F(λ)−1, F(λ)), which absorb c(λ)/log T; then the 2/3 (resp. 1/2, 3/4) forms via
sup_{λ<1} H(λ) = H(1) = 2/3 etc. The effective c(λ) forms are not stated. -/

/-- The statement of Theorem A (2/3, dyadic ε-form) as a Prop, for reference; Zeta23.thmA proves it. -/
def ThmA_statement : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 / 3 - ε) * (Ncount T (2 * T) : ℝ) ≤ N0star T (2 * T)

/-- The statement of Theorem B (1/2, dyadic ε-form). -/
def ThmB_statement : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (1 / 2 - ε) * (Ncount T (2 * T) : ℝ) ≤ N0simple T (2 * T)

/-- The statement of Theorem C (3/4, dyadic ε-form). -/
def ThmC_statement : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (3 / 4 - ε) * (Ncount T (2 * T) : ℝ) ≤ Ndist T (2 * T)

end Zeta23

end ZetaCertificateFile4

/- Source module Zeta23.Statement.Seam. -/
section ZetaCertificateFile5

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement/Seam.lean — discharging the ζ-seam obligations of Zeta23.ZetaSeam from Mathlib. These are classical facts about riemannZeta, not inputs of the paper:
  * one_le_mult   : at a nontrivial zero the analytic order of ζ is finite and ≥ 1
                    (ζ analytic on ℂ ∖ {1}, which is connected, and ζ(2) ≠ 0 ⇒ identity theorem);
  * finite_window : finitely many nontrivial zeros with T₁ < Im ρ ≤ T₂
                    (zeros of ζ are locally finite on ℂ ∖ {1}; near 1 there are none because of the
                    pole; the closed box [0,1] × [T₁,T₂] is compact).
reflect_zero / mult_reflect (functional equation + conjugation) are proved elsewhere in the
repository.
-/







open Complex Set Filter Topology


namespace Zeta23

/-- ζ is analytic on ℂ ∖ {1}. -/
lemma riemannZeta_analyticOnNhd_compl_one : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
  intro s hs
  exact (differentiableAt_riemannZeta hs).differentiableWithinAt

/-- ℂ ∖ {1} is connected. -/
lemma isConnected_compl_one : IsConnected ({1}ᶜ : Set ℂ) :=
  isConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 1

/-- ζ is not locally identically zero anywhere on ℂ ∖ {1}. -/
lemma analyticOrderAt_riemannZeta_ne_top {s : ℂ} (hs : s ≠ 1) :
    analyticOrderAt riemannZeta s ≠ ⊤ := by
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  refine riemannZeta_analyticOnNhd_compl_one.analyticOrderAt_ne_top_of_isPreconnected
    isConnected_compl_one.isPreconnected h2 hs ?_
  rw [(riemannZeta_analyticOnNhd_compl_one 2 h2).analyticOrderAt_eq_zero.mpr
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
  exact ENat.zero_ne_top

/-- Seam obligation H-fin. -/
theorem ZetaSeam.one_le_mult_holds : ∀ ρ, IsNontrivialZero ρ → 1 ≤ zeroMult ρ := by
  intro ρ h
  have hρ1 : ρ ≠ 1 := h.not_trivial.2
  have han : AnalyticAt ℂ riemannZeta ρ := riemannZeta_analyticOnNhd_compl_one ρ hρ1
  have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr h.1
  have hnetop := analyticOrderAt_riemannZeta_ne_top hρ1
  unfold zeroMult
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_coe, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
  omega

/-- The zeros of ζ (away from 1) are locally finite on all of ℂ. -/
lemma riemannZeta_zeros_locallyFinite (z : ℂ) :
    ∃ t ∈ 𝓝 z, (t ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0}).Finite := by
  by_cases hz : z = 1
  · -- near the pole there are no zeros at all
    subst hz
    have hres := riemannZeta_residue_one
    have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), riemannZeta s ≠ 0 := by
      have : ∀ᶠ s in 𝓝[≠] (1 : ℂ), (s - 1) * riemannZeta s ≠ 0 :=
        hres.eventually_ne one_ne_zero
      exact this.mono fun s hs h => hs (by simp [h])
    rw [eventually_nhdsWithin_iff] at hev
    refine ⟨{s | s ∈ ({1}ᶜ : Set ℂ) → riemannZeta s ≠ 0}, hev, ?_⟩
    refine (Set.finite_empty).subset ?_
    rintro s ⟨hs, hs1, hz⟩
    exact hs hs1 hz
  · have hcod := (riemannZeta_analyticOnNhd_compl_one).eqOn_zero_or_eventually_ne_zero_of_preconnected
      isConnected_compl_one.isPreconnected
    rcases hcod with hzero | hcod
    · exfalso
      have : riemannZeta 2 = 0 := hzero (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ))
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) this
    · rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
      obtain ⟨t, ht, hfin⟩ := hcod z hz
      refine ⟨t, ht, hfin.subset ?_⟩
      rintro s ⟨hst, hs1, hs0⟩
      exact ⟨hst, hs1, by simpa using hs0⟩

/-- Seam obligation: local finiteness of the nontrivial zeros in ordinate windows. -/
theorem ZetaSeam.finite_window_holds (T₁ T₂ : ℝ) :
    ({ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite := by
  set K : Set ℂ := (Icc 0 1) ×ℂ (Icc T₁ T₂) with hK
  have hKc : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  choose t ht hfin using riemannZeta_zeros_locallyFinite
  obtain ⟨I, -, hcover⟩ := hKc.elim_nhds_subcover t (fun z _ => ht z)
  have hfinU : (⋃ z ∈ I, (t z ∩ {ρ : ℂ | ρ ≠ 1 ∧ riemannZeta ρ = 0})).Finite :=
    I.finite_toSet.biUnion fun z _ => hfin z
  refine hfinU.subset ?_
  rintro ρ ⟨hρ, hT₁, hT₂⟩
  have hρK : ρ ∈ K := by
    refine ⟨⟨hρ.2.1.le, hρ.2.2.le⟩, ⟨hT₁.le, hT₂⟩⟩
  obtain ⟨z, hzI, hρz⟩ := mem_iUnion₂.mp (hcover hρK)
  exact mem_iUnion₂.mpr ⟨z, hzI, hρz, hρ.not_trivial.2, hρ.1⟩

/-- With H-fin and finiteness discharged above, a ZetaSeam needs only the two reflection facts
(functional equation + conjugation symmetry). -/
theorem ZetaSeam.of_reflect
    (h₁ : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ))
    (h₂ : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ) : ZetaSeam :=
  ⟨ZetaSeam.one_le_mult_holds, h₁, h₂, ZetaSeam.finite_window_holds⟩

end Zeta23

end ZetaCertificateFile5

/- Source module Zeta23.ZetaReflect. -/
section ZetaCertificateFile6

set_option maxHeartbeats 3200000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ZetaReflect.lean — the two reflection seam obligations of ZetaSeam.

Paper [subsec:weil], verbatim: "The multiset {(γ_ρ, m_ρ)} is invariant under
γ ↦ γ̄ (i.e. ρ ↦ 1 − ρ̄; multiplicities agree because conj ξ(conj s) = ξ(s) =
ξ(1−s))".  These are CLASSICAL facts about ζ, not paper inputs.

Contents:
  • riemannZeta_conj : ζ(s̄) = ζ(s)̄ for s ≠ 1 (Schwarz reflection: Dirichlet
    series on Re s > 1 + the identity theorem on ℂ∖{1});
  • analyticOrderAt_conj_conj : vanishing order is invariant under z ↦ z̄
    conjugation of a function (general lemma);
  • analyticOrderAt_zeta_one_sub : order transport through the functional
    equation ζ(1−s) = 2(2π)^{−s}Γ(s)cos(πs/2)·ζ(s) (prefactor nonvanishing in
    the strip);
  • zeta_reflect_zero, zeta_mult_reflect : the ZetaSeam field shapes.
-/










open Complex
open scoped ComplexConjugate

namespace Zeta23

/-! ### 1. Schwarz reflection for ζ -/

/-- Conjugation symmetry of ζ. -/
theorem riemannZeta_conj {s : ℂ} (_hs : s ≠ 1) :
    riemannZeta (conj s) = conj (riemannZeta s) := _root_.riemannZeta_conj s

/-! ### 2. Vanishing order under conjugation -/

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z => conj z) (nhds (conj w)) (nhds w) := by
  have h := (Complex.continuous_conj).tendsto (conj w)
  rwa [Complex.conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rw [Complex.conj_conj] at h2
  exact h2

/-- The vanishing order of z ↦ conj (f (conj z)) at conj w equals that of f at w. -/
theorem analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by rw [hz]; rfl
      rw [this]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj]
      rfl
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Filter.Eventually.of_forall fun u => by
        simp only [Complex.conj_conj])
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

/-- Order of ζ is conjugation-symmetric away from the pole. -/
theorem analyticOrderAt_zeta_conj {w : ℂ} (hw : w ≠ 1) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hne : conj w ≠ 1 := by
    intro h
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [Complex.conj_conj, map_one] at h2
    exact hw h2
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne :
      conj w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    rw [riemannZeta_conj (by simpa using hz), Complex.conj_conj]
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

/-! ### 3. Order transport through the functional equation -/

/-- The prefactor of [riemannZeta_one_sub]: E(s) = 2(2π)^{−s} Γ(s) cos(πs/2). -/
private noncomputable def Efac (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)

private lemma two_pi_ne_zero' : (2 * (Real.pi : ℂ)) ≠ 0 := by
  simp only [ne_eq, mul_eq_zero, not_or]
  exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩

private lemma Efac_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : Efac s ≠ 0 := by
  have hsne : ∀ m : ℕ, s ≠ -m := by
    intro m h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) h0
  have hcpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_pi_ne_zero']
    exact Complex.exp_ne_zero _
  have hcos : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    have hπ : ((Real.pi : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
      linear_combination (2 : ℂ) * hk
    have hs_eq : s = ((2 * k + 1 : ℤ) : ℂ) := by
      have h3 := mul_left_cancel₀ hπ h2
      rw [h3]
      push_cast
      ring
    rw [hs_eq, Complex.intCast_re] at h0 h1
    have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
    have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
    omega
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsne
  unfold Efac
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow) hΓ) hcos

private lemma analyticAt_Efac {s : ℂ} (h0 : 0 < s.re) : AnalyticAt ℂ Efac s := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards with z
    exact (differentiableAt_id.neg).const_cpow (Or.inl two_pi_ne_zero')
  have h2 : AnalyticAt ℂ Complex.Gamma s := by
    rw [analyticAt_iff_eventually_differentiableAt]
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds h0] with z hz
    refine Complex.differentiableAt_Gamma z fun m => ?_
    intro h
    rw [h] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz
  have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hlin : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) * z / 2) s := by
      apply AnalyticAt.div_const
      exact analyticAt_const.mul analyticAt_id
    exact Complex.analyticAt_cos.comp hlin
  have h4 : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    analyticAt_const.mul h1
  exact (h4.mul h2).mul h3

/-- Order transport through the functional equation: for w in the open strip,
ord_{1−w} ζ = ord_w ζ. -/
theorem analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} := by
    change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 1})
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ (fun z : ℂ => 1 - z)) =ᶠ[nhds w]
      (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := by
      intro n h
      rw [h] at hz
      simp only [Complex.neg_re, Complex.natCast_re] at hz
      exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) hz.1
    have hzne1 : z ≠ 1 := by
      intro h
      rw [h] at hz
      simp only [Complex.one_re] at hz
      exact lt_irrefl 1 hz.2
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
    unfold Efac
    ring
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    have : deriv (fun z : ℂ => 1 - z) w = -1 := by
      rw [deriv_const_sub]
      simp
    rw [this]
    simp
  have hEfac := analyticAt_Efac h0
  have hEord : analyticOrderAt Efac w = 0 :=
    hEfac.analyticOrderAt_eq_zero.mpr (Efac_ne_zero h0 h1)
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ (fun z : ℂ => 1 - z)) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := by
        by_cases hζw : AnalyticAt ℂ riemannZeta w
        · exact analyticOrderAt_mul hEfac hζw
        · exfalso
          exact hζw (by
            rw [analyticAt_iff_eventually_differentiableAt]
            have hne1 : w ≠ 1 := by
              intro h
              rw [h] at h1
              simp at h1
            filter_upwards [isOpen_compl_singleton.mem_nhds
              (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
            exact differentiableAt_riemannZeta (by simpa using hz))
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]

/-! ### 4. The ZetaSeam reflection fields -/

/-- H-symm (set): ρ ↦ 1 − ρ̄ maps nontrivial zeros to nontrivial zeros. -/
theorem zeta_reflect_zero : ∀ ρ, IsNontrivialZero ρ → IsNontrivialZero (reflect ρ) := by
  rintro ρ ⟨hzero, h0, h1⟩
  have hρne : ∀ n : ℕ, ρ ≠ -n := by
    intro n h
    rw [h] at h0
    simp only [Complex.neg_re, Complex.natCast_re] at h0
    exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
  have hρne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [this] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  constructor
  · -- ζ(reflect ρ) = 0
    rw [hrefl_eq, riemannZeta_conj h1subne, riemannZeta_one_sub hρne hρne1, hzero]
    simp
  constructor
  · -- 0 < re
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · -- re < 1
    unfold reflect
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith

/-- H-symm (multiplicity): m_{1−ρ̄} = m_ρ. -/
theorem zeta_mult_reflect : ∀ ρ, IsNontrivialZero ρ → zeroMult (reflect ρ) = zeroMult ρ := by
  rintro ρ ⟨_, h0, h1⟩
  have h1subne : (1 : ℂ) - ρ ≠ 1 := by
    intro h
    have hρ0 : ρ = 0 := by
      have := congrArg (fun z => (1 : ℂ) - z) h
      simpa using this
    rw [hρ0] at h0
    simp at h0
  have hrefl_eq : reflect ρ = conj (1 - ρ) := by
    unfold reflect
    rw [map_sub, map_one]
  unfold zeroMult
  rw [hrefl_eq, analyticOrderAt_zeta_conj h1subne, analyticOrderAt_zeta_one_sub h0 h1]

end Zeta23

end ZetaCertificateFile6

/- Source module Zeta23.Statement.SeamClosed. -/
section ZetaCertificateFile7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Statement/SeamClosed.lean — the ζ-seam is closed.
All four fields of Zeta23.ZetaSeam are theorems of Mathlib:
  one_le_mult, finite_window  — Zeta23/Statement/Seam.lean ;
  reflect_zero, mult_reflect  — Zeta23/ZetaReflect.lean (Schwarz reflection
                                 riemannZeta_conj + functional equation at the analyticOrderAt level).
Hence the abstract ZeroConfig of ζ's nontrivial zeros and [eq:trivialchain] are hypothesis-free.
-/




namespace Zeta23

/-- The ζ-seam, fully discharged: no hypotheses. -/
theorem zetaSeam : ZetaSeam := ZetaSeam.of_reflect zeta_reflect_zero zeta_mult_reflect

/-- The nontrivial zeros of ζ with multiplicities, as an abstract Zeta23.ZeroConfig — hypothesis-free.
carrier = {ρ | IsNontrivialZero ρ}, mult = zeroMult (both rfl). -/
def zetaZeroConfig : ZeroConfig := zetaZeros zetaSeam

@[simp] lemma zetaZeroConfig_carrier : zetaZeroConfig.carrier = {ρ | IsNontrivialZero ρ} := rfl
@[simp] lemma zetaZeroConfig_mult : zetaZeroConfig.mult = zeroMult := rfl

@[simp] lemma zetaZeroConfig_N (T₁ T₂ : ℝ) : zetaZeroConfig.N T₁ T₂ = Ncount T₁ T₂ :=
  zetaZeros_N _ _ _
@[simp] lemma zetaZeroConfig_N0star (T₁ T₂ : ℝ) : zetaZeroConfig.N0star T₁ T₂ = N0star T₁ T₂ :=
  zetaZeros_N0star _ _ _
@[simp] lemma zetaZeroConfig_N0s (T₁ T₂ : ℝ) : zetaZeroConfig.N0s T₁ T₂ = N0simple T₁ T₂ :=
  zetaZeros_N0s _ _ _
@[simp] lemma zetaZeroConfig_Nd (T₁ T₂ : ℝ) : zetaZeroConfig.Nd T₁ T₂ = Ndist T₁ T₂ :=
  zetaZeros_Nd _ _ _

/-- [eq:trivialchain] for ζ, hypothesis-free: N₀ˢ ≤ N₀* ≤ N₀ ≤ N and N₀ˢ ≤ Nˢ ≤ N_d ≤ N. -/
theorem trivial_chain₀ (T₁ T₂ : ℝ) :
    N0simple T₁ T₂ ≤ N0star T₁ T₂ ∧ N0star T₁ T₂ ≤ N0 T₁ T₂ ∧ N0 T₁ T₂ ≤ Ncount T₁ T₂ ∧
    N0simple T₁ T₂ ≤ Nsimple T₁ T₂ ∧ Nsimple T₁ T₂ ≤ Ndist T₁ T₂ ∧ Ndist T₁ T₂ ≤ Ncount T₁ T₂ :=
  trivial_chain zetaSeam T₁ T₂

/-- Finiteness of every ordinate window of nontrivial zeros, hypothesis-free. -/
theorem zerosIn_finite (T₁ T₂ : ℝ) : (zerosIn T₁ T₂).Finite := by
  simpa [zetaZeros_window] using (zetaZeros zetaSeam).window_finite T₁ T₂

end Zeta23

end ZetaCertificateFile7

/- Source module RHHeight.Skeleton. -/
section ZetaCertificateFile8

/-!
# The proof skeleton of hunt #137 (`rh_height_lean`)

The target `RHHeight50` (`RHHeight/Statement.lean`) reduced, in Lean, to four named pieces
and the ten located zeros of hunt #133. Each piece is a `Prop` here; nothing in this file
assumes one is true. `rhHeight50_of_pieces` proves the target from the five hypotheses with
no proof placeholders, so the work left is exactly to prove

* `GammaIncrement` (key `gamma_increment`): an enclosure of `∫_3^52 μ = (θ(52) - θ(3))/π`;
* `HorizontalLegs` (key `horizontal_legs`): `Re ζ > 0` on the two horizontal legs
  `[1/2, 2] + 3i` and `[1/2, 2] + 52i`, and the arguments of `ζ` at their left ends;
* `ExactArgument` (key `exact_argument`): under that positivity the folded argument
  principle of `zeta23` collapses to `N(T₁, T₂) = ∫ μ + (arg ζ(1/2 + iT₂) - arg ζ(1/2 + iT₁))/π`,
  exactly;
* `LowHeight` (key `low_height`): no zero with `0 < Im ρ ≤ 3`;

and to plug in `HardyTenZeros.ten_zeros_on_line_below_fifty`, whose type is
`TenZerosOnLine` below; `RHHeight/Assembly.lean` does that, so that the target there is
conditional on the four pieces alone.

The design, the numbers behind the constants `3`, `52`, `92/10`, `109/10`, `1/5`, `1/3`,
and the route to each piece are in `hunts/rh_height_lean/PLAN.md`. The constants were chosen
from floating-point measurements (mpmath), which prove nothing; the reduction below does not
depend on how they were found, only on the four `Prop`s holding as stated.

What is proved here (no proof placeholders; each theorem is an implication from its stated hypotheses):

* `count_eq_ten_of`: the integer step, from the identity of `ExactArgument` and the two
  enclosures to `Ncount 3 52 = 10`;
* `on_line_and_simple_of_count`: if the window `(T₁, T₂]` carries `n` distinct zeros on the
  line and `Ncount T₁ T₂ ≤ n`, every zero in the window is one of them and is simple;
* `rhUpToHeight52_of_pieces`, `rhHeight50_of_pieces`: the assembly.
-/

open Complex Set

namespace RHHeight

open Zeta23

/-! ## The input from hunt #133 -/

/-- The statement of `HardyTenZeros.ten_zeros_on_line_below_fifty` (hunt #133, kernel-checked
there): ten distinct zeros `1/2 + i t_k` with `0 < t_0 < ⋯ < t_9 < 50`. -/
def TenZerosOnLine : Prop :=
  ∃ ts : Fin 10 → ℝ, StrictMono ts ∧
    ∀ k, 0 < ts k ∧ ts k < 50 ∧ riemannZeta (1 / 2 + ts k * I) = 0

/-! ## The four missing pieces -/

/-- **`gamma_increment`.** The Gamma side of the folded count at the planned heights
`T₁ = 3`, `T₂ = 52`: `∫_3^52 μ`, which equals `(θ(52) - θ(3))/π` with `θ` the
Riemann-Siegel theta function. Measured value `10.04261`; the planned proof (vendored
`digamma_stirling` with the exact `log |w|` and `1/(2w)` terms) gives `[9.427, 10.626]`,
inside the stated `[9.2, 10.9]` with room for cruder elementary bounds. -/
def GammaIncrement : Prop :=
  (92 / 10 : ℝ) ≤ ∫ t in (3 : ℝ)..52, mu t ∧ ∫ t in (3 : ℝ)..52, mu t ≤ 109 / 10

/-- **`horizontal_legs`.** `ζ` has positive real part on both horizontal legs of the half
contour, and its arguments at the two left ends lie in short intervals. Measured:
`min Re ζ` is `0.53` on the bottom leg and `1.0` on the top leg;
`arg ζ(1/2 + 3i) = -0.14703`, `arg ζ(1/2 + 52i) = -0.28090`. -/
def HorizontalLegs : Prop :=
  (∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + 3 * I)).re) ∧
  (∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + 52 * I)).re) ∧
  -(1 / 5 : ℝ) ≤ (riemannZeta (1 / 2 + 3 * I)).arg ∧ (riemannZeta (1 / 2 + 3 * I)).arg ≤ 0 ∧
  -(1 / 3 : ℝ) ≤ (riemannZeta (1 / 2 + 52 * I)).arg ∧ (riemannZeta (1 / 2 + 52 * I)).arg ≤ 0

/-- **`exact_argument`.** When `Re ζ > 0` on both horizontal legs (it is automatic on the
vertical leg `σ = 2`, vendored `re_riemannZeta_two_pos`), `log ζ` is a primitive of `ζ'/ζ`
along the whole half contour, the zeta half of `halfContour` telescopes to
`log ζ(1/2 + iT₂) - log ζ(1/2 + iT₁)`, and the folded argument principle
(`N_eq_halfContour_completedZeta`, `halfContour_completedZeta_split`, `gamma_side`) becomes
an exact identity. Positivity on a leg also makes its height a good height (by the
reflection `ρ ↦ 1 - conj ρ` for `Re ρ < 1/2`), so no `GoodHeight` hypothesis appears. -/
def ExactArgument : Prop :=
  ∀ T₁ T₂ : ℝ, 1 ≤ T₁ → T₁ < T₂ →
    (∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₁ * I)).re) →
    (∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₂ * I)).re) →
    (Ncount T₁ T₂ : ℝ) = (∫ t in T₁..T₂, mu t) +
      ((riemannZeta (1 / 2 + T₂ * I)).arg - (riemannZeta (1 / 2 + T₁ * I)).arg) / Real.pi

/-- **`low_height`.** No zero of `ζ` in the strip with `0 < Im ρ ≤ 3`. Planned proof:
hunt #132's representation `zeta_em4` at `N = 1` gives
`ζ(s) = (s+2)(s+3)/(12(s-1)) - E(s)` with `‖E(s)‖ ≤ ‖s(s+1)(s+2)(s+3)‖ (1 + 1/(σ+3))/720`,
and the remainder is below the main term on `(0,1) × (0,3]` (measured ratio at most `0.713`). -/
def LowHeight : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 3 → False

/-! ## The integer step -/

/-- From the identity of `exact_argument` and the two enclosures, the count of zeros with
`3 < Im ρ ≤ 52` is exactly `10`: the stated enclosures put it in `(9.09, 11)`, which holds
one integer. -/
theorem count_eq_ten_of (hΓ : GammaIncrement) (hH : HorizontalLegs) (hE : ExactArgument) :
    Ncount 3 52 = 10 := by
  obtain ⟨hleg₁, hleg₂, ha₁lo, ha₁hi, ha₂lo, ha₂hi⟩ := hH
  have h3 : ((3 : ℝ) : ℂ) = 3 := by norm_num
  have h52 : ((52 : ℝ) : ℂ) = 52 := by norm_num
  have hid := hE 3 52 (by norm_num) (by norm_num)
    (fun σ hσ => by simpa only [h3] using hleg₁ σ hσ)
    (fun σ hσ => by simpa only [h52] using hleg₂ σ hσ)
  rw [h3, h52] at hid
  obtain ⟨hGlo, hGhi⟩ := hΓ
  set a₁ := (riemannZeta (1 / 2 + 3 * I)).arg
  set a₂ := (riemannZeta (1 / 2 + 52 * I)).arg
  set G := ∫ t in (3 : ℝ)..52, mu t
  set D := (a₂ - a₁) / Real.pi with hD
  have hπ := Real.pi_pos
  have hDhi : D < 1 / 10 := by
    rw [hD, div_lt_iff₀ hπ]
    linarith [Real.pi_gt_three]
  have hDlo : -(11 / 100 : ℝ) < D := by
    rw [hD, lt_div_iff₀ hπ]
    linarith [Real.pi_gt_d2]
  have hlt : (Ncount 3 52 : ℝ) < 11 := by rw [hid]; linarith
  have hgt : (9 : ℝ) < Ncount 3 52 := by rw [hid]; linarith
  have h1 : Ncount 3 52 < 11 := by exact_mod_cast hlt
  have h2 : 9 < Ncount 3 52 := by exact_mod_cast hgt
  omega

/-! ## From a count to "on the line and simple" -/

/-- **The counting step.** If `S` is a set of `n` zeros in the window `(T₁, T₂]` and the
multiplicity-weighted count `Ncount T₁ T₂` is at most `n`, then every zero in the window
lies in `S` and is simple. Uses only `zeta23`'s seam facts: the window is finite
(`zerosIn_finite`) and every nontrivial zero has multiplicity at least one
(`zetaSeam.one_le_mult`). -/
theorem mem_and_simple_of_Ncount_le {T₁ T₂ : ℝ} {n : ℕ} (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ zerosIn T₁ T₂) (hcard : S.card = n) (hN : Ncount T₁ T₂ ≤ n) :
    ∀ ρ ∈ zerosIn T₁ T₂, ρ ∈ S ∧ zeroMult ρ = 1 := by
  classical
  have hfin := zerosIn_finite T₁ T₂
  set F := hfin.toFinset with hF
  have hSF : S ⊆ F := fun ρ hρ => hfin.mem_toFinset.mpr (hS ρ hρ)
  have hsum : Ncount T₁ T₂ = ∑ ρ ∈ F, zeroMult ρ := by
    unfold Ncount
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have hone : ∀ ρ ∈ F, 1 ≤ zeroMult ρ := fun ρ hρ =>
    zetaSeam.one_le_mult ρ (hfin.mem_toFinset.mp hρ).1
  have hsplit := Finset.sum_sdiff (f := zeroMult) hSF
  have hS1 : S.card ≤ ∑ ρ ∈ S, zeroMult ρ := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun ρ hρ => hone ρ (hSF hρ)
  have hR1 : (F \ S).card ≤ ∑ ρ ∈ F \ S, zeroMult ρ := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun ρ hρ => hone ρ (Finset.sdiff_subset hρ)
  have hRe : F \ S = ∅ := by
    apply Finset.card_eq_zero.mp
    omega
  have hSeq : ∑ ρ ∈ S, zeroMult ρ = ∑ ρ ∈ S, 1 := by
    rw [← Finset.card_eq_sum_ones]
    omega
  have heach := (Finset.sum_eq_sum_iff_of_le
    (fun ρ hρ => hone ρ (hSF hρ) : ∀ ρ ∈ S, 1 ≤ zeroMult ρ)).mp hSeq.symm
  intro ρ hρ
  have hρF : ρ ∈ F := hfin.mem_toFinset.mpr hρ
  have hρS : ρ ∈ S := by
    by_contra hnot
    have : ρ ∈ F \ S := Finset.mem_sdiff.mpr ⟨hρF, hnot⟩
    rw [hRe] at this
    exact Finset.notMem_empty ρ this
  exact ⟨hρS, (heach ρ hρS).symm⟩

/-- **The counting step for zeros on the line.** `n` distinct ordinates `T₁ < t_k ≤ T₂` of
zeros `1/2 + i t_k`, and `Ncount T₁ T₂ ≤ n`: every zero in the window is on the line and
simple. -/
theorem on_line_and_simple_of_count {T₁ T₂ : ℝ} {n : ℕ} (ts : Fin n → ℝ)
    (hinj : Function.Injective ts)
    (hts : ∀ k, T₁ < ts k ∧ ts k ≤ T₂ ∧ riemannZeta (1 / 2 + ts k * I) = 0)
    (hN : Ncount T₁ T₂ ≤ n) :
    ∀ ρ ∈ zerosIn T₁ T₂, ρ.re = 1 / 2 ∧ analyticOrderAt riemannZeta ρ = 1 := by
  classical
  set f : Fin n → ℂ := fun k => 1 / 2 + ts k * I with hf
  have hfinj : Function.Injective f := by
    intro j k hjk
    apply hinj
    have := congrArg Complex.im hjk
    simpa [hf] using this
  set S := Finset.univ.image f
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hS : ∀ ρ ∈ S, ρ ∈ zerosIn T₁ T₂ := by
    intro ρ hρ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨h1, h2, h3⟩ := hts k
    refine ⟨⟨h3, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [hf]
    · norm_num [hf]
    · simpa [hf] using h1
    · simpa [hf] using h2
  intro ρ hρ
  obtain ⟨hρS, hmult⟩ := mem_and_simple_of_Ncount_le S hS hcard hN ρ hρ
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hρS
  refine ⟨by simp [hf], ?_⟩
  exact (toNat_analyticOrderAt_eq_one_iff _).mp hmult

/-! ## The assembly -/

/-- **RH with simplicity to height 52, and exactly ten zeros there, from the four pieces and
hunt #133's ten zeros.** -/
theorem rhUpToHeight52_of_pieces (hΓ : GammaIncrement) (hH : HorizontalLegs)
    (hE : ExactArgument) (hL : LowHeight) (h10 : TenZerosOnLine) :
    RHUpToHeight 52 := by
  obtain ⟨ts, hmono, hts⟩ := h10
  have hN : Ncount 3 52 ≤ 10 := (count_eq_ten_of hΓ hH hE).le
  have hts' : ∀ k, (3 : ℝ) < ts k ∧ ts k ≤ 52 ∧ riemannZeta (1 / 2 + ts k * I) = 0 := by
    intro k
    obtain ⟨h0, h50, hz⟩ := hts k
    refine ⟨?_, by linarith, hz⟩
    by_contra hle
    exact hL (1 / 2 + ts k * I) hz (by norm_num) (by norm_num) (by simpa using h0)
      (by simpa using not_lt.mp hle)
  have hwin := on_line_and_simple_of_count ts hmono.injective hts' hN
  intro ρ h0 h1 h2 h3 h4
  by_cases hlow : ρ.im ≤ 3
  · exact (hL ρ h0 h1 h2 h3 hlow).elim
  · exact hwin ρ ⟨⟨h0, h1, h2⟩, not_le.mp hlow, h4⟩

/-- **The target of hunt #137 at `T = 50`, from the four pieces and hunt #133.** -/
theorem rhHeight50_of_pieces (hΓ : GammaIncrement) (hH : HorizontalLegs)
    (hE : ExactArgument) (hL : LowHeight) (h10 : TenZerosOnLine) :
    RHHeight50 :=
  RHUpToHeight.mono (by norm_num) (rhUpToHeight52_of_pieces hΓ hH hE hL h10)

/-- **Exactly ten zeros with `0 < Im ρ ≤ 50`**, from the same hypotheses: the window holds
the ten zeros of hunt #133 and nothing else. -/
theorem zeroCount50_of_pieces (hΓ : GammaIncrement) (hH : HorizontalLegs)
    (hE : ExactArgument) (hL : LowHeight) (h10 : TenZerosOnLine) :
    ZeroCountUpTo 50 10 := by
  classical
  obtain ⟨ts, hmono, hts⟩ := h10
  have hN : Ncount 3 52 ≤ 10 := (count_eq_ten_of hΓ hH hE).le
  have hgt3 : ∀ k, (3 : ℝ) < ts k := by
    intro k
    obtain ⟨h0, -, hz⟩ := hts k
    by_contra hle
    exact hL (1 / 2 + ts k * I) hz (by norm_num) (by norm_num) (by simpa using h0)
      (by simpa using not_lt.mp hle)
  set f : Fin 10 → ℂ := fun k => 1 / 2 + ts k * I with hf
  have hfinj : Function.Injective f := by
    intro j k hjk
    apply hmono.injective
    have := congrArg Complex.im hjk
    simpa [hf] using this
  set S := Finset.univ.image f
  have hcard : S.card = 10 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hS : ∀ ρ ∈ S, ρ ∈ zerosIn 3 52 := by
    intro ρ hρ
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨h0, h50, hz⟩ := hts k
    have h3 := hgt3 k
    refine ⟨⟨hz, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [hf]
    · norm_num [hf]
    · simpa [hf] using h3
    · simp only [hf, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      norm_num
      linarith
  have hmem := mem_and_simple_of_Ncount_le S hS hcard hN
  have hset : stripZerosUpTo 50 = (S : Set ℂ) := by
    ext ρ
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      by_cases hlow : ρ.im ≤ 3
      · exact (hL ρ h0 h1 h2 h3 hlow).elim
      · exact (hmem ρ ⟨⟨h0, h1, h2⟩, not_le.mp hlow, by linarith⟩).1
    · intro hρ
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hρ)
      obtain ⟨h0, h50, hz⟩ := hts k
      refine ⟨hz, ?_, ?_, ?_, ?_⟩
      · norm_num [hf]
      · norm_num [hf]
      · simpa [hf] using h0
      · simp only [hf, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        norm_num
        linarith
  unfold ZeroCountUpTo
  rw [hset, Set.ncard_coe_finset, hcard]

end RHHeight

end ZetaCertificateFile8

/- Source module Zeta23.GammaFacts. -/
section ZetaCertificateFile9

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts.lean — the even and smooth clauses of H-Γ [eq:mufacts].

Paper [eq:mufacts] asserts: "μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1,
μ(τ) = (1/2π)log(|τ|/2π) + O(τ⁻²), μ′(τ) ≪ |τ|⁻¹ (|τ| ≥ 1)" plus [eq:muints].

This file proves the EVEN and SMOOTH clauses against Mathlib's
Complex.digamma (= logDeriv Gamma):
  • digamma_conj : Γ'/Γ commutes with conjugation (from Complex.Gamma_conj +
    deriv_conj_conj);
  • mu_even : μ(−τ) = μ(τ);
  • mu_smooth : ContDiff ℝ ∞ μ (Γ is holomorphic hence analytic on Re > 0,
    so digamma is analytic there; compose with the affine line τ ↦ 1/4 + iτ/2).

The remaining clauses (monotonicity in |τ|, μ(0) > −1, the Stirling asymptotic
with O(τ⁻²), the derivative bound, and [eq:muints]) are the fields of
Zeta23.GammaFacts in Hypotheses.lean; they are proved in the files under
Zeta23/GammaFacts/ and assembled in Zeta23/GammaFacts/Complete.lean (`gammaFacts`).
The route: the digamma partial-fraction series
  digamma z = −γ_E + Σ_{n≥0} (1/(n+1) − 1/(n+z))  on ℂ ∖ (−ℕ)
(Zeta23/GammaFacts/Series.lean), from which monotonicity and μ ≥ μ(0) are termwise
monotonicity of (n+σ)/((n+σ)²+t²) in t², μ(0) > −1 is a finite partial-sum bound,
and the derivative bound is termwise differentiation; the Stirling clause uses a
vertical-line Stirling estimate (Zeta23/GammaFacts/StirlingVert.lean,
Zeta23/Analytic/Stirling.lean), and the integrals [eq:muints] follow by integrating
the asymptotic (Zeta23/GammaFacts/IntMu.lean).
-/





namespace Zeta23

open Complex

open scoped ContDiff

/-- Γ'/Γ commutes with complex conjugation (from Γ(z̄) = Γ(z)̄). -/
theorem digamma_conj (z : ℂ) :
    Complex.digamma ((starRingEnd ℂ) z) = (starRingEnd ℂ) (Complex.digamma z) := by
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w
    simp only [Function.comp_apply]
    rw [Complex.Gamma_conj]
    exact Complex.conj_conj _
  have hd : deriv Complex.Gamma ((starRingEnd ℂ) z)
      = (starRingEnd ℂ) (deriv Complex.Gamma z) := by
    conv_lhs => rw [← hG, deriv_conj_conj]
    simp only [Function.comp_apply, Complex.conj_conj]
  simp only [Complex.digamma_def, logDeriv_apply]
  rw [hd, Complex.Gamma_conj, ← map_div₀]

/-- [eq:mufacts], "μ is even": μ(−τ) = μ(τ). -/
theorem mu_even (τ : ℝ) : mu (-τ) = mu τ := by
  unfold mu
  have harg : (1 / 4 + Complex.I * ((-τ : ℝ) : ℂ) / 2 : ℂ)
      = (starRingEnd ℂ) (1 / 4 + Complex.I * (τ : ℂ) / 2) := by
    apply Complex.ext <;> simp [map_ofNat]
  rw [show ((-τ : ℝ) : ℂ) = -(τ : ℂ) by push_cast; ring] at harg ⊢
  rw [harg, digamma_conj]
  simp

/-- The open right half-plane where Γ is holomorphic and nonvanishing. -/
private lemma gamma_ne_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -m := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt.mpr (neg_nonpos.mpr (Nat.cast_nonneg m))) hz

private lemma analyticAt_digamma {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.digamma z := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamD : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := fun w hw =>
    (Complex.differentiableAt_Gamma w (gamma_ne_neg_nat hw)).differentiableWithinAt
  have hGamA := hGamD.analyticOnNhd hU
  have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := (hGamA z hz).deriv
  have h2 : AnalyticAt ℂ Complex.Gamma z := hGamA z hz
  have h3 : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (gamma_ne_neg_nat hz)
  have h4 := h1.div h2 h3
  exact h4.congr (by
    filter_upwards with w
    rw [Complex.digamma_def, logDeriv_apply]
    rfl)

-- The set_option below is Mathlib's own workaround for instance-path defeq on
-- IsScalarTower ℝ ℂ ℂ (cf. Analysis/CStarAlgebra/ContinuousFunctionalCalculus/
-- RealImaginaryPart.lean, "fails to find IsScalarTower ℝ ℂ A").
set_option backward.isDefEq.respectTransparency false in
/-- [eq:mufacts], "μ is smooth": μ ∈ C^∞(ℝ). -/
theorem mu_smooth : ContDiff ℝ ∞ mu := by
  have hc : ContDiff ℝ ∞ (fun τ : ℝ => (1 / 4 + Complex.I * (τ : ℂ) / 2 : ℂ)) := by
    have h1 : ContDiff ℝ ∞ (fun τ : ℝ => (τ : ℂ)) := Complex.ofRealCLM.contDiff
    have h2 : ContDiff ℝ ∞ (fun τ : ℝ => Complex.I * (τ : ℂ)) := contDiff_const.mul h1
    have h3 : ContDiff ℝ ∞ (fun τ : ℝ => Complex.I * (τ : ℂ) / 2) := by
      simpa [div_eq_mul_inv] using h2.mul contDiff_const
    exact contDiff_const.add h3
  refine contDiff_iff_contDiffAt.mpr fun τ => ?_
  have hz : (0 : ℝ) < (1 / 4 + Complex.I * (τ : ℂ) / 2 : ℂ).re := by
    simp
  have h4' : AnalyticAt ℝ Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2) :=
    AnalyticAt.restrictScalars (analyticAt_digamma hz)
  have h4 : ContDiffAt ℝ ∞ Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2) :=
    h4'.contDiffAt
  have h5 : ContDiffAt ℝ ∞
      (fun τ : ℝ => Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2)) τ :=
    h4.comp τ hc.contDiffAt
  have h6 : ContDiffAt ℝ ∞
      (fun τ : ℝ => (Complex.digamma (1 / 4 + Complex.I * (τ : ℂ) / 2)).re) τ :=
    (Complex.reCLM.contDiff.contDiffAt).comp τ h5
  have h7 : ContDiffAt ℝ ∞ mu τ := by
    have := (contDiffAt_const (c := (1 / (2 * Real.pi) : ℝ))).mul h6
    exact (this.sub contDiffAt_const)
  exact h7

end Zeta23

end ZetaCertificateFile9

/- Source module Zeta23.GammaFacts.Series. -/
section ZetaCertificateFile10

set_option maxHeartbeats 3200000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/









namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology

/-- Offset Weierstrass factor: `1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}`. -/
def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm
  ring

lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The quadratic tail bound for the Weierstrass factor. -/
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by
    rw [hwnorm, div_le_one hn1]
    exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    have hx : ‖(-w : ℂ)‖ ≤ 1 := by rwa [norm_neg]
    have h2 := norm_exp_sub_one_sub_id_le hx
    rw [norm_neg] at h2
    calc ‖Complex.exp (-w) - 1 + w‖ = ‖Complex.exp (-w) - 1 - (-w)‖ := by ring_nf
      _ ≤ ‖w‖ ^ 2 := h2
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2
      + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm
    ring
  have hnw2 : ‖(w : ℂ) ^ 2‖ = ‖w‖ ^ 2 := norm_pow _ _
  calc ‖wTerm n z‖
      ≤ ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ + ‖w * (Complex.exp (-w) - 1 + w)‖ := by
        rw [hident]
        exact norm_add_le _ _
    _ ≤ (‖w‖ ^ 2 + ‖w‖ ^ 2) + ‖w‖ * ‖w‖ ^ 2 := by
        have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
          calc ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖
              ≤ ‖Complex.exp (-w) - 1 + w‖ + ‖(w : ℂ) ^ 2‖ := norm_sub_le _ _
            _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
                rw [hnw2]
                exact add_le_add hr le_rfl

        have h2 : ‖w * (Complex.exp (-w) - 1 + w)‖ ≤ ‖w‖ * ‖w‖ ^ 2 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
        linarith
    _ ≤ 3 * ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, hwn, sq_nonneg ‖w‖]
    _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hwnorm]

lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      have := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at this
    have := (summable_nat_add_iff 1).mpr h2
    simpa [add_comm] using this
  have h3 : (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2)
      = fun n : ℕ => (3 * R ^ 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
    funext n
    rw [div_pow]
    ring
  rw [h3]
  exact h1.mul_left _

lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine norm_wTerm_le ?_
  calc ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (n : ℝ) := by exact_mod_cast hn
    _ ≤ (n : ℝ) + 1 := by linarith

lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

/-! ### The finite identity and the Weierstrass product -/

lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_div]

/-- The finite identity: (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1 + wTerm n z). -/
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- the product of the Weierstrass factors
  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    calc ∏ n ∈ Finset.range N, (1 + wTerm n z)
        = ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
            * Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_congr rfl fun n _ => one_add_wTerm n z
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * ∏ n ∈ Finset.range N, Complex.exp (-(z / ((n : ℂ) + 1))) :=
          Finset.prod_mul_distrib
      _ = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
            * Complex.exp (∑ n ∈ Finset.range N, -(z / ((n : ℂ) + 1))) := by
          rw [Complex.exp_sum]
      _ = _ := by rw [← Finset.sum_neg_distrib]
  -- numeric ingredients
  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz]
    congr 2
    rw [show ((N : ℂ)) = (((N : ℝ) : ℝ) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_log hNR.le).symm
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ']
    rw [Nat.cast_zero, add_zero, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    ring
  have hfactprod : ((N.factorial : ℕ) : ℂ) = ∏ n ∈ Finset.range N, ((n : ℂ) + 1) := by
    rw [show N.factorial = ∏ n ∈ Finset.range N, (n + 1) from
      (Finset.prod_range_add_one_eq_factorial N).symm]
    push_cast
    rfl
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    have h1 : ∀ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
        = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) := by
      intro n _
      have hne : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, hfactprod]
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    push_cast
    rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  -- assemble
  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast]
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set A : ℂ := ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) with hA
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z)
    with hE1
  set E2 : ℂ := Complex.exp (((Real.log N : ℝ) : ℂ) * z) with hE2
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : E2 ≠ 0 := Complex.exp_ne_zero _
  have hexpneg : Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)))
      = E1⁻¹ := by
    rw [hE1, ← Complex.exp_neg]
    congr 1
    ring
  rw [hexpneg]
  field_simp

/-- **The Weierstrass product for 1/Γ** on the integer complement:
Γ(z)⁻¹ = z·e^{γz}·∏'ₙ (1 + z/(n+1))e^{−z/(n+1)}. -/
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hzero)
  have hhar : Tendsto (fun N : ℕ =>
      ((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonic_cast_eq]
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) := by
    have h2 : Tendsto (fun N : ℕ =>
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ)))
        atTop (𝓝 ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hhar
    exact (Complex.continuous_exp.tendsto _).comp (h2.mul_const z)
  have hP : Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (∏' n : ℕ, (1 + wTerm n z))) :=
    (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat
  have hRHS : Tendsto (fun N : ℕ => z * Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z)) atTop
      (𝓝 (z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
        * ∏' n : ℕ, (1 + wTerm n z))) :=
    (tendsto_const_nhds.mul hexp).mul hP
  have heq : ∀ᶠ N in atTop, (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp
        ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z)
      * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact inv_gammaSeq_eq hz hN
  exact tendsto_nhds_unique (hL.congr' heq) hRHS

/-- The logarithmic derivative of a single Weierstrass factor. -/
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
    have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
    push_cast at this ⊢
    convert this using 2
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
    rw [add_assoc]
    exact hzn
  have hfun : (fun s => 1 + wTerm n s)
      = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) := by
    funext s
    exact one_add_wTerm n s
  rw [hfun]
  have h1z : (1 + z / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    have h3 := ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
    simpa [one_div] using h3
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    have hlin : HasDerivAt (fun s : ℂ => -(s / ((n : ℂ) + 1))) (-(1 / ((n : ℂ) + 1))) z := by
      exact ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg
    have h5 := hlin.cexp
    simpa [mul_comm] using h5
  have hprod : HasDerivAt
      (fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))))
      (1 / ((n : ℂ) + 1) * Complex.exp (-(z / ((n : ℂ) + 1)))
        + (1 + z / ((n : ℂ) + 1)) * (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1))))) z :=
    hd1.mul hd2
  unfold logDeriv
  rw [Pi.div_apply, hprod.deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := by
    intro h
    apply hzn'
    linear_combination h
  field_simp [h3]
  have h4 : ((1 : ℂ) + (n : ℂ) + z) * ((1 + (n : ℂ) + z)⁻¹) = 1 := mul_inv_cancel₀ h3
  linear_combination (-z) * h4

/-- Summability of the digamma partial-fraction series. -/
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm ?_
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
        have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
          funext n
          rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rwa [heq] at h3
      have h4 := (summable_nat_add_iff 1).mpr h2
      simpa [add_comm] using h4
    exact h1.mul_left _
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    have hzn' : z + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hzn
    have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)
        = z / (((n : ℂ) + 1) * (z + n + 1)) := by
      field_simp
      ring
    have h2n : 2 * ‖z‖ ≤ (n : ℝ) := by
      calc 2 * ‖z‖ ≤ (⌈2 * ‖z‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
      have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + (n : ℂ) + 1‖ := by
        have h2 := norm_sub_le (z + (n : ℂ) + 1) z
        have h3 : (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) := by ring
        rw [h3] at h2
        linarith
      rw [norm_natCast_add_one] at h1
      linarith [norm_nonneg z]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul,
      norm_natCast_add_one]
    calc ‖z‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ) + 1‖)
        ≤ ‖z‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
          gcongr
      _ = 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
          field_simp

/-- **The digamma partial-fraction series, HasSum form**:
Σₙ (1/(n+1) − 1/(z+n+1)) converges to ψ(z) + γ + 1/z on the integer complement. -/
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := by
    rw [hU, Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add hUopen
      (summable_wBound (‖z‖ + 1)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
      have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by
        rw [hU, Metric.mem_ball, dist_zero_right] at hx
        linarith
      have hn1 : ‖z‖ + 1 ≤ (n : ℝ) + 1 := by
        calc ‖z‖ + 1 ≤ (⌈‖z‖ + 1⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
          _ ≤ (n : ℝ) + 1 := by linarith
      calc ‖wTerm n x‖ ≤ 3 * (‖x‖ / ((n : ℝ) + 1)) ^ 2 :=
            norm_wTerm_le (le_trans hx1 hn1)
        _ ≤ 3 * ((‖z‖ + 1) / ((n : ℝ) + 1)) ^ 2 := by
            gcongr
    · intro n
      have hc : Continuous (wTerm n) := by
        unfold wTerm
        fun_prop
      exact hc.continuousOn
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := by
    intro n
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hzn : z + ((n : ℂ) + 1) ≠ 0 := by
      have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
      push_cast at this ⊢
      convert this using 2
    simp only [one_add_wTerm]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro h
    apply hzn
    have h2 := congrArg (fun t => t * ((n : ℂ) + 1)) h
    simp only [add_mul, one_mul, zero_mul] at h2
    rw [div_mul_cancel₀ _ hn1] at h2
    rw [← h2]
    ring
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := by
    intro h
    have h2 := inv_gamma_eq_prod hz
    rw [← hγc, h, mul_zero] at h2
    exact inv_ne_zero hΓne h2
  have hsummable : Summable fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z := by
    have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
        = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [hcongr]
    exact (summable_digamma_series hz).neg
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    refine logDeriv_tprod_eq_tsum hUopen hzU hfne ?_ hsummable htend hPne
    intro n
    have hd : Differentiable ℂ fun s : ℂ => 1 + wTerm n s := by
      unfold wTerm
      fun_prop
    exact hd.differentiableOn
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by
    fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z := by
    have hev : (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s)))
        =ᶠ[nhds z] (fun s => ∏' n : ℕ, (1 + wTerm n s)) := by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      have h2 := inv_gamma_eq_prod hs
      rw [← hγc] at h2
      have hsne : s * Complex.exp (γc * s) ≠ 0 :=
        mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _)
      rw [h2]
      exact mul_div_cancel_left₀ _ hsne
    have hd : DifferentiableAt ℂ
        (fun s : ℂ => (Complex.Gamma s)⁻¹ / (s * Complex.exp (γc * s))) z := by
      refine DifferentiableAt.div ?_ (hgdiff z) hgne
      exact Complex.differentiable_one_div_Gamma z
    exact hd.congr_of_eventuallyEq hev.symm
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    have h1 : logDeriv ((·⁻¹) ∘ Complex.Gamma) z
        = logDeriv (·⁻¹) (Complex.Gamma z) * deriv Complex.Gamma z := by
      refine logDeriv_comp ?_ (Complex.differentiableAt_Gamma z hzero)
      exact differentiableAt_inv hΓne
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl, h1, logDeriv_inv]
    rw [Complex.digamma_def, logDeriv_apply]
    field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs
    have h2 := inv_gamma_eq_prod hs
    rw [← hγc] at h2
    rw [h2]
  have hlogeq : logDeriv (fun s => (Complex.Gamma s)⁻¹) z
      = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z := by
    unfold logDeriv
    rw [Pi.div_apply, Pi.div_apply, hev2.deriv_eq, hev2.eq_of_nhds]
  have hmul : logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z
      = logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z
        + logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    logDeriv_mul z hgne hPne (hgdiff z) hPdiff
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have hder : HasDerivAt (fun s : ℂ => s * Complex.exp (γc * s))
        (1 * Complex.exp (γc * z) + z * (γc * Complex.exp (γc * z))) z := by
      have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
        have hlin : HasDerivAt (fun s : ℂ => γc * s) γc z := by
          simpa using (hasDerivAt_id z).const_mul γc
        have h5 := hlin.cexp
        simpa [mul_comm] using h5
      exact (hasDerivAt_id z).mul h1
    unfold logDeriv
    rw [Pi.div_apply, hder.deriv]
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hmain : -Complex.digamma z
      = (1 / z + γc) + ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z := by
    rw [← hldinv, hlogeq, hmul, hldg, hlogP]
  have htsum : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      = Complex.digamma z + γc + 1 / z := by
    have h1 : ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z
        = ∑' n : ℕ, -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
      congr 1
      funext n
      rw [logDeriv_one_add_wTerm hz n]
      ring
    rw [h1, tsum_neg] at hmain
    linear_combination hmain
  have h := (summable_digamma_series hz).hasSum
  rwa [htsum] at h

/-- **The digamma partial-fraction series** (paper [eq:mufacts]'s parenthetical, the
keystone for the remaining H-Γ fields):
ψ(z) = −γ − 1/z + Σ'ₙ (1/(n+1) − 1/(z+n+1)) for z off the integers. -/
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]
  ring

end DigammaSeries
end Zeta23

end ZetaCertificateFile10

/- Source module Zeta23.Analytic.Stirling. -/
section ZetaCertificateFile11

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Analytic/Stirling.lean — shared Stirling/digamma asymptotics.

This is the shared home for complex Stirling-type asymptotics of Γ, log Γ and ψ = Γ'/Γ.
Consumers:
  • Zeta23/GammaFacts/Mu.lean: ψ on the vertical line Re = 1/4, error O(1/τ²);
    the trigamma series for the μ′ bound;
  • the Riemann–von Mangoldt argument: Im log Γ(1/4 + iT/2) main term; |Γ| growth
    in strips;
  • the explicit-formula argument: digamma growth on vertical strips.
Builds on Zeta23.GammaFacts.Series: digamma_series, hasSum_digamma_series,
summable_digamma_series, inv_gamma_eq_prod (Weierstrass product for 1/Γ).
-/



namespace Zeta23
namespace Stirling

open Complex Filter Topology

/-- ψ is differentiable on the integer complement (Γ is analytic and nonvanishing there). -/
theorem differentiableAt_digamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    DifferentiableAt ℂ Complex.digamma z := by
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  have hΓan : AnalyticAt ℂ Complex.Gamma z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hopenZ.mem_nhds hz] with w hw
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    exact hw ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hψan : AnalyticAt ℂ Complex.digamma z := by
    have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := hΓan.deriv
    have h2 := h1.div hΓan hΓne
    exact h2.congr (by
      filter_upwards with w
      rw [Complex.digamma_def, logDeriv_apply]
      rfl)
  exact hψan.differentiableAt

/-- Trigamma termwise series (used in Zeta23/GammaFacts/Mu.lean, deriv_bound).
ψ′(z) = Σ_{n≥0} 1/(z+n)², differentiating the digamma series termwise.   -/
theorem hasSum_trigamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / (z + n) ^ 2) (deriv Complex.digamma z) := by
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hopenZ z hz
  have hr0 : 0 < ε / 2 := by positivity
  set U : Set ℂ := Metric.ball z (ε / 2) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self hr0
  have hUsub : U ⊆ Complex.integerComplement :=
    subset_trans (Metric.ball_subset_ball (by linarith)) hball
  have hδ : ∀ n : ℕ, ε / 2 < ‖z + ((n : ℂ) + 1)‖ := by
    intro n
    by_contra hle
    push Not at hle
    have hmem : (-(((n : ℂ)) + 1)) ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖-((n : ℂ) + 1) - z‖ = ‖z + ((n : ℂ) + 1)‖ := by
            rw [show -((n : ℂ) + 1) - z = -(z + ((n : ℂ) + 1)) by ring, norm_neg]
        _ ≤ ε / 2 := hle
        _ < ε := by linarith
    exact (hball hmem) ⟨-((n : ℤ) + 1), by push_cast; ring⟩
  set F : ℕ → ℂ → ℂ := fun n w => 1 / ((n : ℂ) + 1) - 1 / (w + n + 1) with hF
  set u : ℕ → ℝ := fun n =>
    (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2)) with hu
  have hnormn1 : ∀ n : ℕ, ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    intro n
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hterm_ne : ∀ (n : ℕ) (w : ℂ), w ∈ U → w + ((n : ℂ) + 1) ≠ 0 := by
    intro n w hw h0
    have hwz : ‖w - z‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hw
    have h1 : ‖z + ((n : ℂ) + 1)‖ = ‖z - w‖ := by
      rw [show z + ((n : ℂ) + 1) = (z - w) + (w + ((n : ℂ) + 1)) by ring, h0, add_zero]
    rw [norm_sub_rev] at h1
    have := hδ n
    linarith
  have hlow : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖z + ((n : ℂ) + 1)‖ - ε / 2 ≤ ‖w + ((n : ℂ) + 1)‖ := by
    intro n w hw
    have hwz : ‖z - w‖ < ε / 2 := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.mem_ball.mp hw
    have h1 : ‖z + ((n : ℂ) + 1)‖ ≤ ‖w + ((n : ℂ) + 1)‖ + ‖z - w‖ := by
      calc ‖z + ((n : ℂ) + 1)‖ = ‖(w + ((n : ℂ) + 1)) + (z - w)‖ := by ring_nf
        _ ≤ ‖w + ((n : ℂ) + 1)‖ + ‖z - w‖ := norm_add_le _ _
    linarith
  have hFle : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ u n := by
    intro n w hw
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hw0 := hterm_ne n w hw
    have hw0' : w + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hw0
    have hident : F n w = w / (((n : ℂ) + 1) * (w + ((n : ℂ) + 1))) := by
      rw [hF]
      simp only
      rw [show w + ((n : ℂ) + 1) = w + (n : ℂ) + 1 by ring]
      field_simp
      ring
    have hwb : ‖w‖ ≤ ‖z‖ + ε / 2 := by
      have hwz : ‖w - z‖ < ε / 2 := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hw
      calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ε / 2 := by linarith
    have hdl := hlow n w hw
    have hdpos : (0 : ℝ) < ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
      have := hδ n
      linarith
    rw [hident, norm_div, norm_mul, hnormn1 n, hu]
    simp only
    gcongr
  have husum : Summable u := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => 2 * (‖z‖ + ε / 2) * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
    · have h1 : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
        have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
          have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
          have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
            funext n
            rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rwa [heq] at h3
        have h4 := (summable_nat_add_iff 1).mpr h2
        simpa [add_comm] using h4
      exact h1.mul_left _
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop ⌈2 * (‖z‖ + ε / 2 + 1)⌉₊] with n hn
      have hn2 : 2 * (‖z‖ + ε / 2 + 1) ≤ (n : ℝ) := by
        calc 2 * (‖z‖ + ε / 2 + 1) ≤ (⌈2 * (‖z‖ + ε / 2 + 1)⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn
      have hzn : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
        have h1 : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖z + ((n : ℂ) + 1)‖ := by
          have h2 := norm_sub_le (z + ((n : ℂ) + 1)) z
          have h3 : (z + ((n : ℂ) + 1)) - z = ((n : ℂ) + 1) := by ring
          rw [h3] at h2
          linarith
        rw [hnormn1 n] at h1
        have hz0 := norm_nonneg z
        linarith
      have hdpos : (0 : ℝ) < ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
        have h0 : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
        linarith
      rw [hu, Real.norm_eq_abs]
      simp only
      rw [abs_of_nonneg (by positivity)]
      calc (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2))
          ≤ (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by
            gcongr
        _ = 2 * (‖z‖ + ε / 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by
            field_simp
  have hFdiff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
    intro n
    rw [hF]
    simp only
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.sub (differentiableAt_const _) ?_
    have hne : w + (n : ℂ) + 1 ≠ 0 := by
      rw [add_assoc]
      exact hterm_ne n w hw
    have h1 : DifferentiableAt ℂ (fun v : ℂ => v + (n : ℂ) + 1) w := by
      fun_prop
    exact (differentiableAt_const (1 : ℂ)).div h1 hne
  have hkey := hasSum_deriv_of_summable_norm husum hFdiff hUopen hFle hzU
  have hFalt : ∀ n : ℕ, F n = fun w => 1 / ((n : ℂ) + 1) - 1 / (w + ((n : ℂ) + 1)) := by
    intro n
    funext w
    rw [hF]
    simp only
    rw [add_assoc]
  have hderiv_term : ∀ n : ℕ, deriv (F n) z = 1 / (z + ((n : ℂ) + 1)) ^ 2 := by
    intro n
    rw [hFalt n]
    have hne : z + ((n : ℂ) + 1) ≠ 0 := hterm_ne n z hzU
    have h1 : HasDerivAt (fun w : ℂ => w + ((n : ℂ) + 1)) 1 z := (hasDerivAt_id z).add_const _
    have h2 := h1.inv hne
    have h3 : HasDerivAt (fun w : ℂ => (w + ((n : ℂ) + 1))⁻¹)
        (-1 / (z + ((n : ℂ) + 1)) ^ 2) z := h2
    have h5 := h3.const_sub (1 / ((n : ℂ) + 1))
    have h6 : (fun w : ℂ => 1 / ((n : ℂ) + 1) - (w + ((n : ℂ) + 1))⁻¹)
        = fun w : ℂ => 1 / ((n : ℂ) + 1) - 1 / (w + ((n : ℂ) + 1)) := by
      funext w
      simp [one_div]
    rw [← h6]
    have h7 : HasDerivAt (fun w : ℂ => 1 / ((n : ℂ) + 1) - (w + ((n : ℂ) + 1))⁻¹)
        (1 / (z + ((n : ℂ) + 1)) ^ 2) z := by
      have heq : 1 / (z + ((n : ℂ) + 1)) ^ 2 = -(-1 / (z + ((n : ℂ) + 1)) ^ 2) := by
        ring
      rw [heq]
      exact h5
    exact h7.deriv
  have hγc : ∀ w : ℂ, w ∈ U → (∑' n : ℕ, F n w)
      = Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w := by
    intro w hw
    exact (Zeta23.DigammaSeries.hasSum_digamma_series (hUsub hw)).tsum_eq
  have hsum_eq : (fun w : ℂ => ∑' n : ℕ, F n w)
      =ᶠ[nhds z] fun w => Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w := by
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    exact hγc w hw
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m h
    exact hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓan : AnalyticAt ℂ Complex.Gamma z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    exact (hUsub hw) ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hψan : AnalyticAt ℂ Complex.digamma z := by
    have h1 : AnalyticAt ℂ (deriv Complex.Gamma) z := hΓan.deriv
    have h2 := h1.div hΓan hΓne
    exact h2.congr (by
      filter_upwards with w
      rw [Complex.digamma_def, logDeriv_apply]
      rfl)
  have hψd : DifferentiableAt ℂ Complex.digamma z := hψan.differentiableAt
  have hinvd : HasDerivAt (fun w : ℂ => 1 / w) (-1 / z ^ 2) z := by
    have h1 := (hasDerivAt_id z).inv hz0
    have h2 : HasDerivAt (fun w : ℂ => w⁻¹) (-1 / z ^ 2) z := h1
    have h3 : (fun w : ℂ => 1 / w) = fun w : ℂ => w⁻¹ := by
      funext w
      rw [one_div]
    rw [h3]
    exact h2
  have hRHSd : HasDerivAt
      (fun w => Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w)
      (deriv Complex.digamma z + (-1 / z ^ 2)) z := by
    exact (hψd.hasDerivAt.add_const ((Real.eulerMascheroniConstant : ℝ) : ℂ)).add hinvd
  have hderiv_sum : deriv (fun w : ℂ => ∑' n : ℕ, F n w) z
      = deriv Complex.digamma z + (-1 / z ^ 2) := by
    rw [hsum_eq.deriv_eq]
    exact hRHSd.deriv
  rw [hderiv_sum] at hkey
  have hfun : (fun n : ℕ => deriv (F n) z)
      = fun n : ℕ => 1 / (z + ((n : ℂ) + 1)) ^ 2 := funext hderiv_term
  rw [hfun] at hkey
  -- reindex: HasSum (f ∘ (+1)) s ↔ HasSum f (s + Σ_{i<1} f i), f n := 1/(z+n)²
  have hshift : (fun n : ℕ => 1 / (z + ((n : ℂ) + 1)) ^ 2)
      = fun n : ℕ => (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) (n + 1) := by
    funext n
    simp only
    push_cast
    ring_nf
  rw [hshift] at hkey
  have h0 : (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) 0 = 1 / z ^ 2 := by
    simp
  have hfin := (hasSum_nat_add_iff (f := fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) 1).mp hkey
  have hval : deriv Complex.digamma z + -1 / z ^ 2
      + ∑ i ∈ Finset.range 1, (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) i
      = deriv Complex.digamma z := by
    rw [Finset.sum_range_one]
    have h00 : (1 : ℂ) / (z + ((0 : ℕ) : ℂ)) ^ 2 = 1 / z ^ 2 := by
      norm_num
    rw [h00]
    ring
  rwa [hval] at hfin

/- `digamma_growth_strip` (coarse digamma growth on the EF strip) is proved as
   Zeta23.WeilEF.digamma_growth_strip in Zeta23/WeilEF/VerticalLine.lean, which is what
   the consumers (Horizontal.lean, FullLine.lean) use. -/

end Stirling
end Zeta23

end ZetaCertificateFile11

/- Source module Zeta23.GammaFacts.Mu. -/
section ZetaCertificateFile12

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Mu.lean — the remaining H-Γ fields from the digamma series.  Canonical text: the paper [eq:mufacts]:
"μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1, μ(τ) = (1/2π)log(|τ|/2π)
+ O(τ⁻²), μ′(τ) ≪ |τ|⁻¹ (|τ| ≥ 1)" plus the [eq:muints] integrals.
The ψ-toolkit is developed at a parametrized abscissa
a ∈ (0,1) (covers ζ's a = 1/4 and, composed with the recurrence, Theorem E's
a = 1/4 + κ/2).  Foundation: Zeta23.DigammaSeries.
-/




namespace Zeta23
namespace MuFields

open Complex Filter Topology

variable {a : ℝ}

/-- Points a + it with a ∈ (0,1) avoid the integers. -/
lemma abscissa_mem (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ((a : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  simp at hre
  have h0 : (0 : ℤ) < k := by
    have h : (0 : ℝ) < (k : ℝ) := by rw [hre]; exact ha0
    exact_mod_cast h
  have h1 : k < 1 := by
    have h : (k : ℝ) < 1 := by rw [hre]; exact ha1
    exact_mod_cast h
  omega

/-- The real part of the n-th series term on the vertical line Re = a. -/
lemma re_term_eq (t : ℝ) (n : ℕ) :
    ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((a : ℂ) + Complex.I * t) + n + 1)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2) := by
  rw [Complex.sub_re]
  congr 1
  · rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) / ((((n : ℝ) + 1 : ℝ)) : ℂ) = ((((1 : ℝ) / ((n : ℝ) + 1)) : ℝ) : ℂ) by
        push_cast
        ring]
    exact Complex.ofReal_re _
  · rw [one_div, Complex.inv_re]
    have hre : (((a : ℂ) + Complex.I * t) + n + 1).re = (n : ℝ) + 1 + a := by
      simp
      ring
    have him : (((a : ℂ) + Complex.I * t) + n + 1).im = t := by simp
    rw [hre, Complex.normSq_apply, hre, him]
    ring

/-- Re(1/z) on the line. -/
lemma re_inv_eq (t : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + Complex.I * t)).re = a / (a ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re]
  have hre : ((a : ℂ) + Complex.I * t).re = a := by simp
  have him : ((a : ℂ) + Complex.I * t).im = t := by simp
  rw [hre, Complex.normSq_apply, hre, him]
  ring

/-- Summability of the real series. -/
lemma summable_re_terms (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    Summable (fun n : ℕ =>
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hs := Zeta23.DigammaSeries.summable_digamma_series (abscissa_mem ha0 ha1 t)
  have hmap := hs.map Complex.reCLM Complex.continuous_re
  refine hmap.congr fun n => ?_
  exact re_term_eq t n

/-- **The real digamma series on vertical lines** (the paper's display in [eq:mufacts]):
Re ψ(a+it) = −γ − a/(a²+t²) + Σₙ (1/(n+1) − (n+1+a)/((n+1+a)²+t²)). -/
theorem re_digamma_vertical (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * t)).re
      = -Real.eulerMascheroniConstant - a / (a ^ 2 + t ^ 2)
        + ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hmem := abscissa_mem ha0 ha1 t
  have h := Zeta23.DigammaSeries.digamma_series hmem
  have hre := congrArg Complex.re h
  rw [hre]
  rw [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  congr 1
  · congr 1
    exact re_inv_eq t
  · -- re of the tsum = tsum of re
    have hs := Zeta23.DigammaSeries.summable_digamma_series hmem
    have hmap := Complex.reCLM.map_tsum hs
    rw [show (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))).re
      = Complex.reCLM (∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1)
        - 1 / (((a : ℂ) + Complex.I * t) + n + 1))) from rfl, hmap]
    congr 1
    funext n
    exact re_term_eq t n

/-! ### Monotonicity on the vertical line, and the μ order facts -/

/-- Re ψ(a + it) is monotone in t on t ≥ 0. -/
theorem re_digamma_mono (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ) + Complex.I * t)).re)
      (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only
  rw [re_digamma_vertical ha0 ha1, re_digamma_vertical ha0 ha1]
  have ht1 : (0 : ℝ) ≤ t₁ := h₁
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith
  have hmono1 : a / (a ^ 2 + t₂ ^ 2) ≤ a / (a ^ 2 + t₁ ^ 2) :=
    div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  have hterm : ∀ n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2))
        ≤ 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2) := by
    intro n
    have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    have h2 : ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2)
        ≤ ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2) :=
      div_le_div_of_nonneg_left hna.le (by positivity) (by linarith)
    linarith
  have hsum := (summable_re_terms ha0 ha1 t₁).tsum_le_tsum hterm
    (summable_re_terms ha0 ha1 t₂)
  linarith

/-- Bridge to Zeta23.mu: μ(τ) in terms of the parametrized line at a = 1/4, t = τ/2. -/
lemma mu_eq (τ : ℝ) :
    Zeta23.mu τ = (1 / (2 * Real.pi))
        * (Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      - Real.log Real.pi / (2 * Real.pi) := by
  unfold Zeta23.mu
  congr 3
  push_cast
  ring

/-- [eq:mufacts] "increasing in |τ|": μ is monotone on τ ≥ 0. -/
theorem mu_monotoneOn : MonotoneOn Zeta23.mu (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  rw [mu_eq, mu_eq]
  have hmono := re_digamma_mono (a := 1 / 4) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₁] : (0 : ℝ) ≤ t₁ / 2))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₂] : (0 : ℝ) ≤ t₂ / 2))
    (by linarith)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2π : (0 : ℝ) ≤ 1 / (2 * Real.pi) := by positivity
  have := mul_le_mul_of_nonneg_left hmono h2π
  linarith

/-- [eq:mufacts] "μ ≥ μ(0)". -/
theorem mu_zero_le (τ : ℝ) : Zeta23.mu 0 ≤ Zeta23.mu τ := by
  have heven := Zeta23.mu_even
  rcases le_total 0 τ with h | h
  · exact mu_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · have h1 : Zeta23.mu τ = Zeta23.mu (-τ) := (heven τ).symm
    rw [h1]
    exact mu_monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- [eq:mufacts] "μ(0) > −1". -/
theorem neg_one_lt_mu_zero : (-1 : ℝ) < Zeta23.mu 0 := by
  rw [mu_eq]
  rw [show ((0 : ℝ) / 2 : ℝ) = (0 : ℝ) by norm_num]
  have hre := re_digamma_vertical (a := 1 / 4) (by norm_num) (by norm_num) 0
  rw [hre]
  have hS : (0 : ℝ) ≤ ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2)) := by
    refine tsum_nonneg fun n => ?_
    have hna : (0 : ℝ) < (n : ℝ) + 1 + 1 / 4 := by positivity
    have h1 : ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2)
        = 1 / ((n : ℝ) + 1 + 1 / 4) := by
      rw [show (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2) = ((n : ℝ) + 1 + 1 / 4) ^ 2 by ring]
      rw [sq]
      rw [div_mul_eq_div_div]
      rw [div_self hna.ne']
    rw [h1]
    have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h3 : 1 / ((n : ℝ) + 1 + 1 / 4) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le h2 (by linarith)
    linarith
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ3 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  have hlogπ : Real.log Real.pi < 1.4 := by
    have h1 : Real.log Real.pi < Real.log 4 := Real.log_lt_log Real.pi_pos hπ4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h3 := Real.log_two_lt_d9
    nlinarith
  have hquarter : (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 4 := by norm_num
  rw [hquarter]
  set S : ℝ := ∑' n : ℕ,
    (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + 1 / 4) / (((n : ℝ) + 1 + 1 / 4) ^ 2 + (0 : ℝ) ^ 2))
    with hSdef
  have hform : 1 / (2 * Real.pi) * (-Real.eulerMascheroniConstant - 4 + S)
        - Real.log Real.pi / (2 * Real.pi)
      = (-Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi) * (1 / (2 * Real.pi)) := by
    ring
  rw [hform]
  have hX : -(2 * Real.pi)
      < -Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi := by
    have hnorm : (1.4 : ℝ) = 14 / 10 := by norm_num
    linarith
  calc (-1 : ℝ) = -(2 * Real.pi) * (1 / (2 * Real.pi)) := by
        field_simp
    _ < (-Real.eulerMascheroniConstant - 4 + S - Real.log Real.pi) * (1 / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_right hX (by positivity)

/-! ### The derivative bound μ′ ≪ 1/|τ|  (via the trigamma series) -/

/-- Trigamma tail bound on the quarter line: Σ'ₙ ((1/4+n)² + t²)⁻¹ ≤ 12/|t| for |t| ≥ 1/2. -/
lemma trigamma_tail_le {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹ ≤ 12 / |t| := by
  have ht0 : (0 : ℝ) < |t| := by linarith
  have htsq : (0 : ℝ) < t ^ 2 := by
    have := sq_abs t
    nlinarith
  set N : ℕ := ⌈|t|⌉₊ + 2 with hN
  have hNt : |t| ≤ (N : ℝ) := by
    calc |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (N : ℝ) := by
          rw [hN]
          push_cast
          linarith
  have hNle : (N : ℝ) ≤ |t| + 3 := by
    rw [hN]
    push_cast
    have := Nat.ceil_lt_add_one (abs_nonneg t)
    linarith
  have hsummable : Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
    · have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
      have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
        funext n
        rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rwa [heq] at h3
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      nlinarith
  rw [← hsummable.sum_add_tsum_nat_add N]
  have hhead : ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
      ≤ (N : ℝ) * (t ^ 2)⁻¹ := by
    have h1 : ∀ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := by
      intro i _
      gcongr
      nlinarith [sq_nonneg ((1 / 4 : ℝ) + i)]
    calc ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ _i ∈ Finset.range N, (t ^ 2)⁻¹ := Finset.sum_le_sum h1
      _ = (N : ℝ) * (t ^ 2)⁻¹ := by
          rw [Finset.sum_const, Finset.card_range]
          simp [nsmul_eq_mul]
  have htail : ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
      ≤ ((N : ℝ) - 1)⁻¹ := by
    have hN2 : (2 : ℕ) ≤ N := by
      rw [hN]
      omega
    push_cast
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun K => ?_
    have hterm : ∀ i : ℕ, (((1 / 4 : ℝ) + (i + N)) ^ 2 + t ^ 2)⁻¹
        ≤ ((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹ := by
      intro i
      have hiN1 : (1 : ℝ) ≤ (i : ℝ) + N - 1 := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
        have := Nat.cast_nonneg (α := ℝ) i
        linarith
      have hpos1 : (0 : ℝ) < (i : ℝ) + N - 1 := by linarith
      have hpos2 : (0 : ℝ) < (i : ℝ) + N := by linarith
      have hsub : ((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹
          = (((i : ℝ) + N - 1) * ((i : ℝ) + N))⁻¹ := by
        rw [inv_sub_inv hpos1.ne' hpos2.ne']
        ring_nf
      rw [hsub]
      have hd1 : (0 : ℝ) < ((i : ℝ) + N - 1) * ((i : ℝ) + N) := mul_pos hpos1 hpos2
      have hd2 : ((i : ℝ) + N - 1) * ((i : ℝ) + N)
          ≤ ((1 / 4 : ℝ) + ((i : ℝ) + (N : ℝ))) ^ 2 + t ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) i, sq_nonneg t]
      have h3 := one_div_le_one_div_of_le hd1 hd2
      simpa [one_div] using h3
    calc ∑ i ∈ Finset.range K, (((1 / 4 : ℝ) + (i + N)) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range K, (((i : ℝ) + N - 1)⁻¹ - ((i : ℝ) + N)⁻¹) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((N : ℝ) - 1)⁻¹ - ((K : ℝ) + N - 1)⁻¹ := by
          have htel := Finset.sum_range_sub' (f := fun i : ℕ => ((i : ℝ) + N - 1)⁻¹) K
          simp only [Nat.cast_zero, zero_add] at htel
          rw [← htel]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hx : (((i + 1 : ℕ) : ℝ) + N - 1)⁻¹ = ((i : ℝ) + N)⁻¹ := by
            push_cast
            ring_nf
          rw [hx]
      _ ≤ ((N : ℝ) - 1)⁻¹ := by
          have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          have : (0 : ℝ) < (K : ℝ) + N - 1 := by
            have := Nat.cast_nonneg (α := ℝ) K
            linarith
          have : (0 : ℝ) ≤ ((K : ℝ) + N - 1)⁻¹ := by positivity
          linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have h2 : (2 : ℕ) ≤ N := by
      rw [hN]
      omega
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  have hNm1 : |t| ≤ (N : ℝ) - 1 := by
    rw [hN]
    push_cast
    have := Nat.le_ceil |t|
    linarith
  have htail2 : ((N : ℝ) - 1)⁻¹ ≤ |t|⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le ht0 hNm1
  have hhead2 : (N : ℝ) * (t ^ 2)⁻¹ ≤ 10 / |t| := by
    have hts : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [hts]
    rw [div_eq_mul_inv]
    have h1 : (N : ℝ) ≤ 7 * |t| := by linarith
    calc (N : ℝ) * ((|t| ^ 2)⁻¹) ≤ 7 * |t| * ((|t| ^ 2)⁻¹) := by
          gcongr
      _ = 7 * |t|⁻¹ := by
          field_simp
      _ ≤ 10 * |t|⁻¹ := by
          have : (0 : ℝ) ≤ |t|⁻¹ := by positivity
          linarith
  calc (∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹)
        + ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
      ≤ (N : ℝ) * (t ^ 2)⁻¹ + ((N : ℝ) - 1)⁻¹ := add_le_add hhead htail
    _ ≤ 10 / |t| + |t|⁻¹ := add_le_add hhead2 htail2
    _ ≤ 12 / |t| := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have : (0 : ℝ) ≤ |t|⁻¹ := by positivity
        linarith

/-- Summability of the quarter-line trigamma comparison series. -/
lemma summable_quarter_line (t : ℝ) :
    Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
  · have h3 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have heq : (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) = fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹ := by
      funext n
      rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [heq] at h3
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- [eq:mufacts] "μ′(τ) ≪ |τ|⁻¹" (the GammaFacts.deriv_bound field shape). -/
theorem mu_deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv Zeta23.mu τ| ≤ C / |τ| := by
  refine ⟨24 / Real.pi, fun τ hτ => ?_⟩
  have hτ0 : (0 : ℝ) < |τ| := by linarith
  set zA : ℂ := (1 / 4 : ℂ) + (Complex.I / 2) * (τ : ℂ) with hzA
  have hzA_eq : zA = ((1 / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by
    rw [hzA]
    push_cast
    ring
  have hmem : zA ∈ Complex.integerComplement := by
    rw [hzA_eq]
    exact abscissa_mem (by norm_num) (by norm_num) (τ / 2)
  have hψd : DifferentiableAt ℂ Complex.digamma zA :=
    Zeta23.Stirling.differentiableAt_digamma hmem
  -- chain rule: μ has derivative (1/2π)·Re(ψ′(zA)·(I/2)) at τ
  have hginner : HasDerivAt (fun x : ℝ => (1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ))
      (Complex.I / 2) τ := by
    have h1 : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.const_mul (Complex.I / 2)).const_add ((1 / 4 : ℂ))
    simpa using h2
  have hcompd : HasDerivAt
      (fun x : ℝ => Complex.digamma ((1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ)))
      ((Complex.I / 2) • deriv Complex.digamma zA) τ := by
    have h3 := HasDerivAt.scomp τ hψd.hasDerivAt hginner
    exact h3
  have hre : HasDerivAt
      (fun x : ℝ => (Complex.digamma ((1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ))).re)
      (((Complex.I / 2) • deriv Complex.digamma zA).re) τ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcompd)
  have hmuD : HasDerivAt Zeta23.mu
      (1 / (2 * Real.pi) * (((Complex.I / 2) • deriv Complex.digamma zA).re)) τ := by
    have h4 := (hre.const_mul (1 / (2 * Real.pi))).sub_const (Real.log Real.pi / (2 * Real.pi))
    have h5 : Zeta23.mu = fun x : ℝ =>
        1 / (2 * Real.pi) * (Complex.digamma ((1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ))).re
          - Real.log Real.pi / (2 * Real.pi) := by
      funext x
      unfold Zeta23.mu
      rw [show ((1 / 4 : ℂ) + Complex.I * (x : ℂ) / 2)
          = (1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ) from by ring]
    rw [h5]
    exact h4
  rw [hmuD.deriv]
  -- bound the derivative value by the trigamma tail
  have htri := Zeta23.Stirling.hasSum_trigamma hmem
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖
      = (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
    intro n
    have hre2 : (zA + n).re = (1 / 4 : ℝ) + n := by
      rw [hzA_eq]
      simp
    have him2 : (zA + n).im = τ / 2 := by
      rw [hzA_eq]
      simp
    rw [norm_div, norm_one, norm_pow, one_div]
    congr 1
    rw [show ‖zA + (n : ℂ)‖ ^ 2 = Complex.normSq (zA + n) from Complex.sq_norm _,
      Complex.normSq_apply, hre2, him2]
    ring
  have hsummable_norm : Summable (fun n : ℕ => ‖(1 : ℂ) / (zA + n) ^ 2‖) := by
    refine (summable_quarter_line (τ / 2)).congr fun n => ?_
    exact (hnorm_term n).symm
  have hψ'bound : ‖deriv Complex.digamma zA‖ ≤ 24 / |τ| := by
    have h6 : deriv Complex.digamma zA = ∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2 := htri.tsum_eq.symm
    rw [h6]
    calc ‖∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2‖ ≤ ∑' n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖ :=
          norm_tsum_le_tsum_norm hsummable_norm
      _ = ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := by
          congr 1
          funext n
          exact hnorm_term n
      _ ≤ 12 / |τ / 2| := trigamma_tail_le (by
          rw [abs_div]
          rw [show |(2 : ℝ)| = 2 by norm_num]
          linarith)
      _ = 24 / |τ| := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
          field_simp
          norm_num
  -- |Re((I/2)•ψ′)| ≤ ‖ψ′‖/2
  have hval : |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ ‖deriv Complex.digamma zA‖ / 2 := by
    calc |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
        ≤ ‖(Complex.I / 2) • deriv Complex.digamma zA‖ := Complex.abs_re_le_norm _
      _ = ‖Complex.I / 2‖ * ‖deriv Complex.digamma zA‖ := norm_smul _ _
      _ = ‖deriv Complex.digamma zA‖ / 2 := by
          rw [norm_div, Complex.norm_I]
          rw [show ‖(2 : ℂ)‖ = 2 from by
            rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by norm_num)]]
          ring
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ 1 / (2 * Real.pi) * (‖deriv Complex.digamma zA‖ / 2) := by
        gcongr
    _ ≤ 1 / (2 * Real.pi) * ((24 / |τ|) / 2) := by
        gcongr
    _ ≤ (24 / Real.pi) / |τ| := by
        rw [div_div, div_mul_eq_mul_div, one_mul]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        ring_nf
        have e1 : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hπ.ne'
        have e2 : |τ| * |τ|⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
        nlinarith [e1, e2]

end MuFields
end Zeta23

end ZetaCertificateFile12

/- Source module Zeta23.GammaFacts.StirlingVert. -/
section ZetaCertificateFile13

set_option maxHeartbeats 3200000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/








namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/

theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

theorem intervalIntegral_const_mul_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x :=
  intervalIntegral.integral_const_mul c f

/-! ### Elementary bounds for points in the right half-plane -/

/-- for `x ≥ 0` real and `0 < re w`: `‖x + w‖ ≥ |im w|`. -/
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) + w)
  simpa using this

theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

/-! ### The antiderivative `F(x) = log(x + w)` on `[0, ∞)` -/

theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) := by
    have := (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)
    simpa [Function.comp_def] using this
  exact h1.comp_ofReal

/-- FTC: `∫_m^{m+1} dx/(x+w) = log(m+1+w) − log(m+w)` for `m ≥ 0`. -/
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) + w)⁻¹) (uIcc m (m + 1)) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact add_ne_zero hw (by linarith [hx.1])
  rw [integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      exact hasDerivAt_log_add hw (by linarith [hx.1]))
    (hcont.intervalIntegrable)]

/-! ### The per-interval expansion -/

/-- exact algebra: `1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))`. -/
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp
  push_cast
  ring

/-- the per-interval remainder `ε_m(w) := ∫_m^{m+1} (x−m)²/((m+w)²(x+w)) dx`. -/
def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

private theorem continuousOn_eps_integrand {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ContinuousOn (fun x : ℝ => ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)))
      (uIcc m (m + 1)) := by
  have hnum : Continuous (fun x : ℝ => ((x - m : ℝ) : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).pow 2
  have hden : Continuous (fun x : ℝ => ((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) :=
    continuous_const.mul (Complex.continuous_ofReal.add continuous_const)
  refine hnum.continuousOn.div hden.continuousOn ?_
  intro x hx
  rw [uIcc_of_le (by linarith)] at hx
  exact mul_ne_zero (pow_ne_zero _ (add_ne_zero hw hm)) (add_ne_zero hw (by linarith [hx.1]))

/-- `∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m`. -/
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  have hmw := add_ne_zero hw hm
  have hcongr : ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹ = ∫ x in m..(m + 1),
      (((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact inv_add_expand (add_ne_zero hw (by linarith [hx.1])) hmw
  rw [hcongr]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hR : IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) := by
    exact (continuousOn_eps_integrand hw hm).intervalIntegrable
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
    have e : (fun x : ℝ => ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2)
        = fun x : ℝ => ((x - m : ℝ) : ℂ) * ((((m : ℂ) + w) ^ 2)⁻¹) := by
      funext x; rw [div_eq_mul_inv]
    rw [e, intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]
    norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) hR,
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps
  push_cast
  ring

/-- bound: `‖ε_m‖ ≤ 1/(3 ‖m+w‖² |im w|)`. -/
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hmw := add_ne_zero hw hm
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr hmw
  have ht0 : 0 < |w.im| := by linarith
  unfold eps
  calc ‖∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖
      ≤ ∫ x in m..(m + 1), ‖((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ x in m..(m + 1), (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        apply intervalIntegral.integral_mono_on (by linarith)
        · exact ((continuousOn_eps_integrand hw hm).intervalIntegrable).norm
        · exact (by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|))
            |>.intervalIntegrable _ _
        · intro x hx
          have hx0 : 0 ≤ x := by linarith [hx.1]
          have hxw : |w.im| ≤ ‖(x : ℂ) + w‖ := abs_im_le_norm_add x
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hxw (by positivity)
    _ = 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
        simp only [sub_self, add_sub_cancel_left, integral_pow]
        norm_num
        field_simp

/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}

theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

theorem abs_im_le_norm_natp1 (n : ℕ) : |w.im| ≤ ‖(n : ℂ) + 1 + w‖ := by
  have := Complex.abs_im_le_norm ((n : ℂ) + 1 + w); simpa using this

theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

/-- cast alignment with the real-parametrized lemmas. -/
theorem natp1_cast (n : ℕ) : (n : ℂ) + 1 + w = ((((n : ℝ) + 1 : ℝ)) : ℂ) + w := by
  push_cast; ring

/-- (I1) `1/z_n = [log z_{n+1} − log z_n] + (1/2)/z_n² − ε_{n+1}`. -/
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have hm : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h1 := integral_inv_add_eq hw hm
  have h2 := integral_inv_add_eq_log_sub hw hm
  rw [h2] at h1
  have e1 : ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w := by push_cast; ring
  have e2 : ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w := by push_cast; ring
  rw [e1, e2] at h1
  linear_combination (-1 : ℂ) * h1

/-- the second-order telescoping remainder `ρ_n := 1/(z_n² z_{n+1})`. -/
def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

/-- (I2) `1/z_n² = (1/z_n − 1/z_{n+1}) + ρ_n`. -/
theorem inv_natp1_sq_eq (hw : 0 < w.re) (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 := natp1_ne_zero hw (n + 1)
  have e : ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w := by push_cast; ring
  rw [e] at h2 ⊢
  unfold rho
  field_simp
  ring

theorem norm_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have hn2 : |w.im| ≤ ‖(n : ℂ) + 2 + w‖ := by
    have := Complex.abs_im_le_norm ((n : ℂ) + 2 + w); simpa using this
  have ht0 : 0 < |w.im| := by linarith
  unfold rho
  rw [norm_div, norm_one, norm_mul, norm_pow]
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  exact mul_le_mul_of_nonneg_left hn2 (by positivity)

theorem norm_eps_natp1_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have := norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)
  rw [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] at this
  exact this

/-- (I3) the partial sums of the digamma series, rearranged. -/
theorem partial_sum_eq (hw : 0 < w.re) (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := by
    intro n _
    have A := inv_natp1_eq hw n
    have B := inv_natp1_sq_eq hw n
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination A + (1 / 2 : ℂ) * B
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast
  ring

/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/

theorem norm_sq_natp1_ge (hw : 0 < w.re) (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : ((n : ℂ) + 1 + w).re = (n : ℝ) + 1 + w.re := by simp
  have him : ((n : ℂ) + 1 + w).im = w.im := by simp
  rw [hre, him]
  nlinarith

theorem inv_norm_sq_le_telescope (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have h1 := norm_sq_natp1_ge hw n
  have ht0 : 0 < |w.im| := by linarith
  have hpos : 0 < ((n : ℝ) + 1) ^ 2 + w.im ^ 2 := by positivity
  have htele : 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) := by
    field_simp; ring
  rw [htele]
  have hsq : w.im ^ 2 = |w.im| ^ 2 := (sq_abs _).symm
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hpos h1
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [hsq, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

theorem sum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  calc ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2
      ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) :=
        Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n
    _ = 2 * (1 / |w.im| - 1 / ((N : ℝ) + |w.im|)) := by
        rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
          rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
          Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
        push_cast
        ring
    _ ≤ 2 / |w.im| := by
        have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
        rw [div_eq_mul_one_div 2]
        linarith

/-! ### Summability of the remainders and tsum bounds -/

theorem summable_inv_norm_sq (hw : 0 < w.re) :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2)

theorem summable_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n => ?_
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) := by
  refine Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
    fun n => ?_
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_rho (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / |w.im|))
  refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
  field_simp

theorem summable_norm_eps (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|)))
  refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
  field_simp

theorem tsum_inv_norm_sq_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

theorem norm_tsum_rho_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n, rho w n‖ ≤ ∑' n, ‖rho w n‖ := norm_tsum_le_tsum_norm (summable_norm_rho hw ht)
    _ ≤ ∑' n : ℕ, (1 / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_rho hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_rho_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / |w.im|) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / |w.im|) * (2 / |w.im|) := by gcongr
    _ = 2 / w.im ^ 2 := by rw [← sq_abs]; field_simp

theorem norm_tsum_eps_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hS := tsum_inv_norm_sq_le hw ht
  calc ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ ∑' n : ℕ, ‖eps w ((n : ℝ) + 1)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_eps hw ht)
    _ ≤ ∑' n : ℕ, (1 / (3 * |w.im|)) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_eps hw ht)
          ((summable_inv_norm_sq hw).mul_left _)
        refine le_trans (norm_eps_natp1_le hw ht n) (le_of_eq ?_)
        field_simp
    _ = (1 / (3 * |w.im|)) * ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := tsum_mul_left
    _ ≤ (1 / (3 * |w.im|)) * (2 / |w.im|) := by gcongr
    _ = (2 / 3) / w.im ^ 2 := by rw [← sq_abs]; field_simp

/-! ### Limits -/

/-- `Σ_{n<N} 1/(n+1) − log(N+1+w) → γ`. -/
theorem tendsto_harmonic_sub_clog (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  -- split:  [H_N − Real.log(N+1)] − log(1 + w/(N+1))
  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ)
        - Complex.log (1 + w / ((N : ℂ) + 1)) := by
    intro N
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN1 : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by
      field_simp
    have hq : 1 + w / ((N : ℂ) + 1) ≠ 0 := by
      rw [hq']; exact div_ne_zero (natp1_ne_zero hw N) hN1
    have hlog : Complex.log ((N : ℂ) + 1 + w)
        = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul hN hq, hq']
      congr 1
      push_cast
      field_simp
    rw [hlog, Zeta23.DigammaSeries.harmonic_cast_eq]
    push_cast
    ring
  simp_rw [hdecomp]
  have h1 : Tendsto (fun N : ℕ => ((((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) : ℂ))
      atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : (fun N : ℕ => ‖w / ((N : ℂ) + 1)‖) = fun N : ℕ => ‖w‖ * (1 / ((N : ℝ) + 1)) := by
        funext N
        rw [norm_div, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        ring
      rw [this]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    have hcont : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
    have := hcont.tendsto.comp (by simpa using hq.const_add 1)
    simpa [Function.comp_def] using this
  simpa using h1.sub h2

theorem tendsto_inv_natp1 (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun N => norm_nonneg _) (fun N => ?_)
  rw [norm_inv]
  have h := natp1_le_norm hw N
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le hpos h

/-! ### The exact identity and the Stirling bound -/

/-- **Exact**: `ψ(w) = log(1+w) − 1/w − 1/(2(1+w)) − ½Σρ + Σε` for `0 < re w`, `|im w| ≥ 1`. -/
theorem digamma_eq (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    rw [← this] at ht; simp at ht; linarith
  have hL := (Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat
  -- the same partial sums, rearranged
  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
      intro N
      rw [partial_sum_eq hw N]
      push_cast
      ring
    simp_rw [e]
    refine (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique hL hR
  rw [sub_zero] at this
  linear_combination this

/-- `log(1+w) − log w = 1/w − 1/(2w²) + ε_0`. -/
theorem log_one_add_sub_log (hw : 0 < w.re) :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  have h2 := integral_inv_add_eq_log_sub hw (m := 0) le_rfl
  rw [h2] at h1
  simpa [add_comm] using h1

theorem norm_eps_zero_le (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) := by
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        gcongr
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

/-- **Stirling for ψ on the right half-plane strip**:
`‖ψ(w) − log w + 1/(2w)‖ ≤ 3 / (im w)²` for `0 < re w`, `|im w| ≥ 1/2`. -/
theorem digamma_stirling (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h1wn : |w.im| ≤ ‖1 + w‖ := by have := Complex.abs_im_le_norm (1 + w); simpa using this
  have hid := digamma_eq hw ht
  have hlog := log_one_add_sub_log hw
  -- algebra: ψ − log w + 1/(2w) = −1/(2w²(1+w)) + ε₀ − ½Σρ + Σε
  have key : Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
    rw [hid, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← hlog]; ring]
    field_simp
    ring
  rw [key]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, ← hsq]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    calc |w.im| ^ 2 = |w.im| ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖w‖ ^ 2 * ‖1 + w‖ := by gcongr
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |w.im| ^ 3 = |w.im| ^ 2 * |w.im| := by ring
    rw [h3]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have h := mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num : (0:ℝ) ≤ 1 / 2)
    calc 1 / 2 * ‖∑' n, rho w n‖ ≤ 1 / 2 * (2 / w.im ^ 2) := h
      _ = 1 / w.im ^ 2 := by ring
  have b4 := norm_tsum_eps_le hw ht
  calc ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n
        + ∑' n : ℕ, eps w ((n : ℝ) + 1)‖
      ≤ ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ + ‖eps w 0‖ + ‖(1 / 2 : ℂ) * ∑' n, rho w n‖
        + ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ := by
        have s1 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0 - (1 / 2 : ℂ) * ∑' n, rho w n)
          (∑' n : ℕ, eps w ((n : ℝ) + 1))
        have s2 := norm_sub_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0) ((1 / 2 : ℂ) * ∑' n, rho w n)
        have s3 := norm_add_le (-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))) (eps w 0)
        linarith
    _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        gcongr
    _ ≤ 3 / w.im ^ 2 := by
        have hpos : 0 < w.im ^ 2 := by rw [← hsq]; positivity
        rw [show (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2
          = (17 / 6) / w.im ^ 2 by ring]
        apply div_le_div_of_nonneg_right _ hpos.le
        norm_num

end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart

/-- `|Re ψ(a+it) − ½ log(a²+t²)| ≤ 4/t²` for `0 < a ≤ 1`, `|t| ≥ 1/2`
(Re log w = log ‖w‖ = ½log(a²+t²); |Re 1/(2w)| = a/(2(a²+t²)) ≤ 1/(2t²)). -/
theorem re_digamma_stirling {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)|
      ≤ 4 / t ^ 2 := by
  set w : ℂ := (a : ℂ) + Complex.I * t with hwdef
  have hre : w.re = a := by simp [hwdef]
  have him : w.im = t := by simp [hwdef]
  have hw : 0 < w.re := by rw [hre]; exact ha0
  have ht' : 1 / 2 ≤ |w.im| := by rw [him]; exact ht
  have hmain := digamma_stirling hw ht'
  rw [him] at hmain
  have ht0 : 0 < |t| := by linarith
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  -- real parts
  have hlogre : (Complex.log w).re = (1 / 2) * Real.log (a ^ 2 + t ^ 2) := by
    rw [Complex.log_re, show ‖w‖ = Real.sqrt (a ^ 2 + t ^ 2) by
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him], Real.log_sqrt (by positivity)]
    ring
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring, Complex.re_ofReal_mul,
      Complex.inv_re, Complex.normSq_apply, hre, him]
    field_simp
  have hdiff : (Complex.digamma w).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)
      = (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re - a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [Complex.add_re, Complex.sub_re, hlogre, hinvre]; ring
  rw [hdiff]
  have h1 : |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re| ≤ 3 / t ^ 2 :=
    le_trans (Complex.abs_re_le_norm _) hmain
  have h2 : |a / (2 * (a ^ 2 + t ^ 2))| ≤ 1 / t ^ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ht2]
    nlinarith
  calc |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re - a / (2 * (a ^ 2 + t ^ 2))|
      ≤ |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re| + |a / (2 * (a ^ 2 + t ^ 2))| :=
        abs_sub _ _
    _ ≤ 3 / t ^ 2 + 1 / t ^ 2 := add_le_add h1 h2
    _ = 4 / t ^ 2 := by ring

/-- and with `log |t|` in place of `½log(a²+t²)`: error `≤ (4 + a²/2)/t² ≤ 5/t²`. -/
theorem re_digamma_stirling' {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)| ≤ 5 / t ^ 2 := by
  have h := re_digamma_stirling ha0 ha1 ht
  have ht0 : 0 < |t| := by linarith
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  -- ½log(a²+t²) − log|t| = ½ log(1 + a²/t²) ∈ [0, a²/(2t²)]
  have hl : (1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)
      = (1 / 2) * Real.log (1 + a ^ 2 / t ^ 2) := by
    have htne : t ≠ 0 := fun h0 => by rw [h0] at ht0; simp at ht0
    have : a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) := by field_simp; ring
    rw [this, Real.log_mul ht2.ne' (by positivity), ← sq_abs, Real.log_pow]
    push_cast; ring
  have hb : |(1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)| ≤ 1 / t ^ 2 := by
    have hx0 : 0 ≤ a ^ 2 / t ^ 2 := by positivity
    have hlog0 : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) := Real.log_nonneg (by linarith)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 / t ^ 2 ≤ 1 / t ^ 2 := by
      apply div_le_div_of_nonneg_right _ ht2.le; nlinarith
    rw [hl, abs_of_nonneg (by positivity)]
    linarith
  calc |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)|
      ≤ |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)|
        + |(1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)| := abs_sub_le _ _ _
    _ ≤ 4 / t ^ 2 + 1 / t ^ 2 := add_le_add h hb
    _ = 5 / t ^ 2 := by ring

/-- **H-Γ [eq:mufacts], Stirling clause** in the exact shape of `Zeta23.GammaFacts.stirling`:
`|μ(τ) − (1/2π) log(|τ|/2π)| ≤ C/τ²` for `|τ| ≥ 1`, with `C = 20/(2π) ≤ 4`. -/
theorem mu_stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
  refine ⟨20 / (2 * Real.pi), fun τ hτ => ?_⟩
  have hπ := Real.pi_pos
  have ht : 1 / 2 ≤ |τ / 2| := by rw [abs_div, abs_two]; linarith
  have h := re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num) ht
  have hτ0 : 0 < |τ| := by linarith
  set D : ℝ := (Complex.digamma ((((1:ℝ) / 4 : ℝ)) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
    - Real.log |τ / 2| with hD
  have hD5 : |D| ≤ 5 / (τ / 2) ^ 2 := h
  -- μ τ − (1/2π)log(|τ|/2π) = (1/2π) · D
  have hlogs : Real.log (|τ| / (2 * Real.pi)) = Real.log |τ / 2| - Real.log Real.pi := by
    rw [abs_div, abs_two, Real.log_div hτ0.ne' (by positivity), Real.log_div hτ0.ne' two_ne_zero,
      Real.log_mul two_ne_zero hπ.ne']
    ring
  have key : Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * D := by
    rw [Zeta23.MuFields.mu_eq τ, hlogs, hD]
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  calc 1 / (2 * Real.pi) * |D| ≤ 1 / (2 * Real.pi) * (5 / (τ / 2) ^ 2) := by gcongr
    _ = 20 / (2 * Real.pi) / τ ^ 2 := by field_simp; ring

end RePart

end StirlingVert
end Zeta23

end ZetaCertificateFile13

/- Source module RHHeight.GammaIncrement. -/
section ZetaCertificateFile14

/-!
# `gamma_increment`: the Gamma side of hunt #137's count, enclosed

The piece `GammaIncrement` of `RHHeight/Skeleton.lean` (key `gamma_increment`,
`hunts/rh_height_lean/PLAN.md` section 4.1):

    92/10 ≤ ∫_3^52 μ ≤ 109/10,

where `μ = Zeta23.mu` is `zeta23`'s density
`μ(τ) = (1/2π) Re ψ(1/4 + iτ/2) - log π/(2π)`, `ψ = Γ'/Γ`. By the vendored `gamma_side` this
integral is the Gamma half of the folded argument principle, `(θ(52) - θ(3))/π` with `θ` the
Riemann-Siegel theta function. Measured (mpmath quadrature, one route; the sibling numeric
plan has the same value in Arb): `10.042613`.

The route:

1. `GammaSide.abs_mu_sub_muMain_le`: for `|t| ≥ 1`, with `w = 1/4 + it/2`, the vendored
   `Zeta23.StirlingVert.digamma_stirling` gives `‖ψ(w) - log w + 1/(2w)‖ ≤ 3/(Im w)² = 12/t²`.
   Keeping `Re log w = (1/2) log((1 + 4t²)/16)` and `Re 1/(2w) = 2/(1 + 4t²)` exactly gives
   `|μ t - m t| ≤ 6/(π t²)` with
   `m t = (1/2π) ((1/2) log((1 + 4t²)/16) - 2/(1 + 4t²) - log π)` (`GammaSide.muMain`).
2. `GammaSide.hasDerivAt_muPrim`: `m` has the elementary primitive
   `F t = (1/2π) ((t/2) log((1 + 4t²)/16) - t - (1/2) arctan(2t) - t log π)`
   (`GammaSide.muPrim`).
3. `GammaSide.abs_integral_mu_sub_le`: for `1 ≤ T₁ ≤ T₂`, integral monotonicity against
   `m ± 6/(π t²)` and the fundamental theorem of calculus (primitives `F ∓ 6/(π t)`) give
   `|∫_{T₁}^{T₂} μ - (F T₂ - F T₁)| ≤ (6/π)(1/T₁ - 1/T₂)`. `μ` is integrable because it is
   continuous (`Zeta23.mu_smooth`), which avoids `GammaFacts.Complete`.
4. `gamma_increment`: at `(3, 52)`, `2π (F 52 - F 3) = 26 log(10817/16) - (3/2) log(37/16) - 49
   - (1/2)(arctan 104 - arctan 6) - 49 log π`, and the error is `(1/2π)(49/13)`. The three
   logarithms are bounded by Mathlib's series bound `Real.abs_log_sub_add_sum_range_le`
   after splitting off powers of `2` (`Real.log_two_gt_d9`, `Real.log_two_lt_d9`), `log π`
   by monotonicity from `Real.pi_gt_d4` and `Real.pi_lt_d4`, and the arctangent term lies
   in `[-π/4, 0]` by monotonicity alone.

Measured (mpmath, one route): `F 52 - F 3 = 10.026188` and `(6/π)(1/3 - 1/52) = 0.599892`,
so step 3 confines the integral to `[9.4263, 10.6261]`. The rational bounds of step 4, with
`arctan 104 - arctan 6` taken anywhere in `[0, π/2]`, confine it to `[9.3109, 10.6429]`
(evaluated in mpmath from those rationals). The theorem states the skeleton's `[9.2, 10.9]`,
which leaves `0.111` below and `0.257` above. On `[3, 52]` the true `|μ - m|` is at most
`0.028` of the bound `6/(π t²)` (measured on a grid of 401 points), so the width of the
step-3 interval comes from the constant `3` of `digamma_stirling`, not from the main term.

`gamma_increment` has exactly the type of the skeleton's `Prop` `GammaIncrement`, and
`gamma_increment_holds` records that match. Helpers live in the namespace
`RHHeight.GammaSide`, so they cannot collide with the other pieces' names.
-/


open Complex MeasureTheory

namespace RHHeight

namespace GammaSide

/-- The Stirling main term of `μ` with `log |w|` and `Re 1/(2w)` kept exactly, `w = 1/4 + it/2`:
`m t = (1/2π) ((1/2) log((1 + 4t²)/16) - 2/(1 + 4t²) - log π)`. -/
def muMain (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ((1 / 2) * Real.log ((1 + 4 * t ^ 2) / 16) - 2 / (1 + 4 * t ^ 2) - Real.log Real.pi)

/-- A primitive of `muMain`:
`F t = (1/2π) ((t/2) log((1 + 4t²)/16) - t - (1/2) arctan(2t) - t log π)`. -/
def muPrim (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (t / 2 * Real.log ((1 + 4 * t ^ 2) / 16) - t - (1 / 2) * Real.arctan (2 * t)
      - t * Real.log Real.pi)

/-- **Pointwise Stirling bound for `μ`.** For `|t| ≥ 1`, `|μ t - m t| ≤ 6/(π t²)`: the vendored
`digamma_stirling` at `w = 1/4 + it/2`, whose real part is `1/4` and imaginary part `t/2`. -/
theorem abs_mu_sub_muMain_le {t : ℝ} (ht : 1 ≤ |t|) :
    |Zeta23.mu t - muMain t| ≤ 6 / (Real.pi * t ^ 2) := by
  unfold Zeta23.mu
  set w : ℂ := 1 / 4 + Complex.I * (t : ℂ) / 2 with hw
  have hwre : w.re = 1 / 4 := by simp [hw]
  have hwim : w.im = t / 2 := by simp [hw]
  have hpos : 0 < w.re := by rw [hwre]; norm_num
  have him : 1 / 2 ≤ |w.im| := by rw [hwim, abs_div, abs_two]; linarith
  have hS := Zeta23.StirlingVert.digamma_stirling hpos him
  rw [hwim] at hS
  have hnsq : Complex.normSq w = (1 + 4 * t ^ 2) / 16 := by
    rw [Complex.normSq_apply, hwre, hwim]; ring
  -- `Re log w = log ‖w‖ = (1/2) log ‖w‖²`
  have hlogre : (Complex.log w).re = (1 / 2) * Real.log ((1 + 4 * t ^ 2) / 16) := by
    rw [Complex.log_re, ← hnsq, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  -- `Re (1/2)/w = (1/2) Re w / ‖w‖² = 2/(1 + 4t²)`
  have hinvre : ((1 / 2 : ℂ) / w).re = 2 / (1 + 4 * t ^ 2) := by
    rw [Complex.div_re, hnsq, hwre, hwim]
    have h1 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have h2 : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [h1, h2]
    have hd : (1 : ℝ) + 4 * t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hkey : (1 / (2 * Real.pi)) * (Complex.digamma w).re - Real.log Real.pi / (2 * Real.pi)
      - muMain t
      = (1 / (2 * Real.pi)) * (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re := by
    rw [Complex.add_re, Complex.sub_re, hlogre, hinvre, muMain]
    ring
  rw [hkey, abs_mul, abs_of_pos (by positivity)]
  have ht0 : 0 < t ^ 2 := by
    have : 0 < |t| := by linarith
    rw [← sq_abs]; positivity
  have hE : |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re| ≤ 12 / t ^ 2 := by
    refine le_trans (Complex.abs_re_le_norm _) (le_trans hS (le_of_eq ?_))
    field_simp
    ring
  calc 1 / (2 * Real.pi) * |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re|
      ≤ 1 / (2 * Real.pi) * (12 / t ^ 2) := by gcongr
    _ = 6 / (Real.pi * t ^ 2) := by field_simp; ring

/-- `muPrim` is a primitive of `muMain` on the whole real line. -/
theorem hasDerivAt_muPrim (t : ℝ) : HasDerivAt muPrim (muMain t) t := by
  have hq : (1 + 4 * t ^ 2) / 16 ≠ 0 := by positivity
  have hd : (1 : ℝ) + 4 * t ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (1 + 4 * t ^ 2) / 16) (8 * t / 16) t := by
    have := (((hasDerivAt_id' t).pow 2).const_mul 4).const_add 1 |>.div_const 16
    convert this using 1
    simp
    ring
  have hlog := h1.log hq
  have hc : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul 2
  have harc := h2.arctan
  have H := ((((hc.mul hlog).sub (hasDerivAt_id' t)).sub (harc.const_mul (1 / 2))).sub
    ((hasDerivAt_id' t).mul_const (Real.log Real.pi))).const_mul (1 / (2 * Real.pi))
  convert H using 1
  · funext y
    rfl
  · unfold muMain
    field_simp
    ring

theorem continuous_muMain : Continuous muMain := by
  have h1 : Continuous (fun t : ℝ => Real.log ((1 + 4 * t ^ 2) / 16)) :=
    (by fun_prop : Continuous fun t : ℝ => (1 + 4 * t ^ 2) / 16).log (fun t => by positivity)
  have h2 : Continuous (fun t : ℝ => 2 / (1 + 4 * t ^ 2)) :=
    continuous_const.div
      (show Continuous (fun t : ℝ => 1 + 4 * t ^ 2) by fun_prop)
      (fun t => (by positivity : 0 < (1 + 4 * t ^ 2 : ℝ)).ne')
  exact continuous_const.mul (((continuous_const.mul h1).sub h2).sub continuous_const)

/-- The derivative of the error primitive `6/(π t)`. -/
theorem hasDerivAt_six_div (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => 6 / (Real.pi * t)) (-(6 / (Real.pi * x ^ 2))) x := by
  have hπ := Real.pi_pos
  have h := (hasDerivAt_const x (6 : ℝ)).div ((hasDerivAt_id' x).const_mul Real.pi)
    (mul_ne_zero hπ.ne' hx)
  convert h using 1
  field_simp
  ring

/-- **The Gamma side between two heights, to within the Stirling error.** For `1 ≤ T₁ ≤ T₂`,
`|∫_{T₁}^{T₂} μ - (F T₂ - F T₁)| ≤ (6/π)(1/T₁ - 1/T₂)`, with `F = muPrim`. -/
theorem abs_integral_mu_sub_le {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ ≤ T₂) :
    |(∫ t in T₁..T₂, Zeta23.mu t) - (muPrim T₂ - muPrim T₁)|
      ≤ 6 / Real.pi * (1 / T₁ - 1 / T₂) := by
  have hπ := Real.pi_pos
  have hT₁ : 0 < T₁ := by linarith
  have hT₂ : 0 < T₂ := by linarith
  have hmu_int : IntervalIntegrable Zeta23.mu volume T₁ T₂ :=
    Zeta23.mu_smooth.continuous.intervalIntegrable T₁ T₂
  have hIcc : Set.uIcc T₁ T₂ = Set.Icc T₁ T₂ := Set.uIcc_of_le h12
  have hderU : ∀ x ∈ Set.uIcc T₁ T₂, HasDerivAt (fun t => muPrim t - 6 / (Real.pi * t))
      (muMain x + 6 / (Real.pi * x ^ 2)) x := by
    intro x hx
    rw [hIcc] at hx
    have hx0 : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
    have h := (hasDerivAt_muPrim x).sub (hasDerivAt_six_div x hx0)
    convert h using 1
    ring
  have hderL : ∀ x ∈ Set.uIcc T₁ T₂, HasDerivAt (fun t => muPrim t + 6 / (Real.pi * t))
      (muMain x - 6 / (Real.pi * x ^ 2)) x := by
    intro x hx
    rw [hIcc] at hx
    have hx0 : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
    have h := (hasDerivAt_muPrim x).add (hasDerivAt_six_div x hx0)
    convert h using 1
  have hcont6 : ContinuousOn (fun t : ℝ => 6 / (Real.pi * t ^ 2)) (Set.uIcc T₁ T₂) := by
    rw [hIcc]
    apply continuousOn_const.div ((show Continuous (fun t : ℝ => Real.pi * t^2) by fun_prop).continuousOn)
    intro x hx
    exact mul_ne_zero Real.pi_pos.ne' (pow_ne_zero 2 (by linarith [hx.1] : 0 < x).ne')
  have hintU : IntervalIntegrable (fun t => muMain t + 6 / (Real.pi * t ^ 2)) volume T₁ T₂ :=
    (continuous_muMain.continuousOn.add hcont6).intervalIntegrable
  have hintL : IntervalIntegrable (fun t => muMain t - 6 / (Real.pi * t ^ 2)) volume T₁ T₂ :=
    (continuous_muMain.continuousOn.sub hcont6).intervalIntegrable
  have hU := intervalIntegral.integral_eq_sub_of_hasDerivAt hderU hintU
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt hderL hintL
  have hpt : ∀ x ∈ Set.Icc T₁ T₂, |Zeta23.mu x - muMain x| ≤ 6 / (Real.pi * x ^ 2) := by
    intro x hx
    exact abs_mu_sub_muMain_le (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])
  have hle : ∫ t in T₁..T₂, Zeta23.mu t ≤ ∫ t in T₁..T₂, (muMain t + 6 / (Real.pi * t ^ 2)) :=
    intervalIntegral.integral_mono_on h12 hmu_int hintU fun x hx => by
      linarith [(abs_le.mp (hpt x hx)).2]
  have hge : ∫ t in T₁..T₂, (muMain t - 6 / (Real.pi * t ^ 2)) ≤ ∫ t in T₁..T₂, Zeta23.mu t :=
    intervalIntegral.integral_mono_on h12 hintL hmu_int fun x hx => by
      linarith [(abs_le.mp (hpt x hx)).1]
  have herr : 6 / (Real.pi * T₁) - 6 / (Real.pi * T₂) = 6 / Real.pi * (1 / T₁ - 1 / T₂) := by
    field_simp
  rw [abs_le]
  constructor <;> linarith

/-! ### Rational bounds for the constants at `(3, 52)` -/

/-- Mathlib's series bound for `log (1 - x)`, `|x| < 1`, in two-sided form. -/
theorem log_one_sub_bounds {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|)
        ≤ Real.log (1 - x) ∧
      Real.log (1 - x)
        ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx n)
  constructor <;> linarith [h.1, h.2]

/-- `log(10817/16) = 9 log 2 + log(10817/8192)`, measured `6.516286`. -/
theorem log_10817_div_16_mem :
    (6516 / 1000 : ℝ) ≤ Real.log (10817 / 16) ∧ Real.log (10817 / 16) ≤ 6517 / 1000 := by
  have hsplit : Real.log (10817 / 16) = 9 * Real.log 2 + Real.log (10817 / 8192) := by
    rw [show (10817 / 16 : ℝ) = 2 ^ 9 * (10817 / 8192) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hx : |(-2625 / 8192 : ℝ)| = 2625 / 8192 := by
    rw [abs_of_neg (by norm_num)]; norm_num
  obtain ⟨hlo, hhi⟩ := log_one_sub_bounds (x := -2625 / 8192) (by rw [hx]; norm_num) 10
  rw [hx, show (1 : ℝ) - -2625 / 8192 = 10817 / 8192 by norm_num] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  rw [hsplit]
  constructor <;> linarith

/-- `log(37/16) = log 2 + log(37/32)`, measured `0.838329`. -/
theorem log_37_div_16_mem :
    (838 / 1000 : ℝ) ≤ Real.log (37 / 16) ∧ Real.log (37 / 16) ≤ 839 / 1000 := by
  have hsplit : Real.log (37 / 16) = Real.log 2 + Real.log (37 / 32) := by
    rw [show (37 / 16 : ℝ) = 2 * (37 / 32) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hx : |(-5 / 32 : ℝ)| = 5 / 32 := by
    rw [abs_of_neg (by norm_num)]; norm_num
  obtain ⟨hlo, hhi⟩ := log_one_sub_bounds (x := -5 / 32) (by rw [hx]; norm_num) 8
  rw [hx, show (1 : ℝ) - -5 / 32 = 37 / 32 by norm_num] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  rw [hsplit]
  constructor <;> linarith

theorem pi_gt_6283_div_2000 : (6283 / 2000 : ℝ) < Real.pi := by
  have := Real.pi_gt_d4; norm_num at this ⊢; linarith

theorem pi_lt_3927_div_1250 : Real.pi < 3927 / 1250 := by
  have := Real.pi_lt_d4; norm_num at this ⊢; linarith

/-- `log π`, measured `1.144730`, between `log 3.1415` and `log 3.1416`. -/
theorem log_pi_mem :
    (11446 / 10000 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 11449 / 10000 := by
  have hlo0 : Real.log (6283 / 2000) ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) pi_gt_6283_div_2000.le
  have hhi0 : Real.log Real.pi ≤ Real.log (3927 / 1250) :=
    Real.log_le_log Real.pi_pos pi_lt_3927_div_1250.le
  have hs1 : Real.log (6283 / 2000) = 2 * Real.log 2 + Real.log (6283 / 8000) := by
    rw [show (6283 / 2000 : ℝ) = 2 ^ 2 * (6283 / 8000) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hs2 : Real.log (3927 / 1250) = 2 * Real.log 2 + Real.log (3927 / 5000) := by
    rw [show (3927 / 1250 : ℝ) = 2 ^ 2 * (3927 / 5000) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hx1 : |(1717 / 8000 : ℝ)| = 1717 / 8000 := abs_of_pos (by norm_num)
  have hx2 : |(1073 / 5000 : ℝ)| = 1073 / 5000 := abs_of_pos (by norm_num)
  obtain ⟨hlo, -⟩ := log_one_sub_bounds (x := 1717 / 8000) (by rw [hx1]; norm_num) 8
  obtain ⟨-, hhi⟩ := log_one_sub_bounds (x := 1073 / 5000) (by rw [hx2]; norm_num) 8
  rw [hx1, show (1 : ℝ) - 1717 / 8000 = 6283 / 8000 by norm_num] at hlo
  rw [hx2, show (1 : ℝ) - 1073 / 5000 = 3927 / 5000 by norm_num] at hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  constructor <;> linarith


end GammaSide

end RHHeight

end ZetaCertificateFile14

/- Source module ZetaLean.HardyZ. -/
section ZetaCertificateFile15

set_option maxHeartbeats 1200000



namespace RH100HardyZ

open Complex
open scoped ComplexConjugate

/--
Hardy's Z function.

Defined using the completed Riemann zeta function `Λ(s)` to avoid
needing a continuous branch of `log Γ` along the critical line.
Since `Λ(1/2 + it)` is real, we divide by the positive real factor
`π^(-1/4) * ‖Γ(1/4 + I*t/2)‖` to obtain `Z(t)`.

Note: The goal is to eventually type this as `ℝ → ℝ` if preferred by Mathlib,
but here we start with the definition over `ℂ` or returning `ℂ` for easier
algebra before extracting the real part or proving it's real.
-/
noncomputable def hardyZ (t : ℝ) : ℂ :=
  completedRiemannZeta (1/2 + t * I) /
    ( (Real.pi : ℂ) ^ (-(1/4 : ℝ) : ℂ) * ‖Gamma (1/4 + t / 2 * I)‖ )

/-- `Z t` is real by conjugation on the critical line. -/
lemma hardyZ_is_real (t : ℝ) : ∃ (r : ℝ), hardyZ t = r := by
  use (hardyZ t).re
  symm
  apply conj_eq_iff_re.mp
  have hπ : conj ((Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)) = (Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) := by
    have e := Complex.ofReal_cpow Real.pi_pos.le (-(1 / 4 : ℝ))
    rw [Complex.ofReal_neg] at e
    rw [← e, conj_ofReal]
  have hnum : conj (completedRiemannZeta (1 / 2 + t * I)) = completedRiemannZeta (1 / 2 + t * I) := by
    rw [← completedRiemannZeta_conj]
    have hconj : conj ((1 : ℂ) / 2 + t * I) = 1 - (1 / 2 + t * I) := by
      apply Complex.ext <;> simp [conj_ofNat] <;> ring_nf
    rw [hconj, completedRiemannZeta_one_sub]
  simp only [hardyZ, map_div₀, map_mul, hπ, conj_ofReal, hnum]

/-- The absolute value of `Z t` is exactly the absolute value of `ζ(1/2 + it)`. -/
lemma abs_hardyZ_eq_abs_zeta (t : ℝ) : ‖hardyZ t‖ = ‖riemannZeta (1/2 + t * I)‖ := by
  dsimp [hardyZ]
  rw [norm_div]
  let s : ℂ := 1/2 + t * I
  have hs_re : 0 < s.re := by
    dsimp [s]
    norm_num
  have h_s_ne_zero : s ≠ 0 := by
    intro h
    have h_re : s.re = 0 := by rw [h, zero_re]
    dsimp [s] at h_re
    norm_num at h_re
  have H1 : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero h_s_ne_zero]
    exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs_re)).symm
  rw [H1, norm_mul]
  have H3 : ‖(↑Real.pi : ℂ) ^ (-(1/4 : ℝ) : ℂ) * (‖Gamma (1/4 + ↑t / 2 * I)‖ : ℂ)‖ = ‖Gammaℝ s‖ := by
    rw [Gammaℝ_def, norm_mul, norm_mul]
    congr 1
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      congr 1
      have H_re : (-(1/4 : ℝ) : ℂ).re = (-s/2).re := by
        dsimp [s]; simp; norm_num
      exact H_re
    · rw [Complex.norm_of_nonneg (norm_nonneg _)]
      congr 1
      have H_eq : 1/4 + (t:ℂ) / 2 * I = s / 2 := by
        dsimp [s]; apply Complex.ext <;> simp <;> ring
      rw [H_eq]
  rw [H3, mul_div_cancel_right₀]
  rw [norm_ne_zero_iff]
  exact Gammaℝ_ne_zero_of_re_pos hs_re

/-- `Z t` is an even function. -/
lemma hardyZ_even (t : ℝ) : hardyZ (-t) = hardyZ t := by
  unfold hardyZ
  push_cast
  have H_num : completedRiemannZeta (1/2 + -(t:ℂ) * I) = completedRiemannZeta (1/2 + t * I) := by
    have H : 1/2 + -(t:ℂ) * I = 1 - (1/2 + (t:ℂ) * I) := by ring
    rw [H, completedRiemannZeta_one_sub]
  rw [H_num]
  congr 1
  congr 1
  have H_den : 1/4 + -(t:ℂ) / 2 * I = conj (1/4 + (t:ℂ) / 2 * I) := by
    apply Complex.ext_iff.mpr
    constructor
    · rw [Complex.conj_re]
      simp
    · rw [Complex.conj_im]
      simp; ring
  rw [H_den, Gamma_conj, Complex.norm_conj]

/-- `Z t` is zero if and only if `ζ(1/2 + it)` is zero. -/
lemma hardyZ_zero_iff (t : ℝ) : hardyZ t = 0 ↔ riemannZeta (1/2 + t * I) = 0 := by
  have h1 : hardyZ t = 0 ↔ ‖hardyZ t‖ = 0 := norm_eq_zero.symm
  have h2 : riemannZeta (1/2 + (t:ℂ) * I) = 0 ↔ ‖riemannZeta (1/2 + (t:ℂ) * I)‖ = 0 := norm_eq_zero.symm
  rw [h1, h2, abs_hardyZ_eq_abs_zeta]

/-- `Z t` is continuous. -/
lemma continuous_hardyZ : Continuous hardyZ := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold hardyZ
  apply ContinuousAt.div
  · let f (t : ℝ) : ℂ := 1/2 + (t : ℂ) * I
    have h1 : ContinuousAt f x := by
      have h_cont : Continuous f := by
        refine continuous_const.add ?_
        refine Continuous.mul continuous_ofReal continuous_const
      exact h_cont.continuousAt
    have hs0 : f x ≠ 0 := by
      intro h; have h_re : (f x).re = 0 := by rw [h, zero_re]
      dsimp [f] at h_re; norm_num at h_re
    have hs1 : f x ≠ 1 := by
      intro h; have h_re : (f x).re = 1 := by rw [h, one_re]
      dsimp [f] at h_re; norm_num at h_re
    exact (differentiableAt_completedZeta hs0 hs1).continuousAt.comp h1
  · have H_const : ContinuousAt (fun (t : ℝ) => (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)) x := continuousAt_const
    let f (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) / 2 * I
    have H_arg : ContinuousAt f x := by
      have h_cont : Continuous f := by
        refine continuous_const.add ?_
        refine Continuous.mul ?_ continuous_const
        refine Continuous.div continuous_ofReal continuous_const ?_
        intro _; exact two_ne_zero
      exact h_cont.continuousAt
    have H_gamma : ContinuousAt (fun (t : ℝ) => (‖Gamma (f t)‖ : ℂ)) x := by
      have hc1 : ContinuousAt Gamma (f x) := by
        apply continuousAt_Gamma
        intro m h_eq
        have h_re : (f x).re = (-m : ℂ).re := by rw [h_eq]
        dsimp [f] at h_re; simp at h_re
        have hm : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
        linarith
      exact continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.comp (hc1.comp H_arg))
    exact H_const.mul H_gamma
  · intro h
    let f (t : ℝ) : ℂ := 1 / 4 + (t : ℂ) / 2 * I
    have h_mul : (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) * (‖Gamma (f x)‖ : ℂ) = 0 := h
    rw [mul_eq_zero] at h_mul
    cases h_mul with
    | inl h_pi =>
      have H_pi_ne : (↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ) ≠ 0 := by
        intro h_eq
        have h_norm : ‖(↑Real.pi : ℂ) ^ (-(1 / 4 : ℝ) : ℂ)‖ = 0 := by rw [h_eq, norm_zero]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos] at h_norm
        have h_re : (-(1 / 4 : ℝ) : ℂ).re = -1 / 4 := by norm_num
        rw [h_re] at h_norm
        have h_pos : (Real.pi : ℝ) ^ (-1/4 : ℝ) > 0 := Real.rpow_pos_of_pos Real.pi_pos _
        linarith
      exact H_pi_ne h_pi
    | inr h_gamma =>
      have H_g_norm_zero : ‖Gamma (f x)‖ = 0 := by
        exact (Complex.ofReal_eq_zero).mp h_gamma
      rw [norm_eq_zero] at H_g_norm_zero
      have H_g_ne_zero : Gamma (f x) ≠ 0 := by
        apply Gamma_ne_zero
        intro m h_eq
        have h_re : (f x).re = (-m : ℂ).re := by rw [h_eq]
        dsimp [f] at h_re; simp at h_re
        have hm : (m : ℝ) ≥ 0 := Nat.cast_nonneg m
        linarith
      exact H_g_ne_zero H_g_norm_zero

/-!
### The real-valued Z

`hardyZ_is_real` proves every value of `hardyZ` equals some real number, but
`hardyZ` itself is still typed `ℝ → ℂ`: the docstring at the top of this file
flagged that as provisional ("the goal is to eventually type this as
`ℝ → ℝ`"). This section meets that goal, purely additively: `hardyZReal` and
everything below are *derived* from the five lemmas above via the coercion
`ℝ → ℂ`, without editing a single one of them, so nothing already
kernel-checked is put at risk by this section existing.
-/

/-- Hardy's Z, retyped `ℝ → ℝ` now that `hardyZ_is_real` is proved. -/
noncomputable def hardyZReal (t : ℝ) : ℝ := (hardyZ t).re

/-- `hardyZReal` and `hardyZ` agree under the standard `ℝ → ℂ` coercion. -/
lemma hardyZReal_eq_hardyZ (t : ℝ) : (hardyZReal t : ℂ) = hardyZ t := by
  obtain ⟨r, hr⟩ := hardyZ_is_real t
  unfold hardyZReal
  rw [hr, Complex.ofReal_re]

/-- The real-valued Z has the same magnitude as `ζ(1/2 + it)`. -/
lemma abs_hardyZReal_eq_abs_zeta (t : ℝ) :
    |hardyZReal t| = ‖riemannZeta (1/2 + t * I)‖ := by
  rw [← abs_hardyZ_eq_abs_zeta t, ← hardyZReal_eq_hardyZ t, Complex.norm_real,
    Real.norm_eq_abs]

/-- `hardyZReal` is even. -/
lemma hardyZReal_even (t : ℝ) : hardyZReal (-t) = hardyZReal t := by
  have h : (hardyZReal (-t) : ℂ) = (hardyZReal t : ℂ) := by
    rw [hardyZReal_eq_hardyZ, hardyZReal_eq_hardyZ, hardyZ_even]
  exact_mod_cast h

/-- `hardyZReal t = 0` iff `ζ(1/2 + it) = 0`. -/
lemma hardyZReal_zero_iff (t : ℝ) :
    hardyZReal t = 0 ↔ riemannZeta (1/2 + t * I) = 0 := by
  rw [← hardyZ_zero_iff t, ← hardyZReal_eq_hardyZ t, Complex.ofReal_eq_zero]

/-- `hardyZReal` is continuous. -/
lemma continuous_hardyZReal : Continuous hardyZReal :=
  Complex.continuous_re.comp continuous_hardyZ

end RH100HardyZ

end ZetaCertificateFile15

/- Source module HardyFirstZero.Spine. -/
section ZetaCertificateFile16

open RH100HardyZ

/-!
# The sign test behind the first zero (hunt `hardy_first_zero`)

The reduction this hunt's Lean plan rests on, kernel-checked: a zero of `ζ` on
the critical line between `a` and `b` follows from two inequalities, and neither
of them asks for the value of the Riemann-Siegel phase.

* `hX`: `Re (ζ(1/2 + ia) · conj ζ(1/2 + ib)) < 0`, a statement about two values
  of `ζ` that an Euler-Maclaurin enclosure can decide;
* `hG`: `0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib))`, which says only that the
  phase of `Γℝ` turns by less than a quarter turn between `a` and `b`.

Why that suffices: `hardyZ t = Λ(1/2 + it) / d(t)` with `d(t) > 0`
(`ZetaLean/HardyZ.lean`), and `Λ = ζ · Γℝ` off the poles, so
`Z(a) Z(b) d(a) d(b) = X G` with `X` and `G` the two products above. The left
side is real, so multiplying by `conj X` and taking real parts gives
`Z(a) Z(b) d(a) d(b) Re X = ‖X‖² Re G > 0`, hence `Z(a) Z(b) < 0`, and the
intermediate value theorem on the continuous real `hardyZReal` finishes.

Nothing here is numerical. The two hypotheses are the open work: `hX` needs an
evaluation of `ζ` with a proved error bound, `hG` a crude bound on the phase
of `Γ` (`RESULTS.md`, routes E and P).
-/

open Complex
open scoped ComplexConjugate

namespace HardyFirstZero

/-- The critical-line point `1/2 + it`. -/
noncomputable abbrev sOf (t : ℝ) : ℂ := 1 / 2 + t * I

lemma sOf_re (t : ℝ) : (sOf t).re = 1 / 2 := by simp [sOf]

lemma sOf_ne_zero (t : ℝ) : sOf t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [sOf_re, Complex.zero_re] at this
  norm_num at this

/-- `Λ(1/2 + it) = ζ(1/2 + it) · Γℝ(1/2 + it)`. -/
lemma completed_eq (t : ℝ) :
    completedRiemannZeta (sOf t) = riemannZeta (sOf t) * Gammaℝ (sOf t) := by
  have hre : 0 < (sOf t).re := by rw [sOf_re]; norm_num
  rw [riemannZeta_def_of_ne_zero (sOf_ne_zero t)]
  exact (div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hre)).symm

/-- The positive real denominator of `hardyZ`. -/
noncomputable def den (t : ℝ) : ℝ := Real.pi ^ (-(1 / 4 : ℝ)) * ‖Gamma (1 / 4 + t / 2 * I)‖

lemma den_pos (t : ℝ) : 0 < den t := by
  unfold den
  refine mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr ?_)
  apply Gamma_ne_zero_of_re_pos
  simp

lemma hardyZ_eq (t : ℝ) : hardyZ t = completedRiemannZeta (sOf t) / ((den t : ℝ) : ℂ) := by
  unfold hardyZ den sOf
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_neg]

/-- `Z(a) Z(b) d(a) d(b) = (ζ_a conj ζ_b) (Γℝ_a conj Γℝ_b)`, as complex numbers. -/
lemma hardyZReal_mul (a b : ℝ) :
    ((hardyZReal a * hardyZReal b : ℝ) : ℂ) * ((den a * den b : ℝ) : ℂ)
      = (riemannZeta (sOf a) * conj (riemannZeta (sOf b)))
        * (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))) := by
  have hb : ((hardyZReal b : ℝ) : ℂ) = conj (hardyZ b) := by
    rw [← hardyZReal_eq_hardyZ b, Complex.conj_ofReal]
  have hda : ((den a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos a).ne'
  have hdb : ((den b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (den_pos b).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_mul, hb, hardyZReal_eq_hardyZ a, hardyZ_eq a,
    hardyZ_eq b, map_div₀, Complex.conj_ofReal, completed_eq a, completed_eq b, map_mul]
  field_simp

/-- The algebraic core: a real `P` with `P d = X G`, `d > 0`, `Re X < 0` and
`Re G > 0` is negative. -/
lemma neg_of_mul_eq {P d : ℝ} {X G : ℂ} (hd : 0 < d) (h : (P : ℂ) * (d : ℂ) = X * G)
    (hX : X.re < 0) (hG : 0 < G.re) : P < 0 := by
  have h2 : (P : ℂ) * (d : ℂ) * conj X = ((‖X‖ ^ 2 : ℝ) : ℂ) * G := by
    rw [h, Complex.ofReal_pow, ← Complex.mul_conj']
    ring
  have h3 := congrArg Complex.re h2
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, mul_zero, add_zero, sub_zero] at h3
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hX
    exact lt_irrefl 0 hX
  have hn : 0 < ‖X‖ ^ 2 := by positivity
  have hrhs : 0 < ‖X‖ ^ 2 * G.re := mul_pos hn hG
  -- `P d Re X > 0` with `d > 0` and `Re X < 0` forces `P < 0`
  by_contra hP
  replace hP := not_lt.mp hP
  have : P * d * X.re ≤ 0 := by
    have hPd : 0 ≤ P * d := mul_nonneg hP hd.le
    exact mul_nonpos_of_nonneg_of_nonpos hPd hX.le
  linarith

/-- **The sign test.** Two inequalities, one about `ζ` and one about `Γℝ`,
give a zero of `ζ` on the critical line strictly between `a` and `b`. -/
theorem exists_zero_of_sign_data {a b : ℝ} (hab : a < b)
    (hX : (riemannZeta (sOf a) * conj (riemannZeta (sOf b))).re < 0)
    (hG : 0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re) :
    ∃ t ∈ Set.Ioo a b, riemannZeta (1 / 2 + t * I) = 0 := by
  have hP : hardyZReal a * hardyZReal b < 0 :=
    neg_of_mul_eq (mul_pos (den_pos a) (den_pos b)) (hardyZReal_mul a b) hX hG
  have hc : ContinuousOn hardyZReal (Set.Icc a b) := continuous_hardyZReal.continuousOn
  rcases mul_neg_iff.mp hP with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo' hab.le hc ⟨hb, ha⟩
    exact ⟨t, ht, (hardyZReal_zero_iff t).mp h0⟩
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hab.le hc ⟨ha, hb⟩
    exact ⟨t, ht, (hardyZReal_zero_iff t).mp h0⟩

end HardyFirstZero

end ZetaCertificateFile16

/- Source module HardyFirstZero.Phase. -/
section ZetaCertificateFile17

/-!
# The phase of `Γℝ` turns slowly (hunt `hardy_first_zero`, route P)

`Spine.lean` reduces the first zero to two inequalities. This file proves the one
about `Γ`, for any `0 < a < b` whose gap is small enough, with no evaluation of
`Γ` anywhere:

    0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib)).

**The route.** Write `z = 1/4 + ia/2`, `w = 1/4 - ib/2`, `δ = (b - a)/2`,
`K = ab/4` and `c_j = j + 1/4`. Up to the positive factor `π^{-1/2}`, the
product is `V = π^{iδ} Γ(z) Γ(w)`, and Euler's limit (`Complex.GammaSeq_tendsto_Gamma`)
gives `V = lim V_n` with `V_n = π^{iδ} GammaSeq z n · GammaSeq w n`. Each `V_n` is
explicit: `(z + j)(w + j) = (c_j² + K) - i δ c_j`, so

    V_n = R_n · exp(i φ_n),   φ_n = δ log π - δ log n + Σ_{j ≤ n} arctan(δ c_j / (c_j² + K)),

with `R_n > 0`. Elementary bounds (`arctan x ≤ x`, `arctan x ≥ x - x³`, the
harmonic-number bounds of `Mathlib.NumberTheory.Harmonic.Bounds`, `Σ 1/j² ≤ 2`)
confine every `φ_n`, `n ≥ 1`, to `[-(δ(1 + 2K) + 66 δ³), δ(π + 4)]`, so
`Re V_n ≥ cos L · ‖V_n‖` with `L < π/2`, and the inequality survives the limit.

The window is crude on purpose: at `a = 14.13`, `b = 14.14` the true phase
increment is `-0.00405` while the window is `[-0.5045, 0.0357]`. Nothing here
needs the digamma function or Stirling's formula.
-/

open Complex Finset Filter
open scoped ComplexConjugate Topology

namespace HardyFirstZero

/-! ### One factor in polar form -/

/-- `A - iB = √(A² + B²) · exp(-i · arctan(B/A))` for `A > 0`. -/
lemma polar_of_re_pos {A B : ℝ} (hA : 0 < A) :
    ((A : ℂ) - (B : ℂ) * I)
      = ((Real.sqrt (A ^ 2 + B ^ 2) : ℝ) : ℂ) * exp (-(Real.arctan (B / A) : ℂ) * I) := by
  set θ := Real.arctan (B / A) with hθ
  have hsq : Real.sqrt (A ^ 2 + B ^ 2) = A * Real.sqrt (1 + (B / A) ^ 2) := by
    rw [show A ^ 2 + B ^ 2 = A ^ 2 * (1 + (B / A) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hs1 : 0 < Real.sqrt (1 + (B / A) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos θ = 1 / Real.sqrt (1 + (B / A) ^ 2) := Real.cos_arctan _
  have hsin : Real.sin θ = B / A / Real.sqrt (1 + (B / A) ^ 2) := Real.sin_arctan _
  have hexp : exp (-(θ : ℂ) * I) = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, hcos, hsin, hsq]
  apply Complex.ext <;> simp <;> field_simp

/-! ### The data of the partial products -/

/-- `δ = (b - a)/2`. -/
noncomputable def dl (a b : ℝ) : ℝ := (b - a) / 2

/-- `c_j = j + 1/4`. -/
noncomputable def cj (j : ℕ) : ℝ := j + 1 / 4

/-- `A_j = c_j² + ab/4`, the real part of `(z + j)(w + j)`. -/
noncomputable def Aj (a b : ℝ) (j : ℕ) : ℝ := cj j ^ 2 + a * b / 4

/-- The phase contributed by the `j`-th factor. -/
noncomputable def psi (a b : ℝ) (j : ℕ) : ℝ := Real.arctan (dl a b * cj j / Aj a b j)

/-- The modulus of the `j`-th factor. -/
noncomputable def rj (a b : ℝ) (j : ℕ) : ℝ := Real.sqrt (Aj a b j ^ 2 + (dl a b * cj j) ^ 2)

/-- The partial phase `φ_n = δ log π - δ log n + Σ_{j ≤ n} ψ_j`. -/
noncomputable def phi (a b : ℝ) (n : ℕ) : ℝ :=
  dl a b * Real.log Real.pi - dl a b * Real.log n + ∑ j ∈ range (n + 1), psi a b j

/-- `z = 1/4 + ia/2`, half of `1/2 + ia`. -/
noncomputable def zA (a : ℝ) : ℂ := 1 / 4 + ((a / 2 : ℝ) : ℂ) * I

/-- `w = 1/4 - ib/2`, the conjugate of half of `1/2 + ib`. -/
noncomputable def wB (b : ℝ) : ℂ := 1 / 4 - ((b / 2 : ℝ) : ℂ) * I

/-- The constant `π^{-1/2 + iδ}`, written as an exponential. -/
noncomputable def cpi (a b : ℝ) : ℂ :=
  exp ((Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I))

lemma cj_pos (j : ℕ) : 0 < cj j := by unfold cj; positivity

lemma Aj_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) : 0 < Aj a b j := by
  unfold Aj; have := cj_pos j; positivity

lemma zA_re (a : ℝ) : (zA a).re = 1 / 4 := by simp [zA]

lemma wB_re (b : ℝ) : (wB b).re = 1 / 4 := by simp [wB]

/-- `(z + j)(w + j) = A_j - i δ c_j`. -/
lemma factor_eq (a b : ℝ) (j : ℕ) :
    (zA a + j) * (wB b + j) = (Aj a b j : ℂ) - ((dl a b * cj j : ℝ) : ℂ) * I := by
  unfold zA wB Aj dl cj
  push_cast
  linear_combination (-(a : ℂ) * b / 4) * Complex.I_sq

/-- Each factor in polar form. -/
lemma factor_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (j : ℕ) :
    (zA a + j) * (wB b + j) = (rj a b j : ℂ) * exp (-(psi a b j : ℂ) * I) := by
  rw [factor_eq]
  exact polar_of_re_pos (Aj_pos ha hb j)

/-- The product of the factors in polar form. -/
lemma prod_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    (∏ j ∈ range (n + 1), (zA a + j)) * (∏ j ∈ range (n + 1), (wB b + j))
      = ((∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
        * exp (-(((∑ j ∈ range (n + 1), psi a b j : ℝ)) : ℂ) * I) := by
  rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun j _ => factor_polar ha hb j),
    Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

/-- `n^z n^w = exp(log n · (1/2 - iδ))` for `n ≥ 1`. -/
lemma cpow_pair {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    (n : ℂ) ^ zA a * (n : ℂ) ^ wB b
      = exp ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [← cpow_add _ _ hn', cpow_def_of_ne_zero hn', ← Complex.natCast_log]
  congr 1
  unfold zA wB dl
  push_cast
  ring

/-- The partial product `V_n = π^{-1/2+iδ} GammaSeq z n · GammaSeq w n`. -/
noncomputable def Vn (a b : ℝ) (n : ℕ) : ℂ :=
  cpi a b * (GammaSeq (zA a) n * GammaSeq (wB b) n)

lemma factor_ne_zero_A (a : ℝ) (j : ℕ) : zA a + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [zA] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

lemma factor_ne_zero_B (b : ℝ) (j : ℕ) : wB b + j ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [wB] at this
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **`V_n` in polar form**: a positive real times `exp(x + iφ_n)`. -/
lemma Vn_polar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    Vn a b n = (((n.factorial : ℝ) ^ 2 / ∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
      * exp (((Real.log n - Real.log Real.pi) / 2 : ℝ) + (phi a b n : ℂ) * I) := by
  have hPA : (∏ j ∈ range (n + 1), (zA a + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero_A a j
  have hPB : (∏ j ∈ range (n + 1), (wB b + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => factor_ne_zero_B b j
  have hr : (((∏ j ∈ range (n + 1), rj a b j : ℝ)) : ℂ) ≠ 0 := by
    have hpp := prod_polar ha hb n
    intro h0
    rw [h0, zero_mul] at hpp
    exact mul_ne_zero hPA hPB hpp
  have hsplit : Vn a b n
      = cpi a b * ((n : ℂ) ^ zA a * (n : ℂ) ^ wB b) * ((n.factorial : ℂ) ^ 2)
        / ((∏ j ∈ range (n + 1), (zA a + j)) * (∏ j ∈ range (n + 1), (wB b + j))) := by
    unfold Vn GammaSeq
    field_simp
  rw [hsplit, cpow_pair hn, prod_polar ha hb n]
  have hE : ((((Real.log n - Real.log Real.pi) / 2 : ℝ) : ℂ) + (phi a b n : ℂ) * I)
      = (Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I)
        + ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I)
        + ((∑ j ∈ range (n + 1), psi a b j : ℝ) : ℂ) * I) := by
    unfold phi
    push_cast
    ring
  rw [hE, Complex.exp_add, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  unfold cpi
  set X := exp ((Real.log Real.pi : ℂ) * (-(1 / 2) + (dl a b : ℂ) * I))
  set Y := exp ((Real.log n : ℂ) * (1 / 2 - (dl a b : ℂ) * I))
  set Θ : ℂ := ((∑ j ∈ range (n + 1), psi a b j : ℝ) : ℂ)
  set P : ℂ := ((∏ j ∈ range (n + 1), rj a b j : ℝ) : ℂ)
  have hinv : exp (Θ * I) = (exp (-Θ * I))⁻¹ := by
    rw [← Complex.exp_neg, neg_mul, neg_neg]
  have hne : exp (-Θ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [hinv]
  field_simp

/-- `Re (R e^{x + iy}) = ‖R e^{x + iy}‖ cos y` for `R ≥ 0`. -/
lemma re_eq_norm_mul_cos {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    ((R : ℂ) * exp ((x : ℂ) + (y : ℂ) * I)).re
      = ‖(R : ℂ) * exp ((x : ℂ) + (y : ℂ) * I)‖ * Real.cos y := by
  rw [Complex.re_ofReal_mul, Complex.exp_re, norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

lemma Vn_re {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : n ≠ 0) :
    (Vn a b n).re = ‖Vn a b n‖ * Real.cos (phi a b n) := by
  have hR : 0 ≤ (n.factorial : ℝ) ^ 2 / ∏ j ∈ range (n + 1), rj a b j :=
    div_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)
  rw [Vn_polar ha hb hn]
  exact re_eq_norm_mul_cos hR _ _

/-! ### Elementary bounds on the partial phase -/

lemma arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 ≤ Real.arctan x := by
  have h1 : Real.sin (Real.arctan x) ≤ Real.arctan x :=
    Real.sin_le (Real.arctan_nonneg.mpr hx)
  rw [Real.sin_arctan] at h1
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hs : Real.sqrt (1 + x ^ 2) ≤ 1 + x ^ 2 :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by nlinarith [sq_nonneg x]))
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hpos
  have h2 : x / (1 + x ^ 2) ≤ x / Real.sqrt (1 + x ^ 2) :=
    div_le_div_of_nonneg_left hx hspos hs
  have h3 : x - x ^ 3 ≤ x / (1 + x ^ 2) := by
    rw [le_div_iff₀ hpos]
    nlinarith [pow_nonneg hx 5, sq_nonneg x]
  linarith

/-- `x_j = δ c_j / A_j`, the argument of the `j`-th arctangent. -/
noncomputable def xj (a b : ℝ) (j : ℕ) : ℝ := dl a b * cj j / Aj a b j

lemma xj_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : 0 ≤ xj a b j := by
  unfold xj dl
  have := Aj_pos ha (ha.trans hab) j
  have := cj_pos j
  have : 0 ≤ b - a := by linarith
  positivity

lemma xj_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : xj a b j ≤ dl a b / cj j := by
  have hc := cj_pos j
  have hA := Aj_pos ha (ha.trans hab) j
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  unfold xj
  rw [div_le_div_iff₀ hA hc]
  have : cj j ^ 2 ≤ Aj a b j := by
    unfold Aj; have : 0 ≤ a * b := mul_nonneg ha (ha.trans hab); linarith
  nlinarith

/-- `x_j ≥ δ (1/c_j - K/c_j³)`. -/
lemma xj_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    dl a b * (1 / cj j - (a * b / 4) / cj j ^ 3) ≤ xj a b j := by
  have hc := cj_pos j
  have hA := Aj_pos ha (ha.trans hab) j
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  have hx : xj a b j = dl a b * (cj j / Aj a b j) := by unfold xj; ring
  rw [hx]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have hA' : Aj a b j = cj j ^ 2 + a * b / 4 := rfl
  have he : 1 / cj j - (a * b / 4) / cj j ^ 3 = (cj j ^ 2 - a * b / 4) / cj j ^ 3 := by
    field_simp
  rw [he, div_le_div_iff₀ (pow_pos hc 3) hA, hA']
  nlinarith [sq_nonneg (a * b / 4), pow_pos hc 4]

lemma psi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) : psi a b j ≤ xj a b j :=
  Real.arctan_le_self (xj_nonneg ha hab j)

lemma psi_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    xj a b j - xj a b j ^ 3 ≤ psi a b j :=
  arctan_ge_sub_cube (xj_nonneg ha hab j)

/-- `Σ_{j<n} 1/(j+1)² ≤ 2`, in the form the induction wants. -/
lemma sum_inv_sq_le_aux (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2
        ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma sum_inv_sq_le (n : ℕ) : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases n with _ | n
  · simp
  · have := sum_inv_sq_le_aux n
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- `Σ_{j ≤ n} 1/c_j ≤ 5 + log n`. -/
lemma sum_inv_cj_le (n : ℕ) : ∑ j ∈ range (n + 1), 1 / cj j ≤ 5 + Real.log n := by
  rw [Finset.sum_range_succ']
  have h0 : 1 / cj 0 = 4 := by unfold cj; norm_num
  have hterm : ∀ j ∈ range n, 1 / cj (j + 1) ≤ 1 / ((j : ℝ) + 1) := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) = (harmonic n : ℝ) := by
    simp [harmonic]
  have := harmonic_le_one_add_log n
  have := Finset.sum_le_sum hterm
  rw [h0]
  linarith

/-- `Σ_{j ≤ n} 1/c_j³ ≤ 66`. -/
lemma sum_inv_cj_cube_le (n : ℕ) : ∑ j ∈ range (n + 1), 1 / cj j ^ 3 ≤ 66 := by
  rw [Finset.sum_range_succ']
  have h0 : 1 / cj 0 ^ 3 = 64 := by unfold cj; norm_num
  have hterm : ∀ j ∈ range n, 1 / cj (j + 1) ^ 3 ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    have h2 : (j : ℝ) + 1 ≤ (j : ℝ) + 1 + 1 / 4 := by linarith
    calc ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 3 := by
          nlinarith [pow_le_pow_right₀ h1 (show 2 ≤ 3 by norm_num)]
      _ ≤ ((j : ℝ) + 1 + 1 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have := Finset.sum_le_sum hterm
  have := sum_inv_sq_le n
  rw [h0]
  linarith

/-- `Σ_{j<n} 1/c_{j+1} ≥ log n - 1` for `n ≥ 1`. -/
lemma sum_inv_cj_succ_ge {n : ℕ} (hn : n ≠ 0) :
    Real.log n - 1 ≤ ∑ j ∈ range n, 1 / cj (j + 1) := by
  have hterm : ∀ j ∈ range n, 1 / ((j : ℝ) + 2) ≤ 1 / cj (j + 1) := by
    intro j _
    unfold cj
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : (harmonic (n + 1) : ℝ) = 1 + ∑ j ∈ range n, 1 / ((j : ℝ) + 2) := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.sum_range_succ']
    push_cast
    rw [add_comm]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_div]
      ring_nf
  have hlog := log_add_one_le_harmonic (n + 1)
  have hmono : Real.log n ≤ Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have := Finset.sum_le_sum hterm
  push_cast at hlog hmono
  linarith

/-- **Upper end of the window**: `φ_n ≤ δ(log π + 5)`. -/
lemma phi_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    phi a b n ≤ dl a b * (Real.log Real.pi + 5) := by
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have h1 : ∑ j ∈ range (n + 1), psi a b j ≤ ∑ j ∈ range (n + 1), dl a b * (1 / cj j) :=
    Finset.sum_le_sum fun j _ =>
      (psi_le ha hab j).trans ((xj_le ha hab j).trans (by rw [mul_one_div]))
  rw [← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_cj_le n) hd
  unfold phi
  nlinarith

/-- **Lower end of the window**: `φ_n ≥ δ(log π - 1 - 2K) - 66 δ³` for `n ≥ 1`. -/
lemma le_phi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {n : ℕ} (hn : n ≠ 0) :
    dl a b * (Real.log Real.pi - 1 - 2 * (a * b / 4)) - 66 * dl a b ^ 3 ≤ phi a b n := by
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  -- the arctangents against the linear terms, minus the cubes
  have h1 : ∑ j ∈ range (n + 1), (xj a b j - xj a b j ^ 3) ≤ ∑ j ∈ range (n + 1), psi a b j :=
    Finset.sum_le_sum fun j _ => psi_ge ha hab j
  rw [Finset.sum_sub_distrib] at h1
  -- the cubes
  have h2 : ∑ j ∈ range (n + 1), xj a b j ^ 3 ≤ dl a b ^ 3 * 66 := by
    have : ∀ j ∈ range (n + 1), xj a b j ^ 3 ≤ dl a b ^ 3 * (1 / cj j ^ 3) := by
      intro j _
      have hx := xj_le ha hab j
      have hx0 := xj_nonneg ha hab j
      calc xj a b j ^ 3 ≤ (dl a b / cj j) ^ 3 := pow_le_pow_left₀ hx0 hx 3
        _ = dl a b ^ 3 * (1 / cj j ^ 3) := by rw [div_pow]; ring
    calc ∑ j ∈ range (n + 1), xj a b j ^ 3
        ≤ ∑ j ∈ range (n + 1), dl a b ^ 3 * (1 / cj j ^ 3) := Finset.sum_le_sum this
      _ = dl a b ^ 3 * ∑ j ∈ range (n + 1), 1 / cj j ^ 3 := by rw [Finset.mul_sum]
      _ ≤ dl a b ^ 3 * 66 :=
          mul_le_mul_of_nonneg_left (sum_inv_cj_cube_le n) (pow_nonneg hd 3)
  -- the linear terms, dropping `j = 0`
  have h3 : ∑ j ∈ range n, xj a b (j + 1) ≤ ∑ j ∈ range (n + 1), xj a b j := by
    rw [Finset.sum_range_succ' (fun j => xj a b j)]
    linarith [xj_nonneg ha hab 0]
  have h4 : ∑ j ∈ range n, dl a b * (1 / cj (j + 1) - (a * b / 4) / cj (j + 1) ^ 3)
      ≤ ∑ j ∈ range n, xj a b (j + 1) :=
    Finset.sum_le_sum fun j _ => xj_ge ha hab (j + 1)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h4
  have h5 : ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3 ≤ (a * b / 4) * 2 := by
    have : ∀ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3 ≤ (a * b / 4) * (1 / ((j : ℝ) + 1) ^ 2) := by
      intro j _
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ hK
      unfold cj
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      have h1' : (1 : ℝ) ≤ (j : ℝ) + 1 := by
        have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
      calc ((j : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 3 := by
            nlinarith [pow_le_pow_right₀ h1' (show 2 ≤ 3 by norm_num)]
        _ ≤ ((j : ℝ) + 1 + 1 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3
        ≤ ∑ j ∈ range n, (a * b / 4) * (1 / ((j : ℝ) + 1) ^ 2) := Finset.sum_le_sum this
      _ = (a * b / 4) * ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (a * b / 4) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le n) hK
  have h6 := sum_inv_cj_succ_ge hn
  have h7 : dl a b * (Real.log n - 1 - (a * b / 4) * 2)
      ≤ dl a b * (∑ j ∈ range n, 1 / cj (j + 1) - ∑ j ∈ range n, (a * b / 4) / cj (j + 1) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  unfold phi
  nlinarith

/-! ### From the partial products to `Γℝ` -/

lemma sOf_half (t : ℝ) : sOf t / 2 = zA t := by
  unfold sOf zA; push_cast; ring

lemma conj_sOf_half (t : ℝ) : conj (sOf t / 2) = wB t := by
  unfold sOf wB
  rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    map_div₀, map_one, map_ofNat]
  push_cast
  ring

/-- `Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib) = π^{-1/2 + iδ} Γ(z) Γ(w)`. -/
lemma gammaR_prod (a b : ℝ) :
    Gammaℝ (sOf a) * conj (Gammaℝ (sOf b)) = cpi a b * (Gamma (zA a) * Gamma (wB b)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlog : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  rw [Gammaℝ_def, Gammaℝ_def, map_mul, ← Complex.Gamma_conj, sOf_half, conj_sOf_half,
    cpow_def_of_ne_zero hpi, cpow_def_of_ne_zero hpi, hlog, ← Complex.exp_conj]
  have hc : exp ((Real.log Real.pi : ℂ) * (-sOf a / 2))
      * exp (conj ((Real.log Real.pi : ℂ) * (-sOf b / 2))) = cpi a b := by
    rw [← Complex.exp_add]
    unfold cpi
    congr 1
    rw [map_mul, Complex.conj_ofReal, map_div₀, map_neg, map_ofNat]
    unfold sOf dl
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    push_cast
    ring
  rw [← hc]
  ring

lemma tendsto_Vn (a b : ℝ) :
    Tendsto (Vn a b) atTop (𝓝 (cpi a b * (Gamma (zA a) * Gamma (wB b)))) :=
  ((GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)).const_mul _

/-- **The phase lemma.** If the explicit window `[-L, L]` with `L < π/2` holds the
two ends of the partial-phase bounds, the product of the two `Γℝ` values has
positive real part. No value of `Γ` is used. -/
theorem gammaR_re_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {L : ℝ}
    (hL : L < Real.pi / 2)
    (hup : dl a b * (Real.log Real.pi + 5) ≤ L)
    (hlo : -L ≤ dl a b * (Real.log Real.pi - 1 - 2 * (a * b / 4)) - 66 * dl a b ^ 3) :
    0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re := by
  rw [gammaR_prod]
  set V := cpi a b * (Gamma (zA a) * Gamma (wB b)) with hVdef
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hd (by linarith)) hup
  have hcosL : 0 < Real.cos L :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩
  have hev : ∀ᶠ n in atTop, Real.cos L * ‖Vn a b n‖ ≤ (Vn a b n).re := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : n ≠ 0 := by omega
    rw [Vn_re ha (ha.trans hab) hn0]
    have hphi : |phi a b n| ≤ L :=
      abs_le.mpr ⟨hlo.trans (le_phi ha hab hn0), (phi_le ha hab n).trans hup⟩
    have hcos : Real.cos L ≤ Real.cos (phi a b n) := by
      rw [← Real.cos_abs (phi a b n)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hphi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
  have hlim := tendsto_Vn a b
  have hre : Tendsto (fun n => (Vn a b n).re) atTop (𝓝 V.re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have hnorm : Tendsto (fun n => Real.cos L * ‖Vn a b n‖) atTop (𝓝 (Real.cos L * ‖V‖)) :=
    hlim.norm.const_mul _
  have hle : Real.cos L * ‖V‖ ≤ V.re := le_of_tendsto_of_tendsto hnorm hre hev
  have hV : V ≠ 0 := by
    refine mul_ne_zero (by unfold cpi; exact Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
    · exact Gamma_ne_zero_of_re_pos (by rw [zA_re]; norm_num)
    · exact Gamma_ne_zero_of_re_pos (by rw [wB_re]; norm_num)
  have : 0 < Real.cos L * ‖V‖ := mul_pos hcosL (norm_pos_iff.mpr hV)
  linarith

/-- **The phase lemma at the planned endpoints** `a = 14.13`, `b = 14.14`, with
`L = 11/20`: the window is `[-0.5045, 0.0357]` against the true increment
`-0.00405` (`sizing.py`). -/
theorem gammaR_re_pos_first :
    0 < (Gammaℝ (sOf (1413 / 100)) * conj (Gammaℝ (sOf (707 / 50)))).re := by
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlogpi' : Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  refine gammaR_re_pos (L := 11 / 20) (by norm_num) (by norm_num) (by linarith) ?_ ?_
  · unfold dl; nlinarith
  · unfold dl; nlinarith

/-- **The target, conditional on one inequality.** A zero of `ζ` on the critical line
with ordinate strictly between `14.13` and `14.14`, given only that
`ζ(1/2 + 14.13i) · conj ζ(1/2 + 14.14i)` has negative real part. That hypothesis is
the open work of the hunt (`RESULTS.md`, section 5); this theorem is not the target
until it is discharged. -/
theorem first_zero_on_line_of_zeta_product
    (hX : (riemannZeta (sOf (1413 / 100)) * conj (riemannZeta (sOf (707 / 50)))).re < 0) :
    ∃ t ∈ Set.Ioo (1413 / 100 : ℝ) (707 / 50), riemannZeta (1 / 2 + t * I) = 0 :=
  exists_zero_of_sign_data (by norm_num) hX gammaR_re_pos_first

end HardyFirstZero

end ZetaCertificateFile17

/- Source module HardyFirstZero.EulerMaclaurin. -/
section ZetaCertificateFile18

/-!
# The corrected trapezoid rule with a fourth-derivative remainder (hunt `hardy_first_zero`)

Item 1 of `RESULTS.md` section 5, the domain-independent half of the order-4
Euler-Maclaurin representation the plan uses for `ζ` on the critical line:

    ∫_a^{a+1} g = (g(a) + g(a+1))/2 - (g'(a+1) - g'(a))/12 + ∫_a^{a+1} k g'''',
    0 ≤ k,  ∫_a^{a+1} k = 1/720,

with the quartic kernel `k(t) = (t-a)²(a+1-t)²/24`. One fundamental-theorem step
does all four integrations by parts at once: since `k'''' = 1`, the function
`k g''' - k' g'' + k'' g' - k''' g` has derivative `k g'''' - g`, and at both ends
`k = k' = 0`, `k'' = 1/12`, `k''' = ∓1/2`.

The lab's `ZetaLean/DHTailBound2.lean` proves the order-2 version
(`norm_trapezoid_sub_integral_le`); at `t = 14.13` the order-2 remainder needs 471
terms of the zeta partial sum where this one needs 15 (`sizing.py`).
-/

open intervalIntegral MeasureTheory Complex

namespace HardyFirstZero

/-- The quartic kernel on `[a, a+1]` and its first three derivatives. -/
noncomputable def kq (a t : ℝ) : ℝ := (t - a) ^ 2 * (a + 1 - t) ^ 2 / 24
noncomputable def kq1 (a t : ℝ) : ℝ := (t - a) * (a + 1 - t) * (2 * a + 1 - 2 * t) / 12
noncomputable def kq2 (a t : ℝ) : ℝ := (1 - 6 * (t - a) + 6 * (t - a) ^ 2) / 12
noncomputable def kq3 (a t : ℝ) : ℝ := (t - a) - 1 / 2

lemma hasDerivAt_kq (a t : ℝ) : HasDerivAt (kq a) (kq1 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h := ((h1.fun_pow 2).fun_mul (h2.fun_pow 2)).div_const 24
  unfold kq kq1
  convert h using 1
  push_cast
  ring

lemma hasDerivAt_kq1 (a t : ℝ) : HasDerivAt (kq1 a) (kq2 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h2 : HasDerivAt (fun x : ℝ => a + 1 - x) (-1) t := (hasDerivAt_id' t).const_sub (a + 1)
  have h3 : HasDerivAt (fun x : ℝ => 2 * a + 1 - 2 * x) (-(2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).const_sub (2 * a + 1)
  have h := ((h1.fun_mul h2).fun_mul h3).div_const 12
  unfold kq1 kq2
  convert h using 1
  ring

lemma hasDerivAt_kq2 (a t : ℝ) : HasDerivAt (kq2 a) (kq3 a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
  have h := (((h1.const_mul 6).const_sub 1).fun_add ((h1.fun_pow 2).const_mul 6)).div_const 12
  unfold kq2 kq3
  convert h using 1
  push_cast
  ring

lemma hasDerivAt_kq3 (a t : ℝ) : HasDerivAt (kq3 a) 1 t :=
  ((hasDerivAt_id' t).sub_const a).sub_const (1 / 2 : ℝ)

lemma kq_nonneg (a t : ℝ) : 0 ≤ kq a t := by unfold kq; positivity

lemma integral_kq (a : ℝ) : ∫ t in a..a + 1, kq a t = 1 / 720 := by
  have hQ : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((t - a) ^ 3 / 3 - (t - a) ^ 4 / 2 + (t - a) ^ 5 / 5) / 24) (kq a t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 t := (hasDerivAt_id' t).sub_const a
    have h := ((((h1.fun_pow 3).div_const 3).sub ((h1.fun_pow 4).div_const 2)).add
      ((h1.fun_pow 5).div_const 5)).div_const 24
    convert h using 1
    simp only [kq]; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt hQ
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt).intervalIntegrable _ _)]
  norm_num

/-- **The corrected trapezoid rule.** For a `C⁴` function on `[a, a+1]` whose fourth
derivative is bounded by `M`, the endpoint average corrected by the first
Bernoulli term misses the integral by at most `M/720`. -/
theorem corrected_trapezoid {g g1 g2 g3 g4 : ℝ → ℂ} {a M : ℝ}
    (h0 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g (g1 t) t)
    (h1 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g1 (g2 t) t)
    (h2 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g2 (g3 t) t)
    (h3 : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt g3 (g4 t) t)
    (hc : ContinuousOn g4 (Set.uIcc a (a + 1)))
    (hM : ∀ t ∈ Set.Icc a (a + 1), ‖g4 t‖ ≤ M) :
    ‖(∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)‖
      ≤ M / 720 := by
  have hab : a ≤ a + 1 := by linarith
  have hcg : ContinuousOn g (Set.uIcc a (a + 1)) := fun t ht =>
    (h0 t ht).continuousAt.continuousWithinAt
  have hck : Continuous fun t => ((kq a t : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kq a t).continuousAt)
  -- the one fundamental-theorem step
  have hF : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt
      (fun t => ((kq a t : ℝ) : ℂ) * g3 t - ((kq1 a t : ℝ) : ℂ) * g2 t
        + ((kq2 a t : ℝ) : ℂ) * g1 t - ((kq3 a t : ℝ) : ℂ) * g t)
      (((kq a t : ℝ) : ℂ) * g4 t - g t) t := by
    intro t ht
    have e0 := (hasDerivAt_kq a t).ofReal_comp.mul (h3 t ht)
    have e1 := (hasDerivAt_kq1 a t).ofReal_comp.mul (h2 t ht)
    have e2 := (hasDerivAt_kq2 a t).ofReal_comp.mul (h1 t ht)
    have e3 := (hasDerivAt_kq3 a t).ofReal_comp.mul (h0 t ht)
    convert ((e0.sub e1).add e2).sub e3 using 1
    push_cast
    ring
  have hint : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t - g t) volume a (a + 1) :=
    ((hck.continuousOn.mul hc).sub hcg).intervalIntegrable
  have hftc := integral_eq_sub_of_hasDerivAt hF hint
  have hkg : IntervalIntegrable (fun t => ((kq a t : ℝ) : ℂ) * g4 t) volume a (a + 1) :=
    (hck.continuousOn.mul hc).intervalIntegrable
  rw [integral_sub hkg hcg.intervalIntegrable] at hftc
  have hend : ((kq a (a + 1) : ℝ) : ℂ) = 0 ∧ ((kq1 a (a + 1) : ℝ) : ℂ) = 0
      ∧ ((kq2 a (a + 1) : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a (a + 1) : ℝ) : ℂ) = 1 / 2
      ∧ ((kq a a : ℝ) : ℂ) = 0 ∧ ((kq1 a a : ℝ) : ℂ) = 0
      ∧ ((kq2 a a : ℝ) : ℂ) = 1 / 12 ∧ ((kq3 a a : ℝ) : ℂ) = -1 / 2 := by
    simp only [kq, kq1, kq2, kq3]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hend
  simp only [e1, e2, e3, e4, e5, e6, e7, e8] at hftc
  have hkey : (∫ t in a..a + 1, g t) - ((g a + g (a + 1)) / 2 - (g1 (a + 1) - g1 a) / 12)
      = ∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t := by
    linear_combination (-1 : ℂ) * hftc
  rw [hkey]
  calc ‖∫ t in a..a + 1, ((kq a t : ℝ) : ℂ) * g4 t‖
      ≤ ∫ t in a..a + 1, ‖((kq a t : ℝ) : ℂ) * g4 t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a..a + 1, kq a t * M := by
        refine intervalIntegral.integral_mono_on hab hkg.norm ?_ fun t ht => ?_
        · exact ((continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_kq a t).continuousAt).mul continuous_const).intervalIntegrable _ _
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kq_nonneg a t)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (kq_nonneg a t)
    _ = M / 720 := by
        rw [intervalIntegral.integral_mul_const, integral_kq]
        ring

/-! ### The zeta block -/

/-- The order-4 block on `[x, x+1]`: the integral of `t^{-s}` minus its corrected
trapezoid, in closed form. -/
noncomputable def eBlock (s : ℂ) (x : ℝ) : ℂ :=
  (((x + 1 : ℝ) : ℂ) ^ (1 - s) - ((x : ℝ) : ℂ) ^ (1 - s)) / (1 - s)
    - (((x : ℝ) : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s)) / 2
    - s / 12 * (((x + 1 : ℝ) : ℂ) ^ (-s - 1) - ((x : ℝ) : ℂ) ^ (-s - 1))

/-- `P(s) = s(s+1)(s+2)(s+3)`, the constant of the fourth derivative of `t^{-s}`. -/
noncomputable def P4 (s : ℂ) : ℂ := s * (s + 1) * (s + 2) * (s + 3)

private lemma ne_zero_of_re_neg {r : ℂ} (h : r.re < 0) : r ≠ 0 := by
  rintro rfl; simp at h

/-- **The block bound**: `‖e(s, x)‖ ≤ ‖P(s)‖ x^{-σ-4} / 720` for `x ≥ 1`, `Re s > 0`, `s ≠ 1`. -/
theorem norm_eBlock_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖eBlock s x‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := by
  have hx0 : 0 < x := by linarith
  have hpos : ∀ t ∈ Set.uIcc x (x + 1), 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    linarith [ht.1]
  have r0 : (-s : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r1 : (-s - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r2 : (-s - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have r3 : (-s - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  set g : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  set g1 : ℝ → ℂ := fun t => -s * (t : ℂ) ^ (-s - 1)
  set g2 : ℝ → ℂ := fun t => -s * (-s - 1) * (t : ℂ) ^ (-s - 1 - 1)
  set g3 : ℝ → ℂ := fun t => -s * (-s - 1) * (-s - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1)
  set g4 : ℝ → ℂ := fun t =>
    -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) * (t : ℂ) ^ (-s - 1 - 1 - 1 - 1)
  have d0 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g (g1 t) t := fun t ht =>
    hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r0
  have d1 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g1 (g2 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r1).const_mul (-s)
    convert this using 1; simp only [g2]; ring
  have d2 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g2 (g3 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r2).const_mul (-s * (-s - 1))
    convert this using 1; simp only [g3]; ring
  have d3 : ∀ t ∈ Set.uIcc x (x + 1), HasDerivAt g3 (g4 t) t := fun t ht => by
    have := (hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r3).const_mul
      (-s * (-s - 1) * (-s - 1 - 1))
    convert this using 1; simp only [g4]; ring
  have r4 : (-s - 1 - 1 - 1 - 1 : ℂ) ≠ 0 := ne_zero_of_re_neg (by simp; linarith)
  have hc4 : ContinuousOn g4 (Set.uIcc x (x + 1)) := fun t ht =>
    ((hasDerivAt_ofReal_cpow_const (hpos t ht).ne' r4).continuousAt.const_mul
      _).continuousWithinAt
  have hM : ∀ t ∈ Set.Icc x (x + 1), ‖g4 t‖ ≤ ‖P4 s‖ * x ^ (-s.re - 4) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [g4]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hP : ‖-s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1)‖ = ‖P4 s‖ := by
      rw [show -s * (-s - 1) * (-s - 1 - 1) * (-s - 1 - 1 - 1) = P4 s by unfold P4; ring]
    rw [hP]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hre : (-s - 1 - 1 - 1 - 1).re = -s.re - 4 := by simp; ring
    rw [hre]
    exact Real.rpow_le_rpow_of_nonpos hx0 ht.1 (by linarith)
  have hT := corrected_trapezoid d0 d1 d2 d3 hc4 hM
  -- the integral in closed form
  have h0 : (0 : ℝ) ∉ Set.uIcc x (x + 1) := fun h => (lt_irrefl 0) (hpos 0 h)
  have hI : ∫ t in x..x + 1, g t
      = ((((x + 1 : ℝ) : ℂ) ^ (-s + 1) - ((x : ℝ) : ℂ) ^ (-s + 1)) / (-s + 1)) := by
    simp only [g]
    rw [integral_cpow (Or.inr ⟨fun h => hs1 (by linear_combination -h), h0⟩)]
  have hE : eBlock s x
      = (∫ t in x..x + 1, g t) - ((g x + g (x + 1)) / 2 - (g1 (x + 1) - g1 x) / 12) := by
    rw [hI]
    simp only [eBlock, g, g1]
    rw [show (-s + 1 : ℂ) = 1 - s by ring]
    push_cast
    ring
  rw [hE]
  calc _ ≤ ‖P4 s‖ * x ^ (-s.re - 4) / 720 := hT
    _ = _ := rfl

/-! ### The representation where everything converges: `Re s > 2` -/

/-- The block at a natural point, written with natural-number casts. -/
lemma eBlock_nat (s : ℂ) (n : ℕ) :
    eBlock s (n : ℝ)
      = (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)
        - ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((n + 1 : ℕ) : ℂ) ^ (-s - 1) - (n : ℂ) ^ (-s - 1)) := by
  simp only [eBlock]
  push_cast
  ring

/-- The shifted Dirichlet series `Σ_k (k + N)^{-w}`, for `Re w > 1`. -/
lemma hasSum_shift {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have h : HasSum (fun n : ℕ => (n : ℂ) ^ (-w)) (riemannZeta w) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hw]
    convert hsum.hasSum using 1
    funext n; rw [Complex.cpow_neg, one_div]
  exact (hasSum_nat_add_iff' N).mpr h

/-- The same series with one more shift. -/
lemma hasSum_shift_succ {w : ℂ} (hw : 1 < w.re) (N : ℕ) :
    HasSum (fun k : ℕ => ((k + 1 + N : ℕ) : ℂ) ^ (-w))
      (riemannZeta w - ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w) - (N : ℂ) ^ (-w)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_shift hw N)
  simpa [Finset.sum_range_one, add_comm, add_left_comm, add_assoc] using h

/-- **The order-4 representation on `Re s > 2`**, by absolute convergence. -/
theorem zeta_em4_of_two_lt {s : ℂ} (hs : 2 < s.re) (N : ℕ) :
    riemannZeta s
      = ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
        - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h1s : (1 - s : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hA := hasSum_shift (w := s) (by linarith) N
  have hA1 := hasSum_shift_succ (w := s) (by linarith) N
  have hC := hasSum_shift (w := s - 1) (by simp; linarith) N
  have hC1 := hasSum_shift_succ (w := s - 1) (by simp; linarith) N
  have hD := hasSum_shift (w := s + 1) (by simp; linarith) N
  have hD1 := hasSum_shift_succ (w := s + 1) (by simp; linarith) N
  have hE := (((hC1.sub hC).div_const (1 - s)).sub ((hA.add hA1).div_const 2)).sub
    ((hD1.sub hD).mul_left (s / 12))
  have hfun : (fun k : ℕ => eBlock s ((k + N : ℕ) : ℝ))
      = fun k : ℕ =>
        (((k + 1 + N : ℕ) : ℂ) ^ (-(s - 1)) - ((k + N : ℕ) : ℂ) ^ (-(s - 1))) / (1 - s)
        - (((k + N : ℕ) : ℂ) ^ (-s) + ((k + 1 + N : ℕ) : ℂ) ^ (-s)) / 2
        - s / 12 * (((k + 1 + N : ℕ) : ℂ) ^ (-(s + 1)) - ((k + N : ℕ) : ℂ) ^ (-(s + 1))) := by
    funext k
    rw [eBlock_nat]
    have e1 : (k + N + 1 : ℕ) = k + 1 + N := by omega
    rw [e1, show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  rw [← hfun] at hE
  rw [hE.tsum_eq]
  rw [show (-(s - 1) : ℂ) = 1 - s by ring, show (-(s + 1) : ℂ) = -s - 1 by ring]
  field_simp
  ring

/-! ### Continuation to the quarter plane `Re s > 0, Im s > 0` -/

/-- The right side of the representation, as a function of `s`. -/
noncomputable def emRHS (N : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
    + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
    - ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)

/-- The open quarter plane; it contains the critical line above the axis and
avoids the pole at `1`. -/
def QP : Set ℂ := {z | 0 < z.re ∧ 0 < z.im}

lemma isOpen_QP : IsOpen QP := by
  change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | 0 < z.im})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)

lemma convex_QP : Convex ℝ QP := by
  have hre : IsLinearMap ℝ (fun z : ℂ => z.re) :=
    ⟨fun x y => Complex.add_re x y, fun c x => by simp [Complex.real_smul, Complex.mul_re]⟩
  have him : IsLinearMap ℝ (fun z : ℂ => z.im) :=
    ⟨fun x y => Complex.add_im x y, fun c x => by simp [Complex.real_smul, Complex.mul_im]⟩
  exact (convex_halfSpace_gt hre 0).inter (convex_halfSpace_gt him 0)

lemma ne_one_of_QP {z : ℂ} (hz : z ∈ QP) : z ≠ 1 := by
  rintro rfl; simp [QP] at hz

lemma differentiableAt_eBlock {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w => eBlock w x) s := by
  have hb0 : ((x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb1 : ((x + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hl : DifferentiableAt ℂ (fun w : ℂ => 1 - w) s :=
    (differentiableAt_const _).sub differentiableAt_id
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hn1 : DifferentiableAt ℂ (fun w : ℂ => -w - 1) s := hn.sub (differentiableAt_const _)
  unfold eBlock
  refine (((hl.const_cpow (Or.inl hb1)).sub (hl.const_cpow (Or.inl hb0))).div hl
    (sub_ne_zero.mpr (Ne.symm hs))).sub
    (((hn.const_cpow (Or.inl hb0)).add (hn.const_cpow (Or.inl hb1))).div_const 2) |>.sub
    ((differentiableAt_id.div_const 12).mul
      ((hn1.const_cpow (Or.inl hb1)).sub (hn1.const_cpow (Or.inl hb0))))

private lemma summable_shift_rpow {p : ℝ} (hp : 1 < p) (N : ℕ) :
    Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) := by
  have hbase : Summable (fun k : ℕ => ((k : ℝ)) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ)) ^ (-p)) N).mpr hbase |>.congr
    fun k => by push_cast; ring_nf

lemma differentiableOn_tail {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) QP := by
  intro s₀ hs₀
  obtain ⟨hre0, him0⟩ := hs₀
  set δ : ℝ := min s₀.re s₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδre : δ ≤ s₀.re / 2 := by rw [hδ]; linarith [min_le_left s₀.re s₀.im]
  have hδim : δ ≤ s₀.im / 2 := by rw [hδ]; linarith [min_le_right s₀.re s₀.im]
  have hball : ∀ w ∈ Metric.ball s₀ δ, s₀.re / 2 ≤ w.re ∧ 0 < w.im ∧ ‖w‖ ≤ ‖s₀‖ + δ := by
    intro w hw
    have hd : ‖w - s₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - s₀)
    have h2 := Complex.abs_im_le_norm (w - s₀)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    refine ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1], ?_⟩
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + δ := by linarith
  set R : ℝ := ‖s₀‖ + δ + 3 with hR
  have hsub : Metric.ball s₀ δ ⊆ QP := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hball w hw
    exact ⟨by linarith, h2⟩
  have hu : Summable (fun k : ℕ => R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720) :=
    ((summable_shift_rpow (p := s₀.re / 2 + 4) (by linarith) N).mul_left (R ^ 4)).div_const 720
  have hF_le : ∀ (k : ℕ) (w : ℂ), w ∈ Metric.ball s₀ δ →
      ‖eBlock w ((k + N : ℕ) : ℝ)‖ ≤ R ^ 4 * (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) / 720 := by
    intro k w hw
    obtain ⟨h1, h2, h3⟩ := hball w hw
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by
      have : 1 ≤ k + N := by omega
      exact_mod_cast this
    refine (norm_eBlock_le (by linarith) (ne_one_of_QP (hsub hw)) hx1).trans ?_
    have hP : ‖P4 w‖ ≤ R ^ 4 := by
      unfold P4
      have e1 : ‖w + 1‖ ≤ R := by
        calc ‖w + 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e2 : ‖w + 2‖ ≤ R := by
        calc ‖w + 2‖ ≤ ‖w‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e3 : ‖w + 3‖ ≤ R := by
        calc ‖w + 3‖ ≤ ‖w‖ + ‖(3 : ℂ)‖ := norm_add_le _ _
          _ ≤ R := by simp; linarith
      have e0 : ‖w‖ ≤ R := by linarith
      rw [norm_mul, norm_mul, norm_mul]
      calc ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ ≤ R * R * R * R := by gcongr
        _ = R ^ 4 := by ring
    have hpow : (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) ≤ (((k + N : ℕ) : ℝ)) ^ (-(s₀.re / 2 + 4)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hnn : 0 ≤ (((k + N : ℕ) : ℝ)) ^ (-w.re - 4) := Real.rpow_nonneg (by linarith) _
    have := mul_le_mul hP hpow hnn (by positivity)
    linarith
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (fun w => eBlock w ((k + N : ℕ) : ℝ)) (Metric.ball s₀ δ) :=
    fun k w hw => (differentiableAt_eBlock (by
      have : 1 ≤ k + N := by omega
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one this))
      (ne_one_of_QP (hsub hw))).differentiableWithinAt
  have hD := differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hF_le
  exact (hD.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ0))).differentiableWithinAt

lemma differentiableOn_emRHS {N : ℕ} (hN : 1 ≤ N) : DifferentiableOn ℂ (emRHS N) QP := by
  intro s hs
  have hs0 : s ≠ 0 := by rintro rfl; simp [QP] at hs
  have hs1 := ne_one_of_QP hs
  have hn : DifferentiableAt ℂ (fun w : ℂ => -w) s := differentiableAt_id.neg
  have hsum : DifferentiableAt ℂ (fun w => ∑ i ∈ Finset.range N, (i : ℂ) ^ (-w)) s :=
    DifferentiableAt.fun_sum fun i _ => hn.const_cpow (Or.inr (neg_ne_zero.mpr hs0))
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (1 - w) / (w - 1)) s :=
    (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hNne)).div
      (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hs1)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ) ^ (-w) / 2) s :=
    (hn.const_cpow (Or.inl hNne)).div_const 2
  have h4 : DifferentiableAt ℂ (fun w : ℂ => w / 12 * (N : ℂ) ^ (-w - 1)) s :=
    (differentiableAt_id.div_const 12).mul
      ((hn.sub (differentiableAt_const _)).const_cpow (Or.inl hNne))
  have h5 : DifferentiableAt ℂ (fun s => ∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)) s :=
    (differentiableOn_tail hN).differentiableAt (isOpen_QP.mem_nhds hs)
  exact ((((hsum.add h2).add h3).add h4).sub h5).differentiableWithinAt

/-- **The order-4 representation on the quarter plane**, by the identity theorem. -/
theorem zeta_em4 {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 1 ≤ N) : riemannZeta s = emRHS N s := by
  have hzd : DifferentiableOn ℂ riemannZeta QP := fun z hz =>
    (differentiableAt_riemannZeta (ne_one_of_QP hz)).differentiableWithinAt
  have hz : AnalyticOnNhd ℂ riemannZeta QP := hzd.analyticOnNhd isOpen_QP
  have he : AnalyticOnNhd ℂ (emRHS N) QP := (differentiableOn_emRHS hN).analyticOnNhd isOpen_QP
  have hmem : (3 + I : ℂ) ∈ QP := by simp [QP]
  have hev : riemannZeta =ᶠ[nhds (3 + I : ℂ)] emRHS N := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp; norm_num)) fun z hz => ?_
    exact zeta_em4_of_two_lt hz N
  exact hz.eqOn_of_preconnected_of_eventuallyEq he convex_QP.isPreconnected hmem hev hs

/-! ### The tail, by the integral test -/

theorem norm_tail_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 2 ≤ N) :
    ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  set p : ℝ := s.re + 4 with hp
  have hsumb : Summable (fun k : ℕ => (((k + N : ℕ) : ℝ)) ^ (-p)) :=
    summable_shift_rpow (by linarith) N
  have hb : ∀ k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := by
    intro k
    have hx1 : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + N)
    have := norm_eBlock_le hs hs1 hx1
    rwa [show -s.re - 4 = -p by rw [hp]; ring] at this
  have hg : Summable (fun k : ℕ => ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720) :=
    (hsumb.mul_left _).div_const _
  have hnorm : Summable (fun k : ℕ => ‖eBlock s ((k + N : ℕ) : ℝ)‖) :=
    hg.of_nonneg_of_le (fun k => norm_nonneg _) hb
  have hKR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Set.Ici ((N - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hKR hx) hxy (by linarith)
  have hintg : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-p)) (Set.Ioi ((N - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hKR
  have hnonneg : ∀ t ∈ Set.Ioi ((N - 1 : ℕ) : ℝ), 0 ≤ (fun t : ℝ => t ^ (-p)) t := fun t ht =>
    Real.rpow_nonneg (le_of_lt (lt_of_le_of_lt hKR.le ht)) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (N - 1) hanti hintg hnonneg
  have hidx : ∀ n : ℕ, n + (N - 1) + 1 = n + N := fun n => by omega
  simp only [hidx] at htail
  have hint : ∫ t in Set.Ioi ((N - 1 : ℕ) : ℝ), t ^ (-p)
      = ((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) hKR, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
      show -p + 1 = -(s.re + 3) by rw [hp]; ring, neg_div_neg_eq]
    congr 1
    ring_nf
  rw [hint] at htail
  calc ‖∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ)‖
      ≤ ∑' k : ℕ, ‖eBlock s ((k + N : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, ‖P4 s‖ * (((k + N : ℕ) : ℝ)) ^ (-p) / 720 := hnorm.tsum_le_tsum hb hg
    _ = ‖P4 s‖ * (∑' k : ℕ, (((k + N : ℕ) : ℝ)) ^ (-p)) / 720 := by
        rw [tsum_div_const, tsum_mul_left]
    _ ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
        gcongr

/-- **The order-4 Euler-Maclaurin remainder for zeta**, on the quarter plane:
for `Re s > 0`, `Im s > 0` and `N ≥ 2`,

    ‖ζ(s) - (Σ_{n<N} n^{-s} + N^{1-s}/(s-1) + N^{-s}/2 + s N^{-s-1}/12)‖
      ≤ ‖s(s+1)(s+2)(s+3)‖ (N-1)^{-σ-3} / (720 (σ+3)). -/
theorem zeta_em4_error {s : ℂ} (hs : s ∈ QP) {N : ℕ} (hN : 2 ≤ N) :
    ‖riemannZeta s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))‖
      ≤ ‖P4 s‖ * (((N : ℝ) - 1) ^ (-s.re - 3) / (s.re + 3)) / 720 := by
  rw [zeta_em4 hs (N := N) (by omega)]
  have h : emRHS N s - (∑ i ∈ Finset.range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))
      = -∑' k : ℕ, eBlock s ((k + N : ℕ) : ℝ) := by
    unfold emRHS; ring
  rw [h, norm_neg]
  exact norm_tail_le hs.1 (ne_one_of_QP hs) hN

end HardyFirstZero

end ZetaCertificateFile18

/- Source module ZetaLean.Rigor. -/
section ZetaCertificateFile19

/-!
# Certified Interval Evaluation

Exact rational interval arithmetic with kernel-checked soundness. This is the
Lean analogue of `zeta/rigor.py`'s ball arithmetic: every operation returns an
interval **together with a proved containment lemma**, so a chain of
operations carries its enclosure by construction and nothing is ever silently
upgraded to a certificate.

Two layers:

* `Interval`: closed rational intervals `[lo, hi]` regarded as sets of reals
  via `Interval.contains`, with sound `exact` / `add` / `neg` / `sub` / `mul`.
* `ComplexInterval`: axis-aligned rational rectangles in `ℂ`, componentwise
  on `re` / `im`, with the complex product routed through the real layer via
  `Complex.mul_re` / `Complex.mul_im`.

The only genuinely mathematical step is interval multiplication: the product
of `a ∈ [xl, xu]` and `b ∈ [yl, yu]` is bounded by the four corner products,
in every sign configuration. That is `mul_corners_le` / `le_mul_corners`
below, proved once over `ℝ` and reused by both layers.

Supports Rung 3 Phase B (rigorous evaluation of Dirichlet partial sums for
the Davenport–Heilbronn certificate, `ZetaLean/DirichletEval.lean`).
-/

namespace ZetaLean

/-- Lower corner bound: if `a ∈ [xl, xu]` and `b ∈ [yl, yu]` then `a * b` is
at least the smallest of the four corner products. -/
theorem mul_corners_le {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    min (min (xl * yl) (xl * yu)) (min (xu * yl) (xu * yu)) ≤ a * b := by
  rcases le_total 0 b with hb | hb
  · -- 0 ≤ b: a * b ≥ xl * b, and xl * b is over a corner of the xl row
    refine le_trans (le_trans (min_le_left _ _) ?_)
      (mul_le_mul_of_nonneg_right hx1 hb)
    rcases le_total 0 xl with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h)
  · -- b ≤ 0: a * b ≥ xu * b, and xu * b is over a corner of the xu row
    refine le_trans (le_trans (min_le_right _ _) ?_)
      (mul_le_mul_of_nonpos_right hx2 hb)
    rcases le_total 0 xu with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy1 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy2 h)

/-- Upper corner bound: if `a ∈ [xl, xu]` and `b ∈ [yl, yu]` then `a * b` is
at most the largest of the four corner products. -/
theorem le_mul_corners {a b xl xu yl yu : ℝ}
    (hx1 : xl ≤ a) (hx2 : a ≤ xu) (hy1 : yl ≤ b) (hy2 : b ≤ yu) :
    a * b ≤ max (max (xl * yl) (xl * yu)) (max (xu * yl) (xu * yu)) := by
  rcases le_total 0 b with hb | hb
  · -- 0 ≤ b: a * b ≤ xu * b, bounded by a corner of the xu row
    refine le_trans (mul_le_mul_of_nonneg_right hx2 hb)
      (le_trans ?_ (le_max_right _ _))
    rcases le_total 0 xu with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)
  · -- b ≤ 0: a * b ≤ xl * b, bounded by a corner of the xl row
    refine le_trans (mul_le_mul_of_nonpos_right hx1 hb)
      (le_trans ?_ (le_max_left _ _))
    rcases le_total 0 xl with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hy2 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hy1 h) (le_max_left _ _)

/-- A closed rational interval `[lo, hi]`, the certified enclosure primitive. -/
structure Interval where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi
  deriving Repr, DecidableEq

namespace Interval

/-- The set of reals an interval encloses. -/
def contains (x : Interval) (r : ℝ) : Prop :=
  (x.lo : ℝ) ≤ r ∧ r ≤ (x.hi : ℝ)

/-- The degenerate interval `[q, q]`. -/
def exact (q : ℚ) : Interval :=
  { lo := q, hi := q, le := le_refl q }

theorem contains_exact (q : ℚ) : (exact q).contains (q : ℝ) :=
  ⟨le_refl _, le_refl _⟩

def add (x y : Interval) : Interval :=
  { lo := x.lo + y.lo,
    hi := x.hi + y.hi,
    le := add_le_add x.le y.le }

theorem contains_add {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.add y).contains (a + b) := by
  refine ⟨?_, ?_⟩ <;> simp only [add] <;> push_cast
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

def neg (x : Interval) : Interval :=
  { lo := -x.hi,
    hi := -x.lo,
    le := neg_le_neg x.le }

theorem contains_neg {x : Interval} {a : ℝ}
    (hx : x.contains a) : x.neg.contains (-a) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg] <;> push_cast
  · exact neg_le_neg hx.2
  · exact neg_le_neg hx.1

def sub (x y : Interval) : Interval :=
  x.add y.neg

theorem contains_sub {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.sub y).contains (a - b) :=
  sub_eq_add_neg a b ▸ contains_add hx (contains_neg hy)

/-- Interval product: the enclosure is the min/max of the four corner
products, which is sound in every sign configuration (`mul_corners_le`,
`le_mul_corners`). -/
def mul (x y : Interval) : Interval :=
  { lo := min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)),
    hi := max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi)),
    le := le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) }

theorem contains_mul {x y : Interval} {a b : ℝ}
    (hx : x.contains a) (hy : y.contains b) : (x.mul y).contains (a * b) := by
  refine ⟨?_, ?_⟩ <;> simp only [mul] <;> push_cast
  · exact mul_corners_le hx.1 hx.2 hy.1 hy.2
  · exact le_mul_corners hx.1 hx.2 hy.1 hy.2

end Interval

/-- An axis-aligned rational rectangle in `ℂ`: certified enclosures for the
real and imaginary parts. -/
structure ComplexInterval where
  re : Interval
  im : Interval
  deriving Repr, DecidableEq

namespace ComplexInterval

/-- The set of complex numbers a rectangle encloses. -/
def contains (x : ComplexInterval) (z : ℂ) : Prop :=
  x.re.contains z.re ∧ x.im.contains z.im

/-- The degenerate rectangle `{q + r*I}`. -/
def exact (q r : ℚ) : ComplexInterval :=
  { re := Interval.exact q, im := Interval.exact r }

theorem contains_exact (q r : ℚ) :
    (exact q r).contains ⟨(q : ℝ), (r : ℝ)⟩ :=
  ⟨Interval.contains_exact q, Interval.contains_exact r⟩

theorem contains_zero : (exact 0 0).contains 0 := by
  constructor <;> simp [exact, Interval.contains, Interval.exact]

def add (x y : ComplexInterval) : ComplexInterval :=
  { re := x.re.add y.re, im := x.im.add y.im }

theorem contains_add {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.add y).contains (z + w) :=
  ⟨Interval.contains_add hx.1 hy.1, Interval.contains_add hx.2 hy.2⟩

def neg (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.neg, im := x.im.neg }

theorem contains_neg {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) : x.neg.contains (-z) :=
  ⟨Interval.contains_neg hx.1, Interval.contains_neg hx.2⟩

def sub (x y : ComplexInterval) : ComplexInterval :=
  { re := x.re.sub y.re, im := x.im.sub y.im }

theorem contains_sub {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.sub y).contains (z - w) :=
  ⟨Interval.contains_sub hx.1 hy.1, Interval.contains_sub hx.2 hy.2⟩

/-- Complex product, routed through the real layer:
`(z*w).re = z.re*w.re − z.im*w.im` and `(z*w).im = z.re*w.im + z.im*w.re`. -/
def mul (x y : ComplexInterval) : ComplexInterval :=
  { re := (x.re.mul y.re).sub (x.im.mul y.im),
    im := (x.re.mul y.im).add (x.im.mul y.re) }

theorem contains_mul {x y : ComplexInterval} {z w : ℂ}
    (hx : x.contains z) (hy : y.contains w) : (x.mul y).contains (z * w) := by
  refine ⟨?_, ?_⟩
  · have h := Interval.contains_sub
      (Interval.contains_mul hx.1 hy.1) (Interval.contains_mul hx.2 hy.2)
    simpa [mul, Complex.mul_re] using h
  · have h := Interval.contains_add
      (Interval.contains_mul hx.1 hy.2) (Interval.contains_mul hx.2 hy.1)
    simpa [mul, Complex.mul_im] using h

end ComplexInterval

end ZetaLean

end ZetaCertificateFile19

/- Source module ZetaLean.IntervalExp. -/
section ZetaCertificateFile20

/-!
# Certified interval `exp` and `log`

The first stone of rung 3's numeric half.  `ZetaLean/DHZeroCriterion.lean`
reduced the Davenport-Heilbronn theorem to two interval inequalities about
`DH`; discharging them inside the kernel requires evaluating terms
`n^{-s} = exp(-s·log n)` with certified enclosures.  This file supplies the
real elementary functions that evaluation is made of, on the `Interval`
layer of `ZetaLean/Rigor.lean`:

* `Interval.exp1`, certified `exp` on intervals inside `[-1, 1]`: Taylor
  partial sums at the rational endpoints, inflated by the Lagrange remainder
  of Mathlib's `Real.exp_bound`, tightened by monotonicity (endpoints
  suffice; no interval Taylor needed).
* `Interval.expI`: `exp` on intervals inside `[-2^k, 2^k]`, by `k`
  halvings and certified squarings (`exp t = exp(t/2)²`).
* `Interval.log1`: certified `log` on intervals inside `(0, 2)`, from the
  alternating series bound `Real.abs_log_sub_add_sum_range_le`, again
  tightened by monotonicity.
* `Interval.log2I`: an enclosure of `log 2 = -log(1/2)`, the anchor for
  extending `log1` to all positive rationals by binary reduction
  (`log q = k·log 2 + log(q/2^k)`, future work).

Every operation returns an interval together with a containment theorem; the
smoke tests at the bottom (`exp_one_gt`, …) kernel-check concrete digits of
`e` and `log 2` end-to-end, which is the point: the same pipeline, pointed
at `DH`, is what will eventually discharge the two hypotheses of
`davenport_heilbronn_of_certified_disk`.
-/

namespace ZetaLean.Interval

open Finset

/-! ### Certified `exp` on `[-1, 1]` -/

/-- Rational Taylor partial sum of `exp`. -/
def expSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ i / i.factorial

/-- Rational Lagrange remainder bound, matching `Real.exp_bound`. -/
def expRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ n * ((n + 1) / (n.factorial * n))

private lemma expSum_cast (n : ℕ) (q : ℚ) :
    ((expSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ i / i.factorial := by
  unfold expSum
  push_cast
  rfl

private lemma expRem_cast (n : ℕ) (q : ℚ) :
    ((expRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ n * ((n + 1) / (n.factorial * n)) := by
  unfold expRem
  push_cast
  rfl

/-- Taylor lower bound for `exp` at a rational point. -/
theorem exp_lower {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    ((expSum n q - expRem n q : ℚ) : ℝ) ≤ Real.exp q := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Taylor upper bound for `exp` at a rational point. -/
theorem exp_upper {n : ℕ} (hn : 0 < n) {q : ℚ} (hq : |q| ≤ 1) :
    Real.exp q ≤ ((expSum n q + expRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have h := Real.exp_bound hq' hn
  have h1 := (abs_sub_le_iff.mp h).1
  have h2 := (abs_sub_le_iff.mp h).2
  push_cast
  rw [expSum_cast, expRem_cast]
  have hsucc : (n.succ : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hsucc] at h1 h2
  linarith

/-- Certified `exp` on an interval inside `[-1, 1]`: Taylor at the two
endpoints plus monotonicity.  The `max` in `hi` only discharges the
`lo ≤ hi` obligation; soundness never routes through it. -/
def exp1 (n : ℕ) (x : Interval) : Interval :=
  { lo := expSum n x.lo - expRem n x.lo,
    hi := max (expSum n x.hi + expRem n x.hi) (expSum n x.lo - expRem n x.lo),
    le := le_max_right _ _ }

theorem contains_exp1 {n : ℕ} (hn : 0 < n) {x : Interval} {t : ℝ}
    (hx : x.contains t) (hlo : -1 ≤ x.lo) (hhi : x.hi ≤ 1) :
    (exp1 n x).contains (Real.exp t) := by
  have hqlo : |x.lo| ≤ 1 := abs_le.mpr ⟨hlo, x.le.trans hhi⟩
  have hqhi : |x.hi| ≤ 1 := abs_le.mpr ⟨hlo.trans x.le, hhi⟩
  refine ⟨?_, ?_⟩
  · exact (exp_lower hn hqlo).trans (Real.exp_le_exp.mpr hx.1)
  · have h2 : Real.exp t ≤ ((expSum n x.hi + expRem n x.hi : ℚ) : ℝ) :=
      (Real.exp_le_exp.mpr hx.2).trans (exp_upper hn hqhi)
    refine h2.trans ?_
    change ((expSum n x.hi + expRem n x.hi : ℚ) : ℝ) ≤ ((exp1 n x).hi : ℝ)
    rw [exp1, Rat.cast_max]
    exact le_max_left _ _

/-! ### Range extension by halving and squaring -/

/-- Exact halving (tighter than routing through `mul`). -/
def halve (x : Interval) : Interval :=
  { lo := x.lo / 2, hi := x.hi / 2,
    le := by have := x.le; linarith }

theorem contains_halve {x : Interval} {t : ℝ} (hx : x.contains t) :
    x.halve.contains (t / 2) := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨?_, ?_⟩ <;> simp only [halve] <;> push_cast <;> linarith

/-- Certified `exp` on an interval inside `[-2^k, 2^k]`: halve `k` times
into `[-1, 1]`, take `exp1`, square back up (`exp t = exp(t/2)²`). -/
def expI (n : ℕ) : ℕ → Interval → Interval
  | 0, x => exp1 n x
  | k + 1, x =>
    let y := expI n k x.halve
    y.mul y

theorem contains_expI (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : Interval) (t : ℝ), x.contains t →
      -(2 ^ k : ℚ) ≤ x.lo → x.hi ≤ (2 ^ k : ℚ) →
      (expI n k x).contains (Real.exp t)
  | 0, x, t, hx, hlo, hhi => by
    refine contains_exp1 hn hx ?_ ?_
    · simpa using hlo
    · simpa using hhi
  | k + 1, x, t, hx, hlo, hhi => by
    rw [pow_succ] at hlo hhi
    have hy : (expI n k x.halve).contains (Real.exp (t / 2)) := by
      refine contains_expI n hn k x.halve (t / 2) (contains_halve hx) ?_ ?_
      · simp only [halve]; linarith
      · simp only [halve]; linarith
    have hmul := Interval.contains_mul hy hy
    rw [show Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t by
      rw [← Real.exp_add]; ring_nf] at hmul
    exact hmul

/-! ### Certified `log` on `(0, 2)` -/

/-- Rational partial sum of the series for `-log(1-q)`. -/
def logSum (n : ℕ) (q : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, q ^ (i + 1) / (i + 1)

/-- Rational tail bound, matching `Real.abs_log_sub_add_sum_range_le`. -/
def logRem (n : ℕ) (q : ℚ) : ℚ :=
  |q| ^ (n + 1) / (1 - |q|)

private lemma logSum_cast (n : ℕ) (q : ℚ) :
    ((logSum n q : ℚ) : ℝ) = ∑ i ∈ Finset.range n, (q : ℝ) ^ (i + 1) / (i + 1) := by
  unfold logSum
  push_cast
  rfl

private lemma logRem_cast (n : ℕ) (q : ℚ) :
    ((logRem n q : ℚ) : ℝ) = |(q : ℝ)| ^ (n + 1) / (1 - |(q : ℝ)|) := by
  unfold logRem
  push_cast
  rfl

/-- Series lower bound for `log (1 - q)` at a rational point. -/
theorem log_one_sub_lower {n : ℕ} {q : ℚ} (hq : |q| < 1) :
    ((-logSum n q - logRem n q : ℚ) : ℝ) ≤ Real.log (1 - q) := by
  have hq' : |(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hq' n
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  push_cast
  rw [logSum_cast, logRem_cast]
  linarith

/-- Series upper bound for `log (1 - q)` at a rational point. -/
theorem log_one_sub_upper {n : ℕ} {q : ℚ} (hq : |q| < 1) :
    Real.log (1 - q) ≤ ((-logSum n q + logRem n q : ℚ) : ℝ) := by
  have hq' : |(q : ℝ)| < 1 := by exact_mod_cast hq
  have h := Real.abs_log_sub_add_sum_range_le hq' n
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  push_cast
  rw [logSum_cast, logRem_cast]
  linarith

/-- Certified `log` on an interval inside `(0, 2)`: the series for
`log(1-x)` at the endpoints `x = 1 - lo`, `x = 1 - hi`, plus monotonicity. -/
def log1 (n : ℕ) (x : Interval) : Interval :=
  { lo := -logSum n (1 - x.lo) - logRem n (1 - x.lo),
    hi := max (-logSum n (1 - x.hi) + logRem n (1 - x.hi))
      (-logSum n (1 - x.lo) - logRem n (1 - x.lo)),
    le := le_max_right _ _ }

theorem contains_log1 {n : ℕ} {x : Interval} {t : ℝ}
    (hx : x.contains t) (hlo : 0 < x.lo) (hhi : x.hi < 2) :
    (log1 n x).contains (Real.log t) := by
  have hlo2 : x.lo < 2 := lt_of_le_of_lt x.le hhi
  have hhi0 : 0 < x.hi := lt_of_lt_of_le hlo x.le
  have hq1 : |(1 - x.lo : ℚ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hq2 : |(1 - x.hi : ℚ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by exact_mod_cast hlo) hx.1
  have hxlo : (0 : ℝ) < (x.lo : ℝ) := by exact_mod_cast hlo
  have hxhi : (0 : ℝ) < (x.hi : ℝ) := by exact_mod_cast hhi0
  have hcast_lo : (1 : ℝ) - ((1 - x.lo : ℚ) : ℝ) = (x.lo : ℝ) := by push_cast; ring
  have hcast_hi : (1 : ℝ) - ((1 - x.hi : ℚ) : ℝ) = (x.hi : ℝ) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · have h1 := log_one_sub_lower (n := n) hq1
    rw [hcast_lo] at h1
    exact h1.trans ((Real.log_le_log_iff hxlo ht0).mpr hx.1)
  · have h2 := log_one_sub_upper (n := n) hq2
    rw [hcast_hi] at h2
    have h3 : Real.log t ≤ ((-logSum n (1 - x.hi) + logRem n (1 - x.hi) : ℚ) : ℝ) :=
      ((Real.log_le_log_iff ht0 hxhi).mpr hx.2).trans h2
    refine h3.trans ?_
    change _ ≤ (((log1 n x).hi : ℚ) : ℝ)
    rw [log1, Rat.cast_max]
    exact le_max_left _ _

/-- An enclosure of `log 2 = -log(1/2)`. -/
def log2I (n : ℕ) : Interval :=
  (log1 n (Interval.exact (1 / 2))).neg

theorem contains_log2I (n : ℕ) : (log2I n).contains (Real.log 2) := by
  have h := contains_log1 (n := n) (Interval.contains_exact (1 / 2))
    (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  have h2 := Interval.contains_neg h
  rw [show -Real.log ((1 / 2 : ℚ) : ℝ) = Real.log 2 by
    rw [← Real.log_inv]; norm_num] at h2
  exact h2

/-! ### `log` of any positive rational -/

/-- Certified `log q` for a positive rational, by the binary reduction the
module docstring promised: `log q = k·log 2 + log (q / 2^k)`, with the second
summand landed in the domain of `log1`.  The caller picks `k`;
`contains_logQ` demands exactly the side conditions that make the choice
correct, and both are `norm_num`-decidable at any concrete call site. -/
def logQ (n k : ℕ) (q : ℚ) : Interval :=
  ((Interval.exact (k : ℚ)).mul (log2I n)).add (log1 n (Interval.exact (q / 2 ^ k)))

theorem contains_logQ {n k : ℕ} {q : ℚ} (h0 : 0 < q / 2 ^ k) (h2 : q / 2 ^ k < 2) :
    (logQ n k q).contains (Real.log q) := by
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have hq0 : (0 : ℚ) < q := by
    have := mul_pos h0 h2k
    rwa [div_mul_cancel₀ _ h2k.ne'] at this
  have hid : Real.log q = (k : ℝ) * Real.log 2 + Real.log ((q : ℝ) / 2 ^ k) := by
    rw [Real.log_div (by exact_mod_cast hq0.ne') (by positivity), Real.log_pow]
    ring
  have hA := Interval.contains_mul (Interval.contains_exact (k : ℚ)) (contains_log2I n)
  have hB := contains_log1 (n := n) (Interval.contains_exact (q / 2 ^ k)) h0 h2
  have hC := Interval.contains_add hA hB
  have hcast : ((q / 2 ^ k : ℚ) : ℝ) = (q : ℝ) / 2 ^ k := by push_cast; ring
  rw [hcast] at hC
  rw [hid, show ((k : ℝ)) = (((k : ℚ) : ℝ)) by push_cast; rfl]
  exact hC

/-! ### Smoke tests: kernel-checked digits of `e` and `log 2`

These are the end-to-end proof that the pipeline computes: the same
machinery, pointed at `DH`'s Dirichlet terms, is what will discharge the
hypotheses of `davenport_heilbronn_of_certified_disk`. -/

theorem exp_one_gt : (2.71828 : ℝ) < Real.exp 1 := by
  obtain ⟨h1, -⟩ := contains_exp1 (n := 10) (by norm_num) (x := Interval.exact 1)
    (Interval.contains_exact 1) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  push_cast at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [exp1, Interval.exact, expSum, expRem, Finset.sum_range_succ, Nat.factorial]

theorem exp_one_lt : Real.exp 1 < (2.71829 : ℝ) := by
  obtain ⟨-, h2⟩ := contains_exp1 (n := 10) (by norm_num) (x := Interval.exact 1)
    (Interval.contains_exact 1) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  push_cast at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [exp1, Interval.exact, expSum, expRem, Finset.sum_range_succ, Nat.factorial]

theorem exp_four_lt : Real.exp 4 < (54.6 : ℝ) := by
  have h := contains_expI 8 (by norm_num) 2 (Interval.exact 4) ((4 : ℚ) : ℝ)
    (Interval.contains_exact 4) (by norm_num [Interval.exact]) (by norm_num [Interval.exact])
  obtain ⟨-, h2⟩ := h
  push_cast at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expI, exp1, halve, Interval.exact, Interval.mul, expSum, expRem,
    Finset.sum_range_succ, Nat.factorial]

theorem log_two_gt : (0.6931 : ℝ) < Real.log 2 := by
  obtain ⟨h1, -⟩ := contains_log2I 20
  refine lt_of_lt_of_le ?_ h1
  norm_num [log2I, log1, Interval.exact, Interval.neg, logSum, logRem,
    Finset.sum_range_succ]

theorem log_two_lt : Real.log 2 < (0.6932 : ℝ) := by
  obtain ⟨-, h2⟩ := contains_log2I 20
  refine lt_of_le_of_lt h2 ?_
  norm_num [log2I, log1, Interval.exact, Interval.neg, logSum, logRem,
    Finset.sum_range_succ]

theorem log_ten_gt : (2.30257 : ℝ) < Real.log 10 := by
  obtain ⟨h1, -⟩ := contains_logQ (n := 20) (k := 3) (q := 10)
    (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h1
  norm_num [logQ, log2I, log1, Interval.exact, Interval.neg, Interval.mul,
    Interval.add, logSum, logRem, Finset.sum_range_succ]

theorem log_ten_lt : Real.log 10 < (2.30259 : ℝ) := by
  obtain ⟨-, h2⟩ := contains_logQ (n := 20) (k := 3) (q := 10)
    (by norm_num) (by norm_num)
  refine lt_of_le_of_lt h2 ?_
  norm_num [logQ, log2I, log1, Interval.exact, Interval.neg, Interval.mul,
    Interval.add, logSum, logRem, Finset.sum_range_succ]

end ZetaLean.Interval

end ZetaCertificateFile20

/- Source module ZetaLean.IntervalCExp. -/
section ZetaCertificateFile21

/-
Copyright (c) 2026 Thomas Lince. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Thomas Lince
-/




/-!
# Certified complex `exp`, and the Dirichlet term `n^{-s}`

The second and third stones of rung 3's numeric half.  `IntervalExp.lean`
certified the real elementary functions; this file lifts `exp` to `ℂ` on the
`ComplexInterval` layer of `ZetaLean/Rigor.lean` and then ties the Dirichlet
term `n^{-s} = exp(-s · log n)` to a kernel-checked enclosure, the gap
`ZetaLean/OracleDH.lean` names as "nothing here is kernel-checked about
`n^{-s}` itself".

* `ComplexInterval.expSumC`: the Taylor partial sum `∑_{i<n} z^i/i!` as
  rectangle arithmetic, sound by induction from `Rigor.lean`.
* `ComplexInterval.expSmall`, `exp` on a box with `normBound ≤ 1`: the
  Taylor sum inflated by the Lagrange-style remainder of Mathlib's
  `Complex.exp_bound`.  Since `exp(it)` has real part `cos t` and imaginary
  part `sin t`, this is simultaneously certified sin/cos, no separate
  trigonometric development is needed.
* `ComplexInterval.expC`: `exp` on a box with `normBound ≤ 2^k`, by `k`
  halvings and certified squarings (`exp z = exp(z/2)²`), mirroring
  `Interval.expI`.
* `ComplexInterval.dirichletTerm`: the enclosure of `m^{-s}` for natural
  `m ≥ 1` and rational `s`, composed from `Interval.logQ` and `expC` through
  Mathlib's `cpow_def_of_ne_zero` bridge.  `contains_dirichletTerm` is the
  theorem the oracle could not fake: the box is computed by kernel-reducible
  rational arithmetic and provably contains `(m : ℂ) ^ (-s)`.

What remains open of rung 3 Phase B after this file: the tail bound for the
analytic continuation (the series does not converge absolutely at
`Re s ≈ 0.808`; see the note at the bottom of `OracleDH.lean`), and the
assembly of the two disk inequalities of
`davenport_heilbronn_of_certified_disk` from term enclosures.

The smoke tests kernel-check digits of `cos 1`, `sin 1` and `cos 2`
end-to-end through the complex pipeline.
-/

namespace ZetaLean

/-- `|t| ≤ max |lo| |hi|` for `t ∈ [lo, hi]`: the endpoint bound that turns
interval containment into a norm bound. -/
private theorem abs_le_max_abs_endpoints {lo t hi : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) :
    |t| ≤ max |lo| |hi| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -(max |lo| |hi|) ≤ -|lo| := neg_le_neg (le_max_left _ _)
      _ ≤ lo := neg_abs_le lo
      _ ≤ t := h1
  · calc t ≤ hi := h2
      _ ≤ |hi| := le_abs_self hi
      _ ≤ max |lo| |hi| := le_max_right _ _

namespace ComplexInterval

open Finset

/-! ### Powers, rational scaling, Taylor partial sums -/

/-- Interval power by iterated corner multiplication. -/
def powI (x : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 1 0
  | m + 1 => (powI x m).mul x

theorem contains_powI {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ∀ m, (powI x m).contains (z ^ m)
  | 0 => by
    rw [pow_zero]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [powI, exact, Interval.exact, Interval.contains]
  | m + 1 => by
    rw [pow_succ]
    exact contains_mul (contains_powI hx m) hx

/-- Scale a box by a rational scalar (viewed in `ℂ` through `ℝ`). -/
def smulQ (q : ℚ) (x : ComplexInterval) : ComplexInterval :=
  (exact q 0).mul x

theorem contains_smulQ {q : ℚ} {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (smulQ q x).contains ((((q : ℚ) : ℝ) : ℂ) * z) := by
  have hq : (exact q 0).contains (((q : ℝ) : ℂ)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [exact, Interval.exact, Interval.contains]
  exact contains_mul hq hx

/-- The Taylor partial sum `∑_{i<m} z^i / i!` as rectangle arithmetic. -/
def expSumC (x : ComplexInterval) : ℕ → ComplexInterval
  | 0 => exact 0 0
  | m + 1 => (expSumC x m).add (smulQ (1 / m.factorial) (powI x m))

theorem contains_expSumC {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ∀ m, (expSumC x m).contains (∑ i ∈ range m, z ^ i / i.factorial)
  | 0 => by simpa [expSumC] using contains_zero
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have h := contains_smulQ (q := 1 / m.factorial) (contains_powI hx m)
    rw [show ((((1 / m.factorial : ℚ) : ℝ)) : ℂ) * z ^ m = z ^ m / m.factorial by
      push_cast; ring] at h
    exact contains_add (contains_expSumC hx m) h

/-! ### Norm bound and remainder inflation -/

/-- A rational bound on `‖z‖` valid for every `z` in the box: endpoint bounds
per component, combined by the triangle inequality `‖z‖ ≤ |re z| + |im z|`. -/
def normBound (x : ComplexInterval) : ℚ :=
  max |x.re.lo| |x.re.hi| + max |x.im.lo| |x.im.hi|

theorem norm_le_normBound {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    ‖z‖ ≤ (normBound x : ℝ) := by
  have hre : |z.re| ≤ ((max |x.re.lo| |x.re.hi| : ℚ) : ℝ) := by
    push_cast
    exact abs_le_max_abs_endpoints hx.1.1 hx.1.2
  have him : |z.im| ≤ ((max |x.im.lo| |x.im.hi| : ℚ) : ℝ) := by
    push_cast
    exact abs_le_max_abs_endpoints hx.2.1 hx.2.2
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ _ := add_le_add hre him
    _ = ((normBound x : ℚ) : ℝ) := by rw [normBound]; push_cast; ring

/-- Widen a box by `|r|` in every direction. -/
def inflate (x : ComplexInterval) (r : ℚ) : ComplexInterval :=
  { re := { lo := x.re.lo - |r|, hi := x.re.hi + |r|,
            le := by have h1 := x.re.le; have h2 := abs_nonneg r; linarith },
    im := { lo := x.im.lo - |r|, hi := x.im.hi + |r|,
            le := by have h1 := x.im.le; have h2 := abs_nonneg r; linarith } }

/-- Soundness of `inflate`: if the box contains `z` and `‖w - z‖ ≤ r`, the
inflated box contains `w`. -/
theorem contains_inflate {x : ComplexInterval} {z w : ℂ} {r : ℚ}
    (hx : x.contains z) (hw : ‖w - z‖ ≤ (r : ℝ)) : (x.inflate r).contains w := by
  have hre : |w.re - z.re| ≤ |(r : ℝ)| :=
    calc |w.re - z.re| = |(w - z).re| := by rw [Complex.sub_re]
      _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
      _ ≤ (r : ℝ) := hw
      _ ≤ |(r : ℝ)| := le_abs_self _
  have him : |w.im - z.im| ≤ |(r : ℝ)| :=
    calc |w.im - z.im| = |(w - z).im| := by rw [Complex.sub_im]
      _ ≤ ‖w - z‖ := Complex.abs_im_le_norm _
      _ ≤ (r : ℝ) := hw
      _ ≤ |(r : ℝ)| := le_abs_self _
  obtain ⟨hre1, hre2⟩ := abs_le.mp hre
  obtain ⟨him1, him2⟩ := abs_le.mp him
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [inflate] <;> push_cast <;> linarith

/-! ### `exp` on a small box, then on any box by halving and squaring -/

/-- Certified `exp` on a box with `normBound ≤ 1`: Taylor sum plus the
remainder of `Complex.exp_bound`, which is monotone in `‖z‖` and therefore
bounded by the same expression in `normBound`. -/
def expSmall (n : ℕ) (x : ComplexInterval) : ComplexInterval :=
  (expSumC x n).inflate (normBound x ^ n * ((n + 1) / (n.factorial * n)))

theorem contains_expSmall {n : ℕ} (hn : 0 < n) {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) (hb : normBound x ≤ 1) :
    (expSmall n x).contains (Complex.exp z) := by
  have hzb : ‖z‖ ≤ (normBound x : ℝ) := norm_le_normBound hx
  have hz1 : ‖z‖ ≤ 1 := hzb.trans (by exact_mod_cast hb)
  have h := Complex.exp_bound hz1 hn
  refine contains_inflate (contains_expSumC hx n) (h.trans ?_)
  have h1 : ‖z‖ ^ n ≤ (normBound x : ℝ) ^ n :=
    pow_le_pow_left₀ (norm_nonneg z) hzb n
  have h2 : (0 : ℝ) ≤ (n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹ := by positivity
  calc ‖z‖ ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹)
      ≤ (normBound x : ℝ) ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = ((normBound x ^ n * ((n + 1) / (n.factorial * n)) : ℚ) : ℝ) := by
        push_cast [Nat.succ_eq_add_one]
        ring

/-- Componentwise exact halving. -/
def halveC (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.halve, im := x.im.halve }

theorem contains_halveC {x : ComplexInterval} {z : ℂ} (hx : x.contains z) :
    (halveC x).contains (z / 2) := by
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  constructor
  · rw [show (z / 2).re = z.re / 2 by rw [h2, Complex.div_ofReal_re]]
    exact Interval.contains_halve hx.1
  · rw [show (z / 2).im = z.im / 2 by rw [h2, Complex.div_ofReal_im]]
    exact Interval.contains_halve hx.2

theorem normBound_halveC (x : ComplexInterval) :
    normBound (halveC x) = normBound x / 2 := by
  simp only [normBound, halveC, Interval.halve, abs_div, abs_two]
  rw [max_div_div_right (by norm_num : (0 : ℚ) ≤ 2),
    max_div_div_right (by norm_num : (0 : ℚ) ≤ 2)]
  ring

/-- Certified `exp` on a box with `normBound ≤ 2^k`: halve `k` times into
the domain of `expSmall`, square back up (`exp z = exp(z/2)²`). -/
def expC (n : ℕ) : ℕ → ComplexInterval → ComplexInterval
  | 0, x => expSmall n x
  | k + 1, x =>
    let y := expC n k (halveC x)
    y.mul y

theorem contains_expC (n : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : ComplexInterval) (z : ℂ), x.contains z →
      normBound x ≤ 2 ^ k → (expC n k x).contains (Complex.exp z)
  | 0, x, z, hx, hb => by
    exact contains_expSmall hn hx (by simpa using hb)
  | k + 1, x, z, hx, hb => by
    have hy : (expC n k (halveC x)).contains (Complex.exp (z / 2)) := by
      refine contains_expC n hn k (halveC x) (z / 2) (contains_halveC hx) ?_
      rw [normBound_halveC]
      rw [pow_succ] at hb
      linarith
    have h := contains_mul hy hy
    rwa [show Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z by
      rw [← Complex.exp_add]; ring_nf] at h

/-! ### The Dirichlet term `m^{-s}` -/

/-- The enclosure of `m^{-s}`: `logQ` for `log m`, a corner product with the
exact rectangle for `-s`, and `expC` on the result.  `kL` steers the log
reduction (`m / 2^kL ∈ (0, 2)`), `kE` the exp range reduction
(`normBound ≤ 2^kE`); both side conditions are hypotheses of the containment
theorem, decidable by `norm_num` at any concrete call site. -/
def dirichletTerm (n kL kE : ℕ) (m : ℕ) (sre sim : ℚ) : ComplexInterval :=
  expC n kE ((exact (-sre) (-sim)).mul
    { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 })

/-- **The oracle gap, closed for individual terms**: the box computed by
`dirichletTerm` provably contains `(m : ℂ) ^ (-s)`.  Every arithmetic step
is kernel-reducible rational interval arithmetic; the analytic inputs are
Mathlib's `Complex.exp_bound`, the `log` series bound, and the `cpow`
definition, no step is an oracle claim. -/
theorem contains_dirichletTerm {n kL kE : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {sre sim : ℚ}
    (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound ((exact (-sre) (-sim)).mul
      { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTerm n kL kE m sre sim).contains
      ((m : ℂ) ^ (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ))) := by
  -- the log box contains `log m`, viewed in `ℂ`
  have hlogQ := Interval.contains_logQ (n := n) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  -- the exact rectangle contains `-s`
  have hs : (exact (-sre) (-sim)).contains (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      norm_num [exact, Interval.exact, Interval.contains, Complex.neg_re, Complex.neg_im]
  -- multiply and exponentiate
  have hexp := contains_expC n hn kE _ _ (contains_mul hs hL) hb
  -- bridge to `cpow`
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ))) =
      Complex.exp (-(⟨(sre : ℝ), (sim : ℝ)⟩ : ℂ) * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

/-! ### Outward rounding

Exact rational interval arithmetic doubles digit counts at every squaring:
one Dirichlet term at the oracle point, evaluated without rounding, has
560000-bit endpoints.  `coarsen` is the primitive Arb has and the exact
layer lacked: round the endpoints outward to `p` dyadic bits.  Containment
is preserved, the box only grows, by at most `2^{-p}` per side. -/

/-- Round an interval's endpoints outward to `p` dyadic bits. -/
def _root_.ZetaLean.Interval.coarsen (p : ℕ) (x : Interval) : Interval :=
  { lo := (⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p,
    hi := (⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p,
    le := by
      have h2 : (0 : ℚ) < 2 ^ p := by positivity
      rw [div_le_div_iff_of_pos_right h2]
      calc ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℚ) ≤ x.lo * 2 ^ p := Int.floor_le _
        _ ≤ x.hi * 2 ^ p := by nlinarith [x.le]
        _ ≤ ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℚ) := Int.le_ceil _ }

theorem _root_.ZetaLean.Interval.contains_coarsen (p : ℕ) {x : Interval} {t : ℝ}
    (hx : x.contains t) : (x.coarsen p).contains t := by
  obtain ⟨h1, h2⟩ := hx
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · show (((⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p : ℚ) : ℝ) ≤ t
    rw [show (((⌊x.lo * 2 ^ p⌋ : ℤ) / 2 ^ p : ℚ) : ℝ)
        = ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℝ) / 2 ^ p by push_cast; ring,
      div_le_iff₀ h2p]
    calc ((⌊x.lo * 2 ^ p⌋ : ℤ) : ℝ) ≤ ((x.lo * 2 ^ p : ℚ) : ℝ) := by
          exact_mod_cast Int.floor_le _
      _ = (x.lo : ℝ) * 2 ^ p := by push_cast; ring
      _ ≤ t * 2 ^ p := by nlinarith
  · show t ≤ (((⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p : ℚ) : ℝ)
    rw [show (((⌈x.hi * 2 ^ p⌉ : ℤ) / 2 ^ p : ℚ) : ℝ)
        = ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℝ) / 2 ^ p by push_cast; ring,
      le_div_iff₀ h2p]
    calc t * 2 ^ p ≤ (x.hi : ℝ) * 2 ^ p := by nlinarith
      _ = ((x.hi * 2 ^ p : ℚ) : ℝ) := by push_cast; ring
      _ ≤ ((⌈x.hi * 2 ^ p⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil _

/-- Componentwise outward rounding of a rectangle. -/
def coarsen (p : ℕ) (x : ComplexInterval) : ComplexInterval :=
  { re := x.re.coarsen p, im := x.im.coarsen p }

theorem contains_coarsen (p : ℕ) {x : ComplexInterval} {z : ℂ}
    (hx : x.contains z) : (x.coarsen p).contains z :=
  ⟨Interval.contains_coarsen p hx.1, Interval.contains_coarsen p hx.2⟩

/-- `expC` with outward rounding to `p` bits after every squaring, the
digit-growth-free evaluator.  Identical enclosure semantics, boxes wider by
at most `2^{-p}` per level. -/
def expCr (n p : ℕ) : ℕ → ComplexInterval → ComplexInterval
  | 0, x => (expSmall n x).coarsen p
  | k + 1, x =>
    let y := expCr n p k (halveC x)
    (y.mul y).coarsen p

theorem contains_expCr (n p : ℕ) (hn : 0 < n) :
    ∀ (k : ℕ) (x : ComplexInterval) (z : ℂ), x.contains z →
      normBound x ≤ 2 ^ k → (expCr n p k x).contains (Complex.exp z)
  | 0, x, z, hx, hb =>
    contains_coarsen p (contains_expSmall hn hx (by simpa using hb))
  | k + 1, x, z, hx, hb => by
    have hy : (expCr n p k (halveC x)).contains (Complex.exp (z / 2)) := by
      refine contains_expCr n p hn k (halveC x) (z / 2) (contains_halveC hx) ?_
      rw [normBound_halveC]
      rw [pow_succ] at hb
      linarith
    have h := contains_mul hy hy
    rw [show Complex.exp (z / 2) * Complex.exp (z / 2) = Complex.exp z by
      rw [← Complex.exp_add]; ring_nf] at h
    exact contains_coarsen p h

/-! ### The boxed-`s` Dirichlet term

The square-contour boundary segments range over sets of `s`, so the
enclosure must accept a rectangle for `s`, not only an exact point.  Same
pipeline; only the `-s` factor changes from an exact rectangle to `S.neg`. -/

/-- The enclosure of `m^{-s}` for every `s` in the box `S`, computed with
outward rounding to `p` bits (`expCr`) so endpoints stay `p`-bit dyadics
instead of doubling digits at every squaring. -/
def dirichletTermBox (n p kL kE : ℕ) (m : ℕ) (S : ComplexInterval) : ComplexInterval :=
  expCr n p kE (S.neg.mul { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 })

theorem contains_dirichletTermBox {n p kL kE : ℕ} (hn : 0 < n) {m : ℕ} (hm : 0 < m)
    {S : ComplexInterval} {s : ℂ} (hS : S.contains s)
    (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound (S.neg.mul
      { re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTermBox n p kL kE m S).contains ((m : ℂ) ^ (-s)) := by
  have hlogQ := Interval.contains_logQ (n := n) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ n kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  have hexp := contains_expCr n p hn kE _ _ (contains_mul (contains_neg hS) hL) hb
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-s)) = Complex.exp (-s * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

/-! ### Separating the two Taylor orders

`dirichletTermBox` uses one order `n` for both series it runs: the logarithm
`Interval.logQ n kL m` and the exponential `expCr n p kE`.  Measured on plan v2's
worst grid site, that coupling is what makes the plan infeasible, and the two
orders want opposite things:

* The **width** is set almost entirely by the log.  `logRem n q ≈ q^{n+1}/(1-q)`
  with `q ≤ 1/2`, so at `n = 20` the log carries width `7.6e-6`, which `|s| ≈ 86`
  amplifies to `6.6e-4` and the squaring tower to `3.0e-3`.  Multiplied over the
  `5K` terms of one site that is a box width of `1.5` against a `β` of `0.038`,
  infeasible by a factor of 30, before any Lean is generated.  Raising `kE` or
  the coarsening precision does not touch it: at `kE = 18` and `p = 128` the
  final width is still `3.0e-3`.  Raising the log order does: `n = 28` gives
  `3.0e-8` and `n = 32` gives `1.9e-9`.
* The **literal size** is set almost entirely by the exponential.  `expSmall`
  forms `powI x i` up to `i = n`, so `n` multiplies the endpoint bit-width by
  `n`; that is where the "multi-thousand-bit rationals" that defeated one-shot
  `norm_num` evaluation come from.  The log's own endpoints are small and stay
  small, order 20 to 32 takes them from 91 to 158 bits.

So the orders are split.  `nLog` is raised until the width fits; `nExp` stays
small so the generated literals stay evaluable.  Nothing else changes: the two
series are independent and the containment proof is the same argument. -/

/-- `dirichletTermBox` with the logarithm's Taylor order separated from the
exponential's.  `dirichletTermBox n p kL kE m S` is the `nLog = nExp = n` case. -/
def dirichletTermBox2 (nLog nExp p kL kE : ℕ) (m : ℕ) (S : ComplexInterval) :
    ComplexInterval :=
  expCr nExp p kE (S.neg.mul { re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 })

theorem contains_dirichletTermBox2 {nLog nExp p kL kE : ℕ} (hnL : 0 < nLog)
    (hnE : 0 < nExp) {m : ℕ} (hm : 0 < m) {S : ComplexInterval} {s : ℂ}
    (hS : S.contains s) (h0 : 0 < (m : ℚ) / 2 ^ kL) (h2 : (m : ℚ) / 2 ^ kL < 2)
    (hb : normBound (S.neg.mul
      { re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 }) ≤ 2 ^ kE) :
    (dirichletTermBox2 nLog nExp p kL kE m S).contains ((m : ℂ) ^ (-s)) := by
  have hlogQ := Interval.contains_logQ (n := nLog) (k := kL) (q := (m : ℚ)) h0 h2
  rw [show (((m : ℚ) : ℝ)) = ((m : ℕ) : ℝ) by push_cast; rfl] at hlogQ
  have hL : ({ re := Interval.logQ nLog kL (m : ℚ), im := Interval.exact 0 } :
      ComplexInterval).contains ((Real.log m : ℝ) : ℂ) := by
    constructor
    · rw [Complex.ofReal_re]; exact hlogQ
    · rw [Complex.ofReal_im]; norm_num [Interval.contains, Interval.exact]
  have hexp := contains_expCr nExp p hnE kE _ _ (contains_mul (contains_neg hS) hL) hb
  have hm0 : ((m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show ((m : ℂ) ^ (-s)) = Complex.exp (-s * ((Real.log m : ℝ) : ℂ)) by
    rw [Complex.cpow_def_of_ne_zero hm0,
      show Complex.log ((m : ℕ) : ℂ) = ((Real.log m : ℝ) : ℂ) by
        rw [show ((m : ℕ) : ℂ) = (((m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log (by positivity : (0 : ℝ) ≤ ((m : ℕ) : ℝ))]
    , mul_comm]]
  exact hexp

theorem dirichletTermBox2_self (n p kL kE m : ℕ) (S : ComplexInterval) :
    dirichletTermBox2 n n p kL kE m S = dirichletTermBox n p kL kE m S := rfl

/-! ### Reading a norm lower bound off a computed box -/

/-- The distance from `0` to an interval, `0` when the interval straddles
the origin, otherwise the nearer endpoint's magnitude. -/
def _root_.ZetaLean.Interval.distToZero (x : Interval) : ℚ :=
  max 0 (max x.lo (-x.hi))

theorem _root_.ZetaLean.Interval.distToZero_le_abs {x : Interval} {t : ℝ}
    (hx : x.contains t) : ((x.distToZero : ℚ) : ℝ) ≤ |t| := by
  obtain ⟨h1, h2⟩ := hx
  have ha : t ≤ |t| := le_abs_self t
  have hb : -t ≤ |t| := neg_le_abs t
  rw [Interval.distToZero]
  push_cast
  refine max_le (abs_nonneg t) (max_le ?_ ?_) <;> linarith

/-- The rational lower bound on `‖v‖` a rectangle certifies: the larger of
the two componentwise distances from zero. -/
def normLower (B : ComplexInterval) : ℚ :=
  max B.re.distToZero B.im.distToZero

/-- Reading the bound off the box: if `B` contains `v`, then
`normLower B ≤ ‖v‖`.  Together with `contains_dirichletTermBox` and the
tail bound this is how a boundary segment certifies `ε ≤ ‖DH z‖`. -/
theorem normLower_le_norm {B : ComplexInterval} {v : ℂ} (hB : B.contains v) :
    ((normLower B : ℚ) : ℝ) ≤ ‖v‖ := by
  have hre : ((B.re.distToZero : ℚ) : ℝ) ≤ ‖v‖ :=
    (Interval.distToZero_le_abs hB.1).trans (Complex.abs_re_le_norm v)
  have him : ((B.im.distToZero : ℚ) : ℝ) ≤ ‖v‖ :=
    (Interval.distToZero_le_abs hB.2).trans (Complex.abs_im_le_norm v)
  rw [normLower]
  push_cast
  exact max_le hre him

/-! ### Smoke tests: kernel-checked digits of `cos 1`, `sin 1`, `cos 2`

`exp(it)` has real part `cos t` and imaginary part `sin t`, so the complex
pipeline certifies trigonometric digits with no trigonometric code.  `cos 2`
routes through one halving-and-squaring step, exercising `expC`'s recursion
end-to-end. -/

private lemma exact01_contains_I : (exact 0 1).contains Complex.I := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [exact, Interval.exact, Interval.contains, Complex.I_re, Complex.I_im]

theorem cos_one_gt : (0.5402 : ℝ) < Real.cos 1 := by
  obtain ⟨⟨h1, -⟩, -⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).re = Real.cos 1 by
    rw [Complex.exp_re]; norm_num [Complex.I_re, Complex.I_im]] at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

theorem cos_one_lt : Real.cos 1 < (0.5404 : ℝ) := by
  obtain ⟨⟨-, h2⟩, -⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).re = Real.cos 1 by
    rw [Complex.exp_re]; norm_num [Complex.I_re, Complex.I_im]] at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

theorem sin_one_gt : (0.8414 : ℝ) < Real.sin 1 := by
  obtain ⟨-, h1, -⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).im = Real.sin 1 by
    rw [Complex.exp_im]; norm_num [Complex.I_re, Complex.I_im]] at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

theorem sin_one_lt : Real.sin 1 < (0.8415 : ℝ) := by
  obtain ⟨-, -, h2⟩ := contains_expSmall (n := 8) (by norm_num)
    exact01_contains_I (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp Complex.I).im = Real.sin 1 by
    rw [Complex.exp_im]; norm_num [Complex.I_re, Complex.I_im]] at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expSmall, expSumC, smulQ, powI, inflate, normBound, mul, add, exact,
    Interval.exact, Interval.mul, Interval.add, Interval.neg, Interval.sub,
    Nat.factorial]

private lemma exact02_contains_2I : (exact 0 2).contains ((2 : ℂ) * Complex.I) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [exact, Interval.exact, Interval.contains, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]

theorem cos_two_gt : (-0.4163 : ℝ) < Real.cos 2 := by
  obtain ⟨⟨h1, -⟩, -⟩ := contains_expC 8 (by norm_num) 1 (exact 0 2)
    ((2 : ℂ) * Complex.I) exact02_contains_2I
    (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp ((2 : ℂ) * Complex.I)).re = Real.cos 2 by
    rw [Complex.exp_re]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]] at h1
  refine lt_of_lt_of_le ?_ h1
  norm_num [expC, expSmall, expSumC, smulQ, powI, inflate, normBound, halveC, mul,
    add, exact, Interval.exact, Interval.mul, Interval.add, Interval.neg,
    Interval.sub, Interval.halve, Nat.factorial]

theorem cos_two_lt : Real.cos 2 < (-0.4159 : ℝ) := by
  obtain ⟨⟨-, h2⟩, -⟩ := contains_expC 8 (by norm_num) 1 (exact 0 2)
    ((2 : ℂ) * Complex.I) exact02_contains_2I
    (by norm_num [normBound, exact, Interval.exact])
  rw [show (Complex.exp ((2 : ℂ) * Complex.I)).re = Real.cos 2 by
    rw [Complex.exp_re]
    norm_num [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]] at h2
  refine lt_of_le_of_lt h2 ?_
  norm_num [expC, expSmall, expSumC, smulQ, powI, inflate, normBound, halveC, mul,
    add, exact, Interval.exact, Interval.mul, Interval.add, Interval.neg,
    Interval.sub, Interval.halve, Nat.factorial]

/-- `1^{-s} = 1` runs the whole `dirichletTerm` pipeline and lands on the
exact value, so the enclosure must contain `1`. -/
example : (dirichletTerm 8 0 1 1 (1 / 2) 1).contains 1 := by
  have h := contains_dirichletTerm (n := 8) (kL := 0) (kE := 1)
    (by norm_num) (by norm_num : 0 < 1) (sre := 1 / 2) (sim := 1)
    (by norm_num) (by norm_num)
    (by norm_num [normBound, mul, exact, Interval.logQ, Interval.log2I,
      Interval.log1, Interval.exact, Interval.mul, Interval.add, Interval.neg,
      Interval.sub, Interval.logSum, Interval.logRem, Finset.sum_range_succ])
  rwa [show ((1 : ℕ) : ℂ) ^ (-(⟨((1 / 2 : ℚ) : ℝ), ((1 : ℚ) : ℝ)⟩ : ℂ)) = 1 by
    rw [Nat.cast_one, Complex.one_cpow]] at h

end ComplexInterval

end ZetaLean

end ZetaCertificateFile21

/- Source module HardyFirstZero.BoxSupport. -/
section ZetaCertificateFile22

/-!
# Support for the two term-box tables (hunt `hardy_first_zero`)

Generic pieces between `EulerMaclaurin.lean` (the remainder) and the generated
`Boxes.lean` (the term boxes at the two endpoints):

* `lit`, `sumBoxes`, `contains_sumBoxes`: literal rectangles and their running sum;
* `ptBox`, `ptBox_contains`: the exact rectangle of `1/2 + it`;
* `main_eq`: the order-4 main term as `Σ_{i<N} i^{-s} + N^{-s} · c_N(s)` with
  `c_N(s) = N/(s-1) + 1/2 + s/(12N)`, so that it needs `N` term boxes and one
  exact product;
* `em30_bound`: the remainder at `N = 30` on the critical line, bounded by an
  explicit rational function of the height.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval
open scoped ComplexConjugate

namespace HardyFirstZero

/-- A literal rectangle. -/
def lit (a b c d : ℚ) (h1 : a ≤ b) (h2 : c ≤ d) : ComplexInterval := ⟨⟨a, b, h1⟩, ⟨c, d, h2⟩⟩

/-- The running sum `B 0 + ⋯ + B (n-1)` of rectangles. -/
def sumBoxes (B : ℕ → ComplexInterval) : ℕ → ComplexInterval
  | 0 => ComplexInterval.exact 0 0
  | n + 1 => (sumBoxes B n).add (B n)

theorem contains_sumBoxes {B : ℕ → ComplexInterval} {f : ℕ → ℂ} :
    ∀ {N : ℕ}, (∀ m < N, (B m).contains (f m)) →
      (sumBoxes B N).contains (∑ m ∈ range N, f m)
  | 0, _ => by simpa [sumBoxes] using contains_zero
  | n + 1, h => by
    rw [Finset.sum_range_succ]
    exact contains_add (contains_sumBoxes fun m hm => h m (by omega)) (h n (by omega))

/-- The exact rectangle of `1/2 + it`. -/
def ptBox (t : ℚ) : ComplexInterval := ComplexInterval.exact (1 / 2) t

theorem ptBox_contains (t : ℚ) : (ptBox t).contains (sOf (t : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [ptBox, ComplexInterval.exact, Interval.exact, sOf]

/-- The order-4 main term, regrouped around the single power `N^{-s}`. -/
theorem main_eq (s : ℂ) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
        + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)
      = ∑ i ∈ range N, (i : ℂ) ^ (-s)
        + (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1) + 1 / 2 + s / (12 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : (N : ℂ) ^ (1 - s) = N * (N : ℂ) ^ (-s) := by
    rw [show (1 - s) = 1 + (-s) by ring, cpow_add _ _ hN', cpow_one]
  have h2 : (N : ℂ) ^ (-s - 1) = (N : ℂ) ^ (-s) * (N : ℂ)⁻¹ := by
    rw [show (-s - 1) = -s + (-1) by ring, cpow_add _ _ hN', cpow_neg_one]
  rw [h1, h2]
  ring

/-- `‖z + j‖ ≤ (1/2 + j) + t` on the critical line. -/
private lemma norm_add_le_of_sOf {t : ℝ} (ht : 0 ≤ t) (j : ℝ) (hj : 0 ≤ j) :
    ‖sOf t + j‖ ≤ 1 / 2 + j + t := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  have hre : (sOf t + j).re = 1 / 2 + j := by simp [sOf]
  have him : (sOf t + j).im = t := by simp [sOf]
  rw [hre, him, abs_of_nonneg (by linarith), abs_of_nonneg ht]

/-- **The remainder at `N = 30` on the critical line**, for `0 < t ≤ T`:
`‖ζ(1/2+it) - M_30‖ ≤ (1/2+T)(3/2+T)(5/2+T)(7/2+T) / (24389 · 5 · (7/2) · 720)`,
from `zeta_em4_error`, `‖z‖ ≤ |Re z| + |Im z|` and `29^{-7/2} ≤ 1/(29³ · 5)`. -/
theorem em30_bound {t T : ℝ} (ht : 0 < t) (hT : t ≤ T) :
    ‖riemannZeta (sOf t) - (∑ i ∈ range 30, (i : ℂ) ^ (-sOf t) + ((30 : ℕ) : ℂ) ^ (1 - sOf t)
        / (sOf t - 1) + ((30 : ℕ) : ℂ) ^ (-sOf t) / 2
        + sOf t / 12 * ((30 : ℕ) : ℂ) ^ (-sOf t - 1))‖
      ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) / (24389 * 5 * (7 / 2) * 720) := by
  have hQP : sOf t ∈ QP := ⟨by simp [sOf], by simp [sOf, ht]⟩
  have h := zeta_em4_error hQP (N := 30) (by norm_num)
  refine h.trans ?_
  have hre : (sOf t).re = 1 / 2 := sOf_re t
  rw [hre]
  -- the four norms
  have e0 : ‖sOf t‖ ≤ 1 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 0 le_rfl; simp at this; linarith
  have e1 : ‖sOf t + 1‖ ≤ 3 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 1 zero_le_one; push_cast at this; linarith
  have e2 : ‖sOf t + 2‖ ≤ 5 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 2 zero_le_two; push_cast at this; linarith
  have e3 : ‖sOf t + 3‖ ≤ 7 / 2 + T := by
    have := norm_add_le_of_sOf ht.le 3 (by norm_num); push_cast at this; linarith
  have hT0 : 0 ≤ T := by linarith
  have hP : ‖P4 (sOf t)‖ ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) := by
    unfold P4
    rw [norm_mul, norm_mul, norm_mul]
    have a1 := mul_le_mul e0 e1 (norm_nonneg _) (by linarith)
    have a2 := mul_le_mul a1 e2 (norm_nonneg _) (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul a2 e3 (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  -- the power of 29
  have h29 : ((30 : ℕ) : ℝ) - 1 = 29 := by norm_num
  rw [h29]
  have hpow : (29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) ≤ 1 / (24389 * 5) := by
    rw [show (-(1 / 2 : ℝ) - 3) = -(1 / 2) + (-3 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs : (5 : ℝ) ≤ Real.sqrt 29 := Real.le_sqrt_of_sq_le (by norm_num)
    have hs0 : 0 < Real.sqrt 29 := by positivity
    rw [show (1 : ℝ) / (24389 * 5) = (5 : ℝ)⁻¹ * ((29 : ℝ) ^ 3)⁻¹ by norm_num]
    gcongr
  have hnn : 0 ≤ (29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) := Real.rpow_nonneg (by norm_num) _
  have hQ0 : 0 ≤ (1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  calc ‖P4 (sOf t)‖ * ((29 : ℝ) ^ (-(1 / 2 : ℝ) - 3) / (1 / 2 + 3)) / 720
      ≤ ((1 / 2 + T) * (3 / 2 + T) * (5 / 2 + T) * (7 / 2 + T))
          * ((1 / (24389 * 5)) / (1 / 2 + 3)) / 720 :=
        div_le_div_of_nonneg_right (mul_le_mul hP
          (div_le_div_of_nonneg_right hpow (by norm_num)) (by positivity) hQ0) (by norm_num)
    _ = _ := by ring

end HardyFirstZero

end ZetaCertificateFile22

/- Source module HardyTenZeros.PhaseShort. -/
section ZetaCertificateFile23

/-!
# The phase of `Γℝ` turns slowly, at every height below 50 (hunt `hardy_ten_zeros`)

`HardyFirstZero/Phase.lean` proves `0 < Re (Γℝ(1/2 + ia) · conj Γℝ(1/2 + ib))` from a
window on the partial phases

    φ_n = δ log π - δ log n + Σ_{j ≤ n} arctan(δ c_j / (c_j² + K)),
    δ = (b - a)/2,  K = ab/4,  c_j = j + 1/4,

whose lower end `δ (log π - 1 - 2K) - 66 δ³` grows with `K`: at a two-decimal bracket
(`δ = 1/200`) it leaves the quarter turn once `K > 157.2`, above `t ≈ 25.1`.
The loss is in the first terms, where `c_j² < K` and the bound
`c_j / (c_j² + K) ≥ 1/c_j - K/c_j³` is useless. This file drops them: the arctangents are
nonnegative, so for `n ≥ m ≥ 1`

    φ_n ≥ δ (log π - 1 - log m - K/(m² - 1/16)) - δ³/(m² - 1/16)

(`le_phi_tail`), from `Σ_{j=m}^{n} 1/c_j ≥ log n - 1 - log m` (harmonic bounds) and the
telescoping `Σ_{j ≥ m} 1/c_j³ ≤ 1/(m² - 1/16)`. The window no longer grows with the
height once `m² ≳ K`. `gammaR_re_pos_tail` is the phase lemma with this lower end, and
`gammaR_re_pos_short` instantiates it once for every bracket of width at most `1/100`
below height 50 (`m = 8`, `L = 1/5`); the true increments at the ten brackets are below `0.0104`.
-/

open Complex Finset Filter HardyFirstZero
open scoped ComplexConjugate Topology

namespace HardyTenZeros

/-- `1/c_j² ≤ 1/(j - 1/4) - 1/(j + 3/4)` for `j ≥ 1`. -/
lemma inv_cj_sq_le {j : ℕ} (hj : 1 ≤ j) :
    1 / cj j ^ 2 ≤ 1 / ((j : ℝ) - 1 / 4) - 1 / ((j : ℝ) + 3 / 4) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (0 : ℝ) < (j : ℝ) - 1 / 4 := by linarith
  have h2 : (0 : ℝ) < (j : ℝ) + 3 / 4 := by linarith
  have hc : 0 < cj j := cj_pos j
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  unfold cj
  nlinarith

/-- The telescoping bound `Σ_{i<r} 1/c_{m+i}² ≤ 1/(m - 1/4)`. -/
lemma sum_inv_cj_sq_tail_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ i ∈ range r, 1 / cj (m + i) ^ 2 ≤ 1 / ((m : ℝ) - 1 / 4) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set f : ℕ → ℝ := fun i => 1 / ((m : ℝ) + i - 1 / 4) with hf
  have hstep : ∀ i ∈ range r, 1 / cj (m + i) ^ 2 ≤ f i - f (i + 1) := by
    intro i _
    have h := inv_cj_sq_le (j := m + i) (by omega)
    simp only [hf]
    push_cast at h ⊢
    have e1 : (m : ℝ) + i - 1 / 4 = ((m : ℝ) + i) - 1 / 4 := by ring
    have e2 : (m : ℝ) + (i + 1) - 1 / 4 = ((m : ℝ) + i) + 3 / 4 := by ring
    rw [e1, e2]
    exact h
  have hfr : 0 ≤ f r := by
    simp only [hf]
    apply div_nonneg zero_le_one
    have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  calc ∑ i ∈ range r, 1 / cj (m + i) ^ 2 ≤ ∑ i ∈ range r, (f i - f (i + 1)) :=
        Finset.sum_le_sum hstep
    _ = f 0 - f r := Finset.sum_range_sub' f r
    _ ≤ f 0 := by linarith
    _ = 1 / ((m : ℝ) - 1 / 4) := by simp [hf]

/-- `Σ_{i<r} 1/c_{m+i}³ ≤ 1/(m² - 1/16)`. -/
lemma sum_inv_cj_cube_tail_le {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ i ∈ range r, 1 / cj (m + i) ^ 3 ≤ 1 / ((m : ℝ) ^ 2 - 1 / 16) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcm : 0 < cj m := cj_pos m
  have hterm : ∀ i ∈ range r, 1 / cj (m + i) ^ 3 ≤ (1 / cj m) * (1 / cj (m + i) ^ 2) := by
    intro i _
    have hci : 0 < cj (m + i) := cj_pos (m + i)
    have hc : cj m ≤ cj (m + i) := by
      unfold cj; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have h1 : 1 / cj (m + i) ≤ 1 / cj m := one_div_le_one_div_of_le hcm hc
    calc 1 / cj (m + i) ^ 3 = (1 / cj (m + i)) * (1 / cj (m + i) ^ 2) := by
          field_simp
      _ ≤ (1 / cj m) * (1 / cj (m + i) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  calc ∑ i ∈ range r, 1 / cj (m + i) ^ 3
      ≤ ∑ i ∈ range r, (1 / cj m) * (1 / cj (m + i) ^ 2) := Finset.sum_le_sum hterm
    _ = (1 / cj m) * ∑ i ∈ range r, 1 / cj (m + i) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (1 / cj m) * (1 / ((m : ℝ) - 1 / 4)) :=
        mul_le_mul_of_nonneg_left (sum_inv_cj_sq_tail_le hm r) (by positivity)
    _ = 1 / ((m : ℝ) ^ 2 - 1 / 16) := by
        unfold cj
        rw [div_mul_div_comm, one_mul]
        congr 1
        ring

/-- `Σ_{i<r} 1/c_{m+i} ≥ log (m + r) - 1 - log m`. -/
lemma sum_inv_cj_tail_ge (m r : ℕ) :
    Real.log ((m : ℝ) + r) - 1 - Real.log m ≤ ∑ i ∈ range r, 1 / cj (m + i) := by
  have hterm : ∀ i ∈ range r, 1 / (((m + i : ℕ) : ℝ) + 1) ≤ 1 / cj (m + i) := by
    intro i _
    unfold cj
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hH : (harmonic (m + r) : ℝ) = harmonic m + ∑ i ∈ range r, 1 / (((m + i : ℕ) : ℝ) + 1) := by
    simp only [harmonic, Finset.sum_range_add, Rat.cast_add, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast]
    push_cast
    simp only [one_div]
  have hlo := log_add_one_le_harmonic (m + r)
  have hup := harmonic_le_one_add_log m
  have hmono : Real.log ((m : ℝ) + r) ≤ Real.log (((m + r + 1 : ℕ) : ℝ)) := by
    rcases Nat.eq_zero_or_pos (m + r) with h0 | hpos
    · have hm0 : m = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hm0; subst hr0
      simp
    · apply Real.log_le_log (by exact_mod_cast hpos)
      push_cast
      linarith
  have := Finset.sum_le_sum hterm
  push_cast at hlo hmono
  linarith

/-- **The lower end of the window, without the growth in `K`**: for `1 ≤ m ≤ n`,
`φ_n ≥ δ (log π - 1 - log m - K/(m² - 1/16)) - δ³/(m² - 1/16)`. -/
lemma le_phi_tail {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    dl a b * (Real.log Real.pi - 1 - Real.log m - (a * b / 4) / ((m : ℝ) ^ 2 - 1 / 16))
      - dl a b ^ 3 / ((m : ℝ) ^ 2 - 1 / 16) ≤ phi a b n := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hK : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  have hD : 0 < (m : ℝ) ^ 2 - 1 / 16 := by nlinarith
  -- the head of the sum is nonnegative
  have hsplit : ∑ j ∈ range (n + 1), psi a b j
      = ∑ j ∈ range m, psi a b j + ∑ i ∈ range r, psi a b (m + i) := by
    rw [hr, Finset.sum_range_add]
  have hhead : 0 ≤ ∑ j ∈ range m, psi a b j :=
    Finset.sum_nonneg fun j _ => Real.arctan_nonneg.mpr (xj_nonneg ha hab j)
  -- the tail: arctangents against the linear terms, minus the cubes
  have h1 : ∑ i ∈ range r, (xj a b (m + i) - xj a b (m + i) ^ 3)
      ≤ ∑ i ∈ range r, psi a b (m + i) :=
    Finset.sum_le_sum fun i _ => psi_ge ha hab (m + i)
  rw [Finset.sum_sub_distrib] at h1
  -- the cubes
  have h2 : ∑ i ∈ range r, xj a b (m + i) ^ 3 ≤ dl a b ^ 3 * (1 / ((m : ℝ) ^ 2 - 1 / 16)) := by
    have hle : ∀ i ∈ range r, xj a b (m + i) ^ 3 ≤ dl a b ^ 3 * (1 / cj (m + i) ^ 3) := by
      intro i _
      have hx := xj_le ha hab (m + i)
      have hx0 := xj_nonneg ha hab (m + i)
      calc xj a b (m + i) ^ 3 ≤ (dl a b / cj (m + i)) ^ 3 := pow_le_pow_left₀ hx0 hx 3
        _ = dl a b ^ 3 * (1 / cj (m + i) ^ 3) := by rw [div_pow]; ring
    calc ∑ i ∈ range r, xj a b (m + i) ^ 3
        ≤ ∑ i ∈ range r, dl a b ^ 3 * (1 / cj (m + i) ^ 3) := Finset.sum_le_sum hle
      _ = dl a b ^ 3 * ∑ i ∈ range r, 1 / cj (m + i) ^ 3 := by rw [Finset.mul_sum]
      _ ≤ dl a b ^ 3 * (1 / ((m : ℝ) ^ 2 - 1 / 16)) :=
          mul_le_mul_of_nonneg_left (sum_inv_cj_cube_tail_le hm r) (pow_nonneg hd 3)
  -- the linear terms
  have h3 : ∑ i ∈ range r, dl a b * (1 / cj (m + i) - (a * b / 4) / cj (m + i) ^ 3)
      ≤ ∑ i ∈ range r, xj a b (m + i) :=
    Finset.sum_le_sum fun i _ => xj_ge ha hab (m + i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at h3
  have h4 : ∑ i ∈ range r, (a * b / 4) / cj (m + i) ^ 3
      ≤ (a * b / 4) * (1 / ((m : ℝ) ^ 2 - 1 / 16)) := by
    have : ∑ i ∈ range r, (a * b / 4) / cj (m + i) ^ 3
        = (a * b / 4) * ∑ i ∈ range r, 1 / cj (m + i) ^ 3 := by
      rw [Finset.mul_sum]; congr 1; funext i; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (sum_inv_cj_cube_tail_le hm r) hK
  have h5 := sum_inv_cj_tail_ge m r
  -- `log (m + r) = log (n + 1) ≥ log n`
  have hlogn : Real.log n ≤ Real.log ((m : ℝ) + r) := by
    have hmr : ((m : ℝ) + r) = ((n : ℝ) + 1) := by exact_mod_cast hr.symm
    rw [hmr]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · exact Real.log_le_log (by exact_mod_cast hpos) (by linarith)
  have h6 : dl a b * (Real.log n - 1 - Real.log m - (a * b / 4) * (1 / ((m : ℝ) ^ 2 - 1 / 16)))
      ≤ dl a b * (∑ i ∈ range r, 1 / cj (m + i) - ∑ i ∈ range r, (a * b / 4) / cj (m + i) ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  have e1 : (a * b / 4) / ((m : ℝ) ^ 2 - 1 / 16) = (a * b / 4) * (1 / ((m : ℝ) ^ 2 - 1 / 16)) := by
    ring
  have e2 : dl a b ^ 3 / ((m : ℝ) ^ 2 - 1 / 16) = dl a b ^ 3 * (1 / ((m : ℝ) ^ 2 - 1 / 16)) := by
    ring
  rw [e1, e2]
  unfold phi
  rw [hsplit]
  have e3 : dl a b * (Real.log Real.pi - 1 - Real.log m - (a * b / 4) * (1 / ((m : ℝ) ^ 2 - 1 / 16)))
      = dl a b * Real.log Real.pi - dl a b * Real.log n
        + dl a b * (Real.log n - 1 - Real.log m - (a * b / 4) * (1 / ((m : ℝ) ^ 2 - 1 / 16))) := by
    ring
  rw [e3]
  linarith

/-- **The phase lemma with the tail window.** If `[-L, L]`, `L < π/2`, holds the upper
end `δ (log π + 5)` and the lower end of `le_phi_tail` for some `m ≥ 1`, the product of
the two `Γℝ` values has positive real part. -/
theorem gammaR_re_pos_tail {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {L : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hL : L < Real.pi / 2)
    (hup : dl a b * (Real.log Real.pi + 5) ≤ L)
    (hlo : -L ≤ dl a b * (Real.log Real.pi - 1 - Real.log m - (a * b / 4) / ((m : ℝ) ^ 2 - 1 / 16))
      - dl a b ^ 3 / ((m : ℝ) ^ 2 - 1 / 16)) :
    0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re := by
  rw [gammaR_prod]
  set V := cpi a b * (Gamma (zA a) * Gamma (wB b)) with hVdef
  have hd : 0 ≤ dl a b := by unfold dl; linarith
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L := le_trans (mul_nonneg hd (by linarith)) hup
  have hcosL : 0 < Real.cos L :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hL⟩
  have hev : ∀ᶠ n in atTop, Real.cos L * ‖Vn a b n‖ ≤ (Vn a b n).re := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    have hn0 : n ≠ 0 := by omega
    rw [Vn_re ha (ha.trans hab) hn0]
    have hphi : |phi a b n| ≤ L :=
      abs_le.mpr ⟨hlo.trans (le_phi_tail ha hab hm hmn), (phi_le ha hab n).trans hup⟩
    have hcos : Real.cos L ≤ Real.cos (phi a b n) := by
      rw [← Real.cos_abs (phi a b n)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hphi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
  have hlim := tendsto_Vn a b
  have hre : Tendsto (fun n => (Vn a b n).re) atTop (𝓝 V.re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have hnorm : Tendsto (fun n => Real.cos L * ‖Vn a b n‖) atTop (𝓝 (Real.cos L * ‖V‖)) :=
    hlim.norm.const_mul _
  have hle : Real.cos L * ‖V‖ ≤ V.re := le_of_tendsto_of_tendsto hnorm hre hev
  have hV : V ≠ 0 := by
    refine mul_ne_zero (by unfold cpi; exact Complex.exp_ne_zero _) (mul_ne_zero ?_ ?_)
    · exact Gamma_ne_zero_of_re_pos (by rw [zA_re]; norm_num)
    · exact Gamma_ne_zero_of_re_pos (by rw [wB_re]; norm_num)
  have : 0 < Real.cos L * ‖V‖ := mul_pos hcosL (norm_pos_iff.mpr hV)
  linarith

/-- **The phase lemma for every short bracket below height 50**: `0 ≤ a ≤ b ≤ 50` and
`b - a ≤ 1/100`. With `m = 8` and `L = 1/5` the window is inside
`[-0.089, 0.04]` (`sizing.py`), against true increments below `0.0104` at the ten brackets. -/
theorem gammaR_re_pos_short {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hw : b - a ≤ 1 / 100)
    (hb : b ≤ 50) :
    0 < (Gammaℝ (sOf a) * conj (Gammaℝ (sOf b))).re := by
  have hlogpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlogpi' : Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hlog8 : Real.log ((8 : ℕ) : ℝ) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((8 : ℕ) : ℝ) by norm_num)
    norm_num at this ⊢; linarith
  have hd0 : 0 ≤ dl a b := by unfold dl; linarith
  have hd : dl a b ≤ 1 / 200 := by unfold dl; linarith
  have hK0 : 0 ≤ a * b / 4 := by have := mul_nonneg ha (ha.trans hab); linarith
  have hK : a * b / 4 ≤ 625 := by nlinarith
  have hD : ((8 : ℕ) : ℝ) ^ 2 - 1 / 16 = 1023 / 16 := by norm_num
  have hdK : dl a b * (a * b / 4) ≤ 1 / 200 * 625 := mul_le_mul hd hK hK0 (by norm_num)
  have hd3 : dl a b ^ 3 ≤ (1 / 200) ^ 3 := pow_le_pow_left₀ hd0 hd 3
  have hdl : dl a b * Real.log ((8 : ℕ) : ℝ) ≤ 1 / 200 * 7 :=
    mul_le_mul hd hlog8 (Real.log_nonneg (by norm_num)) (by norm_num)
  have hdpi : 0 ≤ dl a b * Real.log Real.pi := mul_nonneg hd0 hlogpi
  have hdpi' : dl a b * Real.log Real.pi ≤ 1 / 200 * 3 :=
    mul_le_mul hd (by linarith) hlogpi (by norm_num)
  refine gammaR_re_pos_tail (L := 1 / 5) (m := 8) ha hab (by norm_num) (by linarith) ?_ ?_
  · nlinarith
  · rw [hD]
    have e : dl a b * (Real.log Real.pi - 1 - Real.log ((8 : ℕ) : ℝ) - a * b / 4 / (1023 / 16))
        - dl a b ^ 3 / (1023 / 16)
        = dl a b * Real.log Real.pi - dl a b - dl a b * Real.log ((8 : ℕ) : ℝ)
          - dl a b * (a * b / 4) * (16 / 1023) - dl a b ^ 3 * (16 / 1023) := by ring
    rw [e]
    nlinarith

/-- **Why the tail window is needed.** At the bracket `(49.77, 49.78)` the lower end of
hunt #132's window (`HardyFirstZero.le_phi`) is below `-π/2`, so the hypothesis `hlo` of
`HardyFirstZero.gammaR_re_pos` fails for every `L < π/2` there. -/
theorem window_132_fails_at_4977 :
    dl (4977 / 100) (4978 / 100) * (Real.log Real.pi - 1 - 2 * ((4977 / 100) * (4978 / 100) / 4))
      - 66 * dl (4977 / 100) (4978 / 100) ^ 3 < -(Real.pi / 2) := by
  have hlogpi' : Real.log Real.pi ≤ Real.pi - 1 := Real.log_le_sub_one_of_pos Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  unfold dl
  linarith

end HardyTenZeros

end ZetaCertificateFile23

/- Source module HardyTenZeros.TenSupport. -/
section ZetaCertificateFile24

/-!
# Any truncation, any short bracket: the support for the ten intervals (hunt `hardy_ten_zeros`)

`HardyFirstZero/BoxSupport.lean` instantiates the order-4 remainder at `N = 30` with two
crude steps, `‖z‖ ≤ |Re z| + |Im z|` and `29^{-1/2} ≤ 1/5`. Here the instantiation takes
any truncation `N` and is sharper:

* `norm_P4_sOf_sq`: `‖s(s+1)(s+2)(s+3)‖² = Π_{j<4} ((j + 1/2)² + t²)` on the critical line,
  an exact rational at a rational height, so any rational `R` with `Π ≤ R²` bounds the
  norm (worth a factor of about 1.16 at `t = 50` against the triangle inequality);
* `emN_bound`: the remainder at truncation `N` is at most `R / ((N-1)³ r (7/2) 720)` for any
  rational `r > 0` with `r² ≤ N - 1`;
* `mainBox`, `cBox_contains`, `zeta_mem_mainBox`: the main term as a box built from a table
  of term boxes, and the inflated box containing `ζ(1/2 + it)`;
* `zero_of_tables`: everything one interval needs, the sign test of
  `HardyFirstZero/Spine.lean`, the phase lemma `gammaR_re_pos_short`, the two boxes and one
  interval product, in one statement whose remaining hypotheses are rational arithmetic.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval HardyFirstZero
open scoped ComplexConjugate

namespace HardyTenZeros

/-- `Π_{j<4} ((j + 1/2)² + t²)`, the squared norm of `s(s+1)(s+2)(s+3)` at `s = 1/2 + it`. -/
noncomputable def q4 (t : ℝ) : ℝ :=
  ((1 / 2) ^ 2 + t ^ 2) * ((3 / 2) ^ 2 + t ^ 2) * ((5 / 2) ^ 2 + t ^ 2) * ((7 / 2) ^ 2 + t ^ 2)

/-- The same polynomial over `ℚ`, for the generated side conditions. -/
def q4Q (t : ℚ) : ℚ :=
  ((1 / 2) ^ 2 + t ^ 2) * ((3 / 2) ^ 2 + t ^ 2) * ((5 / 2) ^ 2 + t ^ 2) * ((7 / 2) ^ 2 + t ^ 2)

lemma q4_cast (t : ℚ) : q4 (t : ℝ) = ((q4Q t : ℚ) : ℝ) := by
  unfold q4 q4Q; push_cast; ring

private lemma normSq_sOf_add (t j : ℝ) : ‖sOf t + j‖ ^ 2 = (1 / 2 + j) ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sOf]
  ring

/-- `‖P4 (1/2 + it)‖² = q4 t`. -/
lemma norm_P4_sOf_sq (t : ℝ) : ‖P4 (sOf t)‖ ^ 2 = q4 t := by
  have h0 := normSq_sOf_add t 0
  have h1 := normSq_sOf_add t 1
  have h2 := normSq_sOf_add t 2
  have h3 := normSq_sOf_add t 3
  simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one] at h0 h1
  have e2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have e3 : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
  rw [e2] at h2
  rw [e3] at h3
  unfold P4 q4
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, h0, h1, h2, h3]
  ring

lemma norm_P4_le {t R : ℝ} (hR0 : 0 ≤ R) (hR : q4 t ≤ R ^ 2) : ‖P4 (sOf t)‖ ≤ R := by
  have h := norm_P4_sOf_sq t
  by_contra hc
  push Not at hc
  have : R ^ 2 < ‖P4 (sOf t)‖ ^ 2 := by
    have := norm_nonneg (P4 (sOf t))
    nlinarith
  linarith

/-- **The remainder at any truncation `N` on the critical line.** -/
theorem emN_bound {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 2 ≤ N) {r R : ℝ} (hr : 0 < r)
    (hr2 : r ^ 2 ≤ (N : ℝ) - 1) (hR0 : 0 ≤ R) (hR : q4 t ≤ R ^ 2) :
    ‖riemannZeta (sOf t) - (∑ i ∈ range N, (i : ℂ) ^ (-sOf t) + (N : ℂ) ^ (1 - sOf t)
        / (sOf t - 1) + (N : ℂ) ^ (-sOf t) / 2 + sOf t / 12 * (N : ℂ) ^ (-sOf t - 1))‖
      ≤ R / (((N : ℝ) - 1) ^ 3 * r * (7 / 2) * 720) := by
  have hQP : sOf t ∈ QP := ⟨by simp [sOf], by simp [sOf, ht]⟩
  refine (zeta_em4_error hQP hN).trans ?_
  rw [sOf_re]
  have hP := norm_P4_le hR0 hR
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := (N : ℝ) - 1 with hx
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-(1 / 2 : ℝ) - 3) ≤ 1 / (x ^ 3 * r) := by
    rw [show (-(1 / 2 : ℝ) - 3) = -(1 / 2) + (-3 : ℝ) by ring,
      Real.rpow_add hx0, Real.rpow_neg hx0.le, Real.rpow_neg hx0.le,
      ← Real.sqrt_eq_rpow, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs : r ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hr2
    have hs0 : 0 < Real.sqrt x := lt_of_lt_of_le hr hs
    rw [one_div, mul_inv, mul_comm]
    gcongr
  have hnn : 0 ≤ x ^ (-(1 / 2 : ℝ) - 3) := Real.rpow_nonneg hx0.le _
  calc ‖P4 (sOf t)‖ * (x ^ (-(1 / 2 : ℝ) - 3) / (1 / 2 + 3)) / 720
      ≤ R * ((1 / (x ^ 3 * r)) / (1 / 2 + 3)) / 720 :=
        div_le_div_of_nonneg_right (mul_le_mul hP
          (div_le_div_of_nonneg_right hpow (by norm_num)) (by positivity) hR0) (by norm_num)
    _ = R / (x ^ 3 * r * (7 / 2) * 720) := by
        have : x ^ 3 * r ≠ 0 := by positivity
        field_simp
        ring

/-! ### Composite terms from their factors

`n^{-s}` is multiplicative over the naturals (`Complex.natCast_mul_natCast_cpow`), so a
composite term box is the coarsened product of its factors' boxes and needs no exp tower
of its own. The lab proved this as `ZetaLean.ComplexInterval.contains_cpow_mul_coarsen` in
`lean/ZetaLean/DHCertSupport.lean`; it is restated here so that this hunt does not import
that module's dependency chain. -/

theorem contains_cpow_mul_coarsen (p : ℕ) {a b : ℕ} {A B : ComplexInterval} {s : ℂ}
    (hA : A.contains ((a : ℂ) ^ (-s))) (hB : B.contains ((b : ℂ) ^ (-s))) :
    ((A.mul B).coarsen p).contains (((a * b : ℕ) : ℂ) ^ (-s)) := by
  have h := contains_mul hA hB
  rw [show (((a * b : ℕ) : ℂ) ^ (-s)) = ((a : ℂ) ^ (-s)) * ((b : ℂ) ^ (-s)) by
    rw [Nat.cast_mul]
    exact Complex.natCast_mul_natCast_cpow a b (-s)]
  exact contains_coarsen p h

/-- The first term, `1^{-s} = 1`, exactly. -/
theorem contains_one_cpow (s : ℂ) :
    (ComplexInterval.exact 1 0).contains (((1 : ℕ) : ℂ) ^ (-s)) := by
  have h := contains_exact 1 0
  rw [Nat.cast_one, Complex.one_cpow]
  convert h using 1
  apply Complex.ext <;> simp

/-! ### The main term as a box -/

/-- Real part of `c_N(s) = N/(s-1) + 1/2 + s/(12N)` at `s = 1/2 + it`. -/
def cRe (N : ℕ) (t : ℚ) : ℚ := N * (-1 / 2) / (1 / 4 + t ^ 2) + 1 / 2 + (1 / 2) / (12 * N)

/-- Imaginary part of `c_N(s)` at `s = 1/2 + it`. -/
def cIm (N : ℕ) (t : ℚ) : ℚ := -(N * t) / (1 / 4 + t ^ 2) + t / (12 * N)

theorem cBox_contains {N : ℕ} (hN : N ≠ 0) (t : ℚ) :
    (ComplexInterval.exact (cRe N t) (cIm N t)).contains
      ((N : ℂ) / (sOf (t : ℝ) - 1) + 1 / 2 + sOf (t : ℝ) / (12 * N)) := by
  have h := contains_exact (cRe N t) (cIm N t)
  set u : ℂ := ((t : ℚ) : ℂ) with hu
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsu : sOf (t : ℝ) = 1 / 2 + u * I := by simp [sOf, hu]
  have hd : (1 / 4 + u ^ 2 : ℂ) ≠ 0 := by
    have h0 : (1 / 4 + t ^ 2 : ℚ) ≠ 0 := by positivity
    have h1 : (((1 / 4 + t ^ 2 : ℚ)) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h0
    rw [hu]; push_cast at h1; exact h1
  have hs1 : (1 / 2 + u * I - 1 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [hu] at this
    norm_num at this
  have key : (N : ℂ) / (1 / 2 + u * I - 1) = (N : ℂ) * (-1 / 2 - u * I) / (1 / 4 + u ^ 2) := by
    rw [div_eq_div_iff hs1 hd]
    linear_combination (N : ℂ) * u ^ 2 * I_sq
  have hz : (⟨((cRe N t : ℚ) : ℝ), ((cIm N t : ℚ) : ℝ)⟩ : ℂ)
      = ((cRe N t : ℚ) : ℂ) + ((cIm N t : ℚ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hsu, key]
  convert h using 1
  rw [hz]
  unfold cRe cIm
  push_cast
  rw [← hu]
  field_simp
  ring

/-- The rectangle for the order-4 main term at `s = 1/2 + it`, from a table of term boxes. -/
def mainBox (T : ℕ → ComplexInterval) (N : ℕ) (t : ℚ) : ComplexInterval :=
  (sumBoxes T N).add ((T N).mul (ComplexInterval.exact (cRe N t) (cIm N t)))

/-- The inflated main-term box contains `ζ(1/2 + it)`. -/
theorem zeta_mem_mainBox {t : ℚ} (ht : 0 < t) {N : ℕ} (hN : 2 ≤ N) {T : ℕ → ComplexInterval}
    (hT : ∀ m < N + 1, (T m).contains ((m : ℂ) ^ (-sOf (t : ℝ))))
    {r R e : ℚ} (hr : 0 < r) (hr2 : r ^ 2 ≤ N - 1) (hR0 : 0 ≤ R) (hR : q4Q t ≤ R ^ 2)
    (he : R / (((N : ℚ) - 1) ^ 3 * r * (7 / 2) * 720) ≤ e) :
    ((mainBox T N t).inflate e).contains (riemannZeta (sOf (t : ℝ))) := by
  set s := sOf (t : ℝ)
  have hM : (mainBox T N t).contains (∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
      + (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by omega)]
    exact contains_add (contains_sumBoxes fun m hm => hT m (by omega))
      (contains_mul (hT N (by omega)) (cBox_contains (by omega) t))
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr2' : (r : ℝ) ^ 2 ≤ (N : ℝ) - 1 := by exact_mod_cast hr2
  have hR0' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR0
  have hR' : q4 (t : ℝ) ≤ (R : ℝ) ^ 2 := by rw [q4_cast]; exact_mod_cast hR
  have he' : (R : ℝ) / (((N : ℝ) - 1) ^ 3 * r * (7 / 2) * 720) ≤ (e : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr he
    push_cast at h1
    exact h1
  exact contains_inflate hM ((emN_bound ht' hN hr' hr2' hR0' hR').trans he')

/-- The upper end of the interval product for `Re(z_a · conj z_b)` over two boxes. -/
def prodHi (A B : ComplexInterval) : ℚ :=
  ((A.re.mul B.re).add (A.im.mul B.im)).hi

/-- **One interval, from its two tables.** Everything a short bracket below height 50
needs: the term tables at both ends, the radius side conditions (rational arithmetic),
and a negative upper end of the interval product. -/
theorem zero_of_tables {a b : ℚ} (ha : 0 < a) (hab : a < b) (hw : b - a ≤ 1 / 100)
    (hb : b ≤ 50) {Na Nb : ℕ} (hNa : 2 ≤ Na) (hNb : 2 ≤ Nb) {TA TB : ℕ → ComplexInterval}
    (hTA : ∀ m < Na + 1, (TA m).contains ((m : ℂ) ^ (-sOf (a : ℝ))))
    (hTB : ∀ m < Nb + 1, (TB m).contains ((m : ℂ) ^ (-sOf (b : ℝ))))
    {ra Ra ea rb Rb eb : ℚ}
    (hra : 0 < ra) (hra2 : ra ^ 2 ≤ Na - 1) (hRa0 : 0 ≤ Ra) (hRa : q4Q a ≤ Ra ^ 2)
    (hea : Ra / (((Na : ℚ) - 1) ^ 3 * ra * (7 / 2) * 720) ≤ ea)
    (hrb : 0 < rb) (hrb2 : rb ^ 2 ≤ Nb - 1) (hRb0 : 0 ≤ Rb) (hRb : q4Q b ≤ Rb ^ 2)
    (heb : Rb / (((Nb : ℚ) - 1) ^ 3 * rb * (7 / 2) * 720) ≤ eb)
    (hneg : prodHi ((mainBox TA Na a).inflate ea) ((mainBox TB Nb b).inflate eb) < 0) :
    ∃ t ∈ Set.Ioo (a : ℝ) b, riemannZeta (1 / 2 + t * I) = 0 := by
  have hA := zeta_mem_mainBox ha hNa hTA hra hra2 hRa0 hRa hea
  have hB := zeta_mem_mainBox (ha.trans hab) hNb hTB hrb hrb2 hRb0 hRb heb
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hw' : (b : ℝ) - a ≤ 1 / 100 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hw
    push_cast at h1
    exact h1
  have hb' : (b : ℝ) ≤ 50 := by exact_mod_cast hb
  refine exists_zero_of_sign_data hab' ?_ (gammaR_re_pos_short ha' hab'.le hw' hb')
  set z := riemannZeta (sOf (a : ℝ))
  set w := riemannZeta (sOf (b : ℝ))
  have hre : (z * conj w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re]
  have hc := Interval.contains_add (Interval.contains_mul hA.1 hB.1)
    (Interval.contains_mul hA.2 hB.2)
  rw [hre]
  have hneg' : (prodHi ((mainBox TA Na a).inflate ea) ((mainBox TB Nb b).inflate eb) : ℝ) < 0 := by
    exact_mod_cast hneg
  exact lt_of_le_of_lt hc.2 hneg'

end HardyTenZeros

end ZetaCertificateFile24

/- Source module RHHeight.LegSupport. -/
section ZetaCertificateFile25

/-!
# Zeta off the critical line: point boxes, and positivity on a horizontal segment

Support for the piece `horizontal_legs` of hunt #137 (`hunts/rh_height_lean/`). Hunt #133's
`HardyTenZeros.zeta_mem_mainBox` boxes `ζ(1/2 + it)`; the horizontal legs of the contour
need `ζ(σ + iT)` for every `σ` in `[1/2, 2]`. Everything here is general in the point; the
numbers live in the generated files `RHHeight/LegsBottom.lean`, `RHHeight/LegsTop*.lean` and
`RHHeight/LegsArg.lean`.

* `cBoxG_contains`, `mainBoxG_contains`: the order-4 main term
  `M_N(s) = Σ_{n<N} n^{-s} + N^{1-s}/(s-1) + N^{-s}/2 + s N^{-s-1}/12` as a box at a
  Gaussian-rational point `s = x + iy`, from a table of term boxes;
* `norm_le_normUp`: a rational upper bound on `‖z‖` over a box, the octagon bound
  `max(X, Y) + (5/12) min(X, Y)` with `X`, `Y` the componentwise maxima;
* `norm_mainTerm_sub_le`: along a horizontal segment the main term moves by at most
  `(σ - a) L`, termwise from `‖n^{-s} - n^{-w}‖ ≤ (σ - a) log n ‖n^{-w}‖`;
* `norm_zeta_sub_mainTerm_le`: hunt #132's order-4 remainder `zeta_em4_error`, made uniform
  over the segment;
* `re_pos_of_segment`: `Re ζ(σ + iy) > 0` for every `σ` in `[a, b]`, from one table at the
  left end and one rational inequality;
* `zeta_mem_pointBox`, `arg_mem_of_box`: a box containing `ζ` at one point, and the
  argument bounds a box in the open right half-plane gives.

**The segment inequality.** Let `0 < a ≤ σ ≤ b`, `0 < y`, `2 ≤ N`, `w = a + iy`. Then

    Re ζ(σ + iy) ≥ Re M_N(w) - (σ - a) L - R,
    L = Σ_{n<N} log n ‖n^{-w}‖ + ‖N^{-w}‖ (log N (N/y + 1/2 + (b+y)/(12N)) + N/y² + 1/(12N)),
    R = P ‖(N-1)^{-w}‖ / ((N-1)³ · 720 · (a+3)),   P² ≥ Π_{j<4} ((b+j)² + y²).

`L` comes from `n^{-(σ+iy)} = n^{-w} n^{-(σ-a)}` and `0 ≤ 1 - n^{-δ} ≤ δ log n`, and from
`|c_N(s)| ≤ N/y + 1/2 + (b+y)/(12N)`, `|c_N(s) - c_N(w)| ≤ (σ-a)(N/y² + 1/(12N))`; `R` is
`zeta_em4_error` with `‖P4 s‖` taken at `b`, the power `(N-1)^{-σ-3}` at `a`, and
`(N-1)^{-a} = ‖(N-1)^{-w}‖`. In the rational check (`segSlack`) every norm `‖n^{-w}‖` is
replaced by `normUp` of its term box and every `log n` by `logTab n`, both upper bounds, so
the check reads only the table at the left end.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval HardyFirstZero

namespace RHHeight.Legs

/-! ### Points and the main term -/

/-- The Gaussian-rational point `x + iy`. -/
noncomputable def ptQ (x y : ℚ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] lemma ptQ_re (x y : ℚ) : (ptQ x y).re = x := by simp [ptQ]

@[simp] lemma ptQ_im (x y : ℚ) : (ptQ x y).im = y := by simp [ptQ]

lemma ptQ_ne_zero (x : ℚ) {y : ℚ} (hy : y ≠ 0) : ptQ x y ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hy this

lemma exact_contains_ptQ (x y : ℚ) : (ComplexInterval.exact x y).contains (ptQ x y) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [ComplexInterval.exact, Interval.exact]

/-- The order-4 Euler-Maclaurin main term that `zeta_em4_error` subtracts. -/
noncomputable def mainTerm (N : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) + (N : ℂ) ^ (-s) / 2
    + s / 12 * (N : ℂ) ^ (-s - 1)

/-- `c_N(s) = N/(s-1) + 1/2 + s/(12N)`, so that `M_N(s) = Σ_{n<N} n^{-s} + N^{-s} c_N(s)`. -/
noncomputable def cN (N : ℕ) (s : ℂ) : ℂ := (N : ℂ) / (s - 1) + 1 / 2 + s / (12 * N)

lemma mainTerm_eq (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    mainTerm N s = ∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (-s) * cN N s := by
  unfold mainTerm cN
  exact main_eq s hN

/-- Real part of `c_N(x + iy)`. -/
def cReG (N : ℕ) (x y : ℚ) : ℚ := N * (x - 1) / ((x - 1) ^ 2 + y ^ 2) + 1 / 2 + x / (12 * N)

/-- Imaginary part of `c_N(x + iy)`. -/
def cImG (N : ℕ) (x y : ℚ) : ℚ := -(N * y) / ((x - 1) ^ 2 + y ^ 2) + y / (12 * N)

theorem cBoxG_contains {N : ℕ} (hN : N ≠ 0) (x y : ℚ) (hy : y ≠ 0) :
    (ComplexInterval.exact (cReG N x y) (cImG N x y)).contains (cN N (ptQ x y)) := by
  have h := contains_exact (cReG N x y) (cImG N x y)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hdq : ((x - 1) ^ 2 + y ^ 2 : ℚ) ≠ 0 := by positivity
  have hd : (((x : ℂ) - 1) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by
    have h1 : ((((x - 1) ^ 2 + y ^ 2 : ℚ)) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hdq
    push_cast at h1
    exact h1
  have hs1 : ((x : ℂ) + (y : ℂ) * I - 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
    exact hy this
  have key : (N : ℂ) / ((x : ℂ) + (y : ℂ) * I - 1)
      = (N : ℂ) * (((x : ℂ) - 1) - (y : ℂ) * I) / (((x : ℂ) - 1) ^ 2 + (y : ℂ) ^ 2) := by
    rw [div_eq_div_iff hs1 hd]
    linear_combination (N : ℂ) * (y : ℂ) ^ 2 * I_sq
  have hz : (⟨((cReG N x y : ℚ) : ℝ), ((cImG N x y : ℚ) : ℝ)⟩ : ℂ)
      = ((cReG N x y : ℚ) : ℂ) + ((cImG N x y : ℚ) : ℂ) * I := by
    apply Complex.ext <;> simp
  unfold cN ptQ
  rw [key]
  convert h using 1
  rw [hz]
  unfold cReG cImG
  push_cast
  field_simp
  ring

/-- The rectangle for the order-4 main term at `x + iy`, from a table of term boxes. -/
def mainBoxG (T : ℕ → ComplexInterval) (N : ℕ) (x y : ℚ) : ComplexInterval :=
  (sumBoxes T N).add ((T N).mul (ComplexInterval.exact (cReG N x y) (cImG N x y)))

theorem mainBoxG_contains {x y : ℚ} (hy : y ≠ 0) {N : ℕ} (hN : N ≠ 0)
    {T : ℕ → ComplexInterval} (hT : ∀ m < N + 1, (T m).contains ((m : ℂ) ^ (-ptQ x y))) :
    (mainBoxG T N x y).contains (mainTerm N (ptQ x y)) := by
  rw [mainTerm_eq N hN]
  exact contains_add (contains_sumBoxes fun m hm => hT m (by omega))
    (contains_mul (hT N (by omega)) (cBoxG_contains hN x y hy))

/-! ### A norm bound read off a box -/

/-- The componentwise maxima `X = max |re|`, `Y = max |im|` of a box, combined by the octagon
bound `√(X² + Y²) ≤ max(X, Y) + (5/12) min(X, Y)` (`5/12 > √2 - 1`). -/
def normUp (B : ComplexInterval) : ℚ :=
  max (max |B.re.lo| |B.re.hi|) (max |B.im.lo| |B.im.hi|)
    + 5 / 12 * min (max |B.re.lo| |B.re.hi|) (max |B.im.lo| |B.im.hi|)

private lemma abs_le_max_abs {lo t hi : ℝ} (h1 : lo ≤ t) (h2 : t ≤ hi) : |t| ≤ max |lo| |hi| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc -(max |lo| |hi|) ≤ -|lo| := neg_le_neg (le_max_left _ _)
      _ ≤ lo := neg_abs_le lo
      _ ≤ t := h1
  · calc t ≤ hi := h2
      _ ≤ |hi| := le_abs_self hi
      _ ≤ max |lo| |hi| := le_max_right _ _

theorem norm_le_normUp {B : ComplexInterval} {z : ℂ} (h : B.contains z) :
    ‖z‖ ≤ (normUp B : ℝ) := by
  set X : ℝ := ((max |B.re.lo| |B.re.hi| : ℚ) : ℝ) with hX
  set Y : ℝ := ((max |B.im.lo| |B.im.hi| : ℚ) : ℝ) with hY
  have hre : |z.re| ≤ X := by
    rw [hX]; push_cast; exact abs_le_max_abs h.1.1 h.1.2
  have him : |z.im| ≤ Y := by
    rw [hY]; push_cast; exact abs_le_max_abs h.2.1 h.2.2
  have hX0 : 0 ≤ X := (abs_nonneg _).trans hre
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans him
  have hU : (normUp B : ℝ) = max X Y + 5 / 12 * min X Y := by
    rw [hX, hY, normUp]; push_cast; ring
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2 : z.re ^ 2 ≤ X ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  have him2 : z.im ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hoct : X ^ 2 + Y ^ 2 ≤ (max X Y + 5 / 12 * min X Y) ^ 2 := by
    rcases le_total X Y with hxy | hxy
    · rw [max_eq_right hxy, min_eq_left hxy]; nlinarith
    · rw [max_eq_left hxy, min_eq_right hxy]; nlinarith
  have hU0 : 0 ≤ max X Y + 5 / 12 * min X Y := by
    have := le_max_left X Y
    have := le_min hX0 hY0
    linarith
  rw [hU]
  by_contra hc
  push Not at hc
  have := norm_nonneg z
  nlinarith

lemma normUp_nonneg (B : ComplexInterval) : (0 : ℝ) ≤ normUp B := by
  have h1 : (0 : ℚ) ≤ max |B.re.lo| |B.re.hi| := le_max_of_le_left (abs_nonneg _)
  have h2 : (0 : ℚ) ≤ max |B.im.lo| |B.im.hi| := le_max_of_le_left (abs_nonneg _)
  have h3 : (0 : ℚ) ≤ normUp B := by
    unfold normUp
    have h3 : (0 : ℚ) ≤ max (max |B.re.lo| |B.re.hi|) (max |B.im.lo| |B.im.hi|) :=
      le_max_of_le_left h1
    have := le_min h1 h2
    linarith
  exact_mod_cast h3

/-! ### Logarithms -/

/-- A reduction exponent with `n < 2 ^ kOf n` for `n < 64`. -/
def kOf (n : ℕ) : ℕ :=
  if n < 2 then 1 else if n < 4 then 2 else if n < 8 then 3 else if n < 16 then 4
    else if n < 32 then 5 else 6

lemma lt_two_pow_kOf {n : ℕ} (hn : n < 64) : n < 2 ^ kOf n := by
  unfold kOf
  split_ifs <;> omega

/-- A rational upper bound for `log n`, read off `ZetaLean.Interval.logQ`. -/
def logTab (n : ℕ) : ℚ := if n < 2 then 0 else (Interval.logQ 20 (kOf n) (n : ℚ)).hi

theorem log_le_logTab {n : ℕ} (hn : n < 64) : Real.log n ≤ (logTab n : ℝ) := by
  unfold logTab
  split_ifs with h2
  · interval_cases n <;> simp
  · have hk := lt_two_pow_kOf hn
    have hq : ((n : ℚ) : ℝ) = (n : ℝ) := by push_cast; rfl
    have h0 : (0 : ℚ) < (n : ℚ) / 2 ^ kOf n := by
      have : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have h2' : (n : ℚ) / 2 ^ kOf n < 2 := by
      have hk' : (n : ℚ) < 2 ^ kOf n := by exact_mod_cast hk
      have hp : (0 : ℚ) < 2 ^ kOf n := by positivity
      rw [div_lt_iff₀ hp]
      linarith
    have := (Interval.contains_logQ (n := 20) h0 h2').2
    rw [hq] at this
    exact this

lemma logTab_nonneg {n : ℕ} (hn : n < 64) : (0 : ℝ) ≤ logTab n :=
  (Real.log_natCast_nonneg n).trans (log_le_logTab hn)

/-! ### Moving along a horizontal segment -/

/-- `n^{-s} = n^{-w} · n^{-(Re s - Re w)}` when `s - w` is real. -/
lemma cpow_split {n : ℕ} (hn : 1 ≤ n) {s w : ℂ} (him : s.im = w.im) :
    (n : ℂ) ^ (-s) = (n : ℂ) ^ (-w) * (((n : ℝ) ^ (-(s.re - w.re)) : ℝ) : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs : -s = -w + ((-(s.re - w.re) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp [him]
  rw [hs, cpow_add _ _ hn0, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- `|n^{-δ} - 1| ≤ δ log n` for `δ ≥ 0`. -/
lemma abs_rpow_neg_sub_one_le {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    |(n : ℝ) ^ (-δ) - 1| ≤ δ * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hle : (n : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hge : 1 - δ * Real.log n ≤ (n : ℝ) ^ (-δ) := by
    rw [Real.rpow_def_of_pos hn0]
    have := Real.add_one_le_exp (Real.log n * -δ)
    linarith
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- **One term**: `‖n^{-s} - n^{-w}‖ ≤ (Re s - Re w) log n ‖n^{-w}‖` when `s - w ≥ 0` is real. -/
theorem norm_cpow_sub_le (n : ℕ) {s w : ℂ} (him : s.im = w.im) (hw : w.im ≠ 0)
    (hre : w.re ≤ s.re) :
    ‖(n : ℂ) ^ (-s) - (n : ℂ) ^ (-w)‖ ≤ (s.re - w.re) * Real.log n * ‖(n : ℂ) ^ (-w)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : -s ≠ 0 := by
      intro h; apply hw; rw [← him]; simpa using congrArg Complex.im h
    have hw0 : -w ≠ 0 := by
      intro h; apply hw; simpa using congrArg Complex.im h
    simp [zero_cpow hs0, zero_cpow hw0]
  · rw [cpow_split hn him]
    rw [show (n : ℂ) ^ (-w) * (((n : ℝ) ^ (-(s.re - w.re)) : ℝ) : ℂ) - (n : ℂ) ^ (-w)
        = (n : ℂ) ^ (-w) * ((((n : ℝ) ^ (-(s.re - w.re)) - 1 : ℝ)) : ℂ) by push_cast; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := abs_rpow_neg_sub_one_le hn (sub_nonneg.mpr hre)
    have h0 := norm_nonneg ((n : ℂ) ^ (-w))
    calc ‖(n : ℂ) ^ (-w)‖ * |(n : ℝ) ^ (-(s.re - w.re)) - 1|
        ≤ ‖(n : ℂ) ^ (-w)‖ * ((s.re - w.re) * Real.log n) := mul_le_mul_of_nonneg_left h h0
      _ = _ := by ring

lemma norm_sub_one_ge {s : ℂ} : |s.im| ≤ ‖s - 1‖ := by
  have := Complex.abs_im_le_norm (s - 1)
  simpa using this

/-- `‖c_N(s)‖ ≤ N/Im s + 1/2 + (b + Im s)/(12N)` for `0 ≤ Re s ≤ b`, `Im s > 0`. -/
theorem norm_cN_le {N : ℕ} (hN : N ≠ 0) {s : ℂ} (him : 0 < s.im) (hre : 0 ≤ s.re) {b : ℝ}
    (hb : s.re ≤ b) : ‖cN N s‖ ≤ N / s.im + 1 / 2 + (b + s.im) / (12 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 : ‖(N : ℂ) / (s - 1)‖ ≤ N / s.im := by
    rw [norm_div, Complex.norm_natCast]
    have h := (abs_of_pos him) ▸ (norm_sub_one_ge (s := s))
    exact div_le_div_of_nonneg_left hN'.le him h
  have h2 : ‖s / (12 * (N : ℂ))‖ ≤ (b + s.im) / (12 * N) := by
    rw [norm_div, show (12 * (N : ℂ)) = ((12 * N : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hre, abs_of_pos him] at h
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold cN
  calc ‖(N : ℂ) / (s - 1) + 1 / 2 + s / (12 * N)‖
      ≤ ‖(N : ℂ) / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖s / (12 * (N : ℂ))‖ := norm_add₃_le
    _ ≤ N / s.im + 1 / 2 + (b + s.im) / (12 * N) := by
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        linarith

/-- `‖c_N(s) - c_N(w)‖ ≤ (Re s - Re w)(N/(Im w)² + 1/(12N))` when `s - w ≥ 0` is real. -/
theorem norm_cN_sub_le {N : ℕ} (hN : N ≠ 0) {s w : ℂ} (him : s.im = w.im) (hpos : 0 < w.im)
    (hre : w.re ≤ s.re) :
    ‖cN N s - cN N w‖ ≤ (s.re - w.re) * (N / w.im ^ 2 + 1 / (12 * N)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set δ : ℝ := s.re - w.re with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hre
  have hsw : s = w + (δ : ℂ) := by apply Complex.ext <;> simp [hδ, him]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [him] at this; linarith
  have hw1 : w - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hdiff : cN N s - cN N w
      = -((N : ℂ) * δ / ((s - 1) * (w - 1))) + (δ : ℂ) / (12 * N) := by
    unfold cN
    rw [hsw] at hs1 ⊢
    field_simp
    ring
  rw [hdiff]
  have hns : |w.im| ≤ ‖s - 1‖ := by rw [← him]; exact norm_sub_one_ge
  have hnw : |w.im| ≤ ‖w - 1‖ := norm_sub_one_ge
  rw [abs_of_pos hpos] at hns hnw
  have e1 : ‖-((N : ℂ) * δ / ((s - 1) * (w - 1)))‖ ≤ δ * (N / w.im ^ 2) := by
    rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hδ0]
    have hprod : w.im ^ 2 ≤ ‖s - 1‖ * ‖w - 1‖ := by
      rw [sq]; exact mul_le_mul hns hnw hpos.le (norm_nonneg _)
    have hw2 : 0 < w.im ^ 2 := by positivity
    calc (N : ℝ) * δ / (‖s - 1‖ * ‖w - 1‖) ≤ N * δ / w.im ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) hw2 hprod
      _ = δ * (N / w.im ^ 2) := by ring
  have e2 : ‖(δ : ℂ) / (12 * (N : ℂ))‖ = δ * (1 / (12 * N)) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0,
      show (12 * (N : ℂ)) = ((12 * N : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  calc ‖-((N : ℂ) * δ / ((s - 1) * (w - 1))) + (δ : ℂ) / (12 * N)‖
      ≤ ‖-((N : ℂ) * δ / ((s - 1) * (w - 1)))‖ + ‖(δ : ℂ) / (12 * (N : ℂ))‖ := norm_add_le _ _
    _ ≤ δ * (N / w.im ^ 2) + δ * (1 / (12 * N)) := by rw [e2]; linarith
    _ = δ * (N / w.im ^ 2 + 1 / (12 * N)) := by ring

/-- The `N^{-s} c_N(s)` part of the main term along the segment. -/
theorem norm_tail_sub_le {N : ℕ} (hN : 1 ≤ N) {s w : ℂ} (him : s.im = w.im) (hpos : 0 < w.im)
    (hre : w.re ≤ s.re) (hw0 : 0 ≤ w.re) {b : ℝ} (hb : s.re ≤ b) :
    ‖(N : ℂ) ^ (-s) * cN N s - (N : ℂ) ^ (-w) * cN N w‖
      ≤ (s.re - w.re) * (‖(N : ℂ) ^ (-w)‖ * (Real.log N * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
          + (N / w.im ^ 2 + 1 / (12 * N)))) := by
  have hN0 : N ≠ 0 := by omega
  set δ : ℝ := s.re - w.re with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hre
  set r : ℝ := (N : ℝ) ^ (-δ) with hr
  rw [cpow_split hN him]
  rw [show (N : ℂ) ^ (-w) * ((r : ℝ) : ℂ) * cN N s - (N : ℂ) ^ (-w) * cN N w
      = (N : ℂ) ^ (-w) * (((r - 1 : ℝ) : ℂ) * cN N s + (cN N s - cN N w)) by push_cast; ring]
  rw [norm_mul]
  have hc := norm_cN_le hN0 (him ▸ hpos) (hw0.trans hre) hb
  rw [him] at hc
  have hcd := norm_cN_sub_le hN0 him hpos hre
  have hr1 := abs_rpow_neg_sub_one_le hN hδ0
  have hin : ‖((r - 1 : ℝ) : ℂ) * cN N s + (cN N s - cN N w)‖
      ≤ δ * (Real.log N * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
          + (N / w.im ^ 2 + 1 / (12 * N))) := by
    calc ‖((r - 1 : ℝ) : ℂ) * cN N s + (cN N s - cN N w)‖
        ≤ ‖((r - 1 : ℝ) : ℂ) * cN N s‖ + ‖cN N s - cN N w‖ := norm_add_le _ _
      _ = |r - 1| * ‖cN N s‖ + ‖cN N s - cN N w‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (δ * Real.log N) * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
            + δ * (N / w.im ^ 2 + 1 / (12 * N)) := by
          gcongr
      _ = _ := by ring
  calc ‖(N : ℂ) ^ (-w)‖ * ‖((r - 1 : ℝ) : ℂ) * cN N s + (cN N s - cN N w)‖
      ≤ ‖(N : ℂ) ^ (-w)‖ * (δ * (Real.log N * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
          + (N / w.im ^ 2 + 1 / (12 * N)))) := mul_le_mul_of_nonneg_left hin (norm_nonneg _)
    _ = _ := by ring

/-- **The main term along a horizontal segment.** -/
theorem norm_mainTerm_sub_le {N : ℕ} (hN : 1 ≤ N) {s w : ℂ} (him : s.im = w.im)
    (hpos : 0 < w.im) (hre : w.re ≤ s.re) (hw0 : 0 ≤ w.re) {b : ℝ} (hb : s.re ≤ b) :
    ‖mainTerm N s - mainTerm N w‖ ≤ (s.re - w.re) *
      (∑ i ∈ range N, Real.log i * ‖(i : ℂ) ^ (-w)‖
        + ‖(N : ℂ) ^ (-w)‖ * (Real.log N * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
          + (N / w.im ^ 2 + 1 / (12 * N)))) := by
  have hN0 : N ≠ 0 := by omega
  rw [mainTerm_eq N hN0, mainTerm_eq N hN0]
  rw [show ∑ i ∈ range N, (i : ℂ) ^ (-s) + (N : ℂ) ^ (-s) * cN N s
      - (∑ i ∈ range N, (i : ℂ) ^ (-w) + (N : ℂ) ^ (-w) * cN N w)
      = ∑ i ∈ range N, ((i : ℂ) ^ (-s) - (i : ℂ) ^ (-w))
        + ((N : ℂ) ^ (-s) * cN N s - (N : ℂ) ^ (-w) * cN N w) by
    rw [Finset.sum_sub_distrib]; ring]
  have hsum : ‖∑ i ∈ range N, ((i : ℂ) ^ (-s) - (i : ℂ) ^ (-w))‖
      ≤ (s.re - w.re) * ∑ i ∈ range N, Real.log i * ‖(i : ℂ) ^ (-w)‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have := norm_cpow_sub_le i him hpos.ne' hre
    linarith
  have htail := norm_tail_sub_le hN him hpos hre hw0 hb
  calc _ ≤ ‖∑ i ∈ range N, ((i : ℂ) ^ (-s) - (i : ℂ) ^ (-w))‖
        + ‖(N : ℂ) ^ (-s) * cN N s - (N : ℂ) ^ (-w) * cN N w‖ := norm_add_le _ _
    _ ≤ _ := by rw [mul_add]; linarith

/-! ### The rational Lipschitz constant -/

/-- `Σ_{i<n} logTab i · normUp (T i)`. -/
def lipSum (T : ℕ → ComplexInterval) : ℕ → ℚ
  | 0 => 0
  | n + 1 => lipSum T n + logTab n * normUp (T n)

/-- The Lipschitz constant of the main term on `[a, b] + iy`, from the table at `a + iy`. -/
def lipL (T : ℕ → ComplexInterval) (N : ℕ) (b y : ℚ) : ℚ :=
  lipSum T N + normUp (T N) * (logTab N * (N / y + 1 / 2 + (b + y) / (12 * N))
    + (N / y ^ 2 + 1 / (12 * N)))

lemma sum_le_lipSum {T : ℕ → ComplexInterval} {w : ℂ} :
    ∀ {n : ℕ}, n < 64 → (∀ m < n, (T m).contains ((m : ℂ) ^ (-w))) →
      ∑ i ∈ range n, Real.log i * ‖(i : ℂ) ^ (-w)‖ ≤ (lipSum T n : ℝ)
  | 0, _, _ => by simp [lipSum]
  | n + 1, h64, h => by
    rw [Finset.sum_range_succ, lipSum]
    push_cast
    have ih := sum_le_lipSum (T := T) (w := w) (n := n) (by omega) fun m hm => h m (by omega)
    have h1 := log_le_logTab (n := n) (by omega)
    have h2 := norm_le_normUp (h n (by omega))
    have h3 := Real.log_natCast_nonneg n
    have h4 := norm_nonneg ((n : ℂ) ^ (-w))
    have := mul_le_mul h1 h2 h4 (logTab_nonneg (by omega))
    linarith

/-! ### The remainder, uniformly on the segment -/

/-- `Π_{j<4} ((x + j)² + y²)`: the squared norm of `s(s+1)(s+2)(s+3)` at `s = x + iy`. -/
def q4G (x y : ℚ) : ℚ :=
  (x ^ 2 + y ^ 2) * ((x + 1) ^ 2 + y ^ 2) * ((x + 2) ^ 2 + y ^ 2) * ((x + 3) ^ 2 + y ^ 2)

/-- The same polynomial over `ℝ`. -/
noncomputable def q4R (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) * ((x + 1) ^ 2 + y ^ 2) * ((x + 2) ^ 2 + y ^ 2) * ((x + 3) ^ 2 + y ^ 2)

lemma q4G_cast (x y : ℚ) : ((q4G x y : ℚ) : ℝ) = q4R x y := by
  unfold q4G q4R; push_cast; ring

lemma norm_P4_sq (s : ℂ) : ‖P4 s‖ ^ 2 = q4R s.re s.im := by
  have h : ∀ j : ℝ, ‖s + j‖ ^ 2 = (s.re + j) ^ 2 + s.im ^ 2 := by
    intro j
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one] at h0 h1
  have e2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
  have e3 : ((3 : ℝ) : ℂ) = (3 : ℂ) := by norm_num
  rw [e2] at h2
  rw [e3] at h3
  unfold P4 q4R
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, h0, h1, h2, h3]

/-- `‖P4 s‖ ≤ P` whenever `0 ≤ Re s ≤ b` and `q4R b (Im s) ≤ P²`. -/
lemma norm_P4_le {s : ℂ} (h0 : 0 ≤ s.re) {b : ℝ} (hb : s.re ≤ b) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : q4R b s.im ≤ P ^ 2) : ‖P4 s‖ ≤ P := by
  have hsq := norm_P4_sq s
  have hmono : q4R s.re s.im ≤ q4R b s.im := by
    unfold q4R
    have e0 : s.re ^ 2 + s.im ^ 2 ≤ b ^ 2 + s.im ^ 2 := by nlinarith
    have e1 : (s.re + 1) ^ 2 + s.im ^ 2 ≤ (b + 1) ^ 2 + s.im ^ 2 := by nlinarith
    have e2 : (s.re + 2) ^ 2 + s.im ^ 2 ≤ (b + 2) ^ 2 + s.im ^ 2 := by nlinarith
    have e3 : (s.re + 3) ^ 2 + s.im ^ 2 ≤ (b + 3) ^ 2 + s.im ^ 2 := by nlinarith
    exact mul_le_mul (mul_le_mul (mul_le_mul e0 e1 (by positivity) (by positivity)) e2
      (by positivity) (by positivity)) e3 (by positivity) (by positivity)
  by_contra hc
  push Not at hc
  have := norm_nonneg (P4 s)
  nlinarith

/-- **The order-4 remainder, uniformly on a horizontal segment**: for `s = σ + iy` with
`a ≤ σ ≤ b` and `w = a + iy`, `0 < a`, `0 < y`,
`‖ζ(s) - M_N(s)‖ ≤ P ‖(N-1)^{-w}‖ / ((N-1)³ · 720 · (a + 3))` once `q4R b y ≤ P²`. -/
theorem norm_zeta_sub_mainTerm_le {N : ℕ} (hN : 2 ≤ N) {s w : ℂ} (him : s.im = w.im)
    (hpos : 0 < w.im) (hre : w.re ≤ s.re) (hw0 : 0 < w.re) {b : ℝ} (hb : s.re ≤ b) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : q4R b w.im ≤ P ^ 2) :
    ‖riemannZeta s - mainTerm N s‖
      ≤ P * ‖((N - 1 : ℕ) : ℂ) ^ (-w)‖ / (((N : ℝ) - 1) ^ 3 * 720 * (w.re + 3)) := by
  have hQP : s ∈ QP := ⟨by linarith, by rw [him]; exact hpos⟩
  have h := zeta_em4_error hQP hN
  refine h.trans ?_
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := (N : ℝ) - 1 with hx
  have hx1 : 1 ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  have hP4 : ‖P4 s‖ ≤ P := norm_P4_le (by linarith) hb hP0 (by rw [him]; exact hP)
  have hpow : x ^ (-s.re - 3) ≤ x ^ (-w.re) / x ^ 3 := by
    calc x ^ (-s.re - 3) ≤ x ^ (-w.re - 3) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ (-w.re) * x ^ (-(3 : ℝ)) := by rw [← Real.rpow_add hx0]; ring_nf
      _ = x ^ (-w.re) / x ^ 3 := by
          rw [Real.rpow_neg hx0.le (3 : ℝ), show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, div_eq_mul_inv]
  have hnorm : ‖((N - 1 : ℕ) : ℂ) ^ (-w)‖ = x ^ (-w.re) := by
    rw [norm_natCast_cpow_of_pos (by omega : 0 < N - 1), Complex.neg_re,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hnorm]
  have hnum0 : 0 ≤ x ^ (-w.re) / x ^ 3 := by positivity
  have hd1 : x ^ (-s.re - 3) / (s.re + 3) ≤ x ^ (-w.re) / x ^ 3 / (s.re + 3) :=
    div_le_div_of_nonneg_right hpow (by linarith)
  have hd2 : x ^ (-w.re) / x ^ 3 / (s.re + 3) ≤ x ^ (-w.re) / x ^ 3 / (w.re + 3) :=
    div_le_div_of_nonneg_left hnum0 (by linarith) (by linarith)
  have hq0 : 0 ≤ x ^ (-s.re - 3) / (s.re + 3) := by
    have : 0 < s.re + 3 := by linarith
    positivity
  calc ‖P4 s‖ * (x ^ (-s.re - 3) / (s.re + 3)) / 720
      ≤ P * (x ^ (-w.re) / x ^ 3 / (w.re + 3)) / 720 :=
        div_le_div_of_nonneg_right (mul_le_mul hP4 (hd1.trans hd2) hq0 hP0) (by norm_num)
    _ = P * x ^ (-w.re) / (x ^ 3 * 720 * (w.re + 3)) := by
        have : x ^ 3 ≠ 0 := by positivity
        have : w.re + 3 ≠ 0 := by linarith
        field_simp

/-- The rational remainder radius on `[a, b] + iy`, from the table at `a + iy`. -/
def remR (T : ℕ → ComplexInterval) (N : ℕ) (a P : ℚ) : ℚ :=
  P * normUp (T (N - 1)) / (((N : ℚ) - 1) ^ 3 * 720 * (a + 3))

lemma rem_le_remR {T : ℕ → ComplexInterval} {N : ℕ} (hN : 2 ≤ N) {a P : ℚ} (ha : 0 < a)
    (hP0 : 0 ≤ P) {w : ℂ} (hwre : w.re = a)
    (hT : (T (N - 1)).contains (((N - 1 : ℕ) : ℂ) ^ (-w))) :
    (P : ℝ) * ‖((N - 1 : ℕ) : ℂ) ^ (-w)‖ / (((N : ℝ) - 1) ^ 3 * 720 * (w.re + 3))
      ≤ (remR T N a P : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hP0' : (0 : ℝ) ≤ P := by exact_mod_cast hP0
  have hD : 0 < ((N : ℝ) - 1) ^ 3 * 720 * ((a : ℝ) + 3) := by
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  unfold remR
  push_cast
  rw [hwre]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_le_normUp hT) hP0') hD.le

/-! ### Positivity on a segment -/

/-- The rational slack of one segment: the real part of the main-term box at the left end,
minus the variation of the main term along the segment, minus the remainder radius. -/
def segSlack (T : ℕ → ComplexInterval) (N : ℕ) (a b y P : ℚ) : ℚ :=
  (mainBoxG T N a y).re.lo - (b - a) * lipL T N b y - remR T N a P

/-- **Positivity of `Re ζ` on a horizontal segment.** For `0 < a ≤ σ ≤ b`, `0 < y` and
`2 ≤ N < 64`: a table of boxes for `m^{-(a+iy)}`, `m ≤ N`, a rational `P` with
`q4G b y ≤ P²`, and a positive `segSlack` give `Re ζ(σ + iy) > 0`. -/
theorem re_pos_of_segment {a b y : ℚ} (ha : 0 < a) (hy : 0 < y) {N : ℕ} (hN : 2 ≤ N)
    (hN64 : N < 64) {T : ℕ → ComplexInterval}
    (hT : ∀ m < N + 1, (T m).contains ((m : ℂ) ^ (-ptQ a y)))
    {P : ℚ} (hP0 : 0 ≤ P) (hP : q4G b y ≤ P ^ 2) (hslack : 0 < segSlack T N a b y P)
    (σ : ℝ) (hσa : (a : ℝ) ≤ σ) (hσb : σ ≤ b) :
    0 < (riemannZeta ((σ : ℂ) + (y : ℂ) * I)).re := by
  set s : ℂ := (σ : ℂ) + (y : ℂ) * I with hs
  set w : ℂ := ptQ a y with hw
  have hsre : s.re = σ := by simp [hs]
  have him : s.im = w.im := by simp [hs, hw]
  have hwre : w.re = a := ptQ_re a y
  have hwim : w.im = y := ptQ_im a y
  have hpos : (0 : ℝ) < w.im := by rw [hwim]; exact_mod_cast hy
  have hre : w.re ≤ s.re := by rw [hwre, hsre]; exact hσa
  have hw0 : (0 : ℝ) < w.re := by rw [hwre]; exact_mod_cast ha
  have hb : s.re ≤ (b : ℝ) := by rw [hsre]; exact hσb
  have hN0 : N ≠ 0 := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  -- the main-term box at the left end
  have hB := mainBoxG_contains (x := a) (y := y) hy.ne' hN0 hT
  have hlo : ((mainBoxG T N a y).re.lo : ℝ) ≤ (mainTerm N w).re := hB.1.1
  -- the variation along the segment
  have hvar := norm_mainTerm_sub_le (by omega : 1 ≤ N) him hpos hre hw0.le hb
  set Lr : ℝ := ∑ i ∈ range N, Real.log i * ‖(i : ℂ) ^ (-w)‖
      + ‖(N : ℂ) ^ (-w)‖ * (Real.log N * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
        + (N / w.im ^ 2 + 1 / (12 * N))) with hLr
  have hLr0 : 0 ≤ Lr := by
    have h1 : 0 ≤ ∑ i ∈ range N, Real.log i * ‖(i : ℂ) ^ (-w)‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (Real.log_natCast_nonneg i) (norm_nonneg _)
    have h2 := Real.log_natCast_nonneg N
    have hb0 : (0 : ℝ) ≤ b := by linarith
    have h3 : 0 ≤ Real.log N * (N / w.im + 1 / 2 + (b + w.im) / (12 * N))
        + (N / w.im ^ 2 + 1 / (12 * N)) := by positivity
    have h4 := mul_nonneg (norm_nonneg ((N : ℂ) ^ (-w))) h3
    linarith
  have hLL : Lr ≤ (lipL T N b y : ℝ) := by
    have hsum := sum_le_lipSum (T := T) (w := w) (n := N) hN64 fun m hm => hT m (by omega)
    have hTN := norm_le_normUp (hT N (by omega))
    have hlogN := log_le_logTab hN64
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy
    have hb0 : (0 : ℝ) ≤ b := by linarith
    have hC1 : (0 : ℝ) ≤ N / (y : ℝ) + 1 / 2 + (b + y) / (12 * N) := by positivity
    have hC2 : (0 : ℝ) ≤ N / (y : ℝ) ^ 2 + 1 / (12 * N) := by positivity
    have hin : Real.log N * (N / (y : ℝ) + 1 / 2 + (b + y) / (12 * N))
        + (N / (y : ℝ) ^ 2 + 1 / (12 * N))
        ≤ (logTab N : ℝ) * (N / (y : ℝ) + 1 / 2 + (b + y) / (12 * N))
          + (N / (y : ℝ) ^ 2 + 1 / (12 * N)) := by
      have := mul_le_mul_of_nonneg_right hlogN hC1
      linarith
    have hin0 : 0 ≤ Real.log N * (N / (y : ℝ) + 1 / 2 + (b + y) / (12 * N))
        + (N / (y : ℝ) ^ 2 + 1 / (12 * N)) := by
      have := Real.log_natCast_nonneg N
      positivity
    have hprod := mul_le_mul hTN hin hin0 (normUp_nonneg _)
    rw [hLr, hwim]
    unfold lipL
    push_cast
    linarith
  have hvar' : ‖mainTerm N s - mainTerm N w‖ ≤ ((b : ℝ) - a) * lipL T N b y := by
    refine hvar.trans ?_
    rw [hsre, hwre]
    exact mul_le_mul (by linarith) hLL hLr0 (by linarith)
  -- the remainder
  have hP0' : (0 : ℝ) ≤ P := by exact_mod_cast hP0
  have hP' : q4R b w.im ≤ (P : ℝ) ^ 2 := by
    rw [hwim, ← q4G_cast]; exact_mod_cast hP
  have hrem := (norm_zeta_sub_mainTerm_le hN him hpos hre hw0 hb hP0' hP').trans
    (rem_le_remR hN ha hP0 hwre (hT (N - 1) (by omega)))
  -- assemble
  have hsplit : (riemannZeta s).re = (mainTerm N w).re + (mainTerm N s - mainTerm N w).re
      + (riemannZeta s - mainTerm N s).re := by
    simp only [Complex.sub_re]; ring
  have h2 : -‖mainTerm N s - mainTerm N w‖ ≤ (mainTerm N s - mainTerm N w).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have h3 : -‖riemannZeta s - mainTerm N s‖ ≤ (riemannZeta s - mainTerm N s).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have hsl : (0 : ℝ) < ((mainBoxG T N a y).re.lo : ℝ) - ((b : ℝ) - a) * lipL T N b y
      - remR T N a P := by
    have := (Rat.cast_lt (K := ℝ)).mpr hslack
    unfold segSlack at this
    push_cast at this
    linarith
  linarith

/-! ### One point, and the argument -/

/-- **A box containing `ζ(a + iy)`**: the main-term box inflated by the remainder radius. -/
theorem zeta_mem_pointBox {a y : ℚ} (ha : 0 < a) (hy : 0 < y) {N : ℕ} (hN : 2 ≤ N)
    {T : ℕ → ComplexInterval} (hT : ∀ m < N + 1, (T m).contains ((m : ℂ) ^ (-ptQ a y)))
    {P : ℚ} (hP0 : 0 ≤ P) (hP : q4G a y ≤ P ^ 2) {e : ℚ} (he : remR T N a P ≤ e) :
    ((mainBoxG T N a y).inflate e).contains (riemannZeta (ptQ a y)) := by
  set w : ℂ := ptQ a y with hw
  have hwre : w.re = a := ptQ_re a y
  have hwim : w.im = y := ptQ_im a y
  have hpos : (0 : ℝ) < w.im := by rw [hwim]; exact_mod_cast hy
  have hw0 : (0 : ℝ) < w.re := by rw [hwre]; exact_mod_cast ha
  have hP0' : (0 : ℝ) ≤ P := by exact_mod_cast hP0
  have hP' : q4R (a : ℝ) w.im ≤ (P : ℝ) ^ 2 := by
    rw [hwim, ← q4G_cast]; exact_mod_cast hP
  have hrem := (norm_zeta_sub_mainTerm_le hN rfl hpos le_rfl hw0 (b := a) hwre.le hP0' hP').trans
    (rem_le_remR hN ha hP0 hwre (hT (N - 1) (by omega)))
  have he' : (remR T N a P : ℝ) ≤ e := by exact_mod_cast he
  exact contains_inflate (mainBoxG_contains hy.ne' (by omega) hT) (hrem.trans he')

/-- **The argument from a box** in the open right half-plane with nonpositive imaginary part:
`Im lo / Re lo ≤ arg z ≤ 0`, from `arg z = arctan (Im z / Re z)` and `x ≤ arctan x` for
`x ≤ 0`. -/
theorem arg_mem_of_box {B : ComplexInterval} {z : ℂ} (hB : B.contains z) (hre : 0 < B.re.lo)
    (him : B.im.hi ≤ 0) : ((B.im.lo / B.re.lo : ℚ) : ℝ) ≤ z.arg ∧ z.arg ≤ 0 := by
  have hrl0 : (0 : ℝ) < B.re.lo := by exact_mod_cast hre
  have hrlo : (B.re.lo : ℝ) ≤ z.re := hB.1.1
  have hzre : (0 : ℝ) < z.re := lt_of_lt_of_le hrl0 hrlo
  have hilo : (B.im.lo : ℝ) ≤ z.im := hB.2.1
  have hzim : z.im ≤ 0 := hB.2.2.trans (by exact_mod_cast him)
  constructor
  · have habs : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hzre)
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    have harg : z.arg = Real.arctan (z.im / z.re) := by
      rw [← Complex.tan_arg, Real.arctan_tan h1 h2]
    rw [harg]
    have hq : z.im / z.re ≤ 0 := div_nonpos_of_nonpos_of_nonneg hzim hzre.le
    refine le_trans ?_ (Real.self_le_arctan hq)
    push_cast
    rw [div_le_div_iff₀ hrl0 hzre]
    nlinarith [mul_nonneg (sub_nonneg.mpr hilo) hzre.le,
      mul_nonneg (neg_nonneg.mpr hzim) (sub_nonneg.mpr hrlo)]
  · rcases lt_or_eq_of_le hzim with h | h
    · exact (Complex.arg_neg_iff.mpr h).le
    · rw [Complex.arg_eq_zero_iff.mpr ⟨hzre.le, h⟩]

end RHHeight.Legs

end ZetaCertificateFile25

/- Source module RHHeight.LegsBottom. -/
section ZetaCertificateFile26

/-!
# Re zeta > 0 on the leg [1/2, 2] + 3i (generated)

Generated by `hunts/rh_height_lean/gen_legs.py` from the lab's bit-exact rational mirror of
the interval layer; do not edit by hand. Every literal is checked by the kernel against the
Lean definition (`decide +kernel`): primes against `dirichletTermBox2` with `nLog = 36`,
`nExp = 16`, `p = 80`, `kE = 8`, `kL` the bit length of `m`; composites against the
`80`-bit coarsened product of the boxes of their smallest prime factor and cofactor. The
inequalities are decided by the kernel too. The analysis is `RHHeight/LegSupport.lean`.
-/

open Complex ZetaLean ZetaLean.ComplexInterval HardyFirstZero RHHeight.Legs

namespace RHHeight.Legs.H3S1

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 1/2 + 3 i`, `1 ≤ m ≤ 2`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (-208151067781943356699939 / 604462909807314587353088 : ℚ) (-416302135177238557661985 / 1208925819614629174706176 : ℚ)
      (-93327661279232518580649 / 151115727451828646838272 : ℚ) (-746621289860400892471861 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (1 / 2 : ℚ) (3 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_mem : ∀ m < 2 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2

/-- The slack of the segment `[1/2, 43/64] + 3 i` with `N = 2` is positive (exactly 0.300490, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 2 (1 / 2 : ℚ) (43 / 64 : ℚ) (3 : ℚ) (201123 / 1000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 3 i) > 0` for `1/2 ≤ σ ≤ 43/64`. -/
theorem seg : ∀ σ : ℝ, ((1 / 2 : ℚ) : ℝ) ≤ σ → σ ≤ ((43 / 64 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((3 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (1 / 2 : ℚ)) (b := (43 / 64 : ℚ)) (y := (3 : ℚ)) (by norm_num) (by norm_num)
    (N := 2) (by norm_num) (by norm_num) tab_mem (P := (201123 / 1000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H3S1

namespace RHHeight.Legs.H3S2

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 43/64 + 3 i`, `1 ≤ m ≤ 2`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (-369546512642630764665011 / 1208925819614629174706176 : ℚ) (-92386628070727119493239 / 302231454903657293676544 : ℚ)
      (-331383471879599460218589 / 604462909807314587353088 : ℚ) (-662766943410389512193039 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (43 / 64 : ℚ) (3 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (43 / 64 : ℚ) (3 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (43 / 64 : ℚ) (3 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_mem : ∀ m < 2 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (43 / 64 : ℚ) (3 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2

/-- The slack of the segment `[43/64, 19/16] + 3 i` with `N = 2` is positive (exactly 0.050059, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 2 (43 / 64 : ℚ) (19 / 16 : ℚ) (3 : ℚ) (1350563 / 5000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 3 i) > 0` for `43/64 ≤ σ ≤ 19/16`. -/
theorem seg : ∀ σ : ℝ, ((43 / 64 : ℚ) : ℝ) ≤ σ → σ ≤ ((19 / 16 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((3 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (43 / 64 : ℚ)) (b := (19 / 16 : ℚ)) (y := (3 : ℚ)) (by norm_num) (by norm_num)
    (N := 2) (by norm_num) (by norm_num) tab_mem (P := (1350563 / 5000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H3S2

namespace RHHeight.Legs.H3S3

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 19/16 + 3 i`, `1 ≤ m ≤ 2`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (-32311753704957211026099 / 151115727451828646838272 : ℚ) (-129247014676642443781239 / 604462909807314587353088 : ℚ)
      (-463598740993034721353043 / 1208925819614629174706176 : ℚ) (-463598740712621341842459 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (19 / 16 : ℚ) (3 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (19 / 16 : ℚ) (3 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (19 / 16 : ℚ) (3 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_mem : ∀ m < 2 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (19 / 16 : ℚ) (3 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2

/-- The slack of the segment `[19/16, 2] + 3 i` with `N = 2` is positive (exactly 0.051717, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 2 (19 / 16 : ℚ) (2 : ℚ) (3 : ℚ) (4459821 / 10000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 3 i) > 0` for `19/16 ≤ σ ≤ 2`. -/
theorem seg : ∀ σ : ℝ, ((19 / 16 : ℚ) : ℝ) ≤ σ → σ ≤ ((2 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((3 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (19 / 16 : ℚ)) (b := (2 : ℚ)) (y := (3 : ℚ)) (by norm_num) (by norm_num)
    (N := 2) (by norm_num) (by norm_num) tab_mem (P := (4459821 / 10000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H3S3

end ZetaCertificateFile26

/- Source module RHHeight.LegsArg. -/
section ZetaCertificateFile27

/-!
# Boxes for zeta at 1/2 + 3i and 1/2 + 52i, and the arguments there (generated)

Generated by `hunts/rh_height_lean/gen_legs.py` from the lab's bit-exact rational mirror of
the interval layer; do not edit by hand. Every literal is checked by the kernel against the
Lean definition (`decide +kernel`): primes against `dirichletTermBox2` with `nLog = 36`,
`nExp = 16`, `p = 80`, `kE = 8`, `kL` the bit length of `m`; composites against the
`80`-bit coarsened product of the boxes of their smallest prime factor and cofactor. The
inequalities are decided by the kernel too. The analysis is `RHHeight/LegSupport.lean`.
-/

open Complex ZetaLean ZetaLean.ComplexInterval HardyFirstZero RHHeight.Legs

namespace RHHeight.Legs.Arg3

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 1/2 + 3 i`, `1 ≤ m ≤ 4`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (-208151067781943356699939 / 604462909807314587353088 : ℚ) (-416302135177238557661985 / 1208925819614629174706176 : ℚ)
      (-93327661279232518580649 / 151115727451828646838272 : ℚ) (-746621289860400892471861 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-689687253492695261387021 / 1208925819614629174706176 : ℚ) (-689687253288751276733765 / 1208925819614629174706176 : ℚ)
      (26808003623362120110369 / 302231454903657293676544 : ℚ) (53616007349515529616603 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-317749755232953592006523 / 1208925819614629174706176 : ℚ) (-158874877252686828612919 / 604462909807314587353088 : ℚ)
      (514208617426583417106549 / 1208925819614629174706176 : ℚ) (514208618161370652921915 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (1 / 2 : ℚ) (3 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (1 / 2 : ℚ) (3 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_mem : ∀ m < 4 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (1 / 2 : ℚ) (3 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4

/-- The box `M_4(1/2 + 3 i)` inflated by the order-4 remainder radius. -/
def box : ComplexInterval :=
  (mainBoxG tab 4 (1 / 2 : ℚ) (3 : ℚ)).inflate (remR tab 4 (1 / 2 : ℚ) (229547 / 1250 : ℚ))

theorem box_contains :
    box.contains (riemannZeta (ptQ (1 / 2 : ℚ) (3 : ℚ))) :=
  zeta_mem_pointBox (a := (1 / 2 : ℚ)) (y := (3 : ℚ)) (by norm_num) (by norm_num) (N := 4)
    (by norm_num) tab_mem (P := (229547 / 1250 : ℚ)) (by norm_num) (by decide +kernel) le_rfl

/-- The box lies in the open right half-plane, below the real axis, and `Im lo / Re lo ≥ -1/5` (it is -0.152136, rounded here). -/
theorem box_ok :
    0 < box.re.lo ∧ box.im.hi ≤ 0 ∧ (-1 / 5 : ℚ) ≤ box.im.lo / box.re.lo := by
  decide +kernel

/-- `-1/5 ≤ arg ζ(1/2 + 3 i) ≤ 0`. -/
theorem arg_bounds :
    ((-1 / 5 : ℚ) : ℝ) ≤ (riemannZeta (ptQ (1 / 2 : ℚ) (3 : ℚ))).arg ∧
      (riemannZeta (ptQ (1 / 2 : ℚ) (3 : ℚ))).arg ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := box_ok
  obtain ⟨h4, h5⟩ := arg_mem_of_box box_contains h1 h2
  refine ⟨le_trans ?_ h4, h5⟩
  exact_mod_cast h3

end RHHeight.Legs.Arg3

end ZetaCertificateFile27

/- Source module RHHeight.HorizontalLegs. -/
section ZetaCertificateFile28

/-!
# The piece `horizontal_legs` of hunt #137: `Re ζ > 0` on both horizontal legs

`RHHeight.HorizontalLegs` (`RHHeight/Skeleton.lean`) asks for four facts about Mathlib's
`riemannZeta`: `Re ζ(σ + 3i) > 0` and `Re ζ(σ + 52i) > 0` for every `σ ∈ [1/2, 2]`, and
`-1/5 ≤ arg ζ(1/2 + 3i) ≤ 0`, `-1/3 ≤ arg ζ(1/2 + 52i) ≤ 0`. This file proves them, as
`horizontal_legs`, from:

* `RHHeight/LegSupport.lean`: the general analysis. On a segment `[a, b] + iy` the order-4
  main term `M_N` moves by at most `(σ - a) L` from its value at the left end
  (`norm_mainTerm_sub_le`), hunt #132's remainder `zeta_em4_error` is bounded uniformly
  (`norm_zeta_sub_mainTerm_le`), and `re_pos_of_segment` concludes `Re ζ > 0` on the whole
  segment from one table of term boxes at `a + iy` and one rational inequality;
* the generated files `RHHeight/LegsBottom.lean` (three segments at height 3, all `N = 2`),
  `RHHeight/LegsTop1.lean` and `RHHeight/LegsTop2.lean` (six segments at height 52,
  `N = 12, 12, 12, 10, 10, 10`) and `RHHeight/LegsArg.lean` (boxes for `ζ(1/2 + 3i)` at
  `N = 4` and `ζ(1/2 + 52i)` at `N = 28`), every literal and every inequality decided by the
  kernel.

The segments, their truncations and the generator are `hunts/rh_height_lean/gen_legs.py`.
-/

open Complex

namespace RHHeight

open RHHeight.Legs

private lemma cast_le_of_le {q : ℚ} {r : ℝ} {σ : ℝ} (hq : ((q : ℚ) : ℝ) = r) (h : r ≤ σ) :
    ((q : ℚ) : ℝ) ≤ σ := hq ▸ h

private lemma le_cast_of_le {q : ℚ} {r : ℝ} {σ : ℝ} (hq : ((q : ℚ) : ℝ) = r) (h : σ ≤ r) :
    σ ≤ ((q : ℚ) : ℝ) := hq ▸ h

/-- **`Re ζ > 0` on the bottom leg** `[1/2, 2] + 3i`. -/
theorem re_zeta_pos_bottom : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + 3 * I)).re := by
  intro σ hσ
  obtain ⟨h1, h2⟩ := hσ
  have e : ((3 : ℚ) : ℂ) = 3 := by norm_num
  rcases le_or_gt σ (43 / 64) with ha | ha
  · have h := Legs.H3S1.seg σ (cast_le_of_le (by norm_num) h1) (le_cast_of_le (by norm_num) ha)
    rwa [e] at h
  rcases le_or_gt σ (19 / 16) with hb | hb
  · have h := Legs.H3S2.seg σ (cast_le_of_le (by norm_num) ha.le) (le_cast_of_le (by norm_num) hb)
    rwa [e] at h
  · have h := Legs.H3S3.seg σ (cast_le_of_le (by norm_num) hb.le) (le_cast_of_le (by norm_num) h2)
    rwa [e] at h

/-- **The argument at the bottom left corner**: `-1/5 ≤ arg ζ(1/2 + 3i) ≤ 0`. -/
theorem arg_zeta_bottom :
    -(1 / 5 : ℝ) ≤ (riemannZeta (1 / 2 + 3 * I)).arg ∧ (riemannZeta (1 / 2 + 3 * I)).arg ≤ 0 := by
  have h := Legs.Arg3.arg_bounds
  have hp : ptQ (1 / 2 : ℚ) (3 : ℚ) = 1 / 2 + 3 * I := by unfold ptQ; push_cast; ring
  rw [hp] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨le_trans (le_of_eq ?_) h1, h2⟩
  norm_num


end RHHeight

end ZetaCertificateFile28

/- Source module RHHeight.LegsTwenty. -/
section ZetaCertificateFile29

/-!
# Re zeta > 0 along the height-20 leg (generated)

Generated by `hunts/rh_height_lean/gen_legs.py` from the lab's bit-exact rational mirror of
the interval layer; do not edit by hand. Every literal is checked by the kernel against the
Lean definition (`decide +kernel`): primes against `dirichletTermBox2` with `nLog = 36`,
`nExp = 16`, `p = 80`, `kE = 8`, `kL` the bit length of `m`; composites against the
`80`-bit coarsened product of the boxes of their smallest prime factor and cofactor. The
inequalities are decided by the kernel too. The analysis is `RHHeight/LegSupport.lean`.
-/

open Complex ZetaLean ZetaLean.ComplexInterval HardyFirstZero RHHeight.Legs

namespace RHHeight.Legs.H20S1

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 1/2 + 20 i`, `1 ≤ m ≤ 8`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (231490033745660826374011 / 1208925819614629174706176 : ℚ) (231490038010738352282055 / 1208925819614629174706176 : ℚ)
      (-822899255965539093732379 / 1208925819614629174706176 : ℚ) (-411449625847759532416917 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-348924476839173264625353 / 604462909807314587353088 : ℚ) (-697848951425220156121615 / 1208925819614629174706176 : ℚ)
      (-13192872928603165058425 / 1208925819614629174706176 : ℚ) (-6596435337802222752461 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-515809605211218512012781 / 1208925819614629174706176 : ℚ) (-257904798882370681655641 / 604462909807314587353088 : ℚ)
      (-315144199837165598449537 / 1208925819614629174706176 : ℚ) (-315144192395524216808205 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (387069700595394715290893 / 1208925819614629174706176 : ℚ) (387069704628264760436407 / 1208925819614629174706176 : ℚ)
      (-377461752114599059766549 / 1208925819614629174706176 : ℚ) (-377461748079974322275011 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-17825895862732350549421 / 151115727451828646838272 : ℚ) (-142607162428233629676007 / 1208925819614629174706176 : ℚ)
      (472490000627736590880899 / 1208925819614629174706176 : ℚ) (472490005104223322671627 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (157412327398281782542049 / 1208925819614629174706176 : ℚ) (78706165419985326710605 / 604462909807314587353088 : ℚ)
      (-428960730496802154600435 / 1208925819614629174706176 : ℚ) (-428960727054321341419911 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-313283665994691087762823 / 1208925819614629174706176 : ℚ) (-156641828285250646884405 / 604462909807314587353088 : ℚ)
      (145379717893217537219667 / 604462909807314587353088 : ℚ) (290759445213810925442717 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_eq_7 :
    dirichletTermBox2 36 16 80 3 8 7 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 7 := by
  decide +kernel

theorem tab_mem_7 :
    (tab 7).contains (((7 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_7]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_8 : ((tab 2).mul (tab 4)).coarsen 80 = tab 8 := by
  decide +kernel

theorem tab_mem_8 :
    (tab 8).contains (((8 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_8]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_4

theorem tab_mem : ∀ m < 8 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6
  · exact tab_mem_7
  · exact tab_mem_8

/-- The slack of the segment `[1/2, 71/128] + 20 i` with `N = 8` is positive (exactly 0.083132, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 8 (1 / 2 : ℚ) (71 / 128 : ℚ) (20 : ℚ) (1643853061 / 10000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `1/2 ≤ σ ≤ 71/128`. -/
theorem seg : ∀ σ : ℝ, ((1 / 2 : ℚ) : ℝ) ≤ σ → σ ≤ ((71 / 128 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (1 / 2 : ℚ)) (b := (71 / 128 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 8) (by norm_num) (by norm_num) tab_mem (P := (1643853061 / 10000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S1

namespace RHHeight.Legs.H20S2

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 71/128 + 20 i`, `1 ≤ m ≤ 6`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (222879292430497174976687 / 1208925819614629174706176 : ℚ) (222879296549113108264761 / 1208925819614629174706176 : ℚ)
      (-792289849156597458007335 / 1208925819614629174706176 : ℚ) (-24759057657288587778311 / 37778931862957161709568 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-328578291728059848875129 / 604462909807314587353088 : ℚ) (-82144572665964731193959 / 151115727451828646838272 : ℚ)
      (-3105895357552883429417 / 302231454903657293676544 : ℚ) (-12423579301929614577947 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-119537530074949095076961 / 302231454903657293676544 : ℚ) (-478150113376538545359541 / 1208925819614629174706176 : ℚ)
      (-36516922994356180580039 / 151115727451828646838272 : ℚ) (-18258461064753941685313 / 75557863725914323419136 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (354457568848666298058233 / 1208925819614629174706176 : ℚ) (177228786277075998479217 / 604462909807314587353088 : ℚ)
      (-345659127508132997085535 / 1208925819614629174706176 : ℚ) (-345659123801043850931481 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-32324083075352078866501 / 302231454903657293676544 : ℚ) (-129296328233007031482107 / 1208925819614629174706176 : ℚ)
      (428388176090084730270461 / 1208925819614629174706176 : ℚ) (428388180161073975531219 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (71 / 128 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (71 / 128 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (71 / 128 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_mem : ∀ m < 6 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (71 / 128 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6

/-- The slack of the segment `[71/128, 5/8] + 20 i` with `N = 6` is positive (exactly 0.052073, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 6 (71 / 128 : ℚ) (5 / 8 : ℚ) (20 : ℚ) (1646222521 / 10000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `71/128 ≤ σ ≤ 5/8`. -/
theorem seg : ∀ σ : ℝ, ((71 / 128 : ℚ) : ℝ) ≤ σ → σ ≤ ((5 / 8 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (71 / 128 : ℚ)) (b := (5 / 8 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 6) (by norm_num) (by norm_num) tab_mem (P := (1646222521 / 10000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S2

namespace RHHeight.Legs.H20S3

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 5/8 + 20 i`, `1 ≤ m ≤ 6`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (26534662111637141290685 / 151115727451828646838272 : ℚ) (212277300830730078052367 / 1208925819614629174706176 : ℚ)
      (-754601944883807993224951 / 1208925819614629174706176 : ℚ) (-377300970470834377855067 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-76038105504585968370743 / 151115727451828646838272 : ℚ) (-304152421029287817952115 / 604462909807314587353088 : ℚ)
      (-11500036607855887759163 / 1208925819614629174706176 : ℚ) (-11500034629854455764939 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-216871223998399329816553 / 604462909807314587353088 : ℚ) (-433742441692663282444991 / 1208925819614629174706176 : ℚ)
      (-16562726747019974362129 / 75557863725914323419136 : ℚ) (-132501810826113629845261 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (316532221666743656989443 / 1208925819614629174706176 : ℚ) (39566528123752095550097 / 151115727451828646838272 : ℚ)
      (-154337586766613509661349 / 604462909807314587353088 : ℚ) (-308675170208525943447325 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-56995747021441872017565 / 604462909807314587353088 : ℚ) (-56995745221030348534269 / 604462909807314587353088 : ℚ)
      (377679763607491617186687 / 1208925819614629174706176 : ℚ) (377679767210588914028975 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (5 / 8 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (5 / 8 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (5 / 8 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_mem : ∀ m < 6 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (5 / 8 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6

/-- The slack of the segment `[5/8, 23/32] + 20 i` with `N = 6` is positive (exactly 0.071944, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 6 (5 / 8 : ℚ) (23 / 32 : ℚ) (20 : ℚ) (824754333 / 5000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `5/8 ≤ σ ≤ 23/32`. -/
theorem seg : ∀ σ : ℝ, ((5 / 8 : ℚ) : ℝ) ≤ σ → σ ≤ ((23 / 32 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (5 / 8 : ℚ)) (b := (23 / 32 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 6) (by norm_num) (by norm_num) tab_mem (P := (824754333 / 5000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S3

namespace RHHeight.Legs.H20S4

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 23/32 + 20 i`, `1 ≤ m ≤ 6`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (49730404909350835344613 / 302231454903657293676544 : ℚ) (24865202918246079682895 / 151115727451828646838272 : ℚ)
      (-353562635439155768390571 / 604462909807314587353088 : ℚ) (-707125267165541769549141 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-274385502751430696832673 / 604462909807314587353088 : ℚ) (-274385501854395699955963 / 604462909807314587353088 : ℚ)
      (-5187273056700182147863 / 604462909807314587353088 : ℚ) (-1296818039928726800109 / 151115727451828646838272 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-47610069460500267644875 / 151115727451828646838272 : ℚ) (-190440275060104044302543 / 604462909807314587353088 : ℚ)
      (-232706597063020292772659 / 1208925819614629174706176 : ℚ) (-116353295751380579732057 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (272200856908270808520421 / 1208925819614629174706176 : ℚ) (68050214945621502748509 / 302231454903657293676544 : ℚ)
      (-265444213877326654599571 / 1208925819614629174706176 : ℚ) (-265444211001887977757525 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-96365319608810097325407 / 1208925819614629174706176 : ℚ) (-96365316548975853628809 / 1208925819614629174706176 : ℚ)
      (319280236052008310907741 / 1208925819614629174706176 : ℚ) (39910029889219603042687 / 151115727451828646838272 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (23 / 32 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (23 / 32 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (23 / 32 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_mem : ∀ m < 6 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (23 / 32 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6

/-- The slack of the segment `[23/32, 55/64] + 20 i` with `N = 6` is positive (exactly 0.063757, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 6 (23 / 32 : ℚ) (55 / 64 : ℚ) (20 : ℚ) (330942123 / 2000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `23/32 ≤ σ ≤ 55/64`. -/
theorem seg : ∀ σ : ℝ, ((23 / 32 : ℚ) : ℝ) ≤ σ → σ ≤ ((55 / 64 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (23 / 32 : ℚ)) (b := (55 / 64 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 6) (by norm_num) (by norm_num) tab_mem (P := (330942123 / 2000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S4

namespace RHHeight.Legs.H20S5

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 55/64 + 20 i`, `1 ≤ m ≤ 6`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (45111747644475320605285 / 302231454903657293676544 : ℚ) (180446993967476360111625 / 1208925819614629174706176 : ℚ)
      (-160362945133471057841057 / 302231454903657293676544 : ℚ) (-641451777140520102692681 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-58776807552456903831343 / 151115727451828646838272 : ℚ) (-3673550459922703359365 / 9444732965739290427392 : ℚ)
      (-8889430303724919848389 / 1208925819614629174706176 : ℚ) (-8889428754260408256015 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-39177266317118964210217 / 151115727451828646838272 : ℚ) (-39177265740508298942255 / 151115727451828646838272 : ℚ)
      (-191489078476828181370995 / 1208925819614629174706176 : ℚ) (-95744536933416324420647 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (217068512998946212767661 / 1208925819614629174706176 : ℚ) (217068515310650646605703 / 1208925819614629174706176 : ℚ)
      (-211680379886614494150667 / 1208925819614629174706176 : ℚ) (-13230023598371237286865 / 75557863725914323419136 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-37450985548429650818491 / 604462909807314587353088 : ℚ) (-74901968700094754383025 / 1208925819614629174706176 : ℚ)
      (15510454841154117790219 / 75557863725914323419136 : ℚ) (62041819964177156314475 / 302231454903657293676544 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (55 / 64 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (55 / 64 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (55 / 64 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_mem : ∀ m < 6 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (55 / 64 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6

/-- The slack of the segment `[55/64, 69/64] + 20 i` with `N = 6` is positive (exactly 0.060587, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 6 (55 / 64 : ℚ) (69 / 64 : ℚ) (20 : ℚ) (831728177 / 5000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `55/64 ≤ σ ≤ 69/64`. -/
theorem seg : ∀ σ : ℝ, ((55 / 64 : ℚ) : ℝ) ≤ σ → σ ≤ ((69 / 64 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (55 / 64 : ℚ)) (b := (69 / 64 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 6) (by norm_num) (by norm_num) tab_mem (P := (831728177 / 5000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S5

namespace RHHeight.Legs.H20S6

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 69/64 + 20 i`, `1 ≤ m ≤ 6`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (77529920065316437940733 / 604462909807314587353088 : ℚ) (38764960769348448553259 / 302231454903657293676544 : ℚ)
      (-68900713054667704752065 / 151115727451828646838272 : ℚ) (-275602850743679075441937 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-5777576868675914976379 / 18889465931478580854784 : ℚ) (-722197106175084258023 / 2361183241434822606848 : ℚ)
      (-436901637665961602679 / 75557863725914323419136 : ℚ) (-218450780284560220827 / 37778931862957161709568 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-115716022457075058418053 / 604462909807314587353088 : ℚ) (-57858010367040500525473 / 302231454903657293676544 : ℚ)
      (-141398038898141555218057 / 1208925819614629174706176 : ℚ) (-141398035454265410089879 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (152650117421222106003429 / 1208925819614629174706176 : ℚ) (152650119068464052766571 / 1208925819614629174706176 : ℚ)
      (-148860995100846892744699 / 1208925819614629174706176 : ℚ) (-148860993452928566733349 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-12653558269361615473063 / 302231454903657293676544 : ℚ) (-50614231438425996003349 / 1208925819614629174706176 : ℚ)
      (20962059202849053631389 / 151115727451828646838272 : ℚ) (83848237631400768729527 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (69 / 64 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (69 / 64 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (69 / 64 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_mem : ∀ m < 6 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (69 / 64 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6

/-- The slack of the segment `[69/64, 185/128] + 20 i` with `N = 6` is positive (exactly 0.061779, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 6 (69 / 64 : ℚ) (185 / 128 : ℚ) (20 : ℚ) (335988373 / 2000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `69/64 ≤ σ ≤ 185/128`. -/
theorem seg : ∀ σ : ℝ, ((69 / 64 : ℚ) : ℝ) ≤ σ → σ ≤ ((185 / 128 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (69 / 64 : ℚ)) (b := (185 / 128 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 6) (by norm_num) (by norm_num) tab_mem (P := (335988373 / 2000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S6

namespace RHHeight.Legs.H20S7

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 185/128 + 20 i`, `1 ≤ m ≤ 5`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (120216721599190571561693 / 1208925819614629174706176 : ℚ) (120216723928257765051405 / 1208925819614629174706176 : ℚ)
      (-427345614919396040324487 / 1208925819614629174706176 : ℚ) (-427345612587874026052071 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-61755089331798299595077 / 302231454903657293676544 : ℚ) (-123510178243041357422047 / 604462909807314587353088 : ℚ)
      (-583741686279576353057 / 151115727451828646838272 : ℚ) (-2334966324584736298765 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-69554397676934349018271 / 604462909807314587353088 : ℚ) (-139108793242310634574779 / 1208925819614629174706176 : ℚ)
      (-84991302157965607259987 / 1208925819614629174706176 : ℚ) (-84991300047654843462667 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (42268233559649539398171 / 604462909807314587353088 : ℚ) (84536468051710977743659 / 1208925819614629174706176 : ℚ)
      (-20609520047086260612535 / 302231454903657293676544 : ℚ) (-82438079255564143360881 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (185 / 128 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (185 / 128 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (185 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (185 / 128 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (185 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (185 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (185 / 128 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (185 / 128 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_mem : ∀ m < 5 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (185 / 128 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5

/-- The slack of the segment `[185/128, 2] + 20 i` with `N = 5` is positive (exactly 0.214342, rounded here). -/
theorem slack_pos :
    0 < segSlack tab 5 (185 / 128 : ℚ) (2 : ℚ) (20 : ℚ) (854601147 / 5000 : ℚ) := by
  decide +kernel

/-- `Re ζ(σ + 20 i) > 0` for `185/128 ≤ σ ≤ 2`. -/
theorem seg : ∀ σ : ℝ, ((185 / 128 : ℚ) : ℝ) ≤ σ → σ ≤ ((2 : ℚ) : ℝ) →
    0 < (riemannZeta ((σ : ℂ) + ((20 : ℚ) : ℂ) * I)).re :=
  re_pos_of_segment (a := (185 / 128 : ℚ)) (b := (2 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num)
    (N := 5) (by norm_num) (by norm_num) tab_mem (P := (854601147 / 5000 : ℚ)) (by norm_num)
    (by decide +kernel) slack_pos

end RHHeight.Legs.H20S7

namespace RHHeight.Legs.Arg20

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 1/2 + 20 i`, `1 ≤ m ≤ 10`. -/
def tab : ℕ → ComplexInterval
  | 1 => ComplexInterval.exact 1 0
  | 2 => lit (231490033745660826374011 / 1208925819614629174706176 : ℚ) (231490038010738352282055 / 1208925819614629174706176 : ℚ)
      (-822899255965539093732379 / 1208925819614629174706176 : ℚ) (-411449625847759532416917 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-348924476839173264625353 / 604462909807314587353088 : ℚ) (-697848951425220156121615 / 1208925819614629174706176 : ℚ)
      (-13192872928603165058425 / 1208925819614629174706176 : ℚ) (-6596435337802222752461 / 604462909807314587353088 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (-515809605211218512012781 / 1208925819614629174706176 : ℚ) (-257904798882370681655641 / 604462909807314587353088 : ℚ)
      (-315144199837165598449537 / 1208925819614629174706176 : ℚ) (-315144192395524216808205 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (387069700595394715290893 / 1208925819614629174706176 : ℚ) (387069704628264760436407 / 1208925819614629174706176 : ℚ)
      (-377461752114599059766549 / 1208925819614629174706176 : ℚ) (-377461748079974322275011 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (-17825895862732350549421 / 151115727451828646838272 : ℚ) (-142607162428233629676007 / 1208925819614629174706176 : ℚ)
      (472490000627736590880899 / 1208925819614629174706176 : ℚ) (472490005104223322671627 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (157412327398281782542049 / 1208925819614629174706176 : ℚ) (78706165419985326710605 / 604462909807314587353088 : ℚ)
      (-428960730496802154600435 / 1208925819614629174706176 : ℚ) (-428960727054321341419911 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-313283665994691087762823 / 1208925819614629174706176 : ℚ) (-156641828285250646884405 / 604462909807314587353088 : ℚ)
      (145379717893217537219667 / 604462909807314587353088 : ℚ) (290759445213810925442717 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (201343663610540205991005 / 604462909807314587353088 : ℚ) (201343664935737647173129 / 604462909807314587353088 : ℚ)
      (7615546643047054458489 / 604462909807314587353088 : ℚ) (15231095936344402100753 / 1208925819614629174706176 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (-91407683305272308836551 / 604462909807314587353088 : ℚ) (-91407680196599171871475 / 604462909807314587353088 : ℚ)
      (-167875481152101257349109 / 604462909807314587353088 : ℚ) (-83937739021918839897687 / 302231454903657293676544 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tab_mem_1 :
    (tab 1).contains (((1 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) :=
  HardyTenZeros.contains_one_cpow _

theorem tab_eq_2 :
    dirichletTermBox2 36 16 80 2 8 2 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 2 := by
  decide +kernel

theorem tab_mem_2 :
    (tab 2).contains (((2 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_3 :
    dirichletTermBox2 36 16 80 2 8 3 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 3 := by
  decide +kernel

theorem tab_mem_3 :
    (tab 3).contains (((3 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_4 : ((tab 2).mul (tab 2)).coarsen 80 = tab 4 := by
  decide +kernel

theorem tab_mem_4 :
    (tab 4).contains (((4 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_4]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_2

theorem tab_eq_5 :
    dirichletTermBox2 36 16 80 3 8 5 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 5 := by
  decide +kernel

theorem tab_mem_5 :
    (tab 5).contains (((5 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_6 : ((tab 2).mul (tab 3)).coarsen 80 = tab 6 := by
  decide +kernel

theorem tab_mem_6 :
    (tab 6).contains (((6 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_6]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_3

theorem tab_eq_7 :
    dirichletTermBox2 36 16 80 3 8 7 (ComplexInterval.exact (1 / 2 : ℚ) (20 : ℚ)) = tab 7 := by
  decide +kernel

theorem tab_mem_7 :
    (tab 7).contains (((7 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_7]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (exact_contains_ptQ _ _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tab_eq_8 : ((tab 2).mul (tab 4)).coarsen 80 = tab 8 := by
  decide +kernel

theorem tab_mem_8 :
    (tab 8).contains (((8 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_8]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_4

theorem tab_eq_9 : ((tab 3).mul (tab 3)).coarsen 80 = tab 9 := by
  decide +kernel

theorem tab_mem_9 :
    (tab 9).contains (((9 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_9]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_3 tab_mem_3

theorem tab_eq_10 : ((tab 2).mul (tab 5)).coarsen 80 = tab 10 := by
  decide +kernel

theorem tab_mem_10 :
    (tab 10).contains (((10 : ℕ) : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  rw [← tab_eq_10]
  exact HardyTenZeros.contains_cpow_mul_coarsen 80 tab_mem_2 tab_mem_5

theorem tab_mem : ∀ m < 10 + 1,
    (tab m).contains ((m : ℂ) ^ (-ptQ (1 / 2 : ℚ) (20 : ℚ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (ptQ_ne_zero _ (by norm_num)))]
    exact contains_zero
  · exact tab_mem_1
  · exact tab_mem_2
  · exact tab_mem_3
  · exact tab_mem_4
  · exact tab_mem_5
  · exact tab_mem_6
  · exact tab_mem_7
  · exact tab_mem_8
  · exact tab_mem_9
  · exact tab_mem_10

/-- The box `M_10(1/2 + 20 i)` inflated by the order-4 remainder radius. -/
def box : ComplexInterval :=
  (mainBoxG tab 10 (1 / 2 : ℚ) (20 : ℚ)).inflate (remR tab 10 (1 / 2 : ℚ) (328413281 / 2000 : ℚ))

theorem box_contains :
    box.contains (riemannZeta (ptQ (1 / 2 : ℚ) (20 : ℚ))) :=
  zeta_mem_pointBox (a := (1 / 2 : ℚ)) (y := (20 : ℚ)) (by norm_num) (by norm_num) (N := 10)
    (by norm_num) tab_mem (P := (328413281 / 2000 : ℚ)) (by norm_num) (by decide +kernel) le_rfl

/-- The box lies in the open right half-plane, below the real axis, and `Im lo / Re lo ≥ -3` (it is -2.751151, rounded here). -/
theorem box_ok :
    0 < box.re.lo ∧ box.im.hi ≤ 0 ∧ (-3 : ℚ) ≤ box.im.lo / box.re.lo := by
  decide +kernel

/-- `-3 ≤ arg ζ(1/2 + 20 i) ≤ 0`. -/
theorem arg_bounds :
    ((-3 : ℚ) : ℝ) ≤ (riemannZeta (ptQ (1 / 2 : ℚ) (20 : ℚ))).arg ∧
      (riemannZeta (ptQ (1 / 2 : ℚ) (20 : ℚ))).arg ≤ 0 := by
  obtain ⟨h1, h2, h3⟩ := box_ok
  obtain ⟨h4, h5⟩ := arg_mem_of_box box_contains h1 h2
  refine ⟨le_trans ?_ h4, h5⟩
  exact_mod_cast h3

end RHHeight.Legs.Arg20


namespace RHHeight

open Complex

theorem re_zeta_pos_twenty : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
    0 < (riemannZeta (σ + 20 * I)).re := by
  intro σ hσ
  obtain ⟨hl, hr⟩ := hσ
  by_cases h1 : σ ≤ ((71 / 128 : ℚ) : ℝ)
  · exact Legs.H20S1.seg σ (by simpa using hl) h1
  replace hl := le_of_not_ge h1
  by_cases h2 : σ ≤ ((5 / 8 : ℚ) : ℝ)
  · exact Legs.H20S2.seg σ hl h2
  replace hl := le_of_not_ge h2
  by_cases h3 : σ ≤ ((23 / 32 : ℚ) : ℝ)
  · exact Legs.H20S3.seg σ hl h3
  replace hl := le_of_not_ge h3
  by_cases h4 : σ ≤ ((55 / 64 : ℚ) : ℝ)
  · exact Legs.H20S4.seg σ hl h4
  replace hl := le_of_not_ge h4
  by_cases h5 : σ ≤ ((69 / 64 : ℚ) : ℝ)
  · exact Legs.H20S5.seg σ hl h5
  replace hl := le_of_not_ge h5
  by_cases h6 : σ ≤ ((185 / 128 : ℚ) : ℝ)
  · exact Legs.H20S6.seg σ hl h6
  replace hl := le_of_not_ge h6
  exact Legs.H20S7.seg σ hl (by simpa using hr)

end RHHeight

end ZetaCertificateFile29

/- Source module Zeta23.RvM.Defs. -/
section ZetaCertificateFile30

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/Defs.lean — shared vocabulary for the Riemann–von Mangoldt argument.

Target: Zeta23.RiemannVonMangoldt Zeta23.zetaZeroConfig (Zeta23/Hypotheses.lean), i.e.
  main        : ∃ C T₀, ∀ T ≥ T₀, |N(T,2T) − (T/2π)·ell1 T| ≤ C log T      ([Tit86, Thm 9.4])
  local_count : ∃ A₀ ≥ 1, ∀ t, N(t,t+1] ≤ A₀ log(|t|+3)                      ([Tit86, Thm 9.2]),
                see Zeta23.RvM.zetaZeroConfig_local_count (Zeta23/RvM/LocalCount.lean).
Route for main: argument principle for Λ = completedRiemannZeta
on the rectangle [−1,2]×[T₁,T₂] at zero-free ordinates, folded onto its right half L by
Λ(1−s̄) = conj Λ(s):  N(T₁,T₂) = (1/π)·Im ∫_L Λ'/Λ;  then Λ'/Λ = ζ'/ζ + Γℝ'/Γℝ (Γℝ = Complex.Gammaℝ,
π^{−s/2}Γ(s/2)), and (1/π)·Im ∫_L Γℝ'/Γℝ = ∫_{T₁}^{T₂} μ exactly (μ = Zeta23.mu), whose asymptotic
∫_T^{2T} μ = T·ell1 T/(2π) + O(1/T) is GammaFacts.int_mu. The ζ'/ζ part is O(log T)
(Backlund on the horizontals, |log ζ| ≤ log 3 on σ = 2). Hence: riemannVonMangoldt (hΓ : GammaFacts).
-/




open Complex


namespace Zeta23.RvM

/-- T is a zero-free ordinate: no nontrivial zero of ζ has Im ρ = T. -/
def GoodHeight (T : ℝ) : Prop := ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.im ≠ T

/-- The right half-contour L = [½+iT₁ → 2+iT₁ → 2+iT₂ → ½+iT₂] integral of F, as three interval
integrals (bottom rightwards, right side upwards with ds = i dt, top leftwards). -/
def halfContour (F : ℂ → ℂ) (T₁ T₂ : ℝ) : ℂ :=
  (∫ σ in (1/2:ℝ)..2, F (σ + T₁ * I)) + (∫ t in T₁..T₂, F (2 + t * I)) * I
    - ∫ σ in (1/2:ℝ)..2, F (σ + T₂ * I)

lemma halfContour_add (F G : ℂ → ℂ) (T₁ T₂ : ℝ)
    (hb : IntervalIntegrable (fun σ : ℝ => F (σ + T₁ * I)) MeasureTheory.volume (1/2) 2)
    (hb' : IntervalIntegrable (fun σ : ℝ => G (σ + T₁ * I)) MeasureTheory.volume (1/2) 2)
    (hr : IntervalIntegrable (fun t : ℝ => F (2 + t * I)) MeasureTheory.volume T₁ T₂)
    (hr' : IntervalIntegrable (fun t : ℝ => G (2 + t * I)) MeasureTheory.volume T₁ T₂)
    (ht : IntervalIntegrable (fun σ : ℝ => F (σ + T₂ * I)) MeasureTheory.volume (1/2) 2)
    (ht' : IntervalIntegrable (fun σ : ℝ => G (σ + T₂ * I)) MeasureTheory.volume (1/2) 2) :
    halfContour (fun s => F s + G s) T₁ T₂ = halfContour F T₁ T₂ + halfContour G T₁ T₂ := by
  unfold halfContour
  rw [intervalIntegral.integral_add hb hb', intervalIntegral.integral_add hr hr',
    intervalIntegral.integral_add ht ht']
  ring

end Zeta23.RvM

end ZetaCertificateFile30

/- Source module Zeta23.WeilEF.XiLogDeriv. -/
section ZetaCertificateFile31

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/XiLogDeriv.lean
The completed zeta function Λ = completedRiemannZeta: log-derivative decomposition, functional equation
for logDeriv, zeros in the strip = nontrivial zeros of ζ with equal analytic order.

Mathlib normalization (verified): for s ≠ 0, riemannZeta s = completedRiemannZeta s / Gammaℝ s
(riemannZeta_def_of_ne_zero) and Gammaℝ s ≠ 0 for 0 < Re s (Gammaℝ_ne_zero_of_re_pos); hence on the
open right half-plane Λ = Γℝ · ζ on the nose (completedZeta_eventuallyEq_mul) — no pole bookkeeping is
needed for the three statements below (Λ's poles at 0, 1 are excluded by hypothesis).
-/







namespace Zeta23
namespace WeilEF

open Complex Filter Topology

/-- Γℝ(s) = π^{−s/2} Γ(s/2) is complex-differentiable at every s with Re s > 0. -/
lemma differentiableAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s :=
    (differentiableAt_id.neg.div_const (2 : ℂ)).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun u : ℂ => Gamma (u / 2)) s := by
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).comp s (differentiableAt_id.div_const _)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have : Gammaℝ = fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2) * Gamma (u / 2) := funext Gammaℝ_def
  rw [this]
  exact h1.mul h2

/-- Γℝ is analytic at every point of the right half-plane. -/
lemma analyticAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  exact DifferentiableOn.analyticAt (fun u hu => (differentiableAt_Gammaℝ hu).differentiableWithinAt)
    (hopen.mem_nhds hs)

/-- On the right half-plane, Λ = Γℝ · ζ (as germs). -/
lemma completedZeta_eventuallyEq_mul {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta =ᶠ[𝓝 s] fun u => Gammaℝ u * riemannZeta u := by
  have hopen : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds hs] with u hu
  have hu0 : u ≠ 0 := fun h0 => by simp [h0] at hu
  have hΓ := Gammaℝ_ne_zero_of_re_pos hu
  rw [riemannZeta_def_of_ne_zero hu0]
  field_simp

/-- ζ is analytic at every s ≠ 1. -/
lemma analyticAt_riemannZeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    (fun _ hu => (differentiableAt_riemannZeta hu).differentiableWithinAt)
    (isOpen_compl_singleton.mem_nhds hs)

/-- On the right half-plane away from 1 and from the zeros of ζ:  Λ'/Λ = Γℝ'/Γℝ + ζ'/ζ. -/
theorem logDeriv_completedZeta (s : ℂ) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) (hstrip : 0 < s.re) :
    logDeriv completedRiemannZeta s = logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s := by
  have hev := completedZeta_eventuallyEq_mul hstrip
  have heq : logDeriv completedRiemannZeta s = logDeriv (fun u => Gammaℝ u * riemannZeta u) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [heq]
  exact logDeriv_mul s (Gammaℝ_ne_zero_of_re_pos hstrip) hζ (differentiableAt_Gammaℝ hstrip)
    (differentiableAt_riemannZeta hs1)

/-- Functional equation for the log-derivative: Λ'/Λ(1−s) = −Λ'/Λ(s)  (from Λ(1−s) = Λ(s)). -/
theorem logDeriv_completedZeta_one_sub (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have hcomp : completedRiemannZeta = completedRiemannZeta ∘ (fun u : ℂ => 1 - u) := by
    funext u; simp [completedRiemannZeta_one_sub]
  have hd : DifferentiableAt ℂ completedRiemannZeta (1 - s) :=
    differentiableAt_completedZeta (sub_ne_zero.mpr (Ne.symm hs1)) (by
      intro h; apply hs0; linear_combination -h)
  have hg : DifferentiableAt ℂ (fun u : ℂ => 1 - u) s := (differentiableAt_const _).sub differentiableAt_id
  have key := logDeriv_comp (x := s) hd hg
  rw [← hcomp] at key
  have hderiv : deriv (fun u : ℂ => 1 - u) s = -1 := by
    rw [deriv_const_sub, deriv_id'']
  rw [key, hderiv]
  ring

/-- In the open critical strip the zeros of Λ are exactly the nontrivial zeros of ζ, with the same
analytic order (Γℝ is analytic and nonvanishing there). -/
theorem completedZeta_zeros_strip {ρ : ℂ} (h : 0 < ρ.re) (h' : ρ.re < 1) :
    (completedRiemannZeta ρ = 0 ↔ IsNontrivialZero ρ) ∧
    analyticOrderAt completedRiemannZeta ρ = analyticOrderAt riemannZeta ρ := by
  have hρ1 : ρ ≠ 1 := fun e => by simp [e] at h'
  have hΓ : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos h
  have hev := completedZeta_eventuallyEq_mul h
  have hval : completedRiemannZeta ρ = Gammaℝ ρ * riemannZeta ρ := hev.eq_of_nhds
  have hΓan := analyticAt_Gammaℝ h
  have hζan := analyticAt_riemannZeta hρ1
  refine ⟨?_, ?_⟩
  · rw [hval, mul_eq_zero, IsNontrivialZero]
    constructor
    · rintro (hΓ0 | hz)
      · exact absurd hΓ0 hΓ
      · exact ⟨hz, h, h'⟩
    · rintro ⟨hz, -, -⟩
      exact Or.inr hz
  · rw [analyticOrderAt_congr hev]
    have hmul := analyticOrderAt_mul hΓan hζan
    rw [show (Gammaℝ * riemannZeta) = (fun u => Gammaℝ u * riemannZeta u) from rfl] at hmul
    rw [hmul, hΓan.analyticOrderAt_eq_zero.mpr hΓ, zero_add]

end WeilEF
end Zeta23

end ZetaCertificateFile31

/- Source module Zeta23.FromPNTPlus.Rectangle. -/
section ZetaCertificateFile32

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Rectangle.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
@[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/





open Complex Set Topology

open scoped Interval

variable {z w : ℂ} {c : ℝ}

namespace Rectangle

lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]

lemma symm_re : Rectangle (w.re + z.im * I) (z.re + w.im * I) = Rectangle z w := by
  simp [Rectangle, uIcc_comm]

end Rectangle

/-- A `RectangleBorder` has corners `z` and `w`. -/
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]

def Square (p : ℂ) (c : ℝ) : Set ℂ := Rectangle (-c - c * I + p) (c + c * I + p)

lemma Square_apply (p : ℂ) (cpos : c > 0) :
    Square p c = Icc (-c + p.re) (c + p.re) ×ℂ Icc (-c + p.im) (c + p.im) := by
  rw [Square, Rectangle, uIcc_of_le (by simp; linarith), uIcc_of_le (by simp; linarith)]
  simp

@[simp]
theorem preimage_equivRealProdCLM_reProdIm (s t : Set ℝ) :
    equivRealProdCLM.symm ⁻¹' (s ×ℂ t) = s ×ˢ t :=
  rfl

@[simp]
theorem ContinuousLinearEquiv.coe_toLinearEquiv_symm {R : Type*} {S : Type*} [Semiring R]
    [Semiring S] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (M : Type*) [TopologicalSpace M]
    [AddCommMonoid M] {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M]
    [Module S M₂] (e : M ≃SL[σ] M₂) :
    ⇑e.toLinearEquiv.symm = e.symm :=
  rfl

/-- The axis-parallel complex rectangle with opposite corners `z` and `w` is complex product of
  two intervals, which is also the convex hull of the four corners. Golfed from mathlib4\#9598. -/
lemma segment_reProdIm_segment_eq_convexHull (z w : ℂ) :
    [[z.re, w.re]] ×ℂ [[z.im, w.im]] =
      convexHull ℝ {z, z.re + w.im * I, w.re + z.im * I, w} := by
  simp_rw [← segment_eq_uIcc, ← convexHull_pair, ← convexHull_reProdIm, reProdIm]
  exact congrArg _ <| Set.ext <| by simpa [Complex.ext_iff] using by tauto

/-- If the four corners of a rectangle are contained in a convex set `U`, then the whole
  rectangle is. Golfed from mathlib4\#9598. -/
lemma rectangle_in_convex {U : Set ℂ} (U_convex : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) (hzw : (z.re + w.im * I) ∈ U) (hwz : (w.re + z.im * I) ∈ U) :
    Rectangle z w ⊆ U := by
  rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
  exact convexHull_min (by simp_all [insert_subset_iff]) U_convex

lemma mem_Rect {z w : ℂ} (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im) (p : ℂ) :
    p ∈ Rectangle z w ↔
      z.re ≤ p.re ∧ p.re ≤ w.re ∧ z.im ≤ p.im ∧ p.im ≤ w.im := by
  rw [Rectangle, uIcc_of_le zRe_lt_wRe, uIcc_of_le zIm_lt_wIm]
  exact and_assoc

lemma square_neg (p : ℂ) (c : ℝ) : Square p (-c) = Square p c := by
  simpa [Square] using! Rectangle.symm

theorem Set.left_not_mem_uIoo {a b : ℝ} : a ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))

theorem Set.right_not_mem_uIoo {a b : ℝ} : b ∉ Set.uIoo a b :=
  fun ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))

theorem Set.ne_left_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ a :=
  fun h ↦ Set.left_not_mem_uIoo (h ▸ hc)

theorem Set.ne_right_of_mem_uIoo {a b c : ℝ} (hc : c ∈ Set.uIoo a b) : c ≠ b :=
  fun h ↦ Set.right_not_mem_uIoo (h ▸ hc)

lemma left_mem_rect (z w : ℂ) : z ∈ Rectangle z w := ⟨left_mem_uIcc, left_mem_uIcc⟩

lemma right_mem_rect (z w : ℂ) : w ∈ Rectangle z w := ⟨right_mem_uIcc, right_mem_uIcc⟩

lemma rect_subset_iff {z w z' w' : ℂ} :
    Rectangle z' w' ⊆ Rectangle z w ↔ z' ∈ Rectangle z w ∧ w' ∈ Rectangle z w := by
  use fun h ↦ ⟨h (left_mem_rect z' w'), h (right_mem_rect z' w')⟩
  intro ⟨⟨⟨hz're_ge, hz're_le⟩, ⟨hz'im_ge, hz'im_le⟩⟩,
    ⟨⟨hw're_ge, hw're_le⟩, ⟨hw'im_ge, hw'im_le⟩⟩⟩ x
    ⟨⟨hxre_ge, hxre_le⟩, ⟨hxim_ge, hxim_le⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (le_inf hz're_ge hw're_ge).trans hxre_ge
  · exact (le_sup_iff.mp hxre_le).casesOn (fun h ↦ h.trans hz're_le)
      (fun h ↦ h.trans hw're_le)
  · exact (le_inf hz'im_ge hw'im_ge).trans hxim_ge
  · exact (le_sup_iff.mp hxim_le).casesOn (fun h ↦ h.trans hz'im_le)
      (fun h ↦ h.trans hw'im_le)

set_option linter.style.multiGoal false in
lemma RectSubRect {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ} (x₀_le_x₁ : x₀ ≤ x₁)
    (x₁_le_x₂ : x₁ ≤ x₂) (x₂_le_x₃ : x₂ ≤ x₃) (y₀_le_y₁ : y₀ ≤ y₁)
    (y₁_le_y₂ : y₁ ≤ y₂) (y₂_le_y₃ : y₂ ≤ y₃) :
    Rectangle (x₁ + y₁ * I) (x₂ + y₂ * I) ⊆
      Rectangle (x₀ + y₀ * I) (x₃ + y₃ * I) := by
  rw [rect_subset_iff, mem_Rect, mem_Rect]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals simpa using by linarith

lemma RectSubRect' {z₀ z₁ z₂ z₃ : ℂ} (x₀_le_x₁ : z₀.re ≤ z₁.re)
    (x₁_le_x₂ : z₁.re ≤ z₂.re) (x₂_le_x₃ : z₂.re ≤ z₃.re)
    (y₀_le_y₁ : z₀.im ≤ z₁.im) (y₁_le_y₂ : z₁.im ≤ z₂.im)
    (y₂_le_y₃ : z₂.im ≤ z₃.im) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ := by
  rw [← re_add_im z₀, ← re_add_im z₁, ← re_add_im z₂, ← re_add_im z₃]
  exact RectSubRect x₀_le_x₁ x₁_le_x₂ x₂_le_x₃ y₀_le_y₁ y₁_le_y₂ y₂_le_y₃

lemma rectangleBorder_subset_rectangle (z w : ℂ) : RectangleBorder z w ⊆ Rectangle z w := by
  intro x hx
  obtain ⟨⟨h | h⟩ | h⟩ | h := hx
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩

/-- Note: try using `by simp` for `h`. -/
lemma rectangle_disjoint_singleton {z w p : ℂ}
    (h : (p.re < z.re ∧ p.re < w.re) ∨ (p.im < z.im ∧ p.im < w.im) ∨
      (z.re < p.re ∧ w.re < p.re) ∨ (z.im < p.im ∧ w.im < p.im)) :
    Disjoint (Rectangle z w) {p} := by
  refine disjoint_singleton_right.mpr (not_and_or.mpr ?_)
  obtain h | h | h | h := h
  · exact Or.inl (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_lt h.1 h.2)
  · exact Or.inl (notMem_uIcc_of_gt h.1 h.2)
  · exact Or.inr (notMem_uIcc_of_gt h.1 h.2)

lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩

lemma rectangle_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : (p.re < z₁.re ∧ p.re < z₂.re) ∨ (p.im < z₁.im ∧ p.im < z₂.im) ∨
      (z₁.re < p.re ∧ z₂.re < p.re) ∨ (z₁.im < p.im ∧ z₂.im < p.im)) :
    Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨by
    obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ := hz
    exact RectSubRect' hx0 hx1 hx2 hy0 hy1 hy2, rectangle_disjoint_singleton hp⟩

lemma rectangleBorder_subset_punctured_rect {z₀ z₁ z₂ z₃ p : ℂ}
    (hz : z₀.re ≤ z₁.re ∧ z₁.re ≤ z₂.re ∧ z₂.re ≤ z₃.re ∧
      z₀.im ≤ z₁.im ∧ z₁.im ≤ z₂.im ∧ z₂.im ≤ z₃.im)
    (hp : p.re ≠ z₁.re ∧ p.re ≠ z₂.re ∧ p.im ≠ z₁.im ∧ p.im ≠ z₂.im) :
    RectangleBorder z₁ z₂ ⊆ Rectangle z₀ z₃ \ {p} :=
  Set.subset_sdiff.mpr ⟨
    (rectangleBorder_subset_rectangle _ _).trans (by
    obtain ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩ := hz
    exact RectSubRect' hx0 hx1 hx2 hy0 hy1 hy2),
    rectangleBorder_disjoint_singleton hp⟩

lemma rectangle_mem_nhds_iff {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (Set.uIoo z.re w.re) ×ℂ (Set.uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, Complex.interior_reProdIm, uIoo, uIcc,
    interior_Icc]

lemma mapsTo_rectangle_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp, by simp [hx]⟩

lemma mapsTo_rectangle_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangle_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w) :=
  fun _ hx ↦ ⟨by simp [hx], by simp⟩

lemma mapsTo_rectangleBorder_left_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_re (z w : ℂ) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [verticalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_left_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangleBorder_right_im (z w : ℂ) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (RectangleBorder z w) :=
  (Set.mapsTo_image _ _).mono subset_rfl fun _ ↦
    by simp_all [horizontalSegment_eq, RectangleBorder]

lemma mapsTo_rectangle_left_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑z.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_re_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (y : ℝ) => ↑w.re + ↑y * I) [[z.im, w.im]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_re z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_left_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + z.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_left_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

lemma mapsTo_rectangle_right_im_NoP (z w : ℂ) {p : ℂ}
    (pNotOnBorder : p ∉ RectangleBorder z w) :
    MapsTo (fun (x : ℝ) => ↑x + w.im * I) [[z.re, w.re]] (Rectangle z w \ {p}) := by
  refine (mapsTo_rectangleBorder_right_im z w).mono_right (Set.subset_sdiff.mpr ?_)
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem not_mem_rectangleBorder_of_rectangle_mem_nhds {z w p : ℂ}
    (hp : Rectangle z w ∈ 𝓝 p) :
    p ∉ RectangleBorder z w := by
  refine Set.disjoint_right.mp (rectangleBorder_disjoint_singleton ?_) rfl
  have h1 := rectangle_mem_nhds_iff.mp hp
  exact ⟨Set.ne_left_of_mem_uIoo h1.1, Set.ne_right_of_mem_uIoo h1.1,
    Set.ne_left_of_mem_uIoo h1.2, Set.ne_right_of_mem_uIoo h1.2⟩

theorem Complex.nhds_hasBasis_square (p : ℂ) : (𝓝 p).HasBasis (0 < ·) (Square p ·) := by
  suffices
      (𝓝 p.re ×ˢ 𝓝 p.im).HasBasis (0 < ·)
        (equivRealProdCLM.symm.toHomeomorph ⁻¹' Square p ·)
    by simpa only [← nhds_prod_eq, Homeomorph.map_nhds_eq, Homeomorph.image_preimage]
      using! this.map equivRealProdCLM.symm.toHomeomorph
  apply ((nhds_basis_Icc_pos p.re).prod_same_index_mono (nhds_basis_Icc_pos p.im) ?_ ?_).congr
  · intro; rfl
  · intros
    rw [← uIcc_of_lt (by linarith), ← uIcc_of_lt (by linarith)]
    simpa [Square, Rectangle] using by ring_nf
  all_goals exact (antitone_const_tsub.Icc (monotone_id.const_add _)).monotoneOn _

lemma square_mem_nhds (p : ℂ) {c : ℝ} (hc : c ≠ 0) :
    Square p c ∈ 𝓝 p := by
  wlog hc_pos : 0 < c generalizing c with h
  · rw [← square_neg]
    exact h (neg_ne_zero.mpr hc) <| neg_pos.mpr <| hc.lt_of_le <| not_lt.mp hc_pos
  exact (nhds_hasBasis_square p).mem_of_mem hc_pos

lemma square_subset_square {p : ℂ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    Square p c₁ ⊆ Square p c₂ := by
  apply RectSubRect' <;> simpa using by linarith

lemma SmallSquareInRectangle {z w p : ℂ} (pInRectInterior : Rectangle z w ∈ nhds p) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0, Square p c ⊆ Rectangle z w := by
  obtain ⟨ε, hε0, hε⟩ := ((Complex.nhds_hasBasis_square p).1 _).mp pInRectInterior
  filter_upwards [Ioo_mem_nhdsGT (hε0)] with _ ⟨hε'0, hε'⟩
  exact subset_trans (square_subset_square hε'0 hε'.le) hε

end ZetaCertificateFile32

/- Source module Zeta23.FromPNTPlus.Tactic.AdditiveCombination. -/
section ZetaCertificateFile33

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/Tactic/AdditiveCombination.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none besides this header.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/
/-
Copyright (c) 2022 Abby J. Goldberg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abby J. Goldberg, Mario Carneiro, Heather Macbeth
-/
/-
Lean 4.35 / current Mathlib compatibility adaptation: LinearCombinationPrime
was removed after its additive functionality moved to LinearCombination.
The only invocation in this 99-module closure combines eight equalities by
addition. Use Mathlib's current proof-producing tactic with abelian-group
normalization for that interface. No mathematical statement is changed.
-/

end ZetaCertificateFile33

/- Source module Zeta23.FromPNTPlus.ResidueCalcOnRectangles. -/
section ZetaCertificateFile34

set_option maxHeartbeats 3200000


/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes) and redirected intra-project
imports to Zeta23.FromPNTPlus.*.
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/








open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _

lemma VIntegral_symm :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, integral_symm y₁ y₂, smul_neg, neg_neg]

/-- A `RectangleIntegral` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`. -/
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

/-- A `RectangleIntegral'` of a function `f` is one over a rectangle
  determined by `z` and `w` in `ℂ`, divided by `2 * π * I`. -/
noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w

/- An UpperUIntegral is the integral of a function over a |\_| shape. -/
noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))

/- A LowerUIntegral is the integral of a function over a |-| shape. -/
noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))

noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)

noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]

lemma DiffVertRect_eq_UpperLowerUs {σ σ' T : ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel

/-- A function is `HolomorphicOn` a set if it is complex
  differentiable on that set. -/
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s

theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩

theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

theorem rectangleIntegral_symm (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]

theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_sdiff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable

/-- Given `x₀ a x₁ : ℝ`, and `y₀ y₁ : ℝ` and a function
`f : ℂ → ℂ` so that both `(t : ℝ) ↦ f(t + y₀ * I)` and
`(t : ℝ) ↦ f(t + y₁ * I)` are integrable over both
`t ∈ Icc x₀ a` and `t ∈ Icc a x₁`, we have that
`RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I)` is the sum of
`RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I)` and
`RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I)`. -/
lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁ : ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  have h₁' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₀ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₀ * I) := by
    simpa [add_comm] using h₁
  have h₂' :
      (∫ (x : ℝ) in x₀..a, f (↑x + ↑y₁ * I)) +
          ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in x₀..x₁, f (↑x + ↑y₁ * I) := by
    simpa [add_comm] using h₂
  rw [← h₁', ← h₂']
  have hcomm₁ :
      ∫ (x : ℝ) in a..x₁, f (↑y₀ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₀ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  have hcomm₂ :
      ∫ (x : ℝ) in a..x₁, f (↑y₁ * I + ↑x) =
        ∫ (x : ℝ) in a..x₁, f (↑x + ↑y₁ * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg f (by ring)
  rw [hcomm₁, hcomm₂]
  abel

lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁ : ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)

lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁ : ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add, sub_self]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module

lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

set_option linter.style.multiGoal false in
lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p : ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈

/-- Given `f` holomorphic on a rectangle `z` and `w` except at
a point `p`, the integral of `f` over the rectangle with
corners `z` and `w` is the same as the integral of `f` over a
small square centered at `p`. -/
lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p : ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo

lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w = RectangleIntegral' f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral', h]

theorem ResidueTheoremAtOrigin_aux1c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux1c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (-1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = arctan (x₂ / y) - arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

set_option backward.isDefEq.respectTransparency false in
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (arctan (x₂ / y) - arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) (fun x => ?_)
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (arctan (y₂ / -x) - arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]

lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]

lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_sdiff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply Set.sdiff_subset_sdiff_right
      simpa
  · exact V_prop.mono
      (image_mono <| Set.sdiff_subset_sdiff_left <| subset_trans inter_subset_right W_subset)

theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

/-! ## Residue calculus: residues, simple poles, and the rectangle residue theorem

The simple-pole `residue`, `sumResiduesIn`, the `HasSimplePolesOn` scaffold, and the rectangle
residue theorem `RectangleIntegral'_eq_sumResiduesIn`. Extracted from `CH2.lean` as general,
reusable contour-integration lemmas (see issue #1537). -/

/-- Every pole of `f` in `s` is at most simple: the meromorphic order is `≥ -1` everywhere on `s`
(no poles of order `≤ -2`).

**Temporary scaffold.** The placeholder `residue` below (and Mathlib's current residue-theorem API)
is only correct for simple poles, so this hypothesis is added to Lemma 5.1 / Proposition 5.2 and
their sub-lemmas to make them provable with the present API. It holds in the intended applications
(e.g. `ζ'/ζ`, whose poles are all simple) and is to be removed once Mathlib gains general
higher-order residue support. -/
def HasSimplePolesOn (f : ℂ → ℂ) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, (-1 : ℤ) ≤ meromorphicOrderAt f z

lemma HasSimplePolesOn.mono {f : ℂ → ℂ} {s t : Set ℂ}
    (h : HasSimplePolesOn f t) (hst : s ⊆ t) : HasSimplePolesOn f s := by
  intro z hz
  exact h z (hst hz)

/-- **Placeholder definition — valid only for simple poles.** The residue of `f` at `z₀`, defined
as the simple-pole limit `lim_{z → z₀} (z - z₀) · f z` (matching the convention of
`Phi_circ.residue` / `Phi_star.residue`). At a point of analyticity this is `0` and at a simple
pole it is the usual residue, but at a higher-order or essential singularity the limit diverges
and this returns a junk value.

A general complex residue (and the residue theorem) is planned for Mathlib but not yet available,
so results stated in terms of this `residue` are likely **not provable in full generality** with
the current API. This is a deliberate stopgap, to be replaced with the robust notion once the
Mathlib residue-theorem API lands. -/
noncomputable def residue (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  Filter.limUnder (nhdsWithin z₀ {z₀}ᶜ) (fun z ↦ (z - z₀) * f z)

/-- The sum of residues of `f` over a region `S`, as a `tsum` over `S`. Points of analyticity
contribute `0`, so this is effectively the sum over the poles of `f` in `S`; when finitely many
poles lie in `S` the `tsum` equals the finite sum of their residues, regardless of `|S|`. (With
infinitely many poles, summability must be assumed for the value to be meaningful.) -/
noncomputable def sumResiduesIn (f : ℂ → ℂ) (S : Set ℂ) : ℂ :=
  ∑' z : S, residue f z

lemma residue_eq_of_tendsto {f : ℂ → ℂ} {p c : ℂ}
    (h : Filter.Tendsto (fun z ↦ (z - p) * f z) (nhdsWithin p {p}ᶜ) (nhds c)) :
    residue f p = c := by
  unfold residue
  exact h.limUnder_eq

lemma residue_analyticAt_eq_zero {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    residue f p = 0 := by
  apply residue_eq_of_tendsto
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - p) (nhdsWithin p {p}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hf' : Filter.Tendsto f (nhdsWithin p {p}ᶜ) (nhds (f p)) :=
    hf.continuousAt.continuousWithinAt.tendsto
  simpa using hsub.mul hf'

lemma simplePole_sub_residue_isBigO_one {f : ℂ → ℂ} {p : ℂ}
    (hf : MeromorphicAt f p) (hord : meromorphicOrderAt f p = (-1 : ℤ)) :
    (f - (fun z ↦ residue f p / (z - p))) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨g, hg_analytic, hg_ne, hg_eq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hord
  have hres : residue f p = g p :=
    residue_eq_of_tendsto (hg_analytic.continuousAt.continuousWithinAt.tendsto.congr'
      (show (fun z ↦ (z - p) * f z) =ᶠ[nhdsWithin p {p}ᶜ] g from by
        filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
        simp [hz, sub_ne_zero.mpr hz_ne]).symm)
  have hdslope : (fun z ↦ (z - p)⁻¹ * (g z - g p)) =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) := by
    have hcont : ContinuousAt (dslope g p) p :=
      continuousAt_dslope_same.2 hg_analytic.differentiableAt
    have hbig : dslope g p =O[nhds p] (1 : ℂ → ℂ) :=
      hcont.norm.isBoundedUnder_le.isBigO_one ℂ
    have hbig_ne : dslope g p =O[nhdsWithin p {p}ᶜ] (1 : ℂ → ℂ) :=
      IsBigO.mono hbig inf_le_left
    simpa [slope] using! hbig_ne.congr' (dslope_eventuallyEq_slope_nhdsNE (f := g) (a := p)) .rfl
  refine hdslope.congr' ?_ .rfl
  filter_upwards [hg_eq, self_mem_nhdsWithin] with z hz hz_ne
  simp [hz, hres, div_eq_mul_inv, sub_eq_add_neg]; ring

-- If two functions `f g : ℂ → ℂ` agree on a `codiscreteWithin R` full set, and `φ : ℝ → ℂ` is
-- an analytic non-constant path mapping `[a,b]` into `R`, then `∫ f(φ x) dx = ∫ g(φ x) dx`.
-- (a.e. agreement along the preimage suffices for interval integrals)
private lemma intervalIntegral_congr_ae_of_codiscreteWithin_along_path
    {f g : ℂ → ℂ} {R : Set ℂ}
    (heq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    {a b : ℝ} {p : ℝ → ℂ}
    (hp_an : AnalyticOnNhd ℝ p (Set.uIcc a b))
    (hp_nonconst : ∀ x ∈ Set.uIcc a b, ¬Filter.EventuallyConst p (nhds x))
    (hp_maps : Set.MapsTo p (Set.uIcc a b) R) :
    ∫ x in a..b, f (p x) = ∫ x in a..b, g (p x) := by
  refine intervalIntegral.integral_congr_ae_restrict (μ := volume) ?_
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  change {x : ℝ | f (p x) = g (p x)} ∈ Filter.codiscreteWithin (Set.uIoc a b)
  simpa [Set.preimage] using Filter.codiscreteWithin_mono Set.uIoc_subset_uIcc
    (hp_an.preimage_mem_codiscreteWithin hp_nonconst
      (Filter.codiscreteWithin_mono
        (by intro s hs; rcases hs with ⟨x, hx, rfl⟩; exact hp_maps hx) heq))

-- Under `HasSimplePolesOn f U`, every point with strictly negative meromorphic order has order
-- exactly -1: the simple-pole hypothesis gives `(-1 : ℤ) ≤ order`, negativity gives `order < 0`,
-- so the only integer fitting both is -1.
private lemma meromorphicOrderAt_eq_neg_one_of_simplePole
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    meromorphicOrderAt f p = (-1 : ℤ) := by
  lift meromorphicOrderAt f p to ℤ using hpneg.ne_top with n hn
  have hsimple : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp (hn ▸ hf_simple p hpU)
  have hneg : n < 0 := by exact_mod_cast hpneg
  have hn1 : n = -1 := by omega
  simp [hn1]

-- At a simple pole `p` of `f` inside `U`, the residue of the meromorphic normal form
-- `toMeromorphicNFOn f U` equals the residue of `f`. The two functions agree on a punctured
-- neighborhood of `p` (by definition of the normal form), so their `(z - p) * ·` limits coincide.
private lemma residue_toMeromorphicNFOn_eq_residue
    {f : ℂ → ℂ} {U : Set ℂ} {p : ℂ}
    (hpU : p ∈ U)
    (hf_mero : MeromorphicOn f U)
    (hf_simple : HasSimplePolesOn f U)
    (hpneg : meromorphicOrderAt f p < 0) :
    residue (toMeromorphicNFOn f U) p = residue f p := by
  have hmero : MeromorphicAt f p := hf_mero p hpU
  have h_exists : ∃ c, Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds c) := by
    have hmul_mero : MeromorphicAt (fun z : ℂ ↦ (z - p) * f z) p :=
      (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p).mul hmero
    have hmul_nonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ (z - p) * f z) p := by
      change 0 ≤ meromorphicOrderAt ((fun z ↦ z - p) * f) p
      rw [meromorphicOrderAt_mul (by fun_prop : MeromorphicAt (fun z : ℂ ↦ z - p) p) hmero,
        meromorphicOrderAt_id_sub_const,
        meromorphicOrderAt_eq_neg_one_of_simplePole hpU hf_simple hpneg]
      norm_num
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hmul_mero hmul_nonneg
  have h_tendsto : Filter.Tendsto (fun z : ℂ ↦ (z - p) * f z) (nhdsWithin p ({p}ᶜ)) (nhds (residue f p)) := by
    simpa [residue] using tendsto_nhds_limUnder h_exists
  have h_eq :
      (fun z ↦ (z - p) * toMeromorphicNFOn f U z) =ᶠ[nhdsWithin p ({p}ᶜ)]
        (fun z ↦ (z - p) * f z) := by
    filter_upwards [hf_mero.toMeromorphicNFOn_eq_self_on_nhdsNE hpU] with z hz
    simp [hz]
  exact residue_eq_of_tendsto
    (h_tendsto.congr' h_eq.symm)

-- Non-constancy of horizontal paths `x ↦ x + h * I`.
private lemma horizontalPath_not_eventuallyConst (h : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((h : ℂ) * Complex.I)
  have hconst : HasDerivAt (fun r : ℝ ↦ (r : ℂ) + (h : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact one_ne_zero (hpath.unique hconst)

-- Non-constancy of vertical paths `y ↦ r + y * I`.
lemma verticalPath_not_eventuallyConst (r : ℝ) (x : ℝ) :
    ¬Filter.EventuallyConst (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) (nhds x) := by
  intro hc
  obtain ⟨c, hc⟩ := Filter.eventuallyConst_iff_exists_eventuallyEq.1 hc
  have hpath : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) Complex.I x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const Complex.I).const_add (r : ℂ)
  have hconst : HasDerivAt (fun y : ℝ ↦ (r : ℂ) + (y : ℂ) * Complex.I) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hc
  exact Complex.I_ne_zero (hpath.unique hconst)

-- Helper for horizontal integral congruence on codiscrete set
private lemma HIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {a b c : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ x ∈ Set.uIcc a b, (↑x + ↑c * Complex.I) ∈ R) :
    HIntegral f a b c = HIntegral g a b c := by
  unfold HIntegral
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro x _; exact (Complex.ofRealCLM.analyticAt x).add analyticAt_const)
    (fun x _ ↦ horizontalPath_not_eventuallyConst c x) hmaps

-- Helper for vertical integral congruence on codiscrete set
private lemma VIntegral_congr_codiscreteWithin {f g : ℂ → ℂ} {R : Set ℂ} {c a b : ℝ}
    (h_eq : {s : ℂ | f s = g s} ∈ Filter.codiscreteWithin R)
    (hmaps : ∀ y ∈ Set.uIcc a b, (↑c + ↑y * Complex.I) ∈ R) :
    VIntegral f c a b = VIntegral g c a b := by
  unfold VIntegral; simp only [smul_eq_mul]; congr 1
  exact intervalIntegral_congr_ae_of_codiscreteWithin_along_path h_eq
    (by intro y _; exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt y).mul analyticAt_const))
    (fun x _ ↦ verticalPath_not_eventuallyConst c x) hmaps

-- At the boundary, `f` and its normal-form representative differ only at a discrete set
-- of poles, so their boundary integrals coincide.
private lemma rectangleIntegral'_toMeromorphicNFOn_eq {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w)) :
    RectangleIntegral' f z w = RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w := by
  classical
  let R : Set ℂ := Rectangle z w
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  have h_eq : {s : ℂ | f s = fNF s} ∈ Filter.codiscreteWithin R := by
    simpa [Filter.EventuallyEq, Filter.Eventually, fNF] using
      (toMeromorphicNFOn_eqOn_codiscrete (f := f) (U := R) f_mero)
  have hbot := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_im z w)
  have htop := HIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_im z w)
  have hright := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_right_re z w)
  have hleft := VIntegral_congr_codiscreteWithin h_eq (by simpa [R] using! mapsTo_rectangle_left_re z w)
  unfold RectangleIntegral'; congr 1; unfold RectangleIntegral
  rw [hbot, htop, hright, hleft]

private lemma principalPart_meromorphicOn {R : Set ℂ} {polesFin : Finset ℂ} {c : ℂ → ℂ} :
    MeromorphicOn (fun s ↦ ∑ p ∈ polesFin, c p / (s - p)) R := by
  intro x _
  refine MeromorphicAt.fun_sum (G := fun p s ↦ c p / (s - p)) ?_
  intro p _
  exact (analyticAt_const.meromorphicAt.div
    ((analyticAt_id.sub analyticAt_const).meromorphicAt))

private lemma sub_principalPart_analyticAt_of_not_mem_poles
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {x : ℂ}
    (h_nf : MeromorphicNFAt f x)
    (hxnp : x ∉ polesFin)
    (hxneg : 0 ≤ meromorphicOrderAt f x) :
    AnalyticAt ℂ (f - fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
  have h_f_analytic : AnalyticAt ℂ f x :=
    h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 hxneg
  have h_principal_analytic : AnalyticAt ℂ (fun s ↦ ∑ p ∈ polesFin, residue f p / (s - p)) x := by
    refine Finset.analyticAt_fun_sum polesFin ?_
    intro p hp
    have hxp : x ≠ p := by
      intro heq
      subst heq
      exact hxnp hp
    have : AnalyticAt ℂ (fun z : ℂ ↦ residue f p / (z - p)) x := by
      fun_prop (disch := exact sub_ne_zero.mpr hxp)
    simpa using this
  exact h_f_analytic.sub h_principal_analytic

private lemma meromorphicOrderAt_sub_principalPart_nonneg
    {f : ℂ → ℂ} {polesFin : Finset ℂ} {p : ℂ}
    (hpFin : p ∈ polesFin)
    (h_mero : MeromorphicAt f p)
    (h_ord : meromorphicOrderAt f p = -1) :
    0 ≤ meromorphicOrderAt (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) p := by
  have hcore : (f - fun z ↦ residue f p / (z - p)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    exact simplePole_sub_residue_isBigO_one h_mero h_ord
  let rest : ℂ → ℂ := fun z ↦ ∑ q ∈ polesFin.erase p, residue f q / (z - q)
  have hrest_cont : ContinuousAt rest p := by
    dsimp [rest]
    refine tendsto_finsetSum _ (fun q hq ↦ ?_)
    have hpq : p - q ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hq).1.symm
    have h_cont : ContinuousAt (fun z : ℂ ↦ residue f q / (z - q)) p := by
      fun_prop (disch := exact hpq)
    exact h_cont
  have hrest : rest =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have hbig : rest =O[nhds p] (1 : ℂ → ℂ) :=
      hrest_cont.norm.isBoundedUnder_le.isBigO_one ℂ
    exact IsBigO.mono hbig inf_le_left
  have hraw_big : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) := by
    have htmp : (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) =O[nhdsWithin p ({p}ᶜ)] (1 : ℂ → ℂ) :=
      hcore.sub hrest
    have hdecomp : (f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) =
        (fun z : ℂ ↦ (f z - residue f p / (z - p)) - rest z) := by
      funext z
      dsimp [rest]
      rw [← Finset.add_sum_erase (s := polesFin) (f := fun q ↦ residue f q / (z - q)) hpFin]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    simpa [hdecomp, rest] using htmp
  by_contra hneg
  have hnorm : Filter.Tendsto (fun z : ℂ ↦ ‖(f - fun s ↦ ∑ q ∈ polesFin, residue f q / (s - q)) z‖) (nhdsWithin p ({p}ᶜ)) Filter.atTop := by
    rw [tendsto_norm_atTop_iff_cobounded]
    exact tendsto_cobounded_of_meromorphicOrderAt_neg (not_le.mp hneg)
  exact (Filter.not_isBoundedUnder_of_tendsto_atTop hnorm) hraw_big.isBoundedUnder_le

private lemma holoPart_holomorphicOn {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w))
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    HolomorphicOn (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
      fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) (Rectangle z w) := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart := toMeromorphicNFOn (fNF - principalPart) R
  have h_fNF_mero : MeromorphicOn fNF R := by
    simpa [fNF] using
      (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
  have h_principalPart_mero : MeromorphicOn principalPart R := principalPart_meromorphicOn
  have h_raw_mero : MeromorphicOn (fNF - principalPart) R := h_fNF_mero.sub h_principalPart_mero
  intro x hx
  have h_raw_nonneg : 0 ≤ meromorphicOrderAt (fNF - principalPart) x := by
    by_cases hxp : x ∈ poles
    · have hpFin : x ∈ polesFin := by simpa [polesFin, poles] using hxp
      have hord : meromorphicOrderAt f x = (-1 : ℤ) :=
        meromorphicOrderAt_eq_neg_one_of_simplePole hxp.1 f_simple_poles hxp.2
      have hordNF : meromorphicOrderAt fNF x = (-1 : ℤ) := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hxp.1)]
        exact hord
      exact meromorphicOrderAt_sub_principalPart_nonneg hpFin (h_fNF_mero x hxp.1) hordNF
    · have hxnp : x ∉ polesFin := by
        intro h
        exact hxp (by simpa [polesFin, poles] using h)
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF x := by
        rw [show meromorphicOrderAt fNF x = meromorphicOrderAt f x by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hx)]
        exact le_of_not_gt fun hxneg => hxp ⟨hx, hxneg⟩
      have h_fNF_nf : MeromorphicNFAt fNF x := by
        simpa [fNF] using
          (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hx)
      exact (sub_principalPart_analyticAt_of_not_mem_poles h_fNF_nf hxnp h_fNF_nonneg).meromorphicOrderAt_nonneg
  have h_nf : MeromorphicNFAt holoPart x := by
    simpa [holoPart] using
      (meromorphicNFOn_toMeromorphicNFOn (f := fNF - principalPart) (U := R) hx)
  have h_ord :
      meromorphicOrderAt holoPart x = meromorphicOrderAt (fNF - principalPart) x := by
    simpa [holoPart] using
      (meromorphicOrderAt_toMeromorphicNFOn (f := fNF - principalPart) (U := R) h_raw_mero hx)
  exact (h_nf.meromorphicOrderAt_nonneg_iff_analyticAt.1 (h_ord.symm ▸ h_raw_nonneg)).differentiableAt.differentiableWithinAt

-- Since no poles lie on the boundary of the rectangle, the principal part is continuous
-- on the boundary and therefore integrable.
private lemma principalPart_borderIntegrable {f : ℂ → ℂ} {z w : ℂ}
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  classical
  let R := Rectangle z w
  let poles := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin := f_poles_finite.toFinset
  let fNF := toMeromorphicNFOn f R
  let principalPart := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp f_no_poles_boundary
    ((by simpa [polesFin, poles] using hp : p ∈ poles).2) (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ residue fNF p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

private lemma rectangle_mem_nhds_of_interior {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (hpR : p ∈ Rectangle z w) (hpnot : p ∉ RectangleBorder z w) :
    Rectangle z w ∈ nhds p := by
  rw [mem_Rect zRe_le_wRe zIm_le_wIm] at hpR
  have hp_re_left : z.re < p.re :=
    lt_of_le_of_ne hpR.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_re_right : p.re < w.re :=
    lt_of_le_of_ne hpR.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.2.2.1, hpR.2.2.2, zIm_le_wIm, mem_reProdIm])
  have hp_im_left : z.im < p.im :=
    lt_of_le_of_ne hpR.2.2.1 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  have hp_im_right : p.im < w.im :=
    lt_of_le_of_ne hpR.2.2.2 fun hEq => hpnot
      (by simp [RectangleBorder, hEq, hpR.1, hpR.2.1, zRe_le_wRe, mem_reProdIm])
  rw [rectangle_mem_nhds_iff, mem_reProdIm, Set.uIoo_of_le zRe_le_wRe, Set.uIoo_of_le zIm_le_wIm]
  exact ⟨⟨hp_re_left, hp_re_right⟩, ⟨hp_im_left, hp_im_right⟩⟩

private lemma sum_div_rectangleBorderIntegrable {z w : ℂ} {S : Finset ℂ}
    (hS_disjoint : Disjoint (RectangleBorder z w) S) (c : ℂ → ℂ) :
    RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w := by
  refine ContinuousOn.rectangleBorder_integrable ?_
  refine continuousOn_finsetSum _ ?_
  intro p hp s hs
  have hsp : s ≠ p := fun hsp => Set.disjoint_right.mp hS_disjoint hp (hsp ▸ hs)
  have : ContinuousAt (fun z : ℂ ↦ c p / (z - p)) s := by
    fun_prop (disch := exact sub_ne_zero.mpr hsp)
  exact this.continuousWithinAt

-- The integral of a sum of simple pole terms `c p / (s - p)` along the boundary of the rectangle
-- equals the sum of the coefficients `c p` for all points `p` in the interior.
private lemma rectangleIntegral'_sum_div_sub {z w : ℂ} (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    {S : Finset ℂ} (hS_subset : (S : Set ℂ) ⊆ Rectangle z w)
    (hS_disjoint : Disjoint (RectangleBorder z w) S)
    (c : ℂ → ℂ) :
    RectangleIntegral' (fun s ↦ ∑ p ∈ S, c p / (s - p)) z w = ∑ p ∈ S, c p := by
  classical
  have h_partial_border : ∀ (S' : Finset ℂ), S' ⊆ S → RectangleBorderIntegrable (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
    intro S' hS'
    exact sum_div_rectangleBorderIntegrable (Disjoint.mono_right hS' hS_disjoint) c
  have h_term_integral : ∀ {p : ℂ}, p ∈ S → RectangleIntegral' (fun s ↦ c p / (s - p)) z w = c p :=
    fun {p} hp => ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm
      (rectangle_mem_nhds_of_interior zRe_le_wRe zIm_le_wIm
        (hS_subset hp) (Set.disjoint_right.mp hS_disjoint hp))
  have h_partial_integral :
      ∀ (S' : Finset ℂ), S' ⊆ S →
        RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w =
          ∑ p ∈ S', c p := by
    intro S' hS'
    revert hS'
    refine Finset.induction_on S' ?_ ?_
    · intro _
      simp [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral]
    · intro a S' ha ih hS'
      obtain ⟨haFin, hSsub⟩ := Finset.insert_subset_iff.mp hS'
      have hterm_border :
          RectangleBorderIntegrable (fun s ↦ c a / (s - a)) z w :=
        by simpa using h_partial_border ({a} : Finset ℂ) (Finset.singleton_subset_iff.mpr haFin)
      have hfun :
          (fun s ↦ ∑ p ∈ insert a S', c p / (s - p)) =
            (fun s ↦ c a / (s - a)) +
              (fun s ↦ ∑ p ∈ S', c p / (s - p)) := by
        funext s; simp [Finset.sum_insert, ha]
      have h_add_primed :
          RectangleIntegral' ((fun s ↦ c a / (s - a)) + (fun s ↦ ∑ p ∈ S', c p / (s - p))) z w =
            RectangleIntegral' (fun s ↦ c a / (s - a)) z w +
              RectangleIntegral' (fun s ↦ ∑ p ∈ S', c p / (s - p)) z w := by
        unfold RectangleIntegral'
        rw [RectangleBorderIntegrable.add hterm_border (h_partial_border S' hSsub), smul_add]
      rw [hfun, h_add_primed, h_term_integral haFin, ih hSsub, Finset.sum_insert ha]
  exact h_partial_integral S (by intro p hp; exact hp)

-- Splits the integral of `fNF` into the integral of its holomorphic part and its principal part.
private lemma toMeromorphicNFOn_add_integral {f : ℂ → ℂ} {z w : ℂ}
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' (toMeromorphicNFOn f (Rectangle z w)) z w =
      RectangleIntegral' (toMeromorphicNFOn (toMeromorphicNFOn f (Rectangle z w) -
        fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) (Rectangle z w)) z w +
      RectangleIntegral' (fun s ↦ ∑ p ∈ f_poles_finite.toFinset, residue (toMeromorphicNFOn f (Rectangle z w)) p / (s - p)) z w := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_holoPart_border : RectangleBorderIntegrable holoPart z w :=
    (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).rectangleBorderIntegrable
  have h_fNF_eq :
      Set.EqOn fNF (holoPart + principalPart) (RectangleBorder z w) := by
    intro s hs
    have hsR : s ∈ R := rectangleBorder_subset_rectangle z w hs
    have hsnp : s ∉ poles := fun hsp => Set.disjoint_right.mp f_no_poles_boundary hsp.2 hs
    have hraw_analytic : AnalyticAt ℂ (fNF - principalPart) s := by
      have h_fNF_nonneg : 0 ≤ meromorphicOrderAt fNF s := by
        rw [show meromorphicOrderAt fNF s = meromorphicOrderAt f s by
          simpa [fNF] using
            (meromorphicOrderAt_toMeromorphicNFOn (f := f) (U := R) f_mero hsR)]
        exact le_of_not_gt fun hsneg => hsnp ⟨hsR, hsneg⟩
      exact sub_principalPart_analyticAt_of_not_mem_poles
        (by simpa [fNF] using meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R) hsR)
        (fun h => hsnp (by simpa [polesFin, poles] using h))
        h_fNF_nonneg
    have hs_eq : holoPart s = (fNF - principalPart) s := by
      rw [show holoPart = toMeromorphicNFOn (fNF - principalPart) R by rfl]
      have h_fNF_mero : MeromorphicOn fNF R := by
        simpa [fNF] using (meromorphicNFOn_toMeromorphicNFOn (f := f) (U := R)).meromorphicOn
      have hf_sub_mero : MeromorphicOn (fNF - principalPart) R :=
        h_fNF_mero.sub principalPart_meromorphicOn
      rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (f := fNF - principalPart) (U := R) hf_sub_mero hsR]
      exact congr_fun (toMeromorphicNFAt_eq_self.2 hraw_analytic.meromorphicNFAt) s
    calc
      fNF s = (fNF - principalPart) s + principalPart s := by simp
      _ = holoPart s + principalPart s := by rw [← hs_eq]
  rw [RectangleIntegral'_congr h_fNF_eq, RectangleIntegral',
    RectangleBorderIntegrable.add h_holoPart_border
      (principalPart_borderIntegrable f_no_poles_boundary f_poles_finite), smul_add]

/-- The Residue Theorem on a rectangle for functions with simple poles. -/
lemma RectangleIntegral'_eq_sumResiduesIn {f : ℂ → ℂ} {z w : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (f_mero : MeromorphicOn f (Rectangle z w))
    (f_no_poles_boundary : Disjoint (RectangleBorder z w) {z | meromorphicOrderAt f z < 0})
    (f_poles_finite : (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}).Finite)
    (f_simple_poles : HasSimplePolesOn f (Rectangle z w)) :
    RectangleIntegral' f z w = sumResiduesIn f (Rectangle z w ∩ {z | meromorphicOrderAt f z < 0}) := by
  let R : Set ℂ := Rectangle z w
  let poles : Set ℂ := R ∩ {u | meromorphicOrderAt f u < 0}
  let polesFin : Finset ℂ := f_poles_finite.toFinset
  let fNF : ℂ → ℂ := toMeromorphicNFOn f R
  let principalPart : ℂ → ℂ := fun s ↦ ∑ p ∈ polesFin, residue fNF p / (s - p)
  let holoPart : ℂ → ℂ := toMeromorphicNFOn (fNF - principalPart) R
  have h_residue_congr : sumResiduesIn f poles = sumResiduesIn fNF poles := by
    rw [sumResiduesIn, sumResiduesIn]
    apply tsum_congr
    intro p
    exact (residue_toMeromorphicNFOn_eq_residue p.2.1 f_mero f_simple_poles p.2.2).symm
  have h_principalPart_integral : RectangleIntegral' principalPart z w = sumResiduesIn fNF poles := by
    have h_sum : RectangleIntegral' principalPart z w = ∑ p ∈ polesFin, residue fNF p := by
      apply rectangleIntegral'_sum_div_sub zRe_le_wRe zIm_le_wIm
      · intro p hp
        dsimp [polesFin, poles, R] at hp
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
        exact hp.1
      · exact Disjoint.mono_right (by rw [f_poles_finite.coe_toFinset]; exact Set.inter_subset_right) f_no_poles_boundary
    rw [h_sum]
    have h_eq_poles : poles = ↑polesFin := by
      dsimp [poles, polesFin, R]
      exact f_poles_finite.coe_toFinset.symm
    rw [sumResiduesIn, h_eq_poles,
      tsum_fintype (f := fun p : (polesFin : Set ℂ) => residue fNF p),
      ← Finset.sum_coe_sort polesFin]; rfl
  calc
    RectangleIntegral' f z w = RectangleIntegral' fNF z w := rectangleIntegral'_toMeromorphicNFOn_eq f_mero
    _ = RectangleIntegral' holoPart z w + RectangleIntegral' principalPart z w :=
      toMeromorphicNFOn_add_integral f_mero f_no_poles_boundary f_poles_finite f_simple_poles
    _ = 0 + sumResiduesIn fNF poles := by
      rw [h_principalPart_integral]
      rw [RectangleIntegral',
        (holoPart_holomorphicOn f_mero f_simple_poles f_poles_finite).vanishesOnRectangle subset_rfl]
      simp
    _ = sumResiduesIn fNF poles := by simp
    _ = sumResiduesIn f poles := h_residue_congr.symm

lemma residue_eq_zero_of_not_pole_of_meromorphicAt {F : ℂ → ℂ} {s : ℂ}
    (hs_mero : MeromorphicAt F s) (hs_not_pole : 0 ≤ meromorphicOrderAt F s) :
    residue F s = 0 := by
  apply residue_eq_of_tendsto
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs_mero hs_not_pole
  have hsub : Filter.Tendsto (fun z : ℂ ↦ z - s) (nhdsWithin s {s}ᶜ) (nhds 0) :=
    tendsto_sub_nhds_zero_iff.mpr (tendsto_id.mono_left nhdsWithin_le_nhds)
  simpa using hsub.mul hc

lemma sumResiduesIn_inter_eq_of_set_eq {F : ℂ → ℂ} {Rn S2 P : Set ℂ}
    (h_set_eq : Rn ∩ P = S2 ∩ P)
    (h_residue_zero : ∀ s ∈ S2, s ∉ P → residue F s = 0) :
    sumResiduesIn F (Rn ∩ P) = sumResiduesIn F S2 := by
  rw [sumResiduesIn, sumResiduesIn, tsum_subtype, tsum_subtype]
  apply tsum_congr
  intro s
  by_cases hs_S2 : s ∈ S2
  · by_cases hs_pole : s ∈ P
    · have hs_rect_pole : s ∈ Rn ∩ P := h_set_eq.symm ▸ ⟨hs_S2, hs_pole⟩
      simp [hs_S2, hs_rect_pole]
    · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_pole hs.2
      have hres0 : residue F s = 0 := h_residue_zero s hs_S2 hs_pole
      simp [hs_S2, hs_not_rect_pole, hres0]
  · have hs_not_rect_pole : s ∉ Rn ∩ P := fun hs => hs_S2 (h_set_eq ▸ hs).1
    simp [hs_S2, hs_not_rect_pole]

end ZetaCertificateFile34

/- Source module Zeta23.Analytic.RectangleLogDeriv. -/
section ZetaCertificateFile35

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Residue calculus on rectangles beyond one simple pole.
Used for the weighted contour integral ∮ H·Λ'/Λ and for the Riemann–von Mangoldt count
N(T₁,T₂) = (1/2πi)∮ Λ'/Λ.

* `residueTheorem_finset`: f holomorphic on Rectangle z w minus a finite set S of interior points, with
  f − A p/(s − p) bounded near each p ∈ S  ⟹  RectangleIntegral' f z w = Σ_{p∈S} A p.
  (Induction on S: subtract one principal part, remove the singularity, recurse.)
* `rectangleIntegral'_mul_logDeriv` (the "argument principle with weight"): f, g analytic on a
  neighbourhood of each point of Rectangle z w, f ≠ 0 on the border, Z = the (finite) zero set of
  f in the rectangle  ⟹  RectangleIntegral' (g · f'/f) z w = Σ_{ρ∈Z} ord_ρ(f) · g(ρ).
* `finite_zeros_rectangle`, `rectangleIntegral'_mul_logDeriv'`: the zero set is finite; self-contained form.
-/




open Complex Set Topology Filter Asymptotics Real


namespace Zeta23
namespace Analytic

/-- **Residue theorem on a rectangle for finitely many simple poles.** -/
theorem residueTheorem_finset {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hS : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (fHolo : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (near : ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at fHolo
    rw [Finset.sum_empty]
    show (1 / (2 * π * I)) • RectangleIntegral f z w = 0
    rw [fHolo.vanishesOnRectangle subset_rfl, smul_zero]
  | @insert p S hpS ih =>
    have hp : Rectangle z w ∈ 𝓝 p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Rectangle z w ∈ 𝓝 q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    -- the principal part at p, the remainder f₁, and its extension f₂ across p
    set P : ℂ → ℂ := fun s => A p / (s - p) with hP
    set f₁ : ℂ → ℂ := f - P with hf₁
    set f₂ : ℂ → ℂ := Function.update f₁ p (limUnder (𝓝[≠] p) f₁) with hf₂
    have hPdiff : ∀ s, s ≠ p → DifferentiableAt ℂ P s := by
      intro s hs
      have : s - p ≠ 0 := sub_ne_zero.mpr hs
      simp only [hP]
      fun_prop (disch := assumption)
    have hf₁holo : HolomorphicOn f₁ (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) := by
      refine fHolo.sub ?_
      intro s hs
      apply (hPdiff s ?_).differentiableWithinAt
      intro h
      apply hs.2
      simp [h]
    have hSclosed : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
    have hRS : Rectangle z w \ (S : Set ℂ) ∈ 𝓝 p := by
      change Rectangle z w ∩ (S : Set ℂ)ᶜ ∈ 𝓝 p
      exact Filter.inter_mem hp (hSclosed.isOpen_compl.mem_nhds (by simpa using hpS))
    obtain ⟨U, hU, hbdd⟩ := IsBigO_to_BddAbove (near p (Finset.mem_insert_self p S))
    have hV : U ∩ (Rectangle z w \ (S : Set ℂ)) ∈ 𝓝 p := Filter.inter_mem hU hRS
    have hf₁V : DifferentiableOn ℂ f₁ ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p}) := by
      apply hf₁holo.mono
      rintro s ⟨⟨_, hsR, hsS⟩, hsp⟩
      refine ⟨hsR, ?_⟩
      simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or]
      exact ⟨by simpa using hsp, by simpa using hsS⟩
    have hbddV : BddAbove (norm ∘ f₁ '' ((U ∩ (Rectangle z w \ (S : Set ℂ))) \ {p})) :=
      hbdd.mono (image_mono (Set.sdiff_subset_sdiff_left inter_subset_left))
    have hf₂V : DifferentiableOn ℂ f₂ (U ∩ (Rectangle z w \ (S : Set ℂ))) :=
      differentiableOn_update_limUnder_of_bddAbove hV hf₁V hbddV
    have hf₂eq : ∀ s, s ≠ p → f₂ s = f₁ s := fun s hs => Function.update_of_ne hs _ _
    -- f₂ is holomorphic on the rectangle minus the remaining poles
    have hf₂holo : HolomorphicOn f₂ (Rectangle z w \ (S : Set ℂ)) := by
      intro s hs
      by_cases hsp : s = p
      · rw [hsp]
        exact (hf₂V.differentiableAt hV).differentiableWithinAt
      · have h1 : DifferentiableWithinAt ℂ f₁
            (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) s :=
          hf₁holo s ⟨hs.1, by
            simp only [Finset.coe_insert, mem_insert_iff, Finset.mem_coe, not_or]
            exact ⟨hsp, by simpa using hs.2⟩⟩
        have hset : (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ))
            = (Rectangle z w \ (S : Set ℂ)) ∩ {p}ᶜ := by
          ext x
          simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, Finset.mem_coe, not_or,
            mem_inter_iff, mem_compl_iff, mem_singleton_iff]
          tauto
        rw [hset] at h1
        have hpc : {p}ᶜ ∈ 𝓝[Rectangle z w \ (S : Set ℂ)] s :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hsp)
        rw [differentiableWithinAt_inter' hpc] at h1
        refine h1.congr_of_eventuallyEq ?_ (hf₂eq s hsp)
        filter_upwards [hpc] with x hx
        exact hf₂eq x hx
    -- the principal parts at the other poles are unchanged
    have near₂ : ∀ q ∈ S, (f₂ - fun s => A q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
      intro q hq
      have hqp : q ≠ p := fun h => hpS (h ▸ hq)
      have hev : ((f - fun s => A q / (s - q)) - P)
          =ᶠ[𝓝[≠] q] (f₂ - fun s => A q / (s - q)) := by
        have : {p}ᶜ ∈ 𝓝[≠] q :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hqp)
        filter_upwards [this] with s hs
        simp only [Pi.sub_apply, hf₂eq s hs, hf₁]
        ring
      have hPO : P =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
        have hc : ContinuousAt P q := (hPdiff q hqp).continuousAt
        exact (hc.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      exact ((near q (Finset.mem_insert_of_mem hq)).sub hPO).congr' hev EventuallyEq.rfl
    have ih' := ih hS' hf₂holo near₂
    -- on the border, f = f₂ + P
    have hborder : EqOn f (f₂ + P) (RectangleBorder z w) := by
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      simp only [Pi.add_apply, hf₂eq s hsp, hf₁, Pi.sub_apply, sub_add_cancel]
    have hbS : ∀ s ∈ RectangleBorder z w, s ∈ Rectangle z w \ (S : Set ℂ) := fun s hs =>
      ⟨rectangleBorder_subset_rectangle z w hs,
        fun hsS => not_mem_rectangleBorder_of_rectangle_mem_nhds (hS' s hsS) hs⟩
    have hi₂ : RectangleBorderIntegrable f₂ z w :=
      ContinuousOn.rectangleBorder_integrable (hf₂holo.continuousOn.mono hbS)
    have hiP : RectangleBorderIntegrable P z w := by
      apply ContinuousOn.rectangleBorder_integrable
      intro s hs
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      exact (hPdiff s hsp).continuousAt.continuousWithinAt
    rw [RectangleIntegral'_congr hborder, Finset.sum_insert hpS]
    show (1 / (2 * π * I)) • RectangleIntegral (f₂ + P) z w = _
    rw [RectangleBorderIntegrable.add hi₂ hiP, smul_add]
    show RectangleIntegral' f₂ z w + RectangleIntegral' P z w = _
    rw [ih', ResidueTheoremInRectangle hre him hp, add_comm]

/-- The zero set of a function analytic on a neighbourhood of every point of a rectangle and
nonvanishing at one of its points is finite. -/
theorem finite_zeros_rectangle {f : ℂ → ℂ} {z w : ℂ} (hf : AnalyticOnNhd ℂ f (Rectangle z w))
    {x : ℂ} (hx : x ∈ Rectangle z w) (hfx : f x ≠ 0) :
    (Rectangle z w ∩ f ⁻¹' {0}).Finite := by
  have hconv : Convex ℝ (Rectangle z w) := by
    rw [rectangle_eq_convexHull]; exact convex_convexHull ℝ _
  have hcomp : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  refine IsCompact.finite ?_ ?_
  · exact hcomp.of_isClosed_subset
      (hf.continuousOn.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_singleton)
      inter_subset_left
  · rw [inter_comm]
    exact isDiscrete_of_codiscreteWithin
      (hf.preimage_zero_mem_codiscreteWithin hfx hx ⟨⟨x, hx⟩, hconv.isPreconnected⟩)

/-! ## Meromorphic version: finitely many zeros AND poles inside the rectangle

Intended for f = completedRiemannZeta (simple poles at 0 and 1, residues ∓1):
(1/2πi) ∮ g·(f'/f) = Σ_{zeros ρ} ord_ρ(f)·g(ρ) − Σ_{poles p} m_p·g(p).
A pole of order m at p is witnessed elementarily by  (s − p)^m · f(s) → c ≠ 0  (s → p, s ≠ p),
which is the shape of Mathlib's `completedRiemannZeta_residue_one` (m = 1). -/

/-- **Weighted argument principle with poles.** f analytic on a neighbourhood of every point of
the closed rectangle except at the finitely many interior points P, where (s − p)^{m p} f(s) → c_p ≠ 0;
g analytic on a neighbourhood of every point; f ≠ 0 on the border; Z = zero set of f in the
rectangle (off P). Then (1/2πi)∮ g·f'/f = Σ_{ρ∈Z} ord_ρ(f) g(ρ) − Σ_{p∈P} m_p g(p). -/
theorem rectangleIntegral'_mul_logDeriv_of_poles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z P : Finset ℂ) (hZP : Disjoint Z P)
    (hPint : ∀ p ∈ P, Rectangle z w ∈ 𝓝 p)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w \ (P : Set ℂ)))
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hZ : ∀ s ∈ Rectangle z w \ (P : Set ℂ), f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (m : ℂ → ℕ)
    (hpole : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s - p) ^ m p * f s) (𝓝[≠] p) (𝓝 c)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ - ∑ p ∈ P, (m p : ℂ) * g p := by
  classical
  have hZnotP : ∀ ρ ∈ Z, ρ ∉ P := fun ρ hρ hρP => Finset.disjoint_left.mp hZP hρ hρP
  have hZmem : ∀ ρ ∈ Z, ρ ∈ Rectangle z w \ (P : Set ℂ) := fun ρ hρ =>
    ⟨hZsub hρ, by simpa using hZnotP ρ hρ⟩
  -- zeros are interior points
  have hZint : ∀ ρ ∈ Z, Rectangle z w ∈ 𝓝 ρ := by
    intro ρ hρ
    have hρR : ρ ∈ Rectangle z w := hZsub hρ
    have hρB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h ((hZ ρ (hZmem ρ hρ)).mpr hρ)
    obtain ⟨h1, h2⟩ := hρR
    have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
    have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, not_or] at hρB
    obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hρB
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
    refine ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm, h2⟩),
      lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h, h2⟩)⟩,
      ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1, h.symm⟩),
      lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1, h⟩)⟩⟩
  -- residues: +ord·g at zeros, −m·g at poles
  let A : ℂ → ℂ := fun q => if q ∈ P then -((m q : ℂ) * g q) else (analyticOrderNatAt f q : ℂ) * g q
  have hint : ∀ q ∈ Z ∪ P, Rectangle z w ∈ 𝓝 q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    exacts [hZint q hq, hPint q hq]
  have key := residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him (Z ∪ P) A hint
    ?holo ?near
  · rw [key, Finset.sum_union hZP]
    have hZsum : ∑ q ∈ Z, A q = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ :=
      Finset.sum_congr rfl (fun q hq => by simp [A, hZnotP q hq])
    have hPsum : ∑ q ∈ P, A q = -∑ p ∈ P, (m p : ℂ) * g p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun q hq => by simp [A, hq])
    rw [hZsum, hPsum, sub_eq_add_neg]
  case holo =>
    intro s hs
    have hsP : s ∉ P := fun h => hs.2 (by simp [h])
    have hsZ : s ∉ Z := fun h => hs.2 (by simp [h])
    have hsRP : s ∈ Rectangle z w \ (P : Set ℂ) := ⟨hs.1, by simpa using hsP⟩
    have hfs : f s ≠ 0 := fun h => hsZ ((hZ s hsRP).mp h)
    have hfa := hf s hsRP
    have hga := hg s hs.1
    apply DifferentiableAt.differentiableWithinAt
    show DifferentiableAt ℂ (fun s => g s * (deriv f s / f s)) s
    exact hga.differentiableAt.mul (hfa.deriv.differentiableAt.div hfa.differentiableAt hfs)
  case near =>
    intro q hq
    rcases Finset.mem_union.mp hq with hρ | hp
    · ---------------- a zero ρ := q
      have hρRP := hZmem q hρ
      have hga := hg q (hZsub hρ)
      have hA : A q = (analyticOrderNatAt f q : ℂ) * g q := by simp [A, hZnotP q hρ]
      by_cases htop : analyticOrderAt f q = ⊤
      · -- f vanishes identically near q: everything is 0
        have h0 : ∀ᶠ s in 𝓝 q, f s = 0 := analyticOrderAt_eq_top.mp htop
        have hO : (fun _ : ℂ => (0 : ℂ)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := isBigO_zero _ _
        refine hO.congr' ?_ EventuallyEq.rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h0.eventually_nhds)] with s hs
        have hs' : f =ᶠ[𝓝 s] fun _ => (0 : ℂ) := hs
        have hds : deriv f s = 0 := by
          rw [hs'.deriv_eq]; simp
        simp [hA, logDeriv_apply, hds, analyticOrderNatAt, htop]
      obtain ⟨h, hh, hh0, hfh⟩ := (hf q hρRP).analyticOrderAt_ne_top.mp htop
      have hh_ne : ∀ᶠ s in 𝓝 q, h s ≠ 0 := hh.continuousAt.eventually_ne hh0
      have h2 : ∀ᶠ s in 𝓝 q, f =ᶠ[𝓝 s] (fun s => (s - q) ^ analyticOrderNatAt f q • h s) :=
        hfh.eventually_nhds
      have h3 : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ h s := hh.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q)) + g s * logDeriv h s
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2,
          mem_nhdsWithin_of_mem_nhds hh_ne, mem_nhdsWithin_of_mem_nhds h3]
          with s hs hfs hhs hhas
        have hsq : s - q ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
        have hld : logDeriv f s = (analyticOrderNatAt f q : ℂ) / (s - q) + logDeriv h s := by
          have e1 : logDeriv f s
              = logDeriv (fun s => (s - q) ^ analyticOrderNatAt f q * h s) s := by
            simp only [logDeriv_apply, hfs.deriv_eq, hfs.self_of_nhds, smul_eq_mul]
          rw [e1, logDeriv_fun_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
            (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) s
              = (analyticOrderNatAt f q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ analyticOrderNatAt f q)
                = (fun x : ℂ => x ^ analyticOrderNatAt f q) ∘ (fun s => s - q) from rfl,
              logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        simp only [Pi.sub_apply, hld, hA]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv h q)) := by
        have : ContinuousAt (fun s => g s * logDeriv h s) q := by
          show ContinuousAt (fun s => g s * (deriv h s / h s)) q
          exact hga.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q))
          + g s * logDeriv h s) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        ((hslope.const_mul (analyticOrderNatAt f q : ℂ)).add hcont).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl
    · ---------------- a pole p := q
      obtain ⟨c, hc, hT⟩ := hpole q hp
      have hqR : q ∈ Rectangle z w := mem_of_mem_nhds (hPint q hp)
      have hga := hg q hqR
      have hA : A q = -((m q : ℂ) * g q) := by simp [A, hp]
      -- the regularisation G := (s − q)^m · f, extended by c at q: analytic at q, G q ≠ 0
      set F : ℂ → ℂ := fun s => (s - q) ^ m q * f s with hF
      set G : ℂ → ℂ := Function.update F q c with hG
      have hGq : G q = c := Function.update_self _ _ _
      have hGF : ∀ s, s ≠ q → G s = F s := fun s hs => Function.update_of_ne hs _ _
      have hPc : ((P : Set ℂ) \ {q})ᶜ ∈ 𝓝 q :=
        (P.finite_toSet.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      have hnear : ∀ᶠ s in 𝓝[≠] q, s ≠ q ∧ s ∈ Rectangle z w \ (P : Set ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hPint q hp),
          mem_nhdsWithin_of_mem_nhds hPc, self_mem_nhdsWithin] with s h1 h2 h3
        have h3' : s ≠ q := by simpa using h3
        exact ⟨h3', h1, fun hsP => h2 ⟨hsP, by simpa using h3'⟩⟩
      have hGdiff : ∀ᶠ s in 𝓝[≠] q, DifferentiableAt ℂ G s := by
        filter_upwards [hnear] with s ⟨hsq, hsRP⟩
        have hFs : DifferentiableAt ℂ F s :=
          ((differentiableAt_id.sub_const q).pow _).mul (hf s hsRP).differentiableAt
        refine hFs.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
        exact hGF x hx
      have hGcont : ContinuousAt G q := by
        rw [hG, continuousAt_update_same]
        exact hT
      have hGan : AnalyticAt ℂ G q :=
        analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGdiff hGcont
      have hG0 : G q ≠ 0 := by rwa [hGq]
      have hFne : ∀ᶠ s in 𝓝[≠] q, F s ≠ 0 := hT.eventually_ne hc
      have hGan' : ∀ᶠ s in 𝓝 q, AnalyticAt ℂ G s := hGan.eventually_analyticAt
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q))
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [hnear, hFne, mem_nhdsWithin_of_mem_nhds hGan'] with s ⟨hsq, hsRP⟩ hFs hGs
        have hsq' : s - q ≠ 0 := sub_ne_zero.mpr hsq
        have hfs : f s ≠ 0 := fun h => hFs (by simp [hF, h])
        have hfd : DifferentiableAt ℂ f s := (hf s hsRP).differentiableAt
        have hldF : logDeriv F s = (m q : ℂ) / (s - q) + logDeriv f s := by
          rw [hF, logDeriv_fun_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ hsq') hfs (by fun_prop) hfd]
          have e2 : logDeriv (fun s : ℂ => (s - q) ^ m q) s = (m q : ℂ) / (s - q) := by
            rw [show (fun s : ℂ => (s - q) ^ m q) = (fun x : ℂ => x ^ m q) ∘ (fun s => s - q)
                from rfl, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
            simp
          rw [e2]
        have hGFs : G =ᶠ[𝓝 s] F := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx
          exact hGF x hx
        have hldG : logDeriv G s = logDeriv F s := by
          simp only [logDeriv_apply, hGFs.deriv_eq, hGFs.self_of_nhds]
        simp only [Pi.sub_apply, hA, hldG, hldF]
        ring
      have hslope : Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hcont : Tendsto (fun s => g s * logDeriv G s) (𝓝[≠] q)
          (𝓝 (g q * logDeriv G q)) := by
        have : ContinuousAt (fun s => g s * logDeriv G s) q := by
          show ContinuousAt (fun s => g s * (deriv G s / G s)) q
          exact hga.continuousAt.mul (hGan.deriv.continuousAt.div hGan.continuousAt hG0)
        exact this.tendsto.mono_left nhdsWithin_le_nhds
      have hO : (fun s => g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q)))
          =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
        (hcont.sub (hslope.const_mul (m q : ℂ))).isBigO_one ℂ
      exact hO.congr' hexp EventuallyEq.rfl

/-- **Weighted argument principle on a rectangle.** For f, g analytic on a neighbourhood of every
point of the closed rectangle, f nonvanishing on its border, and Z the zero set of f in the
rectangle (as a Finset):  (1/2πi) ∮ g·(f'/f) = Σ_{ρ ∈ Z} ord_ρ(f)·g(ρ). -/
theorem rectangleIntegral'_mul_logDeriv {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  have h := rectangleIntegral'_mul_logDeriv_of_poles hre him Z ∅ (Finset.disjoint_empty_right _)
    (by simp) (by simpa using hf) hg hborder (by simpa using hZ) hZsub (fun _ => 0) (by simp)
  simpa using h

/-- **Weighted argument principle, self-contained form**: as `rectangleIntegral'_mul_logDeriv`, with
the finite zero set produced rather than supplied. -/
theorem rectangleIntegral'_mul_logDeriv' {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ (finite_zeros_rectangle hf (rectangleBorder_subset_rectangle z w
          (show z ∈ RectangleBorder z w from Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))))
          (hborder z (Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))))).toFinset,
        (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  classical
  set hfin := finite_zeros_rectangle hf (rectangleBorder_subset_rectangle z w
    (show z ∈ RectangleBorder z w from Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))))
    (hborder z (Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))))
  refine rectangleIntegral'_mul_logDeriv hre him hf hg hborder hfin.toFinset ?_ ?_
  · intro s hs
    simp [Set.Finite.mem_toFinset, hs]
  · intro s hs
    exact ((Set.Finite.mem_toFinset _).mp hs).1


end Analytic
end Zeta23

end ZetaCertificateFile35

/- Source module Zeta23.RvM.GammaSide. -/
section ZetaCertificateFile36

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/GammaSide.lean — the Γ-factor side of the folded contour is
EXACTLY the paper's ∫μ:  (1/π)·Im ∫_L Γℝ'/Γℝ ds = ∫_{T₁}^{T₂} μ(t) dt  for 0 < T₁,
because Γℝ'/Γℝ is holomorphic on Re s > 0 (Cauchy–Goursat on [½,2]×[T₁,T₂] moves L to the critical-line
segment) and Re Γℝ'/Γℝ(½+it) = ½ Re ψ(¼+it/2) − ½ log π = π·μ(t)  (Γℝ(s) = π^{−s/2}Γ(s/2), μ = Zeta23.mu).
-/







open Complex MeasureTheory Set
open scoped Interval


namespace Zeta23.RvM

/-- the open right half-plane -/
def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

lemma Gamma_half_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
  apply Complex.differentiableAt_Gamma
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma Gammaℝ_differentiableOn : DifferentiableOn ℂ Complex.Gammaℝ rightHalfPlane := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s := by
    apply DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s :=
    (Gamma_half_differentiableAt hs).comp s (by fun_prop)
  have : Complex.Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    funext s; rw [Complex.Gammaℝ_def]
  rw [this]
  exact h1.mul h2

lemma Gammaℝ_analyticOnNhd : AnalyticOnNhd ℂ Complex.Gammaℝ rightHalfPlane :=
  Gammaℝ_differentiableOn.analyticOnNhd isOpen_rightHalfPlane

/-- logDeriv Γℝ is holomorphic on Re s > 0. -/
lemma logDeriv_Gammaℝ_differentiableOn : DifferentiableOn ℂ (logDeriv Complex.Gammaℝ) rightHalfPlane := by
  have hA := Gammaℝ_analyticOnNhd
  have hd : DifferentiableOn ℂ (deriv Complex.Gammaℝ) rightHalfPlane := hA.deriv.differentiableOn
  have : logDeriv Complex.Gammaℝ = fun s => deriv Complex.Gammaℝ s / Complex.Gammaℝ s := by
    funext s; rfl
  rw [this]
  exact hd.div hA.differentiableOn fun s hs => Complex.Gammaℝ_ne_zero_of_re_pos hs

/-- logDeriv Γℝ(s) = −(log π)/2 + ½ ψ(s/2) on Re s > 0 (ψ = Complex.digamma = Γ'/Γ). -/
theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s = -(Real.log Real.pi : ℂ) / 2 + (1/2 : ℂ) * Complex.digamma (s / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    funext s; rw [Complex.Gammaℝ_def]
  have hf : (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s ≠ 0 := by
    simp only [ne_eq, cpow_eq_zero_iff, hπ, false_and, not_false_eq_true]
  have hg : (fun s : ℂ => Complex.Gamma (s / 2)) s ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdf : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hπ)
  have hdg : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s :=
    (Gamma_half_differentiableAt hs).comp s (by fun_prop)
  rw [e, logDeriv_fun_mul (f := fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) (g := fun s : ℂ => Complex.Gamma (s / 2)) s hf hg hdf hdg]
  -- first factor
  have h1 : logDeriv (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    have hder : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s := by
      have : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2 : ℂ) s := by
        simpa using ((hasDerivAt_id s).neg.div_const (2:ℂ))
      exact this.const_cpow (Or.inl hπ)
    rw [logDeriv_apply, hder.deriv]
    have hne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := hf
    rw [Complex.ofReal_log Real.pi_pos.le]
    field_simp
  -- second factor
  have h2 : logDeriv (fun s : ℂ => Complex.Gamma (s / 2)) s = (1/2 : ℂ) * Complex.digamma (s / 2) := by
    have := logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => s / 2) (x := s)
      (Gamma_half_differentiableAt hs) (by fun_prop)
    rw [show (Complex.Gamma ∘ fun s : ℂ => s / 2) = fun s => Complex.Gamma (s / 2) from rfl] at this
    rw [this, Complex.digamma_def]
    have : deriv (fun s : ℂ => s / 2) s = 1 / 2 := by
      rw [deriv_div_const, deriv_id'']
    rw [this]; ring
  rw [h1, h2]

/-- on the critical line: Re(logDeriv Γℝ(½+it)) = π·μ(t). -/
theorem re_logDeriv_Gammaℝ_half (t : ℝ) :
    (logDeriv Complex.Gammaℝ (1/2 + t * I)).re = Real.pi * mu t := by
  rw [logDeriv_Gammaℝ (by simp)]
  have : ((1:ℂ)/2 + t * I) / 2 = 1 / 4 + Complex.I * t / 2 := by ring
  rw [this, mu]
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
    Complex.one_re]
  have hπ := Real.pi_ne_zero
  field_simp
  simp
  ring

/-- (M4) the Γ-side identity: for 0 < T₁ and any T₂,
(1/π)·Im(halfContour (logDeriv Γℝ) T₁ T₂) = ∫_{T₁}^{T₂} μ. -/
theorem gamma_side {T₁ T₂ : ℝ} (_h0 : 0 < T₁) (_h0' : 0 < T₂) :
    (1 / Real.pi) * (halfContour (logDeriv Complex.Gammaℝ) T₁ T₂).im = ∫ t in T₁..T₂, mu t := by
  set F := logDeriv Complex.Gammaℝ with hF
  -- Cauchy–Goursat on the rectangle [1/2, 2] × [T₁, T₂]
  have hrect : (Set.uIcc (1/2:ℝ) 2 ×ℂ Set.uIcc T₁ T₂) ⊆ rightHalfPlane := by
    rintro s ⟨hre, -⟩
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hre
    show 0 < s.re
    have := hre.1
    linarith [this]
  have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (1/2 + T₁ * I) (2 + T₂ * I)
    (logDeriv_Gammaℝ_differentiableOn.mono (by simpa using hrect))
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, one_im, mul_im, zero_add, div_ofNat_re, div_ofNat_im, zero_div,
    re_ofNat, im_ofNat] at hCG
  have hhc : halfContour F T₁ T₂ = I * ∫ y : ℝ in T₁..T₂, F (1/2 + y * I) := by
    unfold halfContour
    have hthis := hCG
    simp only [smul_eq_mul] at hthis
    have hc : ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) := by norm_num
    simp only [hc] at hthis
    -- bottom - top + I*right - I*left = 0
    linear_combination hthis
  rw [hhc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  -- Re ∫ = ∫ Re
  have hcont : Continuous fun y : ℝ => F (1/2 + y * I) := by
    have hd := logDeriv_Gammaℝ_differentiableOn
    have : Continuous fun y : ℝ => ((1:ℂ)/2 + y * I) := by fun_prop
    refine (hd.continuousOn.comp_continuous this fun y => ?_)
    show 0 < ((1:ℂ)/2 + y * I).re
    simp
  rw [show ((∫ y : ℝ in T₁..T₂, F (1/2 + y * I)).re) = ∫ y : ℝ in T₁..T₂, (F (1/2 + y * I)).re from
    (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm]
  simp_rw [hF, re_logDeriv_Gammaℝ_half]
  rw [intervalIntegral.integral_const_mul]
  field_simp

/-! ### helpers for the assembly -/

/-- μ is continuous (given H-Γ's smoothness field). -/
theorem mu_continuous (hΓ : Zeta23.GammaFacts) : Continuous mu :=
  hΓ.smooth.continuous

/-- |μ(τ)| ≪ log(τ+3) for τ ≥ 1, from H-Γ's Stirling field. -/
theorem mu_le_log (hΓ : Zeta23.GammaFacts) : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 ≤ τ →
    |mu τ| ≤ C * Real.log (τ + 3) := by
  obtain ⟨C₀, hC₀⟩ := hΓ.stirling
  have hlog2π : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  refine ⟨1 + |C₀| + Real.log (2 * Real.pi),
    by linarith [abs_nonneg C₀], fun τ hτ => ?_⟩
  have hτ0 : (0:ℝ) < τ := by linarith
  have h1 := hC₀ τ (by rw [abs_of_pos hτ0]; exact hτ)
  rw [abs_of_pos hτ0] at h1
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  have hlog3 : 1 ≤ Real.log (τ + 3) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ
  have hlogτ : Real.log τ ≤ Real.log (τ + 3) := Real.log_le_log hτ0 (by linarith)
  have hdiv : Real.log (τ / (2 * Real.pi)) = Real.log τ - Real.log (2 * Real.pi) :=
    Real.log_div (by linarith) (by positivity)
  rw [hdiv] at hl hr
  have hC₀τ : |C₀ / τ ^ 2| ≤ |C₀| := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < τ ^ 2)]
    apply div_le_self (abs_nonneg _) (by nlinarith)
  obtain ⟨hCl, hCr⟩ := abs_le.mp hC₀τ
  have h2π : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have h2π0 : 0 < 1 / (2 * Real.pi) := by positivity
  rw [abs_le]
  constructor
  · -- lower bound: mu τ ≥ (1/2π)(log τ − log 2π) − C₀/τ² ≥ −(…)·log(τ+3)
    have e1 : -(Real.log (2 * Real.pi)) ≤ 1 / (2 * Real.pi) * (Real.log τ - Real.log (2 * Real.pi)) := by
      nlinarith
    nlinarith
  · have e2 : 1 / (2 * Real.pi) * (Real.log τ - Real.log (2 * Real.pi)) ≤ Real.log (τ + 3) := by
      nlinarith
    nlinarith

end Zeta23.RvM

end ZetaCertificateFile36

/- Source module Zeta23.RvM.ZetaGrowth. -/
section ZetaCertificateFile37

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/ZetaGrowth.lean — growth of ζ in vertical strips (consumed by the Landau/Jensen
local zero count and the Backlund S(T) bound).

CONTENT:
* `norm_riemannZeta_le_of_re_pos` — the explicit half-plane bound
      ‖ζ(s)‖ ≤ 1/2 + 1/‖1 − s‖ + ‖s‖ / Re s        (0 < Re s, s ≠ 1),
  from the N = 1 case of the summation-by-parts representation
      ζ(s) = Σ_{n≤N} n^{-s} − N^{1−s}/(1−s) − N^{−s}/2 + s ∫_N^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx
  [Tit86, (2.1.4) / §2.1], which is `riemannZeta0` / `Zeta0EqZeta` in the PrimeNumberTheoremAnd
  port Zeta23/FromPNTPlus/ZetaBounds.lean (Apache-2.0, see README § Provenance).
* `riemannZeta_linear_growth` — for every δ > 0:  ‖ζ(σ+it)‖ ≤ (5/2 + δ⁻¹)·|t|  (σ ≥ δ, |t| ≥ 1)
  [Tit86, §5.1: ζ(s) = O(|t|) uniformly in σ ≥ δ], and the ∃-constant corollaries
  (`zeta_growth`, `zeta_growth_quarter`).
* `norm_riemannZeta_sub_one_le` — ‖ζ(s) − 1‖ ≤ π²/6 − 1 for Re s ≥ 2, hence the two-sided bounds
  0 < 2 − π²/6 ≤ ‖ζ(s)‖ ≤ π²/6 there (the Jensen/Landau disc centre 2 + it needs ζ ≠ 0 and a
  lower bound at the centre) [Tit86, §9.2 uses |ζ(2+iT)| ≥ … > 0].
* `analyticOnNhd_riemannZeta` — ζ is analytic on any set avoiding 1 (Mathlib's
  differentiableAt_riemannZeta, repackaged for the Jensen hypotheses).

NOT here: anything for Re s ≤ 0 (that needs the functional equation + Γ-ratio growth, i.e.
Stirling); no consumer in this repository needs it (σ ≥ 1/4 suffices).
-/




open Complex Set MeasureTheory Real


namespace Zeta23
namespace RvM

/-! ## Analyticity away from the pole -/

/-- ζ is analytic on a neighbourhood of every set not containing 1. -/
theorem analyticOnNhd_riemannZeta {S : Set ℂ} (hS : (1 : ℂ) ∉ S) :
    AnalyticOnNhd ℂ riemannZeta S := by
  have h : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  exact h.mono (Set.subset_compl_singleton_iff.mpr hS)

/-! ## Bounds on Re s ≥ 2 (the Jensen disc centre)  -/

/-- For Re s ≥ 2: ‖ζ(s) − 1‖ ≤ Σ_{n≥2} n^{−2} = π²/6 − 1. -/
theorem norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have hs1 : 1 < s.re := by linarith
  -- the shifted Dirichlet series  f n := 1/(n+1)^s,  ζ s = ∑' f n
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring
  -- termwise comparison with 1/(n+2)^2
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]
      congr 2
      push_cast
      ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    have hbase : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hpos
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hbase hs
    rw [Real.rpow_two] at hpow
    have h2pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
    calc 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 :=
          one_div_le_one_div_of_le h2pos hpow
      _ = 1 / ((n : ℝ) + 2) ^ 2 := by push_cast; ring
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  rw [hsplit]
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum'.norm.tsum_le_tsum hle htwo.summable
    _ = Real.pi ^ 2 / 6 - 1 := htwo.tsum_eq

/-- π²/6 − 1 < 1 (π < 3.15 ⇒ π² < 9.93 < 12). -/
lemma pi_sq_div_six_sub_one_lt_one : Real.pi ^ 2 / 6 - 1 < 1 := by
  have := Real.pi_lt_d2  -- π < 3.15
  nlinarith [Real.pi_pos]


end RvM
end Zeta23

end ZetaCertificateFile37

/- Source module Zeta23.RvM.Backlund. -/
section ZetaCertificateFile38

set_option maxHeartbeats 3200000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/Backlund.lean — Backlund's bound for the horizontal variation of arg ζ, and the trivial
vertical side σ = 2. Consumed by Zeta23/RvM/Statement.lean, which proves
  N(T₁,T₂) = ∫_{T₁}^{T₂} μ + (1/π)·Im ∫_L ζ'/ζ ds,  L = ½+iT₁ → 2+iT₁ → 2+iT₂ → ½+iT₂
for non-ordinate heights and assembles RvM.main from GammaFacts.int_mu + the two bounds below.

* `backlund_horizontal` [Tit86 §9.4, Backlund 1918]: for T large and not the ordinate of a zero,
    |Im ∫_{1/2}^{2} ζ'/ζ(σ+iT) dσ| ≤ C log T.
  Route: g(z) := (ζ(z+iT) + conj ζ(z̄+iT))/2 is analytic near the disc |z−2| ≤ 1.9 and equals
  Re ζ(σ+iT) for real σ; g(2) = Re ζ(2+iT) ≥ 2 − π²/6 > 0; ZerosBound (PNT+ port, unit disc,
  r = 0.8, R = 0.9 after scaling by 1.9) + Zeta23.RvM.zeta_growth (δ = 0.2) give
  #{σ ∈ [½,2] : Re ζ(σ+iT) = 0} ≤ C log T; on each of the ≤ m+1 subintervals where Re ζ(σ+iT)
  has constant sign, Complex.log ∘ (±ζ(·+iT)) is a primitive of ζ'/ζ with |Im| ≤ π.
* `vertical_two`: |Im (I·∫_{T₁}^{T₂} ζ'/ζ(2+it) dt)| ≤ π — log ζ is a primitive on σ ≥ 2
  (‖ζ − 1‖ ≤ π²/6 − 1 < 1 there, Zeta23.RvM.norm_riemannZeta_sub_one_le), and
  |arg ζ(2+it)| ≤ π/2 since Re ζ(2+it) > 0.
-/






open Complex Set MeasureTheory Real intervalIntegral

namespace Zeta23.RvM

section Variation

variable {T : ℝ}

lemma ofReal_add_mul_I_ne_one (hT : T ≠ 0) (σ : ℝ) : (σ : ℂ) + T * I ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hT this

/-- `σ ↦ ζ(σ+iT)` has derivative `ζ'(σ+iT)` in the real variable `σ`. -/
lemma hasDerivAt_riemannZeta_horizontal (hT : T ≠ 0) (σ : ℝ) :
    HasDerivAt (fun σ : ℝ => riemannZeta (σ + T * I)) (deriv riemannZeta (σ + T * I)) σ := by
  have hζ : HasDerivAt riemannZeta (deriv riemannZeta (σ + T * I)) (σ + T * I) :=
    (differentiableAt_riemannZeta (ofReal_add_mul_I_ne_one hT σ)).hasDerivAt
  have hγ : HasDerivAt (fun σ : ℝ => (σ : ℂ) + T * I) 1 σ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 σ := Complex.ofRealCLM.hasDerivAt
    simpa using h1.add_const ((T : ℂ) * I)
  exact (hζ.comp σ hγ).congr_deriv (mul_one _)

lemma continuous_riemannZeta_horizontal (hT : T ≠ 0) :
    Continuous (fun σ : ℝ => riemannZeta (σ + T * I)) :=
  continuous_iff_continuousAt.mpr fun σ => (hasDerivAt_riemannZeta_horizontal hT σ).continuousAt

lemma continuous_deriv_riemannZeta_horizontal (hT : T ≠ 0) :
    Continuous (fun σ : ℝ => deriv riemannZeta (σ + T * I)) := by
  have hγ : Continuous (fun σ : ℝ => (σ : ℂ) + T * I) := by fun_prop
  have hA : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := analyticOnNhd_riemannZeta (by simp)
  exact hA.deriv.continuousOn.comp_continuous hγ (fun σ => ofReal_add_mul_I_ne_one hT σ)

/-- `σ ↦ ζ'/ζ(σ+iT)` is continuous on `[1/2,2]` when ζ has no zero on that segment. -/
lemma continuousOn_logDeriv_horizontal (hT : T ≠ 0)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, riemannZeta (σ + T * I) ≠ 0) :
    ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (σ + T * I)) (Set.Icc (1/2 : ℝ) 2) := by
  have h : ContinuousOn (fun σ : ℝ => deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I))
      (Set.Icc (1/2 : ℝ) 2) :=
    (continuous_deriv_riemannZeta_horizontal hT).continuousOn.div
      (continuous_riemannZeta_horizontal hT).continuousOn hnz
  exact h.congr (fun σ _ => by rw [logDeriv_apply])

lemma intervalIntegrable_logDeriv_horizontal (hT : T ≠ 0)
    (hnz : ∀ σ ∈ Set.Icc (1/2 : ℝ) 2, riemannZeta (σ + T * I) ≠ 0)
    {u v : ℝ} (hu : u ∈ Set.Icc (1/2 : ℝ) 2) (hv : v ∈ Set.Icc (1/2 : ℝ) 2) :
    IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta (σ + T * I)) volume u v :=
  ((continuousOn_logDeriv_horizontal hT hnz).mono
    (Set.uIcc_subset_Icc hu hv)).intervalIntegrable


end Variation

/-! ## The vertical side σ = 2 -/

/-- `Re ζ(2+it) > 0` (indeed `≥ 2 − π²/6`), from `‖ζ(s) − 1‖ ≤ π²/6 − 1 < 1` on `Re s ≥ 2`. -/
lemma re_riemannZeta_two_pos (t : ℝ) : 0 < (riemannZeta (2 + t * I)).re := by
  have h := norm_riemannZeta_sub_one_le (s := 2 + t * I) (by simp)
  have h2 : |(riemannZeta (2 + t * I) - 1).re| ≤ ‖riemannZeta (2 + t * I) - 1‖ :=
    Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.one_re] at h2
  have h3 := (abs_le.mp (h2.trans h)).1
  linarith [pi_sq_div_six_sub_one_lt_one]

lemma two_add_mul_I_ne_one (t : ℝ) : (2 : ℂ) + t * I ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- `t ↦ log ζ(2+it)` is a primitive of `t ↦ ζ'/ζ(2+it)·i`. -/
lemma hasDerivAt_log_riemannZeta_two (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.log (riemannZeta (2 + t * I)))
      (logDeriv riemannZeta (2 + t * I) * I) t := by
  have hs := two_add_mul_I_ne_one t
  have hζ : HasDerivAt riemannZeta (deriv riemannZeta (2 + t * I)) (2 + t * I) :=
    (differentiableAt_riemannZeta hs).hasDerivAt
  have hγ : HasDerivAt (fun t : ℝ => (2 : ℂ) + t * I) I t := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const I).const_add (2 : ℂ)
  have hcomp : HasDerivAt (fun t : ℝ => riemannZeta (2 + t * I)) (deriv riemannZeta (2 + t * I) * I) t :=
    hζ.comp t hγ
  have hlog : HasDerivAt Complex.log (riemannZeta (2 + t * I))⁻¹ (riemannZeta (2 + t * I)) :=
    Complex.hasDerivAt_log (Or.inl (re_riemannZeta_two_pos t))
  have h := hlog.comp t hcomp
  have e : (riemannZeta (2 + t * I))⁻¹ * (deriv riemannZeta (2 + t * I) * I)
      = logDeriv riemannZeta (2 + t * I) * I := by
    rw [logDeriv_apply]; ring
  rw [e] at h
  exact h

/-- Continuity of `t ↦ ζ'/ζ(2+it)·i`. -/
lemma continuous_logDeriv_riemannZeta_two :
    Continuous (fun t : ℝ => logDeriv riemannZeta (2 + t * I) * I) := by
  have hγ : Continuous (fun t : ℝ => (2 : ℂ) + t * I) := by fun_prop
  have hA : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := analyticOnNhd_riemannZeta (by simp)
  have hd : Continuous (fun t : ℝ => deriv riemannZeta (2 + t * I)) :=
    hA.deriv.continuousOn.comp_continuous hγ (fun t => two_add_mul_I_ne_one t)
  have hz : Continuous (fun t : ℝ => riemannZeta (2 + t * I)) :=
    hA.continuousOn.comp_continuous hγ (fun t => two_add_mul_I_ne_one t)
  have hne : ∀ t : ℝ, riemannZeta (2 + t * I) ≠ 0 := fun t h => by
    have := re_riemannZeta_two_pos t; rw [h] at this; simp at this
  simp only [logDeriv_apply]
  exact ((hd.div hz hne).mul continuous_const)


end Zeta23.RvM

end ZetaCertificateFile38

/- Source module Zeta23.RvM.CountByIntegral. -/
section ZetaCertificateFile39

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/CountByIntegral.lean — the zero count as a contour integral, specialised to Λ.
Used by Zeta23/RvM/Statement.lean and MainTerm.lean (the symmetry fold and the Γ-side).

MAIN RESULT `rectangleIntegral'_logDeriv_completedZeta_eq_Ncount`: for 0 < T₁ ≤ T₂, neither the
ordinate of a nontrivial zero,
    (1/2πi) ∮_{∂([−1,2]×[T₁,T₂])} Λ'/Λ(s) ds = N(T₁,T₂)        (Λ = completedRiemannZeta),
where N = Zeta23.Ncount counts nontrivial zeros of Mathlib's riemannZeta with T₁ < γ ≤ T₂ with
multiplicity zeroMult = analyticOrderAt ζ. Ingredients (all proved here from Mathlib):
 • Λ is analytic off {0,1}; Λ = Gammaℝ·ζ with Gammaℝ ≠ 0 on Re s > 0, so on the strip the zeros
   and their analytic orders agree with ζ's; Λ ≠ 0 for Re s ≥ 1 (Mathlib's non-vanishing of ζ)
   and, by Λ(1−s) = Λ(s), for Re s ≤ 0; hence {Λ = 0} = nontrivial zeros of ζ exactly.
 • Zeta23.Analytic.rectangleIntegral'_mul_logDeriv (weighted argument principle, g ≡ 1).
-/



open Complex Set Topology Filter Real


namespace Zeta23
namespace RvM

/-! ## Λ = completedRiemannZeta: analyticity, relation to ζ, zeros -/

lemma analyticAt_completedRiemannZeta {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    AnalyticAt ℂ completedRiemannZeta s := by
  have hopen : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  have hdiff : DifferentiableOn ℂ completedRiemannZeta (({0, 1} : Set ℂ)ᶜ) := by
    intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds (by simp [h0, h1]))

lemma completedRiemannZeta_eq_Gammaℝ_mul {s : ℂ} (hs : s ≠ 0) (hG : Gammaℝ s ≠ 0) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs]
  field_simp

lemma completedRiemannZeta_eq_zero_iff_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hG := Gammaℝ_ne_zero_of_re_pos hs
  rw [completedRiemannZeta_eq_Gammaℝ_mul h0 hG, mul_eq_zero]
  simp [hG]

lemma completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  rw [Ne, completedRiemannZeta_eq_zero_iff_of_re_pos (by linarith)]
  exact riemannZeta_ne_zero_of_one_le_re hs

lemma completedRiemannZeta_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    completedRiemannZeta s ≠ 0 := by
  rw [← completedRiemannZeta_one_sub]
  exact completedRiemannZeta_ne_zero_of_one_le_re (by simp; linarith)

/-- The zeros of Λ are exactly the nontrivial zeros of ζ (everywhere: at the poles 0, 1 Mathlib's
junk values are nonzero too, since ζ(1) ≠ 0 in Mathlib and Λ(0) = Λ(1)). -/
lemma completedRiemannZeta_eq_zero_iff {s : ℂ} :
    completedRiemannZeta s = 0 ↔ IsNontrivialZero s := by
  constructor
  · intro h
    have h1 : 0 < s.re := by
      by_contra hle
      exact completedRiemannZeta_ne_zero_of_re_nonpos (not_lt.mp hle) h
    have h2 : s.re < 1 := by
      by_contra hle
      exact completedRiemannZeta_ne_zero_of_one_le_re (not_lt.mp hle) h
    exact ⟨(completedRiemannZeta_eq_zero_iff_of_re_pos h1).mp h, h1, h2⟩
  · rintro ⟨hz, h1, _⟩
    exact (completedRiemannZeta_eq_zero_iff_of_re_pos h1).mpr hz

/-- On the open right half-plane (away from 1) the analytic order of Λ equals zeroMult = the
analytic order of ζ. -/
lemma analyticOrderNatAt_completedRiemannZeta {ρ : ℂ} (h : 0 < ρ.re) (h1 : ρ ≠ 1) :
    analyticOrderNatAt completedRiemannZeta ρ = zeroMult ρ := by
  have h0 : ρ ≠ 0 := fun h' => by simp [h'] at h
  have hev : riemannZeta =ᶠ[𝓝 ρ] (completedRiemannZeta * fun s => (Gammaℝ s)⁻¹) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds h0] with s hs
    rw [Pi.mul_apply, riemannZeta_def_of_ne_zero hs, div_eq_mul_inv]
  have hΛ := analyticAt_completedRiemannZeta h0 h1
  have hGinv : AnalyticAt ℂ (fun s => (Gammaℝ s)⁻¹) ρ := differentiable_Gammaℝ_inv.analyticAt ρ
  have hG0 : analyticOrderAt (fun s => (Gammaℝ s)⁻¹) ρ = 0 :=
    hGinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h))
  unfold zeroMult analyticOrderNatAt
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hΛ hGinv, hG0, add_zero]

/-! ## The count -/

/-- **N(T₁,T₂) as a contour integral.** For 0 < T₁ ≤ T₂ with no nontrivial zero of ordinate T₁ or
T₂:  (1/2πi)∮_{∂([−1,2]×[T₁,T₂])} Λ'/Λ = Ncount T₁ T₂. -/
theorem rectangleIntegral'_logDeriv_completedZeta_eq_Ncount {T₁ T₂ : ℝ} (hT₁ : 0 < T₁)
    (hT : T₁ ≤ T₂) (hgood₁ : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T₁)
    (hgood₂ : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T₂) :
    RectangleIntegral' (logDeriv completedRiemannZeta) (-1 + T₁ * I) (2 + T₂ * I)
      = (Ncount T₁ T₂ : ℂ) := by
  classical
  set z : ℂ := -1 + T₁ * I with hzdef
  set w : ℂ := 2 + T₂ * I with hwdef
  have hzre : z.re = -1 := by simp [z]
  have hzim : z.im = T₁ := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = T₂ := by simp [w]
  have hre : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have him : z.im ≤ w.im := by rw [hzim, hwim]; exact hT
  have hmem : ∀ s : ℂ, s ∈ Rectangle z w ↔
      (-1 ≤ s.re ∧ s.re ≤ 2) ∧ (T₁ ≤ s.im ∧ s.im ≤ T₂) := by
    intro s
    simp only [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (show (-1 : ℝ) ≤ 2 by norm_num), uIcc_of_le hT, mem_Icc]
  have hf : AnalyticOnNhd ℂ completedRiemannZeta (Rectangle z w) := by
    intro s hs
    have hi : 0 < s.im := by linarith [((hmem s).mp hs).2.1]
    exact analyticAt_completedRiemannZeta (fun h => by simp [h] at hi) (fun h => by simp [h] at hi)
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) (Rectangle z w) := fun _ _ => analyticAt_const
  have hfin := zetaSeam.finite_window T₁ T₂
  have hZ : ∀ s ∈ Rectangle z w, completedRiemannZeta s = 0 ↔ s ∈ hfin.toFinset := by
    intro s hs
    rw [Set.Finite.mem_toFinset]
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp hs
    rw [completedRiemannZeta_eq_zero_iff]
    constructor
    · intro hnz
      exact ⟨hnz, lt_of_le_of_ne hi1 (fun h' => hgood₁ s hnz h'.symm), hi2⟩
    · rintro ⟨hnz, _⟩
      exact hnz
  have hZsub : ((hfin.toFinset : Finset ℂ) : Set ℂ) ⊆ Rectangle z w := by
    intro s hs
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hs
    obtain ⟨⟨_, h1, h2⟩, hi1, hi2⟩ := hs
    exact (hmem s).mpr ⟨⟨by linarith, by linarith⟩, hi1.le, hi2⟩
  have hborder : ∀ s ∈ RectangleBorder z w, completedRiemannZeta s ≠ 0 := by
    intro s hs h0
    obtain ⟨⟨hr1, hr2⟩, ⟨hi1, hi2⟩⟩ := (hmem s).mp (rectangleBorder_subset_rectangle z w hs)
    have hnz := completedRiemannZeta_eq_zero_iff.mp h0
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, hzre, hzim, hwre,
      hwim] at hs
    rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩
    · exact hgood₁ s hnz h'
    · linarith [hnz.2.1]
    · exact hgood₂ s hnz h'
    · linarith [hnz.2.2]
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv hre him hf hg hborder
    hfin.toFinset hZ hZsub
  simp only [one_mul, mul_one] at key
  rw [show (fun s => logDeriv completedRiemannZeta s) = logDeriv completedRiemannZeta from rfl]
    at key
  rw [key]
  unfold Ncount
  have hset : zerosIn T₁ T₂ = {ρ | IsNontrivialZero ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂} := by
    ext ρ; simp [zerosIn]
  rw [hset, finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [Set.Finite.mem_toFinset] at hρ
  obtain ⟨⟨_, h1, h2⟩, _⟩ := hρ
  rw [analyticOrderNatAt_completedRiemannZeta h1 (fun h' => by simp [h'] at h2)]

end RvM
end Zeta23

end ZetaCertificateFile39

/- Source module Zeta23.FromPNTPlus.ZetaConj. -/
section ZetaCertificateFile40

/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/ZetaConj.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: removed the Architect blueprint tooling (import Architect,
blueprint_comment blocks, @[blueprint ...] attributes).
Re-ported from the
v4.29.0 port (commit 10e1218932db7e2432aa5881d750acb819e91f19) when the project
moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/




open scoped Complex ComplexConjugate

theorem deriv_conj_conj' (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z ↦ conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp

theorem deriv_riemannZeta_conj (s : ℂ) :
    deriv riemannZeta (conj s) = conj (deriv riemannZeta s) := by
  simp [← deriv_conj_conj']

theorem logDerivZeta_conj (s : ℂ) :
    (deriv riemannZeta / riemannZeta) (conj s) = conj ((deriv riemannZeta / riemannZeta) s) := by
  simp [deriv_riemannZeta_conj, riemannZeta_conj]

theorem logDerivZeta_conj' (s : ℂ) :
    (logDeriv riemannZeta) (conj s) = conj (logDeriv riemannZeta s) := logDerivZeta_conj s

set_option backward.isDefEq.respectTransparency false in
theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ (x : ℝ) in a..b, conj (f x) = conj (∫ (x : ℝ) in a..b, f x) := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_conj, ← RCLike.conj_smul,
    ← intervalIntegral.intervalIntegral_eq_integral_uIoc]

end ZetaCertificateFile40

/- Source module Zeta23.RvM.Fold. -/
section ZetaCertificateFile41

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/Fold.lean — the symmetry fold of the argument-principle rectangle onto its right half
(used for MainTerm.lean's N_eq_halfContour_completedZeta).

With F := Λ'/Λ (Λ = completedRiemannZeta), A_T := ∫_{1/2}^{2} F(σ+iT)dσ, B := ∫_{T₁}^{T₂} F(2+it)dt:
the functional equation Λ(1−w) = Λ(w) and the reflection Λ(w̄) = conj Λ(w) give F(1−s̄) = −conj F(s)
on the right half-path, hence ∫_{−1}^{1/2}F(σ+iT)dσ = −conj A_T, ∫_{T₁}^{T₂}F(−1+it)dt = −conj B, and
    ∮_{∂([−1,2]×[T₁,T₂])} F = (A_{T₁} − conj A_{T₁}) − (A_{T₂} − conj A_{T₂}) + I(B + conj B)
                           = 2i·Im(A_{T₁} + B·i − A_{T₂}) = 2i·Im(halfContour F T₁ T₂).
Combined with Zeta23.RvM.rectangleIntegral'_logDeriv_completedZeta_eq_Ncount (CountByIntegral.lean):
    N(T₁,T₂) = (1/π)·Im(halfContour (logDeriv Λ) T₁ T₂)   for good heights 1 ≤ T₁ < T₂.
The conj-symmetry lemmas for Gammaℝ and Λ'/Λ (section ConjSymmetry) live here rather than in
MainTerm.lean so that both files can use them.
-/





open Complex MeasureTheory Set intervalIntegral


namespace Zeta23.RvM

section ConjSymmetry

/-- (x : ℂ)^(conj w) = conj ((x : ℂ)^w) for real x > 0. -/
lemma cpow_ofReal_conj {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((x : ℂ) ^ w) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

/-- Γℝ(s̄) = conj Γℝ(s). -/
lemma Gammaℝ_conj (s : ℂ) : Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  have h1 : -(starRingEnd ℂ s) / 2 = starRingEnd ℂ (-s / 2) := by
    simp [map_div₀, map_neg, map_ofNat]
  have h2 : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by
    simp [map_div₀, map_ofNat]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, h1, h2, cpow_ofReal_conj Real.pi_pos,
    Complex.Gamma_conj, map_mul]

lemma deriv_Gammaℝ_conj (s : ℂ) :
    deriv Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (deriv Complex.Gammaℝ s) := by
  have h : ∀ z : ℂ, starRingEnd ℂ (Complex.Gammaℝ (starRingEnd ℂ z)) = Complex.Gammaℝ z := by
    intro z
    rw [Gammaℝ_conj, Complex.conj_conj]
  simp [← deriv_conj_conj' Complex.Gammaℝ, h]

lemma logDeriv_Gammaℝ_conj (s : ℂ) :
    logDeriv Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv Complex.Gammaℝ s) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_Gammaℝ_conj, Gammaℝ_conj, ← map_div₀]

/-- Conjugation symmetry of Λ'/Λ at points with Re > 0 where ζ ≠ 0. -/
lemma logDeriv_completedZeta_conj {s : ℂ} (hre : 0 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hζs : riemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta (starRingEnd ℂ s)
      = starRingEnd ℂ (logDeriv completedRiemannZeta s) := by
  have hcre : 0 < (starRingEnd ℂ s).re := by rwa [Complex.conj_re]
  have hc0 : starRingEnd ℂ s ≠ 0 := (map_ne_zero _).mpr hs0
  have hc1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by rw [← Complex.conj_conj s, h, map_one])
  have hζc : riemannZeta (starRingEnd ℂ s) ≠ 0 := by
    rw [_root_.riemannZeta_conj]
    exact (map_ne_zero _).mpr hζs
  rw [Zeta23.WeilEF.logDeriv_completedZeta _ hc1 hζc hcre,
    Zeta23.WeilEF.logDeriv_completedZeta _ hs1 hζs hre, map_add, logDeriv_Gammaℝ_conj,
    logDerivZeta_conj']

/-- The fold symmetry: Λ'/Λ(1 − s̄) = −conj(Λ'/Λ(s)) (Re s > 0, s ≠ 1, ζ(s) ≠ 0). -/
lemma logDeriv_completedZeta_one_sub_conj {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1)
    (hζs : riemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta (1 - starRingEnd ℂ s)
      = -starRingEnd ℂ (logDeriv completedRiemannZeta s) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hre
  have hc0 : starRingEnd ℂ s ≠ 0 := (map_ne_zero _).mpr hs0
  have hc1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by rw [← Complex.conj_conj s, h, map_one])
  rw [Zeta23.WeilEF.logDeriv_completedZeta_one_sub _ hc0 hc1,
    logDeriv_completedZeta_conj hre hs0 hs1 hζs]

end ConjSymmetry

/-- Facts at a point of the closed right half-strip at a good height ≥ 1. -/
lemma path_point_facts {s : ℂ} (hre : 0 < s.re) (him : 1 ≤ s.im)
    (hgood : GoodHeight s.im) : s ≠ 1 ∧ riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by
    intro hh; rw [hh] at him; simp at him; linarith
  refine ⟨hs1, fun hz => ?_⟩
  rcases lt_or_ge s.re 1 with hlt | hge
  · exact hgood s ⟨hz, hre, hlt⟩ rfl
  · exact riemannZeta_ne_zero_of_one_le_re hge hz

/-- Λ'/Λ is continuous at every point of height T whenever T ≥ 1 is a good height. -/
lemma continuousAt_logDeriv_completedZeta {s : ℂ} (him : 1 ≤ s.im) (hgood : GoodHeight s.im) :
    ContinuousAt (logDeriv completedRiemannZeta) s := by
  have hs0 : s ≠ 0 := by intro hh; rw [hh] at him; simp at him; linarith
  have hs1 : s ≠ 1 := by intro hh; rw [hh] at him; simp at him; linarith
  have hΛ := analyticAt_completedRiemannZeta hs0 hs1
  have hne : completedRiemannZeta s ≠ 0 := fun h =>
    hgood s (completedRiemannZeta_eq_zero_iff.mp h) rfl
  exact hΛ.deriv.continuousAt.div hΛ.continuousAt hne

/-- Horizontal fold at a good height T ≥ 1:  ∫_{−1}^{2} F(σ+iT)dσ = 2i·Im ∫_{1/2}^{2} F(σ+iT)dσ. -/
lemma horizontal_fold {T : ℝ} (hT : 1 ≤ T) (hgood : GoodHeight T) :
    ∫ σ in (-1 : ℝ)..2, logDeriv completedRiemannZeta (σ + T * I)
      = 2 * I * ((∫ σ in (1 / 2 : ℝ)..2, logDeriv completedRiemannZeta (σ + T * I)).im : ℂ) := by
  set F := logDeriv completedRiemannZeta with hF
  have hcont : Continuous fun σ : ℝ => F (σ + T * I) := by
    refine continuous_iff_continuousAt.mpr fun σ => ?_
    have h := continuousAt_logDeriv_completedZeta (s := σ + T * I) (by simpa using hT)
      (by simpa using hgood)
    exact ContinuousAt.comp (f := fun σ : ℝ => (σ : ℂ) + T * I) h (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 2)
  rw [← hsplit]
  set A := ∫ σ in (1 / 2 : ℝ)..2, F (σ + T * I) with hA
  -- the left piece is −conj A
  have hleft : ∫ σ in (-1 : ℝ)..(1 / 2), F (σ + T * I) = -starRingEnd ℂ A := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => F (x + T * I))
      (a := (1 / 2 : ℝ)) (b := 2) (1 : ℝ)
    norm_num at hsub
    -- hsub : ∫ x in 1/2..2, F (↑(1 - x) + T I) = ∫ x in -1..1/2, F (x + T I)   (up to cast shape)
    rw [← hsub, hA, ← intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    obtain ⟨hs1, hζ⟩ := path_point_facts (s := x + T * I) (by simpa using hxpos)
      (by simpa using hT) (by simpa using hgood)
    have key := logDeriv_completedZeta_one_sub_conj (s := x + T * I) (by simpa using hxpos) hs1 hζ
    have e : (1 : ℂ) - starRingEnd ℂ (x + T * I) = 1 - (x : ℂ) + T * I := by
      simp [Complex.ext_iff]
    simp only [hF] at key ⊢
    rw [← e, key]
  rw [hleft, neg_add_eq_sub, Complex.sub_conj]
  push_cast
  ring

/-- Vertical fold:  ∫_{T₁}^{T₂} F(−1+it)dt = −conj ∫_{T₁}^{T₂} F(2+it)dt  (1 ≤ T₁ ≤ T₂). -/
lemma vertical_fold {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ ≤ T₂) :
    ∫ t in T₁..T₂, logDeriv completedRiemannZeta (-1 + t * I)
      = -starRingEnd ℂ (∫ t in T₁..T₂, logDeriv completedRiemannZeta (2 + t * I)) := by
  rw [← intervalIntegral_conj, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le h12] at ht
  have ht1 : 1 ≤ t := le_trans h1 ht.1
  have hs1 : (2 : ℂ) + t * I ≠ 1 := by
    intro hh; have := congrArg Complex.re hh; simp at this
  have hζ : riemannZeta (2 + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
  have key := logDeriv_completedZeta_one_sub_conj (s := 2 + t * I) (by simp) hs1 hζ
  have e : (1 : ℂ) - starRingEnd ℂ (2 + t * I) = -1 + t * I := by
    simp [Complex.ext_iff]; norm_num
  show logDeriv completedRiemannZeta (-1 + t * I)
    = -starRingEnd ℂ (logDeriv completedRiemannZeta (2 + t * I))
  rw [← e, key]

/-- **The fold.** For good heights 1 ≤ T₁ < T₂:
∮_{∂([−1,2]×[T₁,T₂])} Λ'/Λ = 2i · Im(halfContour (Λ'/Λ) T₁ T₂). -/
theorem rectangleIntegral_logDeriv_completedZeta_eq_halfContour {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁)
    (h12 : T₁ < T₂) (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    RectangleIntegral (logDeriv completedRiemannZeta) (-1 + T₁ * I) (2 + T₂ * I)
      = 2 * I * ((halfContour (logDeriv completedRiemannZeta) T₁ T₂).im : ℂ) := by
  have hre1 : (-1 + T₁ * I).re = -1 := by simp
  have him1 : (-1 + T₁ * I).im = T₁ := by simp
  have hre2 : (2 + T₂ * I : ℂ).re = 2 := by simp
  have him2 : (2 + T₂ * I : ℂ).im = T₂ := by simp
  simp only [RectangleIntegral, HIntegral, VIntegral, hre1, him1, hre2, him2, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [horizontal_fold h1 hg1, horizontal_fold (by linarith) hg2, vertical_fold h1 h12.le]
  simp only [halfContour, Complex.add_im, Complex.sub_im, Complex.mul_I_im]
  generalize (∫ σ in (1 / 2 : ℝ)..2, logDeriv completedRiemannZeta (σ + T₁ * I)) = A₁
  generalize (∫ σ in (1 / 2 : ℝ)..2, logDeriv completedRiemannZeta (σ + T₂ * I)) = A₂
  generalize (∫ t in T₁..T₂, logDeriv completedRiemannZeta (2 + t * I)) = B
  have e1 : 2 * I * (A₁.im : ℂ) - 2 * I * (A₂.im : ℂ) + I * B - I * -starRingEnd ℂ B
      = 2 * I * (A₁.im : ℂ) - 2 * I * (A₂.im : ℂ) + I * (B + starRingEnd ℂ B) := by ring
  rw [e1, Complex.add_conj]
  push_cast
  ring

/-- **N(T₁,T₂) = (1/π)·Im ∫_L Λ'/Λ** for good heights 1 ≤ T₁ < T₂ (this is MainTerm.lean's
N_eq_halfContour_completedZeta). -/
theorem Ncount_eq_im_halfContour {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂)
    (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    (Ncount T₁ T₂ : ℝ)
      = (1 / Real.pi) * (halfContour (logDeriv completedRiemannZeta) T₁ T₂).im := by
  have h := rectangleIntegral'_logDeriv_completedZeta_eq_Ncount (by linarith) h12.le hg1 hg2
  change (1 / (2 * Real.pi * I)) • RectangleIntegral _ _ _ = _ at h
  rw [rectangleIntegral_logDeriv_completedZeta_eq_halfContour h1 h12 hg1 hg2, smul_eq_mul] at h
  have h' : ((Ncount T₁ T₂ : ℝ) : ℂ)
      = (((1 / Real.pi) * (halfContour (logDeriv completedRiemannZeta) T₁ T₂).im : ℝ) : ℂ) := by
    push_cast
    rw [← h]
    field_simp
  exact_mod_cast h'

end Zeta23.RvM

end ZetaCertificateFile41

/- Source module Zeta23.RvM.MainTerm. -/
section ZetaCertificateFile42

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/MainTerm.lean — the main term N(T,2T) = (T/2π)·ell1 T + O(log T).
The statements here are assembled into Zeta23.RvM.riemannVonMangoldt in Zeta23/RvM/Statement.lean.

Inputs (from other files):
 * Zeta23.RvM.zetaZeroConfig_local_count (LocalCount.lean, proved): local count.
 * Zeta23/Analytic/RectangleLogDeriv.lean: ∮_{∂Rect} g·f'/f = 2πi Σ m_ρ g(ρ) (PNT+ RectangleIntegral'
   conventions) — use with g ≡ 1, f = completedRiemannZeta (or riemannZeta·Gammaℝ) on [−1,2]×[T₁,T₂]
   (mind Λ's poles at s = 0, 1: for T₁ > 0 the rectangle avoids them).
 * Zeta23/WeilEF/XiLogDeriv.lean: logDeriv Λ = logDeriv ζ + logDeriv Gammaℝ (Re s > 0, away from
   zeros/pole); conj-symmetry Λ(conj s) = conj Λ(s); Λ(1−s) = Λ(s) (Mathlib completedRiemannZeta_one_sub).
 * Zeta23/RvM/Backlund.lean: backlund_horizontal (∃ C T₀, ∀ T ≥ T₀, GoodHeight T →
   |Im ∫_{1/2}^{2} ζ'/ζ(σ+iT) dσ| ≤ C log T) and vertical_two (|Im ∫_{T₁}^{T₂} ζ'/ζ(2+it)·i dt| ≤ 2 log 3).
 * Zeta23/RvM/GammaSide.lean: gamma_side : 0 < T₁ ≤ T₂ → (1/π)·(halfContour (logDeriv Gammaℝ) T₁ T₂).im
   = ∫ t in T₁..T₂, mu t.
 * GammaFacts.int_mu, GammaFacts.stirling (μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²) ⇒ μ ≪ log on [T−1,2T+1]).
The assembly is proved once as the constant-parametric `rvM_main_param`; `rvM_main_aux` /
`rvM_main` are its ∃-corollaries; MainTermExplicit.lean keeps only the numeric inputs and `rvM_main_explicit`.
-/







open Complex MeasureTheory



namespace Zeta23.RvM


/-- (M2)+(M3): the folded argument principle. For zero-free ordinates 1 ≤ T₁ < T₂:
N(T₁,T₂) = (1/π)·Im ∫_L Λ'/Λ ds, L the right half-contour.  [Tit86 §9.3; fold by Λ(1−s̄) = conj Λ(s)] -/
theorem N_eq_halfContour_completedZeta {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂)
    (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    (Ncount T₁ T₂ : ℝ) = (1 / Real.pi) * (halfContour (logDeriv completedRiemannZeta) T₁ T₂).im :=
  Ncount_eq_im_halfContour h1 h12 hg1 hg2

/-- Points on the half-contour: ζ and Γℝ facts packaged. -/
private lemma contour_point_facts {s : ℂ} (hre1 : 1/2 ≤ s.re) (_hre2 : s.re ≤ 2)
    (him : 1 ≤ s.im) (hgood : ∀ ρ, IsNontrivialZero ρ → ρ.im ≠ s.im) :
    s ≠ 0 ∧ s ≠ 1 ∧ riemannZeta s ≠ 0 ∧ 0 < s.re := by
  have hs0 : s ≠ 0 := by
    intro hh
    rw [hh] at him
    simp only [Complex.zero_im] at him
    linarith
  have hs1 : s ≠ 1 := by
    intro hh
    rw [hh] at him
    simp only [Complex.one_im] at him
    linarith
  refine ⟨hs0, hs1, ?_, by linarith⟩
  intro hz
  rcases lt_or_ge s.re 1 with hlt | hge
  · exact hgood s ⟨hz, by linarith, hlt⟩ rfl
  · exact riemannZeta_ne_zero_of_one_le_re hge hz

/-- logDeriv ζ is continuous at good points. -/
private lemma continuousAt_logDeriv_zeta {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have ha := Zeta23.WeilEF.analyticAt_riemannZeta hs1
  exact (ha.deriv.continuousAt).div ha.continuousAt hζ

private lemma continuousAt_logDeriv_Gammaℝ {s : ℂ} (hre : 0 < s.re) :
    ContinuousAt (logDeriv Complex.Gammaℝ) s := by
  have ha := Zeta23.WeilEF.analyticAt_Gammaℝ hre
  exact (ha.deriv.continuousAt).div ha.continuousAt (Gammaℝ_ne_zero_of_re_pos hre)

theorem halfContour_completedZeta_split {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂)
    (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    halfContour (logDeriv completedRiemannZeta) T₁ T₂ =
      halfContour (logDeriv riemannZeta) T₁ T₂ + halfContour (logDeriv Complex.Gammaℝ) T₁ T₂ := by
  have hmem : ∀ σ : ℝ, σ ∈ Set.uIcc (1/2:ℝ) 2 → 1/2 ≤ σ ∧ σ ≤ 2 := by
    intro σ hσ
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
    exact ⟨hσ.1, hσ.2⟩
  -- facts at horizontal-segment points
  have hseg : ∀ (T : ℝ), 1 ≤ T → GoodHeight T → ∀ σ ∈ Set.uIcc (1/2:ℝ) 2,
      ((σ:ℂ) + T*I ≠ 0 ∧ (σ:ℂ) + T*I ≠ 1 ∧ riemannZeta ((σ:ℂ) + T*I) ≠ 0
        ∧ 0 < ((σ:ℂ) + T*I).re) := by
    intro T hT hg σ hσ
    obtain ⟨ha, hb'⟩ := hmem σ hσ
    have hre : ((σ:ℂ) + T*I).re = σ := by simp
    have him : ((σ:ℂ) + T*I).im = T := by simp
    refine contour_point_facts ?_ ?_ ?_ ?_
    · rw [hre]; exact ha
    · rw [hre]; exact hb'
    · rw [him]; exact hT
    · rw [him]; exact fun ρ hρ => hg ρ hρ
  -- facts at vertical-segment points (σ = 2)
  have hvert : ∀ t : ℝ, t ∈ Set.uIcc T₁ T₂ →
      ((2:ℂ) + t*I ≠ 0 ∧ (2:ℂ) + t*I ≠ 1 ∧ riemannZeta ((2:ℂ) + t*I) ≠ 0
        ∧ 0 < ((2:ℂ) + t*I).re) := by
    intro t _
    have hre : ((2:ℂ) + t*I).re = 2 := by simp
    refine ⟨?_, ?_, riemannZeta_ne_zero_of_one_le_re (by rw [hre]; norm_num), by rw [hre]; norm_num⟩
    · intro hh
      have := congrArg Complex.re hh
      rw [hre] at this
      simp at this
    · intro hh
      have := congrArg Complex.re hh
      rw [hre] at this
      simp at this
  -- pointwise splitting along the three segments
  have keyb : Set.EqOn (fun σ : ℝ => logDeriv completedRiemannZeta ((σ:ℂ) + T₁*I))
      (fun σ : ℝ => logDeriv riemannZeta ((σ:ℂ) + T₁*I)
        + logDeriv Complex.Gammaℝ ((σ:ℂ) + T₁*I)) (Set.uIcc (1/2:ℝ) 2) := by
    intro σ hσ
    obtain ⟨hs0, hs1, hζ, hre⟩ := hseg T₁ h1 hg1 σ hσ
    simp only
    rw [Zeta23.WeilEF.logDeriv_completedZeta _ hs1 hζ hre]
    ring
  have keyt : Set.EqOn (fun σ : ℝ => logDeriv completedRiemannZeta ((σ:ℂ) + T₂*I))
      (fun σ : ℝ => logDeriv riemannZeta ((σ:ℂ) + T₂*I)
        + logDeriv Complex.Gammaℝ ((σ:ℂ) + T₂*I)) (Set.uIcc (1/2:ℝ) 2) := by
    intro σ hσ
    obtain ⟨hs0, hs1, hζ, hre⟩ := hseg T₂ (by linarith) hg2 σ hσ
    simp only
    rw [Zeta23.WeilEF.logDeriv_completedZeta _ hs1 hζ hre]
    ring
  have keyr : Set.EqOn (fun t : ℝ => logDeriv completedRiemannZeta ((2:ℂ) + t*I))
      (fun t : ℝ => logDeriv riemannZeta ((2:ℂ) + t*I)
        + logDeriv Complex.Gammaℝ ((2:ℂ) + t*I)) (Set.uIcc T₁ T₂) := by
    intro t ht
    obtain ⟨hs0, hs1, hζ, hre⟩ := hvert t ht
    simp only
    rw [Zeta23.WeilEF.logDeriv_completedZeta _ hs1 hζ hre]
    ring
  -- integrability of the ζ and Γℝ pieces on each segment
  have hintb : ∀ (T : ℝ), 1 ≤ T → GoodHeight T →
      IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta ((σ:ℂ) + T*I))
        MeasureTheory.volume (1/2) 2 := by
    intro T hT hg
    apply ContinuousOn.intervalIntegrable
    intro σ hσ
    obtain ⟨_, hs1, hζ, _⟩ := hseg T hT hg σ hσ
    have hparam : ContinuousAt (fun σ : ℝ => (σ:ℂ) + T*I) σ := by fun_prop
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun σ : ℝ => (σ:ℂ) + T*I)
        (continuousAt_logDeriv_zeta hs1 hζ) hparam)
  have hintbΓ : ∀ (T : ℝ), 1 ≤ T → GoodHeight T →
      IntervalIntegrable (fun σ : ℝ => logDeriv Complex.Gammaℝ ((σ:ℂ) + T*I))
        MeasureTheory.volume (1/2) 2 := by
    intro T hT hg
    apply ContinuousOn.intervalIntegrable
    intro σ hσ
    obtain ⟨_, _, _, hre⟩ := hseg T hT hg σ hσ
    have hparam : ContinuousAt (fun σ : ℝ => (σ:ℂ) + T*I) σ := by fun_prop
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := logDeriv Complex.Gammaℝ) (f := fun σ : ℝ => (σ:ℂ) + T*I)
        (continuousAt_logDeriv_Gammaℝ hre) hparam)
  have hintr : IntervalIntegrable (fun t : ℝ => logDeriv riemannZeta ((2:ℂ) + t*I))
      MeasureTheory.volume T₁ T₂ := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    obtain ⟨_, hs1, hζ, _⟩ := hvert t ht
    have hparam : ContinuousAt (fun t : ℝ => (2:ℂ) + t*I) t := by fun_prop
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := logDeriv riemannZeta) (f := fun t : ℝ => (2:ℂ) + t*I)
        (continuousAt_logDeriv_zeta hs1 hζ) hparam)
  have hintrΓ : IntervalIntegrable (fun t : ℝ => logDeriv Complex.Gammaℝ ((2:ℂ) + t*I))
      MeasureTheory.volume T₁ T₂ := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    obtain ⟨_, _, _, hre⟩ := hvert t ht
    have hparam : ContinuousAt (fun t : ℝ => (2:ℂ) + t*I) t := by fun_prop
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := logDeriv Complex.Gammaℝ) (f := fun t : ℝ => (2:ℂ) + t*I)
        (continuousAt_logDeriv_Gammaℝ hre) hparam)
  -- assemble
  unfold halfContour
  rw [intervalIntegral.integral_congr keyb, intervalIntegral.integral_congr keyt,
    intervalIntegral.integral_congr keyr,
    intervalIntegral.integral_add (hintb T₁ h1 hg1) (hintbΓ T₁ h1 hg1),
    intervalIntegral.integral_add (hintb T₂ (by linarith) hg2) (hintbΓ T₂ (by linarith) hg2),
    intervalIntegral.integral_add hintr hintrΓ]
  ring



end Zeta23.RvM

end ZetaCertificateFile42

/- Source module RHHeight.ExactArgument. -/
section ZetaCertificateFile43

/-!
# `exact_argument`: the folded count of hunt #137 as an exact identity

The piece `ExactArgument` of `RHHeight/Skeleton.lean` (key `exact_argument`,
`hunts/rh_height_lean/PLAN.md` section 4.3). For heights `1 ≤ T₁ < T₂` at which
`Re ζ(σ + iT) > 0` on the whole horizontal leg `σ ∈ [1/2, 2]`,

    Ncount T₁ T₂ = ∫_{T₁}^{T₂} μ + (arg ζ(1/2 + iT₂) - arg ζ(1/2 + iT₁)) / π,

with no error term. Nothing in this file is numerical: the zeta half of the vendored folded
argument principle telescopes exactly once `log ζ` is a primitive along the whole half
contour. `count_eq_ten_of` (`RHHeight/Skeleton.lean`) turns this identity, with the
enclosures `GammaIncrement` and `HorizontalLegs`, into `Ncount 3 52 = 10`.

The route:

1. `goodHeight_of_re_pos`: positivity on a leg makes its height a `GoodHeight`, so the
   identity needs no `GoodHeight` hypothesis. A nontrivial zero at height `T` with
   `Re ρ ≥ 1/2` lies on the leg, where `ζ ≠ 0`. One with `Re ρ < 1/2` has the reflected zero
   `1 - conj ρ` (`zetaSeam.reflect_zero`) at the same height, with real part in `(1/2, 1)`.
2. `integral_logDeriv_horizontal`: where `Re ζ(σ + iT) > 0`, the value lies in the slit
   plane, so `σ ↦ log ζ(σ + iT)` is a primitive of `ζ'/ζ(σ + iT)` on `[1/2, 2]`, endpoints
   included (the pattern of the vendored `im_integral_le_two_pi`, with sign `+1` throughout),
   and the fundamental theorem of calculus evaluates the leg integral.
3. `integral_logDeriv_vertical`: on `σ = 2` the same, with the vendored primitive
   `hasDerivAt_log_riemannZeta_two`, valid at every height because `Re ζ(2 + it) > 0`.
4. `halfContour_logDeriv_riemannZeta`: the three legs telescope. The two corner values at
   `σ = 2` cancel and `log ζ(1/2 + iT₂) - log ζ(1/2 + iT₁)` is left; its imaginary part is the
   difference of the principal arguments (`Complex.log_im`). No winding correction appears,
   because a single continuous branch, the principal `Complex.log`, serves on every leg.
5. `exact_argument`: the vendored `N_eq_halfContour_completedZeta`,
   `halfContour_completedZeta_split` (`Zeta23/RvM/MainTerm.lean`) and `gamma_side`
   (`Zeta23/RvM/GammaSide.lean`).

`exact_argument` has exactly the type of the skeleton's `Prop` `ExactArgument`, and
`exact_argument_holds` records that match.

**Imports.** `Zeta23.RvM.MainTerm` brings 33 modules of the vendored `zeta23` package (its
import closure, which reaches `Zeta23.FromPNTPlus.StrongPNTPrefix` through `RvM.Backlund` and
`RvM.LocalCount`). The build order is in `hunts/rh_height_lean/PIECE_exact_argument.md`.
-/

open Complex Set

namespace RHHeight

open Zeta23 Zeta23.RvM

/-- **Good heights from positivity.** If `Re ζ(σ + iT) > 0` for every `σ ∈ [1/2, 2]`, no
nontrivial zero of `ζ` has ordinate `T`. -/
theorem goodHeight_of_re_pos {T : ℝ}
    (hleg : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T * I)).re) : GoodHeight T := by
  -- a zero at height `T` with real part in `[1/2, 1)` would sit on the leg
  have key : ∀ z : ℂ, IsNontrivialZero z → z.im = T → 1 / 2 ≤ z.re → False := by
    intro z hz hzim hzre
    have hmem : z.re ∈ Icc (1 / 2 : ℝ) 2 := ⟨hzre, by linarith [hz.2.2]⟩
    have hz' : (z.re : ℂ) + T * I = z := by
      apply Complex.ext <;> simp [hzim]
    have hpos := hleg z.re hmem
    rw [hz', hz.1] at hpos
    simp at hpos
  intro ρ hρ him
  rcases le_or_gt (1 / 2 : ℝ) ρ.re with h | h
  · exact key ρ hρ him h
  · -- `Re ρ < 1/2`: the reflected zero `1 - conj ρ` has the same height and real part `> 1/2`
    refine key (reflect ρ) (zetaSeam.reflect_zero ρ hρ) ?_ ?_
    · simp [reflect, him]
    · simp [reflect]
      linarith

/-- **A horizontal leg.** If `Re ζ(σ + iT) > 0` on `[1/2, 2]`, then `log ζ(σ + iT)` is a
primitive of `ζ'/ζ(σ + iT)` there and the leg integral is a difference of logarithms. -/
theorem integral_logDeriv_horizontal {T : ℝ} (hT : T ≠ 0)
    (hleg : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T * I)).re) :
    ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I) =
      Complex.log (riemannZeta (2 + T * I)) - Complex.log (riemannZeta (1 / 2 + T * I)) := by
  have hnz : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, riemannZeta (σ + T * I) ≠ 0 := by
    intro σ hσ h
    have hpos := hleg σ hσ
    rw [h] at hpos
    simp at hpos
  have hderiv : ∀ σ ∈ uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun x : ℝ => Complex.log (riemannZeta (x + T * I)))
        (logDeriv riemannZeta (σ + T * I)) σ := by
    intro σ hσ
    rw [uIcc_of_le (by norm_num)] at hσ
    -- `Re ζ > 0` puts the value in the slit plane, where `Complex.log` is differentiable
    have h := (hasDerivAt_riemannZeta_horizontal hT σ).clog_real (Or.inl (hleg σ hσ))
    rwa [logDeriv_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_logDeriv_horizontal hT hnz ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩)]
  push_cast
  rfl

/-- **The vertical leg `σ = 2`.** `log ζ(2 + it)` is a primitive of `ζ'/ζ(2 + it) · i` at
every height (vendored `hasDerivAt_log_riemannZeta_two`). -/
theorem integral_logDeriv_vertical (T₁ T₂ : ℝ) :
    (∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I)) * I =
      Complex.log (riemannZeta (2 + T₂ * I)) - Complex.log (riemannZeta (2 + T₁ * I)) := by
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_log_riemannZeta_two t)
    (continuous_logDeriv_riemannZeta_two.intervalIntegrable _ _)

/-- **The zeta half telescopes.** With `Re ζ > 0` on both horizontal legs, the half-contour
integral of `ζ'/ζ` is `log ζ(1/2 + iT₂) - log ζ(1/2 + iT₁)`: the corner values at `σ = 2`
cancel. -/
theorem halfContour_logDeriv_riemannZeta {T₁ T₂ : ℝ} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hleg₁ : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₁ * I)).re)
    (hleg₂ : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₂ * I)).re) :
    halfContour (logDeriv riemannZeta) T₁ T₂ =
      Complex.log (riemannZeta (1 / 2 + T₂ * I)) - Complex.log (riemannZeta (1 / 2 + T₁ * I)) := by
  unfold halfContour
  rw [integral_logDeriv_horizontal hT₁ hleg₁, integral_logDeriv_vertical,
    integral_logDeriv_horizontal hT₂ hleg₂]
  ring

/-- The imaginary part of the zeta half is the change of the principal argument between the
two left corners `1/2 + iT₁` and `1/2 + iT₂`. -/
theorem im_halfContour_logDeriv_riemannZeta {T₁ T₂ : ℝ} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hleg₁ : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₁ * I)).re)
    (hleg₂ : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₂ * I)).re) :
    (halfContour (logDeriv riemannZeta) T₁ T₂).im =
      (riemannZeta (1 / 2 + T₂ * I)).arg - (riemannZeta (1 / 2 + T₁ * I)).arg := by
  rw [halfContour_logDeriv_riemannZeta hT₁ hT₂ hleg₁ hleg₂, Complex.sub_im, Complex.log_im,
    Complex.log_im]

/-- **`exact_argument`.** For `1 ≤ T₁ < T₂` with `Re ζ > 0` on both horizontal legs
`[1/2, 2] + iT₁` and `[1/2, 2] + iT₂`, the number of zeros with `T₁ < Im ρ ≤ T₂`, counted with
multiplicity, is exactly `∫_{T₁}^{T₂} μ + (arg ζ(1/2 + iT₂) - arg ζ(1/2 + iT₁)) / π`. -/
theorem exact_argument (T₁ T₂ : ℝ) (h1 : 1 ≤ T₁) (h12 : T₁ < T₂)
    (hleg₁ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₁ * I)).re)
    (hleg₂ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta (σ + T₂ * I)).re) :
    (Zeta23.Ncount T₁ T₂ : ℝ) = (∫ t in T₁..T₂, Zeta23.mu t) +
      ((riemannZeta (1 / 2 + T₂ * I)).arg - (riemannZeta (1 / 2 + T₁ * I)).arg) / Real.pi := by
  have hT₁ : 0 < T₁ := by linarith
  have hT₂ : 0 < T₂ := by linarith
  have hg₁ := goodHeight_of_re_pos hleg₁
  have hg₂ := goodHeight_of_re_pos hleg₂
  rw [N_eq_halfContour_completedZeta h1 h12 hg₁ hg₂,
    halfContour_completedZeta_split h1 h12 hg₁ hg₂, Complex.add_im, mul_add,
    gamma_side hT₁ hT₂, im_halfContour_logDeriv_riemannZeta hT₁.ne' hT₂.ne' hleg₁ hleg₂]
  ring

/-- `exact_argument` proves the skeleton's `Prop` `ExactArgument` as stated. -/
theorem exact_argument_holds : ExactArgument := exact_argument

end RHHeight

end ZetaCertificateFile43

/- Source module RHHeight.LowHeight. -/
section ZetaCertificateFile44

/-!
# The piece `low_height` of hunt #137: no zero of `ζ` with `0 < Re ρ < 1`, `0 < Im ρ ≤ 3`

`RHHeight.LowHeight` (`RHHeight/Skeleton.lean`) says that Mathlib's `riemannZeta` has no zero
`ρ` with `0 < Re ρ < 1` and `0 < Im ρ ≤ 3`. This file proves it, as `low_height`, from hunt
#132's order-4 Euler-Maclaurin representation (`HardyFirstZero.zeta_em4`,
`hunts/hardy_first_zero/lean/HardyFirstZero/EulerMaclaurin.lean`) and nothing else: no
interval arithmetic and no evaluation of `ζ` anywhere.

**The route.** On the quarter plane `QP = {Re s > 0, Im s > 0}`, `zeta_em4` at `N = 1` reads

    ζ(s) = 1/(s-1) + 1/2 + s/12 - Σ_{k ≥ 0} e(s, k+1),

because the partial sum `Σ_{n<1} n^{-s} = 0^{-s}` vanishes for `s ≠ 0` and every power of `1`
is `1`. The three explicit terms add up to `(s+2)(s+3)/(12(s-1))`. The tail is split at its
first block: `norm_eBlock_le` at `x = 1` bounds `e(s, 1)` by `‖P(s)‖/720`, with
`P(s) = s(s+1)(s+2)(s+3)`, and `norm_tail_le` at `N = 2` bounds the rest by
`‖P(s)‖/(720(σ+3))`. So (`norm_zeta_sub_main_one_le`)

    ‖ζ(s) - (s+2)(s+3)/(12(s-1))‖ ≤ ‖P(s)‖ (1 + 1/(σ+3)) / 720 ≤ ‖P(s)‖ / 540    (σ = Re s).

At a zero the left side is the norm of the main term. Cancelling `‖s+2‖ ‖s+3‖ > 0` leaves
`45 ≤ ‖s-1‖ ‖s‖ ‖s+1‖`. On `0 < σ < 1`, `0 < t ≤ 3` the three squared norms are at most `10`,
`10` and `13`, so the square of the product is at most `1300 < 2025 = 45²`.

The numbers behind the constants, measured with mpmath (one route, floating point, not a
proof and not pinned by a test; `hunts/rh_height_lean/PIECE_low_height.md`): on
`(0,1) × (0,3]` the proved bound is at most `0.713` of the main term, the coarser
`‖P(s)‖/540` at most `0.761`, and the product `‖s-1‖ ‖s‖ ‖s+1‖` at most `34.21` against the
`45` the argument needs, all three suprema at the corner `σ → 1`, `t = 3`. The same bound
stops excluding zeros near `Im s = 3.41`, which is why the skeleton's bottom height is `3`.
-/

open Complex HardyFirstZero

namespace RHHeight

/-- **The Euler-Maclaurin tail from the first block.** For `Re s > 0`, `s ≠ 1`, the tail of
`zeta_em4` at `N = 1` is at most `‖P(s)‖ (1 + 1/(σ+3)) / 720`: its first block by
`norm_eBlock_le` at `x = 1`, the rest by `norm_tail_le` at `N = 2`. -/
theorem norm_tail_one_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖∑' k : ℕ, eBlock s ((k + 1 : ℕ) : ℝ)‖ ≤ ‖P4 s‖ * (1 + 1 / (s.re + 3)) / 720 := by
  have hsum : Summable (fun k : ℕ => eBlock s ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_norm_bounded
      (g := fun k : ℕ => ‖P4 s‖ * (((k + 1 : ℕ) : ℝ)) ^ (-s.re - 4) / 720) ?_ ?_
    · have hb : Summable (fun k : ℕ => ((k : ℝ)) ^ (-s.re - 4)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      have hb1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (-s.re - 4)) :=
        (summable_nat_add_iff 1).mpr hb
      exact (hb1.mul_left _).div_const _
    · intro k
      exact norm_eBlock_le hs hs1 (Nat.one_le_cast.mpr (Nat.succ_pos k))
  have hsplit : ∑' k : ℕ, eBlock s ((k + 1 : ℕ) : ℝ)
      = eBlock s ((0 + 1 : ℕ) : ℝ) + ∑' k : ℕ, eBlock s ((k + 2 : ℕ) : ℝ) :=
    hsum.tsum_eq_zero_add
  have hfirst : ‖eBlock s ((0 + 1 : ℕ) : ℝ)‖ ≤ ‖P4 s‖ / 720 := by
    have h := norm_eBlock_le hs hs1 (x := ((0 + 1 : ℕ) : ℝ)) (by norm_num)
    simpa using h
  have hrest : ‖∑' k : ℕ, eBlock s ((k + 2 : ℕ) : ℝ)‖ ≤ ‖P4 s‖ * (1 / (s.re + 3)) / 720 := by
    have h := norm_tail_le hs hs1 (N := 2) le_rfl
    have e : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [e, Real.one_rpow] at h
    exact h
  rw [hsplit]
  calc ‖eBlock s ((0 + 1 : ℕ) : ℝ) + ∑' k : ℕ, eBlock s ((k + 2 : ℕ) : ℝ)‖
      ≤ ‖eBlock s ((0 + 1 : ℕ) : ℝ)‖ + ‖∑' k : ℕ, eBlock s ((k + 2 : ℕ) : ℝ)‖ :=
        norm_add_le _ _
    _ ≤ ‖P4 s‖ / 720 + ‖P4 s‖ * (1 / (s.re + 3)) / 720 := add_le_add hfirst hrest
    _ = ‖P4 s‖ * (1 + 1 / (s.re + 3)) / 720 := by ring

/-- **The Euler-Maclaurin representation at `N = 1`, with its error bound.** On the quarter
plane, `ζ(s)` is within `‖s(s+1)(s+2)(s+3)‖ (1 + 1/(σ+3)) / 720` of the rational function
`(s+2)(s+3)/(12(s-1))`. -/
theorem norm_zeta_sub_main_one_le {s : ℂ} (hs : s ∈ QP) :
    ‖riemannZeta s - (s + 2) * (s + 3) / (12 * (s - 1))‖
      ≤ ‖P4 s‖ * (1 + 1 / (s.re + 3)) / 720 := by
  have hs1 : s ≠ 1 := ne_one_of_QP hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [QP] at hs
  have hem := zeta_em4 hs (N := 1) le_rfl
  unfold emRHS at hem
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, Complex.one_cpow,
    Complex.zero_cpow (neg_ne_zero.mpr hs0), mul_one, zero_add] at hem
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hmain : (1 : ℂ) / (s - 1) + 1 / 2 + s / 12 = (s + 2) * (s + 3) / (12 * (s - 1)) := by
    field_simp
    ring
  rw [hem, hmain, sub_sub_cancel_left, norm_neg]
  exact norm_tail_one_le hs.1 hs1

/-- **No zero of `ζ` with `0 < Re s < 1` and `0 < Im s ≤ 3`.** -/
theorem riemannZeta_ne_zero_of_im_le_three {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (h2 : 0 < s.im) (h3 : s.im ≤ 3) : riemannZeta s ≠ 0 := by
  intro hz
  have hQP : s ∈ QP := ⟨h0, h2⟩
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_QP hQP)
  have hbound := norm_zeta_sub_main_one_le hQP
  rw [hz, zero_sub, norm_neg] at hbound
  set M := (s + 2) * (s + 3) / (12 * (s - 1)) with hM
  -- the remainder bound, with `1/(σ+3) ≤ 1/3`
  have hfrac : 1 / (s.re + 3) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hMle : ‖M‖ ≤ ‖P4 s‖ / 540 := by
    calc ‖M‖ ≤ ‖P4 s‖ * (1 + 1 / (s.re + 3)) / 720 := hbound
      _ ≤ ‖P4 s‖ * (1 + 1 / 3) / 720 := by gcongr
      _ = ‖P4 s‖ / 540 := by ring
  -- the main term, without division
  have hmain : 12 * (s - 1) * M = (s + 2) * (s + 3) := by
    rw [hM]
    field_simp
  have hnorm : 12 * ‖s - 1‖ * ‖M‖ = ‖s + 2‖ * ‖s + 3‖ := by
    have h := congrArg norm hmain
    simpa [norm_mul] using h
  have hP4 : ‖P4 s‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by
    simp [P4]
  have hK2 : 0 < ‖s + 2‖ := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hK3 : 0 < ‖s + 3‖ := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hK : 0 < ‖s + 2‖ * ‖s + 3‖ := mul_pos hK2 hK3
  -- a zero forces `45 ≤ ‖s - 1‖ ‖s‖ ‖s + 1‖`
  have h45 : 45 ≤ ‖s - 1‖ * ‖s‖ * ‖s + 1‖ := by
    have hle : ‖s + 2‖ * ‖s + 3‖ ≤
        (‖s - 1‖ * ‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) / 45 := by
      have h12 : 0 ≤ 12 * ‖s - 1‖ := by positivity
      calc ‖s + 2‖ * ‖s + 3‖ = 12 * ‖s - 1‖ * ‖M‖ := hnorm.symm
        _ ≤ 12 * ‖s - 1‖ * (‖P4 s‖ / 540) := mul_le_mul_of_nonneg_left hMle h12
        _ = (‖s - 1‖ * ‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) / 45 := by
            rw [hP4]
            ring
    by_contra hlt
    have hlt : ‖s - 1‖ * ‖s‖ * ‖s + 1‖ < 45 := not_le.mp hlt
    have : (‖s - 1‖ * ‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) / 45 < ‖s + 2‖ * ‖s + 3‖ := by
      rw [div_lt_iff₀ (by norm_num)]
      nlinarith
    linarith
  -- but on `(0, 1) × (0, 3]` the three norms are small
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have ha : ‖s - 1‖ ^ 2 ≤ 10 := by
    rw [hsq]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  have hb : ‖s‖ ^ 2 ≤ 10 := by
    rw [hsq]
    nlinarith
  have hc : ‖s + 1‖ ^ 2 ≤ 13 := by
    rw [hsq]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    nlinarith
  have hprod : (‖s - 1‖ * ‖s‖ * ‖s + 1‖) ^ 2 ≤ 1300 := by
    have e : (‖s - 1‖ * ‖s‖ * ‖s + 1‖) ^ 2 = ‖s - 1‖ ^ 2 * ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 := by ring
    rw [e]
    calc ‖s - 1‖ ^ 2 * ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 ≤ 10 * 10 * 13 := by gcongr
      _ = 1300 := by norm_num
  nlinarith

open Filter in
private theorem norm_zeta_sub_main_one_le_closed {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1) (hi : 0 ≤ s.im) :
    ‖riemannZeta s - (s + 2) * (s + 3) / (12 * (s - 1))‖ ≤
      ‖P4 s‖ * (1 + 1 / (s.re + 3)) / 720 := by
  let z (n : ℕ) := s + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * I
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, one_re] at h1
    exact (lt_irrefl 1) h1
  have hden : (12 : ℂ) * (s - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs1)
  have hden' : s.re + 3 ≠ 0 := by linarith
  have hzeta := (differentiableAt_riemannZeta hs1).continuousAt
  have hf : ContinuousAt (fun u : ℂ => ‖riemannZeta u - (u + 2) * (u + 3) / (12 * (u - 1))‖) s := by
    fun_prop (disch := assumption)
  have hg : ContinuousAt (fun u : ℂ => ‖P4 u‖ * (1 + 1 / (u.re + 3)) / 720) s := by
    unfold P4
    fun_prop (disch := assumption)
  have ht : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hz : Filter.Tendsto z Filter.atTop (nhds s) := by
    have hh := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp ht
    simpa only [z, Function.comp_apply, Complex.ofReal_zero, zero_mul, add_zero] using
      tendsto_const_nhds.add (hh.mul_const I)
  apply le_of_tendsto_of_tendsto (hf.tendsto.comp hz) (hg.tendsto.comp hz)
  filter_upwards with n
  apply norm_zeta_sub_main_one_le
  change 0 < (z n).re ∧ 0 < (z n).im
  simp only [z, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, add_zero, sub_zero]
  exact ⟨h0, add_pos_of_nonneg_of_pos hi (by positivity)⟩

theorem riemannZeta_ne_zero_of_im_le_three_closed {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (h2 : 0 ≤ s.im) (h3 : s.im ≤ 3) : riemannZeta s ≠ 0 := by
  intro hz
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by
    intro he
    rw [he, one_re] at h1
    exact (lt_irrefl 1) h1)
  have hbound := norm_zeta_sub_main_one_le_closed h0 h1 h2
  rw [hz, zero_sub, norm_neg] at hbound
  set M := (s + 2) * (s + 3) / (12 * (s - 1)) with hM
  -- the remainder bound, with `1/(σ+3) ≤ 1/3`
  have hfrac : 1 / (s.re + 3) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hMle : ‖M‖ ≤ ‖P4 s‖ / 540 := by
    calc ‖M‖ ≤ ‖P4 s‖ * (1 + 1 / (s.re + 3)) / 720 := hbound
      _ ≤ ‖P4 s‖ * (1 + 1 / 3) / 720 := by gcongr
      _ = ‖P4 s‖ / 540 := by ring
  -- the main term, without division
  have hmain : 12 * (s - 1) * M = (s + 2) * (s + 3) := by
    rw [hM]
    field_simp
  have hnorm : 12 * ‖s - 1‖ * ‖M‖ = ‖s + 2‖ * ‖s + 3‖ := by
    have h := congrArg norm hmain
    simpa [norm_mul] using h
  have hP4 : ‖P4 s‖ = ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by
    simp [P4]
  have hK2 : 0 < ‖s + 2‖ := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hK3 : 0 < ‖s + 3‖ := norm_pos_iff.mpr fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hK : 0 < ‖s + 2‖ * ‖s + 3‖ := mul_pos hK2 hK3
  -- a zero forces `45 ≤ ‖s - 1‖ ‖s‖ ‖s + 1‖`
  have h45 : 45 ≤ ‖s - 1‖ * ‖s‖ * ‖s + 1‖ := by
    have hle : ‖s + 2‖ * ‖s + 3‖ ≤
        (‖s - 1‖ * ‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) / 45 := by
      have h12 : 0 ≤ 12 * ‖s - 1‖ := by positivity
      calc ‖s + 2‖ * ‖s + 3‖ = 12 * ‖s - 1‖ * ‖M‖ := hnorm.symm
        _ ≤ 12 * ‖s - 1‖ * (‖P4 s‖ / 540) := mul_le_mul_of_nonneg_left hMle h12
        _ = (‖s - 1‖ * ‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) / 45 := by
            rw [hP4]
            ring
    by_contra hlt
    have hlt : ‖s - 1‖ * ‖s‖ * ‖s + 1‖ < 45 := not_le.mp hlt
    have : (‖s - 1‖ * ‖s‖ * ‖s + 1‖) * (‖s + 2‖ * ‖s + 3‖) / 45 < ‖s + 2‖ * ‖s + 3‖ := by
      rw [div_lt_iff₀ (by norm_num)]
      nlinarith
    linarith
  -- but on `(0, 1) × (0, 3]` the three norms are small
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have ha : ‖s - 1‖ ^ 2 ≤ 10 := by
    rw [hsq]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith
  have hb : ‖s‖ ^ 2 ≤ 10 := by
    rw [hsq]
    nlinarith
  have hc : ‖s + 1‖ ^ 2 ≤ 13 := by
    rw [hsq]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    nlinarith
  have hprod : (‖s - 1‖ * ‖s‖ * ‖s + 1‖) ^ 2 ≤ 1300 := by
    have e : (‖s - 1‖ * ‖s‖ * ‖s + 1‖) ^ 2 = ‖s - 1‖ ^ 2 * ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 := by ring
    rw [e]
    calc ‖s - 1‖ ^ 2 * ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 ≤ 10 * 10 * 13 := by gcongr
      _ = 1300 := by norm_num
  nlinarith

/-- **The piece `low_height` of hunt #137** (`RHHeight.LowHeight`): Mathlib's `riemannZeta`
has no zero `ρ` with `0 < Re ρ < 1` and `0 < Im ρ ≤ 3`. -/
theorem low_height : LowHeight := by
  intro ρ hz h0 h1 h2 h3
  exact riemannZeta_ne_zero_of_im_le_three h0 h1 h2 h3 hz

end RHHeight

end ZetaCertificateFile44

/- Source module HardyFirstZero.Boxes. -/
section ZetaCertificateFile45

/-!
# The term-box tables at `t = 1413/100` and `t = 707/50` (generated)

Generated by `hunts/hardy_first_zero/gen_boxes.py` from the lab's bit-exact rational
mirror of the interval layer; do not edit by hand. Every literal is checked by the
kernel against `dirichletTermBox2` itself (`decide +kernel`), so the mirror is not
trusted. Parameters: `nLog = 40`, `nExp = 24`, `p = 96`, `kE = 8`, `kL` the bit
length of `m`.
-/

open Complex ZetaLean ZetaLean.ComplexInterval

namespace HardyFirstZero

set_option maxRecDepth 100000

/-- Term boxes `m^(-s)` at `s = 1/2 + i · 1413/100`, `1 ≤ m ≤ 30`. -/
def tA : ℕ → ComplexInterval
  | 1 => lit (79228162514192279999479885307 / 79228162514264337593543950336 : ℚ) (79228162514336395187608080645 / 79228162514264337593543950336 : ℚ)
      (-127271725469605983 / 4951760157141521099596496896 : ℚ) (127271725469605983 / 4951760157141521099596496896 : ℚ) (by norm_num) (by norm_num)
  | 2 => lit (-3265242190802629529759108251 / 4951760157141521099596496896 : ℚ) (-52243875041974136066060479175 / 79228162514264337593543950336 : ℚ)
      (20226922343841466287171781983 / 79228162514264337593543950336 : ℚ) (10113461177369513466105374921 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-2810341521717817063327738697 / 4951760157141521099596496896 : ℚ) (-44965464340557772098093879997 / 79228162514264337593543950336 : ℚ)
      (-8394894967397569280129677265 / 79228162514264337593543950336 : ℚ) (-2098723740118738348761116551 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (29286228761137521261720263453 / 79228162514264337593543950336 : ℚ) (14643114387228614781478272717 / 39614081257132168796771975168 : ℚ)
      (-3334460785594491179487753267 / 9903520314283042199192993792 : ℚ) (-13337843135710095928822016273 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (-6480020957272638570240429575 / 19807040628566084398385987584 : ℚ) (-6480020954998386017633865585 / 19807040628566084398385987584 : ℚ)
      (1509824080949385872639306687 / 4951760157141521099596496896 : ℚ) (24157185304296327605610911977 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (31793908997839001620103519953 / 79228162514264337593543950336 : ℚ) (7948477250464484688790543947 / 19807040628566084398385987584 : ℚ)
      (-2971993148452365699435427995 / 39614081257132168796771975168 : ℚ) (-371499143305010589856994501 / 4951760157141521099596496896 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (-21317581505885999169984919827 / 79228162514264337593543950336 : ℚ) (-333087210897608084135300649 / 1237940039285380274899124224 : ℚ)
      (-5257670220961567324690999233 / 19807040628566084398385987584 : ℚ) (-657208777356658089723942751 / 2475880078570760549798248448 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-12501350663933768525959970973 / 79228162514264337593543950336 : ℚ) (-12501350647367668182453120639 / 79228162514264337593543950336 : ℚ)
      (25066989214751116014483957939 / 79228162514264337593543950336 : ℚ) (6266747307830664909171501735 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (12315183515039557416621989055 / 39614081257132168796771975168 : ℚ) (24630367039491270932123861487 / 79228162514264337593543950336 : ℚ)
      (9528943698987775562627519059 / 79228162514264337593543950336 : ℚ) (4764471854197783622467201843 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (10924652059946820146233864017 / 79228162514264337593543950336 : ℚ) (10924652072445832441435057193 / 79228162514264337593543950336 : ℚ)
      (-11273443917600810623206292611 / 39614081257132168796771975168 : ℚ) (-5636721955674829751448827293 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 11 => lit (-9322904587353814025539704965 / 39614081257132168796771975168 : ℚ) (-18645809162329602899033380971 / 79228162514264337593543950336 : ℚ)
      (-14932495201536062751724150377 / 79228162514264337593543950336 : ℚ) (-14932495189161650508252836507 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 12 => lit (-19447736907777523150173768459 / 79228162514264337593543950336 : ℚ) (-9723868448343488631356348513 / 39614081257132168796771975168 : ℚ)
      (6018250171982964569207058761 / 39614081257132168796771975168 : ℚ) (12036500355059750506597104363 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 13 => lit (2508751648508056559818294835 / 79228162514264337593543950336 : ℚ) (1254375829488090205946553427 / 39614081257132168796771975168 : ℚ)
      (10915128773364434099717926463 / 39614081257132168796771975168 : ℚ) (21830257557196204194094237117 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 14 => lit (303533760181170284091189521 / 1237940039285380274899124224 : ℚ) (9713080329056459277575744473 / 39614081257132168796771975168 : ℚ)
      (4212739364933333364627369355 / 39614081257132168796771975168 : ℚ) (8425478736381005853857128251 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 15 => lit (17270445186724315440204817955 / 79228162514264337593543950336 : ℚ) (2158805649206432200755960931 / 9903520314283042199192993792 : ℚ)
      (-10963811929913875974417200499 / 79228162514264337593543950336 : ℚ) (-2740952980745706466260405277 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 16 => lit (460981776653402268759530055 / 19807040628566084398385987584 : ℚ) (1843927120890014507609315521 / 79228162514264337593543950336 : ℚ)
      (-19721024099737660944201543731 / 79228162514264337593543950336 : ℚ) (-9860512042730227019971535763 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 17 => lit (-6642651859712205702896121405 / 39614081257132168796771975168 : ℚ) (-13285303707094064112453783269 / 79228162514264337593543950336 : ℚ)
      (-54231072982957590408883785 / 309485009821345068724781056 : ℚ) (-6941577335655042407421185873 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 18 => lit (-18674256420050032289326115507 / 79228162514264337593543950336 : ℚ) (-18674256410499862777271236395 / 79228162514264337593543950336 : ℚ)
      (2319736238216033248945605 / 39614081257132168796771975168 : ℚ) (2319741013301743663507873 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 19 => lit (-13121816715496002643082806605 / 79228162514264337593543950336 : ℚ) (-13121816703390005058668785595 / 79228162514264337593543950336 : ℚ)
      (12577428260108975104425183219 / 79228162514264337593543950336 : ℚ) (6288714136108893541659383513 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 20 => lit (-1447616668037912346476196885 / 79228162514264337593543950336 : ℚ) (-90476040986804564216737939 / 4951760157141521099596496896 : ℚ)
      (2207089049210356163794241097 / 9903520314283042199192993792 : ℚ) (17656712405932312486718751443 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 21 => lit (9870285624193137767395758969 / 79228162514264337593543950336 : ℚ) (9870285634634353209000411841 / 79228162514264337593543950336 : ℚ)
      (3548653511303924721552786975 / 19807040628566084398385987584 : ℚ) (14194614055654229392317933695 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 22 => lit (16107501478739551929958114721 / 79228162514264337593543950336 : ℚ) (16107501486288473893584337673 / 79228162514264337593543950336 : ℚ)
      (5086374161069364823645784621 / 79228162514264337593543950336 : ℚ) (5086374168616145798856530437 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 23 => lit (15669912468359363001750571505 / 79228162514264337593543950336 : ℚ) (15669912475649190390106859315 / 79228162514264337593543950336 : ℚ)
      (-1307939933489089836100573967 / 19807040628566084398385987584 : ℚ) (-5231759726664343546124252063 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 24 => lit (9751125784989309219083929427 / 79228162514264337593543950336 : ℚ) (9751125794029572229485176201 / 79228162514264337593543950336 : ℚ)
      (-12901994093742868224954652983 / 79228162514264337593543950336 : ℚ) (-12901994084699931033190401339 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 25 => lit (278566171037384316234909885 / 19807040628566084398385987584 : ℚ) (34820771683436132663244451 / 2475880078570760549798248448 : ℚ)
      (-7903203207750177628913217811 / 39614081257132168796771975168 : ℚ) (-15806406405779592180519663477 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 26 => lit (-7227554123299420357640871811 / 79228162514264337593543950336 : ℚ) (-1806888528491260054164433191 / 19807040628566084398385987584 : ℚ)
      (-13754615640329481701036763897 / 79228162514264337593543950336 : ℚ) (-3438653907749275415353056349 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 27 => lit (-1621142938454124551316786593 / 9903520314283042199192993792 : ℚ) (-12969143499546487233193728831 / 79228162514264337593543950336 : ℚ)
      (-8017890390053030419124342669 / 79228162514264337593543950336 : ℚ) (-1002236297746113818463152431 / 9903520314283042199192993792 : ℚ) (by norm_num) (by norm_num)
  | 28 => lit (-14960834337526044813516483213 / 79228162514264337593543950336 : ℚ) (-14960834331241806210629187449 / 79228162514264337593543950336 : ℚ)
      (-149089079523256750184705957 / 19807040628566084398385987584 : ℚ) (-298178155904524742948074475 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 29 => lit (-6604506116562973888698852869 / 39614081257132168796771975168 : ℚ) (-3302253056575471610305984323 / 19807040628566084398385987584 : ℚ)
      (6478717454088944482358833461 / 79228162514264337593543950336 : ℚ) (1619679365228822316810575425 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 30 => lit (-4294626978079917572585867539 / 39614081257132168796771975168 : ℚ) (-8589253949239917517701433811 / 79228162514264337593543950336 : ℚ)
      (2909697589187446226696481233 / 19807040628566084398385987584 : ℚ) (11638790363672308667189496331 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tA_eq_1 :
    dirichletTermBox2 40 24 96 1 8 1 (ptBox (1413 / 100 : ℚ)) = tA 1 := by
  decide +kernel

theorem tA_mem_1 :
    (tA 1).contains (((1 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_1]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_2 :
    dirichletTermBox2 40 24 96 2 8 2 (ptBox (1413 / 100 : ℚ)) = tA 2 := by
  decide +kernel

theorem tA_mem_2 :
    (tA 2).contains (((2 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_3 :
    dirichletTermBox2 40 24 96 2 8 3 (ptBox (1413 / 100 : ℚ)) = tA 3 := by
  decide +kernel

theorem tA_mem_3 :
    (tA 3).contains (((3 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_4 :
    dirichletTermBox2 40 24 96 3 8 4 (ptBox (1413 / 100 : ℚ)) = tA 4 := by
  decide +kernel

theorem tA_mem_4 :
    (tA 4).contains (((4 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_4]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_5 :
    dirichletTermBox2 40 24 96 3 8 5 (ptBox (1413 / 100 : ℚ)) = tA 5 := by
  decide +kernel

theorem tA_mem_5 :
    (tA 5).contains (((5 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_6 :
    dirichletTermBox2 40 24 96 3 8 6 (ptBox (1413 / 100 : ℚ)) = tA 6 := by
  decide +kernel

theorem tA_mem_6 :
    (tA 6).contains (((6 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_6]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_7 :
    dirichletTermBox2 40 24 96 3 8 7 (ptBox (1413 / 100 : ℚ)) = tA 7 := by
  decide +kernel

theorem tA_mem_7 :
    (tA 7).contains (((7 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_7]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_8 :
    dirichletTermBox2 40 24 96 4 8 8 (ptBox (1413 / 100 : ℚ)) = tA 8 := by
  decide +kernel

theorem tA_mem_8 :
    (tA 8).contains (((8 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_8]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_9 :
    dirichletTermBox2 40 24 96 4 8 9 (ptBox (1413 / 100 : ℚ)) = tA 9 := by
  decide +kernel

theorem tA_mem_9 :
    (tA 9).contains (((9 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_9]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_10 :
    dirichletTermBox2 40 24 96 4 8 10 (ptBox (1413 / 100 : ℚ)) = tA 10 := by
  decide +kernel

theorem tA_mem_10 :
    (tA 10).contains (((10 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_10]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_11 :
    dirichletTermBox2 40 24 96 4 8 11 (ptBox (1413 / 100 : ℚ)) = tA 11 := by
  decide +kernel

theorem tA_mem_11 :
    (tA 11).contains (((11 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_11]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_12 :
    dirichletTermBox2 40 24 96 4 8 12 (ptBox (1413 / 100 : ℚ)) = tA 12 := by
  decide +kernel

theorem tA_mem_12 :
    (tA 12).contains (((12 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_12]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_13 :
    dirichletTermBox2 40 24 96 4 8 13 (ptBox (1413 / 100 : ℚ)) = tA 13 := by
  decide +kernel

theorem tA_mem_13 :
    (tA 13).contains (((13 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_13]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_14 :
    dirichletTermBox2 40 24 96 4 8 14 (ptBox (1413 / 100 : ℚ)) = tA 14 := by
  decide +kernel

theorem tA_mem_14 :
    (tA 14).contains (((14 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_14]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_15 :
    dirichletTermBox2 40 24 96 4 8 15 (ptBox (1413 / 100 : ℚ)) = tA 15 := by
  decide +kernel

theorem tA_mem_15 :
    (tA 15).contains (((15 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_15]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_16 :
    dirichletTermBox2 40 24 96 5 8 16 (ptBox (1413 / 100 : ℚ)) = tA 16 := by
  decide +kernel

theorem tA_mem_16 :
    (tA 16).contains (((16 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_16]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_17 :
    dirichletTermBox2 40 24 96 5 8 17 (ptBox (1413 / 100 : ℚ)) = tA 17 := by
  decide +kernel

theorem tA_mem_17 :
    (tA 17).contains (((17 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_17]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_18 :
    dirichletTermBox2 40 24 96 5 8 18 (ptBox (1413 / 100 : ℚ)) = tA 18 := by
  decide +kernel

theorem tA_mem_18 :
    (tA 18).contains (((18 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_18]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_19 :
    dirichletTermBox2 40 24 96 5 8 19 (ptBox (1413 / 100 : ℚ)) = tA 19 := by
  decide +kernel

theorem tA_mem_19 :
    (tA 19).contains (((19 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_19]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_20 :
    dirichletTermBox2 40 24 96 5 8 20 (ptBox (1413 / 100 : ℚ)) = tA 20 := by
  decide +kernel

theorem tA_mem_20 :
    (tA 20).contains (((20 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_20]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_21 :
    dirichletTermBox2 40 24 96 5 8 21 (ptBox (1413 / 100 : ℚ)) = tA 21 := by
  decide +kernel

theorem tA_mem_21 :
    (tA 21).contains (((21 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_21]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_22 :
    dirichletTermBox2 40 24 96 5 8 22 (ptBox (1413 / 100 : ℚ)) = tA 22 := by
  decide +kernel

theorem tA_mem_22 :
    (tA 22).contains (((22 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_22]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_23 :
    dirichletTermBox2 40 24 96 5 8 23 (ptBox (1413 / 100 : ℚ)) = tA 23 := by
  decide +kernel

theorem tA_mem_23 :
    (tA 23).contains (((23 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_23]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_24 :
    dirichletTermBox2 40 24 96 5 8 24 (ptBox (1413 / 100 : ℚ)) = tA 24 := by
  decide +kernel

theorem tA_mem_24 :
    (tA 24).contains (((24 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_24]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_25 :
    dirichletTermBox2 40 24 96 5 8 25 (ptBox (1413 / 100 : ℚ)) = tA 25 := by
  decide +kernel

theorem tA_mem_25 :
    (tA 25).contains (((25 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_25]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_26 :
    dirichletTermBox2 40 24 96 5 8 26 (ptBox (1413 / 100 : ℚ)) = tA 26 := by
  decide +kernel

theorem tA_mem_26 :
    (tA 26).contains (((26 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_26]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_27 :
    dirichletTermBox2 40 24 96 5 8 27 (ptBox (1413 / 100 : ℚ)) = tA 27 := by
  decide +kernel

theorem tA_mem_27 :
    (tA 27).contains (((27 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_27]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_28 :
    dirichletTermBox2 40 24 96 5 8 28 (ptBox (1413 / 100 : ℚ)) = tA 28 := by
  decide +kernel

theorem tA_mem_28 :
    (tA 28).contains (((28 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_28]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_29 :
    dirichletTermBox2 40 24 96 5 8 29 (ptBox (1413 / 100 : ℚ)) = tA 29 := by
  decide +kernel

theorem tA_mem_29 :
    (tA 29).contains (((29 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_29]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_eq_30 :
    dirichletTermBox2 40 24 96 5 8 30 (ptBox (1413 / 100 : ℚ)) = tA 30 := by
  decide +kernel

theorem tA_mem_30 :
    (tA 30).contains (((30 : ℕ) : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  rw [← tA_eq_30]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tA_mem : ∀ m < 31,
    (tA m).contains ((m : ℂ) ^ (-sOf (((1413 / 100 : ℚ) : ℚ) : ℝ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (sOf_ne_zero _))]
    exact contains_zero
  · exact tA_mem_1
  · exact tA_mem_2
  · exact tA_mem_3
  · exact tA_mem_4
  · exact tA_mem_5
  · exact tA_mem_6
  · exact tA_mem_7
  · exact tA_mem_8
  · exact tA_mem_9
  · exact tA_mem_10
  · exact tA_mem_11
  · exact tA_mem_12
  · exact tA_mem_13
  · exact tA_mem_14
  · exact tA_mem_15
  · exact tA_mem_16
  · exact tA_mem_17
  · exact tA_mem_18
  · exact tA_mem_19
  · exact tA_mem_20
  · exact tA_mem_21
  · exact tA_mem_22
  · exact tA_mem_23
  · exact tA_mem_24
  · exact tA_mem_25
  · exact tA_mem_26
  · exact tA_mem_27
  · exact tA_mem_28
  · exact tA_mem_29
  · exact tA_mem_30

/-- `c_30(s)` at `s = 1/2 + i · 1413/100`, exactly. -/
def cA : ComplexInterval := ComplexInterval.exact (613663909 / 1439329680 : ℚ) (-16642146167 / 7996276000 : ℚ)

/-- The remainder bound at `t = 1413/100`, rounded up. -/
def epsA : ℚ := (1091 / 5000000 : ℚ)

/-- Term boxes `m^(-s)` at `s = 1/2 + i · 707/50`, `1 ≤ m ≤ 30`. -/
def tB : ℕ → ComplexInterval
  | 1 => lit (19807040628548069999869962033 / 19807040628566084398385987584 : ℚ) (19807040628584098796902029455 / 19807040628566084398385987584 : ℚ)
      (-509447189848613879 / 19807040628566084398385987584 : ℚ) (509447189848613879 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 2 => lit (-52102418802217544929411817195 / 79228162514264337593543950336 : ℚ) (-52102418791318782370261627953 / 79228162514264337593543950336 : ℚ)
      (20588560488644666406399026943 / 79228162514264337593543950336 : ℚ) (20588560499573437056816994415 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 3 => lit (-45054976316221652535070984349 / 79228162514264337593543950336 : ℚ) (-11263744077328714113993511753 / 19807040628566084398385987584 : ℚ)
      (-3950201091065087846429853093 / 39614081257132168796771975168 : ℚ) (-7900402175227813652542631255 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 4 => lit (28913622984895495417012846499 / 79228162514264337593543950336 : ℚ) (28913622998293848857028606879 / 79228162514264337593543950336 : ℚ)
      (-3384887922142683280078172095 / 9903520314283042199192993792 : ℚ) (-13539551681863565463661458901 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 5 => lit (-12763974380104333091560810239 / 39614081257132168796771975168 : ℚ) (-6381987187773543870169723837 / 19807040628566084398385987584 : ℚ)
      (24571206302948865428536800967 / 79228162514264337593543950336 : ℚ) (24571206312072504565518433227 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 6 => lit (31682309334085611673573318869 / 79228162514264337593543950336 : ℚ) (31682309338167890308350463209 / 79228162514264337593543950336 : ℚ)
      (-3256336043819667195975183165 / 39614081257132168796771975168 : ℚ) (-6512672083551005607389813323 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 7 => lit (-21722757938796638947908139315 / 79228162514264337593543950336 : ℚ) (-21722757930357543254267192679 / 79228162514264337593543950336 : ℚ)
      (-20611904502752908545577289797 / 79228162514264337593543950336 : ℚ) (-5152976123579920220465894481 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 8 => lit (-5988716049416538909879488001 / 39614081257132168796771975168 : ℚ) (-2924177754446455226733853 / 19342813113834066795298816 : ℚ)
      (25321509374824247487262381591 / 79228162514264337593543950336 : ℚ) (25321509391449899420848355207 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 9 => lit (12416888598394929724876455061 / 39614081257132168796771975168 : ℚ) (12416888603051538850186663183 / 39614081257132168796771975168 : ℚ)
      (4492751334138960756849434427 / 39614081257132168796771975168 : ℚ) (2246375669396735794218237111 / 19807040628566084398385987584 : ℚ) (by norm_num) (by norm_num)
  | 10 => lit (10402640714621139047655451441 / 79228162514264337593543950336 : ℚ) (10402640727204111561923502501 / 79228162514264337593543950336 : ℚ)
      (-22792438216592829794968686439 / 79228162514264337593543950336 : ℚ) (-11396219102003354625558699801 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 11 => lit (-18998480136355880535815718399 / 79228162514264337593543950336 : ℚ) (-9499240062017313842229928017 / 39614081257132168796771975168 : ℚ)
      (-14481138257363592472740285749 / 79228162514264337593543950336 : ℚ) (-14481138245045928646571634397 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 12 => lit (-9571333971274056651496445741 / 39614081257132168796771975168 : ℚ) (-19142667931397086712552232971 / 79228162514264337593543950336 : ℚ)
      (12515992785131429803592227529 / 79228162514264337593543950336 : ℚ) (12515992796285793165851276487 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 13 => lit (1533900050281223339636314663 / 39614081257132168796771975168 : ℚ) (3067800110978245456195779985 / 79228162514264337593543950336 : ℚ)
      (21758735761288913011656695103 / 79228162514264337593543950336 : ℚ) (10879367885851872993230130895 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 14 => lit (9820861827136840558059829643 / 39614081257132168796771975168 : ℚ) (9820861830342796529043916381 / 39614081257132168796771975168 : ℚ)
      (7909936876045922188969444617 / 79228162514264337593543950336 : ℚ) (7909936882454279382381029425 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 15 => lit (8483621829692995201277964159 / 39614081257132168796771975168 : ℚ) (8483621833212180685937140323 / 39614081257132168796771975168 : ℚ)
      (-5713713582029962601006094325 / 39614081257132168796771975168 : ℚ) (-5713713578508806450375522777 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 16 => lit (648252788682980629325666073 / 39614081257132168796771975168 : ℚ) (648252795867362252736296913 / 39614081257132168796771975168 : ℚ)
      (-19764562530320137554833580861 / 79228162514264337593543950336 : ℚ) (-19764562515950812746370049819 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 17 => lit (-13673258724548789256947949009 / 79228162514264337593543950336 : ℚ) (-6836629356122336767097860843 / 39614081257132168796771975168 : ℚ)
      (-6750616170729548768231733105 / 39614081257132168796771975168 : ℚ) (-13501232329158283138096275001 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 18 => lit (-18666322414396136147158896733 / 79228162514264337593543950336 : ℚ) (-18666322404692843922810124981 / 79228162514264337593543950336 : ℚ)
      (272158908471728063839736421 / 39614081257132168796771975168 : ℚ) (544317826646968826909719155 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 19 => lit (-1593230976365015409721345515 / 9903520314283042199192993792 : ℚ) (-12745847798742496691553992307 / 79228162514264337593543950336 : ℚ)
      (6479142287466424986139725927 / 39614081257132168796771975168 : ℚ) (6479142293556639294200055881 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 20 => lit (-918098422434097187552906877 / 79228162514264337593543950336 : ℚ) (-918098410206275360187514415 / 79228162514264337593543950336 : ℚ)
      (17692150289068233650254562001 / 79228162514264337593543950336 : ℚ) (17692150301296325500845800765 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 21 => lit (10297802986743819629813747129 / 79228162514264337593543950336 : ℚ) (10297802997088473325891984835 / 79228162514264337593543950336 : ℚ)
      (13887579337057855464873473665 / 79228162514264337593543950336 : ℚ) (6943789673699870444561206687 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 22 => lit (16257004049898416571997203825 / 79228162514264337593543950336 : ℚ) (8128502028654862829492606717 / 39614081257132168796771975168 : ℚ)
      (2293067013907989318897706029 / 39614081257132168796771975168 : ℚ) (4586134035225301759076074693 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 23 => lit (7749097827035240068581143253 / 39614081257132168796771975168 : ℚ) (15498195661485835396075869609 / 79228162514264337593543950336 : ℚ)
      (-5720436884682049260137957953 / 79228162514264337593543950336 : ℚ) (-2860218438632182881705038353 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | 24 => lit (1167029821197964808984575009 / 9903520314283042199192993792 : ℚ) (9336238578705569731967353105 / 79228162514264337593543950336 : ℚ)
      (-13205322981596661566291477101 / 79228162514264337593543950336 : ℚ) (-13205322972472211215672897773 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 25 => lit (302493370775299921552278135 / 39614081257132168796771975168 : ℚ) (604986751294126187280806715 / 79228162514264337593543950336 : ℚ)
      (-15834079089307039768670138943 / 79228162514264337593543950336 : ℚ) (-15834079079563326575189763961 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 26 => lit (-3835888871954840377443492203 / 39614081257132168796771975168 : ℚ) (-7671777734611668975038908757 / 79228162514264337593543950336 : ℚ)
      (-13511876859547694243148558887 / 79228162514264337593543950336 : ℚ) (-211123075785184027314799233 / 1237940039285380274899124224 : ℚ) (by norm_num) (by norm_num)
  | 27 => lit (-13226309000949170124124903827 / 79228162514264337593543950336 : ℚ) (-13226308992948677144182405039 / 79228162514264337593543950336 : ℚ)
      (-7586171619248705895802188555 / 79228162514264337593543950336 : ℚ) (-7586171611250544906760376943 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 28 => lit (-14972397294536110035786693863 / 79228162514264337593543950336 : ℚ) (-14972397288371110704899637901 / 79228162514264337593543950336 : ℚ)
      (-97591919425428102254212389 / 79228162514264337593543950336 : ℚ) (-97591913260472389261558607 / 79228162514264337593543950336 : ℚ) (by norm_num) (by norm_num)
  | 29 => lit (-6491703971822442552708985645 / 39614081257132168796771975168 : ℚ) (-6491703968390205539153607123 / 39614081257132168796771975168 : ℚ)
      (1729936815850884553976292307 / 19807040628566084398385987584 : ℚ) (216242102195949910003092943 / 2475880078570760549798248448 : ℚ) (by norm_num) (by norm_num)
  | 30 => lit (-8188504433911391641142113715 / 79228162514264337593543950336 : ℚ) (-1023563053374373511520145439 / 9903520314283042199192993792 : ℚ)
      (5962070102381763385956261599 / 39614081257132168796771975168 : ℚ) (5962070105841239484579370171 / 39614081257132168796771975168 : ℚ) (by norm_num) (by norm_num)
  | _ => ComplexInterval.exact 0 0

theorem tB_eq_1 :
    dirichletTermBox2 40 24 96 1 8 1 (ptBox (707 / 50 : ℚ)) = tB 1 := by
  decide +kernel

theorem tB_mem_1 :
    (tB 1).contains (((1 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_1]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_2 :
    dirichletTermBox2 40 24 96 2 8 2 (ptBox (707 / 50 : ℚ)) = tB 2 := by
  decide +kernel

theorem tB_mem_2 :
    (tB 2).contains (((2 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_2]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_3 :
    dirichletTermBox2 40 24 96 2 8 3 (ptBox (707 / 50 : ℚ)) = tB 3 := by
  decide +kernel

theorem tB_mem_3 :
    (tB 3).contains (((3 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_3]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_4 :
    dirichletTermBox2 40 24 96 3 8 4 (ptBox (707 / 50 : ℚ)) = tB 4 := by
  decide +kernel

theorem tB_mem_4 :
    (tB 4).contains (((4 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_4]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_5 :
    dirichletTermBox2 40 24 96 3 8 5 (ptBox (707 / 50 : ℚ)) = tB 5 := by
  decide +kernel

theorem tB_mem_5 :
    (tB 5).contains (((5 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_5]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_6 :
    dirichletTermBox2 40 24 96 3 8 6 (ptBox (707 / 50 : ℚ)) = tB 6 := by
  decide +kernel

theorem tB_mem_6 :
    (tB 6).contains (((6 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_6]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_7 :
    dirichletTermBox2 40 24 96 3 8 7 (ptBox (707 / 50 : ℚ)) = tB 7 := by
  decide +kernel

theorem tB_mem_7 :
    (tB 7).contains (((7 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_7]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_8 :
    dirichletTermBox2 40 24 96 4 8 8 (ptBox (707 / 50 : ℚ)) = tB 8 := by
  decide +kernel

theorem tB_mem_8 :
    (tB 8).contains (((8 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_8]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_9 :
    dirichletTermBox2 40 24 96 4 8 9 (ptBox (707 / 50 : ℚ)) = tB 9 := by
  decide +kernel

theorem tB_mem_9 :
    (tB 9).contains (((9 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_9]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_10 :
    dirichletTermBox2 40 24 96 4 8 10 (ptBox (707 / 50 : ℚ)) = tB 10 := by
  decide +kernel

theorem tB_mem_10 :
    (tB 10).contains (((10 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_10]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_11 :
    dirichletTermBox2 40 24 96 4 8 11 (ptBox (707 / 50 : ℚ)) = tB 11 := by
  decide +kernel

theorem tB_mem_11 :
    (tB 11).contains (((11 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_11]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_12 :
    dirichletTermBox2 40 24 96 4 8 12 (ptBox (707 / 50 : ℚ)) = tB 12 := by
  decide +kernel

theorem tB_mem_12 :
    (tB 12).contains (((12 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_12]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_13 :
    dirichletTermBox2 40 24 96 4 8 13 (ptBox (707 / 50 : ℚ)) = tB 13 := by
  decide +kernel

theorem tB_mem_13 :
    (tB 13).contains (((13 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_13]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_14 :
    dirichletTermBox2 40 24 96 4 8 14 (ptBox (707 / 50 : ℚ)) = tB 14 := by
  decide +kernel

theorem tB_mem_14 :
    (tB 14).contains (((14 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_14]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_15 :
    dirichletTermBox2 40 24 96 4 8 15 (ptBox (707 / 50 : ℚ)) = tB 15 := by
  decide +kernel

theorem tB_mem_15 :
    (tB 15).contains (((15 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_15]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_16 :
    dirichletTermBox2 40 24 96 5 8 16 (ptBox (707 / 50 : ℚ)) = tB 16 := by
  decide +kernel

theorem tB_mem_16 :
    (tB 16).contains (((16 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_16]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_17 :
    dirichletTermBox2 40 24 96 5 8 17 (ptBox (707 / 50 : ℚ)) = tB 17 := by
  decide +kernel

theorem tB_mem_17 :
    (tB 17).contains (((17 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_17]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_18 :
    dirichletTermBox2 40 24 96 5 8 18 (ptBox (707 / 50 : ℚ)) = tB 18 := by
  decide +kernel

theorem tB_mem_18 :
    (tB 18).contains (((18 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_18]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_19 :
    dirichletTermBox2 40 24 96 5 8 19 (ptBox (707 / 50 : ℚ)) = tB 19 := by
  decide +kernel

theorem tB_mem_19 :
    (tB 19).contains (((19 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_19]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_20 :
    dirichletTermBox2 40 24 96 5 8 20 (ptBox (707 / 50 : ℚ)) = tB 20 := by
  decide +kernel

theorem tB_mem_20 :
    (tB 20).contains (((20 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_20]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_21 :
    dirichletTermBox2 40 24 96 5 8 21 (ptBox (707 / 50 : ℚ)) = tB 21 := by
  decide +kernel

theorem tB_mem_21 :
    (tB 21).contains (((21 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_21]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_22 :
    dirichletTermBox2 40 24 96 5 8 22 (ptBox (707 / 50 : ℚ)) = tB 22 := by
  decide +kernel

theorem tB_mem_22 :
    (tB 22).contains (((22 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_22]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_23 :
    dirichletTermBox2 40 24 96 5 8 23 (ptBox (707 / 50 : ℚ)) = tB 23 := by
  decide +kernel

theorem tB_mem_23 :
    (tB 23).contains (((23 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_23]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_24 :
    dirichletTermBox2 40 24 96 5 8 24 (ptBox (707 / 50 : ℚ)) = tB 24 := by
  decide +kernel

theorem tB_mem_24 :
    (tB 24).contains (((24 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_24]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_25 :
    dirichletTermBox2 40 24 96 5 8 25 (ptBox (707 / 50 : ℚ)) = tB 25 := by
  decide +kernel

theorem tB_mem_25 :
    (tB 25).contains (((25 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_25]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_26 :
    dirichletTermBox2 40 24 96 5 8 26 (ptBox (707 / 50 : ℚ)) = tB 26 := by
  decide +kernel

theorem tB_mem_26 :
    (tB 26).contains (((26 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_26]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_27 :
    dirichletTermBox2 40 24 96 5 8 27 (ptBox (707 / 50 : ℚ)) = tB 27 := by
  decide +kernel

theorem tB_mem_27 :
    (tB 27).contains (((27 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_27]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_28 :
    dirichletTermBox2 40 24 96 5 8 28 (ptBox (707 / 50 : ℚ)) = tB 28 := by
  decide +kernel

theorem tB_mem_28 :
    (tB 28).contains (((28 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_28]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_29 :
    dirichletTermBox2 40 24 96 5 8 29 (ptBox (707 / 50 : ℚ)) = tB 29 := by
  decide +kernel

theorem tB_mem_29 :
    (tB 29).contains (((29 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_29]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_eq_30 :
    dirichletTermBox2 40 24 96 5 8 30 (ptBox (707 / 50 : ℚ)) = tB 30 := by
  decide +kernel

theorem tB_mem_30 :
    (tB 30).contains (((30 : ℕ) : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  rw [← tB_eq_30]
  exact contains_dirichletTermBox2 (by norm_num) (by norm_num) (by norm_num)
    (ptBox_contains _) (by norm_num) (by norm_num) (by decide +kernel)

theorem tB_mem : ∀ m < 31,
    (tB m).contains ((m : ℂ) ^ (-sOf (((707 / 50 : ℚ) : ℚ) : ℝ))) := by
  intro m hm
  interval_cases m
  · rw [Nat.cast_zero, zero_cpow (neg_ne_zero.mpr (sOf_ne_zero _))]
    exact contains_zero
  · exact tB_mem_1
  · exact tB_mem_2
  · exact tB_mem_3
  · exact tB_mem_4
  · exact tB_mem_5
  · exact tB_mem_6
  · exact tB_mem_7
  · exact tB_mem_8
  · exact tB_mem_9
  · exact tB_mem_10
  · exact tB_mem_11
  · exact tB_mem_12
  · exact tB_mem_13
  · exact tB_mem_14
  · exact tB_mem_15
  · exact tB_mem_16
  · exact tB_mem_17
  · exact tB_mem_18
  · exact tB_mem_19
  · exact tB_mem_20
  · exact tB_mem_21
  · exact tB_mem_22
  · exact tB_mem_23
  · exact tB_mem_24
  · exact tB_mem_25
  · exact tB_mem_26
  · exact tB_mem_27
  · exact tB_mem_28
  · exact tB_mem_29
  · exact tB_mem_30

/-- `c_30(s)` at `s = 1/2 + i · 707/50`, exactly. -/
def cB : ComplexInterval := ComplexInterval.exact (76835557 / 180170640 : ℚ) (-9367582441 / 4504266000 : ℚ)

/-- The remainder bound at `t = 707/50`, rounded up. -/
def epsB : ℚ := (547 / 2500000 : ℚ)

end HardyFirstZero

end ZetaCertificateFile45

/- Source module HardyFirstZero.FirstZero. -/
section ZetaCertificateFile46

/-!
# A zero of zeta on the critical line between 14.13 and 14.14 (hunt `hardy_first_zero`)

The assembly. `Boxes.lean` encloses every term `m^{-s}`, `1 ≤ m ≤ 30`, at the two
endpoints in a kernel-checked rational rectangle; `main_eq` regroups the order-4
main term around `30^{-s}`; `em30_bound` bounds the remainder; the rectangles,
inflated by that bound, contain `ζ(1/2 + 14.13i)` and `ζ(1/2 + 14.14i)`; one interval
product shows `Re(ζ_a · conj ζ_b) < 0`; and `first_zero_on_line_of_zeta_product`
(`Phase.lean`, which also carries the phase lemma) turns that into the zero.
-/

open Complex Finset ZetaLean ZetaLean.ComplexInterval
open scoped ComplexConjugate

namespace HardyFirstZero

set_option maxRecDepth 100000

/-- The rectangle for the order-4 main term at `t = 1413/100`. -/
def MA : ComplexInterval := (sumBoxes tA 30).add ((tA 30).mul cA)

/-- The rectangle for the order-4 main term at `t = 707/50`. -/
def MB : ComplexInterval := (sumBoxes tB 30).add ((tB 30).mul cB)

lemma cA_mem : cA.contains (((30 : ℕ) : ℂ) / (sOf ((1413 / 100 : ℚ) : ℝ) - 1) + 1 / 2
    + sOf ((1413 / 100 : ℚ) : ℝ) / (12 * ((30 : ℕ) : ℂ))) := by
  have h := contains_exact (613663909 / 1439329680 : ℚ) (-16642146167 / 7996276000 : ℚ)
  unfold cA
  convert h using 1
  apply Complex.ext <;>
    simp [sOf, Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num

lemma cB_mem : cB.contains (((30 : ℕ) : ℂ) / (sOf ((707 / 50 : ℚ) : ℝ) - 1) + 1 / 2
    + sOf ((707 / 50 : ℚ) : ℝ) / (12 * ((30 : ℕ) : ℂ))) := by
  have h := contains_exact (76835557 / 180170640 : ℚ) (-9367582441 / 4504266000 : ℚ)
  unfold cB
  convert h using 1
  apply Complex.ext <;>
    simp [sOf, Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num

/-- `ζ(1/2 + 14.13i)` lies in `MA` inflated by `epsA`. -/
theorem zetaA_mem : (MA.inflate epsA).contains (riemannZeta (sOf ((1413 / 100 : ℚ) : ℝ))) := by
  set s := sOf ((1413 / 100 : ℚ) : ℝ)
  have hM : MA.contains (∑ i ∈ range 30, (i : ℂ) ^ (-s) + ((30 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
      + ((30 : ℕ) : ℂ) ^ (-s) / 2 + s / 12 * ((30 : ℕ) : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by norm_num)]
    exact contains_add (contains_sumBoxes fun m hm => tA_mem m (by omega))
      (contains_mul (tA_mem 30 (by norm_num)) cA_mem)
  refine contains_inflate hM ((em30_bound (T := 1413 / 100) (by norm_num) (by norm_num)).trans ?_)
  simp only [epsA]
  norm_num

/-- `ζ(1/2 + 14.14i)` lies in `MB` inflated by `epsB`. -/
theorem zetaB_mem : (MB.inflate epsB).contains (riemannZeta (sOf ((707 / 50 : ℚ) : ℝ))) := by
  set s := sOf ((707 / 50 : ℚ) : ℝ)
  have hM : MB.contains (∑ i ∈ range 30, (i : ℂ) ^ (-s) + ((30 : ℕ) : ℂ) ^ (1 - s) / (s - 1)
      + ((30 : ℕ) : ℂ) ^ (-s) / 2 + s / 12 * ((30 : ℕ) : ℂ) ^ (-s - 1)) := by
    rw [main_eq s (by norm_num)]
    exact contains_add (contains_sumBoxes fun m hm => tB_mem m (by omega))
      (contains_mul (tB_mem 30 (by norm_num)) cB_mem)
  refine contains_inflate hM ((em30_bound (T := 707 / 50) (by norm_num) (by norm_num)).trans ?_)
  simp only [epsB]
  norm_num

/-- The interval product decides the sign: its upper end is negative. -/
theorem product_hi_neg :
    (((MA.inflate epsA).re.mul (MB.inflate epsB).re).add
      ((MA.inflate epsA).im.mul (MB.inflate epsB).im)).hi < 0 := by
  decide +kernel

/-- **`hX` at the planned endpoints**: `Re(ζ(1/2 + 14.13i) · conj ζ(1/2 + 14.14i)) < 0`. -/
theorem zeta_product_re_neg :
    (riemannZeta (sOf (1413 / 100)) * conj (riemannZeta (sOf (707 / 50)))).re < 0 := by
  have ha : ((1413 / 100 : ℚ) : ℝ) = 1413 / 100 := by norm_num
  have hb : ((707 / 50 : ℚ) : ℝ) = 707 / 50 := by norm_num
  have hA := zetaA_mem
  have hB := zetaB_mem
  rw [ha] at hA
  rw [hb] at hB
  set z := riemannZeta (sOf (1413 / 100))
  set w := riemannZeta (sOf (707 / 50))
  have hre : (z * conj w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re]
  have hc := Interval.contains_add (Interval.contains_mul hA.1 hB.1)
    (Interval.contains_mul hA.2 hB.2)
  rw [hre]
  have hneg : ((((MA.inflate epsA).re.mul (MB.inflate epsB).re).add
      ((MA.inflate epsA).im.mul (MB.inflate epsB).im)).hi : ℝ) < 0 := by
    exact_mod_cast product_hi_neg
  exact lt_of_le_of_lt hc.2 hneg

/-- `ζ` has a zero `1/2 + it` with `14.13 < t < 14.14`. No minimality is asserted. -/
theorem first_zero_on_line :
    ∃ t ∈ Set.Ioo (1413 / 100 : ℝ) (707 / 50), riemannZeta (1 / 2 + t * I) = 0 :=
  first_zero_on_line_of_zeta_product zeta_product_re_neg

end HardyFirstZero

end ZetaCertificateFile46

/- Source module RHHeight.MainTwenty. -/
section ZetaCertificateFile47

open Complex MeasureTheory

namespace CrowdSharpLowZeta

open RHHeight.GammaSide

private theorem gamma_integral_le_at_twenty : (∫ t in (3 : ℝ)..20, Zeta23.mu t) ≤ 193 / 100 := by
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlog : Real.log (1601 / 16) ≤ (927 / 200 : ℝ) := by
    rw [show (1601 / 16 : ℝ) = 2 ^ (7 : ℕ) * (1601 / 2048) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1601 / 2048)]
  have hprim : 2 * Real.pi * (muPrim 20 - muPrim 3) =
      10 * Real.log (1601 / 16) - 3 / 2 * Real.log (37 / 16) - 17 -
      (1 / 2) * (Real.arctan 40 - Real.arctan 6) - 17 * Real.log Real.pi := by
    unfold muPrim
    field_simp [hπ.ne']
    norm_num
    ring
  have harp : Real.arctan 6 ≤ Real.arctan 40 := Real.arctan_mono (by norm_num)
  have hhi := (abs_le.mp (abs_integral_mu_sub_le (T₁ := 3) (T₂ := 20) (by norm_num) (by norm_num))).2
  have hh := mul_le_mul_of_nonneg_left hhi h2π.le
  have herr : 2 * Real.pi * (6 / Real.pi * (1 / 3 - 1 / 20)) = (17 / 5 : ℝ) := by
    field_simp [hπ.ne']
    norm_num
  refine le_of_mul_le_mul_left ?_ h2π
  nlinarith only [hh, herr, hprim, hlog, log_37_div_16_mem.1, log_pi_mem.1, harp, Real.pi_gt_d2]

private theorem count_through_twenty : Zeta23.Ncount 3 20 ≤ 1 := by
  have hcount : (Zeta23.Ncount 3 20 : ℝ) = (∫ t in (3 : ℝ)..20, Zeta23.mu t) +
      ((riemannZeta (1 / 2 + (20 : ℂ) * I)).arg -
        (riemannZeta (1 / 2 + (3 : ℂ) * I)).arg) / Real.pi := by
    simpa only [Complex.ofReal_ofNat] using RHHeight.exact_argument 3 20
      (by norm_num) (by norm_num) RHHeight.re_zeta_pos_bottom RHHeight.re_zeta_pos_twenty
  have htop : (riemannZeta (1 / 2 + (20 : ℂ) * I)).arg ≤ 0 := by
    simpa [RHHeight.Legs.ptQ] using RHHeight.Legs.Arg20.arg_bounds.2
  have hbottom := RHHeight.arg_zeta_bottom.1
  have harg : ((riemannZeta (1 / 2 + (20 : ℂ) * I)).arg -
      (riemannZeta (1 / 2 + (3 : ℂ) * I)).arg) / Real.pi ≤ (1 / 15 : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [htop, hbottom, Real.pi_gt_three]
  have hlt : (Zeta23.Ncount 3 20 : ℝ) < 2 :=
    by linarith only [hcount, gamma_integral_le_at_twenty, harg]
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem strip_zeros_below_twenty : ∃ z : ℂ, 1413 / 100 < z.im ∧
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → 0 < s.im → s.im ≤ 20 → s = z := by
  classical
  obtain ⟨t, ⟨htlo, hthi⟩, hzt⟩ := HardyFirstZero.first_zero_on_line
  let z : ℂ := 1 / 2 + (t : ℂ) * I
  have he : z.im = t := by norm_num [z, Complex.mul_im]
  have hzmem : z ∈ Zeta23.zerosIn 3 20 := by
    refine ⟨⟨hzt, ?_, ?_⟩, ?_, ?_⟩
    · norm_num [z, Complex.mul_re]
    · norm_num [z, Complex.mul_re]
    · rw [he]
      linarith only [htlo]
    · rw [he]
      linarith only [hthi]
  let S : Finset ℂ := {z}
  have hmem := RHHeight.mem_and_simple_of_Ncount_le S (fun w hw =>
    (Finset.mem_singleton.mp hw).symm ▸ hzmem) (Finset.card_singleton z) count_through_twenty
  refine ⟨z, by simpa [z, Complex.mul_im] using htlo, fun s hz h0 h1 hpos hhi => ?_⟩
  have hlow : 3 < s.im := by_contra fun hh => RHHeight.riemannZeta_ne_zero_of_im_le_three h0 h1 hpos
    (le_of_not_gt hh) hz
  exact Finset.mem_singleton.mp (hmem s ⟨⟨hz, h0, h1⟩, hlow, hhi⟩).1

end CrowdSharpLowZeta

end ZetaCertificateFile47

namespace CrowdSharpLowZeta

theorem zero_free_to_1413 {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hpos : 0 < s.im)
    (hheight : s.im ≤ 1413 / 100) : riemannZeta s ≠ 0 := by
  obtain ⟨z, hz, huniq⟩ := strip_zeros_below_twenty
  intro hs
  have heq := huniq s hs h0 h1 hpos (hheight.trans (by norm_num))
  rw [heq] at hheight
  exact (not_lt_of_ge hheight) hz

theorem card_zeros_at_most_one (Z : Finset ℂ)
    (hZ : ∀ s ∈ Z, riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ 20) : Z.card ≤ 1 := by
  classical
  obtain ⟨z, _, huniq⟩ := strip_zeros_below_twenty
  have hs : Z ⊆ {z} := fun s hs => by
    obtain ⟨hz, h0, h1, hpos, h20⟩ := hZ s hs
    exact Finset.mem_singleton.mpr (huniq s hz h0 h1 hpos h20)
  simpa using Finset.card_le_card hs

#print axioms zero_free_to_1413
#print axioms card_zeros_at_most_one

end CrowdSharpLowZeta

namespace SharpBounds

open scoped ComplexConjugate

/-- Airtight Mathlib-bound spec: zero-free rectangle for the Riemann zeta function up to height `H`.
    `ζ(s) ≠ 0` for all `s ∈ ℂ` with `0 < s.re < 1` and `|s.im| ≤ H`
    (first zero is at `γ₁ ≈ 14.134725`, so `H = 14` is clean and sharp up to `14.1347`). -/
def B24RiemannSiegelZeroFreeT14Bound (H : ℝ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → |s.im| ≤ H → riemannZeta s ≠ 0

theorem target_bound : B24RiemannSiegelZeroFreeT14Bound (1413 / 100) := by
  intro s h0 h1 ht
  by_cases hp : 0 < s.im
  · exact CrowdSharpLowZeta.zero_free_to_1413 h0 h1 hp ((le_abs_self _).trans ht)
  by_cases hn : s.im < 0
  · have hpos : 0 < (conj s).im := by simpa only [Complex.conj_im, neg_pos] using hn
    have htop : (conj s).im ≤ 1413 / 100 := by rw [Complex.conj_im, ← abs_of_neg hn]; exact ht
    have h0' : 0 < (conj s).re := by simpa only [Complex.conj_re] using h0
    have h1' : (conj s).re < 1 := by simpa only [Complex.conj_re] using h1
    intro hz
    exact CrowdSharpLowZeta.zero_free_to_1413 h0' h1' hpos htop (by rw [riemannZeta_conj, hz, map_zero])
  exact RHHeight.riemannZeta_ne_zero_of_im_le_three_closed h0 h1 (by linarith) (by linarith)

#print axioms target_bound

end SharpBounds
