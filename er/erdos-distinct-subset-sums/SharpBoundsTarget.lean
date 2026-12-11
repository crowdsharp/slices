import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

set_option maxHeartbeats 400000

/- Flattened and adapted from MyTH-zyxeon's formal-conjectures fork at 362eed1a8864d142ae65f51af7981a7c7530956e, FormalConjectures/Scratch/{DssReduction,HarperBridge,HarperCompression}.lean (Apache 2.0). Removed scratch examples, added exact imports, and adapted to the locked predicate and Lean 4.36.0.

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

open Filter
open scoped Topology Real

namespace Erdos1Scratch

/-- Local copy of upstream `Erdos1.IsSumDistinctSet` (defeq), to avoid the heavy
`ProblemImports` aggregate during iteration. Ported back to `1.lean` at PR time. -/
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
    A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

/-- The exact DFX21 combinatorial bound `N ≥ C(|A|, ⌊|A|/2⌋)` (Harper-conditional; Lemma B). -/
def ExactBound : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), IsSumDistinctSet A N → A.Nonempty →
    (A.card).choose (A.card / 2) ≤ N

/-- Stage 1 (factorial expansion, Stirling-free): `centralBinom m = (2m)! / (m!)²` over ℝ. -/
theorem centralBinom_factorial_eq (m : ℕ) :
    (m.centralBinom : ℝ)
      = (Nat.factorial (2 * m) : ℝ) / ((Nat.factorial m : ℝ) * (Nat.factorial m : ℝ)) := by
  have hle : m ≤ 2 * m := by omega
  have h : (2 * m).choose m * Nat.factorial m * Nat.factorial m = Nat.factorial (2 * m) := by
    have hh := Nat.choose_mul_factorial_mul_factorial hle
    rwa [show 2 * m - m = m by omega] at hh
  have hcb : (m.centralBinom : ℝ) = ((2 * m).choose m : ℝ) := rfl
  rw [hcb, eq_div_iff (by positivity)]
  have hR : ((2 * m).choose m : ℝ) * (Nat.factorial m : ℝ) * (Nat.factorial m : ℝ)
      = (Nat.factorial (2 * m) : ℝ) := by exact_mod_cast h
  rw [← hR]; ring

/-- Stage 2-i: `stirlingSeq` along the even subsequence `m ↦ 2m` converges to `√π`
(application of `Stirling.tendsto_stirlingSeq_sqrt_pi` to the `2*m` subsequence,
via `tendsto_atTop_mono` on `n ≤ 2n`). -/
theorem stirlingSeq_two_mul_tendsto :
    Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) atTop (𝓝 (Real.sqrt π)) := by
  have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  simpa [Function.comp_def] using Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2

/-- Stage 2-ii: the Stirling-sequence ratio `stirlingSeq (2m) / (stirlingSeq m)² → √π/π = 1/√π`
(numerator: stage 2-i; denominator: `tendsto_stirlingSeq_sqrt_pi` squared, `(√π)² = π ≠ 0`). -/
theorem stirlingSeq_ratio_tendsto :
    Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2)
      atTop (𝓝 (1 / Real.sqrt π)) := by
  have hden : Tendsto (fun m : ℕ => Stirling.stirlingSeq m ^ 2) atTop
      (𝓝 (Real.sqrt π ^ 2)) := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
  have hne : Real.sqrt π ^ 2 ≠ 0 := by
    rw [Real.sq_sqrt Real.pi_pos.le]; exact Real.pi_ne_zero
  have hdiv := stirlingSeq_two_mul_tendsto.div hden hne
  have hval : Real.sqrt π / Real.sqrt π ^ 2 = 1 / Real.sqrt π := by
    have h0 : Real.sqrt π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp
  rwa [hval] at hdiv

/-- Stage 2-iii (identity, `m ≥ 1`): the Stirling-sequence ratio *equals* the normalized
central-binomial term: `stirlingSeq (2m) / (stirlingSeq m)² = centralBinom m · √m / 4^m`.
All exponents are ℕ-powers.  Explicit nonzeros: `√m > 0`, `m! ≠ 0`, `(m/e)^m > 0`, `4^m ≠ 0`. -/
theorem stirlingSeq_ratio_eq {m : ℕ} (hm : 1 ≤ m) :
    Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m ^ 2
      = (m.centralBinom : ℝ) * Real.sqrt m / 4 ^ m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqm : Real.sqrt m ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm0)
  have hfac : ((Nat.factorial m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos m).ne'
  have hP : (((m : ℝ) / Real.exp 1) ^ m) ≠ 0 := by positivity
  have h4m : ((4 : ℝ) ^ m) ≠ 0 := by positivity
  have h2m : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
  have h1 : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt m := by
    push_cast
    rw [show (2 : ℝ) * (2 * (m : ℝ)) = 4 * m by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  have h2 : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m)
      = 4 ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    push_cast
    rw [show 2 * (m : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by ring, mul_pow,
      show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num,
      ← pow_mul, mul_comm m 2]
  have hnum : Stirling.stirlingSeq (2 * m)
      = ((Nat.factorial (2 * m) : ℕ) : ℝ)
        / (2 * Real.sqrt m * (4 ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2)) := by
    simp only [Stirling.stirlingSeq]
    rw [h1, h2]
  have hden : Stirling.stirlingSeq m ^ 2
      = ((Nat.factorial m : ℕ) : ℝ) ^ 2
        / (2 * (m : ℝ) * (((m : ℝ) / Real.exp 1) ^ m) ^ 2) := by
    simp only [Stirling.stirlingSeq]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
  rw [hnum, hden, centralBinom_factorial_eq]
  field_simp
  rw [Real.sq_sqrt hm0.le]

/-- Stirling core (even) — CRUX stage 2 COMPLETE: `centralBinom m · √(π m) / 4^m → 1`, i.e.
`C(2m,m) ~ 4^m/√(πm)`.  Assembly: 2-ii ratio limit × √π, transported along the 2-iii
identity via `eventually_ge_atTop 1` + `Tendsto.congr'` (no reliance on `m = 0` behavior). -/
theorem centralBinom_asymp :
    Tendsto (fun m : ℕ => (m.centralBinom : ℝ) * Real.sqrt (π * m) / 4 ^ m) atTop (𝓝 1) := by
  have hlim := stirlingSeq_ratio_tendsto.const_mul (Real.sqrt π)
  have hone : Real.sqrt π * (1 / Real.sqrt π) = 1 := by
    have h0 : Real.sqrt π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp
  rw [hone] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [stirlingSeq_ratio_eq hm, Real.sqrt_mul Real.pi_pos.le]
  ring

/-- Even case: `C(2m, m)·√(2m) / 2^(2m) → √(2/π)`  (from `centralBinom_asymp`;
note `C(2m,m) = centralBinom m`, `⌊2m/2⌋ = m`). -/
theorem middleBinom_even :
    Tendsto (fun m : ℕ => ((2 * m).choose m : ℝ) * Real.sqrt (2 * m) / 2 ^ (2 * m)) atTop
      (𝓝 (Real.sqrt (2 / π))) := by
  have key : (fun m : ℕ => ((2 * m).choose m : ℝ) * Real.sqrt (2 * m) / 2 ^ (2 * m))
      = (fun m : ℕ => ((m.centralBinom : ℝ) * Real.sqrt (π * m) / 4 ^ m)
          * Real.sqrt (2 / π)) := by
    funext m
    have hcb : ((2 * m).choose m : ℝ) = (m.centralBinom : ℝ) := rfl
    have hpow : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
    have hsqrt : Real.sqrt (2 * m) = Real.sqrt (π * m) * Real.sqrt (2 / π) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hcb, hpow, hsqrt]; ring
  rw [key]
  simpa using centralBinom_asymp.mul_const (Real.sqrt (2 / π))

/-- Odd case: `C(2m+1, m)·√(2m+1) / 2^(2m+1) → √(2/π)`.
Decomposition (per review): odd term = even term × `(2m+1)/(2m+2)` × `√((2m+1)/(2m))`,
both correction factors → 1.  ℕ bridge: `(2m+1)·C(2m,m) = C(2m+1,m)·(m+1)`
(`Nat.succ_mul_choose_eq` + `Nat.choose_symm`).  `m ≥ 1` handled via `eventually_ge_atTop`. -/
theorem middleBinom_odd :
    Tendsto (fun m : ℕ => ((2 * m + 1).choose m : ℝ) * Real.sqrt (2 * m + 1) / 2 ^ (2 * m + 1))
      atTop (𝓝 (Real.sqrt (2 / π))) := by
  -- ℕ-level atTop growth of 2m and 2m+2
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  have h2m2 : Tendsto (fun m : ℕ => 2 * m + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id_eq]; omega) tendsto_id
  -- correction factor 1: (2m+1)/(2m+2) → 1
  have hA : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * m + 2)) atTop (𝓝 1) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h2m2).const_sub 1
    simp only [sub_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp_def]
    have hne : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  -- correction factor 2: √((2m+1)/(2m)) → 1  (m ≥ 1 for the inner ratio)
  have hB0 : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / (2 * m)) atTop (𝓝 1) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h2m).const_add 1
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp only [Function.comp_def]
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hne : 2 * (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hB : Tendsto (fun m : ℕ => Real.sqrt ((2 * (m : ℝ) + 1) / (2 * m))) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hB0
    simpa [Function.comp_def, Real.sqrt_one] using h
  -- assemble: even × corrections, transported along the eventual identity
  have hF := hA.mul hB
  rw [mul_one] at hF
  have hlim := middleBinom_even.mul hF
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs2m : Real.sqrt (2 * (m : ℝ)) ≠ 0 := by positivity
  have hne2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
  have hpow : ((2 : ℝ) ^ (2 * m)) ≠ 0 := by positivity
  -- exact ℕ bridge: (2m+1)·C(2m,m) = C(2m+1,m)·(m+1)
  have hkeyN : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
    have h1 := Nat.add_one_mul_choose_eq (2 * m) m
    have h2 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have h3 := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
      rw [show 2 * m + 1 - (m + 1) = m by omega] at h3
      exact h3.symm
    rw [h2] at h1
    exact h1
  have hkey : (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℕ) : ℝ)
      = (((2 * m + 1).choose m : ℕ) : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hkeyN
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1), pow_succ]
  field_simp
  linear_combination hkey

/-- CRUX (complete). Combine even/odd subsequences into the full limit
`C(n, ⌊n/2⌋)·√n / 2^n → √(2/π)`.  ε-argument via `Metric.tendsto_atTop`: pick the
even/odd thresholds `N₁`, `N₂`, then any `n ≥ 2N₁ + 2N₂ + 2` lands in one of the two
proven subsequences (`Nat.even_or_odd`, index bookkeeping `⌊n/2⌋ ↔ m` by `omega`). -/
theorem middleBinom_tendsto :
    Tendsto (fun n : ℕ => (n.choose (n / 2) : ℝ) * Real.sqrt n / 2 ^ n) atTop
      (𝓝 (Real.sqrt (2 / π))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp middleBinom_even ε hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp middleBinom_odd ε hε
  refine ⟨2 * N₁ + 2 * N₂ + 2, fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- even: n = m + m
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega]
    have h := hN₁ m (by omega)
    simpa using h
  · -- odd: n = 2m + 1
    rw [show (2 * m + 1) / 2 = m by omega]
    have h := hN₂ m (by omega)
    simpa using h

/-- Lemma A (Stirling glue, Harper-free): the exact binomial bound `ExactBound`
implies the asymptotic `√(2/π)` lower bound `lb_strong`.
Witness: `o n := √(2/π) - C(n,⌊n/2⌋)·√n / 2^n` (→ 0 by `middleBinom_tendsto`, hence `=o[atTop] 1`);
then `(√(2/π) - o n)·2^n/√n = C(n,⌊n/2⌋) ≤ N`. -/
theorem lb_strong_of_exactBound (h : ExactBound) :
    ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
      ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
        (Real.sqrt (2 / π) - o A.card) * 2 ^ A.card / (A.card : ℝ).sqrt ≤ N := by
  refine ⟨fun n => Real.sqrt (2 / π)
      - (n.choose (n / 2) : ℝ) * Real.sqrt n / 2 ^ n, ?_, ?_⟩
  · -- o →o 1  (from o → 0, via middleBinom_tendsto)
    have h0 : Tendsto (fun n : ℕ => Real.sqrt (2 / π)
        - (n.choose (n / 2) : ℝ) * Real.sqrt n / 2 ^ n) atTop (𝓝 0) := by
      have := middleBinom_tendsto.const_sub (Real.sqrt (2 / π))
      simpa using this
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr h0
  · intro N A hA
    dsimp only
    rcases Nat.eq_zero_or_pos A.card with hc | hc
    · rw [hc]; simp
    · have hne : A.Nonempty := Finset.card_pos.mp hc
      have hbound := h N A hA hne
      have hs : 0 < Real.sqrt (A.card : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc)
      have h2 : (2 : ℝ) ^ A.card ≠ 0 := by positivity
      have lhs_eq :
          (Real.sqrt (2 / π) - (Real.sqrt (2 / π)
            - (A.card.choose (A.card / 2) : ℝ) * Real.sqrt A.card / 2 ^ A.card))
            * 2 ^ A.card / Real.sqrt (A.card : ℝ)
            = (A.card.choose (A.card / 2) : ℝ) := by
        rw [show (Real.sqrt (2 / π) - (Real.sqrt (2 / π)
            - (A.card.choose (A.card / 2) : ℝ) * Real.sqrt A.card / 2 ^ A.card))
            = (A.card.choose (A.card / 2) : ℝ) * Real.sqrt A.card / 2 ^ A.card from by ring]
        field_simp
      rw [lhs_eq]
      exact_mod_cast hbound

end Erdos1Scratch

open Filter Finset
open scoped Topology Real

namespace Erdos1Scratch

variable {n : ℕ}

/-- Outer vertex boundary of a set family in the hypercube `Finset (Fin n)`:
elements outside `ℱ` at symmetric-difference distance exactly 1 from `ℱ`. -/
def vertexBoundary (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  {T ∈ Finset.univ | T ∉ ℱ ∧ ∃ S ∈ ℱ, (symmDiff T S).card = 1}

/-- Half-cube Harper (the ONLY Harper input DFX21 needs; `1 ≤ n` guard per F1 —
the statement is false at `n = 0`, where `ℱ = {∅}` has full size `2^(0-1) = 1`
but empty boundary while `0.choose 0 = 1`). -/
def HarperHalf : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ ℱ : Finset (Finset (Fin n)),
    ℱ.card = 2 ^ (n - 1) → n.choose (n / 2) ≤ (vertexBoundary ℱ).card

/-- The subset-sum function transported to `Fin A.card` (F2 transport). -/
def subsetSum (A : Finset ℕ) (S : Finset (Fin A.card)) : ℕ :=
  ∑ i ∈ S, ((A.orderIsoOfFin rfl i : A) : ℕ)

/-- The half family `ℱ_A = {S : 2·(subset sum of S) < total}` (strict: equality is
impossible for a sum-distinct `A`, see `halfFamily_card`). -/
def halfFamily (A : Finset ℕ) : Finset (Finset (Fin A.card)) :=
  {S ∈ Finset.univ | 2 * subsetSum A S < ∑ a ∈ A, a}

/-- The enumeration `Fin A.card → ℕ` underlying `subsetSum` is injective. -/
private lemma enum_injective (A : Finset ℕ) :
    Function.Injective fun i : Fin A.card => ((A.orderIsoOfFin rfl i : A) : ℕ) :=
  fun _ _ h => (A.orderIsoOfFin rfl).injective (Subtype.val_injective h)

/-- `subsetSum` is the plain sum of the image subset of `A`. -/
private lemma subsetSum_eq_image_sum (A : Finset ℕ) (S : Finset (Fin A.card)) :
    subsetSum A S
      = (S.image fun i => ((A.orderIsoOfFin rfl i : A) : ℕ)).sum id := by
  simp only [subsetSum]
  exact (Finset.sum_image (f := id) fun i _ j _ h => enum_injective A h).symm

/-- Sum-distinctness transports to injectivity of `subsetSum` (F2 transport, injective leg). -/
private lemma subsetSum_injective {N : ℕ} {A : Finset ℕ} (hA : IsSumDistinctSet A N) :
    Function.Injective (subsetSum A) := by
  intro S T hST
  have hmem : ∀ U : Finset (Fin A.card),
      (U.image fun i => ((A.orderIsoOfFin rfl i : A) : ℕ)) ∈ A.powerset := by
    intro U
    exact Finset.mem_powerset.mpr fun x hx => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (A.orderIsoOfFin rfl i).2
  rw [subsetSum_eq_image_sum, subsetSum_eq_image_sum] at hST
  have := hA.2 (a₁ := ⟨_, hmem S⟩) (a₂ := ⟨_, hmem T⟩) hST
  have himg := Subtype.ext_iff.mp this
  exact Finset.image_injective (enum_injective A) himg

/-- The full-cube subset sum is the total sum of `A`. -/
private lemma subsetSum_univ (A : Finset ℕ) :
    subsetSum A Finset.univ = ∑ a ∈ A, a := by
  have h1 : subsetSum A Finset.univ = ∑ i ∈ A.attach, (i : ℕ) := by
    simpa [subsetSum, Finset.sum_coe_sort] using
      Equiv.sum_comp (A.orderIsoOfFin rfl).toEquiv fun x : A => (x : ℕ)
  rw [h1]
  exact Finset.sum_attach A fun a => a

/-- Complement splitting: `f S + f Sᶜ = total`. -/
private lemma subsetSum_add_compl (A : Finset ℕ) (S : Finset (Fin A.card)) :
    subsetSum A S + subsetSum A Sᶜ = ∑ a ∈ A, a := by
  rw [← subsetSum_univ A]
  exact Finset.sum_add_sum_compl S _

/-- For sum-distinct `A` (nonempty), `2·f S = total` is impossible: it would force
`f S = f Sᶜ` with `S ≠ Sᶜ`. -/
private lemma two_mul_subsetSum_ne {N : ℕ} {A : Finset ℕ} (hA : IsSumDistinctSet A N)
    (hne : A.Nonempty) (S : Finset (Fin A.card)) :
    2 * subsetSum A S ≠ ∑ a ∈ A, a := by
  intro heq
  have hsplit := subsetSum_add_compl A S
  have : subsetSum A S = subsetSum A Sᶜ := by omega
  have hSc : S = Sᶜ := subsetSum_injective hA this
  have hn : 0 < A.card := Finset.card_pos.mpr hne
  have hi : (⟨0, hn⟩ : Fin A.card) ∈ S ↔ (⟨0, hn⟩ : Fin A.card) ∉ S := by
    conv_lhs => rw [hSc]
    exact Finset.mem_compl
  tauto

/-- Bridge lemma 1: for a sum-distinct `A`, the half family has exactly half the cube.
Route: the complement involution `S ↦ Sᶜ` pairs subsets with `f S + f Sᶜ = total`;
`2·f S = total` is impossible (`two_mul_subsetSum_ne`), so exactly one of each pair
lands in `ℱ_A`. -/
theorem halfFamily_card {N : ℕ} {A : Finset ℕ} (hA : IsSumDistinctSet A N)
    (hne : A.Nonempty) : (halfFamily A).card = 2 ^ (A.card - 1) := by
  classical
  set total := ∑ a ∈ A, a with htotal
  have key : ∀ S : Finset (Fin A.card),
      S ∈ halfFamily A ↔ ¬(Sᶜ ∈ halfFamily A) := by
    intro S
    have hsplit := subsetSum_add_compl A S
    have hne1 := two_mul_subsetSum_ne hA hne S
    have hne2 := two_mul_subsetSum_ne hA hne Sᶜ
    simp only [halfFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  -- |ℱ| = |ℱᶜ| via the complement bijection (family complement in the cube's Fintype)
  have hbij : (halfFamily A).card = (halfFamily A)ᶜ.card := by
    apply Finset.card_bij (fun S _ => Sᶜ)
    · intro S hS
      exact Finset.mem_compl.mpr ((key S).mp hS)
    · intro S _ T _ hST
      exact compl_injective hST
    · intro T hT
      refine ⟨Tᶜ, ?_, by simp⟩
      exact (key Tᶜ).mpr (by simpa using Finset.mem_compl.mp hT)
  have hsplit : (halfFamily A).card + (halfFamily A)ᶜ.card = 2 ^ A.card := by
    rw [Finset.card_add_card_compl]
    simp [Fintype.card_finset]
  have hn : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hpow : 2 ^ A.card = 2 * 2 ^ (A.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

/-- Bridge lemma 2 (direct counting, F3): every `T ∈ ∂ℱ_A` is `S ∪ {i}` for some `S ∈ ℱ_A`
(the `S \ {i}` case stays inside `ℱ_A`), so `total < 2·f T < total + 2·N`; the values
`2·f T` are pairwise distinct (sum-distinctness) and pairwise congruent mod 2, and the open
window of length `2N` holds at most `N` such values. -/
theorem boundary_card_le {N : ℕ} {A : Finset ℕ} (hA : IsSumDistinctSet A N)
    (hne : A.Nonempty) : (vertexBoundary (halfFamily A)).card ≤ N := by
  classical
  set t := ∑ a ∈ A, a with ht
  -- Step 1 (window): every boundary element satisfies `t < 2·f T < t + 2N`.
  have hwin : ∀ T ∈ vertexBoundary (halfFamily A),
      t < 2 * subsetSum A T ∧ 2 * subsetSum A T < t + 2 * N := by
    intro T hT
    simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨hTout, S, hS, hcard⟩ := hT
    simp only [halfFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hTout hS
    have hcards : (T \ S).card + (S \ T).card = 1 := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      simpa [symmDiff_def, Finset.sup_eq_union] using hcard
    have hc : (T \ S).card = 1 ∧ (S \ T).card = 0
        ∨ (T \ S).card = 0 ∧ (S \ T).card = 1 := by omega
    rcases hc with hc | hc
    · -- T = S ∪ {i}: the only real case
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc.1
      have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hc.2)
      have hiS : i ∉ S := by
        have hmem : i ∈ T \ S := hi ▸ Finset.mem_singleton_self i
        exact (Finset.mem_sdiff.mp hmem).2
      have hTeq : T = insert i S := by
        have h1 := Finset.union_sdiff_of_subset hsub
        rw [hi] at h1
        rw [← h1, Finset.union_comm, Finset.insert_eq]
      have hfT : subsetSum A T = ((A.orderIsoOfFin rfl i : A) : ℕ) + subsetSum A S := by
        rw [hTeq]
        simp only [subsetSum]
        exact Finset.sum_insert hiS
      have hgi : ((A.orderIsoOfFin rfl i : A) : ℕ) ≤ N := by
        have hmemA : ((A.orderIsoOfFin rfl i : A) : ℕ) ∈ A := (A.orderIsoOfFin rfl i).2
        exact (Finset.mem_Icc.mp (hA.1 hmemA)).2
      have hneq := two_mul_subsetSum_ne hA hne T
      omega
    · -- T ⊆ S: impossible — T would stay inside the half family
      have hsub : T ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hc.1)
      have hmono : subsetSum A T ≤ subsetSum A S := by
        simp only [subsetSum]
        exact Finset.sum_le_sum_of_subset hsub
      omega
  -- Step 2 (lattice count, F3): `f` maps the boundary injectively into
  -- `Ico (t/2 + 1) (t/2 + 1 + N)`, which has exactly `N` elements.
  have hinj : Set.InjOn (subsetSum A) (vertexBoundary (halfFamily A)) :=
    fun x _ y _ h => subsetSum_injective hA h
  have himg : (vertexBoundary (halfFamily A)).image (subsetSum A)
      ⊆ Finset.Ico (t / 2 + 1) (t / 2 + 1 + N) := by
    intro v hv
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
    have := hwin T hT
    rw [Finset.mem_Ico]
    omega
  calc (vertexBoundary (halfFamily A)).card
      = ((vertexBoundary (halfFamily A)).image (subsetSum A)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico (t / 2 + 1) (t / 2 + 1 + N)).card := Finset.card_le_card himg
    _ ≤ N := by rw [Nat.card_Ico]; omega

/-- ⑤-a assembly (fully proven): the half-cube Harper statement implies the DFX21
exact bound. `HarperHalf`'s `1 ≤ n` guard is discharged by `A.Nonempty`. -/
theorem exact_bound_of_harper_half (h : HarperHalf) : ExactBound := by
  intro N A hA hne
  have hn : 1 ≤ A.card := Finset.card_pos.mpr hne
  exact le_trans (h A.card hn (halfFamily A) (halfFamily_card hA hne))
    (boundary_card_le hA hne)

/-- ⑤ checkpoint — the END-TO-END conditional theorem: the half-cube Harper statement
alone implies the `√(2/π)` asymptotic lower bound (`lb_strong` shape). Thin composition
of `exact_bound_of_harper_half` (this file) with `lb_strong_of_exactBound`
(`DssReduction`). The sole remaining mathematical gap toward the unconditional
`lb_strong` is `HarperHalf` itself (⑤-b). -/
theorem lb_strong_of_harper_half (h : HarperHalf) :
    ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
      ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
        (Real.sqrt (2 / π) - o A.card) * 2 ^ A.card / (A.card : ℝ).sqrt ≤ N :=
  lb_strong_of_exactBound (exact_bound_of_harper_half h)

end Erdos1Scratch

open Filter Finset
open scoped Topology Real

namespace Erdos1Scratch

variable {n : ℕ}

/-- Simplicial order (strict): smaller card first; within a layer, the set containing
`max (A △ B)` comes FIRST (star-first convention — see header). -/
def simplicialLT (A B : Finset (Fin n)) : Prop :=
  A.card < B.card
    ∨ (A.card = B.card ∧ ∃ i : Fin n, (symmDiff A B).max = (i : WithBot (Fin n)) ∧ i ∈ A)

instance (A B : Finset (Fin n)) : Decidable (simplicialLT A B) := by
  unfold simplicialLT; infer_instance

/-- Rank of `A` = number of sets strictly before it. -/
def rank (A : Finset (Fin n)) : ℕ := #{B ∈ Finset.univ | simplicialLT B A}

/-- Initial segment of the simplicial order: the sets of rank `< k`. -/
def initSegSimplicial (k : ℕ) : Finset (Finset (Fin n)) :=
  {A ∈ Finset.univ | rank A < k}

/-! ### ⑤-b-i convention gates (machine-checked; a wrong tie-break fails here) -/

/-! ### B0 tail + B6 (named holes, next spikes) -/

/-- The simplicial order is irreflexive. -/
private lemma simplicialLT_irrefl (A : Finset (Fin n)) : ¬ simplicialLT A A := by
  rintro (h | ⟨-, i, hmax, -⟩)
  · exact lt_irrefl _ h
  · rw [symmDiff_self] at hmax
    simp [Finset.bot_eq_empty, Finset.max_empty] at hmax

/-- The simplicial order is trichotomous (B0 tail; `max (A △ B)` lies in exactly one side —
CC's suggested split: `symmDiff = ∅ ↔ eq` + side exclusivity of the max). -/
theorem simplicialLT_trichotomous (A B : Finset (Fin n)) :
    simplicialLT A B ∨ A = B ∨ simplicialLT B A := by
  rcases lt_trichotomy A.card B.card with h | h | h
  · exact Or.inl (Or.inl h)
  · by_cases hAB : A = B
    · exact Or.inr (Or.inl hAB)
    · have hne : (symmDiff A B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hAB (by rwa [← Finset.bot_eq_empty, symmDiff_eq_bot] at he)
      obtain ⟨i, hi⟩ := Finset.max_of_nonempty hne
      have himem : i ∈ symmDiff A B := Finset.mem_of_max hi
      rw [Finset.mem_symmDiff] at himem
      rcases himem with ⟨hiA, _⟩ | ⟨hiB, _⟩
      · exact Or.inl (Or.inr ⟨h, i, hi, hiA⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨h.symm, i, ?_, hiB⟩))
        rwa [symmDiff_comm]
  · exact Or.inr (Or.inr (Or.inl h))

/-- Membership triangle: `A △ C ⊆ (A △ B) ∪ (B △ C)` pointwise. -/
private lemma mem_symmDiff_trans {A B C : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ symmDiff A C) : x ∈ symmDiff A B ∨ x ∈ symmDiff B C := by
  simp only [Finset.mem_symmDiff] at hx ⊢
  by_cases hB : x ∈ B <;> tauto

/-- The simplicial order is transitive (B0 tail). Tie case: with `i = max (A △ B) ∈ A`
and `j = max (B △ C) ∈ B`, the larger of the two is `max (A △ C)` and lies in `A`. -/
theorem simplicialLT_trans {A B C : Finset (Fin n)} :
    simplicialLT A B → simplicialLT B C → simplicialLT A C := by
  rintro (hAB | ⟨hcAB, i, himax, hiA⟩) (hBC | ⟨hcBC, j, hjmax, hjB⟩)
  · exact Or.inl (hAB.trans hBC)
  · exact Or.inl (hcBC ▸ hAB)
  · exact Or.inl (hcAB ▸ hBC)
  · -- both ties
    have hiB : i ∉ B := by
      have := Finset.mem_of_max himax
      rw [Finset.mem_symmDiff] at this
      rcases this with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd hiA h
    have hjC : j ∉ C := by
      have := Finset.mem_of_max hjmax
      rw [Finset.mem_symmDiff] at this
      rcases this with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd hjB h
    have hij : i ≠ j := fun he => hiB (he ▸ hjB)
    refine Or.inr ⟨hcAB.trans hcBC, ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · -- i < j : the witness is j
      have hjA : j ∈ A := by
        by_contra hjA
        have : j ∈ symmDiff A B := Finset.mem_symmDiff.mpr (Or.inr ⟨hjB, hjA⟩)
        have := Finset.le_max_of_eq this himax
        exact absurd (by exact_mod_cast this) (not_le.mpr hlt)
      have hjAC : j ∈ symmDiff A C := Finset.mem_symmDiff.mpr (Or.inl ⟨hjA, hjC⟩)
      refine ⟨j, ?_, hjA⟩
      apply le_antisymm
      · apply Finset.max_le
        intro x hx
        rcases mem_symmDiff_trans (B := B) hx with h | h
        · have := Finset.le_max_of_eq h himax
          exact_mod_cast le_trans this (by exact_mod_cast hlt.le)
        · exact_mod_cast Finset.le_max_of_eq h hjmax
      · exact Finset.le_max hjAC
    · -- j < i : the witness is i
      have hiC : i ∉ C := by
        by_contra hiC
        have : i ∈ symmDiff B C := Finset.mem_symmDiff.mpr (Or.inr ⟨hiC, hiB⟩)
        have := Finset.le_max_of_eq this hjmax
        exact absurd (by exact_mod_cast this) (not_le.mpr hgt)
      have hiAC : i ∈ symmDiff A C := Finset.mem_symmDiff.mpr (Or.inl ⟨hiA, hiC⟩)
      refine ⟨i, ?_, hiA⟩
      apply le_antisymm
      · apply Finset.max_le
        intro x hx
        rcases mem_symmDiff_trans (B := B) hx with h | h
        · exact_mod_cast Finset.le_max_of_eq h himax
        · have := Finset.le_max_of_eq h hjmax
          exact_mod_cast le_trans this (by exact_mod_cast hgt.le)
      · exact Finset.le_max hiAC

/-- Smaller in the order → strictly smaller rank (the before-set grows strictly). -/
private lemma rank_lt_of_lt {A B : Finset (Fin n)} (h : simplicialLT A B) :
    rank A < rank B := by
  unfold rank
  apply Finset.card_lt_card
  have hsub : {C ∈ (Finset.univ : Finset (Finset (Fin n))) | simplicialLT C A}
      ⊆ {C ∈ (Finset.univ : Finset (Finset (Fin n))) | simplicialLT C B} := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact simplicialLT_trans hC h
  rw [Finset.ssubset_iff_of_subset hsub]
  exact ⟨A, by simp [Finset.mem_filter, h], by simp [Finset.mem_filter, simplicialLT_irrefl A]⟩

/-- `rank` is injective (via trichotomy). -/
private lemma rank_injective : Function.Injective (rank (n := n)) := by
  intro A B h
  rcases simplicialLT_trichotomous A B with hlt | heq | hlt
  · exact absurd h (Nat.ne_of_lt (rank_lt_of_lt hlt))
  · exact heq
  · exact absurd h (Nat.ne_of_lt' (rank_lt_of_lt hlt))

/-- Every rank is `< 2^n`. -/
private lemma rank_lt_two_pow (A : Finset (Fin n)) : rank A < 2 ^ n := by
  have h : rank A < (Finset.univ : Finset (Finset (Fin n))).card := by
    unfold rank
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨A, Finset.mem_univ A, by simp [Finset.mem_filter, simplicialLT_irrefl A]⟩
  rwa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h

/-- `rank` hits exactly `range (2^n)`. -/
private lemma rank_image_univ :
    Finset.univ.image (rank (n := n)) = Finset.range (2 ^ n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (rank_lt_two_pow A)
  · rw [Finset.card_range, Finset.card_image_of_injective _ rank_injective,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Initial segments have the requested size (B0 tail). -/
theorem initSegSimplicial_card {k : ℕ} (hk : k ≤ 2 ^ n) :
    (initSegSimplicial (n := n) k).card = k := by
  have himg : (initSegSimplicial (n := n) k).image rank = Finset.range k := by
    ext v
    constructor
    · intro hv
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
      simp only [initSegSimplicial, Finset.mem_filter] at hA
      exact Finset.mem_range.mpr hA.2
    · intro hv
      have hv2n : v ∈ Finset.range (2 ^ n) :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hv) hk)
      rw [← rank_image_univ] at hv2n
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hv2n
      exact Finset.mem_image.mpr
        ⟨A, by simp [initSegSimplicial, Finset.mem_range.mp hv], rfl⟩
  calc (initSegSimplicial (n := n) k).card
      = ((initSegSimplicial (n := n) k).image rank).card :=
        (Finset.card_image_of_injective _ rank_injective).symm
    _ = (Finset.range k).card := by rw [himg]
    _ = k := Finset.card_range k

/-! ### ⑤-b-i-c1: named shape defs + reusable characterization lemmas -/

/-- Hamming ball: all subsets of card `≤ r` (named def — reused by B4b). -/
def hammingBall (r : ℕ) : Finset (Finset (Fin n)) :=
  {A ∈ Finset.univ | A.card ≤ r}

/-- Star half of layer `m` around `x`: the card-`m` sets containing `x`
(named def — reused by B4b; generic in `x` per the B1 design note). -/
def starHalf (x : Fin n) (m : ℕ) : Finset (Finset (Fin n)) :=
  {A ∈ Finset.univ | A.card = m ∧ x ∈ A}

/-- REUSABLE #1 (CC/Codex order): any `≺`-downward-closed family of size `k` IS the
initial segment.  Used by B6 (shape identification) and later by B4b (nesting). -/
theorem initSegSimplicial_eq_of_downClosed {k : ℕ} {S : Finset (Finset (Fin n))}
    (hcard : S.card = k) (hk : k ≤ 2 ^ n)
    (hdc : ∀ A ∈ S, ∀ B, simplicialLT B A → B ∈ S) :
    initSegSimplicial (n := n) k = S := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · -- S ⊆ initSeg k : every A ∈ S has all its predecessors inside S \ {A}
    intro A hA
    simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : {B ∈ (Finset.univ : Finset (Finset (Fin n))) | simplicialLT B A}
        ⊆ S.erase A := by
      intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      refine Finset.mem_erase.mpr ⟨?_, hdc A hA B hB⟩
      rintro rfl
      exact simplicialLT_irrefl _ hB
    have h1 := Finset.card_le_card hsub
    have h2 : (S.erase A).card = S.card - 1 := Finset.card_erase_of_mem hA
    have h3 : 1 ≤ S.card := Finset.card_pos.mpr ⟨A, hA⟩
    unfold rank
    omega
  · rw [initSegSimplicial_card hk, hcard]

/-- REUSABLE #2: the complement dichotomy pins a family at exactly half the cube
(`2·|S| = 2^n`, subtraction-free form).  Same bijection pattern as
`halfFamily_card`; proves the size leg for BOTH the odd ball and the even
ball ∪ star. -/
theorem two_mul_card_of_compl_dichotomy {S : Finset (Finset (Fin n))}
    (h : ∀ A : Finset (Fin n), A ∈ S ↔ Aᶜ ∉ S) : 2 * S.card = 2 ^ n := by
  have hbij : S.card = Sᶜ.card := by
    apply Finset.card_bij (fun A _ => Aᶜ)
    · intro A hA
      exact Finset.mem_compl.mpr ((h A).mp hA)
    · intro A _ B _ hAB
      exact compl_injective hAB
    · intro B hB
      exact ⟨Bᶜ, (h Bᶜ).mpr (by simpa using Finset.mem_compl.mp hB), by simp⟩
  have hsplit : S.card + Sᶜ.card = 2 ^ n := by
    rw [Finset.card_add_card_compl]
    simp [Fintype.card_finset, Fintype.card_fin]
  omega

/-- Odd shape (REUSABLE #1 + #2): for `n = 2m+1` the half initial segment is the
Hamming ball of radius `m`. -/
theorem initSeg_shape_odd {m : ℕ} (h : n = 2 * m + 1) :
    initSegSimplicial (n := n) (2 ^ (n - 1)) = hammingBall m := by
  apply initSegSimplicial_eq_of_downClosed
  · -- size: the ball satisfies the complement dichotomy
    have hdich : ∀ A : Finset (Fin n),
        A ∈ hammingBall (n := n) m ↔ Aᶜ ∉ hammingBall (n := n) m := by
      intro A
      have hc : Aᶜ.card = n - A.card := by
        rw [Finset.card_compl]; simp [Fintype.card_fin]
      have hcle : A.card ≤ n := by
        have := Finset.card_le_univ A
        simpa [Finset.card_univ, Fintype.card_fin] using this
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hc]
      omega
    have h2 := two_mul_card_of_compl_dichotomy hdich
    have h3 : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- downward closed
    intro A hA B hB
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    rcases hB with hc | ⟨hc, -⟩ <;> omega

/-- Even shape (REUSABLE #1 + #2): for `n = 2m` (m ≥ 1) the half initial segment is the
Hamming ball of radius `m-1` together with the star half of the middle layer around the
TOP element of `Fin n` (star-first convention). -/
theorem initSeg_shape_even {m : ℕ} (hm : 1 ≤ m) (h : n = 2 * m) :
    initSegSimplicial (n := n) (2 ^ (n - 1))
      = hammingBall (m - 1) ∪ starHalf (⟨n - 1, by omega⟩ : Fin n) m := by
  set x : Fin n := ⟨n - 1, by omega⟩ with hx
  have hxtop : ∀ y : Fin n, y ≤ x := by
    intro y
    have := y.isLt
    rw [Fin.le_def]
    simp only [hx]
    omega
  apply initSegSimplicial_eq_of_downClosed
  · -- size: ball ∪ star satisfies the complement dichotomy
    have hdich : ∀ A : Finset (Fin n),
        A ∈ hammingBall (n := n) (m - 1) ∪ starHalf x m
          ↔ Aᶜ ∉ hammingBall (n := n) (m - 1) ∪ starHalf x m := by
      intro A
      have hc : Aᶜ.card = n - A.card := by
        rw [Finset.card_compl]; simp [Fintype.card_fin]
      have hcle : A.card ≤ n := by
        have := Finset.card_le_univ A
        simpa [Finset.card_univ, Fintype.card_fin] using this
      simp only [hammingBall, starHalf, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_compl]
      rw [hc]
      by_cases hxA : x ∈ A <;> simp [hxA] <;> omega
    have h2 := two_mul_card_of_compl_dichotomy hdich
    have h3 : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- downward closed: the only nontrivial case is the star with a same-size predecessor
    intro A hA B hB
    simp only [hammingBall, starHalf, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hA ⊢
    rcases hB with hcard | ⟨hceq, i, himax, hiB⟩
    · left
      rcases hA with hA | ⟨hA, -⟩ <;> omega
    · rcases hA with hA | ⟨hAm, hxA⟩
      · left; omega
      · right
        refine ⟨by omega, ?_⟩
        by_contra hxB
        have hxmem : x ∈ symmDiff B A := Finset.mem_symmDiff.mpr (Or.inr ⟨hxA, hxB⟩)
        have hmax : (symmDiff B A).max = (x : WithBot (Fin n)) := by
          apply le_antisymm
          · exact Finset.max_le fun y _ => by exact_mod_cast hxtop y
          · exact Finset.le_max hxmem
        have hix : (i : WithBot (Fin n)) = (x : WithBot (Fin n)) := himax.symm.trans hmax
        have : i = x := by exact_mod_cast hix
        exact hxB (this ▸ hiB)

/-! ### ⑤-b-i-c2: B6 boundary computation (named per-shape lemmas per review) -/

/-- symmDiff-distance-1 decomposition (deduped helper — 3rd use of this pattern). -/
private lemma eq_insert_or_erase_of_symmDiff_card_one {T B : Finset (Fin n)}
    (h : (symmDiff T B).card = 1) :
    (∃ i, i ∉ B ∧ T = insert i B) ∨ (∃ i, i ∈ B ∧ T = B.erase i) := by
  have hcards : (T \ B).card + (B \ T).card = 1 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    simpa [symmDiff_def, Finset.sup_eq_union] using h
  have hc : (T \ B).card = 1 ∧ (B \ T).card = 0
      ∨ (T \ B).card = 0 ∧ (B \ T).card = 1 := by omega
  rcases hc with ⟨h1, h0⟩ | ⟨h0, h1⟩
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hBT : B ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have hiTB : i ∈ T \ B := hi ▸ Finset.mem_singleton_self i
    left
    refine ⟨i, (Finset.mem_sdiff.mp hiTB).2, ?_⟩
    have hu := Finset.union_sdiff_of_subset hBT
    rw [hi] at hu
    rw [← hu, Finset.union_comm, Finset.insert_eq]
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hTB : T ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have hiBT : i ∈ B \ T := hi ▸ Finset.mem_singleton_self i
    right
    refine ⟨i, (Finset.mem_sdiff.mp hiBT).1, ?_⟩
    have h2 : B \ (B \ T) = T := Finset.sdiff_sdiff_eq_self hTB
    rw [hi] at h2
    rw [← h2, Finset.erase_eq]

/-- `T` and `T.erase i` are at symmDiff distance 1 (adjacency witness helper). -/
private lemma symmDiff_erase_card {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    (symmDiff T (T.erase i)).card = 1 := by
  have h : symmDiff T (T.erase i) = {i} := by
    ext j
    simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; tauto
    · tauto
  rw [h, Finset.card_singleton]

/-- Boundary of a Hamming ball is exactly the next layer (any radius). -/
theorem vertexBoundary_hammingBall (r : ℕ) :
    vertexBoundary (hammingBall (n := n) r)
      = {T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = r + 1} := by
  ext T
  simp only [vertexBoundary, hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hTout, B, hB, hadj⟩
    rcases eq_insert_or_erase_of_symmDiff_card_one hadj with ⟨i, hiB, rfl⟩ | ⟨i, hiB, rfl⟩
    · have hci := Finset.card_insert_of_notMem hiB
      omega
    · have hce := Finset.card_erase_of_mem hiB
      omega
  · intro hT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    refine ⟨by omega, T.erase i, ?_, symmDiff_erase_card hi⟩
    rw [Finset.card_erase_of_mem hi]
    omega

/-- Boundary of the even half shape `ball (m-1) ∪ star x m`: the non-star half of the
middle layer together with the star part of the next layer (generic in `x`). -/
theorem vertexBoundary_even_shape {m : ℕ} (hm : 1 ≤ m) (x : Fin n) :
    vertexBoundary (hammingBall (n := n) (m - 1) ∪ starHalf x m)
      = {T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = m ∧ x ∉ T}
        ∪ {T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = m + 1 ∧ x ∈ T} := by
  ext T
  simp only [vertexBoundary, hammingBall, starHalf, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hTout, B, hB, hadj⟩
    push_neg at hTout
    rcases eq_insert_or_erase_of_symmDiff_card_one hadj with ⟨i, hiB, rfl⟩ | ⟨i, hiB, rfl⟩
    · have hci := Finset.card_insert_of_notMem hiB
      rcases hB with hBball | ⟨hBm, hxB⟩
      · left
        exact ⟨by omega, hTout.2 (by omega)⟩
      · right
        exact ⟨by omega, Finset.mem_insert.mpr (Or.inr hxB)⟩
    · have hce := Finset.card_erase_of_mem hiB
      rcases hB with hBball | ⟨hBm, hxB⟩
      · exact absurd hTout.1 (by omega)
      · exact absurd hTout.1 (by omega)
  · rintro (⟨hcm, hxT⟩ | ⟨hcm1, hxT⟩)
    · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      refine ⟨?_, T.erase i, Or.inl ?_, symmDiff_erase_card hi⟩
      · push_neg
        exact ⟨by omega, fun _ => hxT⟩
      · rw [Finset.card_erase_of_mem hi]
        omega
    · have hne : (T.erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hxT]
        omega
      obtain ⟨i, hi⟩ := hne
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hix : i ≠ x := Finset.ne_of_mem_erase hi
      refine ⟨?_, T.erase i, Or.inr ⟨?_, ?_⟩, symmDiff_erase_card hiT⟩
      · push_neg
        exact ⟨by omega, fun h => absurd h (by omega)⟩
      · rw [Finset.card_erase_of_mem hiT]
        omega
      · exact Finset.mem_erase.mpr ⟨fun he => hix he.symm, hxT⟩

/-- Layer counting: `#{T : |T| = k} = C(n,k)` (via `powersetCard`). -/
private lemma card_layer (k : ℕ) :
    ({T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = k}).card = n.choose k := by
  have h1 : {T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = k}
      = (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext T
    simp [Finset.mem_powersetCard, Finset.subset_univ]
  rw [h1, Finset.card_powersetCard]
  simp [Finset.card_univ, Fintype.card_fin]

/-- Layer-avoiding-x counting: `#{T : |T| = k ∧ x ∉ T} = C(n-1,k)`. -/
private lemma card_layer_not_mem (k : ℕ) (x : Fin n) :
    ({T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = k ∧ x ∉ T}).card
      = (n - 1).choose k := by
  have h1 : {T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = k ∧ x ∉ T}
      = ((Finset.univ : Finset (Fin n)).erase x).powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_erase, Finset.subset_univ, true_and]
    tauto
  rw [h1, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x)]
  simp [Finset.card_univ, Fintype.card_fin]

/-- Layer-containing-x counting: `#{T : |T| = k+1 ∧ x ∈ T} = C(n-1,k)`
(bijection `T ↦ T.erase x` with the avoiding layer). -/
private lemma card_layer_mem (k : ℕ) (x : Fin n) :
    ({T ∈ (Finset.univ : Finset (Finset (Fin n))) | T.card = k + 1 ∧ x ∈ T}).card
      = (n - 1).choose k := by
  rw [← card_layer_not_mem k x]
  apply Finset.card_bij (fun T _ => T.erase x)
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact ⟨by rw [Finset.card_erase_of_mem hT.2]; omega, Finset.notMem_erase x T⟩
  · intro T hT U hU he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hU
    have : insert x (T.erase x) = insert x (U.erase x) := by rw [he]
    rwa [Finset.insert_erase hT.2, Finset.insert_erase hU.2] at this
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    refine ⟨insert x U, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [Finset.card_insert_of_notMem hU.2]; omega, Finset.mem_insert_self x U⟩
    · rw [Finset.erase_insert hU.2]

/-- B6 (general): the half-size initial segment has boundary exactly `C(n, ⌊n/2⌋)`.
Odd `n`: the segment is the full Hamming ball of radius `(n-1)/2`, boundary = the
next layer.  Even `n`: ball of radius `n/2 - 1` plus the star half of the middle
layer; boundary = (other half of middle layer) + (upper shadow of the star)
= C(n,n/2)/2 + C(n-1,n/2) = C(n,n/2) via C(n-1,n/2) = C(n-1,n/2-1).
⑤-b gate: B4 (compression) is not touched until this is green. -/
theorem initSeg_half_boundary (hn : 1 ≤ n) :
    (vertexBoundary (initSegSimplicial (n := n) (2 ^ (n - 1)))).card = n.choose (n / 2) := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- even: n = 2m, m ≥ 1
    have h2m : n = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    rw [initSeg_shape_even hm1 h2m, vertexBoundary_even_shape hm1,
      Finset.card_union_of_disjoint, card_layer_not_mem, card_layer_mem]
    · -- (n-1).choose m + (n-1).choose m = n.choose (n/2)
      have hpas : ((n - 1) + 1).choose ((m - 1) + 1)
          = (n - 1).choose (m - 1) + (n - 1).choose ((m - 1) + 1) :=
        Nat.choose_succ_succ (n - 1) (m - 1)
      rw [show (n - 1) + 1 = n by omega, show (m - 1) + 1 = m by omega] at hpas
      have hsym : (n - 1).choose ((n - 1) - m) = (n - 1).choose m :=
        Nat.choose_symm (by omega)
      rw [show (n - 1) - m = m - 1 by omega] at hsym
      have hnd2 : n / 2 = m := by omega
      rw [hnd2]
      omega
    · -- disjoint: the two parts live in different layers
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT1 hT2
      omega
  · -- odd: n = 2m+1
    have h2m : n = 2 * m + 1 := by omega
    rw [initSeg_shape_odd h2m, vertexBoundary_hammingBall, card_layer]
    have hsym : n.choose (n - (m + 1)) = n.choose (m + 1) := Nat.choose_symm (by omega)
    rw [show n - (m + 1) = m by omega] at hsym
    have hnd2 : n / 2 = m := by omega
    rw [hnd2, ← hsym]

/-! ### ⑤-b-ii-a: B1 — coordinate sections (Fin (k+1) ↔ Fin k transport) -/

variable {k : ℕ}

/-- Push a `Fin k`-set into `Fin (k+1)` avoiding `i` (the order-preserving skip-`i`
embedding `Fin.succAboveEmb`). -/
def liftAvoid (i : Fin (k + 1)) (A : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  A.map (Fin.succAboveEmb i)

/-- Pull an `i`-avoiding `Fin (k+1)`-set down to `Fin k` (left inverse of `liftAvoid`). -/
def pullAvoid (i : Fin (k + 1)) (B : Finset (Fin (k + 1))) : Finset (Fin k) :=
  {a ∈ Finset.univ | i.succAbove a ∈ B}

/-- Bottom section: the `i`-free members of `ℱ`, seen in `Fin k`. -/
def sectionMinus (i : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1)))) :
    Finset (Finset (Fin k)) :=
  {A ∈ Finset.univ | liftAvoid i A ∈ ℱ}

/-- Top section: the `i`-containing members of `ℱ`, with `i` removed, seen in `Fin k`. -/
def sectionPlus (i : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1)))) :
    Finset (Finset (Fin k)) :=
  {A ∈ Finset.univ | insert i (liftAvoid i A) ∈ ℱ}

private lemma not_mem_liftAvoid_self (i : Fin (k + 1)) (A : Finset (Fin k)) :
    i ∉ liftAvoid i A := by
  simp only [liftAvoid, Finset.mem_map, Fin.succAboveEmb, Function.Embedding.coeFn_mk]
  rintro ⟨a, -, ha⟩
  exact Fin.succAbove_ne i a ha

private lemma liftAvoid_card (i : Fin (k + 1)) (A : Finset (Fin k)) :
    (liftAvoid i A).card = A.card := Finset.card_map _

private lemma liftAvoid_injective (i : Fin (k + 1)) :
    Function.Injective (liftAvoid i) := fun _ _ h => Finset.map_injective _ h

/-- `liftAvoid` recovers every `i`-avoiding set from its pullback. -/
private lemma liftAvoid_pullAvoid {i : Fin (k + 1)} {B : Finset (Fin (k + 1))}
    (hi : i ∉ B) : liftAvoid i (pullAvoid i B) = B := by
  ext x
  simp only [liftAvoid, pullAvoid, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.succAboveEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    have hxi : x ≠ i := fun he => hi (he ▸ hx)
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hxi
    exact ⟨a, ha ▸ hx, ha⟩

/-- B1 partition: a family splits into its two sections, cardinality-exactly. -/
theorem card_sectionMinus_add_card_sectionPlus (i : Fin (k + 1))
    (ℱ : Finset (Finset (Fin (k + 1)))) :
    (sectionMinus i ℱ).card + (sectionPlus i ℱ).card = ℱ.card := by
  classical
  have hsplit : ({B ∈ ℱ | i ∉ B}).card + ({B ∈ ℱ | i ∈ B}).card = ℱ.card := by
    have h := Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun B => i ∉ B)
    have hrw : {B ∈ ℱ | ¬ i ∉ B} = {B ∈ ℱ | i ∈ B} := by
      ext B
      simp
    rwa [hrw] at h
  have hminus : (sectionMinus i ℱ).card = ({B ∈ ℱ | i ∉ B}).card := by
    apply Finset.card_bij (fun A _ => liftAvoid i A)
    · intro A hA
      simp only [sectionMinus, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.mem_filter.mpr ⟨hA, not_mem_liftAvoid_self i A⟩
    · intro A _ B _ h
      exact liftAvoid_injective i h
    · intro B hB
      simp only [Finset.mem_filter] at hB
      exact ⟨pullAvoid i B, by
        simp only [sectionMinus, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [liftAvoid_pullAvoid hB.2]
        exact hB.1, liftAvoid_pullAvoid hB.2⟩
  have hplus : (sectionPlus i ℱ).card = ({B ∈ ℱ | i ∈ B}).card := by
    apply Finset.card_bij (fun A _ => insert i (liftAvoid i A))
    · intro A hA
      simp only [sectionPlus, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact Finset.mem_filter.mpr ⟨hA, Finset.mem_insert_self i _⟩
    · intro A _ B _ h
      apply liftAvoid_injective i
      have hA := not_mem_liftAvoid_self i A
      have hB := not_mem_liftAvoid_self i B
      have := congrArg (fun S => Finset.erase S i) h
      simpa [Finset.erase_insert hA, Finset.erase_insert hB] using this
    · intro B hB
      simp only [Finset.mem_filter] at hB
      have hie : i ∉ B.erase i := Finset.notMem_erase i B
      refine ⟨pullAvoid i (B.erase i), ?_, ?_⟩
      · simp only [sectionPlus, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [liftAvoid_pullAvoid hie, Finset.insert_erase hB.2]
        exact hB.1
      · rw [liftAvoid_pullAvoid hie, Finset.insert_erase hB.2]
  omega

/-! ### ⑤-b-ii-b: B2 compression def + B3 card preservation -/

/-- `insert i ∘ liftAvoid i` is injective (deduped from the partition bijection). -/
private lemma insert_liftAvoid_injective (i : Fin (k + 1)) :
    Function.Injective (fun A : Finset (Fin k) => insert i (liftAvoid i A)) := by
  intro A B h
  apply liftAvoid_injective i
  have hA := not_mem_liftAvoid_self i A
  have hB := not_mem_liftAvoid_self i B
  have he := congrArg (fun S => Finset.erase S i) h
  simpa [Finset.erase_insert hA, Finset.erase_insert hB] using he

/-- B2: the `i`-section compression — replace both sections by initial segments of the
`Fin k` simplicial order of the same sizes, and reassemble. -/
def compress (i : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1)))) :
    Finset (Finset (Fin (k + 1))) :=
  (initSegSimplicial (sectionMinus i ℱ).card).image (liftAvoid i)
    ∪ (initSegSimplicial (sectionPlus i ℱ).card).image
        (fun A => insert i (liftAvoid i A))

/-- B3: compression preserves cardinality. -/
theorem card_compress (i : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1)))) :
    (compress i ℱ).card = ℱ.card := by
  classical
  have hminus_le : (sectionMinus i ℱ).card ≤ 2 ^ k := by
    have h := Finset.card_le_univ (sectionMinus i ℱ)
    simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h
  have hplus_le : (sectionPlus i ℱ).card ≤ 2 ^ k := by
    have h := Finset.card_le_univ (sectionPlus i ℱ)
    simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h
  have hdisj : Disjoint
      ((initSegSimplicial (sectionMinus i ℱ).card).image (liftAvoid i))
      ((initSegSimplicial (sectionPlus i ℱ).card).image
        (fun A => insert i (liftAvoid i A))) := by
    rw [Finset.disjoint_left]
    rintro S hS1 hS2
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hS1
    obtain ⟨B, -, hSB⟩ := Finset.mem_image.mp hS2
    exact not_mem_liftAvoid_self i A (hSB ▸ Finset.mem_insert_self i (liftAvoid i B))
  rw [compress, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (liftAvoid_injective i),
    Finset.card_image_of_injective _ (insert_liftAvoid_injective i),
    initSegSimplicial_card hminus_le, initSegSimplicial_card hplus_le,
    card_sectionMinus_add_card_sectionPlus]

/-! ### ⑤-b-iii-a: B4a helper layer — adjacency transport across the i-split
(induction-free; per the agreed design B4a/B4b consume no induction). -/

/-- `liftAvoid` commutes with symmDiff (embeddings are injective). -/
private lemma symmDiff_liftAvoid (i : Fin (k + 1)) (A B : Finset (Fin k)) :
    symmDiff (liftAvoid i A) (liftAvoid i B) = liftAvoid i (symmDiff A B) := by
  simp only [liftAvoid, Finset.map_eq_image, symmDiff_def, Finset.sup_eq_union]
  rw [Finset.image_union, Finset.image_sdiff _ _ (Fin.succAboveEmb i).injective,
    Finset.image_sdiff _ _ (Fin.succAboveEmb i).injective]

/-- symmDiff distance is preserved by the bottom-copy embedding. -/
private lemma card_symmDiff_liftAvoid (i : Fin (k + 1)) (A B : Finset (Fin k)) :
    (symmDiff (liftAvoid i A) (liftAvoid i B)).card = (symmDiff A B).card := by
  rw [symmDiff_liftAvoid, liftAvoid_card]

/-- symmDiff distance is preserved by the top-copy embedding (`insert i` cancels). -/
private lemma symmDiff_insert_insert {i : Fin (k + 1)} {X Y : Finset (Fin (k + 1))}
    (hX : i ∉ X) (hY : i ∉ Y) :
    symmDiff (insert i X) (insert i Y) = symmDiff X Y := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hj : j = i
  · subst hj; tauto
  · tauto

/-- Cross-copy symmDiff picks up exactly the extra `i`. -/
private lemma symmDiff_cross {i : Fin (k + 1)} {X Y : Finset (Fin (k + 1))}
    (hX : i ∉ X) (hY : i ∉ Y) :
    symmDiff X (insert i Y) = insert i (symmDiff X Y) := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_insert]
  by_cases hj : j = i
  · subst hj; tauto
  · tauto

/-- Cross-copy distance 1 happens exactly vertically (`A = B`). -/
private lemma card_symmDiff_cross_eq_one {i : Fin (k + 1)} {A B : Finset (Fin k)} :
    (symmDiff (liftAvoid i A) (insert i (liftAvoid i B))).card = 1 ↔ A = B := by
  rw [symmDiff_cross (not_mem_liftAvoid_self i A) (not_mem_liftAvoid_self i B)]
  have hnotmem : i ∉ symmDiff (liftAvoid i A) (liftAvoid i B) := by
    rw [Finset.mem_symmDiff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact not_mem_liftAvoid_self i A h
    · exact not_mem_liftAvoid_self i B h
  rw [Finset.card_insert_of_notMem hnotmem]
  constructor
  · intro h
    have h0 : (symmDiff (liftAvoid i A) (liftAvoid i B)).card = 0 := by omega
    have he := Finset.card_eq_zero.mp h0
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at he
    exact liftAvoid_injective i he
  · rintro rfl
    rw [symmDiff_self]
    simp [Finset.bot_eq_empty]

/-- Membership characterizations of the two copies (definitional unfolds). -/
private lemma liftAvoid_mem_iff {i : Fin (k + 1)} {ℱ : Finset (Finset (Fin (k + 1)))}
    {A : Finset (Fin k)} : liftAvoid i A ∈ ℱ ↔ A ∈ sectionMinus i ℱ := by
  simp [sectionMinus]

private lemma insert_liftAvoid_mem_iff {i : Fin (k + 1)}
    {ℱ : Finset (Finset (Fin (k + 1)))} {A : Finset (Fin k)} :
    insert i (liftAvoid i A) ∈ ℱ ↔ A ∈ sectionPlus i ℱ := by
  simp [sectionPlus]

/-- Bottom-copy boundary membership: `lift A ∈ ∂ℱ` iff `A` is new-from-above or in the
bottom section's boundary. -/
private lemma mem_vertexBoundary_bottom {i : Fin (k + 1)}
    {ℱ : Finset (Finset (Fin (k + 1)))} {A : Finset (Fin k)} :
    liftAvoid i A ∈ vertexBoundary ℱ
      ↔ A ∈ (sectionPlus i ℱ \ sectionMinus i ℱ) ∪ vertexBoundary (sectionMinus i ℱ) := by
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hout, S, hS, hd⟩
    have hA₀ : A ∉ sectionMinus i ℱ := fun h => hout (liftAvoid_mem_iff.mpr h)
    by_cases hiS : i ∈ S
    · have hSrt : S = insert i (liftAvoid i (pullAvoid i (S.erase i))) := by
        rw [liftAvoid_pullAvoid (Finset.notMem_erase i S), Finset.insert_erase hiS]
      rw [hSrt] at hS hd
      have hAB : A = pullAvoid i (S.erase i) := card_symmDiff_cross_eq_one.mp hd
      left
      exact ⟨insert_liftAvoid_mem_iff.mp (hAB ▸ hS), hA₀⟩
    · have hSrt : S = liftAvoid i (pullAvoid i S) := (liftAvoid_pullAvoid hiS).symm
      rw [hSrt] at hS hd
      rw [card_symmDiff_liftAvoid] at hd
      right
      exact ⟨hA₀, pullAvoid i S, liftAvoid_mem_iff.mp hS, hd⟩
  · rintro (⟨hF₁, hF₀⟩ | ⟨hA₀, B, hB, hd⟩)
    · refine ⟨fun h => hF₀ (liftAvoid_mem_iff.mp h), insert i (liftAvoid i A),
        insert_liftAvoid_mem_iff.mpr hF₁, card_symmDiff_cross_eq_one.mpr rfl⟩
    · refine ⟨fun h => hA₀ (liftAvoid_mem_iff.mp h), liftAvoid i B,
        liftAvoid_mem_iff.mpr hB, ?_⟩
      rw [card_symmDiff_liftAvoid]
      exact hd

/-- Top-copy boundary membership: `insert i (lift A) ∈ ∂ℱ` iff `A` is new-from-below or
in the top section's boundary. -/
private lemma mem_vertexBoundary_top {i : Fin (k + 1)}
    {ℱ : Finset (Finset (Fin (k + 1)))} {A : Finset (Fin k)} :
    insert i (liftAvoid i A) ∈ vertexBoundary ℱ
      ↔ A ∈ (sectionMinus i ℱ \ sectionPlus i ℱ) ∪ vertexBoundary (sectionPlus i ℱ) := by
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hout, S, hS, hd⟩
    have hA₁ : A ∉ sectionPlus i ℱ := fun h => hout (insert_liftAvoid_mem_iff.mpr h)
    by_cases hiS : i ∈ S
    · have hSrt : S = insert i (liftAvoid i (pullAvoid i (S.erase i))) := by
        rw [liftAvoid_pullAvoid (Finset.notMem_erase i S), Finset.insert_erase hiS]
      rw [hSrt] at hS hd
      rw [symmDiff_insert_insert (not_mem_liftAvoid_self i A)
        (not_mem_liftAvoid_self i _), card_symmDiff_liftAvoid] at hd
      right
      exact ⟨hA₁, pullAvoid i (S.erase i), insert_liftAvoid_mem_iff.mp hS, hd⟩
    · have hSrt : S = liftAvoid i (pullAvoid i S) := (liftAvoid_pullAvoid hiS).symm
      rw [hSrt] at hS hd
      rw [symmDiff_comm] at hd
      have hAB : pullAvoid i S = A := card_symmDiff_cross_eq_one.mp hd
      left
      exact ⟨liftAvoid_mem_iff.mp (hAB ▸ hS), hA₁⟩
  · rintro (⟨hF₀, hF₁⟩ | ⟨hA₁, B, hB, hd⟩)
    · refine ⟨fun h => hF₁ (insert_liftAvoid_mem_iff.mp h), liftAvoid i A,
        liftAvoid_mem_iff.mpr hF₀, ?_⟩
      rw [symmDiff_comm]
      exact card_symmDiff_cross_eq_one.mpr rfl
    · refine ⟨fun h => hA₁ (insert_liftAvoid_mem_iff.mp h),
        insert i (liftAvoid i B), insert_liftAvoid_mem_iff.mpr hB, ?_⟩
      rw [symmDiff_insert_insert (not_mem_liftAvoid_self i A)
        (not_mem_liftAvoid_self i B), card_symmDiff_liftAvoid]
      exact hd

/-- B4a (induction-free): the boundary decomposes exactly along the `i`-split. -/
theorem vertexBoundary_eq_sections (i : Fin (k + 1))
    (ℱ : Finset (Finset (Fin (k + 1)))) :
    vertexBoundary ℱ
      = ((sectionPlus i ℱ \ sectionMinus i ℱ) ∪ vertexBoundary (sectionMinus i ℱ)).image
          (liftAvoid i)
        ∪ ((sectionMinus i ℱ \ sectionPlus i ℱ) ∪ vertexBoundary (sectionPlus i ℱ)).image
            (fun A => insert i (liftAvoid i A)) := by
  ext T
  simp only [Finset.mem_union, Finset.mem_image]
  by_cases hiT : i ∈ T
  · have hT : T = insert i (liftAvoid i (pullAvoid i (T.erase i))) := by
      rw [liftAvoid_pullAvoid (Finset.notMem_erase i T), Finset.insert_erase hiT]
    constructor
    · intro h
      rw [hT] at h
      exact Or.inr ⟨pullAvoid i (T.erase i),
        Finset.mem_union.mp (mem_vertexBoundary_top.mp h), hT.symm⟩
    · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      · exact absurd hiT (not_mem_liftAvoid_self i A)
      · exact mem_vertexBoundary_top.mpr (Finset.mem_union.mpr hA)
  · have hT : T = liftAvoid i (pullAvoid i T) := (liftAvoid_pullAvoid hiT).symm
    constructor
    · intro h
      rw [hT] at h
      exact Or.inl ⟨pullAvoid i T,
        Finset.mem_union.mp (mem_vertexBoundary_bottom.mp h), hT.symm⟩
    · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      · exact mem_vertexBoundary_bottom.mpr (Finset.mem_union.mpr hA)
      · exact absurd (Finset.mem_insert_self i _) hiT

/-- B4a card form: the boundary size is the sum of the two per-copy contributions. -/
theorem card_vertexBoundary_eq_sections (i : Fin (k + 1))
    (ℱ : Finset (Finset (Fin (k + 1)))) :
    (vertexBoundary ℱ).card
      = ((sectionPlus i ℱ \ sectionMinus i ℱ) ∪ vertexBoundary (sectionMinus i ℱ)).card
        + ((sectionMinus i ℱ \ sectionPlus i ℱ) ∪ vertexBoundary (sectionPlus i ℱ)).card := by
  rw [vertexBoundary_eq_sections i ℱ, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (liftAvoid_injective i),
    Finset.card_image_of_injective _ (insert_liftAvoid_injective i)]
  rw [Finset.disjoint_left]
  rintro S hS1 hS2
  obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hS1
  obtain ⟨B, -, hSB⟩ := Finset.mem_image.mp hS2
  exact not_mem_liftAvoid_self i A (hSB ▸ Finset.mem_insert_self i (liftAvoid i B))

/-! ### ⑤-b-iii-b: B4b — compress sections are initial segments + nesting
(induction-free; B4c inequalities deliberately NOT included per review scope). -/

/-- B4b-2: initial segments are nested (immediate from the rank-based definition). -/
theorem initSegSimplicial_mono {a b : ℕ} (h : a ≤ b) :
    initSegSimplicial (n := n) a ⊆ initSegSimplicial (n := n) b := by
  intro A hA
  simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  omega

/-- B4b-1 (bottom): the bottom section of the compressed family is the initial segment
of the original bottom-section size. -/
theorem sectionMinus_compress (i : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1)))) :
    sectionMinus i (compress i ℱ) = initSegSimplicial (sectionMinus i ℱ).card := by
  ext A
  simp only [sectionMinus, Finset.mem_filter, Finset.mem_univ, true_and, compress,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨B, hB, hEq⟩ | ⟨B, hB, hEq⟩)
    · rwa [← liftAvoid_injective i hEq]
    · have : i ∈ liftAvoid i A := by
        rw [← hEq]
        exact Finset.mem_insert_self i (liftAvoid i B)
      exact absurd this (not_mem_liftAvoid_self i A)
  · intro hA
    exact Or.inl ⟨A, hA, rfl⟩

/-- B4b-1 (top): the top section of the compressed family is the initial segment
of the original top-section size. -/
theorem sectionPlus_compress (i : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1)))) :
    sectionPlus i (compress i ℱ) = initSegSimplicial (sectionPlus i ℱ).card := by
  ext A
  simp only [sectionPlus, Finset.mem_filter, Finset.mem_univ, true_and, compress,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨B, hB, hEq⟩ | ⟨B, hB, hEq⟩)
    · have : i ∈ liftAvoid i B := by
        rw [hEq]
        exact Finset.mem_insert_self i (liftAvoid i A)
      exact absurd this (not_mem_liftAvoid_self i B)
    · rwa [← insert_liftAvoid_injective i hEq]
  · intro hA
    exact Or.inr ⟨A, hA, rfl⟩

/-! ### ⑤-b-iii-c: B4c invariant selection (N-form) + normalization

INVARIANT DECISION (CC Tier-A point, pinned against the source): the induction
invariant is the CLOSED NEIGHBORHOOD form.  Gregor lec12, Remark after Theorem 8
(verbatim): "Since S ∪ ∂S is a prefix of the simplicial order if S is a prefix of the
simplicial order, the above theorem holds also for the vertex boundary in a general
distance d."  With N(initSeg) again an initSeg, the B4c comparison closes by pure
max-algebra; the ∂-form IH would fight the union overlap.  ∂-form and N-form are
interchangeable at equal cards (|N| = |ℱ| + |∂|), so B4a/B4b stay as they are. -/

/-- Closed neighborhood `N(ℱ) = ℱ ∪ ∂ℱ`. -/
def closedNbhd (ℱ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ℱ ∪ vertexBoundary ℱ

/-- `ℱ` and its boundary are disjoint, so the neighborhood card splits. -/
lemma card_closedNbhd (ℱ : Finset (Finset (Fin n))) :
    (closedNbhd ℱ).card = ℱ.card + (vertexBoundary ℱ).card := by
  rw [closedNbhd, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro A hA hA2
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hA2
  exact hA2.1 hA

/-- `ℱ ⊆ N(ℱ)`. -/
lemma subset_closedNbhd (ℱ : Finset (Finset (Fin n))) : ℱ ⊆ closedNbhd ℱ :=
  Finset.subset_union_left

/-- Normalization (pure lattice identity — the Codex case-split happens later, in the
max-algebra): the B4c LHS `(G₁ ∖ G₀) ∪ ∂G₀` is a neighborhood sdiff. -/
lemma union_boundary_eq_nbhd_sdiff (G₁ G₀ : Finset (Finset (Fin n))) :
    (G₁ \ G₀) ∪ vertexBoundary G₀ = (G₁ ∪ closedNbhd G₀) \ G₀ := by
  have hdisj : Disjoint (vertexBoundary G₀) G₀ := by
    rw [Finset.disjoint_left]
    intro A hA hA2
    simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact hA.1 hA2
  rw [closedNbhd, Finset.union_sdiff_distrib, Finset.union_sdiff_distrib,
    Finset.sdiff_self, Finset.empty_union,
    (Finset.sdiff_eq_self_iff_disjoint).mpr hdisj]

/-- Nothing precedes `∅`, so `∅ ∈ initSeg m` whenever `m ≥ 1`. -/
private lemma empty_mem_initSegSimplicial {m : ℕ} (hm : 1 ≤ m) :
    (∅ : Finset (Fin n)) ∈ initSegSimplicial (n := n) m := by
  simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : rank (n := n) ∅ = 0 := by
    unfold rank
    rw [Finset.card_eq_zero]
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rintro (hc | ⟨hc, i, hmax, -⟩)
    · simp at hc
    · have hB : B = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
      subst hB
      rw [symmDiff_self] at hmax
      simp [Finset.bot_eq_empty, Finset.max_empty] at hmax
  omega

/-- Initial segments are ≺-downward closed. -/
private lemma initSegSimplicial_downClosed {m : ℕ} {A B : Finset (Fin n)}
    (hA : A ∈ initSegSimplicial (n := n) m) (hBA : simplicialLT B A) :
    B ∈ initSegSimplicial (n := n) m := by
  simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  have := rank_lt_of_lt hBA
  omega

/-- Erasing a common element preserves the symmDiff. -/
private lemma symmDiff_erase_erase {x : Fin n} {A B : Finset (Fin n)}
    (hxA : x ∈ A) (hxB : x ∈ B) :
    symmDiff (A.erase x) (B.erase x) = symmDiff A B := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_erase]
  by_cases hj : j = x
  · subst hj; simp [hxA, hxB]
  · tauto

/-- Cross erase (`x ∈ A ∖ B`, `y ∈ B ∖ A`): exactly `x, y` leave the symmDiff. -/
private lemma symmDiff_erase_cross {x y : Fin n} {A B : Finset (Fin n)}
    (hxA : x ∈ A) (hxB : x ∉ B) (hyB : y ∈ B) (hyA : y ∉ A) :
    symmDiff (B.erase y) (A.erase x) = ((symmDiff B A).erase x).erase y := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_erase]
  by_cases hjx : j = x
  · subst hjx; simp [hxA, hxB]
  · by_cases hjy : j = y
    · subst hjy; simp [hyB, hyA]
    · tauto

/-- B4c-KEY, PURE-ORDER ROUTE (no layer decomposition, no new induction; statement
machine-verified exhaustively at n = 3, 4 for ALL m before proving): the closed
neighborhood of an initial segment is ≺-downward closed — the source's
"S ∪ ∂S is a prefix if S is a prefix".  Construction: given the boundary witness
`A₀ ∈ S` at distance 1 from `A` and `B ≺ A` outside `S`, produce a neighbor
`B₀ ≼ A₀`: any down-move wins by card when `|B| ≤ |A₀|`; in the tie layer
(`|B| = |A₀| + 1`, `A = insert x A₀`) drop `x` if `x ∈ B`, else `B` is either
vertically adjacent to `A₀` (`|B ∖ A| = 1`) or drops a non-maximal element of
`B ∖ A`, keeping `w = max (B △ A) ∈ B₀` as the tie witness. -/
theorem closedNbhd_initSeg_downClosed {m : ℕ} :
    ∀ A ∈ closedNbhd (initSegSimplicial (n := n) m),
      ∀ B, simplicialLT B A → B ∈ closedNbhd (initSegSimplicial (n := n) m) := by
  intro A hA B hBA
  by_cases hBS : B ∈ initSegSimplicial (n := n) m
  · exact subset_closedNbhd _ hBS
  simp only [closedNbhd, Finset.mem_union] at hA
  rcases hA with hAS | hAbd
  · exact absurd (initSegSimplicial_downClosed hAS hBA) hBS
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hAbd
  obtain ⟨hAS, A₀, hA₀S, hd⟩ := hAbd
  have hm1 : 1 ≤ m := by
    have h := hA₀S
    simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and] at h
    omega
  have hBne : B.Nonempty := by
    rcases Finset.eq_empty_or_nonempty B with rfl | h
    · exact absurd (empty_mem_initSegSimplicial hm1) hBS
    · exact h
  simp only [closedNbhd, Finset.mem_union]
  right
  simp only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hBS, ?_⟩
  rcases eq_insert_or_erase_of_symmDiff_card_one hd with ⟨x, hxA₀, rfl⟩ | ⟨x, hxA₀, rfl⟩
  · -- A = insert x A₀
    by_cases hcard : B.card ≤ A₀.card
    · obtain ⟨i, hi⟩ := hBne
      refine ⟨B.erase i, ?_, symmDiff_erase_card hi⟩
      apply initSegSimplicial_downClosed hA₀S
      left
      rw [Finset.card_erase_of_mem hi]
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    · -- tie layer: |B| = |A₀| + 1
      have hciA : (insert x A₀).card = A₀.card + 1 := Finset.card_insert_of_notMem hxA₀
      have hcB : B.card = A₀.card + 1 := by
        rcases hBA with hc | ⟨hc, -⟩ <;> omega
      have htie : ∃ w : Fin n,
          (symmDiff B (insert x A₀)).max = (w : WithBot (Fin n)) ∧ w ∈ B := by
        rcases hBA with hc | ⟨-, w, hw⟩
        · omega
        · exact ⟨w, hw⟩
      obtain ⟨w, hwmax, hwB⟩ := htie
      have hwmem : w ∈ symmDiff B (insert x A₀) := Finset.mem_of_max hwmax
      have hwA : w ∉ insert x A₀ := by
        rw [Finset.mem_symmDiff] at hwmem
        rcases hwmem with ⟨-, h⟩ | ⟨-, h⟩
        · exact h
        · exact absurd hwB h
      by_cases hxB : x ∈ B
      · -- drop x
        refine ⟨B.erase x, ?_, symmDiff_erase_card hxB⟩
        apply initSegSimplicial_downClosed hA₀S
        right
        refine ⟨by rw [Finset.card_erase_of_mem hxB]; omega, w, ?_,
          Finset.mem_erase.mpr ⟨fun he => hwA (he ▸ Finset.mem_insert_self x A₀), hwB⟩⟩
        have he : symmDiff (B.erase x) A₀
            = symmDiff B (insert x A₀) := by
          have h := symmDiff_erase_erase (A := B) (B := insert x A₀) hxB
            (Finset.mem_insert_self x A₀)
          rwa [Finset.erase_insert hxA₀] at h
        rw [he]
        exact hwmax
      · -- x ∉ B
        have hwBA : w ∈ B \ insert x A₀ := Finset.mem_sdiff.mpr ⟨hwB, hwA⟩
        have hxAB : x ∈ insert x A₀ \ B :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x A₀, hxB⟩
        by_cases ht : (B \ insert x A₀).card ≤ 1
        · -- vertical: symmDiff B A₀ = {w}
          have hBA1 : B \ insert x A₀ = {w} := by
            rw [Finset.eq_singleton_iff_unique_mem]
            refine ⟨hwBA, fun u hu => ?_⟩
            by_contra hne
            have h2 : ({u, w} : Finset (Fin n)) ⊆ B \ insert x A₀ := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hu
              · exact (Finset.mem_singleton.mp hz) ▸ hwBA
            have := Finset.card_le_card h2
            rw [Finset.card_insert_of_notMem (by simpa using hne),
              Finset.card_singleton] at this
            omega
          have hcards : (B \ insert x A₀).card + (B ∩ insert x A₀).card = B.card :=
            Finset.card_sdiff_add_card_inter B (insert x A₀)
          have hcards2 : (insert x A₀ \ B).card + (insert x A₀ ∩ B).card
              = (insert x A₀).card := Finset.card_sdiff_add_card_inter (insert x A₀) B
          have hAB1 : insert x A₀ \ B = {x} := by
            rw [Finset.eq_singleton_iff_unique_mem]
            refine ⟨hxAB, fun u hu => ?_⟩
            by_contra hne
            have h2 : ({u, x} : Finset (Fin n)) ⊆ insert x A₀ \ B := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hu
              · exact (Finset.mem_singleton.mp hz) ▸ hxAB
            have h3 := Finset.card_le_card h2
            rw [Finset.card_insert_of_notMem (by simpa using hne),
              Finset.card_singleton] at h3
            rw [Finset.inter_comm] at hcards2
            rw [hBA1, Finset.card_singleton] at hcards
            omega
          refine ⟨A₀, hA₀S, ?_⟩
          have hsd : symmDiff B A₀ = {w} := by
            ext j
            simp only [Finset.mem_symmDiff, Finset.mem_singleton]
            constructor
            · rintro (⟨hjB, hjA₀⟩ | ⟨hjA₀, hjB⟩)
              · have hjA : j ∉ insert x A₀ := by
                  intro hj
                  rcases Finset.mem_insert.mp hj with rfl | hj
                  · exact hxB hjB
                  · exact hjA₀ hj
                have : j ∈ B \ insert x A₀ := Finset.mem_sdiff.mpr ⟨hjB, hjA⟩
                rw [hBA1] at this
                exact Finset.mem_singleton.mp this
              · have : j ∈ insert x A₀ \ B :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hjA₀, hjB⟩
                rw [hAB1] at this
                have hjx := Finset.mem_singleton.mp this
                exact absurd (hjx ▸ hjA₀) hxA₀
            · rintro rfl
              exact Or.inl ⟨hwB, fun hw => hwA (Finset.mem_insert_of_mem hw)⟩
          rw [hsd, Finset.card_singleton]
        · -- t ≥ 2: drop a non-maximal element of B ∖ A
          have hne2 : ((B \ insert x A₀).erase w).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hwBA]
            omega
          obtain ⟨y, hy⟩ := hne2
          have hyBA : y ∈ B \ insert x A₀ := Finset.mem_of_mem_erase hy
          have hyw : y ≠ w := Finset.ne_of_mem_erase hy
          have hyB : y ∈ B := (Finset.mem_sdiff.mp hyBA).1
          have hyA : y ∉ insert x A₀ := (Finset.mem_sdiff.mp hyBA).2
          refine ⟨B.erase y, ?_, symmDiff_erase_card hyB⟩
          apply initSegSimplicial_downClosed hA₀S
          right
          refine ⟨by rw [Finset.card_erase_of_mem hyB]; omega, w, ?_,
            Finset.mem_erase.mpr ⟨fun he => hyw he.symm, hwB⟩⟩
          have hkey : symmDiff (B.erase y) A₀
              = ((symmDiff B (insert x A₀)).erase x).erase y := by
            have h := symmDiff_erase_cross (A := insert x A₀) (B := B)
              (Finset.mem_insert_self x A₀) hxB hyB hyA
            rwa [Finset.erase_insert hxA₀] at h
          rw [hkey]
          apply le_antisymm
          · apply Finset.max_le
            intro z hz
            have hz2 : z ∈ symmDiff B (insert x A₀) :=
              Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
            exact_mod_cast Finset.le_max_of_eq hz2 hwmax
          · refine Finset.le_max (Finset.mem_erase.mpr ⟨fun he => hyw he.symm, ?_⟩)
            refine Finset.mem_erase.mpr ⟨?_, hwmem⟩
            intro he
            exact hwA (he ▸ Finset.mem_insert_self x A₀)
  · -- A = A₀.erase x: everything below A₀ in card; any down-move wins
    obtain ⟨i, hi⟩ := hBne
    refine ⟨B.erase i, ?_, symmDiff_erase_card hi⟩
    apply initSegSimplicial_downClosed hA₀S
    left
    have hcA : (A₀.erase x).card = A₀.card - 1 := Finset.card_erase_of_mem hxA₀
    have hcB : B.card ≤ A₀.card - 1 := by
      rcases hBA with hc | ⟨hc, -⟩ <;> omega
    have hA₀pos : 0 < A₀.card := Finset.card_pos.mpr ⟨x, hxA₀⟩
    rw [Finset.card_erase_of_mem hi]
    have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega

/-- B4c-key, packaged: `N(initSeg m)` IS the initial segment of its own size
(REUSABLE #1 applied to `closedNbhd_initSeg_downClosed`). -/
theorem closedNbhd_initSeg_eq (m : ℕ) :
    closedNbhd (initSegSimplicial (n := n) m)
      = initSegSimplicial (closedNbhd (initSegSimplicial (n := n) m)).card := by
  refine (initSegSimplicial_eq_of_downClosed rfl ?_ closedNbhd_initSeg_downClosed).symm
  have h := Finset.card_le_univ (closedNbhd (initSegSimplicial (n := n) m))
  simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h

/-! ### ⑤-b-iii-e: B4c comparison (max-algebra) + B4 assembly -/

/-- Universe card bound, deduped. -/
private lemma card_le_two_pow (F : Finset (Finset (Fin n))) : F.card ≤ 2 ^ n := by
  have h := Finset.card_le_univ F
  simpa [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] using h

/-- B4c comparison (consumes the dimension induction (α) via the explicit N-form `ih₀`):
on initial-segment sections, the per-copy boundary contribution does not exceed the
original one.  LHS collapses to `max(|F₁|, ν₀) − |F₀|` by the union-of-initSegs and
B4c-key; RHS dominates both branches of the max. -/
theorem card_union_boundary_initSeg_le {F₀ F₁ : Finset (Finset (Fin n))}
    (ih₀ : (closedNbhd (initSegSimplicial (n := n) F₀.card)).card
      ≤ (closedNbhd F₀).card) :
    ((initSegSimplicial (n := n) F₁.card \ initSegSimplicial (n := n) F₀.card)
        ∪ vertexBoundary (initSegSimplicial (n := n) F₀.card)).card
      ≤ ((F₁ \ F₀) ∪ vertexBoundary F₀).card := by
  classical
  have hF₀2 : F₀.card ≤ 2 ^ n := card_le_two_pow F₀
  have hF₁2 : F₁.card ≤ 2 ^ n := card_le_two_pow F₁
  have hν₀2 : (closedNbhd (initSegSimplicial (n := n) F₀.card)).card ≤ 2 ^ n :=
    card_le_two_pow _
  have hG₀card : (initSegSimplicial (n := n) F₀.card).card = F₀.card :=
    initSegSimplicial_card hF₀2
  have hF₀ν : F₀.card ≤ (closedNbhd (initSegSimplicial (n := n) F₀.card)).card :=
    calc F₀.card = (initSegSimplicial (n := n) F₀.card).card := hG₀card.symm
      _ ≤ _ := Finset.card_le_card (subset_closedNbhd _)
  -- LHS normalization to an initSeg sdiff
  rw [union_boundary_eq_nbhd_sdiff, closedNbhd_initSeg_eq (n := n) F₀.card]
  set ν₀ := (closedNbhd (initSegSimplicial (n := n) F₀.card)).card with hν₀
  have hunion : initSegSimplicial (n := n) F₁.card ∪ initSegSimplicial (n := n) ν₀
      = initSegSimplicial (n := n) (max F₁.card ν₀) := by
    rcases le_total F₁.card ν₀ with h | h
    · rw [Finset.union_eq_right.mpr (initSegSimplicial_mono h), max_eq_right h]
    · rw [Finset.union_eq_left.mpr (initSegSimplicial_mono h), max_eq_left h]
  rw [hunion]
  have hsub : initSegSimplicial (n := n) F₀.card
      ⊆ initSegSimplicial (n := n) (max F₁.card ν₀) :=
    initSegSimplicial_mono (le_trans hF₀ν (le_max_right _ _))
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    initSegSimplicial_card (max_le hF₁2 hν₀2), hG₀card]
  -- RHS dominates both branches
  have h1 : F₁.card - F₀.card ≤ ((F₁ \ F₀) ∪ vertexBoundary F₀).card :=
    le_trans (Finset.le_card_sdiff F₀ F₁)
      (Finset.card_le_card Finset.subset_union_left)
  have h2 : ν₀ - F₀.card ≤ ((F₁ \ F₀) ∪ vertexBoundary F₀).card := by
    have hb := card_closedNbhd F₀
    have hcb : (vertexBoundary F₀).card ≤ ((F₁ \ F₀) ∪ vertexBoundary F₀).card :=
      Finset.card_le_card Finset.subset_union_right
    omega
  omega

/-- B4 COMPLETE: compression does not increase the vertex boundary.
The dimension induction (α) enters ONLY here, as the explicit N-form hypothesis `ih`
(per the agreed induction ledger). -/
theorem card_vertexBoundary_compress_le (i : Fin (k + 1))
    (ℱ : Finset (Finset (Fin (k + 1))))
    (ih : ∀ F : Finset (Finset (Fin k)),
      (closedNbhd (initSegSimplicial (n := k) F.card)).card ≤ (closedNbhd F).card) :
    (vertexBoundary (compress i ℱ)).card ≤ (vertexBoundary ℱ).card := by
  rw [card_vertexBoundary_eq_sections i (compress i ℱ),
    card_vertexBoundary_eq_sections i ℱ,
    sectionMinus_compress, sectionPlus_compress]
  exact Nat.add_le_add (card_union_boundary_initSeg_le (ih _))
    (card_union_boundary_initSeg_le (ih _))

/-! ### ⑤-b-iv-a: B5a — order transport across the i-split (B1-tail deferral repaid;
scope = transport only, per review). -/

/-- Max transports forward along `liftAvoid` (strict monotonicity of `succAbove`). -/
private lemma liftAvoid_max_eq {i : Fin (k + 1)} {D : Finset (Fin k)} {w : Fin k}
    (hw : D.max = (w : WithBot (Fin k))) :
    (liftAvoid i D).max = (i.succAbove w : WithBot (Fin (k + 1))) := by
  apply le_antisymm
  · apply Finset.max_le
    intro z hz
    simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    have hle : d ≤ w := by
      exact_mod_cast Finset.le_max_of_eq hd hw
    exact_mod_cast (Fin.strictMono_succAbove i).monotone hle
  · apply Finset.le_max
    simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb]
    exact ⟨w, Finset.mem_of_max hw, rfl⟩

/-- Max transports backward along `liftAvoid`. -/
private lemma max_eq_of_liftAvoid_max {i : Fin (k + 1)} {D : Finset (Fin k)}
    {j : Fin (k + 1)} (hj : (liftAvoid i D).max = (j : WithBot (Fin (k + 1)))) :
    ∃ w : Fin k, D.max = (w : WithBot (Fin k)) ∧ i.succAbove w = j := by
  have hjmem : j ∈ liftAvoid i D := Finset.mem_of_max hj
  simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb] at hjmem
  obtain ⟨w, hwD, hwj⟩ := hjmem
  refine ⟨w, ?_, hwj⟩
  apply le_antisymm
  · apply Finset.max_le
    intro d hd
    have hmem : i.succAbove d ∈ liftAvoid i D := by
      simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb]
      exact ⟨d, hd, rfl⟩
    have hle : i.succAbove d ≤ j := by
      exact_mod_cast Finset.le_max_of_eq hmem hj
    rw [← hwj] at hle
    exact_mod_cast ((Fin.strictMono_succAbove i).le_iff_le).mp hle
  · exact Finset.le_max hwD

/-- B5a (bottom): the ambient simplicial order restricted to the bottom copy IS the
`Fin k` simplicial order. -/
theorem simplicialLT_liftAvoid_iff {i : Fin (k + 1)} {A B : Finset (Fin k)} :
    simplicialLT (liftAvoid i A) (liftAvoid i B) ↔ simplicialLT A B := by
  unfold simplicialLT
  rw [liftAvoid_card, liftAvoid_card, symmDiff_liftAvoid]
  constructor
  · rintro (h | ⟨hc, j, hj, hjA⟩)
    · exact Or.inl h
    · obtain ⟨w, hw, hwj⟩ := max_eq_of_liftAvoid_max hj
      refine Or.inr ⟨hc, w, hw, ?_⟩
      subst hwj
      simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb] at hjA
      obtain ⟨d, hd, hde⟩ := hjA
      rwa [(Fin.succAbove_right_injective (p := i)) hde] at hd
  · rintro (h | ⟨hc, w, hw, hwA⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hc, i.succAbove w, liftAvoid_max_eq hw, ?_⟩
      simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb]
      exact ⟨w, hwA, rfl⟩

/-- B5a (top): same, for the top copy (`insert i` cancels out of the symmDiff). -/
theorem simplicialLT_insert_liftAvoid_iff {i : Fin (k + 1)} {A B : Finset (Fin k)} :
    simplicialLT (insert i (liftAvoid i A)) (insert i (liftAvoid i B))
      ↔ simplicialLT A B := by
  unfold simplicialLT
  rw [Finset.card_insert_of_notMem (not_mem_liftAvoid_self i A),
    Finset.card_insert_of_notMem (not_mem_liftAvoid_self i B),
    liftAvoid_card, liftAvoid_card,
    symmDiff_insert_insert (not_mem_liftAvoid_self i A) (not_mem_liftAvoid_self i B),
    symmDiff_liftAvoid]
  constructor
  · rintro (h | ⟨hc, j, hj, hjA⟩)
    · exact Or.inl (by omega)
    · obtain ⟨w, hw, hwj⟩ := max_eq_of_liftAvoid_max hj
      refine Or.inr ⟨by omega, w, hw, ?_⟩
      subst hwj
      rcases Finset.mem_insert.mp hjA with he | hjA'
      · exact absurd he (Fin.succAbove_ne i w)
      · simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb] at hjA'
        obtain ⟨d, hd, hde⟩ := hjA'
        rwa [(Fin.succAbove_right_injective (p := i)) hde] at hd
  · rintro (h | ⟨hc, w, hw, hwA⟩)
    · exact Or.inl (by omega)
    · refine Or.inr ⟨by omega, i.succAbove w, liftAvoid_max_eq hw, ?_⟩
      apply Finset.mem_insert_of_mem
      simp only [liftAvoid, Finset.mem_map, Fin.coe_succAboveEmb]
      exact ⟨w, hwA, rfl⟩

/-! ### ⑤-b-iv-b: B5b (straddle) + B5c (rigidity)
Source cross-check (belt-and-braces, DONE): Berkeley STAT 206A scribe (Schoenebeck),
Lemma 4 verbatim: "If Cᵢ(B) = B for all i, then either B = Lₘ OR m = 2^(n−1) and
B = L_{m−1} ∪ {(1,0,…,0)}" — exactly the half-size swap dichotomy discovered
computationally in ⑤-b-iv-0 (edge/lex setting there; structure identical). -/

/-- Fully compressed: fixed by the compression in every direction. -/
def FullyCompressed (ℱ : Finset (Finset (Fin (k + 1)))) : Prop :=
  ∀ i : Fin (k + 1), compress i ℱ = ℱ

private lemma sectionMinus_eq_initSeg_of_fc {ℱ : Finset (Finset (Fin (k + 1)))}
    (hfc : FullyCompressed ℱ) (i : Fin (k + 1)) :
    sectionMinus i ℱ = initSegSimplicial (sectionMinus i ℱ).card := by
  have h := sectionMinus_compress i ℱ
  rwa [hfc i] at h

private lemma sectionPlus_eq_initSeg_of_fc {ℱ : Finset (Finset (Fin (k + 1)))}
    (hfc : FullyCompressed ℱ) (i : Fin (k + 1)) :
    sectionPlus i ℱ = initSegSimplicial (sectionPlus i ℱ).card := by
  have h := sectionPlus_compress i ℱ
  rwa [hfc i] at h

/-- B5b (straddle): a violation pair of a fully-compressed family straddles EVERY
direction, hence is a complementary pair. -/
theorem straddle_of_fullyCompressed {ℱ : Finset (Finset (Fin (k + 1)))}
    (hfc : FullyCompressed ℱ) {C D : Finset (Fin (k + 1))}
    (hC : C ∈ ℱ) (hD : D ∉ ℱ) (hDC : simplicialLT D C) : D = Cᶜ := by
  have htop : ∀ i : Fin (k + 1), i ∈ D → i ∈ C → False := by
    intro i hiD hiC
    have hCr : C = insert i (liftAvoid i (pullAvoid i (C.erase i))) := by
      rw [liftAvoid_pullAvoid (Finset.notMem_erase i C), Finset.insert_erase hiC]
    have hDr : D = insert i (liftAvoid i (pullAvoid i (D.erase i))) := by
      rw [liftAvoid_pullAvoid (Finset.notMem_erase i D), Finset.insert_erase hiD]
    rw [hCr] at hC; rw [hDr] at hD
    rw [hCr, hDr, simplicialLT_insert_liftAvoid_iff] at hDC
    rw [insert_liftAvoid_mem_iff, sectionPlus_eq_initSeg_of_fc hfc i] at hC hD
    exact hD (initSegSimplicial_downClosed hC hDC)
  have hbot : ∀ i : Fin (k + 1), i ∉ D → i ∉ C → False := by
    intro i hiD hiC
    have hCr : C = liftAvoid i (pullAvoid i C) := (liftAvoid_pullAvoid hiC).symm
    have hDr : D = liftAvoid i (pullAvoid i D) := (liftAvoid_pullAvoid hiD).symm
    rw [hCr] at hC; rw [hDr] at hD
    rw [hCr, hDr, simplicialLT_liftAvoid_iff] at hDC
    rw [liftAvoid_mem_iff, sectionMinus_eq_initSeg_of_fc hfc i] at hC hD
    exact hD (initSegSimplicial_downClosed hC hDC)
  ext j
  rw [Finset.mem_compl]
  constructor
  · intro hjD hjC
    exact htop j hjD hjC
  · intro hjC
    by_contra hjD
    exact hbot j hjD hjC

/-- Rank reflects the order (converse of `rank_lt_of_lt`, via trichotomy). -/
private lemma simplicialLT_of_rank_lt {A B : Finset (Fin n)} (h : rank A < rank B) :
    simplicialLT A B := by
  rcases simplicialLT_trichotomous A B with h1 | rfl | h1
  · exact h1
  · omega
  · exact absurd (rank_lt_of_lt h1) (by omega)

/-- Every rank value `< 2^n` is attained. -/
private lemma exists_rank_eq {r : ℕ} (hr : r < 2 ^ n) :
    ∃ A : Finset (Fin n), rank A = r := by
  have h : r ∈ Finset.range (2 ^ n) := Finset.mem_range.mpr hr
  rw [← rank_image_univ] at h
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp h
  exact ⟨A, hA⟩

/-- B5c (rigidity): a fully-compressed family is the initial segment of its size, or the
half-boundary SWAP family (initSeg with its last element `D` traded for its complement
`Dᶜ`, the order-successor) — the source's Lemma 4 shape. -/
theorem fullyCompressed_eq_initSeg_or_swap {ℱ : Finset (Finset (Fin (k + 1)))}
    (hfc : FullyCompressed ℱ) :
    ℱ = initSegSimplicial ℱ.card
      ∨ ∃ D : Finset (Fin (k + 1)),
          rank D + 1 = ℱ.card ∧ rank Dᶜ = ℱ.card ∧
          ℱ = insert Dᶜ ((initSegSimplicial ℱ.card).erase D) := by
  classical
  by_cases heq : ℱ = initSegSimplicial ℱ.card
  · exact Or.inl heq
  right
  have hm2 : ℱ.card ≤ 2 ^ (k + 1) := card_le_two_pow ℱ
  have hScard : (initSegSimplicial (n := k + 1) ℱ.card).card = ℱ.card :=
    initSegSimplicial_card hm2
  have hFS : (ℱ \ initSegSimplicial ℱ.card).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact heq (Finset.eq_of_subset_of_card_le h (by omega))
  have hSF : (initSegSimplicial ℱ.card \ ℱ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [Finset.sdiff_eq_empty_iff_subset] at h
    exact heq (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨C, hCmem⟩ := hFS
  obtain ⟨D, hDmem⟩ := hSF
  obtain ⟨hCF, hCS⟩ := Finset.mem_sdiff.mp hCmem
  obtain ⟨hDS, hDF⟩ := Finset.mem_sdiff.mp hDmem
  have hrD : rank D < ℱ.card := by
    simpa [initSegSimplicial, Finset.mem_filter] using hDS
  have hrC : ¬ rank C < ℱ.card := by
    simpa [initSegSimplicial, Finset.mem_filter] using hCS
  have hDCc : D = Cᶜ :=
    straddle_of_fullyCompressed hfc hCF hDF (simplicialLT_of_rank_lt (by omega))
  have hFSsing : ℱ \ initSegSimplicial ℱ.card = {C} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hCmem, fun C' hC' => ?_⟩
    obtain ⟨hC'F, hC'S⟩ := Finset.mem_sdiff.mp hC'
    have hrC' : ¬ rank C' < ℱ.card := by
      simpa [initSegSimplicial, Finset.mem_filter] using hC'S
    have h := straddle_of_fullyCompressed hfc hC'F hDF
      (simplicialLT_of_rank_lt (by omega))
    have h2 : C' = Dᶜ := by rw [h, compl_compl]
    rw [h2, hDCc, compl_compl]
  have hSFsing : initSegSimplicial ℱ.card \ ℱ = {D} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨hDmem, fun D' hD' => ?_⟩
    obtain ⟨hD'S, hD'F⟩ := Finset.mem_sdiff.mp hD'
    have hrD' : rank D' < ℱ.card := by
      simpa [initSegSimplicial, Finset.mem_filter] using hD'S
    have h := straddle_of_fullyCompressed hfc hCF hD'F
      (simplicialLT_of_rank_lt (by omega))
    rw [h, ← hDCc]
  have hm1 : 1 ≤ ℱ.card := by
    have := Finset.card_pos.mpr ⟨D, hDS⟩
    omega
  have hrD1 : rank D = ℱ.card - 1 := by
    by_contra hne
    obtain ⟨E, hE⟩ := exists_rank_eq (n := k + 1) (r := ℱ.card - 1) (by omega)
    have hES : E ∈ initSegSimplicial (n := k + 1) ℱ.card := by
      simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hED : E ≠ D := fun h => hne (h ▸ hE)
    have hEF : E ∈ ℱ := by
      by_contra hEF
      have hmem : E ∈ initSegSimplicial ℱ.card \ ℱ := Finset.mem_sdiff.mpr ⟨hES, hEF⟩
      rw [hSFsing] at hmem
      exact hED (Finset.mem_singleton.mp hmem)
    have h := straddle_of_fullyCompressed hfc hEF hDF
      (simplicialLT_of_rank_lt (by omega))
    have hEC : E = C := by
      have h2 : E = Dᶜ := by rw [h, compl_compl]
      rw [h2, hDCc, compl_compl]
    exact hCS (hEC ▸ hES)
  have hrC1 : rank C = ℱ.card := by
    by_contra hne
    have hCr2 : rank C < 2 ^ (k + 1) := rank_lt_two_pow C
    obtain ⟨E, hE⟩ := exists_rank_eq (n := k + 1) (r := ℱ.card) (by omega)
    have hES : E ∉ initSegSimplicial (n := k + 1) ℱ.card := by
      simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hEC : E ≠ C := fun h => hne (h ▸ hE)
    have hEF : E ∉ ℱ := by
      intro hEF
      have hmem : E ∈ ℱ \ initSegSimplicial ℱ.card := Finset.mem_sdiff.mpr ⟨hEF, hES⟩
      rw [hFSsing] at hmem
      exact hEC (Finset.mem_singleton.mp hmem)
    have h := straddle_of_fullyCompressed hfc hCF hEF
      (simplicialLT_of_rank_lt (by omega))
    have hED : E = D := by rw [h, ← hDCc]
    rw [hED] at hE
    omega
  refine ⟨D, by omega, ?_, ?_⟩
  · have : Dᶜ = C := by rw [hDCc, compl_compl]
    rw [this]
    omega
  · have hDCc2 : Dᶜ = C := by rw [hDCc, compl_compl]
    rw [hDCc2]
    ext T
    constructor
    · intro hT
      by_cases hTS : T ∈ initSegSimplicial (n := k + 1) ℱ.card
      · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hTS⟩)
        rintro rfl
        exact hDF hT
      · have hmem : T ∈ ℱ \ initSegSimplicial ℱ.card := Finset.mem_sdiff.mpr ⟨hT, hTS⟩
        rw [hFSsing] at hmem
        exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hmem))
    · intro hT
      rcases Finset.mem_insert.mp hT with rfl | hT2
      · exact hCF
      · obtain ⟨hTD, hTS⟩ := Finset.mem_erase.mp hT2
        by_contra hTF
        have hmem : T ∈ initSegSimplicial ℱ.card \ ℱ := Finset.mem_sdiff.mpr ⟨hTS, hTF⟩
        rw [hSFsing] at hmem
        exact hTD (Finset.mem_singleton.mp hmem)

/-! ### ⑤-b-iv-c: B5d — N lower bound for the swap family (infrastructure layer) -/

/-- Closed neighborhoods are monotone. -/
private lemma closedNbhd_mono {F G : Finset (Finset (Fin n))} (h : F ⊆ G) :
    closedNbhd F ⊆ closedNbhd G := by
  intro T hT
  simp only [closedNbhd, Finset.mem_union, vertexBoundary, Finset.mem_filter,
    Finset.mem_univ, true_and] at hT ⊢
  rcases hT with hT | ⟨hTout, S, hS, hd⟩
  · exact Or.inl (h hT)
  · by_cases hTG : T ∈ G
    · exact Or.inl hTG
    · exact Or.inr ⟨hTG, S, h hS, hd⟩

/-- Members' neighbors are in the closed neighborhood. -/
private lemma mem_closedNbhd_of_adj {F : Finset (Finset (Fin n))}
    {S T : Finset (Fin n)} (hS : S ∈ F) (hd : (symmDiff T S).card = 1) :
    T ∈ closedNbhd F := by
  simp only [closedNbhd, Finset.mem_union, vertexBoundary, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hT : T ∈ F
  · exact Or.inl hT
  · exact Or.inr ⟨hT, S, hS, hd⟩

/-- Peeling the top element of an initial segment (rank-injectivity ext). -/
private lemma initSeg_erase_top {D : Finset (Fin n)} :
    (initSegSimplicial (n := n) (rank D + 1)).erase D = initSegSimplicial (rank D) := by
  ext T
  simp only [Finset.mem_erase, initSegSimplicial, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hne, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact h
    · exact absurd (rank_injective h) hne
  · intro h
    refine ⟨fun he => ?_, by omega⟩
    subst he
    omega

/-- Rebuilding an initial segment by inserting its top element. -/
private lemma initSeg_insert_top {D : Finset (Fin n)} :
    initSegSimplicial (n := n) (rank D + 1) = insert D (initSegSimplicial (rank D)) := by
  rw [← initSeg_erase_top (D := D)]
  rw [Finset.insert_erase]
  simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- `univ.max` is the top element `Fin.last k`. -/
private lemma univ_max_eq :
    (Finset.univ : Finset (Fin (k + 1))).max = ((Fin.last k : Fin (k + 1)) : WithBot (Fin (k + 1))) := by
  apply le_antisymm
  · exact Finset.max_le fun y _ => by exact_mod_cast Fin.le_last y
  · exact Finset.le_max (Finset.mem_univ _)

/-- For `n ≥ 3` the swap pivot contains `0` (the successor-complement structure forces
it; a between-element would contradict `rank Dᶜ = rank D + 1`). -/
private lemma zero_mem_of_succ_compl {D : Finset (Fin (k + 1))} (hk : 2 ≤ k)
    (hsucc : rank Dᶜ = rank D + 1) : (0 : Fin (k + 1)) ∈ D := by
  by_contra h0D
  have hDC : simplicialLT D Dᶜ := simplicialLT_of_rank_lt (by omega)
  have hccard : Dᶜ.card = (k + 1) - D.card := by
    rw [Finset.card_compl]
    simp [Fintype.card_fin]
  have hDne : D.Nonempty := by
    rcases Finset.eq_empty_or_nonempty D with rfl | h
    · exfalso
      have h1 : rank (∅ : Finset (Fin (k + 1))) = 0 := by
        unfold rank
        rw [Finset.card_eq_zero]
        ext B
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro (hc | ⟨hc, i, hmax, -⟩)
        · simp at hc
        · have hB : B = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
          subst hB
          rw [symmDiff_self] at hmax
          simp [Finset.bot_eq_empty, Finset.max_empty] at hmax
      have h2 : rank (∅ : Finset (Fin (k + 1)))ᶜ = 2 ^ (k + 1) - 1 := by
        have h3 : (∅ : Finset (Fin (k + 1)))ᶜ = Finset.univ := by simp
        rw [h3]
        unfold rank
        have h4 : {B ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))) |
            simplicialLT B Finset.univ} = Finset.univ.erase Finset.univ := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true]
          constructor
          · intro h
            rintro rfl
            exact simplicialLT_irrefl _ h
          · intro h
            left
            have hlt : B.card ≤ k + 1 := by
              have := Finset.card_le_univ B
              simpa [Fintype.card_fin] using this
            have hne : B.card ≠ k + 1 := by
              intro hc
              exact h (Finset.eq_univ_of_card B (by simpa [Fintype.card_fin] using hc))
            have : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by
              simp [Fintype.card_fin]
            omega
        rw [h4, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_finset, Fintype.card_fin]
      have hpow : (4 : ℕ) ≤ 2 ^ (k + 1) := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · exact h
  rcases hDC with hcard | ⟨hcard, w, hwmax, hwD⟩
  · -- |D| < |Dᶜ|: between-element E = insert 0 (D.erase x)
    obtain ⟨x, hx⟩ := hDne
    have hx0 : x ≠ 0 := fun he => h0D (he ▸ hx)
    set E := insert (0 : Fin (k + 1)) (D.erase x) with hE
    have h0E : (0 : Fin (k + 1)) ∉ D.erase x := fun h => h0D (Finset.mem_of_mem_erase h)
    have hEcard : E.card = D.card := by
      rw [hE, Finset.card_insert_of_notMem h0E, Finset.card_erase_of_mem hx]
      have : 0 < D.card := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hsdE : symmDiff D E = {x, 0} := by
      ext z
      simp only [hE, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hx, hx0]
      · by_cases hz0 : z = 0
        · subst hz0; simp [h0D, hzx]
        · simp [hzx, hz0]
    have hDE : simplicialLT D E := by
      right
      refine ⟨hEcard.symm, x, ?_, hx⟩
      rw [hsdE]
      apply le_antisymm
      · apply Finset.max_le
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact le_refl _
        · rw [Finset.mem_singleton.mp hz]
          exact_mod_cast Fin.zero_le x
      · exact Finset.le_max (Finset.mem_insert_self x {0})
    have hEC : simplicialLT E Dᶜ := by
      left
      omega
    have h1 := rank_lt_of_lt hDE
    have h2 := rank_lt_of_lt hEC
    omega
  · -- tie: top ∈ D, then E with x ≠ top
    have hwtop : w = Fin.last k := by
      have hsd : symmDiff D Dᶜ = Finset.univ := by
        rw [symmDiff_compl_self, Finset.top_eq_univ]
      rw [hsd, univ_max_eq] at hwmax
      exact_mod_cast hwmax.symm
    subst hwtop
    have htopD : Fin.last k ∈ D := hwD
    have hcard2 : 2 * D.card = k + 1 := by omega
    have hD2 : 2 ≤ D.card := by omega
    have hne2 : (D.erase (Fin.last k)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem htopD]
      omega
    obtain ⟨x, hxmem⟩ := hne2
    have hx : x ∈ D := Finset.mem_of_mem_erase hxmem
    have hxtop : x ≠ Fin.last k := Finset.ne_of_mem_erase hxmem
    have hx0 : x ≠ 0 := fun he => h0D (he ▸ hx)
    set E := insert (0 : Fin (k + 1)) (D.erase x) with hE
    have h0E : (0 : Fin (k + 1)) ∉ D.erase x := fun h => h0D (Finset.mem_of_mem_erase h)
    have hEcard : E.card = D.card := by
      rw [hE, Finset.card_insert_of_notMem h0E, Finset.card_erase_of_mem hx]
      omega
    have hsdE : symmDiff D E = {x, 0} := by
      ext z
      simp only [hE, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_singleton]
      by_cases hzx : z = x
      · subst hzx; simp [hx, hx0]
      · by_cases hz0 : z = 0
        · subst hz0; simp [h0D, hzx]
        · simp [hzx, hz0]
    have hDE : simplicialLT D E := by
      right
      refine ⟨hEcard.symm, x, ?_, hx⟩
      rw [hsdE]
      apply le_antisymm
      · apply Finset.max_le
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact le_refl _
        · rw [Finset.mem_singleton.mp hz]
          exact_mod_cast Fin.zero_le x
      · exact Finset.le_max (Finset.mem_insert_self x {0})
    have hEC : simplicialLT E Dᶜ := by
      right
      have htopE : Fin.last k ∈ E := by
        rw [hE]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxtop.symm, htopD⟩)
      have htopC : Fin.last k ∉ Dᶜ := by
        rw [Finset.mem_compl]
        simp [htopD]
      have hmemsd : Fin.last k ∈ symmDiff E Dᶜ :=
        Finset.mem_symmDiff.mpr (Or.inl ⟨htopE, htopC⟩)
      refine ⟨by omega, Fin.last k, ?_, htopE⟩
      apply le_antisymm
      · exact Finset.max_le fun y _ => by exact_mod_cast Fin.le_last y
      · exact Finset.le_max hmemsd
    have h1 := rank_lt_of_lt hDE
    have h2 := rank_lt_of_lt hEC
    omega

/-- B5d core (n ≥ 3, i.e. `2 ≤ k`): the swap family's closed neighborhood is at least
the initial segment's.  Counting: LHS ⊆ X ∪ N⁰(D), RHS ⊇ X ∪ N⁰(Dᶜ), and
`T ↦ Tᶜ` injects `N⁰(D) ∖ X` into `N⁰(Dᶜ) ∖ X` (the dagger: for `T` near `D`,
`Tᶜ ∈ X → T ∈ X`, using `0 ∈ D` for up-neighbors and down-closedness elsewhere). -/
private lemma closedNbhd_swap_card_le_core {D : Finset (Fin (k + 1))} (hk : 2 ≤ k)
    (hsucc : rank Dᶜ = rank D + 1) :
    (closedNbhd (initSegSimplicial (n := k + 1) (rank D + 1))).card
      ≤ (closedNbhd (insert Dᶜ (initSegSimplicial (n := k + 1) (rank D)))).card := by
  classical
  have h0D : (0 : Fin (k + 1)) ∈ D := zero_mem_of_succ_compl hk hsucc
  have hDC : simplicialLT D Dᶜ := simplicialLT_of_rank_lt (by omega)
  have hccard : Dᶜ.card = (k + 1) - D.card := by
    rw [Finset.card_compl]
    simp [Fintype.card_fin]
  have hcard2 : 2 * D.card ≤ k + 1 := by
    rcases hDC with h | ⟨h, -⟩ <;> omega
  set X := closedNbhd (initSegSimplicial (n := k + 1) (rank D)) with hX
  set ND := insert D {T ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))) |
    (symmDiff T D).card = 1} with hND
  set NC := insert Dᶜ {T ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))) |
    (symmDiff T Dᶜ).card = 1} with hNC
  -- LHS ⊆ X ∪ ND
  have hA : closedNbhd (initSegSimplicial (n := k + 1) (rank D + 1)) ⊆ X ∪ ND := by
    intro T hT
    rw [initSeg_insert_top] at hT
    simp only [closedNbhd, Finset.mem_union, vertexBoundary, Finset.mem_filter,
      Finset.mem_univ, true_and] at hT
    rcases hT with hT | ⟨hTout, S, hS, hd⟩
    · rcases Finset.mem_insert.mp hT with rfl | hT2
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _ (subset_closedNbhd _ hT2)
    · rcases Finset.mem_insert.mp hS with rfl | hS2
      · refine Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr ?_))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hd
      · exact Finset.mem_union_left _ (mem_closedNbhd_of_adj hS2 hd)
  -- X ∪ NC ⊆ RHS
  have hB : X ∪ NC ⊆ closedNbhd (insert Dᶜ (initSegSimplicial (n := k + 1) (rank D))) := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · exact closedNbhd_mono (Finset.subset_insert _ _) hT
    · rcases Finset.mem_insert.mp hT with rfl | hT2
      · exact subset_closedNbhd _ (Finset.mem_insert_self _ _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT2
        exact mem_closedNbhd_of_adj (Finset.mem_insert_self Dᶜ _) hT2
  -- the dagger
  have hdag : ∀ T ∈ ND, Tᶜ ∈ X → T ∈ X := by
    intro T hTND hTcX
    rcases Finset.mem_insert.mp hTND with rfl | hT2
    · exact closedNbhd_initSeg_downClosed _ hTcX _ hDC
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT2
      rcases eq_insert_or_erase_of_symmDiff_card_one hT2 with ⟨j, hjD, rfl⟩ | ⟨j, hjD, rfl⟩
      · -- up-neighbor: T.erase 0 lands strictly before D
        have hj0 : j ≠ 0 := fun he => hjD (he ▸ h0D)
        have h0T : (0 : Fin (k + 1)) ∈ insert j D := Finset.mem_insert_of_mem h0D
        have hsd : symmDiff ((insert j D).erase 0) D = {j, 0} := by
          ext z
          simp only [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton]
          by_cases hzj : z = j
          · subst hzj; simp [hjD, hj0]
          · by_cases hz0 : z = 0
            · subst hz0; simp [h0D, hzj]
            · simp [hzj, hz0]
        have hlt : simplicialLT ((insert j D).erase 0) D := by
          right
          refine ⟨?_, j, ?_, ?_⟩
          · rw [Finset.card_erase_of_mem h0T, Finset.card_insert_of_notMem hjD]
            have : 0 < D.card := Finset.card_pos.mpr ⟨0, h0D⟩
            omega
          · rw [hsd]
            apply le_antisymm
            · apply Finset.max_le
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact le_refl _
              · rw [Finset.mem_singleton.mp hz]
                exact_mod_cast Fin.zero_le j
            · exact Finset.le_max (Finset.mem_insert_self j {0})
          · exact Finset.mem_erase.mpr ⟨hj0, Finset.mem_insert_self j D⟩
        have hmem : (insert j D).erase 0 ∈ initSegSimplicial (n := k + 1) (rank D) := by
          simp only [initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
          exact rank_lt_of_lt hlt
        exact mem_closedNbhd_of_adj hmem (symmDiff_erase_card h0T)
      · -- down-neighbor: strictly smaller than its complement, down-closedness closes
        have hce : (D.erase j).card = D.card - 1 := Finset.card_erase_of_mem hjD
        have hlt : simplicialLT (D.erase j) (D.erase j)ᶜ := by
          left
          rw [Finset.card_compl]
          simp only [Fintype.card_fin]
          have hpos : 0 < D.card := Finset.card_pos.mpr ⟨j, hjD⟩
          omega
        exact closedNbhd_initSeg_downClosed _ hTcX _ hlt
  -- inject ND ∖ X into NC ∖ X by complementation
  have hinj : (ND \ X).card ≤ (NC \ X).card := by
    apply Finset.card_le_card_of_injOn (fun T => Tᶜ)
    · intro T hT
      rw [Finset.mem_coe] at hT
      obtain ⟨hTND, hTX⟩ := Finset.mem_sdiff.mp hT
      refine Finset.mem_coe.mpr
        (Finset.mem_sdiff.mpr ⟨?_, fun hc => hTX (hdag T hTND hc)⟩)
      rcases Finset.mem_insert.mp hTND with rfl | hT2
      · exact Finset.mem_insert_self _ _
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT2
        refine Finset.mem_insert.mpr (Or.inr ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [compl_symmDiff_compl]
    · intro a _ b _ h
      exact compl_injective h
  -- assemble
  have hcount1 : (X ∪ ND).card = X.card + (ND \ X).card := by
    rw [← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  have hcount2 : (X ∪ NC).card = X.card + (NC \ X).card := by
    rw [← Finset.union_sdiff_self_eq_union,
      Finset.card_union_of_disjoint Finset.disjoint_sdiff]
  calc (closedNbhd (initSegSimplicial (n := k + 1) (rank D + 1))).card
      ≤ (X ∪ ND).card := Finset.card_le_card hA
    _ = X.card + (ND \ X).card := hcount1
    _ ≤ X.card + (NC \ X).card := by omega
    _ = (X ∪ NC).card := hcount2.symm
    _ ≤ _ := Finset.card_le_card hB

/-- B5d: the swap family (right branch of the dichotomy) has closed neighborhood at
least the initial segment's — stated in the exact shape produced by
`fullyCompressed_eq_initSeg_or_swap`.  Small dimensions (`k < 2`) are finite checks. -/
theorem closedNbhd_swap_card_le {D : Finset (Fin (k + 1))}
    (hsucc : rank Dᶜ = rank D + 1) :
    (closedNbhd (initSegSimplicial (n := k + 1) (rank D + 1))).card
      ≤ (closedNbhd (insert Dᶜ ((initSegSimplicial (n := k + 1) (rank D + 1)).erase D))).card := by
  rw [initSeg_erase_top]
  match k, D, hsucc with
  | 0, D, hsucc => revert hsucc; revert D; decide
  | 1, D, hsucc => revert hsucc; revert D; decide
  | (K + 2), D, hsucc => exact closedNbhd_swap_card_le_core (by omega) hsucc

/-! ### ⑤-b-v: B7 — final assembly (wf measure + dimension induction) -/

/-- Set-level partition: a family IS its two lifted sections. -/
private lemma family_eq_sections (i : Fin (k + 1)) (F : Finset (Finset (Fin (k + 1)))) :
    F = (sectionMinus i F).image (liftAvoid i)
      ∪ (sectionPlus i F).image (fun A => insert i (liftAvoid i A)) := by
  ext T
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hT
    by_cases hiT : i ∈ T
    · right
      refine ⟨pullAvoid i (T.erase i), ?_, ?_⟩
      · rw [← insert_liftAvoid_mem_iff (i := i) (ℱ := F), liftAvoid_pullAvoid
          (Finset.notMem_erase i T), Finset.insert_erase hiT]
        exact hT
      · rw [liftAvoid_pullAvoid (Finset.notMem_erase i T), Finset.insert_erase hiT]
    · left
      refine ⟨pullAvoid i T, ?_, liftAvoid_pullAvoid hiT⟩
      rw [← liftAvoid_mem_iff (i := i) (ℱ := F), liftAvoid_pullAvoid hiT]
      exact hT
  · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
    · exact liftAvoid_mem_iff.mpr hA
    · exact insert_liftAvoid_mem_iff.mpr hA

/-- Initial segments strictly minimize any simplicialLT-strictly-monotone weight among
families of their size (cross-pair exchange: everything the segment keeps is smaller
than everything the other family keeps). -/
private lemma sum_initSeg_lt {φ : Finset (Fin n) → ℕ}
    (hφ : ∀ {A B : Finset (Fin n)}, simplicialLT A B → φ A < φ B)
    {G : Finset (Finset (Fin n))} (hne : G ≠ initSegSimplicial (n := n) G.card) :
    ∑ A ∈ initSegSimplicial (n := n) G.card, φ A < ∑ A ∈ G, φ A := by
  classical
  set I := initSegSimplicial (n := n) G.card with hI
  have hIcard : I.card = G.card := initSegSimplicial_card (card_le_two_pow G)
  have hcard_eq : (G \ I).card = (I \ G).card := by
    have h1 := Finset.card_sdiff_add_card_inter G I
    have h2 := Finset.card_sdiff_add_card_inter I G
    rw [Finset.inter_comm] at h2
    omega
  have hGne : (G \ I).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (G \ I) with he | h
    · exfalso
      rw [Finset.sdiff_eq_empty_iff_subset] at he
      exact hne (Finset.eq_of_subset_of_card_le he (by omega))
    · exact h
  have hIne : (I \ G).Nonempty := by
    rw [← Finset.card_pos, ← hcard_eq, Finset.card_pos]
    exact hGne
  have hcross : ∀ b ∈ I \ G, ∀ a ∈ G \ I, φ b < φ a := by
    intro b hb a ha
    have hbI : b ∈ I := (Finset.mem_sdiff.mp hb).1
    have haI : a ∉ I := (Finset.mem_sdiff.mp ha).2
    simp only [hI, initSegSimplicial, Finset.mem_filter, Finset.mem_univ, true_and]
      at hbI haI
    exact hφ (simplicialLT_of_rank_lt (by omega))
  -- split both sums over the common part
  have hsplit1 : ∑ A ∈ I \ (I ∩ G), φ A + ∑ A ∈ I ∩ G, φ A = ∑ A ∈ I, φ A :=
    Finset.sum_sdiff Finset.inter_subset_left
  have hsplit2 : ∑ A ∈ G \ (I ∩ G), φ A + ∑ A ∈ I ∩ G, φ A = ∑ A ∈ G, φ A := by
    have h := Finset.sum_sdiff (f := φ)
      (Finset.inter_subset_right : I ∩ G ⊆ G)
    exact h
  rw [Finset.sdiff_inter_self_left] at hsplit1
  have hGsd : G \ (I ∩ G) = G \ I := by
    rw [Finset.inter_comm]
    exact Finset.sdiff_inter_self_left G I
  rw [hGsd] at hsplit2
  -- strict comparison of the two exclusive parts via max/min bounds
  obtain ⟨bmax, hbmaxmem, hbmax⟩ := Finset.exists_max_image (I \ G) φ hIne
  obtain ⟨amin, haminmem, hamin⟩ := Finset.exists_min_image (G \ I) φ hGne
  have hlt : φ bmax < φ amin := hcross bmax hbmaxmem amin haminmem
  have hup : ∑ A ∈ I \ G, φ A ≤ (I \ G).card * φ bmax := by
    calc ∑ A ∈ I \ G, φ A ≤ ∑ _A ∈ I \ G, φ bmax := Finset.sum_le_sum hbmax
      _ = (I \ G).card * φ bmax := by rw [Finset.sum_const, smul_eq_mul]
  have hdown : (G \ I).card * φ amin ≤ ∑ A ∈ G \ I, φ A := by
    calc (G \ I).card * φ amin = ∑ _A ∈ G \ I, φ amin := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ G \ I, φ A := Finset.sum_le_sum hamin
  have htpos : 0 < (G \ I).card := Finset.card_pos.mpr hGne
  have hmul : (I \ G).card * φ bmax < (G \ I).card * φ amin := by
    rw [hcard_eq]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  omega

/-- Weak form of the minimization. -/
private lemma sum_initSeg_le {φ : Finset (Fin n) → ℕ}
    (hφ : ∀ {A B : Finset (Fin n)}, simplicialLT A B → φ A < φ B)
    (G : Finset (Finset (Fin n))) :
    ∑ A ∈ initSegSimplicial (n := n) G.card, φ A ≤ ∑ A ∈ G, φ A := by
  by_cases h : G = initSegSimplicial (n := n) G.card
  · conv_rhs => rw [h]
  · exact le_of_lt (sum_initSeg_lt hφ h)

/-- The image-union of the two sections is disjoint (generic family). -/
private lemma sections_image_disjoint (i : Fin (k + 1))
    (G H : Finset (Finset (Fin k))) :
    Disjoint (G.image (liftAvoid i)) (H.image fun A => insert i (liftAvoid i A)) := by
  rw [Finset.disjoint_left]
  rintro S hS1 hS2
  obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp hS1
  obtain ⟨B, -, hSB⟩ := Finset.mem_image.mp hS2
  exact not_mem_liftAvoid_self i A (hSB ▸ Finset.mem_insert_self i (liftAvoid i B))

/-- Rank-weight decomposition along the i-split. -/
private lemma weight_decomp (i : Fin (k + 1)) (G : Finset (Finset (Fin (k + 1)))) :
    ∑ T ∈ G, rank T
      = (∑ A ∈ sectionMinus i G, rank (liftAvoid i A))
        + ∑ A ∈ sectionPlus i G, rank (insert i (liftAvoid i A)) := by
  conv_lhs => rw [family_eq_sections i G]
  rw [Finset.sum_union (sections_image_disjoint i _ _),
    Finset.sum_image (fun a _ b _ h => liftAvoid_injective i h),
    Finset.sum_image (fun a _ b _ h => insert_liftAvoid_injective i h)]

/-- Measure (β): a proper compression strictly decreases the total rank weight. -/
private lemma weight_compress_lt {i : Fin (k + 1)} {F : Finset (Finset (Fin (k + 1)))}
    (hne : compress i F ≠ F) :
    ∑ T ∈ compress i F, rank T < ∑ T ∈ F, rank T := by
  classical
  have hφm : ∀ {A B : Finset (Fin k)}, simplicialLT A B →
      rank (liftAvoid i A) < rank (liftAvoid i B) :=
    fun h => rank_lt_of_lt (simplicialLT_liftAvoid_iff.mpr h)
  have hφp : ∀ {A B : Finset (Fin k)}, simplicialLT A B →
      rank (insert i (liftAvoid i A)) < rank (insert i (liftAvoid i B)) :=
    fun h => rank_lt_of_lt (simplicialLT_insert_liftAvoid_iff.mpr h)
  have hd1 := weight_decomp i F
  have hd2 := weight_decomp i (compress i F)
  rw [sectionMinus_compress, sectionPlus_compress] at hd2
  have hsections : sectionMinus i F ≠ initSegSimplicial (sectionMinus i F).card
      ∨ sectionPlus i F ≠ initSegSimplicial (sectionPlus i F).card := by
    by_contra h
    push_neg at h
    apply hne
    have hF := family_eq_sections i F
    rw [compress, ← h.1, ← h.2, ← hF]
  have hle1 := sum_initSeg_le (fun {A B} h => hφm h) (sectionMinus i F)
  have hle2 := sum_initSeg_le (fun {A B} h => hφp h) (sectionPlus i F)
  rcases hsections with h | h
  · have := sum_initSeg_lt (fun {A B} hab => hφm hab) h
    omega
  · have := sum_initSeg_lt (fun {A B} hab => hφp hab) h
    omega

/-- B7 MASTER (N-form Harper, every dimension, every size): initial segments minimize
the closed neighborhood.  Dimension induction (α) outside; strong induction on the
rank weight (β) inside; fixpoints resolved by the dichotomy + the swap bound. -/
theorem harperN : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (closedNbhd (initSegSimplicial (n := n) F.card)).card ≤ (closedNbhd F).card := by
  intro n
  induction n with
  | zero => decide
  | succ k ihk =>
    suffices h : ∀ (M : ℕ) (G : Finset (Finset (Fin (k + 1)))), (∑ T ∈ G, rank T) ≤ M →
        (closedNbhd (initSegSimplicial (n := k + 1) G.card)).card ≤ (closedNbhd G).card by
      exact fun F => h _ F le_rfl
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ihM =>
      intro G hG
      by_cases hfc : FullyCompressed G
      · rcases fullyCompressed_eq_initSeg_or_swap hfc with heq | ⟨D, hD1, hD2, heq⟩
        · conv_rhs => rw [heq]
        · have h := closedNbhd_swap_card_le (D := D) (by omega)
          rw [hD1] at h
          rw [← heq] at h
          exact h
      · rw [FullyCompressed] at hfc
        push_neg at hfc
        obtain ⟨i, hi⟩ := hfc
        have hlt := weight_compress_lt hi
        have hcard := card_compress i G
        have hbd := card_vertexBoundary_compress_le i G ihk
        have hstep := ihM (∑ T ∈ compress i G, rank T) (by omega) (compress i G) le_rfl
        rw [hcard] at hstep
        have h1 := card_closedNbhd (compress i G)
        have h2 := card_closedNbhd G
        rw [hcard] at h1
        omega

/-- ∂-form general Harper: initial segments minimize the vertex boundary. -/
theorem harper_initSeg (n : ℕ) (F : Finset (Finset (Fin n))) :
    (vertexBoundary (initSegSimplicial (n := n) F.card)).card
      ≤ (vertexBoundary F).card := by
  have h := harperN n F
  have h1 := card_closedNbhd F
  have h2 := card_closedNbhd (initSegSimplicial (n := n) F.card)
  have h3 : (initSegSimplicial (n := n) F.card).card = F.card :=
    initSegSimplicial_card (card_le_two_pow F)
  omega

/-- ⑤-b COMPLETE: the half-cube Harper statement HOLDS. -/
theorem harperHalf_holds : HarperHalf := by
  intro n hn ℱ hcard
  have h := harper_initSeg n ℱ
  rw [hcard] at h
  have hB6 := initSeg_half_boundary (n := n) hn
  omega

/-- 🎉 UNCONDITIONAL `lb_strong` (Erdős problem #1, the √(2/π) lower bound of
Dubroff–Fox–Xu / Elkies–Gleason), fully machine-verified end-to-end in this scratch
development: Harper (compression proof, B0–B7) + the DFX bridge (HarperBridge) +
the Stirling analysis (DssReduction). -/
theorem lb_strong_proved :
    ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
      ∀ (N : ℕ) (A : Finset ℕ) (_ : IsSumDistinctSet A N),
        (Real.sqrt (2 / π) - o A.card) * 2 ^ A.card / (A.card : ℝ).sqrt ≤ N :=
  lb_strong_of_harper_half harperHalf_holds

end Erdos1Scratch

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosDistinctSubsetSumsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosDistinctSubsetSumsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erdos-distinct-subset-sums/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Erdős's $500 Distinct Subset Sums problem lower bound constant `C`.
    For all sufficiently large `n` and every `n`-element set `A ⊆ ℕ` whose `2^n` subset sums are
    pairwise distinct, `max(A) ≥ C * 2^n / √n` (Dubroff-Fox-Xu 2021: `√(2/π) ≈ 0.79788`). -/
def ErdosDistinctSubsetSumsBound (C : ℝ) : Prop :=
  ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ (n : ℕ) (A : Finset ℕ), n0 ≤ n → A.card = n →
    (∀ S ⊆ A, ∀ T ⊆ A, (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) →
      ∃ a ∈ A, C * (2 : ℝ) ^ n / Real.sqrt (n : ℝ) ≤ (a : ℝ)

theorem target_bound : ErdosDistinctSubsetSumsBound (79788/100000) := by
  classical
  obtain ⟨o, ho, hbound⟩ := Erdos1Scratch.lb_strong_proved
  have hmargin : (0.797881 : ℝ) < Real.sqrt (2 / Real.pi) := by
    have hp : (0 : ℝ) < Real.pi := Real.pi_pos
    have hq : (0.797881 : ℝ)^2 < 2 / Real.pi := by
      rw [lt_div_iff₀ hp]
      nlinarith only [Real.pi_lt_d4]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
    nlinarith only [hq, hs, Real.sqrt_nonneg (2 / Real.pi)]
  have hsmall := ho.bound (show (0 : ℝ) < 0.000001 by norm_num)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨max M 1, le_max_right .., fun n A hn hcard hinj => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right M 1).trans hn
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.max' hne
  have ha : a ∈ A := A.max'_mem hne
  have hA : Erdos1Scratch.IsSumDistinctSet A a := by
    refine ⟨?_, fun S T h => ?_⟩
    · intro k hk
      apply Finset.mem_Icc.mpr
      refine ⟨?_, A.le_max' k hk⟩
      by_contra! hb
      have hz : k = 0 := by omega
      have hf := hinj {k} (Finset.singleton_subset_iff.mpr hk) ∅ (Finset.empty_subset _) (by
        simp only [Finset.sum_singleton, Finset.sum_empty, hz])
      exact (Finset.singleton_ne_empty k) hf
    · apply Subtype.ext
      exact hinj S.val (Finset.mem_powerset.mp S.property) T.val (Finset.mem_powerset.mp T.property) h
  have habs : |o n| ≤ 0.000001 := by simpa only [Real.norm_eq_abs, Pi.one_apply, abs_one, mul_one] using hM n ((le_max_left M 1).trans hn)
  have hc : (79788 / 100000 : ℝ) ≤ Real.sqrt (2 / Real.pi) - o n := by
    linarith only [hmargin, (le_abs_self (o n)).trans habs]
  refine ⟨a, ha, ?_⟩
  have hmain := hbound a A hA
  rw [hcard] at hmain
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)).trans hmain

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
