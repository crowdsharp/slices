/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22GaussCircleMeanSquareConstBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22GaussCircleMeanSquareConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b22-gauss-circle-mean-square-const/ (exclude .lake/) -/

import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: certified rational enclosure of width `≤ W` around
    Cramér's Gauss circle mean-square constant `C_GC = (1 / (3 π²)) ∑_{n ≥ 1} r₂(n)² / n^(3/2)`,
    where `r₂(n)` counts representations `a² + b² = n` with `(a, b) ∈ ℤ²`. -/
def B22GaussCircleMeanSquareConstBound (W : ℝ) : Prop :=
  let r2 (n : ℕ) : ℕ :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)).product (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)) |>.card
  ∃ (lo hi : ℚ) (C_GC : ℝ),
    HasSum (fun n : ℕ => if n = 0 then 0 else ((r2 n : ℝ) ^ 2) / ((n : ℝ) ^ ((3 : ℝ) / 2)) / (3 * Real.pi ^ 2)) C_GC ∧
    (lo : ℝ) ≤ C_GC ∧ C_GC ≤ (hi : ℝ) ∧ ((hi : ℝ) - (lo : ℝ)) ≤ W

end SharpBounds
/-
ATLAS Jacobi count, copyright Meta Platforms, Inc. and affiliates.
Source: https://github.com/facebookresearch/atlas-lean/tree/318818235c2ad117413fb337069da2550ba04241/MathlibExt/NumberTheory
Adapted for Lean 4.36 and combined into this standalone file.
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Norm factorization and norm-fiber counts in `ℤ√d`

For `d < 0` with `ℤ√d` a unique factorization domain (for example `GaussianInt` and `ℤ[√-2]`):
primes have prime-power norm, an element whose norm is a product of coprime factors
splits accordingly (`Zsqrtd.exists_factor_of_coprime`), and the number of elements of a
given norm is multiplicative up to the number of units (`Zsqrtd.card_mul_of_coprime`).
These are the ring-independent steps of the two-square and `x^2 + 2y^2` representation
counts in `MathlibExt.NumberTheory.JacobiTwoSquareCount` and
`MathlibExt.NumberTheory.X2Y2Count`.
-/

namespace Zsqrtd

section

variable {d : ℤ}

/-- **Elements of $\mathbb{Z}[\sqrt{d}]$ of prime norm are prime.** Let $d$ be an integer such that
the ring $\mathbb{Z}[\sqrt{d}]$ of formal expressions $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$
and $\sqrt{d}^2 = d$ is a unique factorization domain, with norm
$N(a + b\sqrt{d}) = a^2 - db^2$. If $\pi \in \mathbb{Z}[\sqrt{d}]$ and $|N(\pi)|$ is a prime
number, then $\pi$ is prime in $\mathbb{Z}[\sqrt{d}]$. -/
theorem prime_of_natAbs_norm_prime [UniqueFactorizationMonoid (ℤ√d)]
    {π : ℤ√d} (h : (Zsqrtd.norm π).natAbs.Prime) : Prime π := by
  have hne : π ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by rw [Zsqrtd.norm_zero, Int.natAbs_zero])
  have hnu : ¬ IsUnit π := by
    rw [← Zsqrtd.norm_eq_one_iff]
    exact h.ne_one
  apply Irreducible.prime
  refine ⟨hnu, fun a b hab => ?_⟩
  have hmn : (Zsqrtd.norm a).natAbs * (Zsqrtd.norm b).natAbs
      = (Zsqrtd.norm π).natAbs := by
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul]
  rcases h.eq_one_or_self_of_dvd _ ⟨_, hmn.symm⟩ with ha | ha
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
  · refine Or.inr (Zsqrtd.norm_eq_one_iff.mp ?_)
    have hcancel : (Zsqrtd.norm π).natAbs * (Zsqrtd.norm b).natAbs
        = (Zsqrtd.norm π).natAbs * 1 := by
      rw [ha] at hmn
      rw [mul_one]
      exact hmn
    exact mul_left_cancel₀ h.ne_zero hcancel

/-- **The norm respects divisibility in $\mathbb{Z}[\sqrt{d}]$.** Let $d$ be an integer and let
$N(a + b\sqrt{d}) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt{d}]$ of formal
expressions $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ and $\sqrt{d}^2 = d$. If $x$ divides $y$ in
$\mathbb{Z}[\sqrt{d}]$, then $|N(x)|$ divides $|N(y)|$. -/
theorem natAbs_norm_dvd_of_dvd {a b : ℤ√d} (h : a ∣ b) :
    (Zsqrtd.norm a).natAbs ∣ (Zsqrtd.norm b).natAbs := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  exact dvd_mul_right _ _

/-- **Only zero has norm zero in $\mathbb{Z}[\sqrt d]$ for $d < 0$.** Let $d < 0$ be an integer and
let $N(a + b\sqrt d) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt d]$ of elements
$a + b\sqrt d$ ($a, b \in \mathbb{Z}$). If $\alpha \in \mathbb{Z}[\sqrt d]$ satisfies
$|N(\alpha)| = 0$, then $\alpha = 0$. -/
theorem eq_zero_of_norm_natAbs_eq_zero (hd : d < 0) {x : ℤ√d}
    (h : (Zsqrtd.norm x).natAbs = 0) : x = 0 :=
  (Zsqrtd.norm_eq_zero_iff hd x).mp (Int.natAbs_eq_zero.mp h)

/-- **Cancelling a factor of coprime norm.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Let $u$ and $v$ be coprime natural
numbers with $u \ne 0$. If $\beta, \beta_0, \gamma \in \mathbb{Z}[\sqrt d]$ satisfy
$|N(\beta)| \mid u$, $|N(\gamma)| = v$ and $\beta \mid \beta_0\gamma$, then $\beta \mid \beta_0$. -/
theorem dvd_of_coprime_norms [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {u v : ℕ} (huv : Nat.Coprime u v)
    (hu : u ≠ 0) :
    ∀ (m : ℕ) (β' : ℤ√d),
      (Zsqrtd.norm β').natAbs = m → m ∣ u →
      ∀ (β₀' γ₀ : ℤ√d), (Zsqrtd.norm γ₀).natAbs = v →
        β' ∣ β₀' * γ₀ → β' ∣ β₀' := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ihm β' hm hmu β₀' γ₀ hγ₀ hdvd
  by_cases hu' : IsUnit β'
  · exact hu'.dvd
  · have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hmu
      exact hu hmu
    have hβ0 : β' ≠ 0 := by
      rintro rfl
      rw [Zsqrtd.norm_zero,
        Int.natAbs_zero] at hm
      exact hm0 hm.symm
    obtain ⟨ϖ, hϖirr, hϖβ⟩ :=
      WfDvdMonoid.exists_irreducible_factor hu' hβ0
    have hϖprime : Prime ϖ :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖirr
    have hϖ0 : ϖ ≠ 0 := hϖprime.ne_zero
    have hϖdvd : ϖ ∣ β₀' * γ₀ := dvd_trans hϖβ hdvd
    rcases hϖprime.dvd_mul.mp hϖdvd with h | h
    · obtain ⟨c, rfl⟩ := hϖβ
      obtain ⟨δ, rfl⟩ := h
      have hcd : c ∣ δ * γ₀ := by
        have h2 := hdvd
        rw [show (ϖ * δ) * γ₀ = ϖ * (δ * γ₀) from by ring] at h2
        exact (mul_dvd_mul_iff_left hϖ0).mp h2
      have hnorm :
          (Zsqrtd.norm ϖ).natAbs * (Zsqrtd.norm c).natAbs = m := by
        have h3 := hm
        rw [Zsqrtd.norm_mul, Int.natAbs_mul] at h3
        exact h3
      have hϖn0 : (Zsqrtd.norm ϖ).natAbs ≠ 0 :=
        fun hz => hϖ0 (eq_zero_of_norm_natAbs_eq_zero hd hz)
      have hϖn1 : (Zsqrtd.norm ϖ).natAbs ≠ 1 :=
        fun h1 => hϖprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h1)
      have h2 : 2 ≤ (Zsqrtd.norm ϖ).natAbs := by omega
      have hclt : (Zsqrtd.norm c).natAbs < m := by
        have hle : (Zsqrtd.norm c).natAbs * 2 ≤ m := by
          calc (Zsqrtd.norm c).natAbs * 2
              ≤ (Zsqrtd.norm c).natAbs * (Zsqrtd.norm ϖ).natAbs := by
                gcongr
            _ = m := by rw [mul_comm]; exact hnorm
        omega
      have hcm : (Zsqrtd.norm c).natAbs ∣ u := by
        apply dvd_trans _ hmu
        exact ⟨_, by rw [mul_comm]; exact hnorm.symm⟩
      have hcdvd := ihm _ hclt c rfl hcm δ γ₀ hγ₀ hcd
      exact mul_dvd_mul_left _ hcdvd
    · exfalso
      have h1 : (Zsqrtd.norm ϖ).natAbs ∣ u := by
        have h10 := natAbs_norm_dvd_of_dvd hϖβ
        rw [hm] at h10
        exact dvd_trans h10 hmu
      have h2 : (Zsqrtd.norm ϖ).natAbs ∣ v := by
        have h20 := natAbs_norm_dvd_of_dvd h
        rw [hγ₀] at h20
        exact h20
      have h3 : (Zsqrtd.norm ϖ).natAbs ∣ 1 := by
        have hg := huv.gcd_eq_one
        have hd := Nat.dvd_gcd h1 h2
        rwa [hg] at hd
      have h4 : (Zsqrtd.norm ϖ).natAbs = 1 := Nat.dvd_one.mp h3
      exact hϖprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h4)

/-- **Primes of $\mathbb{Z}[\sqrt{d}]$ have prime-power norm.** Let $d < 0$ be an integer and let
$N(a + b\sqrt{d}) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt{d}]$ of numbers
$a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$. For every prime $\varpi$ of $\mathbb{Z}[\sqrt{d}]$
there are a prime number $\ell$ and a natural number $s \ne 0$ such that $|N(\varpi)| = \ell^s$
and $\varpi$ divides $\ell$ in $\mathbb{Z}[\sqrt{d}]$. -/
theorem prime_pow_norm_of_prime (hd : d < 0) {ϖ : ℤ√d} (hprime : Prime ϖ) :
    ∃ ℓ s : ℕ, ℓ.Prime ∧ s ≠ 0 ∧ (Zsqrtd.norm ϖ).natAbs = ℓ ^ s ∧
      ϖ ∣ (ℓ : ℤ√d) := by
  have hϖ0 : ϖ ≠ 0 := hprime.ne_zero
  have hn0 : (Zsqrtd.norm ϖ).natAbs ≠ 0 :=
    fun hz => hϖ0 (eq_zero_of_norm_natAbs_eq_zero hd hz)
  have hn1 : (Zsqrtd.norm ϖ).natAbs ≠ 1 :=
    fun h1 => hprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h1)
  have hϖdvd : ϖ ∣ (((Zsqrtd.norm ϖ).natAbs : ℕ) : ℤ√d) := by
    have hnn := Zsqrtd.norm_nonneg hd.le ϖ
    have hnc : (((Zsqrtd.norm ϖ).natAbs : ℕ) : ℤ) = Zsqrtd.norm ϖ :=
      Int.natAbs_of_nonneg hnn
    have hnc2 : (((Zsqrtd.norm ϖ).natAbs : ℕ) : ℤ√d)
        = (Zsqrtd.norm ϖ : ℤ√d) := by
      have h2 := congrArg (Int.cast : ℤ → ℤ√d) hnc
      simp only [Int.cast_natCast] at h2
      exact h2
    rw [hnc2, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right ϖ _
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hcast : (((Zsqrtd.norm ϖ).natAbs : ℕ) : ℤ√d)
      = ∏ ℓ ∈ (Zsqrtd.norm ϖ).natAbs.factorization.support,
        ((ℓ : ℤ√d) ^ ((Zsqrtd.norm ϖ).natAbs.factorization ℓ)) := by
    conv_lhs => rw [← hfac]
    simp only [Finsupp.prod, Nat.cast_prod, Nat.cast_pow]
  rw [hcast] at hϖdvd
  obtain ⟨ℓ, hℓmem, hℓdvd⟩ := (hprime.dvd_finsetProd_iff _).mp hϖdvd
  have hℓprime : ℓ.Prime := by
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hℓmem
    exact hℓmem.1
  have hℓdvd1 : ϖ ∣ (ℓ : ℤ√d) := hprime.dvd_of_dvd_pow hℓdvd
  have hnorm : (Zsqrtd.norm ϖ).natAbs ∣ ℓ ^ 2 := by
    have h := natAbs_norm_dvd_of_dvd hℓdvd1
    rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast,
      ← pow_two] at h
    exact h
  obtain ⟨s, hs2, hseq⟩ := (Nat.dvd_prime_pow hℓprime).mp hnorm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hseq
    exact hn1 hseq
  exact ⟨ℓ, s, hℓprime, hs0, hseq, hℓdvd1⟩

/-- **Splitting an element along coprime norms.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Let $u$ and $v$ be coprime nonzero
natural numbers. Every $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = uv$ factors as
$\alpha = \beta\gamma$ with $|N(\beta)| = u$ and $|N(\gamma)| = v$. -/
theorem exists_factor_of_coprime [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {u v : ℕ} (huv : Nat.Coprime u v)
    (hu : u ≠ 0) (hv : v ≠ 0) (α : ℤ√d)
    (hα : (Zsqrtd.norm α).natAbs = u * v) :
    ∃ β γ : ℤ√d, β * γ = α ∧ (Zsqrtd.norm β).natAbs = u ∧
      (Zsqrtd.norm γ).natAbs = v := by
  classical
  have huv' : u * v ≠ 0 := mul_ne_zero hu hv
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [Zsqrtd.norm_zero,
      Int.natAbs_zero] at hα
    exact huv' hα.symm
  obtain ⟨f, hirr, hassoc⟩ := WfDvdMonoid.exists_factors α hα0
  have hpp : ∀ ϖ ∈ f, ∃ ℓ s : ℕ, ℓ.Prime ∧ s ≠ 0 ∧
      (Zsqrtd.norm ϖ).natAbs = ℓ ^ s := by
    intro ϖ hϖ
    obtain ⟨ℓ, s, hℓ, hs0, hseq, -⟩ :=
      prime_pow_norm_of_prime hd
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr ϖ hϖ))
    exact ⟨ℓ, s, hℓ, hs0, hseq⟩
  have hassoc_norm : (Zsqrtd.norm f.prod).natAbs
      = (Zsqrtd.norm α).natAbs := by
    obtain ⟨w, hw⟩ := hassoc
    have hcon := congrArg (fun x => (Zsqrtd.norm x).natAbs) hw
    rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hcon
    have hw1 : (Zsqrtd.norm (w : ℤ√d)).natAbs = 1 :=
      Zsqrtd.norm_eq_one_iff.mpr w.isUnit
    rw [hw1, mul_one] at hcon
    exact hcon
  have hnorm_prod : ∀ s : Multiset (ℤ√d),
      (Zsqrtd.norm s.prod).natAbs
        = (s.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod := by
    intro s
    refine Multiset.induction_on s ?_ ?_
    · simp
    · intro a s ih
      simp only [Multiset.map_cons, Multiset.prod_cons, Zsqrtd.norm_mul,
        Int.natAbs_mul, ih]
  have hmem : ∀ ϖ ∈ f, (Zsqrtd.norm ϖ).natAbs ∣ u * v := by
    intro ϖ hϖ
    have h1 : ϖ ∣ f.prod := Multiset.dvd_prod hϖ
    have h2 := natAbs_norm_dvd_of_dvd h1
    rw [hassoc_norm, hα] at h2
    exact h2
  have hside : ∀ ϖ ∈ f,
      (Zsqrtd.norm ϖ).natAbs ∣ u ∨ (Zsqrtd.norm ϖ).natAbs ∣ v := by
    intro ϖ hϖ
    obtain ⟨ℓ, s, hℓprime, hs0, hseq⟩ := hpp ϖ hϖ
    have hdvd : ℓ ^ s ∣ u * v := by
      have h := hmem ϖ hϖ
      rwa [hseq] at h
    have hℓdvd : ℓ ∣ u * v := by
      have h1 : ℓ ∣ ℓ ^ s := by
        nth_rewrite 1 [← pow_one ℓ]
        exact pow_dvd_pow ℓ (by omega)
      exact dvd_trans h1 hdvd
    rcases (hℓprime.dvd_mul).mp hℓdvd with hℓu | hℓv
    · left
      rw [hseq]
      have hcop : Nat.Coprime (ℓ ^ s) v :=
        (huv.coprime_dvd_left hℓu).pow_left s
      exact hcop.dvd_of_dvd_mul_right hdvd
    · right
      rw [hseq]
      have hcop : Nat.Coprime (ℓ ^ s) u :=
        (huv.symm.coprime_dvd_left hℓv).pow_left s
      rw [mul_comm u v] at hdvd
      exact hcop.dvd_of_dvd_mul_right hdvd
  set p : ℤ√d → Prop := fun ϖ => (Zsqrtd.norm ϖ).natAbs ∣ u with hp
  set g₁ := f.filter p with hg₁
  set g₂ := f.filter (fun a => ¬ p a) with hg₂
  have hprod : g₁.prod * g₂.prod = f.prod :=
    Multiset.prod_filter_mul_prod_filter_not p
  have hmem1 : ∀ ϖ ∈ g₁, (Zsqrtd.norm ϖ).natAbs ∣ u := by
    intro ϖ hϖ
    exact (Multiset.mem_filter.mp hϖ).2
  have hmemf1 : ∀ ϖ ∈ g₁, ϖ ∈ f := by
    intro ϖ hϖ
    exact (Multiset.mem_filter.mp hϖ).1
  have hmem2 : ∀ ϖ ∈ g₂, (Zsqrtd.norm ϖ).natAbs ∣ v := by
    intro ϖ hϖ
    have hmem := Multiset.mem_filter.mp hϖ
    rcases hside ϖ hmem.1 with h | h
    · exact absurd h hmem.2
    · exact h
  have hmemf2 : ∀ ϖ ∈ g₂, ϖ ∈ f := by
    intro ϖ hϖ
    exact (Multiset.mem_filter.mp hϖ).1
  have hAB : (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod *
        (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod = u * v := by
    rw [← hnorm_prod, ← hnorm_prod, ← Int.natAbs_mul, ← Zsqrtd.norm_mul,
      hprod, hassoc_norm, hα]
  have hA : (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod ∣ u := by
    have hdvd : (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod ∣ u * v := by
      rw [← hAB]
      exact dvd_mul_right _ _
    have hcop : Nat.Coprime
        (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod v := by
      rw [Nat.coprime_multiset_prod_left_iff]
      intro n hn
      obtain ⟨ϖ, hϖ, rfl⟩ := Multiset.mem_map.mp hn
      obtain ⟨ℓ, s, hℓprime, hs0, hseq⟩ := hpp ϖ (hmemf1 ϖ hϖ)
      have hℓu : ℓ ∣ u := by
        have h1 : ℓ ∣ ℓ ^ s := by
          nth_rewrite 1 [← pow_one ℓ]
          exact pow_dvd_pow ℓ (by omega)
        have h2 : ℓ ^ s ∣ u := by
          rw [← hseq]
          exact hmem1 ϖ hϖ
        exact dvd_trans h1 h2
      have h2 : Nat.Coprime (ℓ ^ s) v :=
        (huv.coprime_dvd_left hℓu).pow_left s
      rw [hseq]
      exact h2
    exact hcop.dvd_of_dvd_mul_right hdvd
  have hB : (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod ∣ v := by
    have hdvd : (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod ∣ u * v := by
      rw [← hAB]
      exact dvd_mul_left _ _
    have hcop : Nat.Coprime
        (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod u := by
      rw [Nat.coprime_multiset_prod_left_iff]
      intro n hn
      obtain ⟨ϖ, hϖ, rfl⟩ := Multiset.mem_map.mp hn
      obtain ⟨ℓ, s, hℓprime, hs0, hseq⟩ := hpp ϖ (hmemf2 ϖ hϖ)
      have hℓv : ℓ ∣ v := by
        have h1 : ℓ ∣ ℓ ^ s := by
          nth_rewrite 1 [← pow_one ℓ]
          exact pow_dvd_pow ℓ (by omega)
        have h2 : ℓ ^ s ∣ v := by
          rw [← hseq]
          exact hmem2 ϖ hϖ
        exact dvd_trans h1 h2
      have h2 : Nat.Coprime (ℓ ^ s) u :=
        (huv.symm.coprime_dvd_left hℓv).pow_left s
      rw [hseq]
      exact h2
    have hdvd2 : (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod ∣ v * u := by
      rwa [mul_comm u v] at hdvd
    exact hcop.dvd_of_dvd_mul_right hdvd2
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hne : (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod *
      (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod ≠ 0 := by
    rw [hAB]
    exact huv'
  have hab : a * b = 1 := by
    have h := hAB
    rw [ha, hb] at h
    have h2 : ((g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod *
        (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod) * (a * b)
        = (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod *
          (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod := by
      linear_combination -h
    have h3 : ((g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod *
        (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod) * (a * b)
        = ((g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod *
          (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod) * 1 := by
      rw [mul_one]
      exact h2
    exact mul_left_cancel₀ hne h3
  have ha1 : a = 1 := Nat.dvd_one.mp ⟨b, hab.symm⟩
  have hb1 : b = 1 := Nat.dvd_one.mp ⟨a, by rw [mul_comm]; exact hab.symm⟩
  have hAeq : (g₁.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod = u := by
    rw [ha, ha1, mul_one]
  have hBeq : (g₂.map (fun ϖ => (Zsqrtd.norm ϖ).natAbs)).prod = v := by
    rw [hb, hb1, mul_one]
  obtain ⟨w, hw⟩ := hassoc
  refine ⟨g₁.prod, g₂.prod * (w : ℤ√d), ?_, ?_, ?_⟩
  · rw [← mul_assoc, hprod]
    exact hw
  · rw [hnorm_prod]
    exact hAeq
  · rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm_prod,
      Zsqrtd.norm_eq_one_iff.mpr w.isUnit, mul_one]
    exact hBeq

/-- **Counting a norm class generated by one element.** Let $d$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of formal sums $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is an integral domain
with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for each
$m \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = m$ is finite. Let
$n \in \mathbb{N}$ and let $s \ne 0$ satisfy $|N(s)| = n$. If every $\alpha$ with $|N(\alpha)| = n$
equals $us$ for some unit $u$, then exactly $k$ elements $\alpha$ satisfy $|N(\alpha)| = n$. -/
theorem card_repr_of_shape [IsDomain (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {n : ℕ} (s : ℤ√d)
    (hs : (Zsqrtd.norm s).natAbs = n) (hs0 : s ≠ 0)
    (hclass : ∀ α : ℤ√d, (Zsqrtd.norm α).natAbs = n →
      ∃ u : ℤ√d, IsUnit u ∧ α = u * s) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = n} = k := by
  have hnorm : ∀ i : Fin k, (Zsqrtd.norm (unitVal i * s)).natAbs = n := by
    intro i
    rw [Zsqrtd.norm_mul, Int.natAbs_mul,
      Zsqrtd.norm_eq_one_iff.mpr (IsUnit.of_mul_eq_one _ (hinv i)), one_mul]
    exact hs
  have hbij : Function.Bijective (fun i : Fin k =>
      (⟨unitVal i * s, hnorm i⟩ :
        {α : ℤ√d // (Zsqrtd.norm α).natAbs = n})) := by
    constructor
    · intro i j hij
      have h : unitVal i * s = unitVal j * s := congrArg Subtype.val hij
      have h2 : unitVal i = unitVal j := mul_right_cancel₀ hs0 h
      exact hinj h2
    · rintro ⟨α, hα⟩
      obtain ⟨u, hu, rfl⟩ := hclass α hα
      obtain ⟨i, rfl⟩ := hcomplete u hu
      exact ⟨i, rfl⟩
  have h := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at h
  exact h.symm

/-- **Norm counts are multiplicative up to units.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. If $u$ and $v$ are coprime nonzero natural numbers, then
$r(u)\,r(v) = k\,r(uv)$. -/
theorem card_mul_of_coprime [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {u v : ℕ} (huv : Nat.Coprime u v)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} *
      Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = v}
      = k * Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v} := by
  classical
  have hφ : ∀ p : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = v},
      (Zsqrtd.norm (p.1.1 * p.2.1)).natAbs = u * v := by
    intro p
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, p.1.2, p.2.2]
  set φ : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = v} →
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v} :=
    fun p => ⟨p.1.1 * p.2.1, hφ p⟩ with hφdef
  have hfib : ∀ y : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v},
      Fintype.card {x : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
        {α : ℤ√d // (Zsqrtd.norm α).natAbs = v} // φ x = y} = k := by
    intro y
    obtain ⟨α, hα⟩ := y
    obtain ⟨β₀, γ₀, hmul, hβ₀, hγ₀⟩ :=
      exists_factor_of_coprime hd huv hu hv α hα
    have hβ00 : β₀ ≠ 0 := fun hz =>
      hu (by rw [← hβ₀, hz, Zsqrtd.norm_zero,
        Int.natAbs_zero])
    have hγ00 : γ₀ ≠ 0 := fun hz =>
      hv (by rw [← hγ₀, hz, Zsqrtd.norm_zero,
        Int.natAbs_zero])
    have hN1 : ∀ i : Fin k,
        (Zsqrtd.norm (unitVal i * β₀)).natAbs = u := by
      intro i
      rw [Zsqrtd.norm_mul, Int.natAbs_mul,
        Zsqrtd.norm_eq_one_iff.mpr (IsUnit.of_mul_eq_one _ (hinv i)), one_mul]
      exact hβ₀
    have hN2 : ∀ i : Fin k,
        (Zsqrtd.norm (unitValInv i * γ₀)).natAbs = v := by
      intro i
      rw [Zsqrtd.norm_mul, Int.natAbs_mul,
        Zsqrtd.norm_eq_one_iff.mpr (IsUnit.of_mul_eq_one_right _ (hinv i)), one_mul]
      exact hγ₀
    have hmem : ∀ i : Fin k, φ (⟨unitVal i * β₀, hN1 i⟩,
        ⟨unitValInv i * γ₀, hN2 i⟩) = ⟨α, hα⟩ := by
      intro i
      apply Subtype.ext
      change (unitVal i * β₀) * (unitValInv i * γ₀) = α
      rw [← hmul, mul_mul_mul_comm, hinv, one_mul]
    have hbij : Function.Bijective (fun i : Fin k =>
        (⟨((⟨unitVal i * β₀, hN1 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = u}),
          (⟨unitValInv i * γ₀, hN2 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = v})), hmem i⟩ :
          {x : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
            {α : ℤ√d // (Zsqrtd.norm α).natAbs = v} //
            φ x = ⟨α, hα⟩})) := by
      constructor
      · intro i j hij
        have h : unitVal i * β₀ = unitVal j * β₀ :=
          congrArg (fun x => (x.1.1).1) hij
        have h2 : unitVal i = unitVal j := mul_right_cancel₀ hβ00 h
        exact hinj h2
      · rintro ⟨⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩, hmem'⟩
        have heq : β * γ = α := congrArg Subtype.val hmem'
        have hdvd : β ∣ β₀ * γ₀ := ⟨γ, by rw [hmul, heq]⟩
        have hβdvd := dvd_of_coprime_norms hd huv hu _ β hβ (dvd_refl u) β₀ γ₀
          hγ₀ hdvd
        obtain ⟨w, hw⟩ := hβdvd
        have hw1 : (Zsqrtd.norm w).natAbs = 1 := by
          have h := congrArg (fun x => (Zsqrtd.norm x).natAbs) hw
          rw [hβ₀, Zsqrtd.norm_mul, Int.natAbs_mul, hβ] at h
          have h2 : u * (Zsqrtd.norm w).natAbs = u * 1 := by
            rw [mul_one]
            exact h.symm
          exact mul_left_cancel₀ hu h2
        have hwu : IsUnit w := Zsqrtd.norm_eq_one_iff.mp hw1
        obtain ⟨η, rfl⟩ := hwu
        have hβeq : β = β₀ * ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d) := by
          have h := congrArg (· * ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d)) hw
          rw [mul_assoc, Units.mul_inv, mul_one] at h
          exact h.symm
        have hγeq : γ = (η : ℤ√d) * γ₀ := by
          have hcan : ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d) * γ = γ₀ := by
            apply mul_left_cancel₀ hβ00
            rw [← mul_assoc, ← hβeq, heq, hmul]
          have h2 := congrArg ((η : ℤ√d) * ·) hcan
          rwa [← mul_assoc, Units.mul_inv, one_mul] at h2
        obtain ⟨i, hi⟩ :=
          hcomplete ((η⁻¹ : (ℤ√d)ˣ) : ℤ√d) η⁻¹.isUnit
        have hinv : unitValInv i = (η : ℤ√d) := by
          have h1 : unitValInv i * unitVal i = 1 := by rw [mul_comm]; exact hinv i
          rw [hi] at h1
          have h2 := congrArg (· * (η : ℤ√d)) h1
          rwa [mul_assoc, Units.inv_mul, mul_one, one_mul] at h2
        refine ⟨i, ?_⟩
        apply Subtype.ext
        change ((⟨unitVal i * β₀, hN1 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = u}),
          (⟨unitValInv i * γ₀, hN2 i⟩ :
          {α : ℤ√d // (Zsqrtd.norm α).natAbs = v})) = (⟨β, hβ⟩, ⟨γ, hγ⟩)
        refine Prod.ext ?_ ?_ <;> apply Subtype.ext
        · change unitVal i * β₀ = β
          rw [hi, hβeq]
          ring
        · change unitValInv i * γ₀ = γ
          rw [hinv]
          exact hγeq.symm
    have h := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin] at h
    exact h.symm
  have h1 : Fintype.card ({α : ℤ√d // (Zsqrtd.norm α).natAbs = u} ×
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = v})
      = ∑ _y : {α : ℤ√d // (Zsqrtd.norm α).natAbs = u * v}, k := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv φ), Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro y _
    exact hfib y
  rw [Fintype.card_prod, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id] at h1
  rw [mul_comm k _]
  exact h1

/-- **The norm of a power in $\mathbb{Z}[\sqrt{d}]$.** Let $d$ be an integer and let
$N(a + b\sqrt{d}) = a^2 - db^2$ be the norm on the ring $\mathbb{Z}[\sqrt{d}]$ of formal
expressions $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ and $\sqrt{d}^2 = d$. Then
$N(x^n) = N(x)^n$ for every $x \in \mathbb{Z}[\sqrt{d}]$ and every natural number $n$. -/
theorem norm_pow (x : ℤ√d) (n : ℕ) : Zsqrtd.norm (x ^ n) = Zsqrtd.norm x ^ n :=
  map_pow Zsqrtd.normMonoidHom x n

/-- **Elements whose norm is a power of a ramified two.** Let $d < 0$ be an integer such that the
ring $\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique
factorization domain, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Suppose
$2 = \varepsilon\rho^2$ for a unit $\varepsilon$ and a prime $\rho$ with $|N(\rho)| = 2$. Then for
every $e \in \mathbb{N}$, every $\alpha$ with $|N(\alpha)| = 2^e$ equals $u\rho^e$ for some unit
$u$. -/
theorem exists_unit_mul_pow_of_norm_two_pow
    [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {ρ ε : ℤ√d} (hρ : Prime ρ) (hρnorm : (Zsqrtd.norm ρ).natAbs = 2)
    (hε : IsUnit ε) (htwo : (2 : ℤ√d) = ε * ρ ^ 2) (e : ℕ) (α : ℤ√d)
    (hα : (Zsqrtd.norm α).natAbs = 2 ^ e) :
    ∃ u : ℤ√d, IsUnit u ∧ α = u * ρ ^ e := by
  revert α hα
  induction e with
  | zero =>
    intro α hα
    refine ⟨α, Zsqrtd.norm_eq_one_iff.mp ?_, by simp⟩
    simpa using hα
  | succ e ih =>
    intro α hα
    have h2e : (2 : ℕ) ^ (e + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [Zsqrtd.norm_zero,
        Int.natAbs_zero] at hα
      exact h2e hα.symm
    have hαnu : ¬ IsUnit α := by
      intro hu
      have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
      rw [hα] at h1
      have hlt := (e + 1).lt_two_pow_self
      omega
    obtain ⟨ϖ, hϖirr, hϖα⟩ :=
      WfDvdMonoid.exists_irreducible_factor hαnu hα0
    have hϖprime : Prime ϖ :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖirr
    obtain ⟨β, rfl⟩ := hϖα
    have hϖdvd : ϖ ∣ ((2 ^ (e + 1) : ℕ) : ℤ√d) := by
      have hαnorm : Zsqrtd.norm (ϖ * β) = ((2 ^ (e + 1) : ℕ) : ℤ) := by
        have hnn := Zsqrtd.norm_nonneg hd.le (ϖ * β)
        have h := Int.natAbs_of_nonneg hnn
        rw [hα] at h
        exact h.symm
      have h2 : ϖ * β * star (ϖ * β) = ((2 ^ (e + 1) : ℕ) : ℤ√d) := by
        have h := (Zsqrtd.norm_eq_mul_conj (ϖ * β)).symm
        rw [hαnorm] at h
        exact_mod_cast h
      have h1 : ϖ ∣ ϖ * β * star (ϖ * β) :=
        dvd_mul_of_dvd_left (dvd_mul_right ϖ β) _
      rwa [h2] at h1
    have hcast : ((2 ^ (e + 1) : ℕ) : ℤ√d) = (2 : ℤ√d) ^ (e + 1) := by
      norm_cast
    rw [hcast, htwo, mul_pow] at hϖdvd
    have hunit : IsUnit (ε ^ (e + 1)) := hε.pow _
    rcases hϖprime.dvd_mul.mp hϖdvd with h | h
    · exfalso
      exact hϖprime.not_isUnit
        (isUnit_of_dvd_one (dvd_trans h (isUnit_iff_dvd_one.mp hunit)))
    · have hdvd : ϖ ∣ ρ :=
        hϖprime.dvd_of_dvd_pow (hϖprime.dvd_of_dvd_pow h)
      have hass : Associated ϖ ρ :=
        hϖprime.associated_of_dvd hρ hdvd
      have hϖnorm : (Zsqrtd.norm ϖ).natAbs = 2 := by
        obtain ⟨w, hw⟩ := hass
        have hcon := congrArg (fun x => (Zsqrtd.norm x).natAbs) hw
        rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hcon
        have hw1 : (Zsqrtd.norm (w : ℤ√d)).natAbs = 1 :=
          Zsqrtd.norm_eq_one_iff.mpr w.isUnit
        rw [hw1, mul_one] at hcon
        rwa [hρnorm] at hcon
      have hβ : (Zsqrtd.norm β).natAbs = 2 ^ e := by
        have hα2 := hα
        rw [Zsqrtd.norm_mul, Int.natAbs_mul, hϖnorm, pow_succ'] at hα2
        exact mul_left_cancel₀ (by norm_num) hα2
      obtain ⟨u, hu, hβeq⟩ := ih β hβ
      obtain ⟨w, hw⟩ := hass
      have hϖ : ϖ = ρ * ((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) := by
        rw [← hw]
        simp [mul_assoc, Units.mul_inv]
      refine ⟨((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) * u,
        IsUnit.mul w⁻¹.isUnit hu, ?_⟩
      rw [hβeq, hϖ, pow_succ']
      ring

/-- **Norm counts at powers of a ramified two.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. If $2 = \varepsilon\rho^2$ for a unit $\varepsilon$ and a
prime $\rho$ with $|N(\rho)| = 2$, then $r(2^e) = k$ for every $e \in \mathbb{N}$. -/
theorem card_norm_two_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {ρ ε : ℤ√d} (hρ : Prime ρ)
    (hρnorm : (Zsqrtd.norm ρ).natAbs = 2) (hε : IsUnit ε) (htwo : (2 : ℤ√d) = ε * ρ ^ 2)
    (e : ℕ) : Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = 2 ^ e} = k :=
  card_repr_of_shape unitVal unitValInv hinv hinj hcomplete (ρ ^ e)
    (by rw [norm_pow, Int.natAbs_pow, hρnorm]) (pow_ne_zero e hρ.ne_zero)
    (exists_unit_mul_pow_of_norm_two_pow hd hρ hρnorm hε htwo e)

/-- **Peeling an inert prime off an element of norm $q^f$.** Let $d < 0$ be an integer such that
the ring $\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$. Let $q$ be a natural number
that is prime in $\mathbb{Z}[\sqrt{d}]$, let $f$ be a natural number, and let
$\alpha \in \mathbb{Z}[\sqrt{d}]$ be nonzero and not a unit with $|N(\alpha)| = q^f$. Then
$\alpha = wq\beta$ for some unit $w$ and some $\beta \in \mathbb{Z}[\sqrt{d}]$ with
$q^2 \cdot |N(\beta)| = q^f$. -/
theorem inert_peel [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)] {q : ℕ}
    (hd : d < 0) (hqprime : Prime (q : ℤ√d))
    {f : ℕ} {α : ℤ√d} (hα : (Zsqrtd.norm α).natAbs = q ^ f)
    (hαnu : ¬ IsUnit α) (hα0 : α ≠ 0) :
    ∃ β : ℤ√d, ∃ w : (ℤ√d)ˣ, α = (w : ℤ√d) * (q : ℤ√d) * β ∧
      (q * q) * (Zsqrtd.norm β).natAbs = q ^ f := by
  obtain ⟨ϖ, hϖirr, hϖα⟩ :=
    WfDvdMonoid.exists_irreducible_factor hαnu hα0
  have hϖprime : Prime ϖ :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖirr
  obtain ⟨β, rfl⟩ := hϖα
  have hϖdvd : ϖ ∣ ((q ^ f : ℕ) : ℤ√d) := by
    have hαnorm : Zsqrtd.norm (ϖ * β) = ((q ^ f : ℕ) : ℤ) := by
      have hnn := Zsqrtd.norm_nonneg hd.le (ϖ * β)
      have h := Int.natAbs_of_nonneg hnn
      rw [hα] at h
      exact h.symm
    have h2 : ϖ * β * star (ϖ * β) = ((q ^ f : ℕ) : ℤ√d) := by
      have h := (Zsqrtd.norm_eq_mul_conj (ϖ * β)).symm
      rw [hαnorm] at h
      exact_mod_cast h
    have h1 : ϖ ∣ ϖ * β * star (ϖ * β) :=
      dvd_mul_of_dvd_left (dvd_mul_right ϖ β) _
    rwa [h2] at h1
  have hcast : ((q ^ f : ℕ) : ℤ√d) = (q : ℤ√d) ^ f := by norm_cast
  rw [hcast] at hϖdvd
  have hdvd : ϖ ∣ (q : ℤ√d) := hϖprime.dvd_of_dvd_pow hϖdvd
  have hass : Associated ϖ (q : ℤ√d) :=
    hϖprime.associated_of_dvd hqprime hdvd
  obtain ⟨w, hw⟩ := hass
  have hϖ : ϖ = (q : ℤ√d) * ((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) := by
    rw [← hw]
    simp [mul_assoc, Units.mul_inv]
  have hϖnorm : (Zsqrtd.norm ϖ).natAbs = q * q := by
    have hcon := congrArg (fun x => (Zsqrtd.norm x).natAbs) hw
    rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hcon
    have hw1 : (Zsqrtd.norm (w : ℤ√d)).natAbs = 1 :=
      Zsqrtd.norm_eq_one_iff.mpr w.isUnit
    rw [hw1, mul_one] at hcon
    have hqq : (Zsqrtd.norm (q : ℤ√d)).natAbs = q * q := by
      rw [Zsqrtd.norm_natCast, Int.natAbs_mul, Int.natAbs_natCast]
    rwa [hqq] at hcon
  refine ⟨β, w⁻¹, ?_, ?_⟩
  · rw [hϖ]
    ring
  · have hα2 := hα
    rw [Zsqrtd.norm_mul, Int.natAbs_mul, hϖnorm] at hα2
    exact hα2

/-- **Elements of norm $q^{2n}$ over an inert prime.** Let $d < 0$ be an integer such that the
ring $\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$. Let $q$ be a prime number that
is also prime in $\mathbb{Z}[\sqrt{d}]$. Then for every natural number $n$, every
$\alpha \in \mathbb{Z}[\sqrt{d}]$ with $|N(\alpha)| = q^{2n}$ is of the form $\alpha = uq^n$ for
some unit $u$. -/
theorem inert_even [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)] {q : ℕ} [Fact q.Prime]
    (hd : d < 0) (hqprime : Prime (q : ℤ√d))
    (n : ℕ) (α : ℤ√d) (hα : (Zsqrtd.norm α).natAbs = q ^ (2 * n)) :
    ∃ u : ℤ√d, IsUnit u ∧ α = u * (q : ℤ√d) ^ n := by
  revert α hα
  induction n with
  | zero =>
    intro α hα
    refine ⟨α, Zsqrtd.norm_eq_one_iff.mp ?_, by simp⟩
    simpa using hα
  | succ n ih =>
    intro α hα
    have hq : q.Prime := Fact.out
    have hq0 : q ≠ 0 := hq.ne_zero
    have hexp : 2 * (n + 1) ≠ 0 := by omega
    have hqf0 : q ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hq0
    have hqf1 : q ^ (2 * (n + 1)) ≠ 1 := by
      intro hz
      have hdvd : q ∣ 1 := hz ▸ dvd_pow_self q hexp
      exact hq.ne_one (Nat.dvd_one.mp hdvd)
    have hα0 : α ≠ 0 := by
      rintro rfl
      rw [Zsqrtd.norm_zero,
        Int.natAbs_zero] at hα
      exact hqf0 hα.symm
    have hαnu : ¬ IsUnit α := by
      intro hu
      have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
      rw [hα] at h1
      exact hqf1 h1
    obtain ⟨β, w, hαeq, hnormβ⟩ := inert_peel hd hqprime hα hαnu hα0
    have hexpand : q ^ (2 * (n + 1)) = (q * q) * q ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 + 2 * n from by omega, pow_add, pow_two]
    rw [hexpand] at hnormβ
    have hβ : (Zsqrtd.norm β).natAbs = q ^ (2 * n) :=
      mul_left_cancel₀ (mul_ne_zero hq0 hq0) hnormβ
    obtain ⟨u, hu, hβeq⟩ := ih β hβ
    refine ⟨(w : ℤ√d) * u, IsUnit.mul w.isUnit hu, ?_⟩
    rw [hαeq, hβeq, pow_succ']
    ring

/-- **No element has norm $q^{2n+1}$ over an inert prime.** Let $d < 0$ be an integer such that
the ring $\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$. Let $q$ be a prime number that
is also prime in $\mathbb{Z}[\sqrt{d}]$. Then for every natural number $n$, no
$\alpha \in \mathbb{Z}[\sqrt{d}]$ satisfies $|N(\alpha)| = q^{2n+1}$. -/
theorem inert_odd [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)] {q : ℕ} [Fact q.Prime]
    (hd : d < 0) (hqprime : Prime (q : ℤ√d)) :
    ∀ (n : ℕ) (α : ℤ√d),
      (Zsqrtd.norm α).natAbs = q ^ (2 * n + 1) → False := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih α hα
  have hq : q.Prime := Fact.out
  have hq0 : q ≠ 0 := hq.ne_zero
  have hexp : 2 * n + 1 ≠ 0 := by omega
  have hqf0 : q ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ hq0
  have hqf1 : q ^ (2 * n + 1) ≠ 1 := by
    intro hz
    have hdvd : q ∣ 1 := hz ▸ dvd_pow_self q hexp
    exact hq.ne_one (Nat.dvd_one.mp hdvd)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [Zsqrtd.norm_zero, Int.natAbs_zero] at hα
    exact hqf0 hα.symm
  have hαnu : ¬ IsUnit α := by
    intro hu
    have h1 := Zsqrtd.norm_eq_one_iff.mpr hu
    rw [hα] at h1
    exact hqf1 h1
  obtain ⟨β, w, hαeq, hnormβ⟩ := inert_peel hd hqprime hα hαnu hα0
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hdvd : q * q ∣ q := by
      rw [show (2 : ℕ) * 0 + 1 = 1 from rfl] at hnormβ
      simp only [pow_one] at hnormβ
      exact ⟨_, hnormβ.symm⟩
    have hle : q * q ≤ q := Nat.le_of_dvd hq.pos hdvd
    have hq1 : q ≤ 1 := by
      have hle2 : q * q ≤ q * 1 := by rwa [mul_one]
      exact le_of_mul_le_mul_left hle2 hq.pos
    have hlt := hq.one_lt
    omega
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hexpand : q ^ (2 * (n' + 1) + 1) = (q * q) * q ^ (2 * n' + 1) := by
      rw [show 2 * (n' + 1) + 1 = 2 + (2 * n' + 1) from by omega, pow_add,
        pow_two]
    rw [hexpand] at hnormβ
    have hβ : (Zsqrtd.norm β).natAbs = q ^ (2 * n' + 1) :=
      mul_left_cancel₀ (mul_ne_zero hq0 hq0) hnormβ
    exact ih n' (by omega) β hβ

/-- **Norm counts at an inert prime.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. If $q$ is a prime number that is also a prime element of
$\mathbb{Z}[\sqrt d]$, then for every $f \in \mathbb{N}$ we have $r(q^f) = k$ when $f$ is even and
$r(q^f) = 0$ when $f$ is odd. -/
theorem card_norm_inert_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {q f : ℕ} [Fact q.Prime]
    (hqprime : Prime (q : ℤ√d)) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = q ^ f} = if Even f then k else 0 := by
  have hq : q.Prime := Fact.out
  by_cases hf : Even f
  · obtain ⟨m, rfl⟩ := hf
    rw [ite_eq_left ⟨m, rfl⟩]
    have hqcast : (q : ℤ√d) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hpow0 : (q : ℤ√d) ^ m ≠ 0 := pow_ne_zero m hqcast
    refine card_repr_of_shape unitVal unitValInv hinv hinj hcomplete ((q : ℤ√d) ^ m) ?_ hpow0 ?_
    · have hnorm : ∀ j : ℕ,
          Zsqrtd.norm ((q : ℤ√d) ^ j) = ((q : ℤ) ^ j) ^ 2 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Zsqrtd.norm_mul, ih, Zsqrtd.norm_natCast]
          ring
      rw [hnorm, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, pow_two,
        ← pow_add]
    · intro α hα
      have hα2 : (Zsqrtd.norm α).natAbs = q ^ (2 * m) := by
        rw [two_mul]
        exact hα
      obtain ⟨u, hu, rfl⟩ := inert_even hd hqprime m α hα2
      exact ⟨u, hu, rfl⟩
  · rw [ite_eq_right hf]
    have hodd : Odd f := by
      rcases Nat.even_or_odd f with h | h
      · exact absurd h hf
      · exact h
    obtain ⟨t, rfl⟩ := hodd
    change Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = q ^ (2 * t + 1)}
      = 0
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨α, hα⟩ => inert_odd hd hqprime t α hα⟩

/-- **Elements of norm $p^e$ over a split prime.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt{d}]$ of numbers $a + b\sqrt{d}$ with $a, b \in \mathbb{Z}$ is a unique
factorization domain, with norm $N(a + b\sqrt{d}) = a^2 - db^2$ and conjugation
$\overline{a + b\sqrt{d}} = a - b\sqrt{d}$. Let $p$ be a prime number and let $\pi$ be a prime of
$\mathbb{Z}[\sqrt{d}]$ with $N(\pi) = p$ and $p = \pi\bar{\pi}$ such that $\bar{\pi}$ is also
prime. Then for every natural number $e$, every $\alpha \in \mathbb{Z}[\sqrt{d}]$ with
$|N(\alpha)| = p^e$ is of the form $\alpha = u\pi^j\bar{\pi}^k$ for some unit $u$ and natural
numbers $j, k$ with $j + k = e$. -/
theorem exists_unit_mul_split_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    (hd : d < 0) {p : ℕ} [Fact p.Prime]
    {π : ℤ√d} (hnorm : Zsqrtd.norm π = p) (hprime : Prime π)
    (hmul : (p : ℤ√d) = π * star π)
    (hπbar_prime : Prime (star π)) :
    ∀ (e' : ℕ) (α : ℤ√d),
      (Zsqrtd.norm α).natAbs = p ^ e' →
      ∃ u : ℤ√d,
        IsUnit u ∧ ∃ j k : ℕ, j + k = e' ∧ α = u * π ^ j * star π ^ k := by
  have hp : p.Prime := Fact.out
  have hπ0 : π ≠ 0 := hprime.ne_zero
  have hnorm_bar : Zsqrtd.norm (star π) = (p : ℤ) := by
    rw [Zsqrtd.norm_conj, hnorm]
  have hassoc_norm : ∀ {a b : ℤ√d}, Associated a b →
      (Zsqrtd.norm a).natAbs = (Zsqrtd.norm b).natAbs := by
    intro a b hass
    obtain ⟨w, hw⟩ := hass
    have hcon := congrArg (fun x => (Zsqrtd.norm x).natAbs) hw
    rw [Zsqrtd.norm_mul, Int.natAbs_mul] at hcon
    have hw1 : (Zsqrtd.norm (w : ℤ√d)).natAbs = 1 :=
      Zsqrtd.norm_eq_one_iff.mpr w.isUnit
    rw [hw1, mul_one] at hcon
    exact hcon
  intro e'
  induction e' with
  | zero =>
    intro α hα
    have hu : IsUnit α := Zsqrtd.norm_eq_one_iff.mp (by simpa using hα)
    exact ⟨α, hu, 0, 0, rfl, by simp⟩
  | succ e ih =>
    intro α hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      have h0 : Zsqrtd.norm (0 : ℤ√d) = 0 := Zsqrtd.norm_zero
      rw [h0, Int.natAbs_zero] at hα
      exact pow_ne_zero _ hp.ne_zero hα.symm
    have hαnu : ¬ IsUnit α := by
      intro hu
      have h1 : (Zsqrtd.norm α).natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
      rw [hα] at h1
      have hdvd : p ∣ 1 := h1 ▸ dvd_pow_self p (Nat.succ_ne_zero e)
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    obtain ⟨ϖ, hϖirr, hϖα⟩ := WfDvdMonoid.exists_irreducible_factor hαnu hα0
    have hϖprime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖirr
    obtain ⟨β, rfl⟩ := hϖα
    have hϖ_dvd_pe : ϖ ∣ ((p ^ (e + 1) : ℕ) : ℤ√d) := by
      have hαnorm : Zsqrtd.norm (ϖ * β) = ((p ^ (e + 1) : ℕ) : ℤ) := by
        have hnn := Zsqrtd.norm_nonneg hd.le (ϖ * β)
        have h := Int.natAbs_of_nonneg hnn
        rw [hα] at h
        exact h.symm
      have h2 : ϖ * β * star (ϖ * β) = ((p ^ (e + 1) : ℕ) : ℤ√d) := by
        have h := (Zsqrtd.norm_eq_mul_conj (ϖ * β)).symm
        rw [hαnorm] at h
        exact_mod_cast h
      have h1 : ϖ ∣ ϖ * β * star (ϖ * β) :=
        dvd_mul_of_dvd_left (dvd_mul_right ϖ β) _
      rwa [h2] at h1
    have hpe : ((p ^ (e + 1) : ℕ) : ℤ√d) = π ^ (e + 1) * star π ^ (e + 1) := by
      rw [Nat.cast_pow, hmul, mul_pow]
    rw [hpe] at hϖ_dvd_pe
    have hβnorm : ∀ {ϖn : ℕ}, (Zsqrtd.norm ϖ).natAbs = ϖn →
        ϖn * (Zsqrtd.norm β).natAbs = p ^ (e + 1) := by
      intro ϖn hϖn
      rw [Zsqrtd.norm_mul, Int.natAbs_mul, hϖn] at hα
      exact hα
    rcases hϖprime.dvd_mul.mp hϖ_dvd_pe with h | h
    · have hdvd : ϖ ∣ π := hϖprime.dvd_of_dvd_pow h
      have hass : Associated ϖ π := hϖprime.associated_of_dvd hprime hdvd
      have hϖnorm : (Zsqrtd.norm ϖ).natAbs = p := by
        rw [hassoc_norm hass, hnorm, Int.natAbs_natCast]
      have hβ : (Zsqrtd.norm β).natAbs = p ^ e := by
        have hmul := hβnorm hϖnorm
        rw [pow_succ'] at hmul
        exact mul_left_cancel₀ hp.ne_zero hmul
      obtain ⟨u, hu, j, k, hjk, hβeq⟩ := ih β hβ
      obtain ⟨w, hw⟩ := hass
      have hϖ : ϖ = π * ((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) := by
        rw [← hw]
        simp [mul_assoc, Units.mul_inv]
      refine ⟨((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) * u,
        IsUnit.mul w⁻¹.isUnit hu, j + 1, k, by omega, ?_⟩
      rw [hϖ, hβeq]
      ring
    · have hdvd : ϖ ∣ star π := hϖprime.dvd_of_dvd_pow h
      have hass : Associated ϖ (star π) :=
        hϖprime.associated_of_dvd hπbar_prime hdvd
      have hϖnorm : (Zsqrtd.norm ϖ).natAbs = p := by
        rw [hassoc_norm hass, hnorm_bar, Int.natAbs_natCast]
      have hβ : (Zsqrtd.norm β).natAbs = p ^ e := by
        have hmul := hβnorm hϖnorm
        rw [pow_succ'] at hmul
        exact mul_left_cancel₀ hp.ne_zero hmul
      obtain ⟨u, hu, j, k, hjk, hβeq⟩ := ih β hβ
      obtain ⟨w, hw⟩ := hass
      have hϖ : ϖ = star π * ((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) := by
        rw [← hw]
        simp [mul_assoc, Units.mul_inv]
      refine ⟨((w⁻¹ : (ℤ√d)ˣ) : ℤ√d) * u,
        IsUnit.mul w⁻¹.isUnit hu, j, k + 1, by omega, ?_⟩
      rw [hϖ, hβeq]
      ring

/-- **Norm counts at a split prime.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. Let $p$ be a prime number and $\pi \in \mathbb{Z}[\sqrt d]$
with $N(\pi) = p$ and $p = \pi\bar\pi$, where $\overline{a + b\sqrt d} = a - b\sqrt d$. If $\pi$
and $\bar\pi$ are prime and $\bar\pi$ is not associated to $\pi$, then $r(p^e) = k(e + 1)$ for
every $e \in \mathbb{N}$. -/
theorem card_norm_split_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {p e : ℕ} [Fact p.Prime] {π : ℤ√d}
    (hnorm : Zsqrtd.norm π = p) (hprime : Prime π) (hmul : (p : ℤ√d) = π * star π)
    (hπbar_prime : Prime (star π)) (hnassoc : ¬ Associated (star π) π) :
    Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = p ^ e} = k * (e + 1) := by
  have hp : p.Prime := Fact.out
  have hπ0 : π ≠ 0 := hprime.ne_zero
  have hnorm_bar : Zsqrtd.norm (star π) = (p : ℤ) := by
    rw [Zsqrtd.norm_conj, hnorm]
  have hπbar0 : star π ≠ 0 := hπbar_prime.ne_zero
  have hπ_ndvd_bar : ¬ π ∣ star π :=
    fun h => hnassoc (hprime.associated_of_dvd hπbar_prime h).symm
  have hbar_ndvd_pi : ¬ star π ∣ π :=
    fun h => hnassoc (hπbar_prime.associated_of_dvd hprime h)
  have hexists := exists_unit_mul_split_pow hd hnorm hprime hmul hπbar_prime
  -- uniqueness, case j < j'
  have hlt : ∀ (u u' : ℤ√d) (j j' : ℕ), IsUnit u → IsUnit u' →
      j ≤ e → j' ≤ e → j < j' →
      u * π ^ j * star π ^ (e - j) = u' * π ^ j' * star π ^ (e - j') →
      False := by
    intro u u' j j' hu hu' hje hj'e hlt heq
    have hle : j ≤ j' := le_of_lt hlt
    have hj' : π ^ j' = π ^ j * π ^ (j' - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have he : star π ^ (e - j) = star π ^ (e - j') * star π ^ (j' - j) := by
      have hsub : e - j = (e - j') + (j' - j) := by omega
      rw [hsub, pow_add]
    rw [hj', he] at heq
    have hc0 : π ^ j * star π ^ (e - j') ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hπbar0)
    have hcancel : u * star π ^ (j' - j) = u' * π ^ (j' - j) := by
      apply mul_left_cancel₀ hc0
      linear_combination heq
    have hπdvd : π ∣ u * star π ^ (j' - j) := by
      rw [hcancel]
      have h1le : 1 ≤ j' - j := by omega
      have hpdvd : π ∣ π ^ (j' - j) := by
        have h := pow_dvd_pow π h1le
        rwa [pow_one] at h
      obtain ⟨c, hc⟩ := hpdvd
      exact ⟨u' * c, by rw [hc]; ring⟩
    rcases hprime.dvd_mul.mp hπdvd with h | h
    · have hu1 : u ∣ 1 := isUnit_iff_dvd_one.mp hu
      exact hprime.not_isUnit (isUnit_of_dvd_one (h.trans hu1))
    · exact hπ_ndvd_bar (hprime.dvd_of_dvd_pow h)
  -- uniqueness, case j' < j
  have hgt : ∀ (u u' : ℤ√d) (j j' : ℕ), IsUnit u → IsUnit u' →
      j ≤ e → j' ≤ e → j' < j →
      u * π ^ j * star π ^ (e - j) = u' * π ^ j' * star π ^ (e - j') →
      False := by
    intro u u' j j' hu hu' hje hj'e hlt heq
    have hle : j' ≤ j := le_of_lt hlt
    have hj : π ^ j = π ^ j' * π ^ (j - j') := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have he : star π ^ (e - j') = star π ^ (e - j) * star π ^ (j - j') := by
      have hsub : e - j' = (e - j) + (j - j') := by omega
      rw [hsub, pow_add]
    rw [hj, he] at heq
    have hc0 : π ^ j' * star π ^ (e - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hπbar0)
    have hcancel : u * π ^ (j - j') = u' * star π ^ (j - j') := by
      apply mul_left_cancel₀ hc0
      linear_combination heq
    have hπdvd : star π ∣ u * π ^ (j - j') := by
      rw [hcancel]
      have h1le : 1 ≤ j - j' := by omega
      have hpdvd : star π ∣ star π ^ (j - j') := by
        have h := pow_dvd_pow (star π) h1le
        rwa [pow_one] at h
      obtain ⟨c, hc⟩ := hpdvd
      exact ⟨u' * c, by rw [hc]; ring⟩
    rcases hπbar_prime.dvd_mul.mp hπdvd with h | h
    · have hu1 : u ∣ 1 := isUnit_iff_dvd_one.mp hu
      exact hπbar_prime.not_isUnit (isUnit_of_dvd_one (h.trans hu1))
    · exact hbar_ndvd_pi (hπbar_prime.dvd_of_dvd_pow h)
  have huniq : ∀ (u u' : ℤ√d) (j j' : ℕ), IsUnit u → IsUnit u' →
      j ≤ e → j' ≤ e →
      u * π ^ j * star π ^ (e - j) = u' * π ^ j' * star π ^ (e - j') →
      j = j' ∧ u = u' := by
    intro u u' j j' hu hu' hje hj'e heq
    have hjeq : j = j' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt u u' j j' hu hu' hje hj'e h heq
      · exact hgt u u' j j' hu hu' hje hj'e h heq
    subst hjeq
    refine ⟨rfl, ?_⟩
    have hc0 : π ^ j * star π ^ (e - j) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hπbar0)
    apply mul_left_cancel₀ hc0
    linear_combination heq
  have hunit : ∀ i, IsUnit (unitVal i) := fun i => IsUnit.of_mul_eq_one _ (hinv i)
  have hnorm_pow : ∀ (x : ℤ√d) (j : ℕ),
      Zsqrtd.norm (x ^ j) = (Zsqrtd.norm x) ^ j := by
    intro x j
    induction j with
    | zero => simp
    | succ n ih => simp [pow_succ', Zsqrtd.norm_mul, ih]
  have hφnorm : ∀ (i : Fin k) (j : Fin (e + 1)),
      (Zsqrtd.norm (unitVal i * π ^ (j : ℕ) * star π ^ (e - (j : ℕ)))).natAbs
        = p ^ e := by
    intro i j
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul]
    have hu1 : (Zsqrtd.norm (unitVal i)).natAbs = 1 :=
      Zsqrtd.norm_eq_one_iff.mpr (hunit i)
    have hπj : (Zsqrtd.norm (π ^ (j : ℕ))).natAbs = p ^ (j : ℕ) := by
      rw [hnorm_pow, hnorm, Int.natAbs_pow, Int.natAbs_natCast]
    have hπbar : (Zsqrtd.norm (star π ^ (e - (j : ℕ)))).natAbs
        = p ^ (e - (j : ℕ)) := by
      rw [hnorm_pow, hnorm_bar, Int.natAbs_pow, Int.natAbs_natCast]
    rw [hu1, hπj, hπbar, one_mul, ← pow_add]
    congr 1
    exact Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)
  let phi_map : Fin k × Fin (e + 1) →
      {α : ℤ√d // (Zsqrtd.norm α).natAbs = p ^ e} := fun t =>
    ⟨unitVal t.1 * π ^ (t.2 : ℕ) * star π ^ (e - (t.2 : ℕ)), hφnorm t.1 t.2⟩
  have hbij : Function.Bijective phi_map := by
    constructor
    · intro t t' h
      have hval : unitVal t.1 * π ^ (t.2 : ℕ) * star π ^ (e - (t.2 : ℕ)) =
          unitVal t'.1 * π ^ (t'.2 : ℕ) * star π ^ (e - (t'.2 : ℕ)) :=
        congrArg Subtype.val h
      have hjle : (t.2 : ℕ) ≤ e := Nat.le_of_lt_succ t.2.2
      have hjle' : (t'.2 : ℕ) ≤ e := Nat.le_of_lt_succ t'.2.2
      obtain ⟨hjeq, hueq⟩ :=
        huniq _ _ _ _ (hunit t.1) (hunit t'.1) hjle hjle' hval
      exact Prod.ext (hinj hueq) (Fin.ext hjeq)
    · rintro ⟨α, hα⟩
      obtain ⟨u, hu, j, k, hjk, hαeq⟩ := hexists e α hα
      obtain ⟨i, hiu⟩ := hcomplete u hu
      refine ⟨(i, ⟨j, by omega⟩), ?_⟩
      apply Subtype.ext
      change unitVal i * π ^ j * star π ^ (e - j) = α
      have hk : k = e - j := by omega
      rw [hiu, ← hk]
      exact hαeq.symm
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard.symm

/-- **Norm counts determined by prime powers.** Let $d < 0$ be an integer such that the ring
$\mathbb{Z}[\sqrt d]$ of elements $a + b\sqrt d$ ($a, b \in \mathbb{Z}$) is a unique factorization
domain with exactly $k$ units, and let $N(a + b\sqrt d) = a^2 - db^2$ be the norm. Assume that for
each $n \in \mathbb{N}$ the set of $\alpha \in \mathbb{Z}[\sqrt d]$ with $|N(\alpha)| = n$ is
finite, and let $r(n)$ be its size. Let $D : \mathbb{N} \to \mathbb{Z}$ satisfy $D(1) = 1$ and
$D(mn) = D(m)\,D(n)$ for all coprime $m, n$. If $r(p^e) = k\,D(p^e)$ for every prime $p$ and every
$e \ge 1$, then $r(n) = k\,D(n)$ for every $n \ne 0$. -/
theorem card_norm_eq_mul_of_prime_pow [IsDomain (ℤ√d)] [UniqueFactorizationMonoid (ℤ√d)]
    [∀ n : ℕ, Fintype {α : ℤ√d // (Zsqrtd.norm α).natAbs = n}]
    (hd : d < 0) {k : ℕ} (unitVal unitValInv : Fin k → ℤ√d)
    (hinv : ∀ i, unitVal i * unitValInv i = 1) (hinj : Function.Injective unitVal)
    (hcomplete : ∀ u : ℤ√d, IsUnit u → ∃ i, unitVal i = u) {D : ℕ → ℤ} (hD1 : D 1 = 1)
    (hDmul : ∀ {m n : ℕ}, Nat.Coprime m n → D (m * n) = D m * D n)
    (hpp : ∀ {p e : ℕ}, p.Prime → 0 < e →
      (Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = p ^ e} : ℤ) = k * D (p ^ e))
    {n : ℕ} (hn : n ≠ 0) :
    (Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = n} : ℤ) = k * D n := by
  have hk0 : (k : ℤ) ≠ 0 := by
    have h1 := card_repr_of_shape unitVal unitValInv hinv hinj hcomplete (1 : ℤ√d)
      (show (Zsqrtd.norm (1 : ℤ√d)).natAbs = 1 by simp) one_ne_zero
      (fun α hα => ⟨α, Zsqrtd.norm_eq_one_iff.mp hα, by simp⟩)
    have hpos : 0 < Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = 1} :=
      Fintype.card_pos_iff.mpr ⟨⟨1, by simp⟩⟩
    omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [card_repr_of_shape unitVal unitValInv hinv hinj hcomplete (1 : ℤ√d)
      (show (Zsqrtd.norm (1 : ℤ√d)).natAbs = 1 by simp) one_ne_zero
      (fun α hα => ⟨α, Zsqrtd.norm_eq_one_iff.mp hα, by simp⟩), hD1, mul_one]
  obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
  set e := n.factorization p with he
  have hepos : 0 < e := hpprime.factorization_pos_of_dvd hn hpdvd
  set m := p ^ e with hm
  obtain ⟨c, hc⟩ : m ∣ n := Nat.ordProj_dvd n p
  have hm0 : m ≠ 0 := pow_ne_zero _ hpprime.ne_zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hn (by rw [hc, mul_zero])
  by_cases hc1 : c = 1
  · subst hc1
    rw [mul_one] at hc
    rw [hc]
    exact hpp hpprime hepos
  have hm1 : 1 < m := Nat.one_lt_pow hepos.ne' hpprime.one_lt
  have hcop : Nat.Coprime m c := by
    have hndvd : ¬ p ∣ c := by
      have h := Nat.not_dvd_ordCompl hpprime hn
      rwa [← he, ← hm, hc, Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hm0)] at h
    exact (hpprime.coprime_iff_not_dvd.mpr hndvd).pow_left e
  have hm_lt : m < n := by
    rw [hc]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero hm0) (by omega)
  have hc_lt : c < n := by
    rw [hc]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hc0) hm1
  have h := card_mul_of_coprime hd unitVal unitValInv hinv hinj hcomplete hcop hm0 hc0
  have hZ : (Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = m} : ℤ) *
      Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = c}
      = k * Fintype.card {α : ℤ√d // (Zsqrtd.norm α).natAbs = m * c} := by
    exact_mod_cast h
  rw [ih m hm_lt hm0, ih c hc_lt hc0] at hZ
  rw [hc, hDmul hcop]
  apply mul_left_cancel₀ hk0
  rw [← hZ]
  ring

end

end Zsqrtd

end

section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Gaussian prime basics

Units, norm-primality, and small primes in the Gaussian integers `GaussianInt`.
-/


namespace GaussianInt

section

/-- **Units of the Gaussian integers.** A Gaussian integer $x \in \mathbb{Z}[i]$ is a unit if
and only if $x$ is one of $1$, $-1$, $i$ and $-i$. -/
theorem gaussianInt_isUnit_iff (x : GaussianInt) :
    IsUnit x ↔ x = 1 ∨ x = -1 ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  rw [← Zsqrtd.norm_eq_one_iff]
  constructor
  · intro h
    have hnorm : Zsqrtd.norm x = 1 := by
      have hnn := GaussianInt.norm_nonneg x
      have hcast : ((Zsqrtd.norm x).natAbs : ℤ) = Zsqrtd.norm x :=
        Int.natAbs_of_nonneg hnn
      omega
    cases x with
    | mk r i =>
      have h2 : r * r - -1 * i * i = 1 := hnorm
      have hsum : r * r + i * i = 1 := by linear_combination h2
      have hr : r * r = 0 ∨ r * r = 1 := by
        have g1 : 0 ≤ r * r := mul_self_nonneg r
        have g2 : 0 ≤ i * i := mul_self_nonneg i
        omega
      have hi : i * i = 0 ∨ i * i = 1 := by
        have g1 : 0 ≤ r * r := mul_self_nonneg r
        have g2 : 0 ≤ i * i := mul_self_nonneg i
        omega
      rcases hr with hr | hr <;> rcases hi with hi | hi
      · exfalso; omega
      · rw [mul_self_eq_zero] at hr
        rw [mul_self_eq_one_iff] at hi
        subst hr
        rcases hi with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rw [mul_self_eq_one_iff] at hr
        rw [mul_self_eq_zero] at hi
        subst hi
        rcases hr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exfalso; omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide

/-- **Gaussian integers of prime norm are prime.** Let $\pi = a + bi \in \mathbb{Z}[i]$ and
let $N(\pi) = a^2 + b^2$ be its norm. If the absolute value of $N(\pi)$ is a prime number,
then $\pi$ is a prime element of $\mathbb{Z}[i]$. -/
theorem gaussianInt_prime_of_natAbs_norm_prime {π : GaussianInt}
    (h : (Zsqrtd.norm π).natAbs.Prime) : Prime π :=
  Zsqrtd.prime_of_natAbs_norm_prime h

/-- **1 + i is a Gaussian prime.** The Gaussian integer $1 + i$ is a prime element of
$\mathbb{Z}[i]$; its norm is $2$. -/
theorem gaussianInt_prime_one_add_I : Prime (⟨1, 1⟩ : GaussianInt) :=
  gaussianInt_prime_of_natAbs_norm_prime (by decide)

/-- **Factorization of 2 in the Gaussian integers.** In $\mathbb{Z}[i]$ we have
$2 = -i \cdot (1 + i)^2$, where $-i$ is a unit with inverse $i$. -/
theorem gaussianInt_two_eq : (2 : GaussianInt)
    = (⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩ : GaussianIntˣ) * ⟨1, 1⟩ ^ 2 := by
  decide

/-- **Enumeration of the Gaussian units.** The map $u$ on $\{0, 1, 2, 3\}$ with $u_0 = 1$,
$u_1 = -1$, $u_2 = i$ and $u_3 = -i$ in $\mathbb{Z}[i]$, listing the four units of
$\mathbb{Z}[i]$. -/
def unitVal : Fin 4 → GaussianInt := fun i =>
  if i = 0 then 1 else if i = 1 then -1 else if i = 2 then ⟨0, 1⟩
    else ⟨0, -1⟩

/-- **The four Gaussian units are distinct.** Let $u_0 = 1$, $u_1 = -1$, $u_2 = i$ and
$u_3 = -i$ in $\mathbb{Z}[i]$. For $j, k \in \{0, 1, 2, 3\}$, if $u_j = u_k$ then $j = k$. -/
theorem unitVal_inj : Function.Injective unitVal := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- **The enumeration of the Gaussian units is complete.** Let $u_0 = 1$, $u_1 = -1$, $u_2 = i$
and $u_3 = -i$. Every unit $u$ of $\mathbb{Z}[i]$ equals $u_j$ for some $j \in \{0, 1, 2, 3\}$. -/
theorem unitVal_complete (u : GaussianInt) (hu : IsUnit u) :
    ∃ i, unitVal i = u := by
  rcases (gaussianInt_isUnit_iff u).mp hu with rfl | rfl | rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

/-- **Inverses of the Gaussian units.** The map $v$ on $\{0, 1, 2, 3\}$ with $v_0 = 1$,
$v_1 = -1$, $v_2 = -i$ and $v_3 = i$ in $\mathbb{Z}[i]$, listing the inverses of the units
$1$, $-1$, $i$ and $-i$ in that order. -/
def unitValInv : Fin 4 → GaussianInt := fun i =>
  if i = 0 then 1 else if i = 1 then -1 else if i = 2 then ⟨0, -1⟩
    else ⟨0, 1⟩

/-- **Each Gaussian unit times its listed inverse is one.** Let $u_0 = 1$, $u_1 = -1$,
$u_2 = i$, $u_3 = -i$ and $v_0 = 1$, $v_1 = -1$, $v_2 = -i$, $v_3 = i$ in $\mathbb{Z}[i]$.
Then $u_j v_j = 1$ for every $j \in \{0, 1, 2, 3\}$. -/
theorem unitVal_mul_unitValInv (i : Fin 4) :
    unitVal i * unitValInv i = 1 := by
  fin_cases i <;> decide

end

end GaussianInt

end

section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Gaussian split primes

Primes `p ≡ 1 mod 4` split in the Gaussian integers `GaussianInt`, and the count of
representations of prime powers `p ^ e` as a norm.
-/


namespace GaussianInt

section

/-- **Primes congruent to 1 mod 4 split in the Gaussian integers.** Let $p$ be a prime with
$p \equiv 1 \pmod 4$. Then there is a prime element $\pi = a + bi$ of $\mathbb{Z}[i]$ whose norm
$N(\pi) = a^2 + b^2$ equals $p$. -/
theorem gaussianInt_split_prime {p : ℕ} [Fact p.Prime] (h : p % 4 = 1) :
    ∃ π : GaussianInt, Zsqrtd.norm π = p ∧ Prime π := by
  have hne : p % 4 ≠ 3 := by omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hne
  have hcast : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  have hnorm : Zsqrtd.norm (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt) = (p : ℤ) := by
    rw [Zsqrtd.norm_def]
    linear_combination hcast
  refine ⟨⟨(a : ℤ), (b : ℤ)⟩, hnorm, ?_⟩
  apply gaussianInt_prime_of_natAbs_norm_prime
  rw [hnorm, Int.natAbs_natCast]
  exact Fact.out


/-- **Factoring a prime as a Gaussian integer times its conjugate.** Let $p$ be a prime, write
$N(a + bi) = a^2 + b^2$ for the norm on $\mathbb{Z}[i]$, and let $\pi \in \mathbb{Z}[i]$ satisfy
$N(\pi) = p$. Then $p = \pi \bar{\pi}$ in $\mathbb{Z}[i]$, where $\bar{\pi}$ is the complex
conjugate of $\pi$, and $\bar{\pi}$ is a prime element of $\mathbb{Z}[i]$. -/
theorem gaussianInt_split_conj {p : ℕ} [Fact p.Prime] {π : GaussianInt}
    (hnorm : Zsqrtd.norm π = p) :
    (p : GaussianInt) = π * star π ∧ Prime (star π) := by
  have h := Zsqrtd.norm_eq_mul_conj π
  rw [hnorm] at h
  refine ⟨?_, ?_⟩
  · exact_mod_cast h
  · apply gaussianInt_prime_of_natAbs_norm_prime
    rw [Zsqrtd.norm_conj, hnorm, Int.natAbs_natCast]
    exact Fact.out


/-- **Gaussian integers of split prime norm are not associate to their conjugates.** Write
$N(a + bi) = a^2 + b^2$ for the norm on $\mathbb{Z}[i]$. Let $p$ be a prime with
$p \equiv 1 \pmod 4$ and let $\pi \in \mathbb{Z}[i]$ satisfy $N(\pi) = p$. Then the complex
conjugate $\bar{\pi}$ is not associated to $\pi$: there is no unit $u$ of $\mathbb{Z}[i]$ with
$\bar{\pi} u = \pi$. -/
theorem gaussianInt_split_nonassociated {p : ℕ} [Fact p.Prime] {π : GaussianInt}
    (hnorm : Zsqrtd.norm π = p) (h1 : p % 4 = 1) :
    ¬ Associated (star π) π := by
  have hsq : ∀ c : ℤ, c * c = (p : ℤ) → False := fun c hc =>
    (Nat.prime_iff_prime_int.mp Fact.out).not_isSquare ⟨c, hc.symm⟩
  have htwo : ∀ c : ℤ, 2 * (c * c) = (p : ℤ) → False := by
    intro c hc
    omega -- `2 * (c * c)` is even, while `p % 4 = 1`
  intro hassoc
  obtain ⟨a, b⟩ := π
  obtain ⟨u, hu⟩ := hassoc
  have hu4 := (gaussianInt_isUnit_iff (u : GaussianInt)).mp u.isUnit
  rw [Zsqrtd.norm_def] at hnorm
  rcases hu4 with hcase | hcase | hcase | hcase
  · -- u = 1
    rw [hcase, mul_one] at hu
    have him := congrArg Zsqrtd.im hu
    simp only [Zsqrtd.im_star] at him
    have hb0 : b = 0 := by omega
    rw [hb0] at hnorm
    have haa : a * a = (p : ℤ) := by linear_combination hnorm
    exact hsq a haa
  · -- u = -1
    rw [hcase, show (-1 : GaussianInt) = ⟨-1, 0⟩ from rfl] at hu
    have hre := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre
    have ha0 : a = 0 := by linarith
    rw [ha0] at hnorm
    have hbb : b * b = (p : ℤ) := by linear_combination hnorm
    exact hsq b hbb
  · -- u = I
    rw [hcase] at hu
    have hre := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre
    have hab : a = b := by linarith
    subst hab
    have h2 : 2 * (a * a) = (p : ℤ) := by linear_combination hnorm
    exact htwo a h2
  · -- u = -I
    rw [hcase] at hu
    have hre := congrArg Zsqrtd.re hu
    simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre
    have hab : a = -b := by linarith
    subst hab
    have h2 : 2 * (b * b) = (p : ℤ) := by linear_combination hnorm
    exact htwo b h2


/-- Elements of `GaussianInt` with norm `natAbs` equal to `n` form a finite type. -/
noncomputable instance gaussianIntReprFintype (n : ℕ) :
    Fintype {α : GaussianInt // (Zsqrtd.norm α).natAbs = n} := by
  have hnn2 : (n : ℤ) ≤ (n : ℤ) * n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hpos
      have h := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ (n : ℤ) by positivity)
      rwa [one_mul] at h
  have hbound : ∀ c : ℤ, c * c ≤ (n : ℤ) → |c| ≤ (n : ℤ) := by
    intro c hc
    have h2 : c ^ 2 ≤ (n : ℤ) ^ 2 := by
      rw [pow_two, pow_two]
      exact le_trans hc hnn2
    have h3 := sq_le_sq.mp h2
    rwa [abs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) by positivity)] at h3
  classical
  apply Fintype.ofInjective
    (fun a : {α : GaussianInt // (Zsqrtd.norm α).natAbs = n} =>
      (⟨(a.1.re, a.1.im), by
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hnn := GaussianInt.norm_nonneg a.1
        have hnorm : Zsqrtd.norm a.1 = (n : ℤ) := by
          have h := Int.natAbs_of_nonneg hnn
          rw [a.2] at h
          exact h.symm
        rw [Zsqrtd.norm_def] at hnorm
        have hdecomp : a.1.re * a.1.re + a.1.im * a.1.im = (n : ℤ) := by
          linear_combination hnorm
        have him0 : 0 ≤ a.1.im * a.1.im := mul_self_nonneg _
        have hre0 : 0 ≤ a.1.re * a.1.re := mul_self_nonneg _
        have hre : a.1.re * a.1.re ≤ (n : ℤ) := by linarith
        have him : a.1.im * a.1.im ≤ (n : ℤ) := by linarith
        rw [← abs_le, ← abs_le]
        exact ⟨hbound _ hre, hbound _ him⟩⟩ :
        Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)))
  intro a b hab
  have hpair : (a.1.re, a.1.im) = (b.1.re, b.1.im) := congrArg Subtype.val hab
  rw [Prod.mk.injEq] at hpair
  exact Subtype.ext (Zsqrtd.ext hpair.1 hpair.2)


/-- **Number of Gaussian integers of norm a power of a split prime.** Write
$N(a + bi) = a^2 + b^2$ for the norm on $\mathbb{Z}[i]$. Let $p$ be a prime with
$p \equiv 1 \pmod 4$, let $e$ be a natural number, and suppose $\pi \in \mathbb{Z}[i]$ is a prime
element with $N(\pi) = p$. Then exactly $4(e + 1)$ Gaussian integers $\alpha$ satisfy
$|N(\alpha)| = p^e$. -/
theorem gaussianInt_card_repr_prime_pow {p e : ℕ} [Fact p.Prime]
    (h1 : p % 4 = 1) {π : GaussianInt} (hnorm : Zsqrtd.norm π = p)
    (hprime : Prime π) :
    Fintype.card {α : GaussianInt // (Zsqrtd.norm α).natAbs = p ^ e} = 4 * (e + 1) :=
  Zsqrtd.card_norm_split_pow (by norm_num) unitVal unitValInv unitVal_mul_unitValInv
    unitVal_inj unitVal_complete hnorm hprime (gaussianInt_split_conj hnorm).1
    (gaussianInt_split_conj hnorm).2 (gaussianInt_split_nonassociated hnorm h1)

end

end GaussianInt

end

section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Ordered signed sums of squares
Ordered signed integer vectors and their representation numbers.
-/

section

namespace SumSquares

/-- **Integer solutions of a sum of squares.** For natural numbers $k$ and $n$, the solution set
is the set of all integer vectors $x = (x_1, \dots, x_k) \in \mathbb{Z}^k$ with
$x_1^2 + \cdots + x_k^2 = n$. -/
def solutions (k n : ℕ) : Set (Fin k → ℤ) :=
  { x | dotProduct x x = (n : ℤ) }

/-- **Representation numbers of sums of squares.** For natural numbers $k$ and $n$, the
representation number $r_k(n)$ is the number of elements of the solution set, that is, the
number of integer vectors $(x_1, \dots, x_k) \in \mathbb{Z}^k$ with $x_1^2 + \cdots + x_k^2 = n$.
Representations that differ in the order or the signs of the entries are counted separately. -/
noncomputable def representationNumber (k n : ℕ) : ℕ :=
  (solutions k n).ncard

@[simp]
theorem mem_solutions {k n : ℕ} {x : Fin k → ℤ} :
    x ∈ solutions k n ↔ dotProduct x x = (n : ℤ) :=
  Iff.rfl

/-- **Finitely many representations as a sum of squares.** For all natural numbers $k$ and $n$,
there are only finitely many integer vectors $(x_1, \dots, x_k) \in \mathbb{Z}^k$ with
$x_1^2 + \cdots + x_k^2 = n$. -/
theorem solutions_finite (k n : ℕ) : Set.Finite (solutions k n) := by
  apply (Set.Finite.pi fun _ => Set.finite_Icc (-(n : ℤ)) (n : ℤ)).subset
  intro x hx
  rw [Set.mem_pi]
  intro i _
  rw [Set.mem_Icc]
  have hsq : x i ^ 2 ≤ (n : ℤ) := by
    rw [← (mem_solutions.mp hx)]
    simpa only [dotProduct, pow_two] using
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (x j))
        (Finset.mem_univ i)
  have habs : |x i| ≤ (n : ℤ) := by
    simpa only [Int.natCast_natAbs] using (Int.natAbs_le_self_sq (x i)).trans hsq
  exact abs_le.mp habs

/-- **The representation number counts a finite set.** For all natural numbers $k$ and $n$, the
representation number $r_k(n)$ equals the number of elements of the finite solution set of
integer vectors $(x_1, \dots, x_k) \in \mathbb{Z}^k$ with $x_1^2 + \cdots + x_k^2 = n$. -/
theorem representationNumber_eq_toFinset_card (k n : ℕ) :
    representationNumber k n = (solutions_finite k n).toFinset.card := by
  exact Set.ncard_eq_toFinset_card _ _

/-- **The zero vector represents zero as a sum of squares.** For every $k \in \mathbb{N}$, the
zero vector of $\mathbb{Z}^k$ has squared norm $0$, that is, it lies in the set of integer
vectors $x \in \mathbb{Z}^k$ with $x_1^2 + \cdots + x_k^2 = 0$. -/
theorem zero_mem_solutions (k : ℕ) :
    (0 : Fin k → ℤ) ∈ solutions k 0 := by
  simp [mem_solutions, dotProduct]

theorem zero_notMem_solutions_succ (k n : ℕ) :
    (0 : Fin k → ℤ) ∉ solutions k (n + 1) := by
  simp only [mem_solutions]
  intro h
  have h0 : dotProduct (0 : Fin k → ℤ) (0 : Fin k → ℤ) = 0 := by
    simp [dotProduct]
  rw [h0] at h
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  exact hne h.symm

@[simp]
theorem neg_mem_iff {k n : ℕ} {x : Fin k → ℤ} :
    (-x) ∈ solutions k n ↔ x ∈ solutions k n := by
  simp [mem_solutions, neg_dotProduct, dotProduct_neg]

/-- **Solution set of the empty sum at zero.** The set of vectors $x \in \mathbb{Z}^0$
whose sum of squares (an empty sum) equals $0$ is all of $\mathbb{Z}^0$. -/
theorem solutions_zero_zero : solutions 0 0 = Set.univ := by
  ext x
  simp [mem_solutions, dotProduct]

/-- **Zero squares never sum to a positive integer.** For every natural number $n \ge 1$, no
vector $x \in \mathbb{Z}^0$ has sum of squares equal to $n$; that is, the solution set is empty. -/
theorem solutions_zero_succ (n : ℕ) : solutions 0 (n + 1) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, mem_solutions, iff_false]
  intro h
  have h0 : dotProduct x x = 0 := by
    simp [dotProduct]
  have heq : ((n + 1 : ℕ) : ℤ) = 0 := by
    calc ((n + 1 : ℕ) : ℤ) = dotProduct x x := h.symm
      _ = 0 := h0
  have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  exact hne heq

/-- **Solution set of one square equal to zero.** The set of vectors $x \in \mathbb{Z}^1$
with $x_1^2 = 0$ consists of the zero vector alone. -/
theorem solutions_one_zero : solutions 1 0 = {(0 : Fin 1 → ℤ)} := by
  ext x
  simp only [mem_solutions, Set.mem_singleton_iff]
  have hDot : dotProduct x x = x (0 : Fin 1) * x 0 := by
    simp only [dotProduct]
    have hU : (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    rw [hU, Finset.sum_singleton]
  rw [hDot]
  have hx : x = (0 : Fin 1 → ℤ) ↔ x (0 : Fin 1) = 0 := by
    constructor
    · intro h
      exact congr_fun h 0
    · intro h0
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [hi, h0, Pi.zero_apply]
  rw [hx]
  simp [mul_eq_zero]

/-- **Zero as a sum of zero squares.** The representation number $r_0(0)$, the number of integer
vectors $x \in \mathbb{Z}^0$ whose sum of squares (an empty sum) equals $0$, is $1$. -/
theorem representationNumber_zero_zero : representationNumber 0 0 = 1 := by
  simp [representationNumber, solutions_zero_zero, Set.ncard_univ]

/-- **Positive integers have no representation as a sum of zero squares.** For every natural
number $n \ge 1$, the representation number $r_0(n)$, the number of integer vectors
$x \in \mathbb{Z}^0$ whose sum of squares (an empty sum) equals $n$, is $0$. -/
theorem representationNumber_zero_succ (n : ℕ) :
    representationNumber 0 (n + 1) = 0 := by
  simp [representationNumber, solutions_zero_succ]

/-- **Zero as a sum of one square.** The representation number $r_1(0)$, the number of integer
vectors $x \in \mathbb{Z}^1$ with $x_1^2 = 0$, equals $1$. -/
theorem representationNumber_one_zero : representationNumber 1 0 = 1 := by
  simp [representationNumber, solutions_one_zero]

end SumSquares

end

section
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Jacobi two-square count formula

The number `SumSquares.representationNumber 2 n` of ordered signed representations of `n`
as a sum of two squares equals four times the divisor sum of the nonprincipal character mod 4
(`representationNumber_two_jacobi_count`). The proof counts Gaussian integers of norm `n`
with the ring-independent norm-fiber counts of `MathlibExt.NumberTheory.ZsqrtdNormFactorization`
at `d = -1`.

## References

Jacobi's two-square theorem `r₂(n) = 4 (d₁(n) - d₃(n))`: G. H. Hardy and E. M. Wright,
*An Introduction to the Theory of Numbers*, 6th edition, Oxford University Press, 2008,
Section 16.9, Theorem 278.
The proof develops the Gaussian-integer route directly (norm multiplicativity and prime
splitting in `GaussianInt`, from the `GaussianInt` lemmas in `GaussianIntPrimeBasics` and
`GaussianIntSplitPrimes`, plus divisor bookkeeping). It does not adapt the separate Gaussian
norm-count development in `MathlibExt/NumberTheory/ArithmeticFunction/FourTriangularNumbers.lean`,
which is the related existing repository development for Gaussian norm counts.
-/


namespace SumSquares

open GaussianInt (gaussianInt_prime_one_add_I gaussianInt_two_eq gaussianInt_split_prime
  gaussianIntReprFintype gaussianInt_card_repr_prime_pow unitVal unitValInv
  unitVal_mul_unitValInv unitVal_inj unitVal_complete)

section

/-- **Divisor sum of the character modulo 4.** For a natural number $n$, this is the integer
$\sum_{d \mid n} \chi_4(d)$, the sum over the positive divisors $d$ of $n$ of the nonprincipal
Dirichlet character $\chi_4$ modulo 4, which takes the value $0$ at even $d$, $1$ at
$d \equiv 1 \pmod 4$ and $-1$ at $d \equiv 3 \pmod 4$. For $n = 0$ there are no divisors and the
sum is $0$. -/
noncomputable def divChiSum (n : ℕ) : ℤ := ∑ d ∈ Nat.divisors n, ZMod.χ₄ d

/-- **The divisor sum of $\chi_4$ is multiplicative.** Let $\chi_4$ be the nonprincipal Dirichlet
character modulo 4 and, for a natural number $n$, write $S(n) = \sum_{d \mid n} \chi_4(d)$ for
the sum over the positive divisors $d$ of $n$ (so $S(0) = 0$). If $m$ and $n$ are coprime natural
numbers, then $S(mn) = S(m)\,S(n)$. -/
theorem divChiSum_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    divChiSum (m * n) = divChiSum m * divChiSum n := by
  have himg : Nat.divisors (m * n) = (Nat.divisors m ×ˢ Nat.divisors n).image
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    rw [Nat.divisors_mul]
    exact Finset.mul_def
  unfold divChiSum
  rw [himg, Finset.sum_image h.mul_injOn_divisors, Finset.sum_product,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simpa using ZMod.χ₄.map_mul (a : ZMod 4) (b : ZMod 4)

/-- **The divisor sum of $\chi_4$ at one.** For the nonprincipal Dirichlet character $\chi_4$
modulo 4, the sum $\sum_{d \mid 1} \chi_4(d)$ over the divisors of $1$ equals $1$. -/
theorem divChiSum_one : divChiSum 1 = 1 := by
  simp [divChiSum]

/-- **The divisor sum of $\chi_4$ at powers of two.** Let $\chi_4$ be the nonprincipal Dirichlet
character modulo 4. For every natural number $e$, $\sum_{d \mid 2^e} \chi_4(d) = 1$: only the
divisor $1$ contributes. -/
theorem divChiSum_prime_pow_two (e : ℕ) : divChiSum (2 ^ e) = 1 := by
  rw [divChiSum, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map, Function.Embedding.coeFn_mk]
  rw [Finset.sum_eq_single 0]
  · simp [ZMod.χ₄_nat_eq_if_mod_four]
  · intro j _ hj0
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hmod : (2 ^ (c + 1)) % 2 = 0 := by
      rw [Nat.pow_mod]
      norm_num
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left hmod]
  · intro h
    simp at h

/-- `p ^ j ≡ 1 mod 4` when `p ≡ 1 mod 4`. -/
private theorem pow_mod_four_eq_one_of {p j : ℕ} (h : p % 4 = 1) :
    (p ^ j) % 4 = 1 := by
  rw [Nat.pow_mod, h]
  simp

/-- **The divisor sum of $\chi_4$ at powers of a prime $p \equiv 1 \pmod 4$.** Let $\chi_4$ be
the nonprincipal Dirichlet character modulo 4. If $p$ is a prime with $p \equiv 1 \pmod 4$ and
$e$ is a natural number, then $\sum_{d \mid p^e} \chi_4(d) = e + 1$. -/
theorem divChiSum_prime_pow_split {p e : ℕ} (hp : p.Prime)
    (h : p % 4 = 1) : divChiSum (p ^ e) = ((e + 1 : ℕ) : ℤ) := by
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [divChiSum, Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hall : ∀ j ∈ Finset.range (e + 1), ZMod.χ₄ (↑(p ^ j)) = 1 := by
    intro j _
    have hodd : Odd (p ^ j) := hpodd.pow
    have hm2 : (p ^ j) % 2 ≠ 0 := by
      rw [Nat.odd_iff] at hodd
      omega
    have hm4 : (p ^ j) % 4 = 1 := pow_mod_four_eq_one_of h
    rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hm2, ite_eq_left hm4]
  rw [Finset.sum_congr rfl hall]
  simp

/-- Powers of 3 alternate between 1 and 3 mod 4. -/
private theorem pow_three_mod_four (j : ℕ) :
    (3 ^ j) % 4 = if Even j then 1 else 3 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [ite_eq_left (even_two_mul m), pow_mul, Nat.pow_mod]
    norm_num
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)), pow_succ, pow_mul,
      Nat.mul_mod, Nat.pow_mod]
    norm_num

/-- The alternating partial sums `Σ_{j ≤ f} (-1)^j`. -/
private theorem sum_neg_one_pow_range (f : ℕ) :
    ∑ j ∈ Finset.range (f + 1), (-1 : ℤ) ^ j
      = if Even f then 1 else 0 := by
  rw [neg_one_geom_sum]
  by_cases hf : Even f <;> simp [hf, Nat.even_add_one]

/-- **The divisor sum of $\chi_4$ at powers of a prime $q \equiv 3 \pmod 4$.** Let $\chi_4$ be
the nonprincipal Dirichlet character modulo 4. If $q$ is a prime with $q \equiv 3 \pmod 4$ and
$f$ is a natural number, then $\sum_{d \mid q^f} \chi_4(d)$ equals $1$ when $f$ is even and $0$
when $f$ is odd. -/
theorem divChiSum_prime_pow_inert {q f : ℕ} (hp : q.Prime)
    (h : q % 4 = 3) : divChiSum (q ^ f) = if Even f then 1 else 0 := by
  have hqodd : Odd q := hp.odd_of_ne_two (by omega)
  rw [divChiSum, Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hall : ∀ j ∈ Finset.range (f + 1), ZMod.χ₄ (↑(q ^ j)) = (-1 : ℤ) ^ j := by
    intro j _
    have hodd : Odd (q ^ j) := hqodd.pow
    have hm2 : (q ^ j) % 2 ≠ 0 := by
      rw [Nat.odd_iff] at hodd
      omega
    have hm4 : (q ^ j) % 4 = (3 ^ j) % 4 := by
      rw [Nat.pow_mod, Nat.pow_mod, h]
    rw [pow_three_mod_four] at hm4
    by_cases hj : Even j
    · rw [ite_eq_left hj] at hm4
      rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hm2, ite_eq_left hm4, hj.neg_one_pow]
    · rw [ite_eq_right hj] at hm4
      have hodd' : Odd j := by
        rcases Nat.even_or_odd j with h | h
        · exact absurd h hj
        · exact h
      rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hm2,
        ite_eq_right (by omega : (q ^ j) % 4 ≠ 1)]
      rw [hodd'.neg_one_pow]
  rw [Finset.sum_congr rfl hall]
  exact sum_neg_one_pow_range f

/-- The representation count: Gaussian integers of norm `n`. -/
private noncomputable def repCount (n : ℕ) : ℕ :=
  Fintype.card {α : GaussianInt // (Zsqrtd.norm α).natAbs = n}

/-- The unit in the factorization `2 = -i * (1 + i)^2`. -/
private def ramUnit : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by decide⟩

/-- On prime powers, Gaussian integers of norm `p ^ e` number four times the divisor sum. -/
private theorem repCount_prime_pow {p e : ℕ} (hpprime : p.Prime) :
    (repCount (p ^ e) : ℤ) = 4 * divChiSum (p ^ e) := by
  have hfact : Fact p.Prime := ⟨hpprime⟩
  have h4 : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hp2 : p = 2 := by
      rcases hpprime.eq_two_or_odd with h | h
      · exact h
      · exfalso
        omega
    rw [hp2, repCount, Zsqrtd.card_norm_two_pow (by norm_num) unitVal unitValInv
      unitVal_mul_unitValInv unitVal_inj unitVal_complete gaussianInt_prime_one_add_I
      (by decide) ramUnit.isUnit gaussianInt_two_eq, divChiSum_prime_pow_two]
    norm_num
  · obtain ⟨π, hnorm, hprime⟩ := gaussianInt_split_prime h4
    rw [repCount, gaussianInt_card_repr_prime_pow h4 hnorm hprime,
      divChiSum_prime_pow_split hpprime h4]
    push_cast
    ring
  · have hp2 : p = 2 := by
      rcases hpprime.eq_two_or_odd with h | h
      · exact h
      · exfalso
        omega
    rw [hp2, repCount, Zsqrtd.card_norm_two_pow (by norm_num) unitVal unitValInv
      unitVal_mul_unitValInv unitVal_inj unitVal_complete gaussianInt_prime_one_add_I
      (by decide) ramUnit.isUnit gaussianInt_two_eq, divChiSum_prime_pow_two]
    norm_num
  · rw [repCount, Zsqrtd.card_norm_inert_pow (by norm_num) unitVal unitValInv
      unitVal_mul_unitValInv unitVal_inj unitVal_complete
      ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h4),
      divChiSum_prime_pow_inert hpprime h4]
    by_cases he : Even e
    · rw [ite_eq_left he, ite_eq_left he]
      norm_num
    · rw [ite_eq_right he, ite_eq_right he]
      norm_num

/-- The Jacobi two-square count formula: representations of `n ≠ 0` as a
sum of two squares number four times the divisor sum of `χ`. -/
private theorem jacobi_two_square_count {n : ℕ} (hn : n ≠ 0) :
    (repCount n : ℤ) = 4 * divChiSum n := by
  have h := Zsqrtd.card_norm_eq_mul_of_prime_pow (by norm_num : (-1 : ℤ) < 0) unitVal
    unitValInv unitVal_mul_unitValInv unitVal_inj unitVal_complete divChiSum_one
    divChiSum_mul_of_coprime (fun hp _ => by exact_mod_cast repCount_prime_pow hp) hn
  exact_mod_cast h

/-- **Sums of two squares as Gaussian norms.** For a natural number $j$, the map
$(a, b) \mapsto a + bi$ is a bijection from the set of integer pairs $(a, b)$ with
$a^2 + b^2 = j$ to the set of Gaussian integers $z$ with norm $N(z) = j$; its inverse sends $z$
to the pair of its real and imaginary parts. -/
def pairEquivGaussianNormFiber (j : ℕ) :
    {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (j : ℤ)} ≃
      {z : GaussianInt // (Zsqrtd.norm z).natAbs = j} where
  toFun p := ⟨⟨p.1.1, p.1.2⟩, by
    have hnorm : Zsqrtd.norm (⟨p.1.1, p.1.2⟩ : GaussianInt) =
        p.1.1 ^ 2 + p.1.2 ^ 2 := by
      rw [Zsqrtd.norm_def]
      dsimp only
      ring
    rw [hnorm, p.2, Int.natAbs_natCast]⟩
  invFun z := ⟨(z.1.re, z.1.im), by
    have hnonneg : 0 ≤ Zsqrtd.norm z.1 := GaussianInt.norm_nonneg z.1
    have hnorm : Zsqrtd.norm z.1 = (j : ℤ) := by
      rw [← Int.natAbs_of_nonneg hnonneg, z.2]
    rw [Zsqrtd.norm_def] at hnorm
    simpa [pow_two] using hnorm⟩
  left_inv p := Subtype.ext rfl
  right_inv z := Subtype.ext rfl

noncomputable instance pairSquareFintype (j : ℕ) :
    Fintype {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (j : ℤ)} :=
  Fintype.ofEquiv _ (pairEquivGaussianNormFiber j).symm

/-- **Two-square representation numbers count integer pairs.** For every natural number $j$,
the representation number $r_2(j)$ equals the number of pairs $(a, b)$ of integers with
$a^2 + b^2 = j$. -/
theorem representationNumber_two_eq (j : ℕ) :
    SumSquares.representationNumber 2 j =
      Fintype.card {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (j : ℤ)} := by
  have e : {x : Fin 2 → ℤ // x ∈ SumSquares.solutions 2 j} ≃
      {p : ℤ × ℤ // p.1 ^ 2 + p.2 ^ 2 = (j : ℤ)} :=
    { toFun := fun x => ⟨(x.1 0, x.1 1), by
        simpa only [SumSquares.mem_solutions, dotProduct, Fin.sum_univ_two,
          pow_two] using x.2⟩,
      invFun := fun p => ⟨![p.1.1, p.1.2], by
        simpa only [SumSquares.mem_solutions, dotProduct, Fin.sum_univ_two,
          pow_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons] using p.2⟩,
      left_inv := fun x => by
        apply Subtype.ext
        funext i
        fin_cases i <;> rfl,
      right_inv := fun p => Subtype.ext rfl }
  unfold SumSquares.representationNumber
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card]

/-- **Jacobi's two-square theorem.** Let $\chi_4$ be the nonprincipal Dirichlet character modulo
$4$, so $\chi_4(d)$ is $0$ for even $d$, $1$ for $d \equiv 1 \pmod 4$ and $-1$ for
$d \equiv 3 \pmod 4$. For every natural number $j \ge 1$, the representation number $r_2(j)$,
the number of integer pairs $(x_1, x_2)$ with $x_1^2 + x_2^2 = j$ counted with order and signs,
satisfies $r_2(j) = 4 \sum_{d \mid j} \chi_4(d)$, where $d$ runs over the positive divisors
of $j$. -/
theorem representationNumber_two_jacobi_count (j : ℕ) (hj : 1 ≤ j) :
    (SumSquares.representationNumber 2 j : ℤ) =
      4 * ∑ d ∈ j.divisors, ZMod.χ₄ d := by
  rw [representationNumber_two_eq,
    Fintype.card_congr (pairEquivGaussianNormFiber j)]
  simpa [repCount, divChiSum] using jacobi_two_square_count (n := j) (by omega)

end

end SumSquares

end

-- Divisor-growth estimate from Waring.DivisorBound, ported to the pinned Mathlib.
open scoped BigOperators

namespace Waring.DivisorBound

/-- An elementary uniform bound for the polynomial factor in one prime's
multiplicity. The constant is finite and independent of the multiplicity. -/
theorem multiplicity_le_geometric (b : ℝ) (hb : 1 < b) (v : ℕ) :
    (v : ℝ) + 1 ≤ (b / (b - 1)) * b ^ v := by
  have hd : 0 < b-1 := by linarith
  have hc : 1 ≤ b/(b-1) := (one_le_div hd).mpr (by linarith)
  have hcpos : 0 < b/(b-1) := lt_of_lt_of_le zero_lt_one hc
  induction v with
  | zero => simpa using hc
  | succ v ih =>
    have hp : 1 ≤ b^v := one_le_pow₀ hb.le
    have hinc : 1 ≤ (b/(b-1))*b^v*(b-1) := by
      calc
        (1 : ℝ) ≤ b := hb.le
        _ ≤ b*b^v := le_mul_of_one_le_right (by linarith) hp
        _ = (b/(b-1))*b^v*(b-1) := by field_simp
    simp only [Nat.cast_succ, pow_succ]
    nlinarith

/-- Beyond a finite threshold, every prime base to the given positive power
is at least two. The lemma does not need primality. -/
theorem exists_large_base_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → (2 : ℝ) ≤ (p : ℝ)^ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  refine ⟨M, ?_⟩
  intro p hp
  calc
    (2 : ℝ) = ((2 : ℝ)^ε⁻¹)^ε := (Real.rpow_inv_rpow (by norm_num) hε.ne').symm
    _ ≤ (p : ℝ)^ε := Real.rpow_le_rpow (by positivity)
      (hM.le.trans (by exact_mod_cast hp)) hε.le

/-- The exact factorization product commutes with real exponentiation. -/
theorem prime_factorization_rpow (n : ℕ) (hn : n ≠ 0) (ε : ℝ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ)^ε)^(n.factorization p)) = (n : ℝ)^ε := by
  have hfactor : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := by
    simpa only [Nat.prod_factorization_eq_prod_primeFactors] using
      Nat.prod_factorization_pow_eq_self hn
  calc
    _ = ∏ p ∈ n.primeFactors, (((p^(n.factorization p) : ℕ) : ℝ)^ε) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
        ← Real.rpow_mul_natCast (by positivity)]
      congr 1
      ring
    _ = (∏ p ∈ n.primeFactors, ((p^(n.factorization p) : ℕ) : ℝ))^ε :=
by
      generalize n.primeFactors = t
      induction t using Finset.induction_on with
      | empty => simp
      | insert p t hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp, ih, Real.mul_rpow (by positivity) (by positivity)]
    _ = (n : ℝ)^ε := by rw [← Nat.cast_prod, hfactor]

/-- The classical divisor bound, with a positive real constant depending only
on epsilon and valid for every positive natural integer. -/
theorem divisor_count_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C*(n : ℝ)^ε := by
  let b : ℝ := (2 : ℝ)^ε
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := b/(b-1)
  have hc1 : 1 ≤ c := (one_le_div (by dsimp [b]; linarith : (0 : ℝ) < b-1)).mpr (by linarith)
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  obtain ⟨M, hM⟩ := exists_large_base_threshold hε
  refine ⟨c^M, by positivity, ?_⟩
  intro n hn
  have hlocal : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℕ) : ℝ)+1 ≤
        (if p < M then c else 1) * ((p : ℝ)^ε)^(n.factorization p) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hbp : b ≤ (p : ℝ)^ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    by_cases hsmall : p < M
    · rw [if_pos hsmall]
      exact (multiplicity_le_geometric b hb _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbp _) hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hv : ((n.factorization p : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(n.factorization p) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n.factorization p))
      exact hv.trans (pow_le_pow_left₀ (by norm_num) (hM p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < M then c else 1) ≤ c^M := by
    rw [← Finset.prod_filter (fun p => p < M) (fun _ => c), Finset.prod_const]
    apply pow_le_pow_right₀ hc1
    have hsubset : n.primeFactors.filter (fun p => p < M) ⊆ Finset.range M := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsubset
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < M then c else 1) * ((p : ℝ)^ε)^(n.factorization p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      simpa only [Nat.cast_add, Nat.cast_one] using hlocal p hp
    _ = (∏ p ∈ n.primeFactors, if p < M then c else 1) * (n : ℝ)^ε := by
      rw [Finset.prod_mul_distrib, prime_factorization_rpow n hn.ne']
    _ ≤ c^M*(n : ℝ)^ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

end Waring.DivisorBound

namespace SharpBounds
open Finset

private def shell (n : ℕ) := ((Icc (-(n:ℤ)) n).product (Icc (-(n:ℤ)) n)).filter
  (fun p => p.1^2+p.2^2 = (n:ℤ))

private theorem shell_count (n : ℕ) (hn : 1 ≤ n) :
    ((shell n).card : ℤ) = 4 * ∑ d ∈ n.divisors, ZMod.χ₄ d := by
  have mem (p : ℤ × ℤ) : p ∈ shell n ↔ p.1^2+p.2^2 = (n:ℤ) := by
    simp only [shell, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
    intro h
    have bound (a b : ℤ) (e : a^2+b^2 = (n:ℤ)) : -(n:ℤ) ≤ a ∧ a ≤ n := by
      have hab : 0 ≤ b^2 := sq_nonneg _
      have hi : a ≤ a^2 := by nlinarith only [show 0 ≤ a*(a-1) by by_cases ha : 1 ≤ a <;> first | exact mul_nonneg (by omega) (by omega) | exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]
      have hj : -a ≤ (-a)^2 := by nlinarith only [show 0 ≤ (-a)*(-a-1) by by_cases ha : 1 ≤ -a <;> first | exact mul_nonneg (by omega) (by omega) | exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]
      constructor <;> nlinarith
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (bound _ _ h), Finset.mem_Icc.mpr (bound p.2 p.1 (by linarith))⟩
  let e : ↥(shell n) ≃ {p : ℤ × ℤ // p.1^2+p.2^2 = (n:ℤ)} :=
    ⟨fun p => ⟨p.val,(mem _).mp p.property⟩, fun p => ⟨p.val,(mem _).mpr p.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← SumSquares.representationNumber_two_jacobi_count n hn,
    SumSquares.representationNumber_two_eq, ← Fintype.card_congr e,Fintype.card_coe]

private theorem count_le (n : ℕ) (hn : 1 ≤ n) : ((shell n).card:ℝ) ≤ 4*n.divisors.card := by
  have b : (∑ d ∈ n.divisors, ZMod.χ₄ d) ≤ ∑ _ ∈ n.divisors, (1:ℤ) := by
    apply sum_le_sum
    intro d _
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split <;> (first | decide | split <;> decide)
  simp only [sum_const, nsmul_eq_mul, mul_one] at b
  exact_mod_cast (show ((shell n).card:ℤ) ≤ 4*n.divisors.card by rw [shell_count n hn]; omega)

theorem target_bound : B22GaussCircleMeanSquareConstBound (1/100000000) := by
  let f (n : ℕ) : ℝ := if n=0 then 0 else ((shell n).card:ℝ)^2 / (n:ℝ)^(3/2:ℝ) / (3*Real.pi^2)
  obtain ⟨A,hA,hdiv⟩ := Waring.DivisorBound.divisor_count_le_rpow (show (0:ℝ)<1/8 by norm_num)
  have hs : Summable f := by
    have major := (Real.summable_nat_rpow.mpr (by norm_num : (-5/4:ℝ) < -1)).mul_left
      ((4*A)^2/(3*Real.pi^2))
    apply Summable.of_nonneg_of_le (g := f) _ _ major
    · intro n; dsimp [f]; split <;> positivity
    intro n
    by_cases hn : n = 0
    · subst n; simp [f]
    have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hcount : ((shell n).card:ℝ) ≤ (4*A)*(n:ℝ)^(1/8:ℝ) := by
      linarith only [count_le n (Nat.pos_of_ne_zero hn), hdiv n (Nat.pos_of_ne_zero hn)]
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2
    dsimp [f]; rw [if_neg hn]
    calc
      _ ≤ ((4*A)*(n:ℝ)^(1/8:ℝ))^2 / (n:ℝ)^(3/2:ℝ) / (3*Real.pi^2) := by gcongr
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hpos.le, mul_div_assoc,
          ← Real.rpow_sub hpos]
        norm_num
        ring
  let C := ∑' n, f n
  let lo : ℚ := (⌊100000000*C⌋:ℤ)/100000000
  refine ⟨lo,lo+1/100000000,C, hs.hasSum, ?_, ?_, ?_⟩
  · dsimp [lo]; push_cast; linarith only [Int.floor_le (100000000*C)]
  · dsimp [lo]; push_cast; linarith only [Int.lt_floor_add_one (100000000*C)]
  · push_cast; linarith

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
