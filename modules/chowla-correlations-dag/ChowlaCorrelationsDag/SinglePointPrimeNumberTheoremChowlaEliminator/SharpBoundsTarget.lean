import ChowlaCorrelationsDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.WienerIkehara

/-
The short Möbius prime number theorem is adapted from teorth/mathlib4,
Mathlib pull request #45844, commit 1e52ffe2ddb54218256b8b521e27a545d192fce9.
The square-support convolution lemmas are adapted from LeanClassics/LiouvilleRH.lean,
Copyright 2026 Sky (GitHub: ChironTheCentaur), LittlewoodMod4.
Both sources are distributed under the Apache License, Version 2.0.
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
namespace ChowlaMertens
open Nat hiding log
open Complex hiding log
open Filter LSeries Real Finset Asymptotics ArithmeticFunction
open scoped Topology LSeries.notation ArithmeticFunction.Moebius

open scoped Moebius in -- access notation `μ`
/-- The L-series of the Möbius function is the reciprocal of the Riemann zeta function on
`re s > 1`. -/
lemma LSeries_moebius_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    L ↗μ s = (riemannZeta s)⁻¹ :=
  eq_inv_of_mul_eq_one_right <| LSeries_one_eq_riemannZeta hs ▸ LSeries_one_mul_Lseries_moebius hs

/-- The regularized Riemann zeta function `riemannZeta₁ s = (s - 1) * ζ s` (with value `1` at
`s = 1`) does not vanish on the closed half-plane `re s ≥ 1`. -/
lemma riemannZeta₁_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hs : 1 ≤ s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs₁
  · simp
  · grind [riemannZeta_eq_inv_sub_mul hs₁, riemannZeta_ne_zero_of_one_le_re]

namespace Mertens

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The **Mertens function** `M x = ∑ n ≤ x, μ n`, the partial sums of the Möbius function.
Following `Chebyshev.psi`/`Chebyshev.theta`, the sum is taken over `Ioc 0 ⌊x⌋₊`; see `M_eq_sum_Icc`
for the equal sum over `Icc 0 ⌊x⌋₊`. -/
noncomputable def M [Semiring R] [PartialOrder R] [FloorSemiring R] (x : R) : ℤ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, μ n

theorem M_eq_sum_Icc [Semiring R] [PartialOrder R] [FloorSemiring R] (x : R) :
    M x = ∑ n ∈ Icc 0 ⌊x⌋₊, μ n := by
  simp [M, ← add_sum_Ioc_eq_sum_Icc]

end Mertens

namespace Mertens

open scoped ArithmeticFunction.Moebius

private theorem tendsto_one_add_mobius_div :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, ((1 : ℝ) + μ n)) / x) atTop (𝓝 1) := by
  refine WienerIkehara.tendsto_sum_div (C := 2)
      (G := fun s ↦ riemannZeta₀ s + (s - 1) * (riemannZeta₁ s)⁻¹)
    ?_ ?_ ?_ ?_
  · intro n
    calc
      _ ≤ ∑ _ ∈ range n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h : μ i ≤ (1 : ℤ) := (abs_le.mp ArithmeticFunction.abs_moebius_le_one).2
        have hR : (μ i : ℝ) ≤ 1 := by exact_mod_cast h
        linarith
      _ = _ := by simp [mul_comm]
  · exact .add differentiable_riemannZeta₀.continuous.continuousOn <|
      .mul (by fun_prop) (differentiable_riemannZeta₁.continuous.continuousOn.inv₀
      fun _ hs ↦ riemannZeta₁_ne_zero_of_one_le_re hs)
  · intro s hs
    have hre : 1 < s.re := hs
    have hs1 : s ≠ 1 := by rintro rfl; simp at hre
    have hcast : (fun n : ℕ ↦ ofReal (1 + μ n)) = (1 : ℕ → ℂ) + (fun n ↦ (μ n : ℂ)) := by
      push_cast
      funext
      simp
    change riemannZeta₀ s + (s - 1) * (riemannZeta₁ s)⁻¹ =
      LSeries (fun n : ℕ ↦ ofReal (1 + μ n)) s - ((1 : ℝ) : ℂ) / (s - 1)
    have h1 : LSeriesSummable (1 : ℕ → ℂ) s :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (by simp) hre
    have hμ : LSeriesSummable (fun n : ℕ ↦ (μ n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre
    rw [hcast, LSeries_add h1 hμ, LSeries_one_eq_riemannZeta hre,
      LSeries_moebius_eq_inv_riemannZeta hre, inv_riemannZeta_eq_sub_mul_of_ne_one hs1,
      riemannZeta_eq_inv_sub_add hs1]
    simp only [ofReal_one, one_div]
    ring
  · intro n
    change (0 : ℝ) ≤ 1 + (μ n : ℝ)
    have h : (-1 : ℤ) ≤ μ n := (abs_le.mp ArithmeticFunction.abs_moebius_le_one).1
    have hR : (-1 : ℝ) ≤ (μ n : ℝ) := by exact_mod_cast h
    linarith

/-- The **Möbius form of the prime number theorem**: `M x / x → 0`.

This is not a direct corollary of the other forms of the prime number theorem in this file;
instead, it is a fresh application of the Wiener–Ikehara theorem, to the nonnegative function
`n ↦ 1 + μ n` (whose `L`-series is `ζ s + 1 / ζ s`). -/
theorem tendsto_M_div_atTop : Tendsto (fun x : ℝ ↦ M x / x) atTop (𝓝 0) := by
  have : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ + 1) / x) atTop (𝓝 1) := by
    convert ((tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero).congr' ?_
    · simp
    · filter_upwards [eventually_gt_atTop 0]; grind
  convert (tendsto_one_add_mobius_div.sub this).congr' ?_
  · simp
  · filter_upwards [eventually_gt_atTop 0]; simp [← sub_div, sum_add_distrib, M_eq_sum_Icc]

/-- The **Möbius form of the prime number theorem**, asymptotic form: `M x = o(x)`. -/
theorem isLittleO_M_id : (fun x : ℝ ↦ (M x : ℝ)) =o[atTop] id :=
  (isLittleO_id_iff_tendsto (by simp [M])).mpr tendsto_M_div_atTop

end Mertens

theorem mertens_isLittleO :
    (fun N : ℕ => ∑ n ∈ Icc 1 N, (μ n : ℝ)) =o[atTop] fun N => (N : ℝ) := by
  have h := Mertens.isLittleO_M_id.comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  refine h.congr_left ?_
  intro N
  have hI : Ioc 0 N = Icc 1 N := by ext n; simp only [mem_Ioc, mem_Icc]; omega
  simp [Mertens.M, hI]

end ChowlaMertens
end

section
namespace ChowlaLiouville
open Filter Asymptotics Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

def q : ArithmeticFunction ℤ := liouville * (ζ : ArithmeticFunction ℤ)

lemma liouville_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : liouville (p ^ i) = (-1) ^ i := by
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

lemma sum_neg_one_pow (k : ℕ) : ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h' : ¬Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      rw [ite_eq_left h, ite_eq_right h', pow_succ, h.neg_one_pow]; norm_num
    · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 h
      rw [ite_eq_right (Nat.not_even_iff_odd.2 h), ite_eq_left h', pow_succ, h.neg_one_pow]; norm_num

lemma q_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : q (p ^ k) = if Even k then 1 else 0 := by
  rw [q, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [liouville_prime_pow hp]
  exact sum_neg_one_pow k

lemma liouville_eq : liouville = q * μ := by
  rw [q, mul_assoc, coe_zeta_mul_moebius, mul_one]

lemma square_support {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (h1 : ∀ p k : ℕ, p.Prime → |f (p ^ k)| ≤ 1)
    (h2 : ∀ p k : ℕ, p.Prime → f (p ^ k) ≠ 0 → Even k) (n : ℕ) :
    |f n| ≤ 1 ∧ (f n ≠ 0 → ∃ e, n = e ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [IsMultiplicative.multiplicative_factorization f hf hn]
  refine ⟨?_, fun hne => ?_⟩
  · rw [Finsupp.prod, abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _)
      fun p hp => h1 p _ (Nat.prime_of_mem_primeFactors (by simpa using hp))
  · rw [Finsupp.prod, prod_ne_zero_iff] at hne
    have hev : ∀ p ∈ n.factorization.support, 2 ∣ n.factorization p := fun p hp =>
      even_iff_two_dvd.1 (h2 p _ (Nat.prime_of_mem_primeFactors (by simpa using hp)) (hne p hp))
    refine ⟨n.factorization.prod fun p k => p ^ (k / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Finsupp.prod, ← prod_pow]
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hev p hp)]

lemma q_support (n : ℕ) : |q n| ≤ 1 ∧ (q n ≠ 0 → ∃ e, n = e ^ 2) :=
  square_support (f := q) (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast)
    (fun p k hp => by rw [q_prime_pow hp]; split_ifs <;> simp)
    (fun p k hp h => by rw [q_prime_pow hp] at h; split_ifs at h with hk; exacts [hk, absurd rfl h]) n

lemma summable_square_support {f : ArithmeticFunction ℤ}
    (hQ : ∀ n, |f n| ≤ 1 ∧ (f n ≠ 0 → ∃ e, n = e ^ 2)) {θ : ℝ} (hθ : 1 / 2 < θ) :
    Summable (fun n : ℕ => |(f n : ℝ)| * (n : ℝ) ^ (-θ)) := by
  have hinj : Function.Injective (fun e : ℕ => e ^ 2) := Nat.pow_left_injective two_ne_zero
  have hzero : ∀ x ∉ Set.range (fun e : ℕ => e ^ 2),
      (fun n : ℕ => |(f n : ℝ)| * (n : ℝ) ^ (-θ)) x = 0 := by
    intro x hx
    by_contra hne
    have hfx : f x ≠ 0 := by intro h; apply hne; simp [h]
    obtain ⟨e, rfl⟩ := (hQ x).2 hfx
    exact hx ⟨e, rfl⟩
  rw [← hinj.summable_iff hzero]
  refine Summable.of_nonneg_of_le
    (fun e => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun e => ?_)
    (Real.summable_nat_rpow.2 (show -(2 * θ) < -1 by linarith))
  show |(f (e ^ 2) : ℝ)| * (((e ^ 2 : ℕ) : ℝ)) ^ (-θ) ≤ (e : ℝ) ^ (-(2 * θ))
  have h1 : |(f (e ^ 2) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]; exact_mod_cast (hQ _).1
  have h2 : (((e ^ 2 : ℕ) : ℝ)) ^ (-θ) = (e : ℝ) ^ (-(2 * θ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  rw [h2]
  calc |(f (e ^ 2) : ℝ)| * (e : ℝ) ^ (-(2 * θ)) ≤ 1 * (e : ℝ) ^ (-(2 * θ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

end
end ChowlaLiouville
end

open Finset Filter Asymptotics ArithmeticFunction
open scoped Classical BigOperators ArithmeticFunction.Moebius

namespace ChowlaCorrelationsDag.SinglePointPrimeNumberTheoremChowlaEliminator

open ChowlaLiouville (q q_support summable_square_support liouville_eq)

private noncomputable def mertens (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, (μ n : ℝ)
private noncomputable def liouvillePrefix (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, (liouville n : ℝ)

private theorem unit_abs (n : ℕ) (hn : 0 < n) : |(liouville n : ℝ)| = 1 := by
  rw [liouville_apply hn.ne', Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]

private theorem prefix_trivial (N : ℕ) : |liouvillePrefix N| ≤ (N : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, |(liouville n : ℝ)| := abs_sum_le_sum_abs _ _
    _ = _ := by
      have he : ∀ n ∈ Ioc 0 N, |(liouville n : ℝ)| = 1 :=
        fun n hn => unit_abs n (mem_Ioc.mp hn).1
      rw [Finset.sum_congr rfl he]
      simp

private theorem prefix_mertens (N : ℕ) : liouvillePrefix N = ∑ d ∈ Ioc 0 N, (q d : ℝ) * mertens (N / d) := by
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_Ioc_mul_eq_sum_sum q μ N)
  push_cast at h
  simpa only [liouvillePrefix, mertens, ← liouville_eq] using h

private theorem abs_q_le (d : ℕ) : |(q d : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast (q_support d).1

private theorem square_weight_sum (N : ℕ) : (∑ d ∈ Ioc 0 N, |(q d : ℝ)|) ≤ N.sqrt := by
  let T := (Ioc 0 N).filter (fun d => q d ≠ 0)
  have hT : T.card ≤ N.sqrt := by
    have H : T.card ≤ (Ioc 0 N.sqrt).card := by
      apply Finset.card_le_card_of_injOn Nat.sqrt
      · intro d hd
        have h := mem_Ioc.mp (mem_filter.mp hd).1
        exact mem_Ioc.mpr ⟨Nat.sqrt_pos.2 h.1, Nat.sqrt_le_sqrt h.2⟩
      · intro a ha b hb he
        obtain ⟨i, rfl⟩ := (q_support a).2 (mem_filter.mp ha).2
        obtain ⟨j, rfl⟩ := (q_support b).2 (mem_filter.mp hb).2
        simpa only [Nat.sqrt_eq'] using congrArg (fun a : ℕ => a ^ 2) he
    simpa using H
  calc
    _ = ∑ d ∈ T, |(q d : ℝ)| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hNot
      have hZero : q d = 0 := by_contra fun hne => hNot (mem_filter.mpr ⟨hd, hne⟩)
      simp [hZero]
    _ ≤ ∑ _d ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun d _ => abs_q_le d)
    _ ≤ N.sqrt := by simpa using (show (T.card : ℝ) ≤ N.sqrt by exact_mod_cast hT)

private theorem prefix_small (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ N ≥ H, |liouvillePrefix N| ≤ ε * (N : ℝ) := by
  let w (d : ℕ) : ℝ := |(q d : ℝ)| * (d : ℝ)⁻¹
  have hW : Summable w := by
    simpa only [w, Real.rpow_neg_one] using
      (summable_square_support q_support (θ := 1) (by norm_num))
  have hnn (d : ℕ) : 0 ≤ w d := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  let A := ∑' d, w d
  have hA : 0 ≤ A := tsum_nonneg hnn
  let c := ε / (2 * (A + 1))
  have hc : 0 < c := div_pos hε (by linarith)
  have hbound := ChowlaMertens.mertens_isLittleO.def hc
  obtain ⟨B, hB⟩ := eventually_atTop.mp hbound
  have hforall (n : ℕ) : |mertens n| ≤ c * (n : ℝ) + B := by
    by_cases hn : B ≤ n
    · have ht := hB n hn
      have hI : Icc 1 n = Ioc 0 n := by ext k; simp only [mem_Icc, mem_Ioc]; omega
      rw [hI, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)] at ht
      exact ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    · have hnB : (n : ℝ) ≤ B := by exact_mod_cast (le_of_not_ge hn)
      have htriv : |mertens n| ≤ (n : ℝ) := by
        calc
          _ ≤ ∑ j ∈ Ioc 0 n, |(μ j : ℝ)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Ioc 0 n, (1 : ℝ) :=
            Finset.sum_le_sum (fun _ _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one : |μ _| ≤ 1))
          _ = _ := by simp
      exact htriv.trans (hnB.trans (le_add_of_nonneg_left (by positivity)))
  let K := ⌈2 * (B : ℝ) / ε⌉₊
  refine ⟨K ^ 2, fun N hN => ?_⟩
  have hK : K ≤ N.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hN)
  have hK' : (K : ℝ) ≤ N.sqrt := by exact_mod_cast hK
  have hlarge : (B : ℝ) ≤ (ε / 2) * (N.sqrt : ℝ) := by
    have hh : (2 * (B : ℝ) / ε) ≤ (K : ℝ) := Nat.le_ceil _
    have hm := (div_le_iff₀ hε).1 (hh.trans hK')
    nlinarith only [hm]
  have hsq : (N.sqrt : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hTail : (B : ℝ) * (N.sqrt : ℝ) ≤ ε / 2 * (N : ℝ) := by
    calc
      _ ≤ ((ε / 2) * (N.sqrt : ℝ)) * (N.sqrt : ℝ) :=
        mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg _)
      _ = ε / 2 * (N.sqrt : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hFirst : c * A ≤ ε / 2 := by
    have he : c * (A + 1) = ε / 2 := by dsimp [c]; field_simp
    linarith
  rw [prefix_mertens]
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (c * (N : ℝ) * w d + (B : ℝ) * |(q d : ℝ)|) := by
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      rw [abs_mul]
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have he := mul_le_mul_of_nonneg_left (hforall (N / d)) (abs_nonneg (q d : ℝ))
      have hcast : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
      refine he.trans ?_
      dsimp [w]
      calc
        _ ≤ |(q d : ℝ)| * (c * ((N : ℝ) / d) + B) :=
          mul_le_mul_of_nonneg_left
            (add_le_add_left (mul_le_mul_of_nonneg_left hcast hc.le) _) (abs_nonneg _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    _ ≤ c * (N : ℝ) * A + (B : ℝ) * N.sqrt := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hW.sum_le_tsum _ (fun i _ => hnn i)) (by positivity))
        (mul_le_mul_of_nonneg_left (square_weight_sum N) (Nat.cast_nonneg _))
    _ ≤ ε * (N : ℝ) := by
      have hF := mul_le_mul_of_nonneg_right hFirst (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      nlinarith only [hF, hTail]

private theorem prefix_shift (s N : ℕ) :
    (∑ n ∈ Icc 1 N, (liouville (n + s) : ℝ)) = liouvillePrefix (N + s) - liouvillePrefix s := by
  have hI (k : ℕ) : Ioc 0 k = Ico 1 (k + 1) := by ext d; simp only [mem_Ioc, mem_Ico]; omega
  have hJ : Icc 1 N = Ico 1 (N + 1) := by ext d; simp only [mem_Icc, mem_Ico]; omega
  rw [hJ]
  rw [Finset.sum_Ico_add' (fun d => (liouville d : ℝ)) 1 (N + 1) s]
  unfold liouvillePrefix
  simp only [hI]
  have hh := Finset.sum_Ico_consecutive (fun j => (liouville j : ℝ))
    (show 1 ≤ s + 1 by omega) (show s + 1 ≤ N + s + 1 by omega)
  rw [show 1 + s = s + 1 by omega, show N + 1 + s = N + s + 1 by omega]
  linarith only [hh]

theorem k1_pnt_chowla_ok : Specs.SinglePointPrimeNumberTheoremChowlaEliminatorSpec := by
  intro h ε hε
  let s := h 0
  obtain ⟨H, hh⟩ := prefix_small (ε / 4) (by positivity)
  let B := ⌈2 * (s : ℝ) / ε⌉₊
  refine ⟨max (max H s) B, fun N hN => ?_⟩
  have hH : H ≤ N + s := by omega
  have hNs : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
  have hB : (B : ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
  have hB' : (s : ℝ) ≤ ε / 2 * (N : ℝ) := by
    have hb := (div_le_iff₀ hε).1 ((Nat.le_ceil (2 * (s : ℝ) / ε)).trans hB)
    nlinarith only [hb]
  have hEq : (∑ n ∈ Icc 1 N, ∏ j : Fin 1, Specs.liouvilleSign (n + h j)) =
      ∑ n ∈ Icc 1 N, (liouville (n + s) : ℝ) := by
    apply sum_congr rfl
    intro n hn
    have hPos : n + s ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [Fin.prod_univ_one, liouville_apply hPos, cardFactors_eq_sum_factorization]
    simp [Specs.liouvilleSign, s]
  rw [hEq, prefix_shift]
  calc
    |liouvillePrefix (N + s) - liouvillePrefix s| ≤ |liouvillePrefix (N + s)| + |liouvillePrefix s| := abs_sub _ _
    _ ≤ ε / 4 * ((N + s : ℕ) : ℝ) + s := add_le_add (hh _ hH) (prefix_trivial _)
    _ ≤ ε * (N : ℝ) := by
      push_cast
      have hs := mul_le_mul_of_nonneg_left hNs (by positivity : 0 ≤ ε / 4)
      linarith only [hB', hs]

end ChowlaCorrelationsDag.SinglePointPrimeNumberTheoremChowlaEliminator
