import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

set_option maxHeartbeats 400000

/- Original donor license:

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

/- Donor: https://github.com/gvconly/efunctions-lean
Source modules flattened in import order. See original source and license. -/

set_option maxHeartbeats 400000


/- ClaudeLean.ThmA2 -/
section
-- Theorem A, part 2: multiset lemmas (norm identity, grouping by value, product bound).

open Polynomial

namespace ExpAlpha
open Classical

/-- `∏ (q u - p) = ∑_k q^k (-p)^(d-k) e_k(u)` -/
theorem prod_linear_eq_sum_esymm (U : Multiset ℂ) (q p : ℂ) :
    (U.map (fun u => q * u - p)).prod
      = ∑ k ∈ Finset.range (Multiset.card U + 1),
          q ^ k * (-p) ^ (Multiset.card U - k) * U.esymm k := by
  have h := Multiset.prod_X_add_C_eq_sum_esymm (U.map (fun u => q * u))
  have key : Polynomial.eval (-p)
        ((U.map (fun u => q * u)).map (fun r => (X : ℂ[X]) + C r)).prod
      = (U.map (fun u => q * u - p)).prod := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [← key, h, Polynomial.eval_finsetSum, Multiset.card_map]
  apply Finset.sum_congr rfl
  intro k _
  have e2 : (U.map (fun u => q * u)).esymm k = q ^ k * U.esymm k :=
    (Multiset.pow_smul_esymm q k U).symm
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, e2]
  ring

/-- product bound -/
theorem norm_multiset_prod_le (m : Multiset ℂ) (B : ℝ) (hB : 0 ≤ B) :
    (∀ a ∈ m, ‖a‖ ≤ B) → ‖m.prod‖ ≤ B ^ (Multiset.card m) := by
  refine Multiset.induction_on m ?_ ?_
  · intro _
    simp
  · intro a s ih h
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))) (norm_nonneg _) hB

/-- grouping a sum over a multiset by value -/
theorem sum_map_eq_sum_count {K : Type*} (M : Multiset K) (BK : Finset K)
    (hM : ∀ x ∈ M, x ∈ BK) (g : K → ℂ) :
    (M.map g).sum = ∑ β : BK, (Multiset.count (β : K) M : ℂ) * g β := by
  have hsub : M.toFinset ⊆ BK := fun x hx => hM x (Multiset.mem_toFinset.mp hx)
  rw [Finset.sum_multiset_map_count,
    Finset.sum_subset hsub (fun x _ hx => by
      rw [Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h)),
        zero_smul]),
    ← Finset.sum_coe_sort BK]
  apply Finset.sum_congr rfl
  intro β _
  rw [nsmul_eq_mul]

theorem sum_count_eq_card {K : Type*} (M : Multiset K) (BK : Finset K)
    (hM : ∀ x ∈ M, x ∈ BK) : ∑ β : BK, Multiset.count (β : K) M = Multiset.card M := by
  have hsub : M.toFinset ⊆ BK := fun x hx => hM x (Multiset.mem_toFinset.mp hx)
  rw [Finset.sum_coe_sort BK (fun β => Multiset.count β M), ← Multiset.toFinset_sum_count_eq M]
  symm
  apply Finset.sum_subset hsub
  intro x _ hx
  exact Multiset.count_eq_zero_of_notMem (fun h => hx (Multiset.mem_toFinset.mpr h))

/-- for a rational `r` whose denominator divides `N`, `N r` is an integer -/
theorem exists_int_eq_mul_rat (r : ℚ) (N : ℕ) (h : r.den ∣ N) : ∃ m : ℤ, (m : ℚ) = (N : ℚ) * r := by
  obtain ⟨c, hc⟩ := h
  refine ⟨r.num * (c : ℤ), ?_⟩
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hc]
  push_cast
  rw [hr]
  field_simp
  first
  | done
  | (rw [Rat.num_div_den]; ring)
  | ring

/-- the measure for `n ≥ 1` in the trivial case `n = 1` -/
theorem measure_one (θ : Fin 1 → ℂ) (hθ0 : θ 0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin 1 → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-(((1 : ℕ) : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  refine ⟨‖θ 0‖, norm_pos_iff.mpr hθ0, ?_⟩
  intro x hx X hX1 _
  have hx0 : x 0 ≠ 0 := by
    intro h
    apply hx
    funext i
    rw [Fin.eq_zero i]
    exact h
  have h1 : (1 : ℝ) ≤ |((x 0 : ℤ) : ℝ)| := by
    have h : (1 : ℤ) ≤ |x 0| := Int.one_le_abs hx0
    have h' : ((1 : ℤ) : ℝ) ≤ ((|x 0| : ℤ) : ℝ) := Int.cast_le.mpr h
    rw [Int.cast_abs] at h'
    simpa using h'
  have hpow : X ^ (-(((1 : ℕ) : ℝ) - 1 + ε)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hX1
    simp
    linarith
  rw [Fin.sum_univ_one, norm_mul, Complex.norm_intCast]
  calc ‖θ 0‖ * X ^ (-(((1 : ℕ) : ℝ) - 1 + ε)) ≤ ‖θ 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 1 * ‖θ 0‖ := by ring
    _ ≤ |((x 0 : ℤ) : ℝ)| * ‖θ 0‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

end ExpAlpha
end

/- ClaudeLean.ThmA3 -/
section
-- Theorem A, part 3: linear algebra over ℚ.


open Module

namespace ExpAlpha
open Classical

/-- a maximal independent subfamily of a finite family of vectors, with the coefficients
expressing all the vectors -/
theorem exists_indep_subfamily {V : Type*} [AddCommGroup V] [Module ℚ V] {m : ℕ} (v : Fin m → V) :
    ∃ (n : ℕ) (idx : Fin n → Fin m), LinearIndependent ℚ (v ∘ idx) ∧
      n = finrank ℚ (Submodule.span ℚ (Set.range v)) ∧
      ∀ k, ∃ lam : Fin n → ℚ, v k = ∑ i, lam i • v (idx i) := by
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℚ (Set.range v)
  have hbfin : b.Finite := (Set.finite_range v).subset hbsub
  letI : Fintype b := hbfin.fintype
  have hpre : ∀ w : b, ∃ k, v k = (w : V) := fun w => hbsub w.2
  choose kk hkk using hpre
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card b) ≃ b) := ⟨(Fintype.equivFin b).symm⟩
  have hfun : (v ∘ fun i => kk (e i)) = (Subtype.val : b → V) ∘ e := by
    funext i
    exact hkk (e i)
  refine ⟨Fintype.card b, fun i => kk (e i), ?_, ?_, ?_⟩
  · rw [hfun]
    exact hbli.comp e e.injective
  · rw [← hbspan]
    have h := finrank_span_eq_card hbli
    rw [Subtype.range_coe] at h
    exact h.symm
  · intro k
    have hr : Set.range ((Subtype.val : b → V) ∘ e) = b := by
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    have hk : v k ∈ Submodule.span ℚ (Set.range ((Subtype.val : b → V) ∘ e)) := by
      rw [hr, hbspan]
      exact Submodule.subset_span (Set.mem_range_self k)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hk
    refine ⟨c, ?_⟩
    rw [← hc]
    apply Finset.sum_congr rfl
    intro i _
    show c i • ((e i : b) : V) = c i • v (kk (e i))
    rw [hkk]

/-- rational vectors independent over ℚ are independent over a number field -/
theorem indep_over_field {K : Type*} [Field K] [NumberField K] {𝔅 : Type*} [Fintype 𝔅] {n : ℕ}
    (w : Fin n → 𝔅 → ℚ) (hw : LinearIndependent ℚ w) (t : Fin n → K)
    (ht : ∀ β, ∑ i, t i * ((w i β : ℚ) : K) = 0) : t = 0 := by
  rw [Fintype.linearIndependent_iff] at hw
  have key : ∀ (ψ : K →ₗ[ℚ] ℚ), ∀ i, ψ (t i) = 0 := by
    intro ψ
    apply hw (fun i => ψ (t i))
    funext β
    have h1 := congrArg ψ (ht β)
    rw [map_sum, map_zero] at h1
    rw [Finset.sum_apply]
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro i _
    have e : t i * ((w i β : ℚ) : K) = (w i β) • t i := by rw [Rat.smul_def, mul_comm]
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  funext i
  have hrepr : (Module.finBasis ℚ K).repr (t i) = 0 := by
    apply Finsupp.ext
    intro l
    exact key ((Finsupp.lapply l : (Fin (finrank ℚ K) →₀ ℚ) →ₗ[ℚ] ℚ).comp
      (Module.finBasis ℚ K).repr.toLinearMap) i
  exact (LinearEquiv.map_eq_zero_iff _).mp hrepr

/-- a common denominator for a finite array of rationals -/
theorem exists_common_den {m n : ℕ} (lam : Fin m → Fin n → ℚ) :
    ∃ L : ℕ, 0 < L ∧ ∀ k i, ∃ z : ℤ, (z : ℚ) = (L : ℚ) * lam k i := by
  refine ⟨∏ k, ∏ i, (lam k i).den, ?_, ?_⟩
  · exact Finset.prod_pos (fun k _ => Finset.prod_pos (fun i _ => (lam k i).den_pos))
  · intro k i
    apply exists_int_eq_mul_rat
    exact (Finset.dvd_prod_of_mem (fun i => (lam k i).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun k => ∏ i, (lam k i).den) (Finset.mem_univ k))

end ExpAlpha
end

/- ClaudeLean.ThmA1 -/
section
-- Theorem A, part 1: conjugates, embeddings, and E_k(1) as a sum of exponentials.

open Polynomial

namespace ExpAlpha

noncomputable instance instNumberFieldSplittingField (p : ℚ[X]) : NumberField p.SplittingField :=
  ⟨⟩

theorem aeval_ringHom {K : Type*} [Field K] [Algebra ℚ K] (τ : K →+* ℂ) (p : ℚ[X]) (x : K) :
    aeval (τ x) p = τ (aeval x p) := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_rat _ _

/-- an embedding `τ : K → ℂ` maps the roots in `K` of an irreducible `p` that splits in `K`
bijectively onto the complex roots -/
theorem aroots_map_embedding {K : Type*} [Field K] [Algebra ℚ K] (τ : K →+* ℂ) (p : ℚ[X])
    (hp : Irreducible p) (hs : (p.map (algebraMap ℚ K)).Splits) :
    (p.aroots K).map τ = p.aroots ℂ := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hsep : p.Separable := hp.separable
  have hndK : (p.aroots K).Nodup := (nodup_aroots_iff_of_splits hp0 hs).mpr hsep
  have hsC : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hndC : (p.aroots ℂ).Nodup := (nodup_aroots_iff_of_splits hp0 hsC).mpr hsep
  have hcK : (p.aroots K).card = p.natDegree := by
    rw [aroots_def, splits_iff_card_roots.mp hs, natDegree_map]
  have hcC : (p.aroots ℂ).card = p.natDegree := by
    rw [aroots_def, splits_iff_card_roots.mp hsC, natDegree_map]
  have hnd : ((p.aroots K).map τ).Nodup := hndK.map τ.injective
  have hsub : (p.aroots K).map τ ⊆ p.aroots ℂ := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [mem_aroots] at hx ⊢
    exact ⟨hp0, by rw [aeval_ringHom, hx.2, map_zero]⟩
  exact Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).mpr hsub)
    (by rw [Multiset.card_map, hcK, hcC])

/-- `e_k(exp(τ a) : a ∈ s) = ∑_{t ⊂ s, |t| = k} exp(τ(∑ t))` -/
theorem esymm_exp_map {K : Type*} [Field K] (τ : K →+* ℂ) (s : Multiset K) (k : ℕ) :
    ((s.map τ).map Complex.exp).esymm k
      = ((s.powersetCard k).map (fun t => Complex.exp (τ t.sum))).sum := by
  rw [Multiset.map_map, Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro t _
  simp only [Function.comp_apply]
  rw [map_multiset_sum, Complex.exp_multiset_sum, Multiset.map_map]
  rfl

/-- for every embedding, `E_k(1)` (defined from the complex conjugates) is the same sum -/
theorem esymm_conj_eq {K : Type*} [Field K] [Algebra ℚ K] (τ : K →+* ℂ) (p : ℚ[X])
    (hp : Irreducible p) (hs : (p.map (algebraMap ℚ K)).Splits) (k : ℕ) :
    ((p.aroots ℂ).map Complex.exp).esymm k
      = (((p.aroots K).powersetCard k).map (fun t => Complex.exp (τ t.sum))).sum := by
  rw [← aroots_map_embedding τ p hp hs, esymm_exp_map]

end ExpAlpha
end

/- ClaudeLean.ThmA4 -/
section
-- Theorem A, part 4: subset sums of the conjugates in the splitting field.



open Polynomial NumberField

namespace ExpAlpha
open Classical

variable (p : ℚ[X])

/-- the conjugates, in the splitting field -/
noncomputable def rootsK : Multiset p.SplittingField := p.aroots p.SplittingField

/-- all subset sums of the conjugates -/
noncomputable def BK : Finset p.SplittingField :=
  ((rootsK p).powerset.map Multiset.sum).toFinset

/-- the sums of the `k`-element subsets, with multiplicity -/
noncomputable def Mk (k : ℕ) : Multiset p.SplittingField :=
  ((rootsK p).powersetCard k).map Multiset.sum

theorem Mk_sub (k : ℕ) : ∀ x ∈ Mk p k, x ∈ BK p := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  have ht' := (Multiset.mem_powersetCard.mp ht).1
  exact Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨t, Multiset.mem_powerset.mpr ht', rfl⟩)

theorem card_Mk (k : ℕ) : Multiset.card (Mk p k) = (Multiset.card (rootsK p)).choose k := by
  unfold Mk
  rw [Multiset.card_map, Multiset.card_powersetCard]

/-- a common denominator `D` for all subset sums -/
theorem exists_denominator :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ β ∈ BK p, IsIntegral ℤ ((D : p.SplittingField) * β) := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (rootsK p).toFinset
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy0, ?_⟩
  have hroot : ∀ r ∈ rootsK p, IsIntegral ℤ ((y.natAbs : p.SplittingField) * r) := by
    intro r hr
    have h := hy r (Multiset.mem_toFinset.mpr hr)
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with h1 | h1
    · have e : ((y : ℤ) : p.SplittingField) = ((y.natAbs : ℕ) : p.SplittingField) := by
        have h2 : ((y : ℤ) : p.SplittingField) = (((y.natAbs : ℕ) : ℤ) : p.SplittingField) :=
          congrArg (fun z : ℤ => (z : p.SplittingField)) h1
        rw [h2, Int.cast_natCast]
      rw [← e]
      exact h
    · have e : ((y : ℤ) : p.SplittingField) = -((y.natAbs : ℕ) : p.SplittingField) := by
        have h2 : ((y : ℤ) : p.SplittingField) = ((-((y.natAbs : ℕ) : ℤ) : ℤ) : p.SplittingField) :=
          congrArg (fun z : ℤ => (z : p.SplittingField)) h1
        rw [h2, Int.cast_neg, Int.cast_natCast]
      have e2 : ((y.natAbs : ℕ) : p.SplittingField) * r = -(((y : ℤ) : p.SplittingField) * r) := by
        rw [e]
        ring
      rw [e2]
      exact h.neg
  intro β hβ
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hβ)
  have ht' := Multiset.mem_powerset.mp ht
  have e : ((y.natAbs : ℕ) : p.SplittingField) * Multiset.sum t
      = (t.map (fun r => ((y.natAbs : ℕ) : p.SplittingField) * r)).sum := by
    rw [Multiset.sum_map_mul_left, Multiset.map_id']
  rw [e]
  apply IsIntegral.multiset_sum
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact hroot r (Multiset.mem_of_le ht' hr)

/-- `E_k(1) = ∑_β c_{kβ} exp(τ β)` for every embedding `τ`, with `c_{kβ}` the number of
`k`-element subsets of the conjugates with sum `β` -/
theorem theta_eq (hp : Irreducible p) (τ : p.SplittingField →+* ℂ) (k : ℕ) :
    ∑ β : BK p, ((Multiset.count (β : p.SplittingField) (Mk p k) : ℕ) : ℂ) * Complex.exp (τ β)
      = ((p.aroots ℂ).map Complex.exp).esymm k := by
  rw [esymm_conj_eq τ p hp (SplittingField.splits p) k]
  have e : (((p.aroots p.SplittingField).powersetCard k).map
        (fun t => Complex.exp (τ t.sum))).sum
      = ((Mk p k).map (fun β => Complex.exp (τ β))).sum := by
    unfold Mk rootsK
    rw [Multiset.map_map]
    try rfl
  rw [e, sum_map_eq_sum_count (Mk p k) (BK p) (Mk_sub p k)]

end ExpAlpha
end

/- ClaudeLean.ThmA5a -/
section
-- Theorem A, part 5a: n(α), the final arithmetic, facts on the conjugates.



open Polynomial Module

namespace ExpAlpha
open Classical

/-- the coefficient vector of `E_k`: `β ↦ #{k-subsets of the conjugates with sum β}` -/
noncomputable def cvec (p : ℚ[X]) (k : ℕ) : BK p → ℚ :=
  fun β => (Multiset.count (β : p.SplittingField) (Mk p k) : ℚ)

/-- `n(α)`: the rank over `ℚ` of the coefficient vectors of `E_0, …, E_d` -/
noncomputable def nA (α : ℝ) : ℕ :=
  finrank ℚ (Submodule.span ℚ (Set.range
    (fun k : Fin ((minpoly ℚ α).natDegree + 1) => cvec (minpoly ℚ α) k)))

theorem card_aroots_complex (p : ℚ[X]) : Multiset.card (p.aroots ℂ) = p.natDegree := by
  rw [aroots_def, splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_map]

theorem card_rootsK (p : ℚ[X]) : Multiset.card (rootsK p) = p.natDegree := by
  unfold rootsK
  rw [aroots_def, splits_iff_card_roots.mp (SplittingField.splits p), natDegree_map]

theorem sum_cvec (p : ℚ[X]) (k : ℕ) : ∑ β : BK p, cvec p k β = ((p.natDegree.choose k : ℕ) : ℚ) := by
  unfold cvec
  rw [← Nat.cast_sum, sum_count_eq_card (Mk p k) (BK p) (Mk_sub p k), card_Mk, card_rootsK]

theorem mem_aroots_complex (α : ℝ) (hα : IsIntegral ℚ α) :
    (α : ℂ) ∈ (minpoly ℚ α).aroots ℂ := by
  rw [mem_aroots]
  refine ⟨minpoly.ne_zero hα, ?_⟩
  show aeval (algebraMap ℝ ℂ α) (minpoly ℚ α) = 0
  rw [aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem le_sum_of_mem (m : Multiset ℝ) : (∀ x ∈ m, 0 ≤ x) → ∀ x ∈ m, x ≤ m.sum := by
  refine Multiset.induction_on m ?_ ?_
  · intro _ x hx
    exact absurd hx (Multiset.notMem_zero x)
  · intro a s ih h0 x hx
    rw [Multiset.sum_cons]
    have ha : 0 ≤ a := h0 a (Multiset.mem_cons_self a s)
    have hs : 0 ≤ s.sum := Multiset.sum_nonneg (fun y hy => h0 y (Multiset.mem_cons_of_mem hy))
    rcases Multiset.mem_cons.mp hx with h | h
    · rw [h]
      linarith
    · have := ih (fun y hy => h0 y (Multiset.mem_cons_of_mem hy)) x h
      linarith

/-- the final arithmetic: from the measure of the linear form to the exponent `d n + ε` -/
theorem final_arith (d n : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (hn : 1 ≤ n)
    (C Cz Lr U1 C3 : ℝ) (hC : 0 < C) (hCz : 1 ≤ Cz) (hL : 1 ≤ Lr) (hU1 : 1 ≤ U1) (hC3 : 1 ≤ C3) :
    ∃ c2 : ℝ, 0 < c2 ∧ ∀ Q X G : ℝ, 1 ≤ Q → 1 ≤ X → X ≤ C3 * Q → 0 ≤ G →
      C * (Cz * X ^ d) ^ (-((n : ℝ) - 1 + ε / d)) ≤ Lr * (G * (X * U1) ^ (d - 1)) →
      c2 / Q ^ ((((d * n : ℕ)) : ℝ) + ε) ≤ G / Q := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (n : ℝ) - 1 + ε / d := ⟨_, rfl⟩
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd0' : (d : ℝ) ≠ 0 := hd0.ne'
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs0 : 0 ≤ s := by
    rw [hs]
    have := div_pos hε hd0
    linarith
  have hC30 : 0 < C3 := by linarith
  have hCz0 : 0 < Cz := by linarith
  have hU10 : 0 < U1 := by linarith
  have hL0 : 0 < Lr := by linarith
  have hm1 : 0 < (Cz * C3 ^ d) ^ (-s) :=
    Real.rpow_pos_of_pos (mul_pos hCz0 (pow_pos hC30 d)) _
  have hm2 : 0 < (C3 * U1) ^ (d - 1) := pow_pos (mul_pos hC30 hU10) _
  refine ⟨C * (Cz * C3 ^ d) ^ (-s) / (Lr * (C3 * U1) ^ (d - 1)),
    div_pos (mul_pos hC hm1) (mul_pos hL0 hm2), ?_⟩
  intro Q X G hQ hX hXQ hG hyp
  rw [← hs] at hyp
  have hQ0 : 0 < Q := by linarith
  have hX0 : 0 < X := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Q ^ ((d : ℝ) * s) := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hQ0 _
  obtain ⟨bq, hbq⟩ : ∃ bq : ℝ, bq = Q ^ (d - 1) := ⟨_, rfl⟩
  have hbqpos : 0 < bq := by
    rw [hbq]
    exact pow_pos hQ0 _
  have F1 : (Cz * (C3 * Q) ^ d) ^ (-s) = (Cz * C3 ^ d) ^ (-s) * a⁻¹ := by
    have e1 : Cz * (C3 * Q) ^ d = (Cz * C3 ^ d) * Q ^ d := by
      rw [mul_pow]
      ring
    have e2 : (Q ^ d) ^ (-s) = a⁻¹ := by
      rw [ha, ← Real.rpow_natCast Q d, ← Real.rpow_mul hQ0.le, ← Real.rpow_neg hQ0.le]
      congr 1
      ring
    rw [e1, Real.mul_rpow (mul_nonneg hCz0.le (pow_nonneg hC30.le d)) (pow_nonneg hQ0.le d), e2]
  have F2 : (C3 * Q * U1) ^ (d - 1) = (C3 * U1) ^ (d - 1) * bq := by
    rw [hbq, ← mul_pow]
    congr 1
    ring
  have F3 : Q ^ ((((d * n : ℕ)) : ℝ) + ε) = a * (bq * Q) := by
    have e3 : (((d * n : ℕ)) : ℝ) + ε = (d : ℝ) * s + ((d : ℕ) : ℝ) := by
      rw [hs]
      push_cast
      field_simp
      ring
    have e4 : bq * Q = Q ^ d := by
      rw [hbq, ← pow_succ]
      congr 1
      omega
    rw [e3, Real.rpow_add hQ0, Real.rpow_natCast, ← ha, e4]
  have hXd : Cz * X ^ d ≤ Cz * (C3 * Q) ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0.le hXQ d) hCz0.le
  have I1 : (Cz * (C3 * Q) ^ d) ^ (-s) ≤ (Cz * X ^ d) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hCz0 (pow_pos hX0 d)) hXd (by linarith)
  have I2 : (X * U1) ^ (d - 1) ≤ (C3 * Q * U1) ^ (d - 1) :=
    pow_le_pow_left₀ (mul_nonneg hX0.le hU10.le) (mul_le_mul_of_nonneg_right hXQ hU10.le) _
  have h1 : C * ((Cz * C3 ^ d) ^ (-s) * a⁻¹) ≤ Lr * (G * ((C3 * U1) ^ (d - 1) * bq)) := by
    rw [← F1, ← F2]
    calc C * (Cz * (C3 * Q) ^ d) ^ (-s) ≤ C * (Cz * X ^ d) ^ (-s) :=
          mul_le_mul_of_nonneg_left I1 hC.le
      _ ≤ Lr * (G * (X * U1) ^ (d - 1)) := hyp
      _ ≤ Lr * (G * (C3 * Q * U1) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left I2 hG) hL0.le
  obtain ⟨m1, hm1d⟩ : ∃ m1 : ℝ, m1 = (Cz * C3 ^ d) ^ (-s) := ⟨_, rfl⟩
  obtain ⟨m2, hm2d⟩ : ∃ m2 : ℝ, m2 = (C3 * U1) ^ (d - 1) := ⟨_, rfl⟩
  rw [← hm1d, ← hm2d] at h1
  rw [← hm1d] at hm1
  rw [← hm2d] at hm2
  rw [← hm1d, ← hm2d]
  have hZ : 0 < Lr * m2 * (a * bq) := mul_pos (mul_pos hL0 hm2) (mul_pos hapos hbqpos)
  have key : C * m1 ≤ G * (Lr * m2 * (a * bq)) := by
    have h2 := mul_le_mul_of_nonneg_right h1 hapos.le
    have e5 : C * (m1 * a⁻¹) * a = C * m1 := by
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hapos.ne', mul_one]
    rw [e5] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  rw [F3]
  calc C * m1 / (Lr * m2) / (a * (bq * Q)) = C * m1 / (Lr * m2 * (a * bq)) / Q := by
        rw [div_div, div_div]
        congr 1
        ring
    _ ≤ G * (Lr * m2 * (a * bq)) / (Lr * m2 * (a * bq)) / Q :=
        div_le_div₀ (div_nonneg (mul_nonneg hG hZ.le) hZ.le)
          (div_le_div₀ (mul_nonneg hG hZ.le) key hZ le_rfl) hQ0 le_rfl
    _ = G / Q := by rw [mul_div_assoc, div_self hZ.ne', mul_one]

end ExpAlpha
end

/- ClaudeLean.Analysis1 -/
section
-- Elementary inequalities for the asymptotic part.


namespace ExpAlpha

/-- `X^T ≤ (X^t)^H` when `T ≤ t H`, `X ≥ 1` -/
theorem pow_le_const_pow (X : ℝ) (hX : 1 ≤ X) (t : ℝ) (T H : ℕ) (hT : (T : ℝ) ≤ t * H) :
    X ^ T ≤ (X ^ t) ^ H := by
  have h1 : X ^ T = X ^ ((T : ℝ)) := (Real.rpow_natCast X T).symm
  have h2 : (X ^ t) ^ H = X ^ (t * (H : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  rw [h1, h2]
  exact Real.rpow_le_rpow_of_exponent_le hX hT

/-- `J^J ≤ e^J J!` -/
theorem pow_self_le_exp_mul_factorial (J : ℕ) :
    (J : ℝ) ^ J ≤ Real.exp J * (J.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (J : ℝ) (Nat.cast_nonneg J) J
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  have e : (J : ℝ) ^ J = (J : ℝ) ^ J / (J.factorial : ℝ) * (J.factorial : ℝ) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h hf.le

theorem pow_pow_comm_rpow (H : ℕ) (δ : ℝ) : (((H : ℝ) ^ δ) ^ H) = ((H : ℝ) ^ H) ^ δ := by
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have h1 : (((H : ℝ) ^ δ) ^ H) = (H : ℝ) ^ (δ * (H : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0]
  have h2 : ((H : ℝ) ^ H) ^ δ = (H : ℝ) ^ ((H : ℝ) * δ) := by
    rw [← Real.rpow_natCast (H : ℝ) H, ← Real.rpow_mul hH0]
  rw [h1, h2, mul_comm]

/-- `C^H ≤ (H^H)^δ` for `H` large -/
theorem const_pow_le (C δ : ℝ) (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ H0 : ℕ, ∀ H : ℕ, H0 ≤ H → C ^ H ≤ ((H : ℝ) ^ H) ^ δ := by
  refine ⟨⌈C ^ (1 / δ)⌉₊, ?_⟩
  intro H hH
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hH' : C ^ (1 / δ) ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hH)
  have e : (C ^ (1 / δ)) ^ δ = C := by
    rw [← Real.rpow_mul hC0, one_div_mul_cancel hδ.ne', Real.rpow_one]
  have h1 : C ≤ (H : ℝ) ^ δ := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC0 _) hH' hδ.le
    rw [e] at h
    exact h
  have h2 : C ^ H ≤ ((H : ℝ) ^ δ) ^ H := pow_le_pow_left₀ hC0 h1 H
  rw [pow_pow_comm_rpow] at h2
  exact h2

/-- `(k+1)^(k+1) ≤ (k^k)^(1+δ)` for `k` large -/
theorem self_pow_growth (δ : ℝ) (hδ : 0 < δ) :
    ∃ H2 : ℕ, ∀ k : ℕ, H2 ≤ k → (((k + 1 : ℕ)) : ℝ) ^ (k + 1) ≤ ((k : ℝ) ^ k) ^ (1 + δ) := by
  refine ⟨⌈2 / δ⌉₊ + 4, ?_⟩
  intro k hk
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    have h : 4 ≤ k := by omega
    exact_mod_cast h
  have hkc : 2 / δ ≤ (k : ℝ) := by
    have h : ⌈2 / δ⌉₊ ≤ k := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hkδ : (2 : ℝ) ≤ (k : ℝ) * δ := by
    have h := mul_le_mul_of_nonneg_right hkc hδ.le
    have e : 2 / δ * δ = 2 := by field_simp
    rw [e] at h
    exact h
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h
    rw [h] at hk4
    norm_num at hk4
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have e0 : ((k : ℝ) + 1) ^ k = (k : ℝ) ^ k * (1 + 1 / (k : ℝ)) ^ k := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h2a : (1 + 1 / (k : ℝ)) ≤ Real.exp (1 / (k : ℝ)) := by
    have := Real.add_one_le_exp (1 / (k : ℝ))
    linarith
  have h2b : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp (1 / (k : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) h2a k
  have h2c : Real.exp (1 / (k : ℝ)) ^ k = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  have h2d : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h8 : (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
    rw [h2c] at h2b
    exact h2b.trans h2d
  have hpos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkpos k
  have e3 : ((k : ℝ) ^ k) ^ (1 + δ) = (k : ℝ) ^ k * ((k : ℝ) ^ k) ^ δ := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  have e4 : ((k : ℝ) ^ k) ^ δ = (k : ℝ) ^ ((k : ℝ) * δ) := by
    rw [← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg k)]
  have h5 : (k : ℝ) ^ (2 : ℝ) ≤ (k : ℝ) ^ ((k : ℝ) * δ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hkδ
  have e6 : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast]
    norm_num
  have h7 : 3 * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by nlinarith [hk4]
  have h9 : 3 * ((k : ℝ) + 1) ≤ ((k : ℝ) ^ k) ^ δ := by
    rw [e4]
    rw [e6] at h5
    exact h7.trans h5
  have e1 : (((k + 1 : ℕ)) : ℝ) ^ (k + 1) = ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) := by
    push_cast
    rw [pow_succ]
  calc (((k + 1 : ℕ)) : ℝ) ^ (k + 1) = ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) := e1
    _ = (k : ℝ) ^ k * ((1 + 1 / (k : ℝ)) ^ k * ((k : ℝ) + 1)) := by
        rw [e0]
        ring
    _ ≤ (k : ℝ) ^ k * (3 * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8 (by linarith)) hpos.le
    _ ≤ (k : ℝ) ^ k * ((k : ℝ) ^ k) ^ δ := mul_le_mul_of_nonneg_left h9 hpos.le
    _ = ((k : ℝ) ^ k) ^ (1 + δ) := e3.symm

theorem succ_le_two_pow (H : ℕ) : ((H : ℝ) + 1) ≤ 2 ^ H := by
  have h : H + 1 ≤ 2 ^ H := Nat.lt_two_pow_self
  exact_mod_cast h

theorem factorial_le_self_pow (H : ℕ) : (H.factorial : ℝ) ≤ (H : ℝ) ^ H := by
  exact_mod_cast Nat.factorial_le_pow H

end ExpAlpha
end

/- ClaudeLean.Analysis2 -/
section
-- Exponentially bounded functions of H, and the factorial lower bound.



namespace ExpAlpha

/-- `F` is nonnegative and bounded by `C^H` for `H ≥ 1` -/
def EB (F : ℕ → ℝ) : Prop :=
  (∀ H, 0 ≤ F H) ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ H, 1 ≤ H → F H ≤ C ^ H

theorem le_pow_self' (a : ℝ) (ha : 1 ≤ a) (H : ℕ) (hH : 1 ≤ H) : a ≤ a ^ H := by
  have h := pow_le_pow_right₀ ha hH
  rwa [pow_one] at h

theorem rpow_nat_comm (x : ℝ) (hx : 0 ≤ x) (κ : ℝ) (H : ℕ) : (x ^ H) ^ κ = (x ^ κ) ^ H := by
  rw [← Real.rpow_natCast x H, ← Real.rpow_mul hx, ← Real.rpow_natCast (x ^ κ) H,
    ← Real.rpow_mul hx, mul_comm]

theorem EB.const (c : ℝ) (hc : 0 ≤ c) : EB (fun _ => c) :=
  ⟨fun _ => hc, max 1 c, le_max_left _ _, fun H hH =>
    (le_max_right 1 c).trans (le_pow_self' _ (le_max_left _ _) H hH)⟩

theorem EB.mul {F G : ℕ → ℝ} (hF : EB F) (hG : EB G) : EB (fun H => F H * G H) := by
  obtain ⟨C1, h1, hb1⟩ := hF.2
  obtain ⟨C2, h2, hb2⟩ := hG.2
  refine ⟨fun H => mul_nonneg (hF.1 H) (hG.1 H), C1 * C2,
    one_le_mul_of_one_le_of_one_le h1 h2, ?_⟩
  intro H hH
  rw [mul_pow]
  exact mul_le_mul (hb1 H hH) (hb2 H hH) (hG.1 H) (pow_nonneg (by linarith) H)

theorem EB.mono {F G : ℕ → ℝ} (hG : EB G) (h0 : ∀ H, 0 ≤ F H)
    (h : ∀ H, 1 ≤ H → F H ≤ G H) : EB F := by
  obtain ⟨C, hC, hb⟩ := hG.2
  exact ⟨h0, C, hC, fun H hH => (h H hH).trans (hb H hH)⟩

theorem EB.succ : EB (fun H => (H : ℝ) + 1) :=
  ⟨fun H => by positivity, 2, by norm_num, fun H _ => succ_le_two_pow H⟩

theorem EB.natCast_mul_succ (d : ℕ) : EB (fun H => ((d * (H + 1) : ℕ) : ℝ)) :=
  EB.mono (EB.mul (EB.const (d : ℝ) (Nat.cast_nonneg d)) EB.succ) (fun H => Nat.cast_nonneg _)
    (fun H _ => le_of_eq (by push_cast; ring))

theorem EB.pow_self (X : ℝ) (hX : 1 ≤ X) : EB (fun H => X ^ H) :=
  ⟨fun H => pow_nonneg (by linarith) _, X, hX, fun H _ => le_refl _⟩

theorem EB.pow_T (X : ℝ) (hX : 1 ≤ X) (t : ℝ) (T : ℕ → ℕ)
    (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) : EB (fun H => X ^ (T H)) :=
  ⟨fun H => pow_nonneg (by linarith) _, max 1 (X ^ t), le_max_left _ _, fun H hH =>
    (pow_le_const_pow X hX t (T H) H (hT H hH)).trans
      (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) (le_max_right _ _) H)⟩

theorem EB.exp_T (T : ℕ → ℕ) (t : ℝ) (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) :
    EB (fun H => Real.exp (T H)) := by
  have h := EB.pow_T (Real.exp 1) (by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith) t T hT
  refine EB.mono h (fun H => (Real.exp_pos _).le) (fun H _ => le_of_eq ?_)
  rw [← Real.exp_nat_mul, mul_one]

theorem EB.rpow {F : ℕ → ℝ} (hF : EB F) (hF1 : ∀ H, 1 ≤ H → 1 ≤ F H) (κ : ℝ) (hκ : 0 ≤ κ)
    (k : ℕ → ℝ) (hk : ∀ H, 1 ≤ H → k H ≤ κ) : EB (fun H => (F H) ^ (k H)) := by
  obtain ⟨C, hC, hb⟩ := hF.2
  refine ⟨fun H => Real.rpow_nonneg (hF.1 H) _, C ^ κ, Real.one_le_rpow hC hκ, ?_⟩
  intro H hH
  have h1 : (F H) ^ (k H) ≤ (F H) ^ κ :=
    Real.rpow_le_rpow_of_exponent_le (hF1 H hH) (hk H hH)
  have h2 : (F H) ^ κ ≤ (C ^ H) ^ κ := Real.rpow_le_rpow (hF.1 H) (hb H hH) hκ
  rw [rpow_nat_comm C (by linarith) κ H] at h2
  exact h1.trans h2

/-- `1/J! ≤ e^J (H^H)^(-ν)` when `J ≥ ν H`, `ν ≥ 1`, `H ≥ 1` -/
theorem inv_factorial_le (J : ℕ) (ν : ℝ) (H : ℕ) (hν : 1 ≤ ν) (hH : 1 ≤ H)
    (hJ : ν * (H : ℝ) ≤ (J : ℝ)) :
    1 / (J.factorial : ℝ) ≤ Real.exp J * (((H : ℝ) ^ H) ^ ν)⁻¹ := by
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := by linarith
  have hνH : (H : ℝ) ≤ ν * (H : ℝ) := le_mul_of_one_le_left hH0 hν
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by linarith
  have hexp0 : 0 ≤ ν * (H : ℝ) := mul_nonneg (by linarith) hH0
  have e1 : ((H : ℝ) ^ H) ^ ν = (H : ℝ) ^ (ν * (H : ℝ)) := by
    rw [← Real.rpow_natCast (H : ℝ) H, ← Real.rpow_mul hH0, mul_comm]
  have s1 : (H : ℝ) ^ (ν * (H : ℝ)) ≤ (J : ℝ) ^ (ν * (H : ℝ)) :=
    Real.rpow_le_rpow hH0 (hνH.trans hJ) hexp0
  have s2 : (J : ℝ) ^ (ν * (H : ℝ)) ≤ (J : ℝ) ^ ((J : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hJ1 hJ
  rw [Real.rpow_natCast] at s2
  have key : ((H : ℝ) ^ H) ^ ν ≤ Real.exp J * (J.factorial : ℝ) := by
    rw [e1]
    exact (s1.trans s2).trans (pow_self_le_exp_mul_factorial J)
  have hL : 0 < ((H : ℝ) ^ H) ^ ν := Real.rpow_pos_of_pos (pow_pos (by linarith) H) _
  have hf : (0 : ℝ) < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos J
  have hf0 : (J.factorial : ℝ) ≠ 0 := hf.ne'
  have h3 : (((H : ℝ) ^ H) ^ ν * (((H : ℝ) ^ H) ^ ν)⁻¹) / (J.factorial : ℝ)
      ≤ (Real.exp J * (J.factorial : ℝ) * (((H : ℝ) ^ H) ^ ν)⁻¹) / (J.factorial : ℝ) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (Real.exp_pos _).le hf.le) (inv_nonneg.mpr hL.le))
      (mul_le_mul_of_nonneg_right key (inv_nonneg.mpr hL.le)) hf le_rfl
  rw [mul_inv_cancel₀ hL.ne'] at h3
  have e2 : Real.exp J * (J.factorial : ℝ) * (((H : ℝ) ^ H) ^ ν)⁻¹ / (J.factorial : ℝ)
      = Real.exp J * (((H : ℝ) ^ H) ^ ν)⁻¹ := by
    rw [mul_assoc, mul_comm (J.factorial : ℝ), ← mul_assoc, mul_div_assoc, div_self hf0, mul_one]
  rw [e2] at h3
  exact h3

end ExpAlpha
end

/- ClaudeLean.PolyLemmas -/
section
-- Batch 3 file, repaired.

open Polynomial

namespace ExpAlpha

theorem natDegree_det_le {K : Type*} [Field K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K[X]) (H : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ H) : A.det.natDegree ≤ d * H := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i : Fin d, (A (σ i) i).natDegree ≤ ∑ _i : Fin d, H :=
        Finset.sum_le_sum (fun i _ => hA _ _)
    _ = d * H := by simp

noncomputable def twist {K : Type*} [Field K] (ω : K) (P : K[X]) : K[X] :=
  derivative P + C ω * P

theorem natDegree_twist_le {K : Type*} [Field K] (ω : K) (P : K[X]) :
    (twist ω P).natDegree ≤ P.natDegree := by
  unfold twist
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
  · exact Polynomial.natDegree_C_mul_le ω P

theorem natDegree_iterate_twist_le {K : Type*} [Field K] (ω : K) (P : K[X]) (m : ℕ) :
    ((twist ω)^[m] P).natDegree ≤ P.natDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_twist_le ω _).trans ih

end ExpAlpha
end

/- ClaudeLean.Wronskian -/
section
-- Batch 5: nonvanishing of the Wronskian determinant of exponential polynomials (paper, Lemma 3.4, first step).
-- Functions are phi_alpha = P_alpha * exp(omega_alpha x); their m-th derivative is (Q m alpha) * exp(omega_alpha x).


open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false


theorem natDegree_leadingCoeff_derivative (g : K[X]) (hk : g.natDegree ≠ 0) :
    (derivative g).natDegree = g.natDegree - 1 ∧
      (derivative g).leadingCoeff = g.leadingCoeff * g.natDegree := by
  have hg0 : g ≠ 0 := by
    intro h
    rw [h] at hk
    simp at hk
  have e : g.natDegree - 1 + 1 = g.natDegree := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)
  have e' : ((g.natDegree - 1 : ℕ) : K) + 1 = (g.natDegree : K) := by exact_mod_cast e
  have hc : (derivative g).coeff (g.natDegree - 1) = g.leadingCoeff * g.natDegree := by
    rw [coeff_derivative, e, e', coeff_natDegree]
  have hne : (derivative g).coeff (g.natDegree - 1) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (Nat.cast_ne_zero.mpr hk)
  have hd : (derivative g).natDegree = g.natDegree - 1 :=
    le_antisymm (natDegree_derivative_le g) (le_natDegree_of_ne_zero hne)
  refine ⟨hd, ?_⟩
  rw [← coeff_natDegree, hd]
  exact hc

theorem eq_zero_of_wronskian_eq_zero_of_coeff (a g : K[X]) (ha : a ≠ 0)
    (h : a * derivative g = derivative a * g) (hg : g.coeff a.natDegree = 0) : g = 0 := by
  by_contra hg0
  by_cases hk : g.natDegree = 0
  · have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hk
    have hdg : derivative g = 0 := by rw [hgC]; simp
    rw [hdg, mul_zero] at h
    have hda : derivative a = 0 := by
      rcases mul_eq_zero.mp h.symm with h1 | h1
      · exact h1
      · exact absurd h1 hg0
    have hn : a.natDegree = 0 := Polynomial.derivative_eq_zero.mp hda
    rw [hn] at hg
    apply hg0
    rw [hgC, hg]
    simp
  · by_cases hn : a.natDegree = 0
    · have hda : derivative a = 0 := by
        rw [eq_C_of_natDegree_eq_zero hn]; simp
      rw [hda, zero_mul] at h
      have hdg : derivative g = 0 := (mul_eq_zero.mp h).resolve_left ha
      exact hk (Polynomial.derivative_eq_zero.mp hdg)
    · obtain ⟨hd1, hl1⟩ := natDegree_leadingCoeff_derivative g hk
      obtain ⟨hd2, hl2⟩ := natDegree_leadingCoeff_derivative a hn
      have c1 := coeff_mul_degree_add_degree a (derivative g)
      have c2 := coeff_mul_degree_add_degree (derivative a) g
      rw [hd1, hl1] at c1
      rw [hd2, hl2] at c2
      have eidx : a.natDegree + (g.natDegree - 1) = a.natDegree - 1 + g.natDegree := by omega
      rw [eidx, h, c2] at c1
      have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
      have hlg : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
      have hkn : (a.natDegree : K) = g.natDegree := by
        have h3 : a.leadingCoeff * g.leadingCoeff * (a.natDegree : K)
            = a.leadingCoeff * g.leadingCoeff * (g.natDegree : K) := by
          linear_combination c1
        exact mul_left_cancel₀ (mul_ne_zero hla hlg) h3
      have hkn' : a.natDegree = g.natDegree := Nat.cast_injective hkn
      rw [hkn'] at hg
      exact hlg hg

theorem eq_C_mul_of_wronskian_eq_zero (a b : K[X]) (ha : a ≠ 0)
    (h : a * derivative b = derivative a * b) : ∃ κ : K, b = C κ * a := by
  have hla : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha
  have key : C a.leadingCoeff * b - C (b.coeff a.natDegree) * a = 0 := by
    apply eq_zero_of_wronskian_eq_zero_of_coeff a _ ha
    · rw [map_sub, derivative_C_mul, derivative_C_mul]
      linear_combination (C a.leadingCoeff) * h
    · rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree]
      ring
  refine ⟨b.coeff a.natDegree / a.leadingCoeff, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr hla)
  rw [sub_eq_zero.mp key, ← mul_assoc, ← C_mul]
  have e : a.leadingCoeff * (b.coeff a.natDegree / a.leadingCoeff) = b.coeff a.natDegree := by
    field_simp
  rw [e]

variable {ι : Type*} [Fintype ι]

noncomputable def Q (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) : K[X] :=
  (twist (ω α))^[m] (P α)

theorem Q_zero (ω : ι → K) (P : ι → K[X]) (α : ι) : Q ω P 0 α = P α := rfl

theorem Q_succ (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) :
    Q ω P (m + 1) α = derivative (Q ω P m α) + C (ω α) * Q ω P m α := by
  unfold Q
  rw [Function.iterate_succ_apply']
  rfl

noncomputable def ctOf (ω : ι → K) (c : ι → K[X]) (α : ι) : K[X] :=
  derivative (c α) - C (ω α) * c α

noncomputable def vOf (ω : ι → K) (c : ι → K[X]) (β α : ι) : K[X] :=
  c β * ctOf ω c α - ctOf ω c β * c α

theorem rel_derivative (ω : ι → K) (P : ι → K[X]) (c : ι → K[X]) (m : ℕ)
    (h0 : ∑ α, c α * Q ω P m α = 0) (h1 : ∑ α, c α * Q ω P (m + 1) α = 0) :
    ∑ α, ctOf ω c α * Q ω P m α = 0 := by
  have hd : derivative (∑ α, c α * Q ω P m α) = 0 := by rw [h0]; simp
  rw [map_sum] at hd
  have e : ∑ α, ctOf ω c α * Q ω P m α
      = ∑ α, derivative (c α * Q ω P m α) - ∑ α, c α * Q ω P (m + 1) α := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro α _
    rw [derivative_mul, Q_succ]
    unfold ctOf
    ring
  rw [e, hd, h1, sub_zero]

theorem exists_const_rel_aux (ω : ι → K) (P : ι → K[X]) :
    ∀ (s : ℕ) (c : ι → K[X]), (Finset.univ.filter (fun α => c α ≠ 0)).card = s → c ≠ 0 →
      (∀ m < s, ∑ α, c α * Q ω P m α = 0) →
      ∃ κ : ι → K, κ ≠ 0 ∧ (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) ∧
        ∑ α, C (κ α) * P α = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro c hs hc hrel
  obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
    by_contra hcon
    exact hc (funext fun α => by
      by_contra h
      exact hcon ⟨α, h⟩)
  have hspos : 0 < s := by
    rw [← hs]
    exact Finset.card_pos.mpr ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  have hct : ∀ m, m + 1 < s → ∑ α, ctOf ω c α * Q ω P m α = 0 := fun m hm =>
    rel_derivative ω P c m (hrel m (by omega)) (hrel (m + 1) hm)
  have hv : ∀ m, m + 1 < s → ∑ α, vOf ω c β α * Q ω P m α = 0 := by
    intro m hm
    have e : ∑ α, vOf ω c β α * Q ω P m α
        = c β * ∑ α, ctOf ω c α * Q ω P m α - ctOf ω c β * ∑ α, c α * Q ω P m α := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro α _
      unfold vOf
      ring
    rw [e, hct m hm, hrel m (by omega)]
    simp
  by_cases hv0 : vOf ω c β = 0
  · -- all c α are proportional to c β
    have hw : ∀ α, c β * derivative (c α) - derivative (c β) * c α
        = C (ω α - ω β) * (c α * c β) := by
      intro α
      have h1 := congrFun hv0 α
      simp only [vOf, ctOf, Pi.zero_apply] at h1
      rw [C_sub]
      linear_combination h1
    have hω : ∀ α, c α ≠ 0 → ω α = ω β := by
      intro α hα
      by_contra hne
      have hl : ω α - ω β ≠ 0 := sub_ne_zero.mpr hne
      have hW : wronskian (c β) (c α) = C (ω α - ω β) * (c α * c β) := by
        rw [wronskian]
        linear_combination hw α
      have hne0 : wronskian (c β) (c α) ≠ 0 := by
        rw [hW]
        exact mul_ne_zero (C_ne_zero.mpr hl) (mul_ne_zero hα hβ)
      have hdeg := natDegree_wronskian_lt_add hne0
      rw [hW, natDegree_C_mul hl, natDegree_mul hα hβ] at hdeg
      omega
    have hprop : ∀ α, ∃ κ : K, c α = C κ * c β := by
      intro α
      apply eq_C_mul_of_wronskian_eq_zero (c β) (c α) hβ
      by_cases hα : c α = 0
      · simp [hα]
      · have h2 := hw α
        rw [hω α hα, sub_self, C_0, zero_mul] at h2
        linear_combination h2
    choose κ hκ using hprop
    have key : ∀ α, κ α ≠ 0 → c α ≠ 0 := by
      intro α hα h
      have h2 := hκ α
      rw [h] at h2
      rcases mul_eq_zero.mp h2.symm with h3 | h3
      · exact hα (C_eq_zero.mp h3)
      · exact hβ h3
    refine ⟨κ, ?_, ?_, ?_⟩
    · intro h0
      have h1 : κ β = 0 := by rw [h0]; rfl
      have h2 := hκ β
      rw [h1, C_0, zero_mul] at h2
      exact hβ h2
    · intro α γ hα hγ
      exact (hω α (key α hα)).trans (hω γ (key γ hγ)).symm
    · have h0 := hrel 0 hspos
      simp only [Q_zero] at h0
      have h3 : c β * ∑ α, C (κ α) * P α = 0 := by
        rw [Finset.mul_sum, ← h0]
        apply Finset.sum_congr rfl
        intro α _
        linear_combination (-(P α)) * hκ α
      exact (mul_eq_zero.mp h3).resolve_left hβ
  · -- strictly smaller support: use the induction hypothesis
    have hsub : Finset.univ.filter (fun α => vOf ω c β α ≠ 0)
        ⊆ Finset.univ.filter (fun α => c α ≠ 0) := by
      intro α hα
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      apply (Finset.mem_filter.mp hα).2
      unfold vOf ctOf
      rw [h0]
      simp
    have hlt : (Finset.univ.filter (fun α => vOf ω c β α ≠ 0)).card < s := by
      rw [← hs]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩, ?_⟩
      intro hmem
      exact (Finset.mem_filter.mp hmem).2 (by unfold vOf; ring)
    exact ih _ hlt (vOf ω c β) rfl hv0 (fun m hm => hv m (by omega))

/-- If the polynomials `P α` are linearly independent within each class of equal `ω`,
the Wronskian determinant `det ((d/dx + ω_α)^m P_α)` is not zero. -/
theorem det_Q_ne_zero {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X])
    (hind : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) →
      ∑ α, C (κ α) * P α = 0 → κ = 0) :
    (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrel : ∀ m < (Finset.univ.filter (fun α => c α ≠ 0)).card,
      ∑ α, c α * Q ω P m α = 0 := by
    intro m hm
    have hcard : (Finset.univ.filter (fun α => c α ≠ 0)).card ≤ d :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hmd : m < d := lt_of_lt_of_le hm hcard
    have h1 := congrFun hmul ⟨m, hmd⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro α _
    ring
  obtain ⟨κ, hκ0, hκω, hκP⟩ := exists_const_rel_aux ω P _ c rfl hc hrel
  exact hκ0 (hind κ hκω hκP)

end ExpAlpha
end

/- ClaudeLean.WronskianOrder -/
section
-- Paper, Lemma 3.4, second step: vanishing at 0 forces a power of X to divide the Wronskian determinant.


open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

/-- the formal power series `exp (w x)` -/
noncomputable def E (w : K) : PowerSeries K := PowerSeries.mk fun n => w ^ n / (n.factorial : K)

theorem coeff_E (w : K) (n : ℕ) : PowerSeries.coeff n (E w) = w ^ n / (n.factorial : K) := by
  unfold E
  rw [PowerSeries.coeff_mk]

theorem derivative_E (w : K) : PowerSeries.derivative (E w) = PowerSeries.C w * E w := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_E, PowerSeries.coeff_C_mul, coeff_E]
  have h : ((n + 1).factorial : K) = ((n : K) + 1) * (n.factorial : K) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [h, pow_succ]
  field_simp

theorem isUnit_E (w : K) : IsUnit (E w) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (E w) = 1 := by
    simp [E]
  rw [h]
  exact isUnit_one

variable {ι : Type*} [Fintype ι]

/-- the power series of the `m`-th derivative of `P_α exp(ω_α x)` -/
noncomputable def fps (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) : PowerSeries K :=
  ((Q ω P m α : K[X]) : PowerSeries K) * E (ω α)

theorem derivative_fps (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) :
    PowerSeries.derivative (fps ω P m α) = fps ω P (m + 1) α := by
  unfold fps
  rw [Derivation.leibniz, derivative_E, PowerSeries.derivative_coe, Q_succ]
  simp only [smul_eq_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
  ring

theorem coeff_zero_fps (ω : ι → K) (P : ι → K[X]) (m : ℕ) (α : ι) :
    PowerSeries.coeff 0 (fps ω P m α) = (Q ω P m α).coeff 0 := by
  unfold fps
  rw [PowerSeries.coeff_mul]
  simp [coeff_E, Polynomial.coeff_coe]

/-- a constant-coefficient combination of the columns -/
noncomputable def gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (m : ℕ) : PowerSeries K :=
  ∑ α, lam α • fps ω P m α

theorem derivative_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (m : ℕ) :
    PowerSeries.derivative (gps ω P lam m) = gps ω P lam (m + 1) := by
  unfold gps
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [Derivation.map_smul, derivative_fps]

theorem coeff_zero_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (m : ℕ) :
    PowerSeries.coeff 0 (gps ω P lam m) = ∑ α, lam α * (Q ω P m α).coeff 0 := by
  unfold gps
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [map_smul, coeff_zero_fps, smul_eq_mul]

theorem coeff_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) :
    ∀ (j m : ℕ), PowerSeries.coeff j (gps ω P lam m) * (j.factorial : K)
      = PowerSeries.coeff 0 (gps ω P lam (m + j)) := by
  intro j
  induction j with
  | zero => intro m; simp
  | succ j ih =>
    intro m
    have h1 := PowerSeries.coeff_derivative (gps ω P lam m) j
    rw [derivative_gps] at h1
    have h2 := ih (m + 1)
    have e : m + (j + 1) = m + 1 + j := by omega
    rw [e, ← h2, h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

theorem X_pow_dvd_gps (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (T : ℕ)
    (hv : ∀ m < T, ∑ α, lam α * (Q ω P m α).coeff 0 = 0) (m : ℕ) :
    PowerSeries.X ^ (T - m) ∣ gps ω P lam m := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  have h := coeff_gps ω P lam j m
  rw [coeff_zero_gps, hv (m + j) (by omega)] at h
  have hf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  exact (mul_eq_zero.mp h).resolve_right hf

/-- **Divisibility.**  If the columns `j ∈ S` of an invertible constant matrix `G` give combinations
vanishing to order `T` at `0`, then `X ^ (|S| (T - (d-1)))` divides the Wronskian determinant. -/
theorem X_pow_dvd_det {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X])
    (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0) (S : Finset (Fin d)) (T : ℕ)
    (hS : ∀ j ∈ S, ∀ m < T, ∑ α, G α j * (Q ω P m α).coeff 0 = 0) :
    X ^ (S.card * (T - (d - 1))) ∣ (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det := by
  -- power series matrices
  have hMdet : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α).det
      = (∏ α, E (ω α)) *
        (((Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det : K[X]) : PowerSeries K) := by
    have h1 : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α)
        = Matrix.of fun (m : Fin d) (α : Fin d) => (fun α => E (ω α)) α *
            (Matrix.of fun (m : Fin d) (α : Fin d) => ((Q ω P m α : K[X]) : PowerSeries K)) m α := by
      apply Matrix.ext
      intro m α
      simp only [Matrix.of_apply, fps]
      ring
    have h2 := RingHom.map_det (Polynomial.coeToPowerSeries.ringHom (R := K))
      (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α)
    rw [h1, Matrix.det_mul_row]
    congr 1
    exact h2.symm
  have hGdet : ((algebraMap K (PowerSeries K)).mapMatrix G).det = algebraMap K (PowerSeries K) G.det :=
    (RingHom.map_det (algebraMap K (PowerSeries K)) G).symm
  have hentry : ∀ (m j : Fin d),
      ((Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α) *
        (algebraMap K (PowerSeries K)).mapMatrix G) m j = gps ω P (fun α => G α j) m := by
    intro m j
    simp only [Matrix.mul_apply, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, gps,
      Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro α _
    ring
  have hdvd : ∀ (m j : Fin d), ∃ q : PowerSeries K,
      ((Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α) *
        (algebraMap K (PowerSeries K)).mapMatrix G) m j
        = (if j ∈ S then PowerSeries.X ^ (T - (d - 1)) else 1) * q := by
    intro m j
    by_cases hj : j ∈ S
    · have h1 : PowerSeries.X ^ (T - (m : ℕ)) ∣ gps ω P (fun α => G α j) m :=
        X_pow_dvd_gps ω P (fun α => G α j) T (hS j hj) m
      have h2 : PowerSeries.X ^ (T - (d - 1)) ∣ (PowerSeries.X : PowerSeries K) ^ (T - (m : ℕ)) :=
        pow_dvd_pow _ (by have := m.isLt; omega)
      obtain ⟨q, hq⟩ := h2.trans h1
      exact ⟨q, by rw [hentry, hq, if_pos hj]⟩
    · exact ⟨_, by rw [if_neg hj, one_mul]⟩
  choose A' hA' using hdvd
  have hfac : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α) *
        (algebraMap K (PowerSeries K)).mapMatrix G
      = Matrix.of fun (m : Fin d) (j : Fin d) =>
          (fun j => if j ∈ S then PowerSeries.X ^ (T - (d - 1)) else (1 : PowerSeries K)) j *
            (Matrix.of A') m j := by
    apply Matrix.ext
    intro m j
    simp only [Matrix.of_apply]
    exact hA' m j
  have hprod : (∏ j : Fin d, if j ∈ S then PowerSeries.X ^ (T - (d - 1)) else (1 : PowerSeries K))
      = PowerSeries.X ^ (S.card * (T - (d - 1))) := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ← pow_mul, mul_comm]
  have hdet : (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α).det *
        algebraMap K (PowerSeries K) G.det
      = PowerSeries.X ^ (S.card * (T - (d - 1))) * (Matrix.of A').det := by
    rw [← hGdet, ← Matrix.det_mul, hfac, Matrix.det_mul_row, hprod]
  have hu1 : IsUnit (algebraMap K (PowerSeries K) G.det) :=
    (isUnit_iff_ne_zero.mpr hG).map (algebraMap K (PowerSeries K))
  have hu2 : IsUnit (∏ α, E (ω α)) :=
    Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
      (fun α _ => isUnit_E (ω α))
  have h3 : PowerSeries.X ^ (S.card * (T - (d - 1))) ∣
      (Matrix.of fun (m : Fin d) (α : Fin d) => fps ω P m α).det :=
    (IsUnit.dvd_mul_right hu1).mp (hdet ▸ dvd_mul_right _ _)
  rw [hMdet] at h3
  have h4 := (IsUnit.dvd_mul_left hu2).mp h3
  rw [Polynomial.X_pow_dvd_iff]
  intro k hk
  have h5 := PowerSeries.X_pow_dvd_iff.mp h4 k hk
  rwa [Polynomial.coeff_coe] at h5

end ExpAlpha
end

/- ClaudeLean.WronskianPoint -/
section
-- Paper, Lemma 3.4, final form (algebraic version).


open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

theorem twist_comp (w x0 : K) (p : K[X]) :
    (twist w p).comp (X + C x0) = twist w (p.comp (X + C x0)) := by
  unfold twist
  rw [add_comp, mul_comp, C_comp, derivative_comp]
  simp

theorem coeff_zero_comp (p : K[X]) (x0 : K) : (p.comp (X + C x0)).coeff 0 = p.eval x0 := by
  rw [coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem X_sub_C_pow_dvd_of_comp (D : K[X]) (x0 : K) (N : ℕ) (h : X ^ N ∣ D.comp (X + C x0)) :
    (X - C x0) ^ N ∣ D := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q.comp (X - C x0), ?_⟩
  have h3 : (D.comp (X + C x0)).comp (X - C x0) = D := by
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  calc D = (D.comp (X + C x0)).comp (X - C x0) := h3.symm
    _ = (X ^ N * q).comp (X - C x0) := by rw [hq]
    _ = (X - C x0) ^ N * q.comp (X - C x0) := by simp

variable {ι : Type*} [Fintype ι]

theorem Q_comp (ω : ι → K) (P : ι → K[X]) (x0 : K) (m : ℕ) (α : ι) :
    Q ω (fun α => (P α).comp (X + C x0)) m α = (Q ω P m α).comp (X + C x0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : Q ω (fun α => (P α).comp (X + C x0)) (m + 1) α
        = twist (ω α) (Q ω (fun α => (P α).comp (X + C x0)) m α) := by
      unfold Q
      rw [Function.iterate_succ_apply']
    have h2 : Q ω P (m + 1) α = twist (ω α) (Q ω P m α) := by
      unfold Q
      rw [Function.iterate_succ_apply']
    rw [h1, h2, ih, twist_comp]

/-- Divisibility at an arbitrary point `x0`. -/
theorem X_sub_C_pow_dvd_det {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X])
    (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0) (S : Finset (Fin d)) (T : ℕ) (x0 : K)
    (hS : ∀ j ∈ S, ∀ m < T, ∑ α, G α j * (Q ω P m α).eval x0 = 0) :
    (X - C x0) ^ (S.card * (T - (d - 1))) ∣
      (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det := by
  have h1 := X_pow_dvd_det ω (fun α => (P α).comp (X + C x0)) G hG S T (by
    intro j hj m hm
    have h0 := hS j hj m hm
    simpa only [Q_comp, coeff_zero_comp] using h0)
  have h2 : (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω (fun α => (P α).comp (X + C x0)) m α)
      = (compRingHom (X + C x0)).mapMatrix (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α) := by
    apply Matrix.ext
    intro m α
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Q_comp]
    rfl
  rw [h2, ← RingHom.map_det] at h1
  exact X_sub_C_pow_dvd_of_comp _ x0 _ h1

/-- **Lemma 3.4** in algebraic form.  `φ_α = P_α exp(ω_α x)`, `deg P_α ≤ H`, linearly independent.
The columns `j ∈ S` of the invertible matrix `G` are `|S|` independent combinations vanishing to
order `T` at `0`.  Then (a) `|S| (T - (d-1)) ≤ d H`, and (b) no nonzero combination vanishes at
`x0 ≠ 0` to order `> d H - |S| (T - (d-1)) + (d-1)`. -/
theorem wronskian_lemma {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (H : ℕ)
    (hdeg : ∀ α, (P α).natDegree ≤ H)
    (hind : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) →
      ∑ α, C (κ α) * P α = 0 → κ = 0)
    (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0) (S : Finset (Fin d)) (T : ℕ)
    (hS : ∀ j ∈ S, ∀ m < T, ∑ α, G α j * (Q ω P m α).eval 0 = 0) :
    S.card * (T - (d - 1)) ≤ d * H ∧
    ∀ x0 : K, x0 ≠ 0 → ∀ lam : Fin d → K,
      (∀ m, m ≤ d * H - S.card * (T - (d - 1)) + (d - 1) →
        ∑ α, lam α * (Q ω P m α).eval x0 = 0) → lam = 0 := by
  have hD0 := det_Q_ne_zero ω P hind
  have hDdeg : (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det.natDegree ≤ d * H :=
    natDegree_det_le _ H
      (fun m α => (natDegree_iterate_twist_le (ω α) (P α) m).trans (hdeg α))
  have hdvd0 := X_sub_C_pow_dvd_det ω P G hG S T 0 hS
  have hN : S.card * (T - (d - 1)) ≤ d * H := by
    have h1 := natDegree_le_of_dvd hdvd0 hD0
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    exact h1.trans hDdeg
  refine ⟨hN, ?_⟩
  intro x0 hx0 lam hlam
  by_contra hne
  obtain ⟨α0, hα0⟩ : ∃ α0, lam α0 ≠ 0 := by
    by_contra hcon
    exact hne (funext fun α => by
      by_contra h
      exact hcon ⟨α, h⟩)
  have hd : 0 < d := Fin.pos α0
  have hdetG' : ((1 : Matrix (Fin d) (Fin d) K).updateCol α0 lam).det = lam α0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  have hdvd1 := X_sub_C_pow_dvd_det ω P ((1 : Matrix (Fin d) (Fin d) K).updateCol α0 lam)
    (by rw [hdetG']; exact hα0) {α0} (d * H - S.card * (T - (d - 1)) + d) x0 (by
      intro j hj m hm
      rw [Finset.mem_singleton] at hj
      subst hj
      have h0 := hlam m (by omega)
      simpa [Matrix.updateCol_self] using h0)
  rw [Finset.card_singleton, one_mul] at hdvd1
  have hcop : IsCoprime ((X - C (0 : K)) ^ (S.card * (T - (d - 1))))
      ((X - C x0) ^ (d * H - S.card * (T - (d - 1)) + d - (d - 1))) :=
    IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (by rw [zero_sub]; exact neg_ne_zero.mpr hx0)))
  have hmul := hcop.mul_dvd hdvd0 hdvd1
  have h2 := natDegree_le_of_dvd hmul hD0
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] at h2
  omega

end ExpAlpha
end

/- ClaudeLean.WronskianSub -/
section
-- Paper, Lemma 3.4, stated with the subspace of combinations vanishing to order T.


open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

/-- A subspace `W` of `K^d` of dimension `e` is spanned by `e` columns of an invertible matrix. -/
theorem exists_matrix_of_subspace {d : ℕ} (W : Submodule K (Fin d → K)) :
    ∃ (G : Matrix (Fin d) (Fin d) K) (S : Finset (Fin d)), G.det ≠ 0 ∧
      S.card = finrank K W ∧ ∀ j ∈ S, (fun α => G α j) ∈ W := by
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let bW := Module.finBasis K W
  let bW' := Module.finBasis K W'
  let b0 : Module.Basis (Fin (finrank K W) ⊕ Fin (finrank K W')) K (Fin d → K) :=
    (bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hW')
  have hcard : Fintype.card (Fin (finrank K W) ⊕ Fin (finrank K W')) = d := by
    have h := Module.finrank_eq_card_basis b0
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let σ := Fintype.equivFinOfCardEq hcard
  let b := b0.reindex σ
  refine ⟨Matrix.of fun α j => b j α,
    Finset.univ.image (fun i : Fin (finrank K W) => σ (Sum.inl i)), ?_, ?_, ?_⟩
  · have h1 : (Matrix.of fun α j => b j α) = (Pi.basisFun K (Fin d)).toMatrix b := by
      apply Matrix.ext
      intro α j
      simp [Module.Basis.toMatrix_apply]
    rw [h1]
    exact Matrix.det_ne_zero_of_left_inverse
      (Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun K (Fin d)))
  · rw [Finset.card_image_of_injective _ (fun i j h => Sum.inl_injective (σ.injective h)),
      Finset.card_univ, Fintype.card_fin]
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    have h2 : b (σ (Sum.inl i)) = (bW i : Fin d → K) := by
      simp [b, b0]
    have h3 : (fun α => (Matrix.of fun α j => b j α) α (σ (Sum.inl i))) = b (σ (Sum.inl i)) := rfl
    rw [h3, h2]
    exact (bW i).2

/-- combinations `lam` with `∑ lam_α φ_α` vanishing to order `T` at `x0` -/
def vanishSub {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (x0 : K) (T : ℕ) :
    Submodule K (Fin d → K) where
  carrier := {lam | ∀ m < T, ∑ α, lam α * (Q ω P m α).eval x0 = 0}
  add_mem' := by
    intro a b ha hb m hm
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha m hm, hb m hm, add_zero]
  zero_mem' := by
    intro m _
    simp
  smul_mem' := by
    intro c a ha m hm
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ha m hm, mul_zero]

theorem mem_vanishSub {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (x0 : K) (T : ℕ)
    (lam : Fin d → K) :
    lam ∈ vanishSub ω P x0 T ↔ ∀ m < T, ∑ α, lam α * (Q ω P m α).eval x0 = 0 := Iff.rfl

/-- **Lemma 3.4**, subspace form.  Let `e` be the dimension of the space of combinations vanishing
to order `T` at `0`.  Then `e (T - (d-1)) ≤ d H`, and at any `x0 ≠ 0` no nonzero combination
vanishes to order `d H - e (T - (d-1)) + d`. -/
theorem wronskian_lemma_sub {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (H : ℕ)
    (hdeg : ∀ α, (P α).natDegree ≤ H)
    (hind : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) →
      ∑ α, C (κ α) * P α = 0 → κ = 0) (T : ℕ) :
    finrank K (vanishSub ω P 0 T) * (T - (d - 1)) ≤ d * H ∧
    ∀ x0 : K, x0 ≠ 0 →
      vanishSub ω P x0 (d * H - finrank K (vanishSub ω P 0 T) * (T - (d - 1)) + (d - 1) + 1) = ⊥ := by
  obtain ⟨G, S, hG, hcard, hmem⟩ := exists_matrix_of_subspace (vanishSub ω P 0 T)
  have h := wronskian_lemma ω P H hdeg hind G hG S T (fun j hj m hm => hmem j hj m hm)
  rw [hcard] at h
  refine ⟨h.1, ?_⟩
  intro x0 hx0
  rw [Submodule.eq_bot_iff]
  intro lam hlam
  exact h.2 x0 hx0 lam (fun m hm => hlam m (by omega))

end ExpAlpha
end

/- ClaudeLean.Family -/
section
-- Families of functions P_a exp(ω_a x) indexed by an arbitrary finite type; relations among them.


open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
open Classical
set_option linter.unusedSectionVars false

/-- `twist u` as a linear map -/
noncomputable def twistLin (u : K) : K[X] →ₗ[K] K[X] := derivative + u • LinearMap.id

theorem twistLin_apply (u : K) (p : K[X]) : twistLin u p = twist u p := by
  simp [twistLin, twist, Polynomial.smul_eq_C_mul]

theorem iterate_twist_sum (u : K) (m : ℕ) (s : Finset ι) (f : ι → K[X]) :
    (twist u)^[m] (∑ a ∈ s, f a) = ∑ a ∈ s, (twist u)^[m] (f a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, ← twistLin_apply, map_sum]

theorem iterate_twist_C_mul (u c : K) (m : ℕ) (p : K[X]) :
    (twist u)^[m] (C c * p) = C c * (twist u)^[m] p := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih]
    unfold twist
    rw [derivative_C_mul]
    ring

theorem iterate_twist_zero (u : K) (m : ℕ) : (twist u)^[m] (0 : K[X]) = 0 := by
  have h := iterate_twist_C_mul u 0 m (0 : K[X])
  simpa using h

/-- relations among the functions `P_a exp(ω_a x)`: for every exponent `u`,
`∑_{ω_a = u} κ_a P_a = 0` -/
def relSub (ω : ι → K) (P : ι → K[X]) : Submodule K (ι → K) where
  carrier := {κ | ∀ u : K, ∑ a, (if ω a = u then C (κ a) * P a else 0) = 0}
  add_mem' := by
    intro x y hx hy u
    have h : ∀ a, (if ω a = u then C ((x + y) a) * P a else 0)
        = (if ω a = u then C (x a) * P a else 0) + (if ω a = u then C (y a) * P a else 0) := by
      intro a
      split_ifs <;> simp [add_mul]
    simp only [h, Finset.sum_add_distrib, hx u, hy u, add_zero]
  zero_mem' := by
    intro u
    simp
  smul_mem' := by
    intro c x hx u
    have h : ∀ a, (if ω a = u then C ((c • x) a) * P a else 0)
        = C c * (if ω a = u then C (x a) * P a else 0) := by
      intro a
      split_ifs <;> simp [mul_assoc]
    simp only [h, ← Finset.mul_sum, hx u, mul_zero]

/-- combinations vanishing to order `T` at `x0` (general index type) -/
def vanishG (ω : ι → K) (P : ι → K[X]) (x0 : K) (T : ℕ) : Submodule K (ι → K) where
  carrier := {lam | ∀ m < T, ∑ α, lam α * (Q ω P m α).eval x0 = 0}
  add_mem' := by
    intro a b ha hb m hm
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha m hm, hb m hm, add_zero]
  zero_mem' := by
    intro m _
    simp
  smul_mem' := by
    intro c a ha m hm
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ha m hm, mul_zero]

/-- a relation among the functions kills all derivatives, as polynomials -/
theorem sum_C_mul_Q_of_mem_relSub (ω : ι → K) (P : ι → K[X]) (κ : ι → K)
    (hκ : κ ∈ relSub ω P) (m : ℕ) : ∑ a, C (κ a) * Q ω P m a = 0 := by
  have h1 : ∀ a, C (κ a) * Q ω P m a
      = ∑ u ∈ Finset.univ.image ω, (if ω a = u then C (κ a) * Q ω P m a else 0) := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  have h2 : ∀ u : K, ∑ a, (if ω a = u then C (κ a) * Q ω P m a else 0)
      = (twist u)^[m] (∑ a, (if ω a = u then C (κ a) * P a else 0)) := by
    intro u
    rw [iterate_twist_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with h
    · unfold Q
      rw [h, iterate_twist_C_mul]
    · exact (iterate_twist_zero u m).symm
  calc ∑ a, C (κ a) * Q ω P m a
      = ∑ a, ∑ u ∈ Finset.univ.image ω, (if ω a = u then C (κ a) * Q ω P m a else 0) :=
        Finset.sum_congr rfl (fun a _ => h1 a)
    _ = ∑ u ∈ Finset.univ.image ω, ∑ a, (if ω a = u then C (κ a) * Q ω P m a else 0) :=
        Finset.sum_comm
    _ = 0 := by
        apply Finset.sum_eq_zero
        intro u _
        rw [h2 u, hκ u, iterate_twist_zero]

theorem relSub_le_vanishG (ω : ι → K) (P : ι → K[X]) (x0 : K) (T : ℕ) :
    relSub ω P ≤ vanishG ω P x0 T := by
  intro κ hκ m _
  have h := congrArg (Polynomial.eval x0) (sum_C_mul_Q_of_mem_relSub ω P κ hκ m)
  rw [Polynomial.eval_finsetSum] at h
  simpa using h

end ExpAlpha
end

/- ClaudeLean.PSOrder -/
section
-- Order of vanishing at 0 in terms of formal power series; multiplication by exp(s x).



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
open Classical
set_option linter.unusedSectionVars false

theorem E_eq_rescale (w : K) : E w = PowerSeries.rescale w (PowerSeries.exp K) := by
  ext n
  rw [coeff_E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem E_add (a b : K) : E (a + b) = E a * E b := by
  rw [E_eq_rescale, E_eq_rescale, E_eq_rescale]
  exact (PowerSeries.exp_mul_exp_eq_exp_add a b).symm

/-- a combination vanishes to order `T` at `0` iff `X^T` divides its power series -/
theorem mem_vanishG_iff_dvd (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (T : ℕ) :
    lam ∈ vanishG ω P 0 T ↔ PowerSeries.X ^ T ∣ gps ω P lam 0 := by
  constructor
  · intro h
    have h1 := X_pow_dvd_gps ω P lam T (fun m hm => by
      have h2 := h m hm
      simpa only [Polynomial.coeff_zero_eq_eval_zero] using h2) 0
    rwa [Nat.sub_zero] at h1
  · intro h m hm
    have h0 := PowerSeries.X_pow_dvd_iff.mp h m hm
    have h1 := coeff_gps ω P lam m 0
    rw [h0, zero_mul, zero_add, coeff_zero_gps] at h1
    simp only [Polynomial.coeff_zero_eq_eval_zero] at h1
    exact h1.symm

theorem gps_shift (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (s : K) :
    gps (fun a => ω a + s) P lam 0 = gps ω P lam 0 * E s := by
  unfold gps fps
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Q_zero]
  rw [E_add, smul_mul_assoc, mul_assoc]

/-- multiplying all functions by `exp (s x)` does not lower the order of vanishing at `0` -/
theorem vanishG_shift (ω : ι → K) (P : ι → K[X]) (s : K) (T : ℕ) (lam : ι → K)
    (h : lam ∈ vanishG ω P 0 T) : lam ∈ vanishG (fun a => ω a + s) P 0 T := by
  rw [mem_vanishG_iff_dvd] at h ⊢
  rw [gps_shift]
  exact Dvd.dvd.mul_right h _

end ExpAlpha
end

/- ClaudeLean.Complement -/
section
-- Every subspace of K^ι has a complement spanned by coordinate vectors.

open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
open Classical

/-- no nonzero element of `N` is supported on `s` -/
def CoordIndep (N : Submodule K (ι → K)) (s : Finset ι) : Prop :=
  ∀ κ ∈ N, (∀ a, a ∉ s → κ a = 0) → κ = 0

theorem exists_coord_complement (N : Submodule K (ι → K)) :
    ∃ s : Finset ι, CoordIndep N s ∧
      (∀ κ : ι → K, ∃ κ' ∈ N, ∀ a, a ∉ s → κ a = κ' a) ∧
      s.card + finrank K N = Fintype.card ι := by
  have hP0 : CoordIndep N ∅ := by
    intro κ _ h
    funext a
    exact h a (Finset.notMem_empty a)
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (CoordIndep N)) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP0⟩⟩
  have hPs : CoordIndep N s := (Finset.mem_filter.mp hs).2
  have hν : ∀ a, a ∉ s → ∃ ν ∈ N, (∀ b, b ∉ s → b ≠ a → ν b = 0) ∧ ν a ≠ 0 := by
    intro a ha
    have hnot : ¬ CoordIndep N (insert a s) := by
      intro hPi
      have h1 := hmax (insert a s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
      rw [Finset.card_insert_of_notMem ha] at h1
      omega
    by_contra hcon
    apply hnot
    intro κ hκ hsupp
    by_contra hκ0
    apply hcon
    refine ⟨κ, hκ, ?_, ?_⟩
    · intro b hb hba
      exact hsupp b (fun h => (Finset.mem_insert.mp h).elim hba hb)
    · intro hκa
      apply hκ0
      apply hPs κ hκ
      intro b hb
      by_cases hba : b = a
      · rw [hba]
        exact hκa
      · exact hsupp b (fun h => (Finset.mem_insert.mp h).elim hba hb)
  choose! ν hνN hνsupp hνa using hν
  have hsurj : ∀ κ : ι → K, ∃ κ' ∈ N, ∀ a, a ∉ s → κ a = κ' a := by
    intro κ
    refine ⟨∑ a ∈ sᶜ, (κ a / ν a a) • ν a, ?_, ?_⟩
    · exact Submodule.sum_mem _
        (fun a ha => Submodule.smul_mem _ _ (hνN a (Finset.mem_compl.mp ha)))
    · intro b hb
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp only [Pi.smul_apply, smul_eq_mul]
        have h0 := hνa b hb
        field_simp
      · intro a ha hab
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hνsupp a (Finset.mem_compl.mp ha) b hb (Ne.symm hab), mul_zero]
      · intro hb'
        exact absurd (Finset.mem_compl.mpr hb) hb'
  refine ⟨s, hPs, hsurj, ?_⟩
  let ρ : N →ₗ[K] ((sᶜ : Finset ι) → K) :=
    { toFun := fun x a => (x : ι → K) a
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
  have hinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    apply hPs x.1 x.2
    intro a ha
    exact congrFun hx ⟨a, Finset.mem_compl.mpr ha⟩
  have hsur : Function.Surjective ρ := by
    intro c
    obtain ⟨κ', hκ', h⟩ := hsurj (fun a => if ha : a ∈ sᶜ then c ⟨a, ha⟩ else 0)
    refine ⟨⟨κ', hκ'⟩, ?_⟩
    funext a
    have h1 := h a.1 (Finset.mem_compl.mp a.2)
    rw [dif_pos a.2] at h1
    exact h1.symm
  have hfin := (LinearEquiv.ofBijective ρ ⟨hinj, hsur⟩).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl] at hfin
  have hle := Finset.card_le_univ s
  omega

end ExpAlpha
end

/- ClaudeLean.WronskianGen -/
section
-- The Wronskian lemma for families that may be linearly dependent.



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
open Classical
set_option linter.unusedSectionVars false

theorem sum_eq_sum_fin {M : Type*} [AddCommMonoid M] {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s)
    (f : ι → M) (hf : ∀ a, a ∉ s → f a = 0) : ∑ a, f a = ∑ j, f (σ j) := by
  have h1 : ∑ a ∈ s, f a = ∑ a, f a :=
    Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => hf a ha)
  rw [← h1, ← Finset.sum_coe_sort s f]
  exact (Equiv.sum_comp σ (fun x : s => f x)).symm

/-- extension by zero from `s ≃ Fin d` to `ι` -/
noncomputable def extL {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) : (Fin d → K) →ₗ[K] (ι → K) where
  toFun lam a := if h : a ∈ s then lam (σ.symm ⟨a, h⟩) else 0
  map_add' := by
    intro x y
    funext a
    by_cases h : a ∈ s <;> simp [h]
  map_smul' := by
    intro c x
    funext a
    by_cases h : a ∈ s <;> simp [h]

theorem extL_apply_notMem {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) (lam : Fin d → K) (a : ι)
    (ha : a ∉ s) : extL s σ lam a = 0 := by
  show (if h : a ∈ s then lam (σ.symm ⟨a, h⟩) else 0) = 0
  rw [dif_neg ha]

theorem extL_apply_mem {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) (lam : Fin d → K) (j : Fin d) :
    extL s σ lam (σ j) = lam j := by
  have h : ((σ j : s) : ι) ∈ s := (σ j).2
  show (if h : ((σ j : s) : ι) ∈ s then lam (σ.symm ⟨_, h⟩) else 0) = lam j
  rw [dif_pos h]
  exact congrArg lam (σ.symm_apply_apply j)

theorem extL_comp {d : ℕ} (s : Finset ι) (σ : Fin d ≃ s) (μ : ι → K)
    (hμ : ∀ a, a ∉ s → μ a = 0) : extL s σ (fun j => μ (σ j)) = μ := by
  funext a
  by_cases h : a ∈ s
  · show (if h : a ∈ s then (fun j => μ (σ j)) (σ.symm ⟨a, h⟩) else 0) = μ a
    rw [dif_pos h]
    show μ (σ (σ.symm ⟨a, h⟩)) = μ a
    rw [Equiv.apply_symm_apply]
  · rw [extL_apply_notMem s σ _ a h, hμ a h]

theorem Q_comp_index {κ : Type*} (ω : ι → K) (P : ι → K[X]) (f : κ → ι) (m : ℕ) (j : κ) :
    Q (fun j => ω (f j)) (fun j => P (f j)) m j = Q ω P m (f j) := rfl

theorem extL_mem_vanishG {d : ℕ} (ω : ι → K) (P : ι → K[X]) (s : Finset ι) (σ : Fin d ≃ s)
    (x0 : K) (T : ℕ) (lam' : Fin d → K) :
    extL s σ lam' ∈ vanishG ω P x0 T ↔ lam' ∈ vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) x0 T := by
  constructor
  · intro h m hm
    have h1 := h m hm
    have h2 := sum_eq_sum_fin s σ (fun a => extL s σ lam' a * (Q ω P m a).eval x0) (by
      intro a ha
      rw [extL_apply_notMem s σ lam' a ha, zero_mul])
    rw [h2] at h1
    simp only [extL_apply_mem] at h1
    simpa only [Q_comp_index] using h1
  · intro h m hm
    have h1 := h m hm
    simp only [Q_comp_index] at h1
    have h2 := sum_eq_sum_fin s σ (fun a => extL s σ lam' a * (Q ω P m a).eval x0) (by
      intro a ha
      rw [extL_apply_notMem s σ lam' a ha, zero_mul])
    rw [h2]
    simpa only [extL_apply_mem] using h1

/-- **Lemma 3.4 for arbitrary families.**  `d` = number of independent functions,
`e` = number of independent combinations vanishing to order `T` at `0`, modulo relations. -/
theorem wronskian_lemma_gen (ω : ι → K) (P : ι → K[X]) (H : ℕ)
    (hdeg : ∀ a, (P a).natDegree ≤ H) (T d e : ℕ)
    (hd : d + finrank K (relSub ω P) = Fintype.card ι)
    (he : e + finrank K (relSub ω P) = finrank K (vanishG ω P 0 T)) :
    e * (T - (d - 1)) ≤ d * H ∧
    ∀ x0 : K, x0 ≠ 0 →
      vanishG ω P x0 (d * H - e * (T - (d - 1)) + (d - 1) + 1) ≤ relSub ω P := by
  obtain ⟨s, hind, hsurj, hcard⟩ := exists_coord_complement (relSub ω P)
  have hsd : Fintype.card s = d := by
    rw [Fintype.card_coe]
    omega
  let σ : Fin d ≃ s := (Fintype.equivFinOfCardEq hsd).symm
  have hind' : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω (σ α) = ω (σ β)) →
      ∑ α, C (κ α) * P (σ α) = 0 → κ = 0 := by
    intro κ hcl hsum
    have hmem : extL s σ κ ∈ relSub ω P := by
      intro u
      have h2 := sum_eq_sum_fin s σ (fun a => if ω a = u then C (extL s σ κ a) * P a else 0) (by
        intro a ha
        rw [extL_apply_notMem s σ κ a ha]
        simp)
      rw [h2]
      simp only [extL_apply_mem]
      by_cases hex : ∃ j0, κ j0 ≠ 0 ∧ ω (σ j0) = u
      · obtain ⟨j0, hj0, hu⟩ := hex
        refine Eq.trans ?_ hsum
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : κ j = 0
        · simp [hj]
        · rw [if_pos ((hcl j j0 hj hj0).trans hu)]
      · apply Finset.sum_eq_zero
        intro j _
        by_cases hj : ω (σ j) = u
        · have hκj : κ j = 0 := by
            by_contra h
            exact hex ⟨j, h, hj⟩
          simp [hκj]
        · rw [if_neg hj]
    have h0 := hind _ hmem (fun a ha => extL_apply_notMem s σ κ a ha)
    funext j
    have h3 := congrFun h0 (σ j)
    rw [extL_apply_mem] at h3
    exact h3
  have hsub := wronskian_lemma_sub (fun j => ω (σ j)) (fun j => P (σ j)) H
    (fun j => hdeg (σ j)) hind' T
  have hdecomp : ∀ (x0 : K) (T' : ℕ) (lam : ι → K), lam ∈ vanishG ω P x0 T' →
      ∃ κ' ∈ relSub ω P, ∃ lam' ∈ vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) x0 T', lam = κ' + extL s σ lam' := by
    intro x0 T' lam hlam
    obtain ⟨κ', hκ', hag⟩ := hsurj lam
    have hμ : lam - κ' ∈ vanishG ω P x0 T' :=
      Submodule.sub_mem _ hlam (relSub_le_vanishG ω P x0 T' hκ')
    have hsupp : ∀ a, a ∉ s → (lam - κ') a = 0 := fun a ha => by
      rw [Pi.sub_apply, hag a ha, sub_self]
    have hext : extL s σ (fun j => (lam - κ') (σ j)) = lam - κ' := extL_comp s σ _ hsupp
    refine ⟨κ', hκ', fun j => (lam - κ') (σ j), ?_, ?_⟩
    · rw [← extL_mem_vanishG, hext]
      exact hμ
    · rw [hext]
      abel
  have hee : e ≤ finrank K (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T) := by
    have hle : vanishG ω P 0 T ≤ relSub ω P ⊔ (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T).map (extL s σ) := by
      intro lam hlam
      obtain ⟨κ', hκ', lam', hlam', rfl⟩ := hdecomp 0 T lam hlam
      exact Submodule.add_mem_sup hκ' (Submodule.mem_map_of_mem hlam')
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (relSub ω P)
      ((vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T).map (extL s σ))
    have h3 := Submodule.finrank_map_le (extL s σ) (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T)
    omega
  obtain ⟨ha, hb⟩ := hsub
  have hmul := Nat.mul_le_mul_right (T - (d - 1)) hee
  refine ⟨le_trans hmul ha, ?_⟩
  intro x0 hx0 lam hlam
  obtain ⟨κ', hκ', lam', hlam', rfl⟩ := hdecomp x0 _ lam hlam
  have hbot := hb x0 hx0
  have hlam0 : lam' = 0 := by
    have hmem : lam' ∈ vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) x0
        (d * H - finrank K (vanishSub (fun j => ω (σ j)) (fun j => P (σ j)) 0 T) * (T - (d - 1)) + (d - 1) + 1) := by
      intro m hm
      apply hlam' m
      omega
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem
  rw [hlam0, map_zero, add_zero]
  exact hκ'

end ExpAlpha
end

/- ClaudeLean.PSRel -/
section
-- Relations among the functions <-> vanishing of the power series; exponentials are independent.



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
open Classical
set_option linter.unusedSectionVars false

theorem gps_zero_eq (ω : ι → K) (P : ι → K[X]) (lam : ι → K) :
    gps ω P lam 0 = ∑ a, lam a • ((P a : PowerSeries K) * E (ω a)) := rfl

theorem gps_eq_zero_of_mem_relSub (ω : ι → K) (P : ι → K[X]) (κ : ι → K)
    (hκ : κ ∈ relSub ω P) : gps ω P κ 0 = 0 := by
  ext n
  have h := (mem_vanishG_iff_dvd ω P κ (n + 1)).mp (relSub_le_vanishG ω P 0 (n + 1) hκ)
  have h1 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rw [h1, map_zero]

/-- a combination whose power series is zero is a relation among the functions -/
theorem mem_relSub_of_gps_eq_zero (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (H : ℕ)
    (hdeg : ∀ a, (P a).natDegree ≤ H) (h : gps ω P lam 0 = 0) : lam ∈ relSub ω P := by
  have hNle := Submodule.finrank_le (relSub ω P)
  rw [Module.finrank_fintype_fun_eq_card] at hNle
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card ι - finrank K (relSub ω P) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = d * H + d + 1 := ⟨_, rfl⟩
  have hall : lam ∈ vanishG ω P 0 T := by
    rw [mem_vanishG_iff_dvd, h]
    exact dvd_zero _
  have hle := relSub_le_vanishG ω P 0 T
  have hfin := Submodule.finrank_mono hle
  have hgen := (wronskian_lemma_gen ω P H hdeg T d
    (finrank K (vanishG ω P 0 T) - finrank K (relSub ω P)) (by omega) (by omega)).1
  have he0 : finrank K (vanishG ω P 0 T) - finrank K (relSub ω P) = 0 := by
    by_contra hne
    have h1 : 1 ≤ finrank K (vanishG ω P 0 T) - finrank K (relSub ω P) :=
      Nat.one_le_iff_ne_zero.mpr hne
    have h2 := Nat.mul_le_mul_right (T - (d - 1)) h1
    omega
  have heq : relSub ω P = vanishG ω P 0 T :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]
  exact hall

/-- `lam ↦ gps ω P lam 0` as a linear map -/
noncomputable def gpsL (ω : ι → K) (P : ι → K[X]) : (ι → K) →ₗ[K] PowerSeries K :=
  ∑ a, (LinearMap.proj a : (ι → K) →ₗ[K] K).smulRight ((P a : PowerSeries K) * E (ω a))

theorem gpsL_apply (ω : ι → K) (P : ι → K[X]) (lam : ι → K) :
    gpsL ω P lam = gps ω P lam 0 := by
  rw [gps_zero_eq]
  simp [gpsL, LinearMap.sum_apply]

/-- the formal exponentials `exp (s x)`, `s` in a finite set, are linearly independent -/
theorem eq_zero_of_sum_smul_E (S : Finset K) (t : S → K)
    (h : ∑ s : S, t s • E (s : K) = 0) : t = 0 := by
  have hmem : t ∈ relSub (fun s : S => (s : K)) (fun _ => (1 : K[X])) := by
    apply mem_relSub_of_gps_eq_zero _ _ t 0 (fun _ => by simp)
    rw [gps_zero_eq]
    simpa using h
  funext s0
  have h1 := hmem (s0 : K)
  rw [Finset.sum_eq_single s0] at h1
  · simpa using h1
  · intro s _ hne
    rw [if_neg (fun h => hne (Subtype.ext h))]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ExpAlpha
end

/- ClaudeLean.Prop311 -/
section
-- Paper, Proposition 3.11: the counting inequality behind the independence of the Q_i.


open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- `v ↦ ∑ v_i Q_i` -/
noncomputable def QL (Qp : Fin n → K[X]) : (Fin n → K) →ₗ[K] K[X] :=
  ∑ i, (LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight (Qp i)

theorem QL_apply (Qp : Fin n → K[X]) (v : Fin n → K) : QL Qp v = ∑ i, v i • Qp i := by
  simp [QL, LinearMap.sum_apply]

/-- family 1: the functions `Q_i exp(b_β x)` (so `R = ∑ c_{iβ} Q_i exp(b_β x)`) -/
def om1 (n : ℕ) (b : 𝔅 → K) : Fin n × 𝔅 → K := fun p => b p.2
def P1 (𝔅 : Type*) (Qp : Fin n → K[X]) : Fin n × 𝔅 → K[X] := fun p => Qp p.1
def c1 (c : Fin n → 𝔅 → K) : Fin n × 𝔅 → K := fun p => c p.1 p.2

/-- family 2: the functions `Q_i exp(s x)`, `s ∈ S2` -/
def om2 (n : ℕ) (S2 : Finset K) : Fin n × S2 → K := fun p => (p.2 : K)
def P2 (Qp : Fin n → K[X]) (S2 : Finset K) : Fin n × S2 → K[X] := fun p => Qp p.1

/-- the coefficients of `R exp(s x)` in family 2 -/
noncomputable def lamS (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (S2 : Finset K) (s : K) :
    Fin n × S2 → K :=
  fun p => ∑ β, if b β + s = (p.2 : K) then c p.1 β else 0

theorem gps_lamS (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Qp : Fin n → K[X]) (S2 : Finset K) (s : K)
    (hs : ∀ β, b β + s ∈ S2) :
    gps (om2 n S2) (P2 Qp S2) (lamS b c S2 s) 0 = gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 * E s := by
  have hL : gps (om2 n S2) (P2 Qp S2) (lamS b c S2 s) 0
      = ∑ i, ∑ β, c i β • ((Qp i : PowerSeries K) * E (b β + s)) := by
    rw [gps_zero_eq, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : ∀ s2 : S2, lamS b c S2 s (i, s2) •
          ((P2 Qp S2 (i, s2) : PowerSeries K) * E (om2 n S2 (i, s2)))
        = ∑ β, (if b β + s = (s2 : K) then c i β else 0) •
            ((Qp i : PowerSeries K) * E (s2 : K)) := by
      intro s2
      show (∑ β, if b β + s = (s2 : K) then c i β else 0) •
          ((Qp i : PowerSeries K) * E (s2 : K)) = _
      rw [Finset.sum_smul]
    rw [Finset.sum_congr rfl (fun s2 _ => h1 s2), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_eq_single (⟨b β + s, hs β⟩ : S2)]
    · rw [if_pos (show b β + s = ((⟨b β + s, hs β⟩ : S2) : K) from rfl)]
    · intro s2 _ hne
      rw [if_neg (fun h => hne (Subtype.ext h.symm)), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hRr : gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 * E s
      = ∑ i, ∑ β, c i β • ((Qp i : PowerSeries K) * E (b β + s)) := by
    rw [gps_zero_eq, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro β _
    show c i β • ((Qp i : PowerSeries K) * E (b β)) * E s = _
    rw [E_add, smul_mul_assoc, mul_assoc]
  rw [hL, hRr]

theorem gps_c1_ne_zero (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0)
    (Qp : Fin n → K[X]) (H : ℕ) (hdeg : ∀ i, (Qp i).natDegree ≤ H) (hQ : Qp ≠ 0) :
    gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 ≠ 0 := by
  intro h0
  have hmem := mem_relSub_of_gps_eq_zero (om1 n b) (P1 𝔅 Qp) (c1 c) H (fun p => hdeg p.1) h0
  apply hQ
  have h1 : ∀ β0, ∑ i, C (c i β0) * Qp i = 0 := by
    intro β0
    have h2 := hmem (b β0)
    rw [Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single β0]
    · exact if_pos rfl
    · intro β _ hne
      exact if_neg (fun h => hne (hb h))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h3 : ∀ j : ℕ, (fun i => (Qp i).coeff j) = 0 := by
    intro j
    apply hc
    intro β
    have h4 := congrArg (fun p : K[X] => p.coeff j) (h1 β)
    simp [Polynomial.coeff_C_mul] at h4
    refine Eq.trans ?_ h4
    apply Finset.sum_congr rfl
    intro i _
    ring
  funext i
  apply Polynomial.ext
  intro j
  have h5 := congrFun (h3 j) i
  simpa using h5

/-- **Proposition 3.11, counting form.**  `R = ∑_{i,β} c_{iβ} Q_i exp(b_β x)` vanishes to order `T`
at `0`, the `Q_i` have degree `≤ H` and span a space of dimension `l`, and `b_β + S1 ⊂ S2`.
Then `|S1| (T - (l |S2| - 1)) ≤ l |S2| H`. -/
theorem prop311_ineq (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0)
    (Qp : Fin n → K[X]) (H : ℕ) (hdeg : ∀ i, (Qp i).natDegree ≤ H) (hQ : Qp ≠ 0) (T : ℕ)
    (hR : c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T)
    (S1 S2 : Finset K) (hS : ∀ s ∈ S1, ∀ β, b β + s ∈ S2) :
    S1.card * (T - (finrank K (LinearMap.range (QL Qp)) * S2.card - 1))
      ≤ finrank K (LinearMap.range (QL Qp)) * S2.card * H := by
  have hdeg2 : ∀ p : Fin n × S2, (P2 Qp S2 p).natDegree ≤ H := fun p => hdeg p.1
  have hRps := gps_c1_ne_zero b hb c hc Qp H hdeg hQ
  have hRdvd : PowerSeries.X ^ T ∣ gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 :=
    (mem_vanishG_iff_dvd _ _ _ _).mp hR
  have hlamV : ∀ s ∈ S1, lamS b c S2 s ∈ vanishG (om2 n S2) (P2 Qp S2) 0 T := by
    intro s hs
    rw [mem_vanishG_iff_dvd, gps_lamS b c Qp S2 s (hS s hs)]
    exact Dvd.dvd.mul_right hRdvd _
  let θ : (S1 → K) →ₗ[K] (Fin n × S2 → K) :=
    ∑ s : S1, (LinearMap.proj s : (S1 → K) →ₗ[K] K).smulRight (lamS b c S2 (s : K))
  have hθ : ∀ t, θ t = ∑ s : S1, t s • lamS b c S2 (s : K) := by
    intro t
    simp [θ, LinearMap.sum_apply]
  have hθV : ∀ t, θ t ∈ vanishG (om2 n S2) (P2 Qp S2) 0 T := by
    intro t
    rw [hθ]
    exact Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (hlamV s s.2))
  have hθgps : ∀ t, gps (om2 n S2) (P2 Qp S2) (θ t) 0
      = gps (om1 n b) (P1 𝔅 Qp) (c1 c) 0 * ∑ s : S1, t s • E (s : K) := by
    intro t
    rw [← gpsL_apply, hθ, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul, gpsL_apply, gps_lamS b c Qp S2 s (hS s s.2), mul_smul_comm]
  have hθN : ∀ t, θ t ∈ relSub (om2 n S2) (P2 Qp S2) → t = 0 := by
    intro t ht
    have h1 := gps_eq_zero_of_mem_relSub _ _ _ ht
    rw [hθgps] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hRps
    · exact eq_zero_of_sum_smul_E S1 t h2
  have hθinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    apply hθN
    rw [ht]
    exact Submodule.zero_mem _
  have hinf : relSub (om2 n S2) (P2 Qp S2) ⊓ LinearMap.range θ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxN, ⟨t, rfl⟩⟩
    rw [hθN t hxN, map_zero]
  have hsup : relSub (om2 n S2) (P2 Qp S2) ⊔ LinearMap.range θ
      ≤ vanishG (om2 n S2) (P2 Qp S2) 0 T :=
    sup_le (relSub_le_vanishG _ _ 0 T) (by
      rintro x ⟨t, rfl⟩
      exact hθV t)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (relSub (om2 n S2) (P2 Qp S2))
    (LinearMap.range θ)
  have hbot : finrank K ↥(⊥ : Submodule K (Fin n × S2 → K)) = 0 := by simp
  rw [hinf, hbot, add_zero, LinearMap.finrank_range_of_inj hθinj,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := Submodule.finrank_mono hsup
  -- lower bound for the dimension of the relations
  have hrank := LinearMap.finrank_range_add_finrank_ker (QL Qp)
  rw [Module.finrank_fin_fun] at hrank
  let Φ : (S2 → LinearMap.ker (QL Qp)) →ₗ[K] (Fin n × S2 → K) :=
    { toFun := fun ρ p => (ρ p.2 : Fin n → K) p.1
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }
  have hΦN : ∀ ρ, Φ ρ ∈ relSub (om2 n S2) (P2 Qp S2) := by
    intro ρ u
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro s2 _
    by_cases hu : (s2 : K) = u
    · have h3 : QL Qp (ρ s2 : Fin n → K) = 0 := LinearMap.mem_ker.mp (ρ s2).2
      rw [QL_apply] at h3
      refine Eq.trans ?_ h3
      apply Finset.sum_congr rfl
      intro i _
      show (if (s2 : K) = u then C ((ρ s2 : Fin n → K) i) * Qp i else 0) = _
      rw [if_pos hu, Polynomial.smul_eq_C_mul]
    · apply Finset.sum_eq_zero
      intro i _
      exact if_neg hu
  have hΦinj : Function.Injective
      (LinearMap.codRestrict (relSub (om2 n S2) (P2 Qp S2)) Φ hΦN) := by
    intro x y hxy
    have h3 : Φ x = Φ y := congrArg Subtype.val hxy
    funext s2
    apply Subtype.ext
    funext i
    exact congrFun h3 (i, s2)
  have h4 := LinearMap.finrank_le_finrank_of_injective hΦinj
  rw [Module.finrank_pi_fintype] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h4
  have hcard : Fintype.card (Fin n × S2) = n * S2.card := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  have hNle := Submodule.finrank_le (relSub (om2 n S2) (P2 Qp S2))
  rw [Module.finrank_fintype_fun_eq_card, hcard] at hNle
  have hgen := (wronskian_lemma_gen (om2 n S2) (P2 Qp S2) H hdeg2 T
    (n * S2.card - finrank K (relSub (om2 n S2) (P2 Qp S2)))
    (finrank K (vanishG (om2 n S2) (P2 Qp S2) 0 T) - finrank K (relSub (om2 n S2) (P2 Qp S2)))
    (by rw [hcard]; omega) (by omega)).1
  have e0 : (finrank K (LinearMap.range (QL Qp)) + finrank K (LinearMap.ker (QL Qp))) * S2.card
      = n * S2.card := by
    rw [hrank]
  have e1 : n * S2.card = finrank K (LinearMap.range (QL Qp)) * S2.card
      + S2.card * finrank K (LinearMap.ker (QL Qp)) := by
    rw [← e0]
    ring
  calc S1.card * (T - (finrank K (LinearMap.range (QL Qp)) * S2.card - 1))
      ≤ (finrank K (vanishG (om2 n S2) (P2 Qp S2) 0 T)
          - finrank K (relSub (om2 n S2) (P2 Qp S2)))
        * (T - (n * S2.card - finrank K (relSub (om2 n S2) (P2 Qp S2)) - 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (n * S2.card - finrank K (relSub (om2 n S2) (P2 Qp S2))) * H := hgen
    _ ≤ finrank K (LinearMap.range (QL Qp)) * S2.card * H :=
        Nat.mul_le_mul_right H (by omega)

end ExpAlpha
end

/- ClaudeLean.FinrankPos -/
section
open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_pos_of_mem (S : Submodule K V) (v : V) (hv : v ∈ S) (h0 : v ≠ 0) :
    0 < finrank K S :=
  Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩

theorem cross_of_div_le (a b c d : ℚ) (hc : 0 < c) (hd : 0 < d) (h : a / c ≤ b / d) :
    a * d ≤ b * c := by
  have e1 : a / c * c = a := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  have e2 : b / d * d = b := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) hd.le
  calc a * d = a / c * c * d := by rw [e1]
    _ ≤ b / d * c * d := h1
    _ = b / d * d * c := by ring
    _ = b * c := by rw [e2]

theorem le_div_mul_of_cross (a b c d : ℚ) (hd : 0 < d) (h : a * d ≤ b * c) : a ≤ b / d * c := by
  have e2 : b / d * d = b := by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  have h1 : a * d ≤ b / d * c * d := by
    calc a * d ≤ b * c := h
      _ = b / d * d * c := by rw [e2]
      _ = b / d * c * d := by ring
  exact le_of_mul_le_mul_right h1 hd

end ExpAlpha
end

/- ClaudeLean.Graded -/
section
-- The concrete graded system (paper, Section 3.3) and Proposition 3.12.



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- exponents: the function at position `(i,w)` is `P_(i,w)(x) exp(-w x)` -/
def omG (n : ℕ) (Ω : Finset K) : Fin n × Ω → K := fun p => -(p.2 : K)

/-- matrix of the system: `L_A = ∑_{i,β,w : b_β + w = A} c_{iβ} P_(i,w) exp(-w x)` -/
noncomputable def CmG (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K) :
    Matrix Γ (Fin n × Ω) K :=
  fun A p => ∑ β, if b β + (p.2 : K) = (A : K) then c p.1 β else 0

/-- `Q^(k)_i = ∑_w w^k P_(i,w)` -/
noncomputable def Qk (Ω : Finset K) (P : Fin n × Ω → K[X]) (k : ℕ) : Fin n → K[X] :=
  fun i => ∑ w : Ω, C ((w : K) ^ k) * P (i, w)

theorem coe_Qk (Ω : Finset K) (P : Fin n × Ω → K[X]) (k : ℕ) (i : Fin n) :
    ((Qk Ω P k i : K[X]) : PowerSeries K) = ∑ w : Ω, (w : K) ^ k • (P (i, w) : PowerSeries K) := by
  ext j
  simp [Qk, Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    PowerSeries.coeff_smul]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Polynomial.C_pow, Polynomial.coeff_C_mul]

theorem Lps_term (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K) (P : Fin n × Ω → K[X])
    (k : ℕ) (A : Γ) :
    (A : K) ^ k • (gps (omG n Ω) P (fun p => CmG b c Ω Γ A p) 0 * E (A : K))
      = ∑ i, ∑ w : Ω, ∑ β, if b β + (w : K) = (A : K) then
          ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β)) else 0 := by
  rw [gps_zero_eq, Fintype.sum_prod_type, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  show (A : K) ^ k • ((∑ β, if b β + (w : K) = (A : K) then c i β else 0) •
      ((P (i, w) : PowerSeries K) * E (-(w : K))) * E (A : K)) = _
  rw [Finset.sum_smul, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with h
  · rw [← h, smul_mul_assoc, mul_assoc, ← E_add, smul_smul]
    have e : -(w : K) + (b β + (w : K)) = b β := by ring
    rw [e]
  · rw [zero_smul, zero_mul, smul_zero]

theorem Lps_sum (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (k : ℕ) :
    ∑ A : Γ, (A : K) ^ k • (gps (omG n Ω) P (fun p => CmG b c Ω Γ A p) 0 * E (A : K))
      = ∑ i, ∑ w : Ω, ∑ β,
          ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β)) := by
  rw [Finset.sum_congr rfl (fun A _ => Lps_term b c Ω Γ P k A)]
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl
  intro w _
  refine Finset.sum_comm.trans ?_
  apply Finset.sum_congr rfl
  intro β _
  rw [Finset.sum_eq_single (⟨b β + (w : K), hΩ _ w.2 β⟩ : Γ)]
  · exact if_pos rfl
  · intro A _ hne
    exact if_neg (fun h => hne (Subtype.ext h.symm))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem binom_sum (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω : Finset K) (P : Fin n × Ω → K[X])
    (k : ℕ) :
    ∑ i, ∑ w : Ω, ∑ β, ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β))
      = ∑ m ∈ Finset.range (k + 1), ∑ i, ∑ β,
          ((b β) ^ (k - m) * (k.choose m : K) * c i β) •
            ((Qk Ω P m i : PowerSeries K) * E (b β)) := by
  have hL : ∀ (i : Fin n) (w : Ω) (β : 𝔅),
      ((b β + (w : K)) ^ k * c i β) • ((P (i, w) : PowerSeries K) * E (b β))
        = ∑ m ∈ Finset.range (k + 1), ((b β) ^ (k - m) * (k.choose m : K) * c i β * (w : K) ^ m) •
            ((P (i, w) : PowerSeries K) * E (b β)) := by
    intro i w β
    have e : (b β + (w : K)) ^ k * c i β
        = ∑ m ∈ Finset.range (k + 1), (b β) ^ (k - m) * (k.choose m : K) * c i β * (w : K) ^ m := by
      rw [show b β + (w : K) = (w : K) + b β from add_comm _ _, add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [e, Finset.sum_smul]
  have hR : ∀ (m : ℕ) (i : Fin n) (β : 𝔅),
      ((b β) ^ (k - m) * (k.choose m : K) * c i β) • ((Qk Ω P m i : PowerSeries K) * E (b β))
        = ∑ w : Ω, ((b β) ^ (k - m) * (k.choose m : K) * c i β * (w : K) ^ m) •
            ((P (i, w) : PowerSeries K) * E (b β)) := by
    intro m i β
    rw [coe_Qk, Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [smul_mul_assoc, smul_smul]
  simp only [hL, hR]
  refine Eq.trans ?_ Finset.sum_comm
  apply Finset.sum_congr rfl
  intro i _
  refine Eq.trans Finset.sum_comm ?_
  refine Eq.trans ?_ Finset.sum_comm
  apply Finset.sum_congr rfl
  intro β _
  exact Finset.sum_comm

/-- for the least `k` with `Q^(k) ≠ 0`:  `∑_A A^k L_A exp(A x) = ∑_i Q^(k)_i f_i` -/
theorem sum_pow_Lps (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (k : ℕ)
    (hmin : ∀ m < k, Qk Ω P m = 0) :
    ∑ A : Γ, (A : K) ^ k • (gps (omG n Ω) P (fun p => CmG b c Ω Γ A p) 0 * E (A : K))
      = gps (om1 n b) (P1 𝔅 (Qk Ω P k)) (c1 c) 0 := by
  have h0 : ∀ m ∈ Finset.range k, (∑ i, ∑ β, ((b β) ^ (k - m) * (k.choose m : K) * c i β) •
      ((Qk Ω P m i : PowerSeries K) * E (b β))) = 0 := by
    intro m hm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro β _
    rw [congrFun (hmin m (Finset.mem_range.mp hm)) i]
    simp
  rw [Lps_sum b c Ω Γ hΩ P k, binom_sum b c Ω P k, Finset.sum_range_succ,
    Finset.sum_eq_zero h0, zero_add, gps_zero_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro β _
  show (b β ^ (k - k) * (k.choose k : K) * c i β) • ((Qk Ω P k i : PowerSeries K) * E (b β))
    = c i β • ((Qk Ω P k i : PowerSeries K) * E (b β))
  rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]

/-- if all `Q^(k)` vanish then `P = 0` -/
theorem P_eq_zero_of_Qk (Ω : Finset K) (P : Fin n × Ω → K[X]) (hall : ∀ m, Qk Ω P m = 0) :
    P = 0 := by
  funext p
  obtain ⟨i, w0⟩ := p
  apply Polynomial.ext
  intro j
  have h : ∑ w : Ω, ((P (i, w)).coeff j) • E (w : K) = 0 := by
    ext m
    have hq := congrArg (fun q : K[X] => q.coeff j) (congrFun (hall m) i)
    simp only [Qk, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero,
      Pi.zero_apply] at hq
    rw [map_sum, map_zero]
    have e : ∀ w : Ω, PowerSeries.coeff m (((P (i, w)).coeff j) • E (w : K))
        = ((w : K) ^ m * (P (i, w)).coeff j) / (m.factorial : K) := by
      intro w
      simp only [PowerSeries.coeff_smul, coeff_E, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun w _ => e w), ← Finset.sum_div, hq, zero_div]
  have h2 := congrFun (eq_zero_of_sum_smul_E Ω (fun w => (P (i, w)).coeff j) h) w0
  simpa using h2

/-- **Proposition 3.12** (algebraic form).  In the graded system, suppose the forms `L_A` vanish
to order `T` at `0`, the conclusion of Proposition 3.11 holds for this `T`, and the core zero
estimate holds at `x0` with order `M0`.  If `u` is orthogonal to all the vectors
`(P_i^<m>(x0))_i`, `m < M0`, then `u = 0`. -/
theorem zero_estimate_graded (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (H : ℕ)
    (hdeg : ∀ p, (P p).natDegree ≤ H) (hP : P ≠ 0) (T : ℕ)
    (hrows : ∀ A : Γ, (fun p => CmG b c Ω Γ A p) ∈ vanishG (omG n Ω) P 0 T)
    (hindep : ∀ Qp : Fin n → K[X], (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 →
      c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T → finrank K (LinearMap.range (QL Qp)) = n)
    (x0 : K) (M0 : ℕ) (hzero : vanishG (omG n Ω) P x0 M0 ≤ relSub (omG n Ω) P)
    (u : Fin n → K) (hu : (fun p : Fin n × Ω => u p.1) ∈ vanishG (omG n Ω) P x0 M0) :
    u = 0 := by
  have hrel := hzero hu
  have hex : ∃ k, Qk Ω P k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (P_eq_zero_of_Qk Ω P h)
  obtain ⟨k, hk, hmin⟩ : ∃ k, Qk Ω P k ≠ 0 ∧ ∀ m < k, Qk Ω P m = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hdegQ : ∀ i, (Qk Ω P k i).natDegree ≤ H := by
    intro i
    show (∑ w : Ω, C ((w : K) ^ k) * P (i, w)).natDegree ≤ H
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun w _ => (Polynomial.natDegree_C_mul_le _ _).trans (hdeg (i, w)))
  have hR : c1 c ∈ vanishG (om1 n b) (P1 𝔅 (Qk Ω P k)) 0 T := by
    rw [mem_vanishG_iff_dvd, ← sum_pow_Lps b c Ω Γ hΩ P k hmin]
    apply Finset.dvd_sum
    intro A _
    obtain ⟨q, hq⟩ := (mem_vanishG_iff_dvd _ _ _ _).mp (hrows A)
    exact ⟨(A : K) ^ k • (q * E (A : K)), by rw [hq, mul_assoc, mul_smul_comm]⟩
  have hfr := hindep (Qk Ω P k) hdegQ hk hR
  have h1 : ∀ w : Ω, ∑ i, C (u i) * P (i, w) = 0 := by
    intro w
    have h2 := hrel (-(w : K))
    rw [Fintype.sum_prod_type] at h2
    refine Eq.trans ?_ h2
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single w]
    · exact if_pos rfl
    · intro w' _ hne
      apply if_neg
      intro h
      have h' : -(w' : K) = -(w : K) := h
      exact hne (Subtype.ext (neg_injective h'))
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hker : QL (Qk Ω P k) u = 0 := by
    rw [QL_apply]
    calc ∑ i, u i • Qk Ω P k i
        = ∑ i, ∑ w : Ω, C ((w : K) ^ k) * (C (u i) * P (i, w)) := by
          apply Finset.sum_congr rfl
          intro i _
          show u i • (∑ w : Ω, C ((w : K) ^ k) * P (i, w)) = _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [Polynomial.smul_eq_C_mul]
          ring
      _ = ∑ w : Ω, ∑ i, C ((w : K) ^ k) * (C (u i) * P (i, w)) := Finset.sum_comm
      _ = 0 := by
          apply Finset.sum_eq_zero
          intro w _
          rw [← Finset.mul_sum, h1 w, mul_zero]
  have hrank := LinearMap.finrank_range_add_finrank_ker (QL (Qk Ω P k))
  rw [Module.finrank_fin_fun, hfr] at hrank
  by_contra hu0
  have hpos := finrank_pos_of_mem (LinearMap.ker (QL (Qk Ω P k))) u (LinearMap.mem_ker.mpr hker) hu0
  omega

end ExpAlpha
end

/- ClaudeLean.FormsId -/
section
-- The identity  ∑_i τ(p_{m,i}) θ^τ_i = ∑_A exp(τ A) Λ^τ_{A,m}  for the graded system.


open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- the coefficients of the approximating forms: `p_{m,i} = ∑_w ((d/dx - w)^m P_(i,w))(1)` -/
noncomputable def pm (Ω : Finset K) (P : Fin n × Ω → K[X]) (m : ℕ) (i : Fin n) : K :=
  ∑ w : Ω, (Q (omG n Ω) P m (i, w)).eval 1

/-- `Λ^τ_{A,m}`: the value at `1` of the `m`-th derivative of `L_A`, transported by `τ` -/
noncomputable def Lam (τ : K →+* ℂ) (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (P : Fin n × Ω → K[X]) (m : ℕ) (A : Γ) : ℂ :=
  ∑ p : Fin n × Ω, τ (CmG b c Ω Γ A p) *
    (τ ((Q (omG n Ω) P m p).eval 1) * Complex.exp (τ (omG n Ω p)))

theorem Lam_term (τ : K →+* ℂ) (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (P : Fin n × Ω → K[X]) (m : ℕ) (A : Γ) :
    Complex.exp (τ (A : K)) * Lam τ b c Ω Γ P m A
      = ∑ i, ∑ w : Ω, ∑ β, if b β + (w : K) = (A : K) then
          τ (c i β) * τ ((Q (omG n Ω) P m (i, w)).eval 1) * Complex.exp (τ (b β)) else 0 := by
  unfold Lam
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  show Complex.exp (τ (A : K)) * (τ (∑ β, if b β + (w : K) = (A : K) then c i β else 0) *
      (τ ((Q (omG n Ω) P m (i, w)).eval 1) * Complex.exp (τ (-(w : K))))) = _
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with h
  · have e : (A : K) + -(w : K) = b β := by
      rw [← h]
      ring
    have hE : Complex.exp (τ (A : K)) * Complex.exp (τ (-(w : K))) = Complex.exp (τ (b β)) := by
      rw [← Complex.exp_add, ← map_add, e]
    rw [← hE]
    ring
  · rw [map_zero, zero_mul, mul_zero]

theorem forms_identity (τ : K →+* ℂ) (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (m : ℕ) :
    ∑ i, τ (pm Ω P m i) * (∑ β, τ (c i β) * Complex.exp (τ (b β)))
      = ∑ A : Γ, Complex.exp (τ (A : K)) * Lam τ b c Ω Γ P m A := by
  have hmid : ∑ A : Γ, Complex.exp (τ (A : K)) * Lam τ b c Ω Γ P m A
      = ∑ i, ∑ w : Ω, ∑ β,
          τ (c i β) * τ ((Q (omG n Ω) P m (i, w)).eval 1) * Complex.exp (τ (b β)) := by
    rw [Finset.sum_congr rfl (fun A _ => Lam_term τ b c Ω Γ P m A)]
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_eq_single (⟨b β + (w : K), hΩ _ w.2 β⟩ : Γ)]
    · exact if_pos rfl
    · intro A _ hne
      exact if_neg (fun h => hne (Subtype.ext h.symm))
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hmid]
  apply Finset.sum_congr rfl
  intro i _
  show τ (∑ w : Ω, (Q (omG n Ω) P m (i, w)).eval 1) * (∑ β, τ (c i β) * Complex.exp (τ (b β))) = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

end ExpAlpha
end

/- ClaudeLean.DoubleSum -/
section
-- Re-indexing a triangular double sum.


namespace ExpAlpha

theorem sum_antidiagonal_range {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (J : ℕ) :
    ∑ j ∈ Finset.range J, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, f p.1 p.2
      = ∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J - k), f k i := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ha : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal J, f p.1 p.2
        = ∑ k ∈ Finset.range (J + 1), f k (J - k) := by
      first
      | exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ f J
      | exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => f p.1 p.2) J
      | (rw [Finset.Nat.antidiagonal_eq_map]; simp [Finset.sum_map])
    have hL : ∑ j ∈ Finset.range (J + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, f p.1 p.2
        = (∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J - k), f k i)
          + ((∑ k ∈ Finset.range J, f k (J - k)) + f J 0) := by
      rw [Finset.sum_range_succ, ih, ha]
      congr 1
      have e : ∑ k ∈ Finset.range (J + 1), f k (J - k)
          = (∑ k ∈ Finset.range J, f k (J - k)) + f J (J - J) := Finset.sum_range_succ _ J
      rw [Nat.sub_self] at e
      exact e
    have hR : ∑ k ∈ Finset.range (J + 1), ∑ i ∈ Finset.range (J + 1 - k), f k i
        = (∑ k ∈ Finset.range J, ((∑ i ∈ Finset.range (J - k), f k i) + f k (J - k))) + f J 0 := by
      have e : ∑ k ∈ Finset.range (J + 1), ∑ i ∈ Finset.range (J + 1 - k), f k i
          = (∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J + 1 - k), f k i)
            + ∑ i ∈ Finset.range (J + 1 - J), f J i := Finset.sum_range_succ _ J
      rw [e]
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have e2 : J + 1 - k = (J - k) + 1 := by omega
        rw [e2, Finset.sum_range_succ]
      · have e3 : J + 1 - J = 1 := by omega
        rw [e3]
        simp
    rw [hL, hR, Finset.sum_add_distrib, add_assoc]

theorem range_sum_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M) (A B : ℕ)
    (hz : ∀ k, A ≤ k → g k = 0) (h : A ≤ B) :
    ∑ k ∈ Finset.range B, g k = ∑ k ∈ Finset.range A, g k := by
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro k _ hk
  apply hz
  have := Finset.mem_range.not.mp hk
  omega

end ExpAlpha
end

/- ClaudeLean.SiegelMat -/
section
-- The matrix of the Siegel system.  Unknowns ξ_{j,k} ∈ R (j < d, k ≤ H);  g_{a,k} = ∑_j s_j(a) ξ_{j,k};
-- P_a = ∑_k φ(g_{a,k}) x^k / k!.  The (A,m) equation is  m! D^m [x^m] L_A = 0.



open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {ι γ : Type*} [Fintype ι] [Fintype γ] {d : ℕ}
open Classical
set_option linter.unusedSectionVars false

/-- `P_a = ∑_{k ≤ H} φ(g_{a,k}) x^k / k!` -/
noncomputable def polyOf (g : ι → ℕ → R) (H : ℕ) : ι → K[X] :=
  fun a => ∑ k ∈ Finset.range (H + 1), C (φ (g a k) / (k.factorial : K)) * X ^ k

theorem coeff_polyOf (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (a : ι) (k : ℕ) :
    (polyOf φ g H a).coeff k = φ (g a k) / (k.factorial : K) := by
  have h1 : ∀ n, (C (φ (g a n) / (n.factorial : K)) * X ^ n : K[X]).coeff k
      = if k = n then φ (g a n) / (n.factorial : K) else 0 := by
    intro n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  show (∑ n ∈ Finset.range (H + 1), C (φ (g a n) / (n.factorial : K)) * X ^ n : K[X]).coeff k = _
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_ite_eq]
  by_cases hk : k ≤ H
  · rw [if_pos (Finset.mem_range.mpr (by omega))]
  · rw [if_neg (fun h => hk (by have := Finset.mem_range.mp h; omega)), hg a k (by omega),
      map_zero, zero_div]

theorem natDegree_polyOf_le (g : ι → ℕ → R) (H : ℕ) (a : ι) : (polyOf φ g H a).natDegree ≤ H := by
  show (∑ n ∈ Finset.range (H + 1), C (φ (g a n) / (n.factorial : K)) * X ^ n : K[X]).natDegree ≤ H
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro n hn
  have h := Finset.mem_range.mp hn
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- `m! D^m [x^m] (∑_a lam_a P_a exp(ω_a x))` as an integral expression -/
theorem coeff_gps_polyOf (ω : ι → K) (D : K) (g : ι → ℕ → R) (H : ℕ)
    (hg : ∀ a k, H < k → g a k = 0) (lam : ι → K) (m : ℕ) :
    (m.factorial : K) * D ^ m * PowerSeries.coeff m (gps ω (polyOf φ g H) lam 0)
      = ∑ a, lam a * ∑ k ∈ Finset.range (m + 1),
          (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) := by
  rw [gps_zero_eq, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i ((polyOf φ g H a : K[X]) : PowerSeries K)
        * PowerSeries.coeff j (E (ω a))) m]
  have key : ∀ k ∈ Finset.range (m + 1),
      (m.factorial : K) * D ^ m * (PowerSeries.coeff k ((polyOf φ g H a : K[X]) : PowerSeries K)
        * PowerSeries.coeff (m - k) (E (ω a)))
      = (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) := by
    intro k hk
    have hk' : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    rw [Polynomial.coeff_coe, coeff_polyOf φ g H hg, coeff_E]
    have hch : (m.factorial : K)
        = (m.choose k : K) * (k.factorial : K) * ((m - k).factorial : K) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk').symm
    have hD : D ^ m = D ^ k * D ^ (m - k) := by
      rw [← pow_add]
      congr 1
      omega
    have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hm0 : ((m - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hch, hD, mul_pow]
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hs : ∑ k ∈ Finset.range (m + 1),
      (m.factorial : K) * D ^ m * (PowerSeries.coeff k ((polyOf φ g H a : K[X]) : PowerSeries K)
        * PowerSeries.coeff (m - k) (E (ω a)))
      = ∑ k ∈ Finset.range (m + 1), (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) :=
    Finset.sum_congr rfl key
  rw [← hs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- the same sum over `k ≤ H` instead of `k ≤ m` -/
theorem sum_range_F (ω : ι → K) (D : K) (g : ι → ℕ → R) (H : ℕ)
    (hg : ∀ a k, H < k → g a k = 0) (m : ℕ) (a : ι) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k)
      = ∑ k ∈ Finset.range (H + 1), (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) := by
  have h1 : ∀ k, m + 1 ≤ k →
      (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) = 0 := by
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have h2 : ∀ k, H + 1 ≤ k →
      (m.choose k : K) * D ^ k * φ (g a k) * (D * ω a) ^ (m - k) = 0 := by
    intro k hk
    rw [hg a k (by omega)]
    simp
  exact (range_sum_eq _ (m + 1) (max (m + 1) (H + 1)) h1 (le_max_left _ _)).symm.trans
    (range_sum_eq _ (H + 1) (max (m + 1) (H + 1)) h2 (le_max_right _ _))

/-- the matrix of the Siegel system -/
noncomputable def sMat (D : R) (ωI : ι → R) (CI : Matrix γ ι R) (s : Fin d → ι → R) (H T : ℕ)
    (γ0 : Finset γ) : Matrix (γ0 × Fin T) (Fin d × Fin (H + 1)) R :=
  fun r c => ((r.2.val.choose c.2.val : ℕ) : R) * D ^ c.2.val *
    ∑ a, CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val)

/-- `g_{a,k} = ∑_j s_j(a) ξ_{j,k}` -/
noncomputable def gOf (s : Fin d → ι → R) (H : ℕ) (ξ : Fin d × Fin (H + 1) → R) : ι → ℕ → R :=
  fun a k => if h : k < H + 1 then ∑ j, s j a * ξ (j, ⟨k, h⟩) else 0

theorem gOf_zero (s : Fin d → ι → R) (H : ℕ) (ξ : Fin d × Fin (H + 1) → R) (a : ι) (k : ℕ)
    (hk : H < k) : gOf s H ξ a k = 0 := by
  unfold gOf
  rw [dif_neg (by omega)]

theorem gOf_fin (s : Fin d → ι → R) (H : ℕ) (ξ : Fin d × Fin (H + 1) → R) (a : ι)
    (k : Fin (H + 1)) : gOf s H ξ a k.val = ∑ j, s j a * ξ (j, k) := by
  unfold gOf
  rw [dif_pos k.isLt]

/-- **The Siegel equations.**  `φ((M ξ)_(A,m)) = m! D^m [x^m] L_A`. -/
theorem mulVec_sMat (ω : ι → K) (Cm : Matrix γ ι K) (D : R) (ωI : ι → R) (CI : Matrix γ ι R)
    (hωI : ∀ a, φ (ωI a) = φ D * ω a) (hCI : ∀ A a, φ (CI A a) = Cm A a)
    (s : Fin d → ι → R) (H T : ℕ) (γ0 : Finset γ) (ξ : Fin d × Fin (H + 1) → R)
    (r : γ0 × Fin T) :
    φ ((sMat D ωI CI s H T γ0).mulVec ξ r)
      = (r.2.val.factorial : K) * (φ D) ^ r.2.val * PowerSeries.coeff r.2.val
          (gps ω (polyOf φ (gOf s H ξ) H) (fun a => Cm (r.1 : γ) a) 0) := by
  obtain ⟨A, m⟩ := r
  have hL : φ ((sMat D ωI CI s H T γ0).mulVec ξ (A, m))
      = ∑ j, ∑ k : Fin (H + 1), ∑ a, (m.val.choose k.val : K) * φ D ^ k.val *
          (Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val)) * φ (ξ (j, k)) := by
    show φ (∑ c : Fin d × Fin (H + 1), sMat D ωI CI s H T γ0 (A, m) c * ξ c) = _
    rw [map_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    show φ (((m.val.choose k.val : ℕ) : R) * D ^ k.val *
      (∑ a, CI (A : γ) a * s j a * (ωI a) ^ (m.val - k.val)) * ξ (j, k)) = _
    rw [map_mul, map_mul, map_mul, map_natCast, map_pow, map_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    have e : φ (CI (A : γ) a * s j a * (ωI a) ^ (m.val - k.val))
        = Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val) := by
      rw [map_mul, map_mul, map_pow, hCI, hωI]
    rw [e]
  have hR : ∀ a, Cm (A : γ) a * ∑ k ∈ Finset.range (H + 1),
        (m.val.choose k : K) * φ D ^ k * φ (gOf s H ξ a k) * (φ D * ω a) ^ (m.val - k)
      = ∑ k : Fin (H + 1), ∑ j, (m.val.choose k.val : K) * φ D ^ k.val *
          (Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val)) * φ (ξ (j, k)) := by
    intro a
    rw [Finset.sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    show Cm (A : γ) a * ((m.val.choose k.val : K) * φ D ^ k.val * φ (gOf s H ξ a k.val)
      * (φ D * ω a) ^ (m.val - k.val)) = _
    rw [gOf_fin, map_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  show φ ((sMat D ωI CI s H T γ0).mulVec ξ (A, m))
      = (m.val.factorial : K) * (φ D) ^ m.val * PowerSeries.coeff m.val
          (gps ω (polyOf φ (gOf s H ξ) H) (fun a => Cm (A : γ) a) 0)
  rw [hL, coeff_gps_polyOf φ ω (φ D) (gOf s H ξ) H (gOf_zero s H ξ) (fun a => Cm (A : γ) a) m.val]
  have hsum : ∑ a, (fun a => Cm (A : γ) a) a * ∑ k ∈ Finset.range (m.val + 1),
        (m.val.choose k : K) * φ D ^ k * φ (gOf s H ξ a k) * (φ D * ω a) ^ (m.val - k)
      = ∑ a, ∑ k : Fin (H + 1), ∑ j, (m.val.choose k.val : K) * φ D ^ k.val *
          (Cm (A : γ) a * φ (s j a) * (φ D * ω a) ^ (m.val - k.val)) * φ (ξ (j, k)) := by
    apply Finset.sum_congr rfl
    intro a _
    show Cm (A : γ) a * _ = _
    rw [sum_range_F φ ω (φ D) (gOf s H ξ) H (gOf_zero s H ξ) m.val a, hR a]
  rw [hsum]
  refine (Finset.sum_congr rfl (fun j _ => Finset.sum_comm)).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_comm)

end ExpAlpha
end

/- ClaudeLean.HouseAux -/
section
-- Small facts about the house.

open NumberField

namespace ExpAlpha
variable {K : Type*} [Field K] [NumberField K]

theorem house_natCast' (n : ℕ) : house ((n : ℕ) : K) = (n : ℝ) := by
  have e : ((n : ℕ) : K) = (((n : ℤ)) : K) := by simp
  rw [e, house_intCast]
  simp

theorem house_zero' : house (0 : K) = 0 := by
  have h := house_natCast' (K := K) 0
  simpa using h

theorem house_one' : house (1 : K) = 1 := by
  have h := house_natCast' (K := K) 1
  simpa using h

theorem house_natCast_mul_le (n : ℕ) (x : K) : house ((n : K) * x) ≤ (n : ℝ) * house x := by
  have h := house_mul_le (n : K) x
  rw [house_natCast'] at h
  exact h

theorem house_div_natCast_le (x : K) (n : ℕ) (hn : 0 < n) : house (x / (n : K)) ≤ house x := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : x = (n : K) * (x / (n : K)) := by field_simp
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- house (x / n) = house x / n, by the definition through embeddings
  have h1 : ∀ σ : K →+* ℂ, ‖σ (x / (n : K))‖ ≤ house x := by
    intro σ
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
    have h2 := norm_embedding_le_house x σ
    have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_self (norm_nonneg _) h3).trans h2
  rw [house_eq_sup']
  have h4 : (Finset.univ.sup' Finset.univ_nonempty fun φ : K →+* ℂ => ‖φ (x / (n : K))‖₊)
      ≤ ⟨house x, house_nonneg x⟩ := by
    apply Finset.sup'_le
    intro σ _
    exact h1 σ
  exact_mod_cast h4

end ExpAlpha
end

/- ClaudeLean.QBound -/
section
-- Coefficients, heights and integrality of the derivative polynomials Q_m for P = polyOf φ g H.



open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {ι : Type*} [Fintype ι]
open Classical
set_option linter.unusedSectionVars false

/-- `G_0(k) = g'(k)`, `G_{m+1}(k) = G_m(k+1) + ω G_m(k)`; then `[x^k] Q_m = G_m(k)/k!` -/
noncomputable def Gm (ω : ι → K) (g' : ι → ℕ → K) : ℕ → ι → ℕ → K
  | 0, a, k => g' a k
  | m + 1, a, k => Gm ω g' m a (k + 1) + ω a * Gm ω g' m a k

theorem Gm_zero (ω : ι → K) (g' : ι → ℕ → K) (a : ι) (k : ℕ) : Gm ω g' 0 a k = g' a k := rfl

theorem Gm_succ (ω : ι → K) (g' : ι → ℕ → K) (m : ℕ) (a : ι) (k : ℕ) :
    Gm ω g' (m + 1) a k = Gm ω g' m a (k + 1) + ω a * Gm ω g' m a k := rfl

theorem coeff_Q_polyOf (ω : ι → K) (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0)
    (m : ℕ) (a : ι) (k : ℕ) :
    (Q ω (polyOf φ g H) m a).coeff k
      = Gm ω (fun a k => φ (g a k)) m a k / (k.factorial : K) := by
  induction m generalizing k with
  | zero => rw [Q_zero, coeff_polyOf φ g H hg, Gm_zero]
  | succ m ih =>
    rw [Q_succ, Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
      ih, ih, Gm_succ]
    have h1 : ((k : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    have h2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [Nat.factorial_succ]
    push_cast
    first
    | (field_simp; done)
    | (field_simp; ring)

theorem natDegree_Q_polyOf_le (ω : ι → K) (g : ι → ℕ → R) (H m : ℕ) (a : ι) :
    (Q ω (polyOf φ g H) m a).natDegree ≤ H :=
  (natDegree_iterate_twist_le (ω a) (polyOf φ g H a) m).trans (natDegree_polyOf_le φ g H a)

theorem eval_one_Q_polyOf (ω : ι → K) (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0)
    (m : ℕ) (a : ι) :
    (Q ω (polyOf φ g H) m a).eval 1
      = ∑ k ∈ Finset.range (H + 1), Gm ω (fun a k => φ (g a k)) m a k / (k.factorial : K) := by
  have hd : (Q ω (polyOf φ g H) m a).natDegree < H + 1 :=
    Nat.lt_succ_of_le (natDegree_Q_polyOf_le φ ω g H m a)
  rw [Polynomial.eval_eq_sum_range' hd]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one, coeff_Q_polyOf φ ω g H hg]

theorem norm_Gm_le (τ : K →+* ℂ) (ω : ι → K) (g' : ι → ℕ → K) (Bg Rr : ℝ)
    (hg : ∀ a k, ‖τ (g' a k)‖ ≤ Bg) (hR : ∀ a, ‖τ (ω a)‖ ≤ Rr) (hR0 : 0 ≤ Rr) :
    ∀ m a k, ‖τ (Gm ω g' m a k)‖ ≤ (1 + Rr) ^ m * Bg := by
  intro m
  induction m with
  | zero =>
    intro a k
    rw [Gm_zero, pow_zero, one_mul]
    exact hg a k
  | succ m ih =>
    intro a k
    rw [Gm_succ, map_add, τ.map_mul]
    have h1 := ih a (k + 1)
    have h2 := ih a k
    have h3 : ‖τ (ω a) * τ (Gm ω g' m a k)‖ ≤ Rr * ((1 + Rr) ^ m * Bg) := by
      rw [norm_mul]
      exact mul_le_mul (hR a) h2 (norm_nonneg _) hR0
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add h1 h3).trans (le_of_eq ?_)
    ring

/-- the integral version: `GI_m = D^m G_m` -/
noncomputable def GI (D : R) (ωI : ι → R) (g : ι → ℕ → R) : ℕ → ι → ℕ → R
  | 0, a, k => g a k
  | m + 1, a, k => D * GI D ωI g m a (k + 1) + ωI a * GI D ωI g m a k

theorem GI_zero (D : R) (ωI : ι → R) (g : ι → ℕ → R) (a : ι) (k : ℕ) :
    GI D ωI g 0 a k = g a k := rfl

theorem GI_succ (D : R) (ωI : ι → R) (g : ι → ℕ → R) (m : ℕ) (a : ι) (k : ℕ) :
    GI D ωI g (m + 1) a k = D * GI D ωI g m a (k + 1) + ωI a * GI D ωI g m a k := rfl

theorem map_GI (ω : ι → K) (D : R) (ωI : ι → R) (hωI : ∀ a, φ (ωI a) = φ D * ω a)
    (g : ι → ℕ → R) : ∀ m a k,
    φ (GI D ωI g m a k) = φ D ^ m * Gm ω (fun a k => φ (g a k)) m a k := by
  intro m
  induction m with
  | zero =>
    intro a k
    rw [GI_zero, Gm_zero, pow_zero, one_mul]
  | succ m ih =>
    intro a k
    rw [GI_succ, Gm_succ, map_add, φ.map_mul, φ.map_mul, ih, ih, hωI]
    ring

/-- `H! D^m Q_m(1)` is integral -/
theorem eval_one_Q_integral (ω : ι → K) (D : R) (ωI : ι → R) (hωI : ∀ a, φ (ωI a) = φ D * ω a)
    (g : ι → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (m : ℕ) (a : ι) :
    (H.factorial : K) * φ D ^ m * (Q ω (polyOf φ g H) m a).eval 1
      = φ (∑ k ∈ Finset.range (H + 1),
          ((H.factorial / k.factorial : ℕ) : R) * GI D ωI g m a k) := by
  rw [eval_one_Q_polyOf φ ω g H hg, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ H := by
    have := Finset.mem_range.mp hk
    omega
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [φ.map_mul, map_natCast, map_GI φ ω D ωI hωI g,
    Nat.cast_div (Nat.factorial_dvd_factorial hk') hk0]
  ring

end ExpAlpha

namespace ExpAlpha
open NumberField
variable {K : Type*} [Field K] [NumberField K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {ι : Type*} [Fintype ι]

theorem house_GI_le (D : R) (ωI : ι → R) (g : ι → ℕ → R) (hD Rh Bh : ℝ)
    (hD0 : 0 ≤ hD) (hRh0 : 0 ≤ Rh) (hDb : house (φ D) ≤ hD) (hRb : ∀ a, house (φ (ωI a)) ≤ Rh)
    (hgb : ∀ a k, house (φ (g a k)) ≤ Bh) :
    ∀ m a k, house (φ (GI D ωI g m a k)) ≤ (hD + Rh) ^ m * Bh := by
  intro m
  induction m with
  | zero =>
    intro a k
    rw [GI_zero, pow_zero, one_mul]
    exact hgb a k
  | succ m ih =>
    intro a k
    rw [GI_succ, map_add, φ.map_mul, φ.map_mul]
    have h1 : house (φ D * φ (GI D ωI g m a (k + 1))) ≤ hD * ((hD + Rh) ^ m * Bh) :=
      (house_mul_le _ _).trans (mul_le_mul hDb (ih a (k + 1)) (house_nonneg _) hD0)
    have h2 : house (φ (ωI a) * φ (GI D ωI g m a k)) ≤ Rh * ((hD + Rh) ^ m * Bh) :=
      (house_mul_le _ _).trans (mul_le_mul (hRb a) (ih a k) (house_nonneg _) hRh0)
    refine (house_add_le _ _).trans ?_
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    ring

/-- house of the integral numerator `∑_k (H!/k!) GI_m(k)` -/
theorem house_numer_le (D : R) (ωI : ι → R) (g : ι → ℕ → R) (H : ℕ) (hD Rh Bh : ℝ)
    (hD0 : 0 ≤ hD) (hRh0 : 0 ≤ Rh) (hDb : house (φ D) ≤ hD) (hRb : ∀ a, house (φ (ωI a)) ≤ Rh)
    (hgb : ∀ a k, house (φ (g a k)) ≤ Bh) (m : ℕ) (a : ι) :
    house (φ (∑ k ∈ Finset.range (H + 1),
        ((H.factorial / k.factorial : ℕ) : R) * GI D ωI g m a k))
      ≤ ((H : ℝ) + 1) * ((H.factorial : ℝ) * ((hD + Rh) ^ m * Bh)) := by
  rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  have hBh0 : 0 ≤ (hD + Rh) ^ m * Bh :=
    (house_nonneg _).trans (house_GI_le φ D ωI g hD Rh Bh hD0 hRh0 hDb hRb hgb m a 0)
  have hterm : ∀ k ∈ Finset.range (H + 1),
      house (φ (((H.factorial / k.factorial : ℕ) : R) * GI D ωI g m a k))
        ≤ (H.factorial : ℝ) * ((hD + Rh) ^ m * Bh) := by
    intro k _
    rw [φ.map_mul, map_natCast]
    refine (house_natCast_mul_le _ _).trans ?_
    have h1 : ((H.factorial / k.factorial : ℕ) : ℝ) ≤ (H.factorial : ℝ) := by
      exact_mod_cast Nat.div_le_self _ _
    exact mul_le_mul h1 (house_GI_le φ D ωI g hD Rh Bh hD0 hRh0 hDb hRb hgb m a k)
      (house_nonneg _) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  exact le_refl _

end ExpAlpha
end

/- ClaudeLean.Growth -/
section
-- A sequence of positive integers of polynomial growth has consecutive terms of ratio close to 1
-- (paper, Lemma 3.5).


namespace ExpAlpha

theorem exists_ratio_close (a : ℕ → ℕ) (k : ℕ) (hpos : 0 < a 0)
    (hbound : ∀ N, a N ≤ (N + 1) ^ k) (η : ℝ) (hη : 0 < η) :
    ∃ N, 1 ≤ N ∧ (1 - η) * (a N : ℝ) ≤ (a (N - 1) : ℝ) := by
  by_cases hη1 : 1 ≤ η
  · refine ⟨1, le_refl 1, ?_⟩
    have h : (1 - η) * (a 1 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact h.trans (Nat.cast_nonneg _)
  · have hq1 : 1 - η < 1 := by linarith
    have hq0 : 0 < 1 - η := by linarith [lt_of_not_ge hη1]
    by_contra hcon
    have hstep : ∀ N, 1 ≤ N → (a (N - 1) : ℝ) < (1 - η) * (a N : ℝ) := by
      intro N hN
      by_contra h
      exact hcon ⟨N, hN, not_lt.mp h⟩
    have hgrow : ∀ N, (a 0 : ℝ) ≤ (1 - η) ^ N * (a N : ℝ) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have h1 := hstep (N + 1) (by omega)
        rw [Nat.add_sub_cancel] at h1
        calc (a 0 : ℝ) ≤ (1 - η) ^ N * (a N : ℝ) := ih
          _ ≤ (1 - η) ^ N * ((1 - η) * (a (N + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_of_lt h1) (pow_nonneg hq0.le N)
          _ = (1 - η) ^ (N + 1) * (a (N + 1) : ℝ) := by ring
    have hr : 1 < (1 - η)⁻¹ := by
      by_contra h
      have h' : (1 - η)⁻¹ ≤ 1 := not_lt.mp h
      have h2 := mul_le_mul_of_nonneg_left h' hq0.le
      have h3 : (1 - η) * (1 - η)⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
      linarith
    have ht := tendsto_pow_const_div_const_pow_of_one_lt k hr
    have hev := (ht.eventually (gt_mem_nhds hq0)).and (Filter.eventually_ge_atTop 1)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    have e1 : (n : ℝ) ^ k / ((1 - η)⁻¹) ^ n = (n : ℝ) ^ k * (1 - η) ^ n := by
      rw [inv_pow, div_inv_eq_mul]
    rw [e1] at hn1
    have e2 : n - 1 + 1 = n := by omega
    have hb := hbound (n - 1)
    rw [e2] at hb
    have hb' : (a (n - 1) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hb
    have hg := hgrow (n - 1)
    have hq_pow : (1 - η) ^ n = (1 - η) ^ (n - 1) * (1 - η) := by
      rw [← pow_succ, e2]
    have ha0 : (1 : ℝ) ≤ (a 0 : ℝ) := by exact_mod_cast hpos
    have h3 : (1 : ℝ) ≤ (1 - η) ^ (n - 1) * (n : ℝ) ^ k :=
      ha0.trans (hg.trans (mul_le_mul_of_nonneg_left hb' (pow_nonneg hq0.le _)))
    have h4 : (1 - η) ≤ ((1 - η) ^ (n - 1) * (n : ℝ) ^ k) * (1 - η) :=
      le_mul_of_one_le_left hq0.le h3
    rw [hq_pow] at hn1
    have h5 : (n : ℝ) ^ k * ((1 - η) ^ (n - 1) * (1 - η))
        = ((1 - η) ^ (n - 1) * (n : ℝ) ^ k) * (1 - η) := by ring
    linarith

end ExpAlpha
end

/- ClaudeLean.Prop311Final -/
section
-- Paper, Proposition 3.11 (final form): the polynomials Q_i are linearly independent.



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

variable {𝔅 : Type*} [Fintype 𝔅]

/-- the sumset `J B`, where `B = {b_β}` -/
noncomputable def sumB (b : 𝔅 → K) : ℕ → Finset K
  | 0 => {0}
  | J + 1 => (Finset.univ ×ˢ sumB b J).image (fun p : 𝔅 × K => b p.1 + p.2)

theorem sumB_zero (b : 𝔅 → K) : sumB b 0 = {0} := rfl

theorem sumB_succ (b : 𝔅 → K) (J : ℕ) :
    sumB b (J + 1) = (Finset.univ ×ˢ sumB b J).image (fun p : 𝔅 × K => b p.1 + p.2) := rfl

theorem sumB_succ_mem (b : 𝔅 → K) (J : ℕ) (s : K) (hs : s ∈ sumB b J) (β : 𝔅) :
    b β + s ∈ sumB b (J + 1) := by
  rw [sumB_succ]
  exact Finset.mem_image.mpr ⟨(β, s), Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩

theorem sumB_nonempty [Nonempty 𝔅] (b : 𝔅 → K) (J : ℕ) : (sumB b J).Nonempty := by
  induction J with
  | zero =>
    rw [sumB_zero]
    exact Finset.singleton_nonempty 0
  | succ J ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨_, sumB_succ_mem b J s hs (Classical.arbitrary 𝔅)⟩

theorem sumB_repr (b : 𝔅 → K) (J : ℕ) :
    ∀ s ∈ sumB b J, ∃ m : 𝔅 → ℕ, (∀ β, m β ≤ J) ∧ s = ∑ β, (m β : K) * b β := by
  induction J with
  | zero =>
    intro s hs
    rw [sumB_zero, Finset.mem_singleton] at hs
    exact ⟨fun _ => 0, fun _ => le_refl 0, by simp [hs]⟩
  | succ J ih =>
    intro s hs
    rw [sumB_succ, Finset.mem_image] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    obtain ⟨m, hm, hms⟩ := ih p.2 (Finset.mem_product.mp hp).2
    refine ⟨fun β => m β + if β = p.1 then 1 else 0, ?_, ?_⟩
    · intro β
      show m β + (if β = p.1 then 1 else 0) ≤ J + 1
      have := hm β
      split_ifs <;> omega
    · have e : ∀ β, (((m β + if β = p.1 then 1 else 0 : ℕ)) : K) * b β
          = (m β : K) * b β + (if β = p.1 then b β else 0) := by
        intro β
        split_ifs <;> push_cast <;> ring
      show b p.1 + p.2 = ∑ β, (((m β + if β = p.1 then 1 else 0 : ℕ)) : K) * b β
      rw [Finset.sum_congr rfl (fun β _ => e β), Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hms, add_comm]

theorem card_sumB_le (b : 𝔅 → K) (J : ℕ) : (sumB b J).card ≤ (J + 1) ^ Fintype.card 𝔅 := by
  have hsub : sumB b J ⊆ (Finset.univ : Finset (𝔅 → Fin (J + 1))).image
      (fun m => ∑ β, ((m β : ℕ) : K) * b β) := by
    intro s hs
    obtain ⟨m, hm, hms⟩ := sumB_repr b J s hs
    exact Finset.mem_image.mpr
      ⟨fun β => ⟨m β, Nat.lt_succ_of_le (hm β)⟩, Finset.mem_univ _, hms.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((Finset.univ : Finset (𝔅 → Fin (J + 1))).image
      (fun m => ∑ β, ((m β : ℕ) : K) * b β)).card
      ≤ (Finset.univ : Finset (𝔅 → Fin (J + 1))).card := Finset.card_image_le
  have h3 : (Finset.univ : Finset (𝔅 → Fin (J + 1))).card = (J + 1) ^ Fintype.card 𝔅 := by
    rw [Finset.card_univ]
    simp
  omega

/-- **Proposition 3.11.**  Let `f_i = ∑_β c_{iβ} exp(b_β x)` be linearly independent, let `Q_i` be
polynomials of degree `≤ H`, not all zero, and let `R = ∑ Q_i f_i` vanish at `0` to order `T`.
For every `η ∈ (0,1)` there is `c0` depending only on `B` and `η` such that
`(n-1) H < (1-η)(T - n c0)` forces the `Q_i` to be linearly independent. -/
theorem prop311 (b : 𝔅 → K) (hb : Function.Injective b) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ c0 : ℕ, ∀ (n : ℕ) (c : Fin n → 𝔅 → K),
      (∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0) →
      ∀ (Qp : Fin n → K[X]) (H : ℕ), (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 → ∀ T : ℕ,
      c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T →
      ((n : ℝ) - 1) * (H : ℝ) < (1 - η) * ((T : ℝ) - (n : ℝ) * (c0 : ℝ)) →
      finrank K (LinearMap.range (QL Qp)) = n := by
  obtain ⟨J, hJ1, hJ⟩ := exists_ratio_close (fun J => (sumB b J).card) (Fintype.card 𝔅)
    (by show 0 < (sumB b 0).card
        rw [sumB_zero]
        simp) (fun N => card_sumB_le b N) η hη
  have hJ' : (1 - η) * ((sumB b J).card : ℝ) ≤ ((sumB b (J - 1)).card : ℝ) := hJ
  refine ⟨(sumB b J).card, ?_⟩
  intro n c hc Qp H hdeg hQ T hR hyp
  by_contra hne
  have hrank := LinearMap.finrank_range_add_finrank_ker (QL Qp)
  rw [Module.finrank_fin_fun] at hrank
  have hn1 : 1 ≤ n := by omega
  have hne𝔅 : Nonempty 𝔅 := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h0 := hc (fun _ => 1) (fun β => (hE.false β).elim)
    have h1 : (1 : K) = 0 := congrFun h0 ⟨0, by omega⟩
    exact one_ne_zero h1
  haveI := hne𝔅
  have hBpos : 0 < (sumB b J).card := Finset.card_pos.mpr (sumB_nonempty b J)
  have hS : ∀ s ∈ sumB b (J - 1), ∀ β, b β + s ∈ sumB b J := by
    intro s hs β
    have h := sumB_succ_mem b (J - 1) s hs β
    have e : J - 1 + 1 = J := by omega
    rwa [e] at h
  have hineq := prop311_ineq b hb c hc Qp H hdeg hQ T hR (sumB b (J - 1)) (sumB b J) hS
  obtain ⟨l, hl⟩ : ∃ l, l = finrank K (LinearMap.range (QL Qp)) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc, Bc = (sumB b J).card := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (sumB b (J - 1)).card := ⟨_, rfl⟩
  rw [← hl, ← hBc, ← hA] at hineq
  rw [← hl] at hrank hne
  rw [← hBc] at hyp hBpos
  rw [← hBc, ← hA] at hJ'
  obtain ⟨t, ht⟩ : ∃ t, t = T - (l * Bc - 1) := ⟨_, rfl⟩
  rw [← ht] at hineq
  have hln : l + 1 ≤ n := by omega
  have hT : T ≤ t + l * Bc := by omega
  have hlr : (l : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hln
  have hTr : (T : ℝ) ≤ (t : ℝ) + (l : ℝ) * (Bc : ℝ) := by exact_mod_cast hT
  have hNr : (A : ℝ) * (t : ℝ) ≤ (l : ℝ) * (Bc : ℝ) * (H : ℝ) := by exact_mod_cast hineq
  have hB0 : (0 : ℝ) < (Bc : ℝ) := by exact_mod_cast hBpos
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
  have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg _
  have h1η : (0 : ℝ) ≤ 1 - η := by linarith
  have p0 : (0 : ℝ) ≤ ((n : ℝ) - (l : ℝ)) * (Bc : ℝ) := mul_nonneg (by linarith) hB0.le
  by_cases hx : (T : ℝ) - (l : ℝ) * (Bc : ℝ) ≤ 0
  · have p1 : (0 : ℝ) ≤ (1 - η) * ((n : ℝ) * (Bc : ℝ) - (T : ℝ)) :=
      mul_nonneg h1η (by linarith)
    have p2 : (0 : ℝ) ≤ ((n : ℝ) - 1) * (H : ℝ) := mul_nonneg (by linarith) hH0
    linarith
  · have hx' : (0 : ℝ) ≤ (T : ℝ) - (l : ℝ) * (Bc : ℝ) := (not_le.mp hx).le
    have q1 := mul_le_mul_of_nonneg_right hJ' hx'
    have q2 := mul_le_mul_of_nonneg_left
      (show (T : ℝ) - (l : ℝ) * (Bc : ℝ) ≤ (t : ℝ) by linarith) hA0
    have q3 : (Bc : ℝ) * ((1 - η) * ((T : ℝ) - (l : ℝ) * (Bc : ℝ)))
        ≤ (Bc : ℝ) * ((l : ℝ) * (H : ℝ)) := by linarith
    have q4 := le_of_mul_le_mul_left q3 hB0
    have q5 := mul_le_mul_of_nonneg_right (show (l : ℝ) ≤ (n : ℝ) - 1 by linarith) hH0
    have q6 := mul_le_mul_of_nonneg_left
      (show (T : ℝ) - (n : ℝ) * (Bc : ℝ) ≤ (T : ℝ) - (l : ℝ) * (Bc : ℝ) by linarith) h1η
    linarith

end ExpAlpha
end

/- ClaudeLean.IntData -/
section
-- Integral data: an integral basis of a subspace of K^ι, and integrality of the sumset elements.



open Module NumberField

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]


/-- every subspace of `K^ι` has a basis with entries in the ring of integers -/
theorem exists_integral_basis (Sg : Submodule K (ι → K)) :
    ∃ s : Fin (finrank K Sg) → ι → 𝓞 K, (∀ j, (fun a => (algebraMap (𝓞 K) K) (s j a)) ∈ Sg) ∧
      (∀ t : Fin (finrank K Sg) → K, (∀ a, ∑ j, t j * (algebraMap (𝓞 K) K) (s j a) = 0) → t = 0) := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image (fun p : Fin (finrank K Sg) × ι => ((Module.finBasis K Sg) p.1 : ι → K) p.2))
  have hex : ∀ (j : Fin (finrank K Sg)) (a : ι),
      ∃ z : 𝓞 K, (algebraMap (𝓞 K) K) z = y • ((Module.finBasis K Sg) j : ι → K) a := fun j a =>
    (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp
      (hy _ (Finset.mem_image.mpr ⟨(j, a), Finset.mem_univ _, rfl⟩))
  choose s hs using hex
  have hs' : ∀ j a, (algebraMap (𝓞 K) K) (s j a) = (y : K) * ((Module.finBasis K Sg) j : ι → K) a := by
    intro j a
    rw [hs, zsmul_eq_mul]
  refine ⟨s, ?_, ?_⟩
  · intro j
    have e : (fun a => (algebraMap (𝓞 K) K) (s j a)) = (y : K) • ((Module.finBasis K Sg) j : ι → K) := by
      funext a
      rw [hs', Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact Submodule.smul_mem _ _ ((Module.finBasis K Sg) j).2
  · intro t ht
    have hli := (Module.finBasis K Sg).linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have h0 : ∑ j, (t j * (y : K)) • (Module.finBasis K Sg) j = 0 := by
      apply Subtype.ext
      funext a
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Eq.trans ?_ (ht a)
      apply Finset.sum_congr rfl
      intro j _
      rw [hs', Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    funext j
    have h1 := hli _ h0 j
    have hyK : (y : K) ≠ 0 := Int.cast_ne_zero.mpr hy0
    exact (mul_eq_zero.mp h1).resolve_right hyK

variable {𝔅 : Type*} [Fintype 𝔅]

/-- `D w` is integral for `w` in the sumset `J B`, with house at most `J ∑_β house(D b_β)` -/
theorem sumB_integral (bI : 𝔅 → 𝓞 K) (D : ℕ) (b : 𝔅 → K) (hb : ∀ β, (D : K) * b β = (algebraMap (𝓞 K) K) (bI β))
    (J : ℕ) : ∀ w ∈ sumB b J, ∃ z : 𝓞 K, (algebraMap (𝓞 K) K) z = (D : K) * w ∧
      house ((algebraMap (𝓞 K) K) z) ≤ (J : ℝ) * ∑ β, house ((algebraMap (𝓞 K) K) (bI β)) := by
  intro w hw
  obtain ⟨m, hm, hms⟩ := sumB_repr b J w hw
  refine ⟨∑ β, ((m β : ℕ) : 𝓞 K) * bI β, ?_, ?_⟩
  · rw [map_sum, hms, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [map_mul, map_natCast, ← hb]
    ring
  · rw [map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro β _
    rw [map_mul, map_natCast]
    refine (house_natCast_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm β) (house_nonneg _)

end ExpAlpha
end

/- ClaudeLean.SiegelK -/
section
-- Siegel's lemma over a number field (from Mathlib), with an explicit nonnegative constant.

open NumberField

namespace ExpAlpha
open Classical

theorem house_coe_one (K : Type*) [Field K] [NumberField K] : house ((1 : 𝓞 K) : K) = 1 := by
  have e : ((1 : 𝓞 K) : K) = ((1 : ℤ) : K) := by simp
  rw [e, house_intCast]
  simp

theorem siegelK_aux.{u, v, w} (K : Type u) [Field K] [NumberField K] (c : ℝ)
    (hc : ∀ (α : Type v) (β : Type w) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ),
      a ≠ 0 → 0 < Fintype.card α → Fintype.card α < Fintype.card β →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K)
        ≤ c * (c * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧
      ∀ (α : Type v) (β : Type w) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ),
      0 < Fintype.card α → Fintype.card α < Fintype.card β → 1 ≤ A →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K)
        ≤ c0 * (c0 * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) := by
  refine ⟨max 1 |c|, le_max_left _ _, ?_⟩
  intro α β _ _ a A hp hpq hA1 hA
  have hc0 : (1 : ℝ) ≤ max 1 |c| := le_max_left _ _
  have hc0' : (0 : ℝ) ≤ max 1 |c| := by linarith
  have hq1 : (1 : ℝ) ≤ (Fintype.card β : ℝ) := by
    have h : 1 ≤ Fintype.card β := by omega
    exact_mod_cast h
  have hy : (0 : ℝ) ≤ (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) := by
    apply div_nonneg (Nat.cast_nonneg _)
    have h : (Fintype.card α : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast hpq.le
    linarith
  have hbase : (1 : ℝ) ≤ max 1 |c| * (Fintype.card β : ℝ) * A := by
    have h1 : (1 : ℝ) ≤ max 1 |c| * (Fintype.card β : ℝ) := one_le_mul_of_one_le_of_one_le hc0 hq1
    exact one_le_mul_of_one_le_of_one_le h1 hA1
  by_cases ha : a = 0
  · have hβ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      have h1 : (1 : 𝓞 K) = 0 := congrFun h (Classical.arbitrary β)
      exact one_ne_zero h1
    · rw [ha]
      simp
    · intro l
      show house ((1 : 𝓞 K) : K) ≤ _
      rw [house_coe_one]
      have h1 := Real.one_le_rpow hbase hy
      exact one_le_mul_of_one_le_of_one_le hc0 h1
  · obtain ⟨ξ, hξ, hmul, hb⟩ := hc α β a A ha hp hpq hA
    refine ⟨ξ, hξ, hmul, ?_⟩
    intro l
    refine (hb l).trans ?_
    have hA0 : (0 : ℝ) ≤ A := by linarith
    have hq0 : (0 : ℝ) ≤ (Fintype.card β : ℝ) := Nat.cast_nonneg _
    have h1 : c * (c * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))
        ≤ |c| * |(c * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))| :=
      (le_abs_self _).trans (abs_mul _ _).le
    have h2 := Real.abs_rpow_le_abs_rpow (c * (Fintype.card β : ℝ) * A)
      ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)))
    have h3 : |c * (Fintype.card β : ℝ) * A| ≤ max 1 |c| * (Fintype.card β : ℝ) * A := by
      rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hA0]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hq0) hA0
    have h4 := Real.rpow_le_rpow (abs_nonneg _) h3 hy
    exact h1.trans (mul_le_mul (le_max_right _ _) (h2.trans h4) (abs_nonneg _) hc0')

theorem siegelK.{u, v, w} (K : Type u) [Field K] [NumberField K] :
    ∃ c0 : ℝ, 1 ≤ c0 ∧
      ∀ (α : Type v) (β : Type w) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)) (A : ℝ),
      0 < Fintype.card α → Fintype.card α < Fintype.card β → 1 ≤ A →
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K)
        ≤ c0 * (c0 * (Fintype.card β : ℝ) * A)
          ^ ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) :=
  siegelK_aux K _ (fun α β _ _ a A ha hp hpq hA =>
    NumberField.house.exists_ne_zero_int_vec_house_le K a ha hp hpq rfl hA rfl)

end ExpAlpha
end

/- ClaudeLean.SlopeCore -/
section
-- Stage 1, second half: the linear-algebra core of Lemma 3.8 (d / e is a slope).

open Module

namespace ExpAlpha

/-- rank–nullity for the restriction of `C` to a subspace `S`. -/
theorem finrank_map_add_finrank_inf_ker {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [FiniteDimensional K M] (C : M →ₗ[K] E) (S : Submodule K M) :
    finrank K ↥(S.map C) + finrank K ↥(S ⊓ LinearMap.ker C) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (C.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have e := (Submodule.equivMapOfInjective S.subtype (Submodule.injective_subtype S)
      (Submodule.comap S.subtype (LinearMap.ker C))).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  omega

/-- `𝒦` = relations, `ℛ = range C.dualMap` = row space, `Σ = 𝒦.dualCoannihilator`.
Then `dim C(Σ) = dim ℛ - dim (ℛ ⊓ 𝒦)`. -/
theorem finrank_map_coannihilator {K M E : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (𝒦 : Submodule K (Dual K M)) :
    finrank K ↥((𝒦.dualCoannihilator).map C)
        + finrank K ↥(LinearMap.range C.dualMap ⊓ 𝒦)
      = finrank K ↥(LinearMap.range C.dualMap) := by
  have hker : (LinearMap.range C.dualMap).dualCoannihilator = LinearMap.ker C := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact Subspace.dualAnnihilator_dualCoannihilator_eq
  have h1 := finrank_map_add_finrank_inf_ker C 𝒦.dualCoannihilator
  rw [← hker, ← Submodule.dualCoannihilator_sup_eq] at h1
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq 𝒦
  have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq (𝒦 ⊔ LinearMap.range C.dualMap)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq 𝒦 (LinearMap.range C.dualMap)
  have hc : LinearMap.range C.dualMap ⊓ 𝒦 = 𝒦 ⊓ LinearMap.range C.dualMap := inf_comm _ _
  rw [hc]
  omega

/-- **Lemma 3.8, abstract form.**  A family of functions is a linear map
`Φ : Dual K M → F` (`κ ↦ ∑ κ_a φ_a`).  Then
`d = dim span {φ_a} = dim range Φ` and `e = dim span {L_A} = dim Φ(row space of C)`
are the dimension and the `C`-rank of one subspace `Σ = (ker Φ).dualCoannihilator` of `M`. -/
theorem slope_of_family {K M E F : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (Φ : Dual K M →ₗ[K] F) :
    finrank K ↥(LinearMap.range Φ) = finrank K ↥((LinearMap.ker Φ).dualCoannihilator) ∧
    finrank K ↥((LinearMap.range C.dualMap).map Φ)
      = finrank K ↥(((LinearMap.ker Φ).dualCoannihilator).map C) := by
  constructor
  · have h := LinearMap.finrank_range_add_finrank_ker Φ
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.ker Φ)
    have h3 : finrank K (Dual K M) = finrank K M := Subspace.dual_finrank_eq
    omega
  · have hA := finrank_map_add_finrank_inf_ker Φ (LinearMap.range C.dualMap)
    have hB := finrank_map_coannihilator C (LinearMap.ker Φ)
    omega

/-- Consequence used in the zero estimate: if every subspace has slope `≤ μ`, then `d ≤ μ e`. -/
theorem d_le_mu_e {K M E F : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [FiniteDimensional K M] [FiniteDimensional K E]
    (C : M →ₗ[K] E) (Φ : Dual K M →ₗ[K] F) (μ : ℚ)
    (hμ : ∀ S : Submodule K M, (finrank K S : ℚ) ≤ μ * finrank K ↥(S.map C)) :
    (finrank K ↥(LinearMap.range Φ) : ℚ)
      ≤ μ * finrank K ↥((LinearMap.range C.dualMap).map Φ) := by
  obtain ⟨h1, h2⟩ := slope_of_family C Φ
  rw [h1, h2]
  exact hμ _

end ExpAlpha
end

/- ClaudeLean.Perp -/
section
-- Orthogonal complements in K^ι for the dot product, and the slope identity in that language.


open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {ι γ : Type*} [Fintype ι] [Fintype γ]
open Classical

/-- `κ ↦ (v ↦ ∑ κ_a v_a)` -/
noncomputable def dotL : (ι → K) →ₗ[K] Dual K (ι → K) where
  toFun κ :=
    { toFun := fun v => ∑ a, κ a * v a
      map_add' := by
        intro x y
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Finset.mul_sum, mul_left_comm] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    show ∑ a, (x + y) a * v a = ∑ a, x a * v a + ∑ a, y a * v a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro v
    show ∑ a, (c • x) a * v a = c * ∑ a, x a * v a
    simp [Finset.mul_sum, mul_assoc]

theorem dotL_apply (κ v : ι → K) : dotL κ v = ∑ a, κ a * v a := rfl

theorem dotL_injective : Function.Injective (dotL : (ι → K) →ₗ[K] Dual K (ι → K)) := by
  rw [injective_iff_map_eq_zero]
  intro κ h
  funext a
  have h1 := congrArg (fun φ : Dual K (ι → K) => φ (Pi.single a 1)) h
  simpa [dotL_apply, Pi.single_apply] using h1

theorem dotL_surjective : Function.Surjective (dotL : (ι → K) →ₗ[K] Dual K (ι → K)) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := ι → K)).symm).mp dotL_injective

/-- orthogonal complement for the dot product -/
noncomputable def perp (N : Submodule K (ι → K)) : Submodule K (ι → K) :=
  (N.map dotL).dualCoannihilator

theorem mem_perp (N : Submodule K (ι → K)) (v : ι → K) :
    v ∈ perp N ↔ ∀ κ ∈ N, ∑ a, κ a * v a = 0 := by
  unfold perp
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h κ hκ
    exact h (dotL κ) (Submodule.mem_map_of_mem hκ)
  · intro h φ hφ
    obtain ⟨κ, hκ, rfl⟩ := Submodule.mem_map.mp hφ
    exact h κ hκ

theorem finrank_map_dotL (N : Submodule K (ι → K)) : finrank K (N.map dotL) = finrank K N :=
  (Submodule.equivMapOfInjective dotL dotL_injective N).finrank_eq.symm

/-- the span of the rows of a matrix -/
noncomputable def rowSp (Cm : Matrix γ ι K) : Submodule K (ι → K) :=
  LinearMap.range (Cm.transpose.mulVecLin)

theorem dotL_adj (Cm : Matrix γ ι K) (lam : γ → K) (v : ι → K) :
    dotL (Cm.transpose.mulVec lam) v = dotL lam (Cm.mulVec v) := by
  simp only [dotL_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem range_dualMap_eq (Cm : Matrix γ ι K) :
    LinearMap.range (Cm.mulVecLin).dualMap = (rowSp Cm).map dotL := by
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    obtain ⟨lam, rfl⟩ := dotL_surjective ψ
    refine ⟨Cm.transpose.mulVec lam, ⟨lam, rfl⟩, ?_⟩
    apply LinearMap.ext
    intro v
    rw [LinearMap.dualMap_apply, Matrix.mulVecLin_apply]
    exact dotL_adj Cm lam v
  · rintro ⟨κ, ⟨lam, rfl⟩, rfl⟩
    refine ⟨dotL lam, ?_⟩
    apply LinearMap.ext
    intro v
    rw [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
    exact (dotL_adj Cm lam v).symm

theorem perp_finrank (N : Submodule K (ι → K)) :
    finrank K (perp N) + finrank K N = Fintype.card ι := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (N.map dotL)
  rw [finrank_map_dotL, Module.finrank_fintype_fun_eq_card] at h
  unfold perp
  omega

/-- `dim C(N^⊥) = dim (rows + N) - dim N` -/
theorem perp_map_finrank (Cm : Matrix γ ι K) (N : Submodule K (ι → K)) :
    finrank K ((perp N).map Cm.mulVecLin) + finrank K N = finrank K ↥(rowSp Cm ⊔ N) := by
  have h := finrank_map_coannihilator Cm.mulVecLin (N.map dotL)
  rw [range_dualMap_eq, ← Submodule.map_inf dotL dotL_injective, finrank_map_dotL,
    finrank_map_dotL] at h
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (rowSp Cm) N
  unfold perp
  omega

end ExpAlpha
end

/- ClaudeLean.ZeroCore -/
section
-- The zero estimate in core form (paper, Lemma 3.8 + Lemma 3.4 => first half of Proposition 3.12).



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι γ : Type*} [Fintype ι] [Fintype γ]
open Classical
set_option linter.unusedSectionVars false

/-- a subspace of `K^ι` is graded (by the exponents `ω`) if it is stable under the projections
onto the coordinates with a given exponent -/
def IsGraded (ω : ι → K) (S : Submodule K (ι → K)) : Prop :=
  ∀ v ∈ S, ∀ u : K, (fun a => if ω a = u then v a else 0) ∈ S

theorem relSub_graded (ω : ι → K) (P : ι → K[X]) : IsGraded ω (relSub ω P) := by
  intro κ hκ u u'
  by_cases h : u' = u
  · subst h
    refine Eq.trans ?_ (hκ u')
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : ω a = u' <;> simp [ha]
  · apply Finset.sum_eq_zero
    intro a _
    by_cases ha : ω a = u'
    · simp [ha, h]
    · simp [ha]

theorem perp_graded (ω : ι → K) (N : Submodule K (ι → K)) (hN : IsGraded ω N) :
    IsGraded ω (perp N) := by
  intro v hv u
  rw [mem_perp] at hv ⊢
  intro κ hκ
  refine Eq.trans ?_ (hv _ (hN κ hκ u))
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : ω a = u <;> simp [ha]

theorem rowSp_le_of_rows (Cm : Matrix γ ι K) (V : Submodule K (ι → K))
    (hrows : ∀ A, (fun a => Cm A a) ∈ V) : rowSp Cm ≤ V := by
  rintro v ⟨lam, rfl⟩
  have h : Cm.transpose.mulVecLin lam = ∑ A, lam A • (fun a => Cm A a) := by
    funext a
    rw [Matrix.mulVecLin_apply, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro A _
    ring
  rw [h]
  exact Submodule.sum_mem _ (fun A _ => Submodule.smul_mem _ _ (hrows A))

/-- **Zero estimate, core form.**  `P_a exp(ω_a x)` a family with `deg P_a ≤ H`; the forms
`L_A = ∑_a C_{A,a} P_a exp(ω_a x)` vanish to order `T ≥ (μ - ε) H` at `0`, where every graded
subspace has slope `≤ μ`.  Then a combination of the functions vanishing at `x0 ≠ 0` to order
`M0 ≥ ε |γ| H + |γ| |ι| + |ι| + 1` is a linear relation among the functions. -/
theorem zero_estimate_core (ω : ι → K) (P : ι → K[X]) (H : ℕ) (hdeg : ∀ a, (P a).natDegree ≤ H)
    (Cm : Matrix γ ι K) (T : ℕ) (hrows : ∀ A, (fun a => Cm A a) ∈ vanishG ω P 0 T)
    (μ ε : ℚ) (hε : 0 ≤ ε)
    (hslope : ∀ S : Submodule K (ι → K), IsGraded ω S →
      (finrank K S : ℚ) ≤ μ * finrank K (S.map Cm.mulVecLin))
    (hT : (μ - ε) * H ≤ T) (x0 : K) (hx0 : x0 ≠ 0) (M0 : ℕ)
    (hM0 : ε * Fintype.card γ * H + Fintype.card γ * Fintype.card ι + Fintype.card ι + 1
      ≤ (M0 : ℚ)) :
    vanishG ω P x0 M0 ≤ relSub ω P := by
  have h1 := perp_finrank (relSub ω P)
  have h2 := perp_map_finrank Cm (relSub ω P)
  have hsl := hslope (perp (relSub ω P)) (perp_graded ω _ (relSub_graded ω P))
  have hle : rowSp Cm ⊔ relSub ω P ≤ vanishG ω P 0 T :=
    sup_le (rowSp_le_of_rows Cm _ hrows) (relSub_le_vanishG ω P 0 T)
  have h3 := Submodule.finrank_mono hle
  have h4 := Submodule.finrank_mono (relSub_le_vanishG ω P 0 T)
  have h5 : finrank K ((perp (relSub ω P)).map Cm.mulVecLin) ≤ Fintype.card γ := by
    have h := Submodule.finrank_le ((perp (relSub ω P)).map Cm.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = finrank K (relSub ω P) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = finrank K (perp (relSub ω P)) := ⟨_, rfl⟩
  obtain ⟨eL, heL⟩ : ∃ eL : ℕ, eL = finrank K ((perp (relSub ω P)).map Cm.mulVecLin) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = finrank K (vanishG ω P 0 T) - r := ⟨_, rfl⟩
  rw [← hr, ← hd] at h1
  rw [← hr, ← heL] at h2
  rw [← hd, ← heL] at hsl
  rw [← hr] at h4
  rw [← heL] at h5
  have hgen := wronskian_lemma_gen ω P H hdeg T d e (by rw [← hr]; omega) (by rw [← hr]; omega)
  have heLe : eL ≤ e := by omega
  have hdι : d ≤ Fintype.card ι := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = T - (d - 1) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = d * H - e * t := ⟨_, rfl⟩
  -- arithmetic in ℚ
  have A1 : (d : ℚ) * H ≤ μ * eL * H := mul_le_mul_of_nonneg_right hsl (Nat.cast_nonneg H)
  have A2 : (eL : ℚ) * ((μ - ε) * H) ≤ eL * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg eL)
  have htq : (T : ℚ) ≤ t + ((d - 1 : ℕ) : ℚ) := by
    have h : T ≤ t + (d - 1) := by omega
    exact_mod_cast h
  have A3 : (eL : ℚ) * T ≤ eL * (t + ((d - 1 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left htq (Nat.cast_nonneg eL)
  have heLeq : (eL : ℚ) ≤ e := by exact_mod_cast heLe
  have A4 : (eL : ℚ) * t ≤ e * t := mul_le_mul_of_nonneg_right heLeq (Nat.cast_nonneg t)
  have P1 : (0 : ℚ) ≤ ε * eL * H :=
    mul_nonneg (mul_nonneg hε (Nat.cast_nonneg eL)) (Nat.cast_nonneg H)
  have P2 : (0 : ℚ) ≤ eL * ((d - 1 : ℕ) : ℚ) := mul_nonneg (Nat.cast_nonneg eL) (Nat.cast_nonneg _)
  have hXq : (X : ℚ) ≤ ε * eL * H + eL * ((d - 1 : ℕ) : ℚ) := by
    by_cases hc : e * t ≤ d * H
    · have hXc : (X : ℚ) = d * H - e * t := by
        rw [hX, Nat.cast_sub hc, Nat.cast_mul, Nat.cast_mul]
      rw [hXc]
      linarith
    · have hX0 : X = 0 := by omega
      rw [hX0, Nat.cast_zero]
      linarith
  have heLγ : (eL : ℚ) ≤ Fintype.card γ := by exact_mod_cast h5
  have B1 : ε * eL * H ≤ ε * Fintype.card γ * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heLγ hε) (Nat.cast_nonneg H)
  have hd1 : ((d - 1 : ℕ) : ℚ) ≤ Fintype.card ι := by
    have h : d - 1 ≤ Fintype.card ι := by omega
    exact_mod_cast h
  have B2 : (eL : ℚ) * ((d - 1 : ℕ) : ℚ) ≤ Fintype.card γ * Fintype.card ι :=
    mul_le_mul heLγ hd1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hN1q : ((X + (d - 1) + 1 : ℕ) : ℚ) ≤ M0 := by
    push_cast
    linarith
  have hN1 : X + (d - 1) + 1 ≤ M0 := by exact_mod_cast hN1q
  rw [hX, ht] at hN1
  intro lam hlam
  apply hgen.2 x0 hx0
  intro m hm
  exact hlam m (lt_of_lt_of_le hm hN1)

end ExpAlpha
end

/- ClaudeLean.RowsDet -/
section
-- Preparation of the Siegel step: for a solution whose coefficient vectors lie in a graded
-- subspace Sg, the vanishing of e = dim C(Sg) well-chosen forms implies the vanishing of all.




open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι γ : Type*} [Fintype ι] [Fintype γ]
open Classical
set_option linter.unusedSectionVars false

/-- coordinates on which a subspace `W` of `K^γ` is faithfully represented -/
theorem exists_coord_inj (W : Submodule K (γ → K)) :
    ∃ γ0 : Finset γ, γ0.card = finrank K W ∧ ∀ y ∈ W, (∀ A ∈ γ0, y A = 0) → y = 0 := by
  obtain ⟨s, hs, _, hcard⟩ := exists_coord_complement W
  refine ⟨sᶜ, ?_, ?_⟩
  · rw [Finset.card_compl]
    omega
  · intro y hy h
    apply hs y hy
    intro a ha
    exact h a (Finset.mem_compl.mpr ha)

/-- a graded subspace is stable under multiplication by functions of the exponent -/
theorem graded_mul_fun (ω : ι → K) (S : Submodule K (ι → K)) (hS : IsGraded ω S)
    (v : ι → K) (hv : v ∈ S) (g : K → K) : (fun a => g (ω a) * v a) ∈ S := by
  have e : (fun a => g (ω a) * v a)
      = ∑ u ∈ Finset.univ.image ω, g u • (fun a => if ω a = u then v a else 0) := by
    funext a
    rw [Finset.sum_apply, Finset.sum_eq_single (ω a)]
    · simp
    · intro u _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_image_of_mem ω (Finset.mem_univ a)) h
  rw [e]
  exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (hS v hv u))

/-- the vector of `j`-th Taylor coefficients of the functions `P_a exp(ω_a x)` lies in `Sg` -/
theorem coeffvec_mem (ω : ι → K) (P : ι → K[X]) (Sg : Submodule K (ι → K)) (hSg : IsGraded ω Sg)
    (hP : ∀ k, (fun a => (P a).coeff k) ∈ Sg) (j : ℕ) :
    (fun a => PowerSeries.coeff j ((P a : PowerSeries K) * E (ω a))) ∈ Sg := by
  have e : (fun a => PowerSeries.coeff j ((P a : PowerSeries K) * E (ω a)))
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          (fun a => ((ω a) ^ (p : ℕ × ℕ).2 / ((p : ℕ × ℕ).2.factorial : K)) * (P a).coeff (p : ℕ × ℕ).1) := by
    funext a
    rw [PowerSeries.coeff_mul, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [Polynomial.coeff_coe, coeff_E, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ (fun p _ =>
    graded_mul_fun ω Sg hSg _ (hP p.1) (fun u => u ^ p.2 / (p.2.factorial : K)))

/-- **Reduction of the conditions.**  If the coefficient vectors of `P` lie in the graded subspace
`Sg`, and `γ0` is a set of rows on which `C(Sg)` is faithfully represented, then the vanishing to
order `T` of the forms `L_A`, `A ∈ γ0`, implies the vanishing of all the forms. -/
theorem rows_of_subrows (ω : ι → K) (P : ι → K[X]) (Cm : Matrix γ ι K)
    (Sg : Submodule K (ι → K)) (hSg : IsGraded ω Sg) (hP : ∀ k, (fun a => (P a).coeff k) ∈ Sg)
    (γ0 : Finset γ)
    (hγ0 : ∀ y ∈ Sg.map Cm.mulVecLin, (∀ A ∈ γ0, y A = 0) → y = 0) (T : ℕ)
    (h0 : ∀ A ∈ γ0, (fun a => Cm A a) ∈ vanishG ω P 0 T) :
    ∀ A, (fun a => Cm A a) ∈ vanishG ω P 0 T := by
  have hcoef : ∀ (A : γ) (j : ℕ), PowerSeries.coeff j (gps ω P (fun a => Cm A a) 0)
      = Cm.mulVec (fun a => PowerSeries.coeff j ((P a : PowerSeries K) * E (ω a))) A := by
    intro A j
    rw [gps_zero_eq, map_sum]
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul]
  intro A
  rw [mem_vanishG_iff_dvd, PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [hcoef]
  have hy := hγ0 _ (Submodule.mem_map_of_mem (f := Cm.mulVecLin) (coeffvec_mem ω P Sg hSg hP j))
    (by
      intro A' hA'
      have h1 := (mem_vanishG_iff_dvd _ _ _ _).mp (h0 A' hA')
      rw [PowerSeries.X_pow_dvd_iff] at h1
      have h2 := h1 j hj
      rw [hcoef] at h2
      exact h2)
  exact congrFun hy A

end ExpAlpha
end

/- ClaudeLean.SiegelSys -/
section
-- Proposition 3.10: construction of the solution P by Siegel's lemma over the number field K.





open Polynomial Module NumberField

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

universe u v
variable {K : Type u} [Field K] [NumberField K] {ι : Type*} {γ : Type v} [Fintype ι] [Fintype γ]
variable {d : ℕ}


/-- **Siegel's construction.**  `s_j` an integral basis of the graded subspace `Sg`, `γ0` a row set
on which `C(Sg)` is faithfully represented.  If `|γ0| T < d (H+1)` there is `ξ ≠ 0` with bounded
house such that `P = polyOf (gOf s H ξ) H` is nonzero and all forms `L_A` vanish to order `T`. -/
theorem siegel_solution (ω : ι → K) (Cm : Matrix γ ι K) (Sg : Submodule K (ι → K))
    (hSg : IsGraded ω Sg) (D : 𝓞 K) (ωI : ι → 𝓞 K) (CI : Matrix γ ι (𝓞 K))
    (hωI : ∀ a, (algebraMap (𝓞 K) K) (ωI a) = (algebraMap (𝓞 K) K) D * ω a) (hCI : ∀ A a, (algebraMap (𝓞 K) K) (CI A a) = Cm A a) (hD : (algebraMap (𝓞 K) K) D ≠ 0)
    (s : Fin d → ι → 𝓞 K) (hsmem : ∀ j, (fun a => (algebraMap (𝓞 K) K) (s j a)) ∈ Sg)
    (hsli : ∀ t : Fin d → K, (∀ a, ∑ j, t j * (algebraMap (𝓞 K) K) (s j a) = 0) → t = 0)
    (γ0 : Finset γ) (hγ0 : ∀ y ∈ Sg.map Cm.mulVecLin, (∀ A ∈ γ0, y A = 0) → y = 0) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ (H T : ℕ) (A : ℝ), 0 < γ0.card * T → γ0.card * T < d * (H + 1) → 1 ≤ A →
      (∀ r c, house ((algebraMap (𝓞 K) K) (sMat D ωI CI s H T γ0 r c)) ≤ A) →
      ∃ ξ : Fin d × Fin (H + 1) → 𝓞 K,
        (∀ l, house ((algebraMap (𝓞 K) K) (ξ l)) ≤ c0 * (c0 * ((d * (H + 1) : ℕ) : ℝ) * A)
          ^ (((γ0.card * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((γ0.card * T : ℕ) : ℝ)))) ∧
        polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H ≠ 0 ∧
        ∀ A', (fun a => Cm A' a) ∈ vanishG ω (polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H) 0 T := by
  obtain ⟨c0, hc0, hS⟩ := siegelK.{u, v, 0} K
  refine ⟨c0, hc0, ?_⟩
  intro H T A hp hpq hA1 hA
  have hcα : Fintype.card (γ0 × Fin T) = γ0.card * T := by simp
  have hcβ : Fintype.card (Fin d × Fin (H + 1)) = d * (H + 1) := by simp
  obtain ⟨ξ, hξ0, hmul, hb⟩ := hS (γ0 × Fin T) (Fin d × Fin (H + 1)) (sMat D ωI CI s H T γ0) A
    (by rw [hcα]; exact hp) (by rw [hcα, hcβ]; exact hpq) hA1 hA
  refine ⟨ξ, ?_, ?_, ?_⟩
  · intro l
    have h := hb l
    rw [hcα, hcβ] at h
    exact h
  · intro hP0
    apply hξ0
    have hk : ∀ k : Fin (H + 1), (fun j => (algebraMap (𝓞 K) K) (ξ (j, k))) = 0 := by
      intro k
      apply hsli
      intro a
      have h1 := coeff_polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H (gOf_zero s H ξ) a k.val
      rw [hP0] at h1
      simp only [Pi.zero_apply, Polynomial.coeff_zero] at h1
      have hk0 : (k.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : (algebraMap (𝓞 K) K) (gOf s H ξ a k.val) = 0 := by
        rcases div_eq_zero_iff.mp h1.symm with h | h
        · exact h
        · exact absurd h hk0
      rw [gOf_fin, map_sum] at h2
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, mul_comm]
    funext l
    obtain ⟨j, k⟩ := l
    have h3 : (algebraMap (𝓞 K) K) (ξ (j, k)) = 0 := congrFun (hk k) j
    apply NumberField.RingOfIntegers.coe_injective
    show (algebraMap (𝓞 K) K) (ξ (j, k)) = (algebraMap (𝓞 K) K) 0
    rw [map_zero]
    exact h3
  · have hPcoef : ∀ k, (fun a => (polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H a).coeff k) ∈ Sg := by
      intro k
      have e : (fun a => (polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H a).coeff k)
          = fun a => (algebraMap (𝓞 K) K) (gOf s H ξ a k) / (k.factorial : K) :=
        funext (fun a => coeff_polyOf (algebraMap (𝓞 K) K) _ H (gOf_zero s H ξ) a k)
      rw [e]
      by_cases hk : k < H + 1
      · have e2 : (fun a => (algebraMap (𝓞 K) K) (gOf s H ξ a k) / (k.factorial : K))
            = ∑ j, ((algebraMap (𝓞 K) K) (ξ (j, ⟨k, hk⟩)) / (k.factorial : K)) • (fun a => (algebraMap (𝓞 K) K) (s j a)) := by
          funext a
          have h1 : gOf s H ξ a k = ∑ j, s j a * ξ (j, ⟨k, hk⟩) := gOf_fin s H ξ a ⟨k, hk⟩
          rw [h1, map_sum, Finset.sum_div, Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_mul]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [e2]
        exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hsmem j))
      · have e2 : (fun a => (algebraMap (𝓞 K) K) (gOf s H ξ a k) / (k.factorial : K)) = 0 := by
          funext a
          simp [gOf_zero s H ξ a k (by omega)]
        rw [e2]
        exact Submodule.zero_mem _
    apply rows_of_subrows ω _ Cm Sg hSg hPcoef γ0 hγ0 T
    intro A' hA'
    rw [mem_vanishG_iff_dvd, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have h1 : (algebraMap (𝓞 K) K) ((sMat D ωI CI s H T γ0).mulVec ξ (⟨A', hA'⟩, ⟨m, hm⟩))
        = (m.factorial : K) * ((algebraMap (𝓞 K) K) D) ^ m * PowerSeries.coeff m
            (gps ω (polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H) (fun a => Cm A' a) 0) :=
      mulVec_sMat (algebraMap (𝓞 K) K) ω Cm D ωI CI hωI hCI s H T γ0 ξ (⟨A', hA'⟩, ⟨m, hm⟩)
    rw [hmul] at h1
    simp only [Pi.zero_apply, map_zero] at h1
    have hm0 : ((m.factorial : K) * ((algebraMap (𝓞 K) K) D) ^ m) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (pow_ne_zero m hD)
    exact (mul_eq_zero.mp h1.symm).resolve_left hm0

/-- the entries of the Siegel matrix have house at most `2^T hD^H |ι| Cc Cs R1^T` -/
theorem house_sMat_le (D : 𝓞 K) (ωI : ι → 𝓞 K) (CI : Matrix γ ι (𝓞 K)) (s : Fin d → ι → 𝓞 K)
    (H T : ℕ) (γ0 : Finset γ) (hD Cc Cs R1 : ℝ) (hD1 : 1 ≤ hD) (hDb : house ((algebraMap (𝓞 K) K) D) ≤ hD)
    (hCc0 : 0 ≤ Cc) (hCs0 : 0 ≤ Cs) (hCc : ∀ A a, house ((algebraMap (𝓞 K) K) (CI A a)) ≤ Cc)
    (hCs : ∀ j a, house ((algebraMap (𝓞 K) K) (s j a)) ≤ Cs) (hR : ∀ a, house ((algebraMap (𝓞 K) K) (ωI a)) ≤ R1) (hR1 : 1 ≤ R1)
    (r : γ0 × Fin T) (c : Fin d × Fin (H + 1)) :
    house ((algebraMap (𝓞 K) K) (sMat D ωI CI s H T γ0 r c))
      ≤ 2 ^ T * hD ^ H * ((Fintype.card ι : ℝ) * (Cc * Cs * R1 ^ T)) := by
  show house ((algebraMap (𝓞 K) K) (((r.2.val.choose c.2.val : ℕ) : 𝓞 K) * D ^ c.2.val *
    ∑ a, CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val))) ≤ _
  rw [map_mul, map_mul, map_natCast, map_pow, map_sum]
  have hm : r.2.val < T := r.2.isLt
  have hk : c.2.val < H + 1 := c.2.isLt
  have hR0 : (0 : ℝ) ≤ R1 := by linarith
  have hD0 : (0 : ℝ) ≤ hD := by linarith
  have hchoose : ((r.2.val.choose c.2.val : ℕ) : ℝ) ≤ 2 ^ T := by
    have h : r.2.val.choose c.2.val ≤ 2 ^ T :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hm.le)
    exact_mod_cast h
  have hpow : house (((algebraMap (𝓞 K) K) D) ^ c.2.val) ≤ hD ^ H := by
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hDb _).trans (pow_le_pow_right₀ hD1 (by omega))
  have h1 : house (((r.2.val.choose c.2.val : ℕ) : K) * ((algebraMap (𝓞 K) K) D) ^ c.2.val) ≤ 2 ^ T * hD ^ H :=
    (house_natCast_mul_le _ _).trans
      (mul_le_mul hchoose hpow (house_nonneg _) (pow_nonneg (by norm_num) _))
  have ht : ∀ a ∈ (Finset.univ : Finset ι),
      house ((algebraMap (𝓞 K) K) (CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val))) ≤ Cc * Cs * R1 ^ T := by
    intro a _
    rw [map_mul, map_mul, map_pow]
    have e1 := house_mul_le ((algebraMap (𝓞 K) K) (CI (r.1 : γ) a) * (algebraMap (𝓞 K) K) (s c.1 a)) ((algebraMap (𝓞 K) K) (ωI a) ^ (r.2.val - c.2.val))
    have e2 := house_mul_le ((algebraMap (𝓞 K) K) (CI (r.1 : γ) a)) ((algebraMap (𝓞 K) K) (s c.1 a))
    have e3 : house ((algebraMap (𝓞 K) K) (ωI a) ^ (r.2.val - c.2.val)) ≤ R1 ^ T := by
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (hR a) _).trans (pow_le_pow_right₀ hR1 (by omega))
    have e4 : house ((algebraMap (𝓞 K) K) (CI (r.1 : γ) a)) * house ((algebraMap (𝓞 K) K) (s c.1 a)) ≤ Cc * Cs :=
      mul_le_mul (hCc _ _) (hCs _ _) (house_nonneg _) hCc0
    exact e1.trans (mul_le_mul (e2.trans e4) e3 (house_nonneg _) (mul_nonneg hCc0 hCs0))
  have h2 : house (∑ a, (algebraMap (𝓞 K) K) (CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val)))
      ≤ (Fintype.card ι : ℝ) * (Cc * Cs * R1 ^ T) := by
    refine (house_sum_le_sum_house _ _).trans ?_
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (house_mul_le _ _).trans (mul_le_mul h1 h2 (house_nonneg _)
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hD0 _)))

end ExpAlpha
end

/- ClaudeLean.Package1 -/
section
-- The integral approximating coefficients for the graded system.





open Polynomial Module

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

section generic
variable {K : Type*} [Field K] [CharZero K] {R : Type*} [CommRing R] (φ : R →+* K)
variable {n : ℕ} {Ω : Finset K}

/-- `q_{m,i} = ∑_w ∑_k (H!/k!) GI_m((i,w),k)`, so that `φ(q_{m,i}) = H! D^m p_{m,i}` -/
noncomputable def qI (D' : R) (ωI : Fin n × Ω → R) (g : Fin n × Ω → ℕ → R) (H m : ℕ)
    (i : Fin n) : R :=
  ∑ w : Ω, ∑ k ∈ Finset.range (H + 1),
    ((H.factorial / k.factorial : ℕ) : R) * GI D' ωI g m (i, w) k

theorem map_qI (D' : R) (ωI : Fin n × Ω → R) (hωI : ∀ a, φ (ωI a) = φ D' * omG n Ω a)
    (g : Fin n × Ω → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (m : ℕ) (i : Fin n) :
    φ (qI D' ωI g H m i) = (H.factorial : K) * φ D' ^ m * pm Ω (polyOf φ g H) m i := by
  unfold qI pm
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (eval_one_Q_integral φ (omG n Ω) D' ωI hωI g H hg m (i, w)).symm

/-- the vectors `q_m`, `m < M0`, span `K^n` as soon as the zero estimate holds at `x0 = 1` -/
theorem span_qI (D' : R) (hD' : φ D' ≠ 0) (ωI : Fin n × Ω → R)
    (hωI : ∀ a, φ (ωI a) = φ D' * omG n Ω a)
    (g : Fin n × Ω → ℕ → R) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0) (M0 : ℕ)
    (hsp : ∀ u : Fin n → K,
      (fun p : Fin n × Ω => u p.1) ∈ vanishG (omG n Ω) (polyOf φ g H) 1 M0 → u = 0)
    (u : Fin n → K) (hu : ∀ m : Fin M0, ∑ i, u i * φ (qI D' ωI g H (m : ℕ) i) = 0) : u = 0 := by
  apply hsp
  intro m hm
  have h : ∑ i, u i * φ (qI D' ωI g H m i) = 0 := hu ⟨m, hm⟩
  have h' : (H.factorial : K) * φ D' ^ m * ∑ i, u i * pm Ω (polyOf φ g H) m i = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    rw [map_qI φ D' ωI hωI g H hg m i]
    ring
  have hne : (H.factorial : K) * φ D' ^ m ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero H)) (pow_ne_zero m hD')
  have h2 := (mul_eq_zero.mp h').resolve_left hne
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ h2
  apply Finset.sum_congr rfl
  intro i _
  show ∑ w : Ω, u i * (Q (omG n Ω) (polyOf φ g H) m (i, w)).eval 1
    = u i * ∑ w : Ω, (Q (omG n Ω) (polyOf φ g H) m (i, w)).eval 1
  rw [Finset.mul_sum]

end generic

section numberfield
open NumberField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}


theorem house_neg_le (x : K) : house (-x) ≤ house x := by
  have e : -x = ((-1 : ℤ) : K) * x := by simp
  rw [e]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast]
  simp

theorem house_qI_le {Ω : Finset K} (D' : 𝓞 K) (ωI : Fin n × Ω → 𝓞 K)
    (g : Fin n × Ω → ℕ → 𝓞 K) (H : ℕ) (hD Rh Bh : ℝ) (hD0 : 0 ≤ hD) (hRh0 : 0 ≤ Rh)
    (hDb : house ((algebraMap (𝓞 K) K) D') ≤ hD) (hRb : ∀ a, house ((algebraMap (𝓞 K) K) (ωI a)) ≤ Rh)
    (hgb : ∀ a k, house ((algebraMap (𝓞 K) K) (g a k)) ≤ Bh) (m : ℕ) (i : Fin n) :
    house ((algebraMap (𝓞 K) K) (qI D' ωI g H m i))
      ≤ (Ω.card : ℝ) * (((H : ℝ) + 1) * ((H.factorial : ℝ) * ((hD + Rh) ^ m * Bh))) := by
  unfold qI
  rw [map_sum]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_sum (fun w _ =>
    house_numer_le (algebraMap (𝓞 K) K) D' ωI g H hD Rh Bh hD0 hRh0 hDb hRb hgb m (i, w))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

theorem house_gOf_le {ι : Type*} [Fintype ι] {d : ℕ} (s : Fin d → ι → 𝓞 K) (H : ℕ)
    (ξ : Fin d × Fin (H + 1) → 𝓞 K) (Cs ξB : ℝ) (hCs0 : 0 ≤ Cs) (hξB0 : 0 ≤ ξB)
    (hs : ∀ j a, house ((algebraMap (𝓞 K) K) (s j a)) ≤ Cs) (hξ : ∀ l, house ((algebraMap (𝓞 K) K) (ξ l)) ≤ ξB) (a : ι) (k : ℕ) :
    house ((algebraMap (𝓞 K) K) (gOf s H ξ a k)) ≤ (d : ℝ) * (Cs * ξB) := by
  by_cases h : k < H + 1
  · have e : gOf s H ξ a k = ∑ j, s j a * ξ (j, ⟨k, h⟩) := gOf_fin s H ξ a ⟨k, h⟩
    rw [e, map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        house ((algebraMap (𝓞 K) K) (s j a * ξ (j, ⟨k, h⟩))) ≤ Cs * ξB := by
      intro j _
      rw [map_mul]
      exact (house_mul_le _ _).trans (mul_le_mul (hs j a) (hξ _) (house_nonneg _) hCs0)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [gOf_zero s H ξ a k (by omega), map_zero, house_zero']
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCs0 hξB0)

variable {𝔅 : Type*} [Fintype 𝔅]

/-- integral exponents and integral matrix of the graded system `Ω = (N-1)B`, `Γ = NB` -/
theorem exists_system_data (bI : 𝔅 → 𝓞 K) (D : ℕ) (b : 𝔅 → K)
    (hbI : ∀ β, (D : K) * b β = (algebraMap (𝓞 K) K) (bI β)) (cI : Fin n → 𝔅 → 𝓞 K) (N : ℕ) :
    ∃ (ωI : Fin n × (sumB b (N - 1)) → 𝓞 K)
      (CI : Matrix (sumB b N) (Fin n × (sumB b (N - 1))) (𝓞 K)),
      (∀ a, (algebraMap (𝓞 K) K) (ωI a) = (algebraMap (𝓞 K) K) ((D : ℕ) : 𝓞 K) * omG n (sumB b (N - 1)) a) ∧
      (∀ A a, (algebraMap (𝓞 K) K) (CI A a)
        = CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) (sumB b (N - 1)) (sumB b N) A a) ∧
      (∀ a, house ((algebraMap (𝓞 K) K) (ωI a)) ≤ (N : ℝ) * ∑ β, house ((algebraMap (𝓞 K) K) (bI β))) ∧
      (∀ A a, house ((algebraMap (𝓞 K) K) (CI A a)) ≤ ∑ i, ∑ β, house ((algebraMap (𝓞 K) K) (cI i β))) := by
  have hz := fun w : (sumB b (N - 1)) => sumB_integral bI D b hbI (N - 1) (w : K) w.2
  choose z hz1 hz2 using hz
  refine ⟨fun a => - z a.2,
    fun A a => ∑ β, if b β + (a.2 : K) = (A : K) then cI a.1 β else 0, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [map_neg, hz1, map_natCast]
    show -((D : K) * (a.2 : K)) = (D : K) * -(a.2 : K)
    ring
  · intro A a
    rw [map_sum]
    show _ = ∑ β, if b β + (a.2 : K) = (A : K) then (algebraMap (𝓞 K) K) (cI a.1 β) else 0
    apply Finset.sum_congr rfl
    intro β _
    split_ifs <;> simp
  · intro a
    rw [map_neg]
    refine (house_neg_le _).trans ((hz2 a.2).trans ?_)
    have hsum : 0 ≤ ∑ β, house ((algebraMap (𝓞 K) K) (bI β)) := Finset.sum_nonneg (fun β _ => house_nonneg _)
    have hN : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    exact mul_le_mul_of_nonneg_right hN hsum
  · intro A a
    rw [map_sum]
    refine (house_sum_le_sum_house _ _).trans ?_
    have h1 : ∀ β ∈ (Finset.univ : Finset 𝔅),
        house ((algebraMap (𝓞 K) K) (if b β + (a.2 : K) = (A : K) then cI a.1 β else 0))
          ≤ house ((algebraMap (𝓞 K) K) (cI a.1 β)) := by
      intro β _
      split_ifs
      · exact le_refl _
      · rw [map_zero, house_zero']
        exact house_nonneg _
    refine (Finset.sum_le_sum h1).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ β, house ((algebraMap (𝓞 K) K) (cI i β)))
      (fun i _ => Finset.sum_nonneg (fun β _ => house_nonneg _)) (Finset.mem_univ a.1)

end numberfield

end ExpAlpha
end

/- ClaudeLean.ExpTail -/
section
-- Tail of the exponential series:  |exp z - ∑_{m<r} z^m/m!| ≤ |z|^r/r! · exp|z|.


namespace ExpAlpha

theorem real_exp_tail (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)
      ≤ t ^ n / (n.factorial : ℝ) * Real.exp t := by
  have h1 : HasSum (fun m : ℕ => t ^ m / (m.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h2 : HasSum (fun k : ℕ => t ^ (k + n) / ((k + n).factorial : ℝ))
      (Real.exp t - ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ)) :=
    (hasSum_nat_add_iff' n).mpr h1
  have h3 : HasSum (fun k : ℕ => t ^ n / (n.factorial : ℝ) * (t ^ k / (k.factorial : ℝ)))
      (t ^ n / (n.factorial : ℝ) * Real.exp t) := h1.mul_left _
  refine hasSum_le ?_ h2 h3
  intro k
  have hf : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + n).factorial : ℝ) := by
    have hd : n.factorial * (k + n - n).factorial ∣ (k + n).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_left n k)
    rw [Nat.add_sub_cancel] at hd
    have h := Nat.le_of_dvd (Nat.factorial_pos _) hd
    exact_mod_cast h
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  show t ^ (k + n) / ((k + n).factorial : ℝ) ≤ t ^ n / (n.factorial : ℝ) * (t ^ k / (k.factorial : ℝ))
  have e : t ^ n / (n.factorial : ℝ) * (t ^ k / (k.factorial : ℝ))
      = t ^ (k + n) / ((n.factorial : ℝ) * (k.factorial : ℝ)) := by
    rw [div_mul_div_comm, ← pow_add, add_comm n k]
  rw [e]
  exact div_le_div_of_nonneg_left (pow_nonneg ht _) (mul_pos hn hk) hf

theorem complex_exp_tail (z : ℂ) (r : ℕ) :
    ‖Complex.exp z - ∑ m ∈ Finset.range r, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ r / (r.factorial : ℝ) * Real.exp ‖z‖ :=
  (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z r).trans (real_exp_tail ‖z‖ (norm_nonneg z) r)

end ExpAlpha
end

/- ClaudeLean.TailId -/
section
-- Value at 1 of Q(x) exp(ω x), minus its first J Taylor coefficients, through exponential tails.




open Polynomial

namespace ExpAlpha

theorem eval_one_mul_exp (Qc : ℂ[X]) (ω : ℂ) (J : ℕ) :
    Qc.eval 1 * Complex.exp ω
        - ∑ j ∈ Finset.range J, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)
      = ∑ k ∈ Finset.range (Qc.natDegree + 1), Qc.coeff k *
          (Complex.exp ω - ∑ i ∈ Finset.range (J - k), ω ^ i / (i.factorial : ℂ)) := by
  have hc : ∀ j, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j,
          Qc.coeff p.1 * (ω ^ p.2 / (p.2.factorial : ℂ)) := by
    intro j
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Polynomial.coeff_coe, coeff_E]
  have hd := sum_antidiagonal_range (fun k i => Qc.coeff k * (ω ^ i / (i.factorial : ℂ))) J
  have hev : Qc.eval 1 = ∑ k ∈ Finset.range (Qc.natDegree + 1), Qc.coeff k := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have h1 : ∀ k, J ≤ k →
      (∑ i ∈ Finset.range (J - k), Qc.coeff k * (ω ^ i / (i.factorial : ℂ))) = 0 := by
    intro k hk
    have e : J - k = 0 := by omega
    rw [e]
    simp
  have h2 : ∀ k, Qc.natDegree + 1 ≤ k →
      (∑ i ∈ Finset.range (J - k), Qc.coeff k * (ω ^ i / (i.factorial : ℂ))) = 0 := by
    intro k hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hsw : ∑ k ∈ Finset.range J, ∑ i ∈ Finset.range (J - k),
        Qc.coeff k * (ω ^ i / (i.factorial : ℂ))
      = ∑ k ∈ Finset.range (Qc.natDegree + 1), ∑ i ∈ Finset.range (J - k),
        Qc.coeff k * (ω ^ i / (i.factorial : ℂ)) :=
    (range_sum_eq _ J (max J (Qc.natDegree + 1)) h1 (le_max_left _ _)).symm.trans
      (range_sum_eq _ (Qc.natDegree + 1) (max J (Qc.natDegree + 1)) h2 (le_max_right _ _))
  rw [Finset.sum_congr rfl (fun j _ => hc j), hd, hsw, hev, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_sub, Finset.mul_sum]

/-- the resulting bound: with `|coeff| ≤ B`, `deg ≤ H`, `H ≤ J`, `|ω| ≤ R`, `1 ≤ R` -/
theorem norm_eval_one_mul_exp_le (Qc : ℂ[X]) (ω : ℂ) (J H : ℕ) (hH : Qc.natDegree ≤ H)
    (hHJ : H ≤ J) (B R : ℝ) (hB : ∀ k, ‖Qc.coeff k‖ ≤ B) (hR : ‖ω‖ ≤ R) (hR1 : 1 ≤ R) :
    ‖Qc.eval 1 * Complex.exp ω
        - ∑ j ∈ Finset.range J, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)‖
      ≤ (H + 1) * (B * (R ^ J / ((J - H).factorial : ℝ) * Real.exp R)) := by
  rw [eval_one_mul_exp]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hterm : ∀ k ∈ Finset.range (Qc.natDegree + 1),
      ‖Qc.coeff k * (Complex.exp ω - ∑ i ∈ Finset.range (J - k), ω ^ i / (i.factorial : ℂ))‖
        ≤ B * (R ^ J / ((J - H).factorial : ℝ) * Real.exp R) := by
    intro k hk
    have hk' : k ≤ H := by
      have := Finset.mem_range.mp hk
      omega
    rw [norm_mul]
    have ht := complex_exp_tail ω (J - k)
    have hfac : ((J - H).factorial : ℝ) ≤ ((J - k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfpos : (0 : ℝ) < ((J - H).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hpow : ‖ω‖ ^ (J - k) ≤ R ^ J :=
      (pow_le_pow_left₀ (norm_nonneg _) hR _).trans (pow_le_pow_right₀ hR1 (Nat.sub_le _ _))
    have hdiv : ‖ω‖ ^ (J - k) / ((J - k).factorial : ℝ) ≤ R ^ J / ((J - H).factorial : ℝ) :=
      div_le_div₀ (pow_nonneg hR0 _) hpow hfpos hfac
    have hexp : Real.exp ‖ω‖ ≤ Real.exp R := Real.exp_le_exp.mpr hR
    have h3 : ‖ω‖ ^ (J - k) / ((J - k).factorial : ℝ) * Real.exp ‖ω‖
        ≤ R ^ J / ((J - H).factorial : ℝ) * Real.exp R :=
      mul_le_mul hdiv hexp (Real.exp_pos _).le (div_nonneg (pow_nonneg hR0 _) hfpos.le)
    exact mul_le_mul (hB k) (ht.trans h3) (norm_nonneg _) hB0
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hc : ((Qc.natDegree + 1 : ℕ) : ℝ) ≤ (H : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hH
  exact mul_le_mul_of_nonneg_right hc
    (mul_nonneg hB0 (mul_nonneg (div_nonneg (pow_nonneg hR0 _) (Nat.cast_nonneg _))
      (Real.exp_pos _).le))

end ExpAlpha
end

/- ClaudeLean.TailId2 -/
section
-- The sharp tail estimate: coefficients bounded by B/k!  =>  remainder ≤ B e^R (1+R)^J / J!.


open Polynomial

namespace ExpAlpha

theorem norm_eval_one_mul_exp_le' (Qc : ℂ[X]) (ω : ℂ) (J : ℕ) (hdeg : Qc.natDegree ≤ J)
    (B R : ℝ) (hB : ∀ k, ‖Qc.coeff k‖ ≤ B / (k.factorial : ℝ)) (hR : ‖ω‖ ≤ R) (hR0 : 0 ≤ R) :
    ‖Qc.eval 1 * Complex.exp ω
        - ∑ j ∈ Finset.range J, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)‖
      ≤ B * Real.exp R / (J.factorial : ℝ) * (1 + R) ^ J := by
  rw [eval_one_mul_exp]
  have hB0 : 0 ≤ B := by
    have h := hB 0
    rw [Nat.factorial_zero, Nat.cast_one, div_one] at h
    exact (norm_nonneg _).trans h
  have hc0 : 0 ≤ B * Real.exp R / (J.factorial : ℝ) :=
    div_nonneg (mul_nonneg hB0 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hterm : ∀ k ∈ Finset.range (Qc.natDegree + 1),
      ‖Qc.coeff k * (Complex.exp ω - ∑ i ∈ Finset.range (J - k), ω ^ i / (i.factorial : ℂ))‖
        ≤ B * Real.exp R / (J.factorial : ℝ)
          * ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ)) := by
    intro k hk
    have hk' : k ≤ J := by
      have := Finset.mem_range.mp hk
      omega
    rw [norm_mul]
    have ht := complex_exp_tail ω (J - k)
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hfj : (0 : ℝ) < ((J - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (J - k)
    have hch : (0 : ℝ) < (J.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk'
    have hJ : (J.factorial : ℝ)
        = (J.choose k : ℝ) * (k.factorial : ℝ) * ((J - k).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk').symm
    have h3 : ‖ω‖ ^ (J - k) / ((J - k).factorial : ℝ) * Real.exp ‖ω‖
        ≤ R ^ (J - k) / ((J - k).factorial : ℝ) * Real.exp R :=
      mul_le_mul (div_le_div₀ (pow_nonneg hR0 _) (pow_le_pow_left₀ (norm_nonneg _) hR _) hfj
        le_rfl) (Real.exp_le_exp.mpr hR) (Real.exp_pos _).le
        (div_nonneg (pow_nonneg hR0 _) hfj.le)
    have h4 := mul_le_mul (hB k) (ht.trans h3) (norm_nonneg _) (div_nonneg hB0 hfk.le)
    refine h4.trans (le_of_eq ?_)
    rw [hJ, one_pow, one_mul]
    have hfk' := hfk.ne'
    have hfj' := hfj.ne'
    have hch' := hch.ne'
    first
    | (field_simp; done)
    | (field_simp; ring)
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum] at hsum
  have hsub : ∑ k ∈ Finset.range (Qc.natDegree + 1), ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ))
      ≤ ∑ k ∈ Finset.range (J + 1), ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => mul_nonneg (mul_nonneg (pow_nonneg zero_le_one _) (pow_nonneg hR0 _))
        (Nat.cast_nonneg _))
  have hpow : ∑ k ∈ Finset.range (J + 1), ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ))
      = (1 + R) ^ J := (add_pow 1 R J).symm
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_left hsub hc0).trans ?_
  rw [hpow]

end ExpAlpha
end

/- ClaudeLean.FormSmall -/
section
-- Smallness of the approximating forms, after applying an embedding τ : K → ℂ.



open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι]
open Classical
set_option linter.unusedSectionVars false

theorem map_coeff_mul_E (τ : K →+* ℂ) (Qp : K[X]) (w : K) (j : ℕ) :
    τ (PowerSeries.coeff j ((Qp : PowerSeries K) * E w))
      = PowerSeries.coeff j (((Qp.map τ : ℂ[X]) : PowerSeries ℂ) * E (τ w)) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, coeff_E, coeff_E, Polynomial.coeff_map,
    map_mul, map_div₀, map_pow, map_natCast]

/-- If `∑ lam_a P_a exp(ω_a x)` vanishes at `0` to order `T`, then the value at `1` of its `m`-th
derivative, transported by `τ`, is at most `|ι| Lb B e^R (1+R)^(T-m) / (T-m)!`. -/
theorem norm_form_le (τ : K →+* ℂ) (ω : ι → K) (P : ι → K[X]) (lam : ι → K) (T m : ℕ)
    (hv : lam ∈ vanishG ω P 0 T) (B R Lb : ℝ)
    (hdeg : ∀ a, (Q ω P m a).natDegree ≤ T - m)
    (hB : ∀ a k, ‖τ ((Q ω P m a).coeff k)‖ ≤ B / (k.factorial : ℝ))
    (hR : ∀ a, ‖τ (ω a)‖ ≤ R) (hR0 : 0 ≤ R) (hL : ∀ a, ‖τ (lam a)‖ ≤ Lb) :
    ‖∑ a, τ (lam a) * (τ ((Q ω P m a).eval 1) * Complex.exp (τ (ω a)))‖
      ≤ (Fintype.card ι : ℝ) *
        (Lb * (B * Real.exp R / ((T - m).factorial : ℝ) * (1 + R) ^ (T - m))) := by
  have hv' : ∀ m' < T, ∑ α, lam α * (Q ω P m' α).coeff 0 = 0 := by
    intro m' hm'
    have h2 := hv m' hm'
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using h2
  have hdvd := X_pow_dvd_gps ω P lam T hv' m
  have hK : ∀ j < T - m,
      ∑ a, lam a * PowerSeries.coeff j (((Q ω P m a : K[X]) : PowerSeries K) * E (ω a)) = 0 := by
    intro j hj
    have h1 := PowerSeries.X_pow_dvd_iff.mp hdvd j hj
    unfold gps fps at h1
    rw [map_sum] at h1
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul, smul_eq_mul]
  have hzero : ∀ j < T - m, ∑ a, τ (lam a) * PowerSeries.coeff j
      ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))) = 0 := by
    intro j hj
    have h := congrArg τ (hK j hj)
    rw [map_sum, map_zero] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro a _
    rw [τ.map_mul, map_coeff_mul_E]
  have hS0 : ∑ a, τ (lam a) * ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
      ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun j hj => hzero j (Finset.mem_range.mp hj))
  have e1 : ∀ a, τ ((Q ω P m a).eval 1) = ((Q ω P m a).map τ).eval 1 :=
    fun a => (Polynomial.eval_one_map τ _).symm
  have e : ∑ a, τ (lam a) * (τ ((Q ω P m a).eval 1) * Complex.exp (τ (ω a)))
      = ∑ a, τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a))
          - ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a)))) := by
    have e2 : ∑ a, τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a))
          - ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))))
        = ∑ a, τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a)))
          - ∑ a, τ (lam a) * ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_sub]
    rw [e2, hS0, sub_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [e1 a]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a ∈ (Finset.univ : Finset ι),
      ‖τ (lam a) * (((Q ω P m a).map τ).eval 1 * Complex.exp (τ (ω a))
          - ∑ j ∈ Finset.range (T - m), PowerSeries.coeff j
            ((((Q ω P m a).map τ : ℂ[X]) : PowerSeries ℂ) * E (τ (ω a))))‖
        ≤ Lb * (B * Real.exp R / ((T - m).factorial : ℝ) * (1 + R) ^ (T - m)) := by
    intro a _
    rw [norm_mul]
    have hd : ((Q ω P m a).map τ).natDegree ≤ T - m := by
      refine le_trans ?_ (hdeg a)
      first
      | exact Polynomial.natDegree_map_le
      | exact Polynomial.natDegree_map_le _ _
    have hb := norm_eval_one_mul_exp_le' ((Q ω P m a).map τ) (τ (ω a)) (T - m) hd B R
      (fun k => by rw [Polynomial.coeff_map]; exact hB a k) (hR a) hR0
    exact mul_le_mul (hL a) hb (norm_nonneg _) ((norm_nonneg _).trans (hL a))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ExpAlpha
end

/- ClaudeLean.Package2 -/
section
-- Smallness of the approximating forms with the integral coefficients q_{m,i}.



open Polynomial Module NumberField

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]


theorem norm_exp_le_exp_norm' (z : ℂ) : ‖Complex.exp z‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  first
  | exact Complex.re_le_norm z
  | exact (le_abs_self _).trans (Complex.abs_re_le_norm z)
  | exact (le_abs_self _).trans (Complex.abs_re_le_abs z)

theorem forms_qI_le (τ : K →+* ℂ) (b : 𝔅 → K) (cI : Fin n → 𝔅 → 𝓞 K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (D : ℕ) (hD1 : 1 ≤ D) (ωI : Fin n × Ω → 𝓞 K)
    (hωI : ∀ a, (algebraMap (𝓞 K) K) (ωI a) = (algebraMap (𝓞 K) K) ((D : ℕ) : 𝓞 K) * omG n Ω a)
    (g : Fin n × Ω → ℕ → 𝓞 K) (H : ℕ) (hg : ∀ a k, H < k → g a k = 0)
    (T M0 m : ℕ) (hm : m ≤ M0) (hHM : H + M0 ≤ T)
    (hrows : ∀ A : Γ, (fun p => CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ A p)
      ∈ vanishG (omG n Ω) (polyOf (algebraMap (𝓞 K) K) g H) 0 T)
    (R Cc Bh : ℝ) (hR0 : 0 ≤ R) (hCc0 : 0 ≤ Cc) (hBh0 : 0 ≤ Bh)
    (hRω : ∀ a, ‖τ (omG n Ω a)‖ ≤ R) (hRA : ∀ A : Γ, ‖τ (A : K)‖ ≤ R)
    (hL : ∀ (A : Γ) a, ‖τ (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ A a)‖ ≤ Cc)
    (hBg : ∀ a k, ‖τ ((algebraMap (𝓞 K) K) (g a k))‖ ≤ Bh) :
    ‖∑ i, τ ((algebraMap (𝓞 K) K) (qI ((D : ℕ) : 𝓞 K) ωI g H m i))
        * (∑ β, τ ((algebraMap (𝓞 K) K) (cI i β)) * Complex.exp (τ (b β)))‖
      ≤ (H.factorial : ℝ) * (D : ℝ) ^ M0 * ((Γ.card : ℝ) * (Real.exp R *
          ((Fintype.card (Fin n × Ω) : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
            / ((T - M0).factorial : ℝ) * (1 + R) ^ T))))) := by
  have e1 : ∀ i, τ ((algebraMap (𝓞 K) K) (qI ((D : ℕ) : 𝓞 K) ωI g H m i))
      = (H.factorial : ℂ) * (D : ℂ) ^ m * τ (pm Ω (polyOf (algebraMap (𝓞 K) K) g H) m i) := by
    intro i
    rw [map_qI (algebraMap (𝓞 K) K) _ ωI hωI g H hg m i, τ.map_mul, τ.map_mul, map_natCast, map_pow, map_natCast,
      map_natCast]
  have e2 : ∑ i, τ ((algebraMap (𝓞 K) K) (qI ((D : ℕ) : 𝓞 K) ωI g H m i))
        * (∑ β, τ ((algebraMap (𝓞 K) K) (cI i β)) * Complex.exp (τ (b β)))
      = (H.factorial : ℂ) * (D : ℂ) ^ m * ∑ A : Γ, Complex.exp (τ (A : K))
          * Lam τ b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ (polyOf (algebraMap (𝓞 K) K) g H) m A := by
    rw [← forms_identity τ b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ hΩ (polyOf (algebraMap (𝓞 K) K) g H) m, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [e1 i]
    ring
  rw [e2, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hDm : (D : ℝ) ^ m ≤ (D : ℝ) ^ M0 := pow_le_pow_right₀ hD1' hm
  have h1R : (1 : ℝ) ≤ 1 + R := by linarith
  have h1R0 : (0 : ℝ) ≤ 1 + R := by linarith
  have hLam : ∀ A : Γ, ‖Lam τ b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ (polyOf (algebraMap (𝓞 K) K) g H) m A‖
      ≤ (Fintype.card (Fin n × Ω) : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
            / ((T - M0).factorial : ℝ) * (1 + R) ^ T)) := by
    intro A
    have hGm := norm_Gm_le τ (omG n Ω) (fun a k => (algebraMap (𝓞 K) K) (g a k)) Bh R hBg hRω hR0 m
    have hf := norm_form_le τ (omG n Ω) (polyOf (algebraMap (𝓞 K) K) g H)
      (fun p => CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ A p) T m (hrows A) ((1 + R) ^ m * Bh) R Cc
      (fun a => (natDegree_Q_polyOf_le (algebraMap (𝓞 K) K) (omG n Ω) g H m a).trans (by omega))
      (fun a k => by
        rw [coeff_Q_polyOf (algebraMap (𝓞 K) K) (omG n Ω) g H hg, map_div₀, map_natCast, norm_div,
          Complex.norm_natCast]
        exact div_le_div₀ ((norm_nonneg _).trans (hGm a k)) (hGm a k)
          (by exact_mod_cast Nat.factorial_pos k) le_rfl)
      hRω hR0 (hL A)
    refine hf.trans ?_
    have hf1 : (0 : ℝ) < ((T - m).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < ((T - M0).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf12 : ((T - M0).factorial : ℝ) ≤ ((T - m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hX2 : 0 ≤ (1 + R) ^ M0 * Bh * Real.exp R :=
      mul_nonneg (mul_nonneg (pow_nonneg h1R0 _) hBh0) (Real.exp_pos _).le
    have h1 : (1 + R) ^ m * Bh * Real.exp R ≤ (1 + R) ^ M0 * Bh * Real.exp R :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1R hm) hBh0) (Real.exp_pos _).le
    have h2 : (1 + R) ^ m * Bh * Real.exp R / ((T - m).factorial : ℝ)
        ≤ (1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) :=
      div_le_div₀ hX2 h1 hf2 hf12
    have h3 : (1 + R) ^ (T - m) ≤ (1 + R) ^ T := pow_le_pow_right₀ h1R (Nat.sub_le _ _)
    have h4 : (1 + R) ^ m * Bh * Real.exp R / ((T - m).factorial : ℝ) * (1 + R) ^ (T - m)
        ≤ (1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) * (1 + R) ^ T :=
      mul_le_mul h2 h3 (pow_nonneg h1R0 _) (div_nonneg hX2 hf2.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hCc0) (Nat.cast_nonneg _)
  have hLamB0 : 0 ≤ (Fintype.card (Fin n × Ω) : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
            / ((T - M0).factorial : ℝ) * (1 + R) ^ T)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCc0 (mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg h1R0 _) hBh0) (Real.exp_pos _).le)
      (Nat.cast_nonneg _)) (pow_nonneg h1R0 _)))
  have hsumA : ‖∑ A : Γ, Complex.exp (τ (A : K))
        * Lam τ b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ (polyOf (algebraMap (𝓞 K) K) g H) m A‖
      ≤ (Γ.card : ℝ) * (Real.exp R * ((Fintype.card (Fin n × Ω) : ℝ) * (Cc *
          ((1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) * (1 + R) ^ T)))) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ A ∈ (Finset.univ : Finset Γ), ‖Complex.exp (τ (A : K))
          * Lam τ b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ (polyOf (algebraMap (𝓞 K) K) g H) m A‖
        ≤ Real.exp R * ((Fintype.card (Fin n × Ω) : ℝ) * (Cc *
          ((1 + R) ^ M0 * Bh * Real.exp R / ((T - M0).factorial : ℝ) * (1 + R) ^ T))) := by
      intro A _
      rw [norm_mul]
      have hE : ‖Complex.exp (τ (A : K))‖ ≤ Real.exp R :=
        (norm_exp_le_exp_norm' _).trans (Real.exp_le_exp.mpr (hRA A))
      exact mul_le_mul hE (hLam A) (norm_nonneg _) (Real.exp_pos _).le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hDm (Nat.cast_nonneg _)) hsumA (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end ExpAlpha
end

/- ClaudeLean.MaxSlope -/
section
-- Existence of a graded subspace of maximal slope (paper, Lemma 3.7(i)); the slope bound it gives.



open Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι γ : Type*} [Fintype ι] [Fintype γ]
open Classical
set_option linter.unusedSectionVars false

/-- `Cm` is injective on vectors supported on a single exponent class -/
def ClassInj (ω : ι → K) (Cm : Matrix γ ι K) : Prop :=
  ∀ v : ι → K, ∀ u : K, (∀ a, ω a ≠ u → v a = 0) → Cm.mulVec v = 0 → v = 0

theorem finrank_map_pos_of_graded (ω : ι → K) (Cm : Matrix γ ι K) (hinj : ClassInj ω Cm)
    (S : Submodule K (ι → K)) (hS : IsGraded ω S) (hne : S ≠ ⊥) :
    0 < finrank K (S.map Cm.mulVecLin) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).mp hne
  have hex : ∃ a, v a ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv0 (funext h)
  obtain ⟨a, ha⟩ := hex
  have hvu := hS v hv (ω a)
  have hne2 : (fun a' => if ω a' = ω a then v a' else 0) ≠ 0 := by
    intro h
    have h1 : (if ω a = ω a then v a else 0) = (0 : K) := congrFun h a
    rw [if_pos rfl] at h1
    exact ha h1
  have hC : Cm.mulVec (fun a' => if ω a' = ω a then v a' else 0) ≠ 0 := by
    intro h
    exact hne2 (hinj _ (ω a) (fun a' ha' => if_neg ha') h)
  exact finrank_pos_of_mem _ (Cm.mulVecLin (fun a' => if ω a' = ω a then v a' else 0))
    (Submodule.mem_map_of_mem hvu) hC

/-- a graded subspace of maximal slope `dim S / dim C(S)` (cross-multiplied form) -/
theorem exists_max_slope (ω : ι → K) (Cm : Matrix γ ι K) (hinj : ClassInj ω Cm) [Nonempty ι] :
    ∃ Sg : Submodule K (ι → K), IsGraded ω Sg ∧ 0 < finrank K (Sg.map Cm.mulVecLin) ∧
      ∀ S : Submodule K (ι → K), IsGraded ω S →
        finrank K S * finrank K (Sg.map Cm.mulVecLin)
          ≤ finrank K Sg * finrank K (S.map Cm.mulVecLin) := by
  let s : Finset (ℕ × ℕ) :=
    ((Finset.range (Fintype.card ι + 1)) ×ˢ (Finset.range (Fintype.card γ + 1))).filter
      (fun p => ∃ S : Submodule K (ι → K), IsGraded ω S ∧ S ≠ ⊥ ∧ finrank K S = p.1 ∧
        finrank K (S.map Cm.mulVecLin) = p.2)
  have hmem : ∀ S : Submodule K (ι → K), IsGraded ω S → S ≠ ⊥ →
      (finrank K S, finrank K (S.map Cm.mulVecLin)) ∈ s := by
    intro S hS hne
    have h1 := Submodule.finrank_le S
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 := Submodule.finrank_le (S.map Cm.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, S, hS, hne, rfl, rfl⟩
  have htop : IsGraded ω (⊤ : Submodule K (ι → K)) := fun v _ u => Submodule.mem_top
  have htne : (⊤ : Submodule K (ι → K)) ≠ ⊥ := by
    intro h
    have h1 : (fun _ : ι => (1 : K)) ∈ (⊥ : Submodule K (ι → K)) := by
      rw [← h]
      exact Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 : (1 : K) = 0 := congrFun h1 (Classical.arbitrary ι)
    exact one_ne_zero h2
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s (fun p => (p.1 : ℚ) / (p.2 : ℚ))
    ⟨_, hmem ⊤ htop htne⟩
  obtain ⟨_, Sg, hSg, hSgne, hd, he⟩ := Finset.mem_filter.mp hp
  have hepos := finrank_map_pos_of_graded ω Cm hinj Sg hSg hSgne
  refine ⟨Sg, hSg, hepos, ?_⟩
  intro S hS
  by_cases hne : S = ⊥
  · rw [hne]
    simp
  · have hpos' := finrank_map_pos_of_graded ω Cm hinj S hS hne
    have h' : (finrank K S : ℚ) / (finrank K (S.map Cm.mulVecLin) : ℚ) ≤ (p.1 : ℚ) / (p.2 : ℚ) :=
      hmax _ (hmem S hS hne)
    rw [← hd, ← he] at h'
    have hc := cross_of_div_le _ _ _ _ (by exact_mod_cast hpos') (by exact_mod_cast hepos) h'
    exact_mod_cast hc

/-- the slope hypothesis of `zero_estimate_core`, with `μ = dim Sg / dim C(Sg)` -/
theorem slope_bound_of_max (Cm : Matrix γ ι K) (Sg S : Submodule K (ι → K))
    (hpos : 0 < finrank K (Sg.map Cm.mulVecLin))
    (h : finrank K S * finrank K (Sg.map Cm.mulVecLin)
      ≤ finrank K Sg * finrank K (S.map Cm.mulVecLin)) :
    (finrank K S : ℚ) ≤ ((finrank K Sg : ℚ) / (finrank K (Sg.map Cm.mulVecLin) : ℚ))
      * (finrank K (S.map Cm.mulVecLin) : ℚ) := by
  apply le_div_mul_of_cross
  · exact_mod_cast hpos
  · exact_mod_cast h

end ExpAlpha
end

/- ClaudeLean.Assemble -/
section
-- Proposition 3.12, assembled: maximal slope + core zero estimate + Proposition 3.11.



open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]
open Classical
set_option linter.unusedSectionVars false

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- the matrix of the graded system is injective on each exponent class -/
theorem classInj_CmG (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0)
    (Ω Γ : Finset K) (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) :
    ClassInj (omG n Ω) (CmG b c Ω Γ) := by
  intro v u hsupp hCv
  funext p
  obtain ⟨i0, w0⟩ := p
  by_cases hu : -(w0 : K) = u
  · have hv : (fun i => v (i, w0)) = 0 := by
      apply hc
      intro β
      have h1 := congrFun hCv (⟨b β + (w0 : K), hΩ _ w0.2 β⟩ : Γ)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
      rw [Fintype.sum_prod_type] at h1
      refine Eq.trans ?_ h1
      apply Finset.sum_congr rfl
      intro i _
      symm
      rw [Finset.sum_eq_single w0]
      · show (∑ β', if b β' + (w0 : K) = b β + (w0 : K) then c i β' else 0) * v (i, w0)
          = v (i, w0) * c i β
        rw [Finset.sum_eq_single β]
        · rw [if_pos rfl, mul_comm]
        · intro β' _ hne
          exact if_neg (fun h => hne (hb (add_right_cancel h)))
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro w _ hne
        have hw : v (i, w) = 0 := by
          apply hsupp
          intro h
          have h' : -(w : K) = -(w0 : K) := h.trans hu.symm
          exact hne (Subtype.ext (neg_injective h'))
        rw [hw, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact congrFun hv i0
  · exact hsupp (i0, w0) hu

/-- **Proposition 3.12.**  For the graded system on `Ω`, `Γ` (with `b_β + Ω ⊂ Γ`) there is a graded
subspace `Sg` of maximal slope `μ* = d/e ≥ n|Ω|/|Γ|` such that: if `P ≠ 0` has degrees `≤ H`, all
forms `L_A` vanish at `0` to order `T ≥ (μ* - ε) H`, and the conclusion of Proposition 3.11 holds
for `T`, then for `x0 ≠ 0` and `M0 ≥ ε|Γ|H + |Γ||𝒜| + |𝒜| + 1` the vectors `(P_i^<m>(x0))_i`,
`m < M0`, span `K^n`. -/
theorem prop312 (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0) (hn : 0 < n)
    (Ω Γ : Finset K) (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (hΩne : Ω.Nonempty) :
    ∃ Sg : Submodule K (Fin n × Ω → K), IsGraded (omG n Ω) Sg ∧
      0 < finrank K (Sg.map (CmG b c Ω Γ).mulVecLin) ∧
      Fintype.card (Fin n × Ω) * finrank K (Sg.map (CmG b c Ω Γ).mulVecLin)
        ≤ finrank K Sg * Γ.card ∧
      ∀ (P : Fin n × Ω → K[X]) (H : ℕ), (∀ p, (P p).natDegree ≤ H) → P ≠ 0 → ∀ T : ℕ,
        (∀ A : Γ, (fun p => CmG b c Ω Γ A p) ∈ vanishG (omG n Ω) P 0 T) →
        (∀ Qp : Fin n → K[X], (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 →
          c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T → finrank K (LinearMap.range (QL Qp)) = n) →
        ∀ ε : ℚ, 0 ≤ ε →
        (((finrank K Sg : ℚ) / (finrank K (Sg.map (CmG b c Ω Γ).mulVecLin) : ℚ)) - ε) * H ≤ T →
        ∀ x0 : K, x0 ≠ 0 → ∀ M0 : ℕ,
        ε * Fintype.card Γ * H + Fintype.card Γ * Fintype.card (Fin n × Ω)
          + Fintype.card (Fin n × Ω) + 1 ≤ (M0 : ℚ) →
        ∀ u : Fin n → K, (fun p : Fin n × Ω => u p.1) ∈ vanishG (omG n Ω) P x0 M0 → u = 0 := by
  obtain ⟨w0, hw0⟩ := hΩne
  have hne : Nonempty (Fin n × Ω) := ⟨(⟨0, hn⟩, ⟨w0, hw0⟩)⟩
  obtain ⟨Sg, hSg, hpos, hmax⟩ := exists_max_slope (omG n Ω) (CmG b c Ω Γ)
    (classInj_CmG b hb c hc Ω Γ hΩ)
  refine ⟨Sg, hSg, hpos, ?_, ?_⟩
  · have h := hmax ⊤ (fun v _ u => Submodule.mem_top)
    have h1 : finrank K (⊤ : Submodule K (Fin n × Ω → K)) = Fintype.card (Fin n × Ω) := by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    have h2 := Submodule.finrank_le
      ((⊤ : Submodule K (Fin n × Ω → K)).map (CmG b c Ω Γ).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    rw [h1] at h
    exact h.trans (Nat.mul_le_mul_left _ h2)
  · intro P H hdeg hP T hrows hindep ε hε hT x0 hx0 M0 hM0 u hu
    have hz := zero_estimate_core (omG n Ω) P H hdeg (CmG b c Ω Γ) T hrows
      ((finrank K Sg : ℚ) / (finrank K (Sg.map (CmG b c Ω Γ).mulVecLin) : ℚ)) ε hε
      (fun S hS => slope_bound_of_max _ Sg S hpos (hmax S hS)) hT x0 hx0 M0 hM0
    exact zero_estimate_graded b c Ω Γ hΩ P H hdeg hP T hrows hindep x0 M0 hz u hu

end ExpAlpha
end

/- ClaudeLean.Package3 -/
section
-- The approximation package for the graded system: Siegel + zero estimate + heights + smallness.



open Polynomial Module NumberField

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

/-- bound for the house of the Siegel coefficients `g_{a,k}` -/
noncomputable def BhB (d e : ℕ) (c0 Cs R Cc : ℝ) (D ιc H T : ℕ) : ℝ :=
  (d : ℝ) * (Cs * (c0 * (c0 * ((d * (H + 1) : ℕ) : ℝ) *
    (2 ^ T * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ T))))
      ^ (((e * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T : ℕ) : ℝ)))))

/-- bound for the heights of the `q_{m,i}` -/
noncomputable def HtB (Ωc D : ℕ) (R Bh : ℝ) (H M0 : ℕ) : ℝ :=
  (Ωc : ℝ) * (((H : ℝ) + 1) * ((H.factorial : ℝ) * (((D : ℝ) + R) ^ M0 * Bh)))

/-- bound for the forms -/
noncomputable def SmB (Γc ιc D : ℕ) (R Cc Bh : ℝ) (H T M0 : ℕ) : ℝ :=
  (H.factorial : ℝ) * (D : ℝ) ^ M0 * ((Γc : ℝ) * (Real.exp R *
    ((ιc : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
      / ((T - M0).factorial : ℝ) * (1 + R) ^ T)))))

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]


theorem approx_package (b : 𝔅 → K) (hb : Function.Injective b) (cI : Fin n → 𝔅 → 𝓞 K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * (algebraMap (𝓞 K) K) (cI i β) = 0) → v = 0) (hn : 0 < n)
    (D : ℕ) (hD1 : 1 ≤ D) (Ω Γ : Finset K) (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (hΩne : Ω.Nonempty)
    (ωI : Fin n × Ω → 𝓞 K) (CI : Matrix Γ (Fin n × Ω) (𝓞 K))
    (hωI : ∀ a, (algebraMap (𝓞 K) K) (ωI a) = (algebraMap (𝓞 K) K) ((D : ℕ) : 𝓞 K) * omG n Ω a)
    (hCI : ∀ A a, (algebraMap (𝓞 K) K) (CI A a) = CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ A a)
    (R Cc : ℝ) (hR1 : 1 ≤ R) (hCc1 : 1 ≤ Cc) (hRω : ∀ a, house ((algebraMap (𝓞 K) K) (ωI a)) ≤ R)
    (hRA : ∀ A : Γ, house (A : K) ≤ R) (hCcb : ∀ A a, house ((algebraMap (𝓞 K) K) (CI A a)) ≤ Cc) :
    ∃ (d e : ℕ) (c0 Cs : ℝ), 0 < e ∧ n * Ω.card * e ≤ d * Γ.card ∧ d ≤ n * Ω.card ∧
      1 ≤ c0 ∧ 1 ≤ Cs ∧
      ∀ (H T M0 : ℕ) (ε : ℚ), 0 ≤ ε → 0 < T → e * T < d * (H + 1) →
        ((d : ℚ) / (e : ℚ) - ε) * H ≤ T →
        (∀ Qp : Fin n → K[X], (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 →
          c1 (fun i β => (algebraMap (𝓞 K) K) (cI i β)) ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T →
          finrank K (LinearMap.range (QL Qp)) = n) →
        ε * Fintype.card Γ * H + Fintype.card Γ * Fintype.card (Fin n × Ω)
          + Fintype.card (Fin n × Ω) + 1 ≤ (M0 : ℚ) →
        H + M0 ≤ T →
        ∃ q : Fin M0 → Fin n → 𝓞 K,
          (∀ u : Fin n → K, (∀ m, ∑ i, u i * (algebraMap (𝓞 K) K) (q m i) = 0) → u = 0) ∧
          (∀ m i, house ((algebraMap (𝓞 K) K) (q m i))
            ≤ HtB Ω.card D R (BhB d e c0 Cs R Cc D (n * Ω.card) H T) H M0) ∧
          (∀ (τ : K →+* ℂ) m,
            ‖∑ i, τ ((algebraMap (𝓞 K) K) (q m i)) * (∑ β, τ ((algebraMap (𝓞 K) K) (cI i β)) * Complex.exp (τ (b β)))‖
              ≤ SmB Γ.card (n * Ω.card) D R Cc (BhB d e c0 Cs R Cc D (n * Ω.card) H T) H T M0) := by
  have hcι : Fintype.card (Fin n × Ω) = n * Ω.card := by simp
  obtain ⟨Sg, hSg, hepos, hslope, hzero⟩ :=
    prop312 b hb (fun i β => (algebraMap (𝓞 K) K) (cI i β)) hc hn Ω Γ hΩ hΩne
  obtain ⟨s, hsmem, hsli⟩ := exists_integral_basis Sg
  obtain ⟨γ0, hγ0card, hγ0⟩ :=
    exists_coord_inj (Sg.map (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ).mulVecLin)
  have hDK' : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDK : (algebraMap (𝓞 K) K) ((D : ℕ) : 𝓞 K) ≠ 0 := by
    rw [map_natCast]
    exact hDK'
  obtain ⟨c0, hc01, hsieg⟩ := siegel_solution (omG n Ω) (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ) Sg hSg
    ((D : ℕ) : 𝓞 K) ωI CI hωI hCI hDK s hsmem hsli γ0 hγ0
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = 1 + ∑ j, ∑ a, house ((algebraMap (𝓞 K) K) (s j a)) := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ j, ∑ a, house ((algebraMap (𝓞 K) K) (s j a)) :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun a _ => house_nonneg _))
  have hCs1 : 1 ≤ Cs := by
    rw [hCsdef]
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCc0 : 0 ≤ Cc := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hCs : ∀ j a, house ((algebraMap (𝓞 K) K) (s j a)) ≤ Cs := by
    intro j a
    have h1 : house ((algebraMap (𝓞 K) K) (s j a)) ≤ ∑ a, house ((algebraMap (𝓞 K) K) (s j a)) :=
      Finset.single_le_sum (f := fun a => house ((algebraMap (𝓞 K) K) (s j a))) (fun a _ => house_nonneg _)
        (Finset.mem_univ a)
    have h2 : ∑ a, house ((algebraMap (𝓞 K) K) (s j a)) ≤ ∑ j, ∑ a, house ((algebraMap (𝓞 K) K) (s j a)) :=
      Finset.single_le_sum (f := fun j => ∑ a, house ((algebraMap (𝓞 K) K) (s j a)))
        (fun j _ => Finset.sum_nonneg (fun a _ => house_nonneg _)) (Finset.mem_univ j)
    rw [hCsdef]
    linarith
  have hDh : house ((algebraMap (𝓞 K) K) ((D : ℕ) : 𝓞 K)) ≤ (D : ℝ) := by
    rw [map_natCast, house_natCast']
  refine ⟨finrank K Sg, finrank K (Sg.map (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ).mulVecLin), c0, Cs,
    hepos, ?_, ?_, hc01, hCs1, ?_⟩
  · rw [← hcι]
    exact hslope
  · have h := Submodule.finrank_le Sg
    rw [Module.finrank_fintype_fun_eq_card, hcι] at h
    exact h
  · intro H T M0 ε hε hT hpq hTμ hindep hM0 hHM
    have hA : ∀ r c, house ((algebraMap (𝓞 K) K) (sMat ((D : ℕ) : 𝓞 K) ωI CI s H T γ0 r c))
        ≤ 2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T)) := by
      intro r c
      rw [← hcι]
      exact house_sMat_le ((D : ℕ) : 𝓞 K) ωI CI s H T γ0 (D : ℝ) Cc Cs R hD1' hDh hCc0 hCs0
        hCcb hCs hRω hR1 r c
    have hι1 : (1 : ℝ) ≤ ((n * Ω.card : ℕ) : ℝ) := by
      have h : 1 ≤ n * Ω.card := Nat.mul_pos hn (Finset.card_pos.mpr hΩne)
      exact_mod_cast h
    have hA1 : (1 : ℝ) ≤ 2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T)) := by
      have h1 : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (D : ℝ) ^ H := one_le_pow₀ hD1'
      have h3 : (1 : ℝ) ≤ R ^ T := one_le_pow₀ hR1
      have h4 : (1 : ℝ) ≤ Cc * Cs := one_le_mul_of_one_le_of_one_le hCc1 hCs1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
        (one_le_mul_of_one_le_of_one_le hι1 (one_le_mul_of_one_le_of_one_le h4 h3))
    obtain ⟨ξ, hξb, hPne, hrows⟩ := hsieg H T
      (2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T)))
      (by rw [hγ0card]; exact Nat.mul_pos hepos hT) (by rw [hγ0card]; exact hpq) hA1 hA
    rw [hγ0card] at hξb
    have hξB0 : 0 ≤ c0 * (c0 * ((finrank K Sg * (H + 1) : ℕ) : ℝ) *
        (2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T))))
        ^ (((finrank K (Sg.map (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ).mulVecLin) * T : ℕ) : ℝ)
          / (((finrank K Sg * (H + 1) : ℕ) : ℝ)
            - ((finrank K (Sg.map (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ).mulVecLin) * T : ℕ) : ℝ))) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)) _)
    have hgb : ∀ a k, house ((algebraMap (𝓞 K) K) (gOf s H ξ a k))
        ≤ BhB (finrank K Sg) (finrank K (Sg.map (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ).mulVecLin))
          c0 Cs R Cc D (n * Ω.card) H T :=
      house_gOf_le s H ξ Cs _ hCs0 hξB0 hCs hξb
    have hBh0 : 0 ≤ BhB (finrank K Sg)
        (finrank K (Sg.map (CmG b (fun i β => (algebraMap (𝓞 K) K) (cI i β)) Ω Γ).mulVecLin))
          c0 Cs R Cc D (n * Ω.card) H T :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCs0 hξB0)
    have hsp := hzero (polyOf (algebraMap (𝓞 K) K) (gOf s H ξ) H) H (natDegree_polyOf_le (algebraMap (𝓞 K) K) _ H) hPne T hrows hindep
      ε hε hTμ 1 one_ne_zero M0 hM0
    have homG : ∀ a, house (omG n Ω a) ≤ R := by
      intro a
      have e : omG n Ω a = (algebraMap (𝓞 K) K) (ωI a) / (D : K) := by
        rw [hωI, map_natCast]
        first
        | rw [mul_div_cancel_left₀ _ hDK']
        | field_simp
      rw [e]
      exact (house_div_natCast_le _ D (by omega)).trans (hRω a)
    refine ⟨fun m i => qI ((D : ℕ) : 𝓞 K) ωI (gOf s H ξ) H (m : ℕ) i, ?_, ?_, ?_⟩
    · intro u hu
      exact span_qI (algebraMap (𝓞 K) K) ((D : ℕ) : 𝓞 K) hDK ωI hωI (gOf s H ξ) H (gOf_zero s H ξ) M0 hsp u hu
    · intro m i
      have h := house_qI_le ((D : ℕ) : 𝓞 K) ωI (gOf s H ξ) H (D : ℝ) R _ (by linarith) hR0 hDh hRω
        hgb (m : ℕ) i
      refine h.trans ?_
      have hpow : ((D : ℝ) + R) ^ (m : ℕ) ≤ ((D : ℝ) + R) ^ M0 :=
        pow_le_pow_right₀ (by linarith) m.isLt.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow hBh0) (Nat.cast_nonneg _))
        (by positivity)) (Nat.cast_nonneg _)
    · intro τ m
      have h := forms_qI_le τ b cI Ω Γ hΩ D hD1 ωI hωI (gOf s H ξ) H (gOf_zero s H ξ) T M0 (m : ℕ)
        m.isLt.le hHM hrows R Cc _ hR0 hCc0 hBh0
        (fun a => (norm_embedding_le_house _ τ).trans (homG a))
        (fun A => (norm_embedding_le_house _ τ).trans (hRA A))
        (fun A a => by
          rw [← hCI]
          exact (norm_embedding_le_house _ τ).trans (hCcb A a))
        (fun a k => (norm_embedding_le_house _ τ).trans (hgb a k))
      rw [hcι] at h
      exact h

end ExpAlpha
end

/- ClaudeLean.Bridge1 -/
section
-- Asymptotic bounds for the explicit expressions BhB, HtB, SmB.




namespace ExpAlpha

/-- `T(H) = ⌈(d/e - ε) H⌉` -/
noncomputable def Tf (d e : ℕ) (ε : ℚ) (H : ℕ) : ℕ := ⌈((d : ℚ) / (e : ℚ) - ε) * (H : ℚ)⌉₊

/-- `M0(H) = ⌈ε |Γ| H⌉ + cM` -/
noncomputable def Mf (Γc cM : ℕ) (ε : ℚ) (H : ℕ) : ℕ := ⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ + cM

theorem Tf_ge (d e : ℕ) (ε : ℚ) (H : ℕ) :
    ((d : ℝ) / (e : ℝ) - (ε : ℝ)) * (H : ℝ) ≤ (Tf d e ε H : ℝ) := by
  have h : ((d : ℚ) / (e : ℚ) - ε) * (H : ℚ) ≤ ((Tf d e ε H : ℕ) : ℚ) := Nat.le_ceil _
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  exact h'

theorem Tf_le (d e : ℕ) (ε : ℚ) (H : ℕ) (h0 : 0 ≤ (d : ℚ) / (e : ℚ) - ε) :
    (Tf d e ε H : ℝ) ≤ ((d : ℝ) / (e : ℝ) - (ε : ℝ)) * (H : ℝ) + 1 := by
  have h : ((Tf d e ε H : ℕ) : ℚ) < ((d : ℚ) / (e : ℚ) - ε) * (H : ℚ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg h0 (Nat.cast_nonneg H))
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h'
  exact h'.le

theorem Mf_ge (Γc cM : ℕ) (ε : ℚ) (H : ℕ) :
    (ε : ℝ) * (Γc : ℝ) * (H : ℝ) + (cM : ℝ) ≤ (Mf Γc cM ε H : ℝ) := by
  have h : ε * (Γc : ℚ) * (H : ℚ) ≤ ((⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  unfold Mf
  push_cast
  linarith

theorem Mf_le (Γc cM : ℕ) (ε : ℚ) (H : ℕ) (hε : 0 ≤ ε) :
    (Mf Γc cM ε H : ℝ) ≤ (ε : ℝ) * (Γc : ℝ) * (H : ℝ) + 1 + (cM : ℝ) := by
  have h : ((⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ : ℕ) : ℚ) < ε * (Γc : ℚ) * (H : ℚ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg hε (Nat.cast_nonneg _)) (Nat.cast_nonneg H))
  have h' := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h'
  unfold Mf
  push_cast
  linarith

/-- `BhB` with the Siegel exponent capped by `κ` -/
noncomputable def BhBk (d e : ℕ) (c0 Cs R Cc : ℝ) (D ιc H T : ℕ) (κ : ℝ) : ℝ :=
  (d : ℝ) * (Cs * (c0 * (c0 * ((d * (H + 1) : ℕ) : ℝ) *
    (2 ^ T * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ T))))
      ^ (min (((e * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T : ℕ) : ℝ))) κ)))

theorem BhBk_eq (d e : ℕ) (c0 Cs R Cc : ℝ) (D ιc H T : ℕ) (κ : ℝ)
    (h : ((e * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T : ℕ) : ℝ)) ≤ κ) :
    BhB d e c0 Cs R Cc D ιc H T = BhBk d e c0 Cs R Cc D ιc H T κ := by
  unfold BhB BhBk
  rw [min_eq_left h]

theorem EB_BhBk (d e : ℕ) (hd : 1 ≤ d) (c0 Cs R Cc : ℝ) (hc0 : 1 ≤ c0) (hCs : 1 ≤ Cs)
    (hR : 1 ≤ R) (hCc : 1 ≤ Cc) (D : ℕ) (hD : 1 ≤ D) (ιc : ℕ) (hι : 1 ≤ ιc) (T : ℕ → ℕ) (t : ℝ)
    (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) (κ : ℝ) (hκ : 0 ≤ κ) :
    EB (fun H => BhBk d e c0 Cs R Cc D ιc H (T H) κ) := by
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hA : EB (fun H => 2 ^ (T H) * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ (T H)))) :=
    EB.mul (EB.mul (EB.pow_T 2 (by norm_num) t T hT) (EB.pow_self _ hD'))
      (EB.mul (EB.const _ (Nat.cast_nonneg _))
        (EB.mul (EB.const _ (mul_nonneg (by linarith) (by linarith))) (EB.pow_T R hR t T hT)))
  have hF0 : EB (fun H => c0 * ((d * (H + 1) : ℕ) : ℝ)
      * (2 ^ (T H) * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ (T H))))) :=
    EB.mul (EB.mul (EB.const c0 (by linarith)) (EB.natCast_mul_succ d)) hA
  have hF01 : ∀ H, 1 ≤ H → 1 ≤ c0 * ((d * (H + 1) : ℕ) : ℝ)
      * (2 ^ (T H) * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ (T H)))) := by
    intro H _
    have h1 : (1 : ℝ) ≤ ((d * (H + 1) : ℕ) : ℝ) := by
      have h : 1 ≤ d * (H + 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast h
    have h2 : (1 : ℝ) ≤ 2 ^ (T H) := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (D : ℝ) ^ H := one_le_pow₀ hD'
    have h4 : (1 : ℝ) ≤ R ^ (T H) := one_le_pow₀ hR
    have h5 : (1 : ℝ) ≤ (ιc : ℝ) := by exact_mod_cast hι
    have h6 : (1 : ℝ) ≤ Cc * Cs := one_le_mul_of_one_le_of_one_le hCc hCs
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc0 h1)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h3)
        (one_le_mul_of_one_le_of_one_le h5 (one_le_mul_of_one_le_of_one_le h6 h4)))
  have hpow := EB.rpow hF0 hF01 κ hκ
    (fun H => min (((e * T H : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T H : ℕ) : ℝ))) κ)
    (fun H _ => min_le_right _ _)
  unfold BhBk
  exact EB.mul (EB.const (d : ℝ) (Nat.cast_nonneg d))
    (EB.mul (EB.const Cs (by linarith)) (EB.mul (EB.const c0 (by linarith)) hpow))

/-- heights: `HtB ≤ (H^H)^(1+δ)` for `H` large -/
theorem HtB_le (Ωc D : ℕ) (R : ℝ) (hR : 1 ≤ R) (Bh : ℕ → ℝ) (hBh : EB Bh) (M : ℕ → ℕ) (mb : ℝ)
    (hM : ∀ H, 1 ≤ H → (M H : ℝ) ≤ mb * H) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Ha : ℕ, ∀ H, Ha ≤ H → HtB Ωc D R (Bh H) H (M H) ≤ ((H : ℝ) ^ H) ^ (1 + δ) := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) + R := by
    have h : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    linarith
  have hG : EB (fun H => (Ωc : ℝ) * (((H : ℝ) + 1) * (((D : ℝ) + R) ^ (M H) * Bh H))) :=
    EB.mul (EB.const _ (Nat.cast_nonneg _))
      (EB.mul EB.succ (EB.mul (EB.pow_T ((D : ℝ) + R) hDR mb M hM) hBh))
  obtain ⟨C, hC, hb⟩ := hG.2
  obtain ⟨Ha, hHa⟩ := const_pow_le C δ hC hδ
  refine ⟨max Ha 1, ?_⟩
  intro H hH
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hH1' : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hℓpos : (0 : ℝ) < (H : ℝ) ^ H := pow_pos hH1' H
  have e : HtB Ωc D R (Bh H) H (M H)
      = (H.factorial : ℝ) * ((Ωc : ℝ) * (((H : ℝ) + 1) * (((D : ℝ) + R) ^ (M H) * Bh H))) := by
    unfold HtB
    ring
  rw [e, Real.rpow_add hℓpos, Real.rpow_one]
  exact mul_le_mul (factorial_le_self_pow H)
    ((hb H hH1).trans (hHa H (le_trans (le_max_left _ _) hH))) (hG.1 H) hℓpos.le

/-- forms: `SmB ≤ (H^H)^(-p)` for `H` large, when `T - M0 ≥ ν H` and `1 - ν + δ ≤ -p` -/
theorem SmB_le (Γc ιc D : ℕ) (hD : 1 ≤ D) (R Cc : ℝ) (hR : 1 ≤ R) (hCc : 1 ≤ Cc)
    (Bh : ℕ → ℝ) (hBh : EB Bh) (T M : ℕ → ℕ) (t mb : ℝ)
    (hT : ∀ H, 1 ≤ H → (T H : ℝ) ≤ t * H) (hM : ∀ H, 1 ≤ H → (M H : ℝ) ≤ mb * H)
    (ν δ p : ℝ) (hν1 : 1 ≤ ν) (hδ : 0 < δ) (hp : 1 + -ν + δ ≤ -p) :
    ∃ Hb : ℕ, ∀ H, Hb ≤ H → ν * (H : ℝ) ≤ ((T H - M H : ℕ) : ℝ) →
      SmB Γc ιc D R Cc (Bh H) H (T H) (M H) ≤ ((H : ℝ) ^ H) ^ (-p) := by
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have h1R : (1 : ℝ) ≤ 1 + R := by linarith
  have hG2 : EB (fun H => (D : ℝ) ^ (M H) * ((Γc : ℝ) * (Real.exp R * ((ιc : ℝ) * (Cc *
      ((1 + R) ^ (M H) * (Bh H * (Real.exp R * (1 + R) ^ (T H))))))))) :=
    EB.mul (EB.pow_T (D : ℝ) hD' mb M hM) (EB.mul (EB.const _ (Nat.cast_nonneg _))
      (EB.mul (EB.const _ (Real.exp_pos R).le) (EB.mul (EB.const _ (Nat.cast_nonneg _))
        (EB.mul (EB.const Cc (by linarith)) (EB.mul (EB.pow_T (1 + R) h1R mb M hM)
          (EB.mul hBh (EB.mul (EB.const _ (Real.exp_pos R).le) (EB.pow_T (1 + R) h1R t T hT))))))))
  have hG : EB (fun H => Real.exp (T H) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) * (Real.exp R *
      ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R * (1 + R) ^ (T H)))))))))) :=
    EB.mul (EB.exp_T T t hT) hG2
  obtain ⟨C, hC, hb⟩ := hG.2
  obtain ⟨Hb, hHb⟩ := const_pow_le C δ hC hδ
  refine ⟨max Hb 1, ?_⟩
  intro H hH hJ
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hH1' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hℓ1 : (1 : ℝ) ≤ (H : ℝ) ^ H := one_le_pow₀ hH1'
  have hℓpos : (0 : ℝ) < (H : ℝ) ^ H := by linarith
  have hLν : 0 < ((H : ℝ) ^ H) ^ ν := Real.rpow_pos_of_pos hℓpos _
  have e : SmB Γc ιc D R Cc (Bh H) H (T H) (M H)
      = (H.factorial : ℝ) * (1 / ((T H - M H).factorial : ℝ)) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H))))))))) := by
    unfold SmB
    ring
  have hinv := inv_factorial_le (T H - M H) ν H hν1 hH1 hJ
  have hexpJ : Real.exp ((T H - M H : ℕ) : ℝ) ≤ Real.exp (T H) :=
    Real.exp_le_exp.mpr (by exact_mod_cast Nat.sub_le (T H) (M H))
  have hinv2 : 1 / ((T H - M H).factorial : ℝ) ≤ Real.exp (T H) * (((H : ℝ) ^ H) ^ ν)⁻¹ :=
    hinv.trans (mul_le_mul_of_nonneg_right hexpJ (inv_nonneg.mpr hLν.le))
  have hf0 : (0 : ℝ) ≤ 1 / ((T H - M H).factorial : ℝ) := by positivity
  have h1 : (H.factorial : ℝ) * (1 / ((T H - M H).factorial : ℝ))
      ≤ (H : ℝ) ^ H * (Real.exp (T H) * (((H : ℝ) ^ H) ^ ν)⁻¹) :=
    mul_le_mul (factorial_le_self_pow H) hinv2 hf0 hℓpos.le
  have hCδ : Real.exp (T H) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) * (Real.exp R *
      ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R * (1 + R) ^ (T H))))))))) 
      ≤ ((H : ℝ) ^ H) ^ δ := (hb H hH1).trans (hHb H (le_trans (le_max_left _ _) hH))
  have e3 : (H : ℝ) ^ H * (((H : ℝ) ^ H) ^ ν)⁻¹ * ((H : ℝ) ^ H) ^ δ
      = ((H : ℝ) ^ H) ^ (1 + -ν + δ) := by
    rw [Real.rpow_add hℓpos, Real.rpow_add hℓpos, Real.rpow_one, Real.rpow_neg hℓpos.le]
  rw [e]
  calc (H.factorial : ℝ) * (1 / ((T H - M H).factorial : ℝ)) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H)))))))))
      ≤ (H : ℝ) ^ H * (Real.exp (T H) * (((H : ℝ) ^ H) ^ ν)⁻¹) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H))))))))) := mul_le_mul_of_nonneg_right h1 (hG2.1 H)
    _ = (H : ℝ) ^ H * (((H : ℝ) ^ H) ^ ν)⁻¹ * (Real.exp (T H) * ((D : ℝ) ^ (M H) * ((Γc : ℝ) *
          (Real.exp R * ((ιc : ℝ) * (Cc * ((1 + R) ^ (M H) * (Bh H * (Real.exp R
            * (1 + R) ^ (T H)))))))))) := by ring
    _ ≤ (H : ℝ) ^ H * (((H : ℝ) ^ H) ^ ν)⁻¹ * ((H : ℝ) ^ H) ^ δ :=
        mul_le_mul_of_nonneg_left hCδ (mul_nonneg hℓpos.le (inv_nonneg.mpr hLν.le))
    _ = ((H : ℝ) ^ H) ^ (1 + -ν + δ) := e3
    _ ≤ ((H : ℝ) ^ H) ^ (-p) := Real.rpow_le_rpow_of_exponent_le hℓ1 hp

end ExpAlpha
end

/- ClaudeLean.DetBound -/
section
namespace ExpAlpha

theorem prod_le_prod_aux {ι : Type*} (f g : ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih h0 h1
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi)))
      ((h0 a (Finset.mem_insert_self a s)).trans (h1 a (Finset.mem_insert_self a s)))

theorem norm_det_le_rank_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ρ κ : Fin n → ℝ)
    (h : ∀ r i, ‖M r i‖ ≤ ρ r * κ i) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * ((∏ r, ρ r) * ∏ i, κ i) := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ ≤ (∏ r, ρ r) * ∏ i, κ i := by
    intro σ _
    have hs : ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ = ‖∏ i, M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, norm_prod]
    calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, (ρ (σ i) * κ i) :=
          prod_le_prod_aux _ _ Finset.univ (fun i _ => norm_nonneg _) (fun i _ => h (σ i) i)
      _ = (∏ i, ρ (σ i)) * ∏ i, κ i := Finset.prod_mul_distrib
      _ = (∏ r, ρ r) * ∏ i, κ i := by rw [Equiv.prod_comp σ ρ]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end ExpAlpha
end

/- ClaudeLean.RowSelect -/
section
open Module

namespace ExpAlpha
variable {K : Type*} [Field K] {n M : ℕ}

theorem exists_rows (x : Fin n → K) (hx : x ≠ 0) (q : Fin M → Fin n → K)
    (hq : ∀ u : Fin n → K, (∀ m, ∑ i, u i * q m i = 0) → u = 0) :
    ∀ r, 1 ≤ r → r ≤ n → ∃ F : Fin r → Fin n → K, LinearIndependent K F ∧
      (∀ j : Fin r, (j : ℕ) = r - 1 → F j = x) ∧
      (∀ j : Fin r, (j : ℕ) ≠ r - 1 → ∃ m, F j = q m) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun _ => x, ?_, fun _ _ => rfl, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_one] at hg
      rcases smul_eq_zero.mp hg with h | h
      · rw [Fin.eq_zero i]
        exact h
      · exact absurd h hx
    · intro j hj
      exfalso
      have := j.isLt
      omega
  | succ r hr ih =>
    intro hrn
    obtain ⟨F, hF, hFx, hFq⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, q m ∉ Submodule.span K (Set.range F) := by
      by_contra hall
      push_neg at hall
      have hfr : finrank K (Submodule.span K (Set.range F)) = r := by
        rw [finrank_span_eq_card hF, Fintype.card_fin]
      have hne : Submodule.span K (Set.range F) ≠ ⊤ := by
        intro h
        rw [h, finrank_top, Module.finrank_fin_fun] at hfr
        omega
      obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span K (Set.range F) := by
        by_contra h'
        push_neg at h'
        exact hne (Submodule.eq_top_iff'.mpr h')
      obtain ⟨f, hfv, hfS⟩ := Submodule.exists_le_ker_of_notMem hv
      have hu := hq (fun i => f (fun j => if i = j then 1 else 0)) (by
        intro m
        have h1 : f (q m) = 0 := LinearMap.mem_ker.mp (hfS (hall m))
        rw [LinearMap.pi_apply_eq_sum_univ] at h1
        refine Eq.trans ?_ h1
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_eq_mul, mul_comm])
      apply hfv
      rw [LinearMap.pi_apply_eq_sum_univ]
      apply Finset.sum_eq_zero
      intro i _
      have h2 : f (fun j => if i = j then 1 else 0) = 0 := congrFun hu i
      rw [h2, smul_zero]
    refine ⟨Fin.cons (q m) F, linearIndependent_finCons.mpr ⟨hF, hm⟩, ?_, ?_⟩
    · intro j
      induction j using Fin.cases with
      | zero =>
        intro h
        exfalso
        have h0 : ((0 : Fin (r + 1)) : ℕ) = 0 := rfl
        omega
      | succ j' =>
        intro h
        rw [Fin.cons_succ]
        apply hFx
        have h1 : ((j'.succ : Fin (r + 1)) : ℕ) = (j' : ℕ) + 1 := Fin.val_succ j'
        omega
    · intro j
      induction j using Fin.cases with
      | zero =>
        intro _
        exact ⟨m, rfl⟩
      | succ j' =>
        intro h
        rw [Fin.cons_succ]
        apply hFq
        have h1 : ((j'.succ : Fin (r + 1)) : ℕ) = (j' : ℕ) + 1 := Fin.val_succ j'
        omega

/-- a nonzero `x` and `n - 1` members of a spanning family forming a nonsingular matrix -/
theorem exists_det_ne_zero (hn : 1 ≤ n) (x : Fin n → K) (hx : x ≠ 0) (q : Fin M → Fin n → K)
    (hq : ∀ u : Fin n → K, (∀ m, ∑ i, u i * q m i = 0) → u = 0) :
    ∃ F : Matrix (Fin n) (Fin n) K, F.det ≠ 0 ∧
      (∀ j : Fin n, (j : ℕ) = n - 1 → F j = x) ∧
      (∀ j : Fin n, (j : ℕ) ≠ n - 1 → ∃ m, F j = q m) := by
  obtain ⟨F, hF, hFx, hFq⟩ := exists_rows x hx q hq n hn le_rfl
  refine ⟨Matrix.of F, ?_, hFx, hFq⟩
  have h1 : IsUnit (Matrix.of F) :=
    (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of F)).mp hF
  exact ((Matrix.isUnit_iff_isUnit_det _).mp h1).ne_zero

end ExpAlpha
end

/- ClaudeLean.DetArg -/
section
-- The determinant argument of the measure theorem.



open NumberField

namespace ExpAlpha

theorem prod_ite_single {n : ℕ} (j0 : Fin n) (a b : ℝ) :
    ∏ j, (if j = j0 then a else b) = a * b ^ (n - 1) := by
  have h : ∀ j ∈ ({j0}ᶜ : Finset (Fin n)), (if j = j0 then a else b) = b := by
    intro j hj
    exact if_neg (fun h => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr h))
  rw [Fintype.prod_eq_mul_prod_compl j0, if_pos rfl, Finset.prod_congr rfl h, Finset.prod_const,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

theorem pow_pred_le (Ht : ℝ) (hHt1 : 1 ≤ Ht) (n : ℕ) : Ht ^ (n - 1) ≤ Ht * Ht ^ (n - 2) := by
  by_cases h2 : 2 ≤ n
  · have e : n - 1 = (n - 2) + 1 := by omega
    rw [e, pow_succ, mul_comm]
  · have e1 : n - 1 = 0 := by omega
    have e2 : n - 2 = 0 := by omega
    rw [e1, e2, pow_zero, mul_one]
    exact hHt1

variable {K : Type*} [Field K] [NumberField K]


theorem det_argument {n M : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℂ) (i0 : Fin n) (x : Fin n → ℤ)
    (hx : x ≠ 0) (X : ℝ) (hX1 : 1 ≤ X) (hxX : ∀ i, |(x i : ℝ)| ≤ X)
    (q : Fin M → Fin n → 𝓞 K)
    (hq : ∀ u : Fin n → K, (∀ m, ∑ i, u i * (algebraMap (𝓞 K) K) (q m i) = 0) → u = 0)
    (Ht Sm : ℝ) (hHt1 : 1 ≤ Ht) (hSm0 : 0 ≤ Sm)
    (hHt : ∀ m i, house ((algebraMap (𝓞 K) K) (q m i)) ≤ Ht)
    (hSm : ∀ (τ : K →+* ℂ) m, ‖∑ i, τ ((algebraMap (𝓞 K) K) (q m i)) * θ i‖ ≤ Sm) :
    ‖θ i0‖ ≤ (n.factorial : ℝ) *
      (‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) + X * Sm * Ht ^ (n - 2)) := by
  have hx' : (fun i => ((x i : ℤ) : K)) ≠ 0 := by
    intro h
    apply hx
    funext i
    have h1 : ((x i : ℤ) : K) = 0 := congrFun h i
    exact Int.cast_eq_zero.mp h1
  obtain ⟨F, hdet, hFx, hFq⟩ :=
    exists_det_ne_zero hn (fun i => ((x i : ℤ) : K)) hx' (fun m i => (algebraMap (𝓞 K) K) (q m i)) hq
  choose mm hmm using hFq
  have hent : ∀ j i, ∃ z : 𝓞 K, F j i = (algebraMap (𝓞 K) K) z := by
    intro j i
    by_cases h : (j : ℕ) = n - 1
    · refine ⟨((x i : ℤ) : 𝓞 K), ?_⟩
      rw [hFx j h]
      simp
    · exact ⟨q (mm j h) i, by rw [hmm j h]⟩
  choose FI hFI using hent
  have hdetI : F.det = (algebraMap (𝓞 K) K) (Matrix.det (Matrix.of FI)) := by
    rw [RingHom.map_det]
    congr 1
    ext j i
    simp [hFI]
  have hint : IsIntegral ℤ F.det := by
    rw [hdetI]
    exact RingOfIntegers.isIntegral_coe _
  have hh := house_eq_sup' F.det
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ' : K →+* ℂ => ‖φ' F.det‖₊)
  rw [hτ] at hh
  have h1τ : 1 ≤ ‖τ F.det‖ := by
    have h1 := one_le_house_of_isIntegral hint hdet
    rw [hh] at h1
    simpa using h1
  have hdetc : (F.map τ).det = τ F.det := (RingHom.map_det τ F).symm
  have hcr : (F.map τ).det * θ i0
      = ((F.map τ).updateCol i0 ((F.map τ).mulVec θ)).det := by
    have hc : (F.map τ).cramer ((F.map τ).mulVec θ) = (F.map τ).det • θ := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    have h2 := congrFun hc i0
    rw [Matrix.cramer_apply] at h2
    rw [h2]
    simp
  have hv : ∀ j, ((F.map τ).mulVec θ) j = ∑ i', (F.map τ) j i' * θ i' := fun j => rfl
  have hrow_last : ∀ j : Fin n, (j : ℕ) = n - 1 → ∀ i, (F.map τ) j i = (x i : ℂ) := by
    intro j h i
    simp [Matrix.map_apply, hFx j h]
  have hrow_other : ∀ (j : Fin n) (h : (j : ℕ) ≠ n - 1) (i : Fin n),
      (F.map τ) j i = τ ((algebraMap (𝓞 K) K) (q (mm j h) i)) := by
    intro j h i
    simp [Matrix.map_apply, hmm j h]
  have hXpos : (0 : ℝ) < X := by linarith
  have hHtpos : (0 : ℝ) < Ht := by linarith
  have hX0 : X ≠ 0 := hXpos.ne'
  have hHt0 : Ht ≠ 0 := hHtpos.ne'
  have ha0 : 0 ≤ ‖∑ i, (x i : ℂ) * θ i‖ := norm_nonneg _
  have hκa : ‖∑ i, (x i : ℂ) * θ i‖ / X ≤ max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
    le_max_left _ _
  have hκs : Sm / Ht ≤ max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) := le_max_right _ _
  have hκ0 : 0 ≤ max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
    (div_nonneg ha0 hXpos.le).trans hκa
  have hentry : ∀ j i, ‖((F.map τ).updateCol i0 ((F.map τ).mulVec θ)) j i‖
      ≤ (if j = (⟨n - 1, by omega⟩ : Fin n) then X else Ht)
        * (if i = i0 then max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) else 1) := by
    intro j i
    rw [Matrix.updateCol_apply]
    by_cases hi : i = i0
    · rw [if_pos hi, if_pos hi]
      by_cases hj : j = (⟨n - 1, by omega⟩ : Fin n)
      · have hj' : (j : ℕ) = n - 1 := by rw [hj]
        rw [if_pos hj, hv, Finset.sum_congr rfl (fun i' _ => by rw [hrow_last j hj' i'])]
        have e : ‖∑ i, (x i : ℂ) * θ i‖ = X * (‖∑ i, (x i : ℂ) * θ i‖ / X) := by
          field_simp
        calc ‖∑ i, (x i : ℂ) * θ i‖ = X * (‖∑ i, (x i : ℂ) * θ i‖ / X) := e
          _ ≤ X * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
              mul_le_mul_of_nonneg_left hκa hXpos.le
      · have hj' : (j : ℕ) ≠ n - 1 := fun h => hj (Fin.ext h)
        rw [if_neg hj, hv, Finset.sum_congr rfl (fun i' _ => by rw [hrow_other j hj' i'])]
        have e : Sm = Ht * (Sm / Ht) := by
          field_simp
        calc ‖∑ i', τ ((algebraMap (𝓞 K) K) (q (mm j hj') i')) * θ i'‖ ≤ Sm := hSm τ (mm j hj')
          _ = Ht * (Sm / Ht) := e
          _ ≤ Ht * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
              mul_le_mul_of_nonneg_left hκs hHtpos.le
    · rw [if_neg hi, if_neg hi, mul_one]
      by_cases hj : j = (⟨n - 1, by omega⟩ : Fin n)
      · have hj' : (j : ℕ) = n - 1 := by rw [hj]
        rw [if_pos hj, hrow_last j hj' i, Complex.norm_intCast]
        exact hxX i
      · have hj' : (j : ℕ) ≠ n - 1 := fun h => hj (Fin.ext h)
        rw [if_neg hj, hrow_other j hj' i]
        exact (norm_embedding_le_house _ τ).trans (hHt _ _)
  have hmain : X * Ht ^ (n - 1) * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)
      ≤ ‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) + X * Sm * Ht ^ (n - 2) := by
    have hmax : max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)
        ≤ ‖∑ i, (x i : ℂ) * θ i‖ / X + Sm / Ht :=
      max_le (le_add_of_nonneg_right (div_nonneg hSm0 hHtpos.le))
        (le_add_of_nonneg_left (div_nonneg ha0 hXpos.le))
    have hpos : 0 ≤ X * Ht ^ (n - 1) := mul_nonneg hXpos.le (pow_nonneg hHtpos.le _)
    have e1 : X * Ht ^ (n - 1) * (‖∑ i, (x i : ℂ) * θ i‖ / X)
        = ‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) := by
      field_simp
    have e3 : X * Ht ^ (n - 1) * (Sm / Ht) = (X * Sm / Ht) * Ht ^ (n - 1) := by ring
    have e4 : (X * Sm / Ht) * (Ht * Ht ^ (n - 2)) = X * Sm * Ht ^ (n - 2) := by
      field_simp
    have e2 : X * Ht ^ (n - 1) * (Sm / Ht) ≤ X * Sm * Ht ^ (n - 2) := by
      rw [e3, ← e4]
      exact mul_le_mul_of_nonneg_left (pow_pred_le Ht hHt1 n)
        (div_nonneg (mul_nonneg hXpos.le hSm0) hHtpos.le)
    calc X * Ht ^ (n - 1) * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)
        ≤ X * Ht ^ (n - 1) * (‖∑ i, (x i : ℂ) * θ i‖ / X + Sm / Ht) :=
          mul_le_mul_of_nonneg_left hmax hpos
      _ = X * Ht ^ (n - 1) * (‖∑ i, (x i : ℂ) * θ i‖ / X) + X * Ht ^ (n - 1) * (Sm / Ht) := by
          ring
      _ ≤ ‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) + X * Sm * Ht ^ (n - 2) := by
          rw [e1]
          exact add_le_add (le_refl _) e2
  have hfin : ‖θ i0‖ ≤ ‖(F.map τ).det * θ i0‖ := by
    rw [norm_mul, hdetc]
    exact le_mul_of_one_le_left (norm_nonneg _) h1τ
  rw [hcr] at hfin
  refine hfin.trans ?_
  refine (norm_det_le_rank_one _ _ _ hentry).trans ?_
  rw [prod_ite_single (⟨n - 1, by omega⟩ : Fin n) X Ht,
    prod_ite_single i0 (max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)) 1, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)

end ExpAlpha
end

/- ClaudeLean.Endgame -/
section
-- The final choice of H: from the approximation package to the measure of linear independence.



open NumberField

namespace ExpAlpha
open Classical

variable {K : Type*} [Field K] [NumberField K]


theorem measure_endgame {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℂ) (i0 : Fin n) (hθ0 : θ i0 ≠ 0)
    (δ ε : ℝ) (hδ : 0 < δ) (hδn : (n : ℝ) * δ < 1)
    (hE : (1 + δ) * (1 + δ) * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ))
    (H1 : ℕ)
    (hpk : ∀ H : ℕ, H1 ≤ H → ∃ (M : ℕ) (q : Fin M → Fin n → 𝓞 K),
      (∀ u : Fin n → K, (∀ m, ∑ i, u i * (algebraMap (𝓞 K) K) (q m i) = 0) → u = 0) ∧
      (∀ m i, house ((algebraMap (𝓞 K) K) (q m i)) ≤ ((H : ℝ) ^ H) ^ (1 + δ)) ∧
      (∀ (τ : K →+* ℂ) m, ‖∑ i, τ ((algebraMap (𝓞 K) K) (q m i)) * θ i‖
        ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-((n : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  obtain ⟨H2, hH2⟩ := self_pow_growth δ hδ
  obtain ⟨H1', hH1'def⟩ : ∃ H1' : ℕ, H1' = max (max H1 (H2 + 1)) 2 := ⟨_, rfl⟩
  have hH1a : H1 ≤ H1' := by
    rw [hH1'def]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hH1b : H2 + 1 ≤ H1' := by
    rw [hH1'def]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hH1c : 2 ≤ H1' := by
    rw [hH1'def]
    exact le_max_right _ _
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < ‖θ i0‖ := norm_pos_iff.mpr hθ0
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1nδ : 0 < 1 - (n : ℝ) * δ := by linarith
  have hs0 : 1 - (n : ℝ) * δ ≠ 0 := h1nδ.ne'
  have hE1 : 0 ≤ (1 + δ) * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  obtain ⟨c1, hc1def⟩ : ∃ c1 : ℝ, c1 = 1 + 2 * (n.factorial : ℝ) / ‖θ i0‖ := ⟨_, rfl⟩
  have hc1 : 1 ≤ c1 := by
    rw [hc1def]
    have h : 0 ≤ 2 * (n.factorial : ℝ) / ‖θ i0‖ :=
      div_nonneg (mul_nonneg (by norm_num) hnf.le) ht.le
    linarith
  have hc1pos : 0 < c1 := by linarith
  have hH1'1 : (1 : ℝ) ≤ (H1' : ℝ) := by
    have h : 1 ≤ H1' := by omega
    exact_mod_cast h
  have hℓ0 : (1 : ℝ) ≤ (H1' : ℝ) ^ H1' := one_le_pow₀ hH1'1
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = (n.factorial : ℝ)
      * ((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1)) * c1 ^ ((n : ℝ) - 1 + ε) := ⟨_, rfl⟩
  have hK1 : 0 < K1 := by
    rw [hK1def]
    exact mul_pos (mul_pos hnf (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos hc1pos _)
  refine ⟨‖θ i0‖ / (2 * K1), div_pos ht (mul_pos two_pos hK1), ?_⟩
  intro x hx X hX1 hxX
  have hXpos : 0 < X := by linarith
  have hX0 : X ≠ 0 := hXpos.ne'
  have hc10 : c1 ≠ 0 := hc1pos.ne'
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = c1 * X := ⟨_, rfl⟩
  have hW1 : 1 ≤ W := by
    rw [hWdef]
    exact one_le_mul_of_one_le_of_one_le hc1 hX1
  have hWpos : 0 < W := by linarith
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = W ^ (1 / (1 - (n : ℝ) * δ)) := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hW1 (one_div_nonneg.mpr h1nδ.le)
  have hex : ∃ H : ℕ, H1' ≤ H ∧ Y ≤ (H : ℝ) ^ H := by
    refine ⟨max H1' ⌈Y⌉₊, le_max_left _ _, ?_⟩
    have h1 : Y ≤ ((max H1' ⌈Y⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right H1' ⌈Y⌉₊)
    have h2 : (1 : ℝ) ≤ ((max H1' ⌈Y⌉₊ : ℕ) : ℝ) := by linarith
    have h3 : 1 ≤ max H1' ⌈Y⌉₊ := le_trans (by omega) (le_max_left H1' ⌈Y⌉₊)
    have h4 := pow_le_pow_right₀ h2 h3
    rw [pow_one] at h4
    exact h1.trans h4
  obtain ⟨H, hHdef⟩ : ∃ H, H = Nat.find hex := ⟨_, rfl⟩
  have hP := Nat.find_spec hex
  rw [← hHdef] at hP
  obtain ⟨hHge, hYle⟩ := hP
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by
    have h : 1 ≤ H := by omega
    exact_mod_cast h
  have hℓ1 : (1 : ℝ) ≤ (H : ℝ) ^ H := one_le_pow₀ hH1
  have hℓpos : (0 : ℝ) < (H : ℝ) ^ H := by linarith
  have hY1δ : 1 ≤ Y ^ (1 + δ) := Real.one_le_rpow hY1 (by linarith)
  have hℓup : (H : ℝ) ^ H ≤ (H1' : ℝ) ^ H1' * Y ^ (1 + δ) := by
    by_cases hc : H = H1'
    · rw [hc]
      exact le_mul_of_one_le_right (by linarith) hY1δ
    · have hk : H1' ≤ H - 1 := by omega
      have hnot := Nat.find_min hex (show H - 1 < Nat.find hex by rw [← hHdef]; omega)
      have hlt : ((H - 1 : ℕ) : ℝ) ^ (H - 1) < Y := by
        by_contra h
        exact hnot ⟨hk, not_lt.mp h⟩
      have hg := hH2 (H - 1) (by omega)
      have e : H - 1 + 1 = H := by omega
      rw [e] at hg
      have h5 : (((H - 1 : ℕ) : ℝ) ^ (H - 1)) ^ (1 + δ) ≤ Y ^ (1 + δ) :=
        Real.rpow_le_rpow (by positivity) hlt.le (by linarith)
      exact (hg.trans h5).trans (le_mul_of_one_le_left (by linarith) hℓ0)
  obtain ⟨M, q, hspan, hht, hsm⟩ := hpk H (hH1a.trans hHge)
  have hHt1 : 1 ≤ ((H : ℝ) ^ H) ^ (1 + δ) := Real.one_le_rpow hℓ1 (by linarith)
  have hSm0 : 0 ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) := Real.rpow_nonneg hℓpos.le _
  have hdet := det_argument (by omega : 1 ≤ n) θ i0 x hx X hX1 hxX q hspan _ _ hHt1 hSm0 hht hsm
  have e1 : (((H : ℝ) ^ H) ^ (1 + δ)) ^ (n - 1) = ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1)) := by
    rw [← Real.rpow_natCast (((H : ℝ) ^ H) ^ (1 + δ)) (n - 1), ← Real.rpow_mul hℓpos.le,
      Nat.cast_sub (by omega), Nat.cast_one]
  have e2 : ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) * (((H : ℝ) ^ H) ^ (1 + δ)) ^ (n - 2)
      = ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ)) := by
    rw [← Real.rpow_natCast (((H : ℝ) ^ H) ^ (1 + δ)) (n - 2), ← Real.rpow_mul hℓpos.le,
      ← Real.rpow_add hℓpos, Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  have hstar : ‖θ i0‖ ≤ ‖∑ i, (x i : ℂ) * θ i‖
        * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1)))
      + X * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ))) := by
    rw [e1] at hdet
    have e3 : X * ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) * (((H : ℝ) ^ H) ^ (1 + δ)) ^ (n - 2)
        = X * ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ)) := by
      rw [mul_assoc, e2]
    rw [e3] at hdet
    refine hdet.trans (le_of_eq ?_)
    ring
  have hℓW : W ≤ ((H : ℝ) ^ H) ^ (1 - (n : ℝ) * δ) := by
    have h := Real.rpow_le_rpow (by linarith) hYle h1nδ.le
    have e : Y ^ (1 - (n : ℝ) * δ) = W := by
      rw [hYdef, ← Real.rpow_mul hWpos.le, one_div_mul_cancel hs0, Real.rpow_one]
    rw [e] at h
    exact h
  have hsmall : X * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ (-(1 - (n : ℝ) * δ))) ≤ ‖θ i0‖ / 2 := by
    rw [Real.rpow_neg hℓpos.le]
    have h1 : (((H : ℝ) ^ H) ^ (1 - (n : ℝ) * δ))⁻¹ ≤ W⁻¹ := by
      first
      | exact inv_anti₀ hWpos hℓW
      | exact inv_le_inv_of_le hWpos hℓW
    have h2 : X * ((n.factorial : ℝ) * (((H : ℝ) ^ H) ^ (1 - (n : ℝ) * δ))⁻¹)
        ≤ X * ((n.factorial : ℝ) * W⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hnf.le) hXpos.le
    refine h2.trans ?_
    have e : X * ((n.factorial : ℝ) * W⁻¹) = (n.factorial : ℝ) * c1⁻¹ := by
      rw [hWdef, mul_inv]
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [e]
    have h3 : (n.factorial : ℝ) ≤ ‖θ i0‖ / 2 * c1 := by
      have ht0 : ‖θ i0‖ ≠ 0 := ht.ne'
      have e' : ‖θ i0‖ / 2 * c1 = ‖θ i0‖ / 2 + (n.factorial : ℝ) := by
        rw [hc1def]
        first
        | (field_simp; done)
        | (field_simp; ring)
      rw [e']
      linarith
    calc (n.factorial : ℝ) * c1⁻¹ ≤ ‖θ i0‖ / 2 * c1 * c1⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hc1pos.le)
      _ = ‖θ i0‖ / 2 := mul_inv_cancel_right₀ hc10 _
  have ha0 := norm_nonneg (∑ i, (x i : ℂ) * θ i)
  have hhalf : ‖θ i0‖ / 2 ≤ ‖∑ i, (x i : ℂ) * θ i‖
      * ((n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))) := by linarith
  have hhh : (n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))
      ≤ K1 * X ^ ((n : ℝ) - 1 + ε) := by
    have h1 : ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))
        ≤ ((H1' : ℝ) ^ H1' * Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1)) :=
      Real.rpow_le_rpow hℓpos.le hℓup hE1
    have h2 : ((H1' : ℝ) ^ H1' * Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1))
        = ((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
          * (Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1)) :=
      Real.mul_rpow (by linarith) (by linarith)
    have h3 : (Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1))
        = W ^ (((1 + δ) * ((1 + δ) * ((n : ℝ) - 1))) * (1 / (1 - (n : ℝ) * δ))) := by
      rw [hYdef, ← Real.rpow_mul hWpos.le, ← Real.rpow_mul hWpos.le]
      congr 1
      ring
    have hexp : ((1 + δ) * ((1 + δ) * ((n : ℝ) - 1))) * (1 / (1 - (n : ℝ) * δ))
        ≤ (n : ℝ) - 1 + ε := by
      have hx' : (1 + δ) * ((1 + δ) * ((n : ℝ) - 1))
          ≤ ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ) := by
        rw [← mul_assoc]
        exact hE
      have h4 := mul_le_mul_of_nonneg_right hx' (one_div_nonneg.mpr h1nδ.le)
      have e5 : ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ) * (1 / (1 - (n : ℝ) * δ))
          = (n : ℝ) - 1 + ε := by
        rw [mul_assoc, mul_one_div_cancel hs0, mul_one]
      rw [e5] at h4
      exact h4
    have h6 : W ^ (((1 + δ) * ((1 + δ) * ((n : ℝ) - 1))) * (1 / (1 - (n : ℝ) * δ)))
        ≤ W ^ ((n : ℝ) - 1 + ε) := Real.rpow_le_rpow_of_exponent_le hW1 hexp
    have h7 : W ^ ((n : ℝ) - 1 + ε) = c1 ^ ((n : ℝ) - 1 + ε) * X ^ ((n : ℝ) - 1 + ε) := by
      rw [hWdef]
      exact Real.mul_rpow hc1pos.le hXpos.le
    rw [hK1def]
    calc (n.factorial : ℝ) * ((H : ℝ) ^ H) ^ ((1 + δ) * ((n : ℝ) - 1))
        ≤ (n.factorial : ℝ) * (((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
            * (Y ^ (1 + δ)) ^ ((1 + δ) * ((n : ℝ) - 1))) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 hnf.le
      _ ≤ (n.factorial : ℝ) * (((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
            * (c1 ^ ((n : ℝ) - 1 + ε) * X ^ ((n : ℝ) - 1 + ε))) := by
          rw [h3, ← h7]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg (by linarith) _)) hnf.le
      _ = (n.factorial : ℝ) * ((H1' : ℝ) ^ H1') ^ ((1 + δ) * ((n : ℝ) - 1))
            * c1 ^ ((n : ℝ) - 1 + ε) * X ^ ((n : ℝ) - 1 + ε) := by ring
  have hZ : 0 < K1 * X ^ ((n : ℝ) - 1 + ε) := mul_pos hK1 (Real.rpow_pos_of_pos hXpos _)
  have h1 : ‖θ i0‖ / 2 ≤ ‖∑ i, (x i : ℂ) * θ i‖ * (K1 * X ^ ((n : ℝ) - 1 + ε)) :=
    hhalf.trans (mul_le_mul_of_nonneg_left hhh ha0)
  rw [Real.rpow_neg hXpos.le]
  calc ‖θ i0‖ / (2 * K1) * (X ^ ((n : ℝ) - 1 + ε))⁻¹
      = (‖θ i0‖ / 2) * (K1 * X ^ ((n : ℝ) - 1 + ε))⁻¹ := by
        rw [mul_inv]
        ring
    _ ≤ ‖∑ i, (x i : ℂ) * θ i‖ * (K1 * X ^ ((n : ℝ) - 1 + ε))
          * (K1 * X ^ ((n : ℝ) - 1 + ε))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hZ.le)
    _ = ‖∑ i, (x i : ℂ) * θ i‖ := mul_inv_cancel_right₀ hZ.ne' _

end ExpAlpha
end

/- ClaudeLean.Measure -/
section
-- The bridge (constraints for large H) and the measure theorem.




open Polynomial Module NumberField

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

theorem Tf_ge_rat (d e : ℕ) (ε : ℚ) (H : ℕ) :
    ((d : ℚ) / (e : ℚ) - ε) * (H : ℚ) ≤ ((Tf d e ε H : ℕ) : ℚ) := Nat.le_ceil _

theorem Mf_ge_rat (Γc cM : ℕ) (ε : ℚ) (H : ℕ) :
    ε * (Γc : ℚ) * (H : ℚ) + (cM : ℚ) ≤ ((Mf Γc cM ε H : ℕ) : ℚ) := by
  have h : ε * (Γc : ℚ) * (H : ℚ) ≤ ((⌈ε * (Γc : ℚ) * (H : ℚ)⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
  unfold Mf
  push_cast
  linarith

theorem bridge (n : ℕ) (hn : 2 ≤ n) (d e : ℕ) (he : 0 < e) (hde : e ≤ d) (c0 Cs R Cc : ℝ)
    (hc0 : 1 ≤ c0) (hCs : 1 ≤ Cs) (hR : 1 ≤ R) (hCc : 1 ≤ Cc) (D : ℕ) (hD : 1 ≤ D)
    (Ωc Γc : ℕ) (hΩc : 1 ≤ Ωc) (ε : ℚ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (cM : ℕ)
    (hν : (n : ℝ) - δ ≤ (d : ℝ) / (e : ℝ) - (ε : ℝ) * (1 + (Γc : ℝ)) - δ / 3) :
    ∃ H1 : ℕ, ∀ H : ℕ, H1 ≤ H →
      1 ≤ H ∧ 0 < Tf d e ε H ∧ e * Tf d e ε H < d * (H + 1) ∧
      H + Mf Γc cM ε H ≤ Tf d e ε H ∧
      HtB Ωc D R (BhB d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H)) H (Mf Γc cM ε H)
        ≤ ((H : ℝ) ^ H) ^ (1 + δ) ∧
      SmB Γc (n * Ωc) D R Cc (BhB d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H)) H (Tf d e ε H)
          (Mf Γc cM ε H)
        ≤ ((H : ℝ) ^ H) ^ (-((n : ℝ) - 1 - 2 * δ)) := by
  have he' : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have he0 : (e : ℝ) ≠ 0 := he'.ne'
  have hde' : (e : ℝ) ≤ (d : ℝ) := by exact_mod_cast hde
  have hd1 : 1 ≤ d := le_trans he hde
  have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hε0 : (ε : ℝ) ≠ 0 := hεr.ne'
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΓ0 : (0 : ℝ) ≤ (Γc : ℝ) := Nat.cast_nonneg _
  have hεΓ : 0 ≤ (ε : ℝ) * (Γc : ℝ) := mul_nonneg hεr.le hΓ0
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (d : ℝ) / (e : ℝ) := ⟨_, rfl⟩
  rw [← hμ] at hν
  have hμe : μ * (e : ℝ) = (d : ℝ) := by
    rw [hμ]
    field_simp
  have hμε : 1 ≤ μ - (ε : ℝ) := by linarith
  have hq0 : 0 ≤ (d : ℚ) / (e : ℚ) - ε := by
    have h : (0 : ℝ) ≤ (((d : ℚ) / (e : ℚ) - ε : ℚ) : ℝ) := by
      push_cast
      rw [← hμ]
      linarith
    exact_mod_cast h
  have hTge : ∀ H : ℕ, (μ - (ε : ℝ)) * (H : ℝ) ≤ (Tf d e ε H : ℝ) := fun H => by
    have h := Tf_ge d e ε H
    rw [← hμ] at h
    exact h
  have hTle : ∀ H : ℕ, (Tf d e ε H : ℝ) ≤ (μ - (ε : ℝ)) * (H : ℝ) + 1 := fun H => by
    have h := Tf_le d e ε H hq0
    rw [← hμ] at h
    exact h
  have hTt : ∀ H, 1 ≤ H → (Tf d e ε H : ℝ) ≤ (μ + 1) * H := by
    intro H hH
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 := hTle H
    have p : 0 ≤ (ε : ℝ) * (H : ℝ) := mul_nonneg hεr.le (by linarith)
    linarith
  have hMm : ∀ H, 1 ≤ H → (Mf Γc cM ε H : ℝ) ≤ ((ε : ℝ) * (Γc : ℝ) + 1 + (cM : ℝ)) * H := by
    intro H hH
    have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 := Mf_le Γc cM ε H hε.le
    have p : 0 ≤ (cM : ℝ) * ((H : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = μ / (ε : ℝ) := ⟨_, rfl⟩
  have hμpos : 0 < μ := by linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκdef]
    exact div_nonneg hμpos.le hεr.le
  have hBhEB := EB_BhBk d e hd1 c0 Cs R Cc hc0 hCs hR hCc D hD (n * Ωc)
    (Nat.mul_pos (by omega) hΩc) (fun H => Tf d e ε H) (μ + 1) hTt κ hκ0
  obtain ⟨Ha, hHa⟩ := HtB_le Ωc D R hR
    (fun H => BhBk d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H) κ) hBhEB
    (fun H => Mf Γc cM ε H) _ hMm δ hδ
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = μ - (ε : ℝ) * (1 + (Γc : ℝ)) - δ / 3 := ⟨_, rfl⟩
  rw [← hνdef] at hν
  have hν1 : 1 ≤ ν := by linarith
  obtain ⟨Hb, hHb⟩ := SmB_le Γc (n * Ωc) D hD R Cc hR hCc
    (fun H => BhBk d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H) κ) hBhEB
    (fun H => Tf d e ε H) (fun H => Mf Γc cM ε H) (μ + 1) _ hTt hMm ν δ ((n : ℝ) - 1 - 2 * δ)
    hν1 hδ (by linarith)
  refine ⟨max (max Ha Hb) (max (max ⌈1 / (ε : ℝ)⌉₊ ⌈3 * ((cM : ℝ) + 1) / δ⌉₊)
    (max (3 * (cM + 1)) 1)), ?_⟩
  intro H hH
  have hHa' : Ha ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHb' : Hb ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
  have hH2 := le_trans (le_max_right _ _) hH
  have hHε : ⌈1 / (ε : ℝ)⌉₊ ≤ H :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH2
  have hHδ : ⌈3 * ((cM : ℝ) + 1) / δ⌉₊ ≤ H :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH2
  have hH3 : 3 * (cM + 1) ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH2
  have hH1 : 1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH2
  have hH1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hH0r : (0 : ℝ) ≤ (H : ℝ) := by linarith
  have hHne : (H : ℝ) ≠ 0 := by
    intro h
    rw [h] at hH1r
    norm_num at hH1r
  have hεH : 1 ≤ (ε : ℝ) * (H : ℝ) := by
    have h : 1 / (ε : ℝ) ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hHε)
    have h2 := mul_le_mul_of_nonneg_left h hεr.le
    rw [mul_one_div_cancel hε0] at h2
    exact h2
  have hδH : (cM : ℝ) + 1 ≤ δ / 3 * (H : ℝ) := by
    have h : 3 * ((cM : ℝ) + 1) / δ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hHδ)
    have h2 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ δ / 3)
    have hδ0 : δ ≠ 0 := hδ.ne'
    have e : δ / 3 * (3 * ((cM : ℝ) + 1) / δ) = (cM : ℝ) + 1 := by
      field_simp
    rw [e] at h2
    exact h2
  have h3H : 3 * ((cM : ℝ) + 1) ≤ (H : ℝ) := by exact_mod_cast hH3
  have hT1 := hTge H
  have hT2 := hTle H
  have hM1 := Mf_ge Γc cM ε H
  have hM2 := Mf_le Γc cM ε H hε.le
  have hx : (e : ℝ) * ((μ - (ε : ℝ)) * (H : ℝ) + 1)
      = (d : ℝ) * (H : ℝ) - (e : ℝ) * ((ε : ℝ) * (H : ℝ)) + (e : ℝ) := by
    rw [← hμe]
    ring
  have heT : (e : ℝ) * (Tf d e ε H : ℝ) ≤ (e : ℝ) * ((μ - (ε : ℝ)) * (H : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hT2 he'.le
  have heε : (e : ℝ) * 1 ≤ (e : ℝ) * ((ε : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_left hεH he'.le
  have hnum : (e : ℝ) * (Tf d e ε H : ℝ) ≤ (d : ℝ) * (H : ℝ) := by linarith
  have hcast1 : ((e * Tf d e ε H : ℕ) : ℝ) = (e : ℝ) * (Tf d e ε H : ℝ) := Nat.cast_mul _ _
  have hcast2 : ((d * (H + 1) : ℕ) : ℝ) = (d : ℝ) * ((H : ℝ) + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hc2 : e * Tf d e ε H < d * (H + 1) := by
    have h : ((e * Tf d e ε H : ℕ) : ℝ) < ((d * (H + 1) : ℕ) : ℝ) := by
      rw [hcast1, hcast2]
      linarith
    exact_mod_cast h
  have hc1 : 0 < Tf d e ε H := by
    have h1 : 1 ≤ (μ - (ε : ℝ)) * (H : ℝ) := one_le_mul_of_one_le_of_one_le hμε hH1r
    have h : (0 : ℝ) < (Tf d e ε H : ℝ) := by linarith
    exact_mod_cast h
  have hg3 : (1 : ℝ) / 3 ≤ μ - (ε : ℝ) * (1 + (Γc : ℝ)) - 1 := by linarith
  have hg3H : (1 / 3) * (H : ℝ) ≤ (μ - (ε : ℝ) * (1 + (Γc : ℝ)) - 1) * (H : ℝ) :=
    mul_le_mul_of_nonneg_right hg3 hH0r
  have hc3r : (H : ℝ) + (Mf Γc cM ε H : ℝ) ≤ (Tf d e ε H : ℝ) := by linarith
  have hc3 : H + Mf Γc cM ε H ≤ Tf d e ε H := by exact_mod_cast hc3r
  have hMT : Mf Γc cM ε H ≤ Tf d e ε H := by omega
  have hJ : ν * (H : ℝ) ≤ ((Tf d e ε H - Mf Γc cM ε H : ℕ) : ℝ) := by
    rw [Nat.cast_sub hMT, hνdef]
    linarith
  have hκle : ((e * Tf d e ε H : ℕ) : ℝ)
      / (((d * (H + 1) : ℕ) : ℝ) - ((e * Tf d e ε H : ℕ) : ℝ)) ≤ κ := by
    rw [hcast1, hcast2, hκdef]
    have hden : (e : ℝ) * ((ε : ℝ) * (H : ℝ))
        ≤ (d : ℝ) * ((H : ℝ) + 1) - (e : ℝ) * (Tf d e ε H : ℝ) := by linarith
    have hdenpos : 0 < (e : ℝ) * ((ε : ℝ) * (H : ℝ)) := mul_pos he' (by linarith)
    have h1 := div_le_div₀ (mul_nonneg (by linarith) hH0r) hnum hdenpos hden
    have e2 : (d : ℝ) * (H : ℝ) / ((e : ℝ) * ((ε : ℝ) * (H : ℝ))) = μ / (ε : ℝ) := by
      rw [hμ]
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [e2] at h1
    exact h1
  have hBeq := BhBk_eq d e c0 Cs R Cc D (n * Ωc) H (Tf d e ε H) κ hκle
  refine ⟨hH1, hc1, hc2, hc3, ?_, ?_⟩
  · rw [hBeq]
    exact hHa H hHa'
  · rw [hBeq]
    exact hHb H hHb' hJ

variable {K : Type*} [Field K] [NumberField K] {𝔅 : Type*} [Fintype 𝔅]


set_option maxHeartbeats 400000 in
/-- **The measure theorem** (Theorem 3.13 of the 1984 book, for `n ≥ 2` numbers
`θ_i = ∑_β c_{iβ} exp(b_β)` with `D b_β` and `c_{iβ}` algebraic integers of `K`, the functions
`f_i` linearly independent, and `θ_i` invariant under all embeddings of `K`). -/
theorem measure_theorem {n : ℕ} (hn : 2 ≤ n) (bI : 𝔅 → 𝓞 K) (D : ℕ) (hD : 1 ≤ D) (b : 𝔅 → K)
    (hbI : ∀ β, (D : K) * b β = (algebraMap (𝓞 K) K) (bI β)) (hb : Function.Injective b)
    (cI : Fin n → 𝔅 → 𝓞 K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * (algebraMap (𝓞 K) K) (cI i β) = 0) → v = 0)
    (θ : Fin n → ℂ)
    (hθ : ∀ (τ : K →+* ℂ) i, ∑ β, τ ((algebraMap (𝓞 K) K) (cI i β)) * Complex.exp (τ (b β)) = θ i)
    (i0 : Fin n) (hθ0 : θ i0 ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
      C * X ^ (-((n : ℝ) - 1 + ε)) ≤ ‖∑ i, (x i : ℂ) * θ i‖ := by
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h
    rw [h] at hnr
    norm_num at hnr
  have p1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (n : ℝ) * ε := mul_nonneg (by linarith) hε.le
  obtain ⟨Den, hDen⟩ : ∃ Den : ℝ,
      Den = 3 * ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * ε + 1 := ⟨_, rfl⟩
  have hDenpos : 0 < Den := by
    rw [hDen]
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / Den := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos hε hDenpos
  have hδDen : δ * Den = ε := by
    rw [hδdef]
    field_simp
  have hδDen' : δ * (3 * ((n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) * ε + 1) = ε := by
    rw [← hDen]
    exact hδDen
  have hnδ : (n : ℝ) * δ < 1 := by
    by_contra h
    have h1 : 1 ≤ (n : ℝ) * δ := not_lt.mp h
    have h2 := mul_le_mul_of_nonneg_right h1 hDenpos.le
    have h3 : (n : ℝ) * δ * Den = (n : ℝ) * ε := by rw [mul_assoc, hδDen]
    rw [h3, hDen] at h2
    linarith
  have hδ1 : δ ≤ 1 := by
    have h : 2 * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hnr hδ.le
    linarith
  have hE : (1 + δ) * (1 + δ) * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1 + ε) * (1 - (n : ℝ) * δ) := by
    have hδδ : δ * δ ≤ δ := by
      have h := mul_le_mul_of_nonneg_left hδ1 hδ.le
      rw [mul_one] at h
      exact h
    have p := mul_le_mul_of_nonneg_left hδδ (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)
    nlinarith [p, hδDen', hδ.le]
  have hne𝔅 : Nonempty 𝔅 := by
    by_contra hE'
    rw [not_nonempty_iff] at hE'
    have h0 := hc (fun _ => 1) (fun β => (hE'.false β).elim)
    have h1 : (1 : K) = 0 := congrFun h0 ⟨0, by omega⟩
    exact one_ne_zero h1
  obtain ⟨η1, hη1def⟩ : ∃ η1 : ℝ, η1 = δ / (3 * (n : ℝ)) := ⟨_, rfl⟩
  have hη1 : 0 < η1 := by
    rw [hη1def]
    exact div_pos hδ (by linarith)
  have hη1n : (n : ℝ) * η1 = δ / 3 := by
    rw [hη1def]
    field_simp
  obtain ⟨N, hN1, hNr⟩ := exists_ratio_close (fun J => (sumB b J).card) (Fintype.card 𝔅)
    (by show 0 < (sumB b 0).card
        rw [sumB_zero]
        simp) (fun J => card_sumB_le b J) η1 hη1
  have hNr' : (1 - η1) * ((sumB b N).card : ℝ) ≤ ((sumB b (N - 1)).card : ℝ) := hNr
  obtain ⟨ωI, CI, hωI, hCI, hωb, hCb⟩ := exists_system_data (n := n) bI D b hbI cI N
  have hΩ : ∀ w ∈ sumB b (N - 1), ∀ β, b β + w ∈ sumB b N := by
    intro w hw β
    have h := sumB_succ_mem b (N - 1) w hw β
    have e : N - 1 + 1 = N := by omega
    rwa [e] at h
  have hΩne : (sumB b (N - 1)).Nonempty := sumB_nonempty b (N - 1)
  have hΓne : (sumB b N).Nonempty := sumB_nonempty b N
  have hsb0 : 0 ≤ ∑ β, house ((algebraMap (𝓞 K) K) (bI β)) := Finset.sum_nonneg (fun β _ => house_nonneg _)
  have hsc0 : 0 ≤ ∑ i, ∑ β, house ((algebraMap (𝓞 K) K) (cI i β)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun β _ => house_nonneg _))
  have hNsb : 0 ≤ (N : ℝ) * ∑ β, house ((algebraMap (𝓞 K) K) (bI β)) := mul_nonneg (Nat.cast_nonneg N) hsb0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 + (N : ℝ) * ∑ β, house ((algebraMap (𝓞 K) K) (bI β)) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    linarith
  obtain ⟨Cc, hCcdef⟩ : ∃ Cc : ℝ, Cc = 1 + ∑ i, ∑ β, house ((algebraMap (𝓞 K) K) (cI i β)) := ⟨_, rfl⟩
  have hCc1 : 1 ≤ Cc := by
    rw [hCcdef]
    linarith
  have hRω : ∀ a, house ((algebraMap (𝓞 K) K) (ωI a)) ≤ R := fun a => (hωb a).trans (by rw [hRdef]; linarith)
  have hCcb : ∀ A a, house ((algebraMap (𝓞 K) K) (CI A a)) ≤ Cc := fun A a =>
    (hCb A a).trans (by rw [hCcdef]; linarith)
  have hDK : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hRA : ∀ A : (sumB b N), house ((A : K)) ≤ R := by
    intro A
    obtain ⟨z, hz1, hz2⟩ := sumB_integral bI D b hbI N (A : K) A.2
    have e : (A : K) = (algebraMap (𝓞 K) K) z / (D : K) := by
      rw [hz1]
      first
      | rw [mul_div_cancel_left₀ _ hDK]
      | field_simp
    rw [e]
    exact (house_div_natCast_le _ D (by omega)).trans (hz2.trans (by rw [hRdef]; linarith))
  obtain ⟨d, e, c0, Cs, hepos, hslope, hdle, hc01, hCs1, hpkg⟩ :=
    approx_package b hb cI hc (by omega) D hD (sumB b (N - 1)) (sumB b N) hΩ hΩne ωI CI hωI hCI
      R Cc hR1 hCc1 hRω hRA hCcb
  obtain ⟨Ωc, hΩc⟩ : ∃ Ωc, Ωc = (sumB b (N - 1)).card := ⟨_, rfl⟩
  obtain ⟨Γc, hΓc⟩ : ∃ Γc, Γc = (sumB b N).card := ⟨_, rfl⟩
  rw [← hΩc, ← hΓc] at hslope
  rw [← hΩc, ← hΓc] at hNr'
  have hΩc1 : 1 ≤ Ωc := by
    rw [hΩc]
    exact Finset.card_pos.mpr hΩne
  have hΓc1 : (1 : ℝ) ≤ (Γc : ℝ) := by
    have h : 1 ≤ Γc := by
      rw [hΓc]
      exact Finset.card_pos.mpr hΓne
    exact_mod_cast h
  have he' : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hepos
  have hslr : (n : ℝ) * (Ωc : ℝ) * (e : ℝ) ≤ (d : ℝ) * (Γc : ℝ) := by exact_mod_cast hslope
  have key : (n : ℝ) * (1 - η1) * (e : ℝ) ≤ (d : ℝ) := by
    have h1 : (n : ℝ) * ((1 - η1) * (Γc : ℝ)) * (e : ℝ) ≤ (n : ℝ) * (Ωc : ℝ) * (e : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNr' (by linarith))
        (Nat.cast_nonneg e)
    have h2 : (n : ℝ) * (1 - η1) * (e : ℝ) * (Γc : ℝ) ≤ (d : ℝ) * (Γc : ℝ) := by linarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hμge : (n : ℝ) - δ / 3 ≤ (d : ℝ) / (e : ℝ) := by
    have h := div_le_div₀ (Nat.cast_nonneg d) key he' le_rfl
    have e1 : (n : ℝ) * (1 - η1) * (e : ℝ) / (e : ℝ) = (n : ℝ) - δ / 3 := by
      rw [mul_div_assoc, div_self he'.ne', mul_one, mul_sub, mul_one, hη1n]
    rw [e1] at h
    exact h
  have hde : e ≤ d := by
    have h : (e : ℝ) ≤ (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) * (1 - η1) := by
        rw [mul_sub, mul_one, hη1n]
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg e)
      linarith
    exact_mod_cast h
  have hΓpos : (0 : ℝ) < 1 + (Γc : ℝ) := by linarith
  obtain ⟨εq, hεq0, hεq1⟩ := exists_rat_btwn
    (show (0 : ℝ) < δ / (3 * (1 + (Γc : ℝ))) from div_pos hδ (by linarith))
  have hεq0' : 0 < εq := by exact_mod_cast hεq0
  have hεΓ : (εq : ℝ) * (1 + (Γc : ℝ)) ≤ δ / 3 := by
    have h := mul_le_mul_of_nonneg_right hεq1.le hΓpos.le
    have hΓ0' : 1 + (Γc : ℝ) ≠ 0 := hΓpos.ne'
    have e2 : δ / (3 * (1 + (Γc : ℝ))) * (1 + (Γc : ℝ)) = δ / 3 := by
      field_simp
    rw [e2] at h
    exact h
  have hν : (n : ℝ) - δ ≤ (d : ℝ) / (e : ℝ) - (εq : ℝ) * (1 + (Γc : ℝ)) - δ / 3 := by linarith
  obtain ⟨H1, hbr⟩ := bridge n hn d e hepos hde c0 Cs R Cc hc01 hCs1 hR1 hCc1 D hD Ωc Γc hΩc1
    εq hεq0' δ hδ hδ1 (Γc * (n * Ωc) + n * Ωc + 1) hν
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / (3 * (n : ℝ)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    exact div_pos one_pos (by linarith)
  have hη3 : (3 * (n : ℝ)) * η = 1 := by
    rw [hηdef]
    field_simp
  have hηlt : η < 1 := by nlinarith [hη3, hη0]
  obtain ⟨c0', hp311⟩ := prop311 b hb η hη0 hηlt
  refine measure_endgame (K := K) hn θ i0 hθ0 δ ε hδ hnδ hE (max H1 (5 * n * n * c0' + 1)) ?_
  intro H hH
  have hHa : H1 ≤ H := le_trans (le_max_left _ _) hH
  have hHb : 5 * n * n * c0' + 1 ≤ H := le_trans (le_max_right _ _) hH
  obtain ⟨hH1, hT0, hpq, hHM, hHt, hSm⟩ := hbr H hHa
  have hcond : ((n : ℝ) - 1) * (H : ℝ)
      < (1 - η) * ((Tf d e εq H : ℝ) - (n : ℝ) * (c0' : ℝ)) := by
    have hTge := Tf_ge d e εq H
    have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    have hεΓ2 : 0 ≤ (εq : ℝ) * (Γc : ℝ) := mul_nonneg hεq0.le (by linarith)
    have hμε : (n : ℝ) - 2 / 3 ≤ (d : ℝ) / (e : ℝ) - (εq : ℝ) := by linarith
    have h1 : ((n : ℝ) - 2 / 3) * (H : ℝ) ≤ (Tf d e εq H : ℝ) :=
      (mul_le_mul_of_nonneg_right hμε hH0).trans hTge
    have hη1'' : 0 ≤ 1 - η := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hη1''
    have hnc : 0 ≤ (n : ℝ) * (c0' : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h4 : 0 ≤ η * ((n : ℝ) * (c0' : ℝ)) := mul_nonneg hη0.le hnc
    have hHr : 5 * (n : ℝ) * (n : ℝ) * (c0' : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hHb
    -- multiply everything by 9 n > 0 to avoid divisions:  9n(1-η) = 9n - 3
    have h9 : 9 * (n : ℝ) * η = 3 := by linarith
    have hηH : 0 ≤ η * (H : ℝ) := mul_nonneg hη0.le hH0
    have hηnH : η * ((n : ℝ) * (H : ℝ)) = (H : ℝ) / 3 := by
      have : (3 * (n : ℝ)) * η * (H : ℝ) = (H : ℝ) := by rw [hη3, one_mul]
      linarith
    have hnH : 0 ≤ (n : ℝ) * (H : ℝ) := mul_nonneg (by linarith) hH0
    have hncH : (n : ℝ) * (c0' : ℝ) ≤ (H : ℝ) / (5 * (n : ℝ)) - 1 / (5 * (n : ℝ)) := by
      have hpos : (0 : ℝ) < 5 * (n : ℝ) := by linarith
      have e5 : (n : ℝ) * (c0' : ℝ) = (5 * (n : ℝ) * (n : ℝ) * (c0' : ℝ)) / (5 * (n : ℝ)) := by
        field_simp
      have hH1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
      have h6 : (5 * (n : ℝ) * (n : ℝ) * (c0' : ℝ)) / (5 * (n : ℝ))
          ≤ ((H : ℝ) - 1) / (5 * (n : ℝ)) :=
        div_le_div₀ (by linarith) (by linarith) hpos le_rfl
      rw [e5]
      refine h6.trans (le_of_eq ?_)
      ring
    have hH5 : (H : ℝ) / (5 * (n : ℝ)) ≤ (H : ℝ) / 10 :=
      div_le_div₀ hH0 le_rfl (by norm_num) (by linarith)
    have h15 : 0 ≤ 1 / (5 * (n : ℝ)) := by positivity
    -- (1-η)((n-2/3)H) = (n - 2/3)H - η n H + (2/3) η H = (n - 1) H + (2/3) η H
    have e3 : (1 - η) * (((n : ℝ) - 2 / 3) * (H : ℝ))
        = ((n : ℝ) - 1) * (H : ℝ) + 2 / 3 * (η * (H : ℝ)) := by
      have : (1 - η) * (((n : ℝ) - 2 / 3) * (H : ℝ))
          = ((n : ℝ) - 2 / 3) * (H : ℝ) - η * ((n : ℝ) * (H : ℝ)) + 2 / 3 * (η * (H : ℝ)) := by
        ring
      rw [this, hηnH]
      ring
    rw [e3] at h2
    have e7 : (1 - η) * ((Tf d e εq H : ℝ) - (n : ℝ) * (c0' : ℝ))
        = (1 - η) * (Tf d e εq H : ℝ) - (n : ℝ) * (c0' : ℝ) + η * ((n : ℝ) * (c0' : ℝ)) := by
      ring
    rw [e7]
    -- need: n c0' < (2/3) η H + η n c0'.   Use  η H = H/(3n)  ⇒ (2/3) η H = 2H/(9n) ≥ ... 
    have hηH2 : η * (H : ℝ) = (H : ℝ) / (3 * (n : ℝ)) := by
      rw [hηdef]
      ring
    have hcmp : (n : ℝ) * (c0' : ℝ) < 2 / 3 * (η * (H : ℝ)) := by
      rw [hηH2]
      have hpos : (0 : ℝ) < 5 * (n : ℝ) := by linarith
      have e8 : 2 / 3 * ((H : ℝ) / (3 * (n : ℝ))) = (10 / 9) * ((H : ℝ) / (5 * (n : ℝ))) := by
        field_simp
        ring
      rw [e8]
      have h1' : (0 : ℝ) < 1 / (5 * (n : ℝ)) := div_pos one_pos hpos
      have hHn0 : 0 ≤ (H : ℝ) / (5 * (n : ℝ)) := div_nonneg hH0 hpos.le
      linarith
    linarith
  have hM0 : εq * (Fintype.card (sumB b N) : ℚ) * (H : ℚ)
      + (Fintype.card (sumB b N) : ℚ) * (Fintype.card (Fin n × (sumB b (N - 1))) : ℚ)
      + (Fintype.card (Fin n × (sumB b (N - 1))) : ℚ) + 1
      ≤ ((Mf Γc (Γc * (n * Ωc) + n * Ωc + 1) εq H : ℕ) : ℚ) := by
    have hc1 : Fintype.card (Fin n × (sumB b (N - 1))) = n * Ωc := by
      rw [hΩc, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have hc2 : Fintype.card (sumB b N) = Γc := by
      rw [hΓc, Fintype.card_coe]
    rw [hc1, hc2]
    have h := Mf_ge_rat Γc (Γc * (n * Ωc) + n * Ωc + 1) εq H
    push_cast at h ⊢
    linarith
  obtain ⟨q, hspan, hht, hsm⟩ := hpkg H (Tf d e εq H) (Mf Γc (Γc * (n * Ωc) + n * Ωc + 1) εq H)
    εq hεq0'.le hT0 hpq (Tf_ge_rat d e εq H)
    (fun Qp hdeg hQ hR =>
      hp311 n (fun i β => (algebraMap (𝓞 K) K) (cI i β)) hc Qp H hdeg hQ (Tf d e εq H) hR hcond)
    hM0 hHM
  rw [← hΩc] at hht
  rw [← hΩc, ← hΓc] at hsm
  refine ⟨_, q, hspan, fun m i => (hht m i).trans hHt, fun τ m => ?_⟩
  have h := hsm τ m
  have e9 : ∑ i, τ ((algebraMap (𝓞 K) K) (q m i)) * θ i
      = ∑ i, τ ((algebraMap (𝓞 K) K) (q m i)) * (∑ β, τ ((algebraMap (𝓞 K) K) (cI i β)) * Complex.exp (τ (b β))) :=
    Finset.sum_congr rfl (fun i _ => by rw [hθ τ i])
  rw [e9]
  exact h.trans hSm

end ExpAlpha
end

/- ClaudeLean.ThmA5b -/
section
-- Theorem A: μ(e^α) ≤ d · n(α), and the corollary μ(e^α) ≤ d (d+1).



open Polynomial Module NumberField

namespace ExpAlpha
open Classical
set_option linter.unusedSectionVars false

/-- `E_k(1)`: the `k`-th elementary symmetric function of `exp(α_j)` -/
noncomputable def Ek (p : ℚ[X]) (k : ℕ) : ℂ := ((p.aroots ℂ).map Complex.exp).esymm k

/-- relations among the coefficient vectors give the same relations among the `E_k(1)` -/
theorem Ek_eq_sum (p : ℚ[X]) (hp : Irreducible p) {n : ℕ} (idx : Fin n → ℕ) (lamk : Fin n → ℚ)
    (k : ℕ) (h : cvec p k = ∑ i, lamk i • cvec p (idx i)) :
    Ek p k = ∑ i, (lamk i : ℂ) * Ek p (idx i) := by
  have τ0 : p.SplittingField →+* ℂ := Classical.arbitrary _
  unfold Ek
  rw [← theta_eq p hp τ0 k]
  have hc : ∀ β : BK p, ((Multiset.count (β : p.SplittingField) (Mk p k) : ℕ) : ℂ)
      = ∑ i, (lamk i : ℂ) * ((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℂ) := by
    intro β
    have h1 := congrFun h β
    rw [Finset.sum_apply] at h1
    have h2 := congrArg (fun r : ℚ => (r : ℂ)) h1
    simp only [cvec, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast] at h2
    exact h2
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← theta_eq p hp τ0 (idx i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

/-- `L ∏_j (q e^{α_j} - p) = ∑_i y_i θ_i` -/
theorem W_eq (p0 : ℚ[X]) (hp : Irreducible p0) {n : ℕ} (idx : Fin n → Fin (p0.natDegree + 1))
    (lam : Fin (p0.natDegree + 1) → Fin n → ℚ)
    (hlam : ∀ k : Fin (p0.natDegree + 1), cvec p0 k = ∑ i, lam k i • cvec p0 (idx i))
    (L : ℕ) (z : Fin (p0.natDegree + 1) → Fin n → ℤ)
    (hz : ∀ k i, (z k i : ℚ) = (L : ℚ) * lam k i) (p : ℤ) (q : ℕ) :
    (L : ℂ) * ((p0.aroots ℂ).map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod
      = ∑ i, ((∑ k : Fin (p0.natDegree + 1),
          ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i : ℤ) : ℂ)
            * Ek p0 (idx i) := by
  have h1 : ((p0.aroots ℂ).map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod
      = (((p0.aroots ℂ).map Complex.exp).map (fun u => (q : ℂ) * u - (p : ℂ))).prod :=
    congrArg Multiset.prod
      (Multiset.map_map (fun u => (q : ℂ) * u - (p : ℂ)) Complex.exp (p0.aroots ℂ)).symm
  have hE : ∀ k : Fin (p0.natDegree + 1),
      ((p0.aroots ℂ).map Complex.exp).esymm (k : ℕ) = ∑ i, (lam k i : ℂ) * Ek p0 (idx i) :=
    fun k => Ek_eq_sum p0 hp (fun i => (idx i : ℕ)) (lam k) k (hlam k)
  have hzc : ∀ k i, ((z k i : ℤ) : ℂ) = (L : ℂ) * (lam k i : ℂ) := by
    intro k i
    have h := congrArg (fun r : ℚ => (r : ℂ)) (hz k i)
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
    exact h
  rw [h1, prod_linear_eq_sum_esymm, Multiset.card_map, card_aroots_complex, Finset.sum_range,
    Finset.mul_sum]
  simp only [hE, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hzc k i]
  ring

/-- the integer vector `y` is nonzero when `p ≠ q` -/
theorem y_ne_zero (p0 : ℚ[X]) {n : ℕ} (idx : Fin n → Fin (p0.natDegree + 1))
    (lam : Fin (p0.natDegree + 1) → Fin n → ℚ)
    (hlam : ∀ k : Fin (p0.natDegree + 1), cvec p0 k = ∑ i, lam k i • cvec p0 (idx i))
    (L : ℕ) (hL : 0 < L) (z : Fin (p0.natDegree + 1) → Fin n → ℤ)
    (hz : ∀ k i, (z k i : ℚ) = (L : ℚ) * lam k i) (p : ℤ) (q : ℕ) (hpq : p ≠ (q : ℤ)) :
    (fun i => ∑ k : Fin (p0.natDegree + 1),
      ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i) ≠ 0 := by
  intro hy
  have hyi : ∀ i, ∑ k : Fin (p0.natDegree + 1),
      ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) * lam k i = 0 := by
    intro i
    have h1 : (∑ k : Fin (p0.natDegree + 1),
        ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i) = 0 := congrFun hy i
    have h2 : ((∑ k : Fin (p0.natDegree + 1),
        ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i : ℤ) : ℚ) = 0 := by
      rw [h1, Int.cast_zero]
    push_cast at h2
    have h3 : (L : ℚ) * ∑ k : Fin (p0.natDegree + 1),
        ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) * lam k i = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro k _
      rw [hz k i]
      ring
    exact (mul_eq_zero.mp h3).resolve_left (Nat.cast_ne_zero.mpr hL.ne')
  have hvec : ∑ k : Fin (p0.natDegree + 1),
      ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) • cvec p0 k = 0 := by
    have h1 : ∀ k : Fin (p0.natDegree + 1),
        ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) • cvec p0 k
          = ∑ i, (((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) * lam k i)
              • cvec p0 (idx i) := by
      intro k
      conv_lhs => rw [hlam k]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_smul, hyi i, zero_smul]
  have h5 := congrArg (fun f : BK p0 → ℚ => ∑ β, f β) hvec
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.sum_const_zero] at h5
  rw [Finset.sum_comm] at h5
  have h6 : ∑ k : Fin (p0.natDegree + 1),
      ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ)))
        * ((p0.natDegree.choose (k : ℕ) : ℕ) : ℚ) = 0 := by
    refine Eq.trans ?_ h5
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, sum_cvec]
  have h7 : ((q : ℚ) + (-(p : ℚ))) ^ p0.natDegree = 0 := by
    rw [add_pow, Finset.sum_range]
    exact h6
  have h8 : (q : ℚ) + (-(p : ℚ)) = 0 := by
    first
    | exact pow_eq_zero_iff_of_pos.mp h7
    | exact eq_zero_of_pow_eq_zero h7
    | exact pow_eq_zero h7
  apply hpq
  have h9 : (p : ℚ) = (q : ℚ) := by linarith
  exact_mod_cast h9

section main
variable (α : ℝ)


/-- the measure of linear independence for an independent subfamily of the `E_k(1)` -/
theorem measure_Ek (hα : IsIntegral ℚ α) (ε1 : ℝ) (hε1 : 0 < ε1) :
    ∃ (n : ℕ) (idx : Fin n → Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1)) (lam : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1) → Fin n → ℚ),
      n = nA α ∧ 1 ≤ n ∧
      (∀ k : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1), cvec (minpoly ℚ α) k = ∑ i, lam k i • cvec (minpoly ℚ α) (idx i)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
        C * X ^ (-((n : ℝ) - 1 + ε1)) ≤ ‖∑ i, (x i : ℂ) * Ek (minpoly ℚ α) (idx i)‖ := by
  have hP : Irreducible (minpoly ℚ α) := minpoly.irreducible hα
  obtain ⟨n, idx, hli, hn, hlam⟩ :=
    exists_indep_subfamily (fun k : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1) => cvec (minpoly ℚ α) k)
  choose lam hlam using hlam
  have hlam' : ∀ k : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1), cvec (minpoly ℚ α) k = ∑ i, lam k i • cvec (minpoly ℚ α) (idx i) := hlam
  have hE0 : Ek (minpoly ℚ α) 0 = 1 := Multiset.esymm_zero _
  have hEsum := Ek_eq_sum (minpoly ℚ α) hP (fun i => (idx i : ℕ)) (lam 0) ((0 : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1)) : ℕ) (hlam' 0)
  have h00 : ((0 : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1)) : ℕ) = 0 := Fin.val_zero _
  rw [h00, hE0] at hEsum
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hEsum
  have hθ0 : ∃ i0, Ek (minpoly ℚ α) (idx i0) ≠ 0 := by
    by_contra h
    have h' : ∀ i, Ek (minpoly ℚ α) (idx i) = 0 := fun i => not_not.mp (fun hne => h ⟨i, hne⟩)
    rw [Finset.sum_eq_zero (fun i _ => by rw [h' i, mul_zero])] at hEsum
    exact one_ne_zero hEsum
  obtain ⟨i0, hi0⟩ := hθ0
  refine ⟨n, idx, lam, hn, hn1, hlam', ?_⟩
  by_cases hn2 : 2 ≤ n
  · obtain ⟨D, hD, hDint⟩ := exists_denominator (minpoly ℚ α)
    have hbIex : ∀ β : BK (minpoly ℚ α), ∃ y : 𝓞 (Polynomial.SplittingField (minpoly ℚ α)),
        algebraMap (𝓞 (Polynomial.SplittingField (minpoly ℚ α))) (Polynomial.SplittingField (minpoly ℚ α)) y = (D : (Polynomial.SplittingField (minpoly ℚ α))) * (β : (Polynomial.SplittingField (minpoly ℚ α))) := fun β =>
      (IsIntegralClosure.isIntegral_iff (A := 𝓞 (Polynomial.SplittingField (minpoly ℚ α)))).mp (hDint β β.2)
    choose bI hbI using hbIex
    exact measure_theorem (K := (Polynomial.SplittingField (minpoly ℚ α))) (𝔅 := BK (minpoly ℚ α)) hn2 bI D hD (fun β => (β : (Polynomial.SplittingField (minpoly ℚ α))))
      (fun β => (hbI β).symm) Subtype.val_injective
      (fun i β => ((Multiset.count (β : (Polynomial.SplittingField (minpoly ℚ α))) (Mk (minpoly ℚ α) (idx i)) : ℕ) : 𝓞 (Polynomial.SplittingField (minpoly ℚ α))))
      (fun v hv => indep_over_field (fun i => cvec (minpoly ℚ α) (idx i)) hli v (fun β => by
        refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hv β)
        show v i * (((Multiset.count (β : (Polynomial.SplittingField (minpoly ℚ α))) (Mk (minpoly ℚ α) (idx i)) : ℕ) : ℚ) : (Polynomial.SplittingField (minpoly ℚ α)))
          = v i * algebraMap (𝓞 (Polynomial.SplittingField (minpoly ℚ α))) (Polynomial.SplittingField (minpoly ℚ α)) (((Multiset.count (β : (Polynomial.SplittingField (minpoly ℚ α))) (Mk (minpoly ℚ α) (idx i)) : ℕ) : 𝓞 (Polynomial.SplittingField (minpoly ℚ α))))
        rw [Rat.cast_natCast, map_natCast]))
      (fun i => Ek (minpoly ℚ α) (idx i))
      (fun τ i => by
        show ∑ β : BK (minpoly ℚ α), τ (algebraMap (𝓞 (Polynomial.SplittingField (minpoly ℚ α))) (Polynomial.SplittingField (minpoly ℚ α))
            (((Multiset.count (β : (Polynomial.SplittingField (minpoly ℚ α))) (Mk (minpoly ℚ α) (idx i)) : ℕ) : 𝓞 (Polynomial.SplittingField (minpoly ℚ α))))) * Complex.exp (τ (β : (Polynomial.SplittingField (minpoly ℚ α))))
          = ((((minpoly ℚ α)).aroots ℂ).map Complex.exp).esymm (idx i)
        rw [← theta_eq (minpoly ℚ α) hP τ (idx i)]
        apply Finset.sum_congr rfl
        intro β _
        rw [map_natCast, map_natCast])
      i0 hi0 ε1 hε1
  · have hn1' : n = 1 := by omega
    subst hn1'
    have h0 : Ek (minpoly ℚ α) (idx 0) ≠ 0 := by
      have e : i0 = 0 := Fin.eq_zero i0
      rw [← e]
      exact hi0
    exact measure_one (fun i => Ek (minpoly ℚ α) (idx i)) h0 ε1 hε1

/-- bound for `∏_j (q e^{α_j} - p)` -/
theorem W_bound (hα : IsIntegral ℚ α) (p : ℤ) (q : ℕ) (X : ℝ) (hX0 : 0 ≤ X)
    (hpX : |(p : ℝ)| ≤ X) (hqX : (q : ℝ) ≤ X) :
    ‖((((minpoly ℚ α)).aroots ℂ).map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod‖
      ≤ |(q : ℝ) * Real.exp α - (p : ℝ)|
        * (X * (1 + ((((minpoly ℚ α)).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum)) ^ ((Polynomial.natDegree (minpoly ℚ α)) - 1) := by
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem (mem_aroots_complex α hα)
  have hcard : Multiset.card rest = (Polynomial.natDegree (minpoly ℚ α)) - 1 := by
    have h := card_aroots_complex (minpoly ℚ α)
    rw [hrest, Multiset.card_cons] at h
    omega
  have hsum0 : ∀ x ∈ (((minpoly ℚ α)).aroots ℂ).map (fun a => ‖Complex.exp a‖), 0 ≤ x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _
  obtain ⟨U1, hU1⟩ : ∃ U1 : ℝ,
      U1 = 1 + ((((minpoly ℚ α)).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum := ⟨_, rfl⟩
  rw [← hU1]
  have hU1pos : 0 ≤ U1 := by
    rw [hU1]
    have := Multiset.sum_nonneg hsum0
    linarith
  have hterm : ∀ a ∈ ((minpoly ℚ α)).aroots ℂ, ‖(q : ℂ) * Complex.exp a - (p : ℂ)‖ ≤ X * U1 := by
    intro a ha
    have h1 : ‖Complex.exp a‖ ≤ ((((minpoly ℚ α)).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum :=
      le_sum_of_mem _ hsum0 _ (Multiset.mem_map_of_mem _ ha)
    have h2 : ‖(q : ℂ) * Complex.exp a - (p : ℂ)‖ ≤ (q : ℝ) * ‖Complex.exp a‖ + |(p : ℝ)| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    have h3 : (q : ℝ) * ‖Complex.exp a‖ ≤ X * ‖Complex.exp a‖ :=
      mul_le_mul_of_nonneg_right hqX (norm_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h1 hX0
    rw [hU1]
    linarith
  rw [hrest, Multiset.map_cons, Multiset.prod_cons, norm_mul]
  have e1 : ‖(q : ℂ) * Complex.exp (α : ℂ) - (p : ℂ)‖ = |(q : ℝ) * Real.exp α - (p : ℝ)| := by
    have e : (q : ℂ) * Complex.exp (α : ℂ) - (p : ℂ)
        = (((q : ℝ) * Real.exp α - (p : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_natCast,
        Complex.ofReal_intCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
  rw [e1]
  have h4 : ‖(rest.map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod‖
      ≤ (X * U1) ^ (Multiset.card (rest.map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ)))) :=
    norm_multiset_prod_le _ (X * U1) (mul_nonneg hX0 hU1pos) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
      apply hterm a
      rw [hrest]
      exact Multiset.mem_cons_of_mem ha)
  rw [Multiset.card_map, hcard] at h4
  exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

set_option maxHeartbeats 400000 in
/-- **Theorem A.**  For real algebraic `α ≠ 0` of degree `d`:  `μ(e^α) ≤ d · n(α)`, i.e. for every
`ε > 0` there is `c > 0` with `c / q^(d n(α) + ε) ≤ |e^α - p/q|` for all integers `p`, `q ≥ 1`. -/
theorem theoremA (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * nA α : ℕ)) : ℝ) + ε) ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| := by
  have hP : Irreducible (minpoly ℚ α) := minpoly.irreducible hα
  have hd1 : 1 ≤ (Polynomial.natDegree (minpoly ℚ α)) := minpoly.natDegree_pos hα
  have hdr : (0 : ℝ) < ((Polynomial.natDegree (minpoly ℚ α)) : ℝ) := by exact_mod_cast hd1
  obtain ⟨n, idx, lam, hn, hn1, hlam, C, hC, hmeas⟩ :=
    measure_Ek α hα (ε / ((Polynomial.natDegree (minpoly ℚ α)) : ℝ)) (div_pos hε hdr)
  obtain ⟨L, hL, hzex⟩ := exists_common_den lam
  choose z hz using hzex
  obtain ⟨U1, hU1⟩ : ∃ U1 : ℝ,
      U1 = 1 + ((((minpoly ℚ α)).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum := ⟨_, rfl⟩
  have hU11 : 1 ≤ U1 := by
    rw [hU1]
    have h : 0 ≤ ((((minpoly ℚ α)).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum :=
      Multiset.sum_nonneg (by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
        exact norm_nonneg _)
    linarith
  obtain ⟨Cz, hCz⟩ : ∃ Cz : ℝ, Cz = 1 + ∑ k, ∑ i, |(z k i : ℝ)| := ⟨_, rfl⟩
  have hCzs : 0 ≤ ∑ k, ∑ i, |(z k i : ℝ)| :=
    Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hCz1 : 1 ≤ Cz := by
    rw [hCz]
    linarith
  have hexp : 0 < Real.exp α := Real.exp_pos α
  have hC31 : 1 ≤ Real.exp α + 1 := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  obtain ⟨c2, hc2, hfin⟩ := final_arith (Polynomial.natDegree (minpoly ℚ α)) n hd1 ε hε hn1 C Cz (L : ℝ) U1 (Real.exp α + 1)
    hC hCz1 hL1 hU11 hC31
  have hg0 : 0 < |Real.exp α - 1| := by
    apply abs_pos.mpr
    intro h
    exact hα0 ((Real.exp_eq_one_iff α).mp (by linarith))
  have hc0 : 0 < min (min c2 |Real.exp α - 1|) 1 := lt_min (lt_min hc2 hg0) one_pos
  refine ⟨min (min c2 |Real.exp α - 1|) 1, hc0, ?_⟩
  intro p q hq
  rw [← hn]
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hQne : (q : ℝ) ≠ 0 := hQ0.ne'
  have hexp0 : 0 ≤ ((((Polynomial.natDegree (minpoly ℚ α)) * n : ℕ)) : ℝ) + ε := add_nonneg (Nat.cast_nonneg _) hε.le
  have hQe1 : 1 ≤ (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * n : ℕ)) : ℝ) + ε) := Real.one_le_rpow hQ1 hexp0
  have hQe0 : 0 < (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * n : ℕ)) : ℝ) + ε) := by linarith
  have hcle : min (min c2 |Real.exp α - 1|) 1 / (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * n : ℕ)) : ℝ) + ε)
      ≤ min (min c2 |Real.exp α - 1|) 1 := div_le_self hc0.le hQe1
  by_cases hbig : 1 ≤ |Real.exp α - (p : ℝ) / (q : ℝ)|
  · exact hcle.trans ((min_le_right _ _).trans hbig)
  by_cases hpq : p = (q : ℤ)
  · have e : (p : ℝ) / (q : ℝ) = 1 := by
      rw [hpq]
      push_cast
      exact div_self hQne
    rw [e]
    exact hcle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsmall : |Real.exp α - (p : ℝ) / (q : ℝ)| < 1 := not_le.mp hbig
  have hpabs : |(p : ℝ)| ≤ (Real.exp α + 1) * (q : ℝ) := by
    have h1 : |(p : ℝ) / (q : ℝ)| ≤ Real.exp α + 1 := by
      have h3 := abs_sub (Real.exp α) (Real.exp α - (p : ℝ) / (q : ℝ))
      have e : Real.exp α - (Real.exp α - (p : ℝ) / (q : ℝ)) = (p : ℝ) / (q : ℝ) := by ring
      rw [e, abs_of_pos hexp] at h3
      linarith
    rw [abs_div, abs_of_pos hQ0] at h1
    have h4 := mul_le_mul_of_nonneg_right h1 hQ0.le
    have e4 : |(p : ℝ)| / (q : ℝ) * (q : ℝ) = |(p : ℝ)| := by
      field_simp
    rw [e4] at h4
    exact h4
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = max |(p : ℝ)| (q : ℝ) := ⟨_, rfl⟩
  have hpX : |(p : ℝ)| ≤ X := by
    rw [hXdef]
    exact le_max_left _ _
  have hqX : (q : ℝ) ≤ X := by
    rw [hXdef]
    exact le_max_right _ _
  have hX1 : 1 ≤ X := hQ1.trans hqX
  have hXQ : X ≤ (Real.exp α + 1) * (q : ℝ) := by
    rw [hXdef]
    exact max_le hpabs (le_mul_of_one_le_left hQ0.le hC31)
  have hy0 := y_ne_zero (minpoly ℚ α) idx lam hlam L hL z hz p q hpq
  have hsumle : ∀ i, ∑ k, |(z k i : ℝ)| ≤ Cz := by
    intro i
    have h : ∑ k, |(z k i : ℝ)| ≤ ∑ k, ∑ i, |(z k i : ℝ)| :=
      Finset.sum_le_sum (fun k _ => Finset.single_le_sum (f := fun i => |(z k i : ℝ)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    rw [hCz]
    linarith
  have hyb : ∀ i, |((∑ k : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1),
      ((q : ℤ) ^ (k : ℕ) * (-p) ^ ((Polynomial.natDegree (minpoly ℚ α)) - (k : ℕ))) * z k i : ℤ) : ℝ)| ≤ Cz * X ^ (Polynomial.natDegree (minpoly ℚ α)) := by
    intro i
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1))),
        |(q : ℝ) ^ (k : ℕ) * (-(p : ℝ)) ^ ((Polynomial.natDegree (minpoly ℚ α)) - (k : ℕ)) * (z k i : ℝ)|
          ≤ X ^ (Polynomial.natDegree (minpoly ℚ α)) * |(z k i : ℝ)| := by
      intro k _
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg hQ0.le]
      have h1 : (q : ℝ) ^ (k : ℕ) ≤ X ^ (k : ℕ) := pow_le_pow_left₀ hQ0.le hqX _
      have h2 : |(p : ℝ)| ^ ((Polynomial.natDegree (minpoly ℚ α)) - (k : ℕ)) ≤ X ^ ((Polynomial.natDegree (minpoly ℚ α)) - (k : ℕ)) :=
        pow_le_pow_left₀ (abs_nonneg _) hpX _
      have h3 : X ^ (k : ℕ) * X ^ ((Polynomial.natDegree (minpoly ℚ α)) - (k : ℕ)) = X ^ (Polynomial.natDegree (minpoly ℚ α)) := by
        rw [← pow_add]
        congr 1
        have := k.isLt
        omega
      rw [← h3]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by linarith) _))
        (abs_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsumle i) (pow_nonneg (by linarith) _)).trans
      (le_of_eq (mul_comm _ _))
  have hm := hmeas _ hy0 (Cz * X ^ (Polynomial.natDegree (minpoly ℚ α)))
    (one_le_mul_of_one_le_of_one_le hCz1 (one_le_pow₀ hX1)) hyb
  rw [← W_eq (minpoly ℚ α) hP idx lam hlam L z hz p q, norm_mul, Complex.norm_natCast] at hm
  have hWb := W_bound α hα p q X (by linarith) hpX hqX
  rw [← hU1] at hWb
  have hG0 : 0 ≤ |(q : ℝ) * Real.exp α - (p : ℝ)| := abs_nonneg _
  have hfinal := hfin (q : ℝ) X |(q : ℝ) * Real.exp α - (p : ℝ)| hQ1 hX1 hXQ hG0
    (hm.trans (mul_le_mul_of_nonneg_left hWb (by linarith)))
  have e6 : Real.exp α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * Real.exp α - (p : ℝ)) / (q : ℝ) := by
    field_simp
  have e5 : |(q : ℝ) * Real.exp α - (p : ℝ)| / (q : ℝ) = |Real.exp α - (p : ℝ) / (q : ℝ)| := by
    rw [e6, abs_div, abs_of_pos hQ0]
  rw [e5] at hfinal
  exact (div_le_div₀ hc2.le ((min_le_left _ _).trans (min_le_left _ _)) hQe0 le_rfl).trans hfinal

theorem nA_le : nA α ≤ (Polynomial.natDegree (minpoly ℚ α)) + 1 := by
  have h := finrank_range_le_card (R := ℚ) (fun k : Fin ((Polynomial.natDegree (minpoly ℚ α)) + 1) => cvec (minpoly ℚ α) k)
  rw [Fintype.card_fin] at h
  first
  | exact h
  | (unfold nA; exact h)
  | (unfold nA; rw [← Set.finrank]; exact h)

/-- **Corollary (the 1984 bound).**  `μ(e^α) ≤ d (d+1)`. -/
theorem theoremA_cor (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * ((Polynomial.natDegree (minpoly ℚ α)) + 1) : ℕ)) : ℝ) + ε) ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨c, hc, h⟩ := theoremA α hα hα0 ε hε
  refine ⟨c, hc, ?_⟩
  intro p q hq
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hle : ((((Polynomial.natDegree (minpoly ℚ α)) * nA α : ℕ)) : ℝ) + ε ≤ ((((Polynomial.natDegree (minpoly ℚ α)) * ((Polynomial.natDegree (minpoly ℚ α)) + 1) : ℕ)) : ℝ) + ε := by
    have h1 : (Polynomial.natDegree (minpoly ℚ α)) * nA α ≤ (Polynomial.natDegree (minpoly ℚ α)) * ((Polynomial.natDegree (minpoly ℚ α)) + 1) := Nat.mul_le_mul_left _ (nA_le α)
    have h2 : ((((Polynomial.natDegree (minpoly ℚ α)) * nA α : ℕ)) : ℝ) ≤ ((((Polynomial.natDegree (minpoly ℚ α)) * ((Polynomial.natDegree (minpoly ℚ α)) + 1) : ℕ)) : ℝ) := by exact_mod_cast h1
    linarith
  have hpow : (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * nA α : ℕ)) : ℝ) + ε)
      ≤ (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * ((Polynomial.natDegree (minpoly ℚ α)) + 1) : ℕ)) : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 hle
  have hpos : 0 < (q : ℝ) ^ (((((Polynomial.natDegree (minpoly ℚ α)) * nA α : ℕ)) : ℝ) + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact (div_le_div₀ hc.le le_rfl hpos hpow).trans (h p q hq)

end main


end ExpAlpha
end

namespace CrowdSharpMeasureBridge

theorem removeConstant {x b : ℝ}
    (happrox : ∀ e : ℝ, 0 < e → ∃ c : ℝ, 0 < c ∧
       ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q:ℝ)^(b+e) ≤ |x-(p:ℝ)/(q:ℝ)|) :
    ∀ e : ℝ, 0 < e → ∃ Q0 : ℕ, ∀ (p : ℤ) (q : ℕ),
       Q0 ≤ q → 1/(q:ℝ)^(b+e) ≤ |x-(p:ℝ)/(q:ℝ)| := by
  intro e he
  have he2 : 0 < e/2 := by positivity
  obtain ⟨c,hc,hbound⟩ := happrox (e/2) he2
  let z : ℝ := (c⁻¹ : ℝ)^( (e/2)⁻¹ )
  refine ⟨⌈z⌉₊+1, fun p q hq => ?_⟩
  have hqpos : 0 < q := by omega
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hqpos
  have hzq : z ≤ (q:ℝ) := (Nat.le_ceil z).trans (by
    exact_mod_cast (show ⌈z⌉₊ ≤ q by omega))
  have hpow := Real.rpow_le_rpow (by dsimp [z]; positivity : 0 ≤ z) hzq he2.le
  have hzPow : z^(e/2) = c⁻¹ := by
    dsimp only [z]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ he2.ne', Real.rpow_one]
  rw [hzPow] at hpow
  refine le_trans ?_ (hbound p q hqpos)
  rw [show b+e = (b+e/2)+e/2 by ring, Real.rpow_add hqR,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left hpow hc.le
  rw [mul_inv_cancel₀ hc.ne'] at h
  calc
    1 * (q:ℝ)^(b+e/2) ≤ (c*(q:ℝ)^(e/2)) * (q:ℝ)^(b+e/2) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = c*((q:ℝ)^(b+e/2)*(q:ℝ)^(e/2)) := by ring

theorem negRpowBound {x b : ℝ}
    (happrox : ∀ e : ℝ, 0 < e → ∃ Q0 : ℕ, ∀ (p : ℤ) (q : ℕ),
       Q0 ≤ q → 0 < q → (q:ℝ)^(-b-e) < |x-(p:ℝ)/(q:ℝ)|) :
    ∀ e : ℝ, 0 < e → ∃ Q0 : ℕ, ∀ (p : ℤ) (q : ℕ),
       Q0 ≤ q → 1/(q:ℝ)^(b+e) ≤ |x-(p:ℝ)/(q:ℝ)| := by
  intro e he
  obtain ⟨Q0,h⟩ := happrox e he
  refine ⟨Q0+1, fun p q hq => ?_⟩
  have hpos : 0 < q := by omega
  have hb := (h p q (by omega) hpos).le
  rwa [show -b-e = -(b+e) by ring, Real.rpow_neg (by positivity), ← one_div] at hb

end CrowdSharpMeasureBridge

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ir/b53-irrationality-measure-e/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Irrationality Measure Upper Bound `μ(e) ≤ C`:
    for every `ε > 0`, there exists `Q0` such that `1 / q^(C + ε) ≤ |(Real.exp 1) - p / q|` for all `q ≥ Q0`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ Q0 : ℕ, ∀ (p : ℤ) (q : ℕ),
    Q0 ≤ q → 1 / ((q : ℝ) ^ (C + ε)) ≤ |(Real.exp 1) - (p : ℝ) / (q : ℝ)|

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, CrowdSharpMeasureBridge.removeConstant ?_⟩
  intro e he
  have hm : minpoly ℚ (1:ℝ) = Polynomial.X - Polynomial.C 1 := by
    simpa only [map_one] using
      (minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℝ) (1:ℚ) (algebraMap ℚ ℝ).injective)
  simpa only [hm, Polynomial.natDegree_X_sub_C, Nat.reduceAdd, one_mul, Nat.cast_ofNat] using
    ExpAlpha.theoremA_cor 1 isIntegral_one (by norm_num) e he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
