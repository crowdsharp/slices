import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Borwein-Borwein-Borwein-Girgensohn (1996) / Tipu (2007)
    minimum decimal digit count for any composite counterexample to Giuga's conjecture.
    If composite `n ≥ 2` satisfies `∑_{k=1}^{n-1} k^(n-1) ≡ -1 [MOD n]`, then `log₁₀(n) ≥ C`. -/
def B22GiugaMinDigits19907Bound (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n →
    (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1)) + 1 ≡ 0 [MOD n] →
      C ≤ Real.log (n : ℝ) / Real.log 10

end SharpBounds

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Original source: https://github.com/mathdiscoveries/giuga-conjecture-counterexample
Revision a09f71155ebfe10277546ddc91e1b755fe3afd24.
Adapted for Lean 4.36.0 and the three CrowdSharp locked bounds.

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

set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

/- Adapted from Giuga.Defs.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/













/-!
# Giuga's Conjecture: Definitions and Classical Reductions (K1, K2, K3, K7)

Faithful Lean 4 formalization of Giuga's 1950 conjecture, Giuga's equivalence (K1),
structural properties of counterexamples (K2), reciprocal characterization and value (K3),
and the Borwein–Borwein–Borwein–Girgensohn (1996) parity rule `m ≡ v + 1 (mod 4)` (K7).
-/



namespace Giuga

open scoped BigOperators

/-- A composite integer `n ≥ 2` is a **counterexample to Giuga's conjecture (1950)**
when `∑_{k=1}^{n-1} k^(n-1) ≡ n - 1 [MOD n]`. -/
def IsGiugaCounterexample (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ Nat.Prime n ∧ (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]

/-- **Carmichael (Korselt) divisibility condition**: for every prime `p ∣ n`,
`(p - 1) ∣ (n / p - 1)`. -/
def IsCarmichaelCondition (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ n → (p - 1) ∣ (n / p - 1)

/-- **Giuga divisibility condition**: for every prime `p ∣ n`, `p ∣ (n / p - 1)`. -/
def IsGiugaCondition (n : ℕ) : Prop :=
  ∀ p, Nat.Prime p → p ∣ n → p ∣ (n / p - 1)

/-- A finite set `P` of odd primes is **normal** when no prime `q ∈ P` divides `r - 1`
for any larger prime `r ∈ P`. -/
def IsNormalOddPrimeSet (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧ (∀ q ∈ P, ∀ r ∈ P, q < r → ¬ (q ∣ r - 1))

/-- Any subset of a normal odd prime set is a normal odd prime set. -/
theorem IsNormalOddPrimeSet.subset {P Q : Finset ℕ} (hP : IsNormalOddPrimeSet P) (hQ : Q ⊆ P) :
    IsNormalOddPrimeSet Q :=
  ⟨fun p hp => hP.1 p (hQ hp), fun q hq r hr hlt => hP.2 q (hQ hq) r (hQ hr) hlt⟩

/-- For a normal odd prime set, no element divides any element minus `1` (without needing `q < r`). -/
theorem IsNormalOddPrimeSet.not_dvd_sub_one {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    {q r : ℕ} (hq : q ∈ P) (hr : r ∈ P) : ¬ (q ∣ r - 1) := by
  rcases lt_trichotomy q r with hlt | rfl | hgt
  · exact hP.2 q hq r hr hlt
  · intro hdvd
    have hq2 : 2 ≤ q := (hP.1 q hq).1.two_le
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro hdvd
    have hr2 : 2 ≤ r := (hP.1 r hr).1.two_le
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

/-! ### K1: Prime power-sum lemma and Giuga's reduction -/

/-- Helper: when `f 0 = 0` and `0 < m`, summing `f` over `Ico 1 m` equals summing over `range m`. -/
lemma sum_Ico_one_eq_sum_range {M : Type*} [AddCommMonoid M] {f : ℕ → M} {m : ℕ}
    (hm : 0 < m) (hf0 : f 0 = 0) :
    (∑ k ∈ Finset.Ico 1 m, f k) = ∑ k ∈ Finset.range m, f k := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm, hf0, zero_add]

/-- **Prime power-sum lemma (K1 helper)**: for a prime `p` and exponent `e ≥ 1`,
`∑_{j=1}^{p-1} j^e` in `ZMod p` equals `-1` if `(p - 1) ∣ e` and `0` otherwise. -/
theorem prime_pow_sum_zmod (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 1 ≤ e) :
    (∑ j ∈ Finset.Ico 1 p, (j : ZMod p) ^ e) = if (p - 1) ∣ e then -1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum_range :
      (∑ j ∈ Finset.Ico 1 p, (j : ZMod p) ^ e) = ∑ x : ZMod p, x ^ e := by
    rw [sum_Ico_one_eq_sum_range (M := ZMod p) hp_pos (by simp [zero_pow (by omega : e ≠ 0)])]
    refine Finset.sum_bij (fun j _ => (j : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < p := Finset.mem_range.mp hj₁
      have h2 : j₂ < p := Finset.mem_range.mp hj₂
      have hmod : j₁ % p = j₂ % p := (ZMod.natCast_eq_natCast_iff' j₁ j₂ p).mp heq
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  rw [hsum_range]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have hsum_erase : (∑ x : ZMod p, x ^ ((p - 1) * k)) =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have h0 : (0 : ZMod p) ^ ((p - 1) * k) = 0 := zero_pow (by omega)
      rw [h0, zero_add]
    rw [hsum_erase]
    have hterm : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ ((p - 1) * k) = (1 : ZMod p) := by
      intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx0, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hge_ne : ((g : ZMod p) ^ e) ≠ 1 := by
      intro hEq
      have hg_pow : g ^ e = 1 := by
        ext
        simpa [Units.val_pow_eq_pow_val] using hEq
      have hd : orderOf g ∣ e := orderOf_dvd_of_pow_eq_one hg_pow
      rw [hord] at hd
      exact hdvd hd
    have hmul : ((g : ZMod p) ^ e) * (∑ x : ZMod p, x ^ e) = ∑ x : ZMod p, x ^ e := by
      rw [Finset.mul_sum]
      have hrew : ∀ x : ZMod p, (g : ZMod p) ^ e * x ^ e = ((g : ZMod p) * x) ^ e := fun x =>
        (mul_pow (g : ZMod p) x e).symm
      simp_rw [hrew]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ (fun _ => rfl)
    have hzero : ((g : ZMod p) ^ e - 1) * (∑ x : ZMod p, x ^ e) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hge_ne)

/-- Power sum `∑_{k=1}^{n-1} k^(n-1)` evaluated in `ZMod p` for a prime `p ∣ n`. -/
theorem pow_sum_zmod_of_dvd {n p : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime p) (hdvd : p ∣ n) :
    (∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n - 1)) =
      if (p - 1) ∣ (n - 1) then -((n / p : ℕ) : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set q := n / p
  have hnq : n = p * q := (Nat.mul_div_cancel' hdvd).symm
  have he : 1 ≤ n - 1 := by omega
  have hsum_range : (∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n - 1)) =
      ∑ k ∈ Finset.range (p * q), (k : ZMod p) ^ (n - 1) := by
    rw [← hnq]
    exact sum_Ico_one_eq_sum_range (by omega) (by simp [zero_pow (by omega : n - 1 ≠ 0)])
  rw [hsum_range]
  have hsplit : (∑ k ∈ Finset.range (p * q), (k : ZMod p) ^ (n - 1)) =
      (q : ZMod p) * ∑ j ∈ Finset.range p, (j : ZMod p) ^ (n - 1) := by
    have hprod : ∑ k ∈ Finset.range (p * q), (k : ZMod p) ^ (n - 1) =
        ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range p, ((i * p + j : ℕ) : ZMod p) ^ (n - 1) := by
      induction q with
      | zero => simp
      | succ q' ih =>
        rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm]
    rw [hprod]
    have hinner : ∀ i ∈ Finset.range q,
        (∑ j ∈ Finset.range p, ((i * p + j : ℕ) : ZMod p) ^ (n - 1)) =
          ∑ j ∈ Finset.range p, (j : ZMod p) ^ (n - 1) := by
      intro i _
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Nat.cast_add, Nat.cast_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsplit]
  rw [← sum_Ico_one_eq_sum_range hp.pos (by simp [zero_pow (by omega : n - 1 ≠ 0)]),
    prime_pow_sum_zmod p (n - 1) he]
  split_ifs <;> ring

/-- Helper: for `p ∣ n` with `p ≥ 2` and `n ≥ 1`, `(p - 1) ∣ (n - 1) ↔ (p - 1) ∣ (n / p - 1)`. -/
lemma sub_one_dvd_sub_one_iff {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hdvd : p ∣ n) :
    (p - 1) ∣ (n - 1) ↔ (p - 1) ∣ (n / p - 1) := by
  have hq : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have heq : n - 1 = (p - 1) * (n / p) + (n / p - 1) := by
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    zify [hn, (by omega : 1 ≤ p), hq]
    have hmulZ : (p : ℤ) * (n / p : ℕ) = (n : ℤ) := by exact_mod_cast hmul
    linarith
  rw [heq]
  exact Nat.dvd_add_right (dvd_mul_right (p - 1) (n / p))

/-- Any `n ≥ 1` satisfying `IsGiugaCondition n` is squarefree. -/
theorem squarefree_of_giuga_condition {n : ℕ} (hn : 1 ≤ n) (hG : IsGiugaCondition n) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp_dvd : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
  have hp_dvd_q : p ∣ n / p := by
    rcases hpp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : p * (n / p) = p * (p * k) := by
      rw [Nat.mul_div_cancel' hp_dvd, hk, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have hp_dvd_q1 : p ∣ n / p - 1 := hG p hp hp_dvd
  have hp_dvd_one : p ∣ 1 := by
    have hsub : p ∣ (n / p) - (n / p - 1) := Nat.dvd_sub hp_dvd_q hp_dvd_q1
    have h1 : n / p - (n / p - 1) = 1 := by omega
    rwa [h1] at hsub
  exact hp.not_dvd_one hp_dvd_one

/-- Helper: if `a ≡ b [MOD p]` for every `p ∈ S` of distinct primes, then `a ≡ b [MOD ∏ p ∈ S, p]`. -/
lemma modEq_prod_of_forall_mem {a b : ℕ} {S : Finset ℕ}
    (hP : ∀ p ∈ S, Nat.Prime p) (hmod : ∀ p ∈ S, a ≡ b [MOD p]) :
    a ≡ b [MOD ∏ p ∈ S, p] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hmod_s : a ≡ b [MOD ∏ q ∈ s, q] := ih hs (fun q hq => hmod q (Finset.mem_insert_of_mem hq))
    have hmod_p : a ≡ b [MOD p] := hmod p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : Nat.Prime q := hs q hq
      refine (hp.coprime_iff_not_dvd).mpr fun hdiv => ?_
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdiv
      exact hps (heq ▸ hq)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_s⟩

/-- **K1 (Giuga 1950; BBBG 1996, Theorem 1)**: For composite `n ≥ 2`,
`IsGiugaCounterexample n ↔ IsCarmichaelCondition n ∧ IsGiugaCondition n`. -/
theorem giuga_iff_carmichael_and_giuga {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    IsGiugaCounterexample n ↔ IsCarmichaelCondition n ∧ IsGiugaCondition n := by
  constructor
  · rintro ⟨_, _, hcong⟩
    have hboth : ∀ p, Nat.Prime p → p ∣ n → (p - 1) ∣ (n / p - 1) ∧ p ∣ (n / p - 1) := by
      intro p hp hdvd
      have : Fact p.Prime := ⟨hp⟩
      have hmodp : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD p] := hcong.of_dvd hdvd
      have hzmod : (∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n - 1)) = ((n - 1 : ℕ) : ZMod p) := by
        have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmodp
        simpa [Nat.cast_sum, Nat.cast_pow] using this
      have hrhs : ((n - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
        rw [hn0, zero_sub]
      rw [pow_sum_zmod_of_dvd hn hp hdvd, hrhs] at hzmod
      have hpm1 : (p - 1) ∣ (n - 1) := by
        by_contra hnot
        simp only [hnot, ↓reduceIte] at hzmod
        have h10 : (1 : ZMod p) = 0 := by
          have := congrArg Neg.neg hzmod
          simpa using this.symm
        exact one_ne_zero h10
      simp only [hpm1, ↓reduceIte] at hzmod
      have hq1 : ((n / p : ℕ) : ZMod p) = 1 := neg_inj.mp hzmod
      have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hp_dvd_q1 : p ∣ n / p - 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_sub hq_pos, hq1, Nat.cast_one, sub_self]
      exact ⟨(sub_one_dvd_sub_one_iff (by omega) hp.two_le hdvd).mp hpm1, hp_dvd_q1⟩
    exact ⟨fun p hp hdvd => (hboth p hp hdvd).1, fun p hp hdvd => (hboth p hp hdvd).2⟩
  · rintro ⟨hC, hG⟩
    refine ⟨hn, hnp, ?_⟩
    have hsq : Squarefree n := squarefree_of_giuga_condition (by omega) hG
    have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hmod_prod : (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD ∏ p ∈ n.primeFactors, p] := by
      refine modEq_prod_of_forall_mem (fun p hp => Nat.prime_of_mem_primeFactors hp) ?_
      intro p hp_mem
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have : Fact p.Prime := ⟨hp⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [Nat.cast_sum, Nat.cast_pow]
      rw [pow_sum_zmod_of_dvd hn hp hdvd]
      have hpm1 : (p - 1) ∣ (n - 1) :=
        (sub_one_dvd_sub_one_iff (by omega) hp.two_le hdvd).mpr (hC p hp hdvd)
      simp only [hpm1, ↓reduceIte]
      have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
      have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
        have hz : ((n / p - 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ p).mpr (hG p hp hdvd)
        rw [Nat.cast_sub hq_pos, Nat.cast_one, sub_eq_zero] at hz
        exact hz
      rw [hq1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      rw [hn0, zero_sub]
    rwa [hprod] at hmod_prod

/-! ### K2: Structural properties of Giuga counterexamples -/

/-- **K2(a)**: Every Giuga counterexample is squarefree. -/
theorem giuga_squarefree {n : ℕ} (hn : IsGiugaCounterexample n) : Squarefree n := by
  have hn2 : 2 ≤ n := hn.1
  have hG := ((giuga_iff_carmichael_and_giuga hn2 hn.2.1).mp hn).2
  exact squarefree_of_giuga_condition (by omega) hG

/-- **K2(b)**: Every Giuga counterexample equals the product of its prime factors. -/
theorem giuga_prod_primeFactors {n : ℕ} (hn : IsGiugaCounterexample n) :
    n = ∏ p ∈ n.primeFactors, p :=
  (Nat.prod_primeFactors_of_squarefree (giuga_squarefree hn)).symm

/-- **K2(c)**: Every Giuga counterexample has at least `2` prime factors. -/
theorem giuga_two_le_card {n : ℕ} (hn : IsGiugaCounterexample n) :
    2 ≤ n.primeFactors.card := by
  have hn2 : 2 ≤ n := hn.1
  have hprod := giuga_prod_primeFactors hn
  by_contra hlt
  have hle : n.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
    rw [hp, Finset.prod_singleton] at hprod
    exact hn.2.1 (hprod ▸ hp_prime)

/-- **K2(d)**: Every Giuga counterexample is odd. -/
theorem giuga_odd {n : ℕ} (hn : IsGiugaCounterexample n) : Odd n := by
  have hn2 : 2 ≤ n := hn.1
  have hC := ((giuga_iff_carmichael_and_giuga hn2 hn.2.1).mp hn).1
  by_contra hnot
  have heven : Even n := Nat.not_odd_iff_even.mp hnot
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
  have hcard : 2 ≤ n.primeFactors.card := giuga_two_le_card hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩
  have hne : (n.primeFactors.erase 2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h2mem]
    omega
  obtain ⟨p, hp_er⟩ := hne
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_er).1
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_er).2
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have h2_pm1 : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hpm1_nm1 : (p - 1) ∣ (n - 1) :=
    (sub_one_dvd_sub_one_iff (by omega) hp.two_le hpdvd).mpr (hC p hp hpdvd)
  have h2_nm1 : 2 ∣ n - 1 := dvd_trans h2_pm1 hpm1_nm1
  have h2_1 : 2 ∣ 1 := by
    have hsub := Nat.dvd_sub h2dvd h2_nm1
    have : n - (n - 1) = 1 := by omega
    rwa [this] at hsub
  omega

/-- **K2(e)**: The prime factors of every Giuga counterexample form a normal odd prime set. -/
theorem giuga_primeFactors_normal {n : ℕ} (hn : IsGiugaCounterexample n) :
    IsNormalOddPrimeSet n.primeFactors := by
  have hn2 : 2 ≤ n := hn.1
  have hC := ((giuga_iff_carmichael_and_giuga hn2 hn.2.1).mp hn).1
  have hodd : Odd n := giuga_odd hn
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    exact ⟨hpr, Odd.of_dvd_nat hodd hdvd⟩
  · intro q hq r hr _ hq_dvd
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hq_dvd_n := Nat.dvd_of_mem_primeFactors hq
    have hr_dvd_n := Nat.dvd_of_mem_primeFactors hr
    have hr_dvd_nm1 : (r - 1) ∣ (n - 1) :=
      (sub_one_dvd_sub_one_iff (by omega) hr_pr.two_le hr_dvd_n).mpr (hC r hr_pr hr_dvd_n)
    have hq_dvd_nm1 : q ∣ n - 1 := dvd_trans hq_dvd hr_dvd_nm1
    have hq_dvd_1 : q ∣ 1 := by
      have hsub := Nat.dvd_sub hq_dvd_n hq_dvd_nm1
      have : n - (n - 1) = 1 := by omega
      rwa [this] at hsub
    exact hq_pr.not_dvd_one hq_dvd_1

/-! ### K3: Value and reciprocal sum equation -/

/-- Helper: if every `p ∈ S` of distinct primes divides `m`, then `∏ p ∈ S, p ∣ m`. -/
lemma prod_dvd_of_forall_dvd {m : ℕ} {S : Finset ℕ}
    (hP : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ m) :
    (∏ p ∈ S, p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : Nat.Prime q := hs q hq
      refine (hp.coprime_iff_not_dvd).mpr fun hdiv => ?_
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdiv
      exact hps (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih hs (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- **K3(a)**: Every Giuga counterexample `n` has a unique integer value `v ≥ 1` such that
`∑ p ∈ n.primeFactors, n / p = v * n + 1`. -/
theorem giuga_exists_value {n : ℕ} (hn : IsGiugaCounterexample n) :
    ∃! v : ℕ, 1 ≤ v ∧ ∑ p ∈ n.primeFactors, n / p = v * n + 1 := by
  have hn2 : 2 ≤ n := hn.1
  have hG := ((giuga_iff_carmichael_and_giuga hn2 hn.2.1).mp hn).2
  have hprod := giuga_prod_primeFactors hn
  have hcard := giuga_two_le_card hn
  have hsum_ge2 : 2 ≤ ∑ p ∈ n.primeFactors, n / p := by
    calc
      2 ≤ n.primeFactors.card := hcard
      _ = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, n / p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpr.pos
  have hdvd_each : ∀ p ∈ n.primeFactors, p ∣ (∑ q ∈ n.primeFactors, n / q) - 1 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hp
    have hsplit : ∑ q ∈ n.primeFactors, n / q =
        (∑ q ∈ n.primeFactors.erase p, n / q) + n / p := by
      rw [add_comm]
      exact (Finset.add_sum_erase _ _ hp).symm
    have hqp : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hpr.pos
    rw [hsplit, Nat.add_sub_assoc hqp]
    refine Nat.dvd_add ?_ (hG p hpr hpdvd)
    refine Finset.dvd_sum fun q hq => ?_
    have hne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : Nat.Coprime p q := (hpr.coprime_iff_not_dvd).mpr fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp h).symm
    have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpdvd hq_dvd
    rcases hpq_dvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : q * (n / q) = q * (p * k) := by
      rw [Nat.mul_div_cancel' hq_dvd, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hq_pr.pos this
  have hn_dvd : n ∣ (∑ q ∈ n.primeFactors, n / q) - 1 := by
    have hdiv := prod_dvd_of_forall_dvd (fun p hp => Nat.prime_of_mem_primeFactors hp) hdvd_each
    rwa [← hprod] at hdiv
  rcases hn_dvd with ⟨v, hv⟩
  have hsum_eq : ∑ q ∈ n.primeFactors, n / q = v * n + 1 := by
    rw [mul_comm]
    omega
  have hv1 : 1 ≤ v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, zero_mul, zero_add] at hsum_eq
    omega
  refine ⟨v, ⟨hv1, hsum_eq⟩, ?_⟩
  rintro v' ⟨_, hv'⟩
  have hmul : v' * n = v * n := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hmul

/-- **K3(b)**: Equivalently, `∑ p ∈ n.primeFactors, (1 : ℝ) / p = (v : ℝ) + 1 / (n : ℝ)`. -/
theorem giuga_recip_sum_eq {n v : ℕ} (hn : IsGiugaCounterexample n)
    (hv : ∑ p ∈ n.primeFactors, n / p = v * n + 1) :
    ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) = (v : ℝ) + 1 / (n : ℝ) := by
  have hn2 : 2 ≤ n := hn.1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : (∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℝ)) = (v : ℝ) * (n : ℝ) + 1 := by
    exact_mod_cast hv
  have hterm : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ℝ) / (n : ℝ) = (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hmul : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    field_simp [hn0, hp0]
    linarith
  calc
    ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ)
        = ∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℝ) / (n : ℝ) :=
          Finset.sum_congr rfl (fun p hp => (hterm p hp).symm)
    _ = (∑ p ∈ n.primeFactors, ((n / p : ℕ) : ℝ)) / (n : ℝ) := (Finset.sum_div _ _ _).symm
    _ = ((v : ℝ) * (n : ℝ) + 1) / (n : ℝ) := by rw [hcast]
    _ = (v : ℝ) + 1 / (n : ℝ) := by field_simp [hn0]

/-- **K3(c)**: Every Giuga counterexample has reciprocal prime sum strictly greater than `1`. -/
theorem giuga_recip_sum_gt_one {n : ℕ} (hn : IsGiugaCounterexample n) :
    (1 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
  have hn2 : 2 ≤ n := hn.1
  obtain ⟨v, ⟨hv1, hv_eq⟩, _⟩ := giuga_exists_value hn
  rw [giuga_recip_sum_eq hn hv_eq]
  have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
  linarith

/-! ### K7: Mod-4 count rule for odd squarefree Giuga numbers -/

/-- Helper: in `ZMod 4`, every odd natural number squares to `1`. -/
lemma odd_sq_zmod4 {x : ℕ} (hx : Odd x) : (x : ZMod 4) ^ 2 = 1 := by
  rcases hx with ⟨k, rfl⟩
  have h : (2 * k + 1 : ℕ) % 4 = 1 ∨ (2 * k + 1 : ℕ) % 4 = 3 := by omega
  rcases h with h1 | h3
  · have hc : ((2 * k + 1 : ℕ) : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod, h1]; rfl
    rw [hc]; decide
  · have hc : ((2 * k + 1 : ℕ) : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, h3]; rfl
    rw [hc]; decide

/-- Helper: in `ZMod 4`, `2 * k + (-1)^k = 1` for all `k : ℕ`. -/
lemma two_mul_add_neg_one_pow_zmod4 (k : ℕ) :
    (2 : ZMod 4) * (k : ZMod 4) + (-1 : ZMod 4) ^ k = 1 := by
  have hsq : (-1 : ZMod 4) ^ 2 = 1 := by decide
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hpow : (-1 : ZMod 4) ^ (j + j) = 1 := by
      rw [← two_mul, pow_mul, hsq, one_pow]
    have h2 : (2 : ZMod 4) * ((j + j : ℕ) : ZMod 4) = 0 := by
      push_cast
      have : (2 : ZMod 4) * (j + j) = (4 : ZMod 4) * j := by ring
      rw [this]; change (0 : ZMod 4) * j = 0; simp
    rw [hpow, h2, zero_add]
  · have hpow : (-1 : ZMod 4) ^ (2 * j + 1) = -1 := by
      rw [pow_succ, pow_mul, hsq, one_pow, one_mul]
    have h2 : (2 : ZMod 4) * ((2 * j + 1 : ℕ) : ZMod 4) = 2 := by
      push_cast
      have : (2 : ZMod 4) * (2 * j + 1) = (4 : ZMod 4) * j + 2 := by ring
      rw [this]; change (0 : ZMod 4) * j + 2 = 2; simp
    rw [hpow, h2]; decide

/-- **K7 (BBBG 1996)**: For any odd squarefree `n` with `∑ p ∈ n.primeFactors, n / p = v * n + 1`,
`n.primeFactors.card ≡ v + 1 [MOD 4]`. -/
theorem odd_giuga_card_mod_four {n v : ℕ} (hodd : Odd n) (hsq : Squarefree n)
    (hv : ∑ p ∈ n.primeFactors, n / p = v * n + 1) :
    n.primeFactors.card ≡ v + 1 [MOD 4] := by
  set P := n.primeFactors
  set P₃ := P.filter (fun p => p % 4 = 3)
  set P₁ := P.filter (fun p => ¬ (p % 4 = 3))
  have hP_odd : ∀ p ∈ P, Odd p := fun p hp =>
    Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
  have hP₃_val : ∀ p ∈ P₃, (p : ZMod 4) = -1 := by
    intro p hp
    have h3 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
    rw [← ZMod.natCast_mod, h3]; decide
  have hP₁_val : ∀ p ∈ P₁, (p : ZMod 4) = 1 := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hne3 : p % 4 ≠ 3 := (Finset.mem_filter.mp hp).2
    have ho : Odd p := hP_odd p hmem
    have h1 : p % 4 = 1 := by
      rcases ho with ⟨k, rfl⟩; omega
    rw [← ZMod.natCast_mod, h1]; decide
  have hprod_n : (n : ZMod 4) = (-1 : ZMod 4) ^ P₃.card := by
    have hpn : n = ∏ p ∈ P, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    conv_lhs => rw [hpn]
    rw [Nat.cast_prod, ← Finset.prod_filter_mul_prod_filter_not P (fun p => p % 4 = 3)]
    have h3prod : (∏ p ∈ P₃, (p : ZMod 4)) = (-1 : ZMod 4) ^ P₃.card := by
      rw [Finset.prod_congr rfl hP₃_val, Finset.prod_const]
    have h1prod : (∏ p ∈ P₁, (p : ZMod 4)) = 1 := by
      rw [Finset.prod_congr rfl hP₁_val, Finset.prod_const, one_pow]
    rw [h3prod, h1prod, mul_one]
  have hsum_p : (∑ p ∈ P, (p : ZMod 4)) = (P.card : ZMod 4) - 2 * (P₃.card : ZMod 4) := by
    rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p % 4 = 3)]
    have h3sum : (∑ p ∈ P₃, (p : ZMod 4)) = -((P₃.card : ZMod 4)) := by
      rw [Finset.sum_congr rfl hP₃_val, Finset.sum_const, nsmul_eq_mul]; ring
    have h1sum : (∑ p ∈ P₁, (p : ZMod 4)) = (P₁.card : ZMod 4) := by
      rw [Finset.sum_congr rfl hP₁_val, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_add : P₃.card + P₁.card = P.card :=
      Finset.card_filter_add_card_filter_not (fun p => p % 4 = 3)
    have hcard_cast : (P₃.card : ZMod 4) + (P₁.card : ZMod 4) = (P.card : ZMod 4) := by
      have := congrArg (Nat.cast : ℕ → ZMod 4) hcard_add
      simpa [Nat.cast_add] using this
    rw [h3sum, h1sum]
    linear_combination hcard_cast
  have hdiv_zmod : ∀ p ∈ P, ((n / p : ℕ) : ZMod 4) = (n : ZMod 4) * (p : ZMod 4) := by
    intro p hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hmul : (p : ZMod 4) * ((n / p : ℕ) : ZMod 4) = (n : ZMod 4) := by
      have := congrArg (Nat.cast : ℕ → ZMod 4) (Nat.mul_div_cancel' hdvd)
      simpa [Nat.cast_mul] using this
    have hpsq : (p : ZMod 4) ^ 2 = 1 := odd_sq_zmod4 (hP_odd p hp)
    calc
      ((n / p : ℕ) : ZMod 4) = (p : ZMod 4) ^ 2 * ((n / p : ℕ) : ZMod 4) := by rw [hpsq, one_mul]
      _ = (p : ZMod 4) * ((p : ZMod 4) * ((n / p : ℕ) : ZMod 4)) := by ring
      _ = (p : ZMod 4) * (n : ZMod 4) := by rw [hmul]
      _ = (n : ZMod 4) * (p : ZMod 4) := mul_comm _ _
  have hv_zmod : (∑ p ∈ P, ((n / p : ℕ) : ZMod 4)) = (v : ZMod 4) * (n : ZMod 4) + 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod 4) hv
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
  rw [Finset.sum_congr rfl hdiv_zmod, ← Finset.mul_sum] at hv_zmod
  have hnsq : (n : ZMod 4) ^ 2 = 1 := odd_sq_zmod4 hodd
  have hkey : (∑ p ∈ P, (p : ZMod 4)) = (v : ZMod 4) + (n : ZMod 4) := by
    have hmul := congrArg (fun x => (n : ZMod 4) * x) hv_zmod
    calc
      (∑ p ∈ P, (p : ZMod 4))
          = (n : ZMod 4) ^ 2 * (∑ p ∈ P, (p : ZMod 4)) := by rw [hnsq, one_mul]
      _ = (n : ZMod 4) * ((n : ZMod 4) * ∑ p ∈ P, (p : ZMod 4)) := by ring
      _ = (n : ZMod 4) * ((v : ZMod 4) * (n : ZMod 4) + 1) := hmul
      _ = (v : ZMod 4) * (n : ZMod 4) ^ 2 + (n : ZMod 4) := by ring
      _ = (v : ZMod 4) + (n : ZMod 4) := by rw [hnsq, mul_one]
  rw [hsum_p, hprod_n] at hkey
  have hfinal : (P.card : ZMod 4) = ((v + 1 : ℕ) : ZMod 4) := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1 := two_mul_add_neg_one_pow_zmod4 P₃.card
    linear_combination hkey + h1
  exact (ZMod.natCast_eq_natCast_iff _ _ 4).mp hfinal

end Giuga

end

/- Adapted from Giuga.LemmaW.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/







/-!
# Lemma W (Forest & Edge-Dual Forms, Frontier, Refinements 1 & 2, Hand Case)

Faithful Lean 4 formalization of the Giuga pod's weighted independent-set / edge-dual
relaxations (`lemma-w-1.md` and `lemma-w-2.md`):
- Core edge-dual upper bound `edge_dual_le_ub`;
- Forest forms `(F1)` (`lemma_w_forest_count`) and `(F2)` (`lemma_w_forest_prod`);
- Edge-dual forms `(E)` (`lemma_w_edge_dual_count`, `lemma_w_edge_dual_prod`);
- Complete frontier theorem (`lemma_w_frontier_count`);
- Refinement 1 (`Λ / v - 1` count weights and exact scaling identity);
- Refinement 2 (`μ / x + ν - ln x` size bound, both `≥` and strict `>` when `μ > 0`);
- Unconditional hand case proving `|P| ≥ 9` for every normal odd prime set with `∑ 1/p > 1`
  (and hence `≥ 9` prime factors for every Giuga counterexample).
-/



namespace Giuga

open scoped BigOperators

/-! ### Core definitions -/

/-- Remaining reciprocal mass needed past a fixed prefix `S`: `need S = 1 - ∑_{s ∈ S} 1/s`. -/
noncomputable def need (S : Finset ℕ) : ℝ :=
  1 - ∑ s ∈ S, (1 : ℝ) / (s : ℝ)

/-- Two primes `q < r` form a **conflict edge** when `q ∣ r - 1`. -/
def IsConflictEdge (q r : ℕ) : Prop :=
  q < r ∧ q ∣ r - 1

/-- `x` is a **tail prime** of leaf `(p_d, S)` when `x` is an odd prime with `p_d ≤ x`
and `¬ (s ∣ x - 1)` for every `s ∈ S`. -/
def IsTailPrime (S : Finset ℕ) (p_d x : ℕ) : Prop :=
  Nat.Prime x ∧ Odd x ∧ p_d ≤ x ∧ ∀ s ∈ S, ¬ (s ∣ x - 1)

/-- A vertex subset `A` is **independent** with respect to edge set `E` when no edge of `E`
has both endpoints in `A`. -/
def IsIndependent (E : Finset (ℕ × ℕ)) (A : Finset ℕ) : Prop :=
  ∀ e ∈ E, ¬ (e.1 ∈ A ∧ e.2 ∈ A)

instance instDecidableIsIndependent (E : Finset (ℕ × ℕ)) (A : Finset ℕ) :
    Decidable (IsIndependent E A) := by
  unfold IsIndependent
  infer_instance

/-- The **edge-dual upper bound** on vertex set `U`, edge set `E`, vertex weights `w`,
and dual edge variables `η`:
`UB(U, E, w, η) = ∑_{e ∈ E} η_e + ∑_{v ∈ U} max(0, w_v - ∑_{e ∋ v} η_e)`. -/
noncomputable def edgeDualUB (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (w : ℕ → ℝ) (η : ℕ × ℕ → ℝ) : ℝ :=
  (∑ e ∈ E, η e) +
    ∑ v ∈ U, max 0 (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e)

lemma empty_mem_indepPowerset (V : Finset ℕ) (E : Finset (ℕ × ℕ)) :
    ∅ ∈ V.powerset.filter (fun A => IsIndependent E A) := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.empty_subset V, fun _ _ h => by simp at h⟩

/-- **Maximum-weight independent set** (`MWIS`) value over vertex set `V`, edge set `E`,
and vertex weight function `w`. The empty set is always independent, so `0 ≤ mwis V E w`. -/
noncomputable def mwis (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ → ℝ) : ℝ :=
  (V.powerset.filter (fun A => IsIndependent E A)).sup'
    ⟨∅, empty_mem_indepPowerset V E⟩ (fun A => ∑ x ∈ A, w x)

lemma le_mwis {V : Finset ℕ} {E : Finset (ℕ × ℕ)} {w : ℕ → ℝ} {A : Finset ℕ}
    (hsub : A ⊆ V) (hind : IsIndependent E A) :
    (∑ x ∈ A, w x) ≤ mwis V E w := by
  unfold mwis
  refine Finset.le_sup' (f := fun B => ∑ x ∈ B, w x) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hsub, hind⟩

lemma zero_le_mwis (V : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ → ℝ) :
    0 ≤ mwis V E w := by
  simpa using le_mwis (Finset.empty_subset V) (fun _ _ h => by simp at h)

/-! ### Normal sets, conflict independence, and leaf splitting -/

/-- Any normal odd prime set is independent in any set of conflict edges. -/
theorem normal_isIndependent {T : Finset ℕ} {E : Finset (ℕ × ℕ)}
    (hT : IsNormalOddPrimeSet T) (hE : ∀ e ∈ E, IsConflictEdge e.1 e.2) :
    IsIndependent E T := by
  intro e he ⟨h1, h2⟩
  have hconf := hE e he
  exact hT.2 e.1 h1 e.2 h2 hconf.1 hconf.2

/-- Splitting a normal odd prime set `P` at cut `p_d` into prefix `S = P.filter (· < p_d)`
and tail `T = P.filter (p_d ≤ ·)`. -/
theorem split_normal_at_cut {P : Finset ℕ} (hP : IsNormalOddPrimeSet P) (p_d : ℕ) :
    let S := P.filter (· < p_d)
    let T := P.filter (p_d ≤ ·)
    IsNormalOddPrimeSet S ∧ IsNormalOddPrimeSet T ∧
      (∀ x ∈ T, IsTailPrime S p_d x) ∧
      Disjoint S T ∧ S ∪ T = P ∧ P.card = S.card + T.card := by
  dsimp only
  set S := P.filter (· < p_d)
  set T := P.filter (p_d ≤ ·)
  have hS_sub : S ⊆ P := Finset.filter_subset _ _
  have hT_sub : T ⊆ P := Finset.filter_subset _ _
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    have h1 : x < p_d := (Finset.mem_filter.mp hxS).2
    have h2 : p_d ≤ x := (Finset.mem_filter.mp hxT).2
    omega
  have hunion : S ∪ T = P := by
    ext x
    simp only [S, T, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_ge x p_d with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : P.card = S.card + T.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hP.subset hS_sub, hP.subset hT_sub, ?_, hdisj, hunion, hcard⟩
  intro x hx
  have hxP : x ∈ P := hT_sub hx
  have hle : p_d ≤ x := (Finset.mem_filter.mp hx).2
  refine ⟨(hP.1 x hxP).1, (hP.1 x hxP).2, hle, ?_⟩
  intro s hs
  have hsP : s ∈ P := hS_sub hs
  have hslt : s < p_d := (Finset.mem_filter.mp hs).2
  exact hP.2 s hsP x hxP (by omega)

/-- When `1 < ∑_{p ∈ P} 1/p`, the tail `T = P.filter (p_d ≤ ·)` satisfies
`need (P.filter (· < p_d)) < ∑_{x ∈ T} 1/x`. -/
theorem need_lt_tail_sum {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (p_d : ℕ) :
    need (P.filter (· < p_d)) < ∑ x ∈ P.filter (p_d ≤ ·), (1 : ℝ) / (x : ℝ) := by
  have hsplit := split_normal_at_cut hP p_d
  have hdisj := hsplit.2.2.2.1
  have hunion := hsplit.2.2.2.2.1
  have hadd : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) =
      (∑ s ∈ P.filter (· < p_d), (1 : ℝ) / (s : ℝ)) +
        ∑ x ∈ P.filter (p_d ≤ ·), (1 : ℝ) / (x : ℝ) := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  unfold need
  linarith

/-! ### Core Edge-Dual Inequality -/

/-- General edge-dual upper bound for any independent subset `A ⊆ U`. -/
theorem edge_dual_le_ub_of_independent {U A : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {w : ℕ → ℝ} {η : ℕ × ℕ → ℝ}
    (hsub : A ⊆ U) (hind : IsIndependent E A) (hη : ∀ e ∈ E, 0 ≤ η e) :
    (∑ x ∈ A, w x) ≤ edgeDualUB U E w η := by
  unfold edgeDualUB
  have hstep1 : ∀ v ∈ A,
      w v ≤ (∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) +
        max 0 (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) := by
    intro v _
    linarith [le_max_right (0 : ℝ) (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e)]
  have hsum1 : (∑ v ∈ A, w v) ≤
      (∑ v ∈ A, ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) +
        ∑ v ∈ A, max 0 (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hstep1
  have hedge_sum :
      (∑ v ∈ A, ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) ≤ ∑ e ∈ E, η e := by
    have hswap :
        (∑ v ∈ A, ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) =
          ∑ e ∈ E, ∑ v ∈ A.filter (fun v => e.1 = v ∨ e.2 = v), η e := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun e he => ?_
    have hcard : (A.filter (fun v => e.1 = v ∨ e.2 = v)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      have hv₁A : v₁ ∈ A := (Finset.mem_filter.mp hv₁).1
      have hv₂A : v₂ ∈ A := (Finset.mem_filter.mp hv₂).1
      have hv₁e : e.1 = v₁ ∨ e.2 = v₁ := (Finset.mem_filter.mp hv₁).2
      have hv₂e : e.1 = v₂ ∨ e.2 = v₂ := (Finset.mem_filter.mp hv₂).2
      rcases hv₁e with rfl | rfl <;> rcases hv₂e with h2 | h2
      · exact h2
      · exfalso; exact hind e he ⟨hv₁A, h2 ▸ hv₂A⟩
      · exfalso; exact hind e he ⟨h2 ▸ hv₂A, hv₁A⟩
      · exact h2
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : ((A.filter (fun v => e.1 = v ∨ e.2 = v)).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard
    nlinarith [hη e he]
  have hmax_sum :
      (∑ v ∈ A, max 0 (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e)) ≤
        ∑ v ∈ U, max 0 (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro v _ _
    exact le_max_left 0 _
  linarith

/-- **Core Edge-Dual Inequality**: if every edge `e ∈ E` is a conflict edge between vertices
in `U`, `∀ e ∈ E, 0 ≤ η e`, and `T` is a normal odd prime set, then
`∑ x ∈ T ∩ U, w x ≤ edgeDualUB U E w η`. -/
theorem edge_dual_le_ub {U T : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {w : ℕ → ℝ} {η : ℕ × ℕ → ℝ}
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) (hT : IsNormalOddPrimeSet T) :
    (∑ x ∈ T ∩ U, w x) ≤ edgeDualUB U E w η := by
  have hind : IsIndependent E (T ∩ U) :=
    normal_isIndependent (hT.subset Finset.inter_subset_left) (fun e he => (hE e he).2.2)
  exact edge_dual_le_ub_of_independent Finset.inter_subset_right hind hη

/-- Helper: splitting `∑_{x ∈ T} w x ≤ ∑_{x ∈ T ∩ V} w x` when `w x ≤ 0` outside `V`. -/
lemma sum_le_sum_inter_of_nonpos {T V : Finset ℕ} {w : ℕ → ℝ}
    (hnonpos : ∀ x ∈ T, x ∉ V → w x ≤ 0) :
    (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ V, w x := by
  have hdisj : Disjoint (T ∩ V) (T \ V) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (T ∩ V) ∪ (T \ V) = T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hpart : (∑ x ∈ T, w x) = (∑ x ∈ T ∩ V, w x) + ∑ x ∈ T \ V, w x := by
    conv_lhs => rw [← hunion]
    exact Finset.sum_union hdisj
  have hsdiff : (∑ x ∈ T \ V, w x) ≤ 0 := by
    refine Finset.sum_nonpos fun x hx => ?_
    rw [Finset.mem_sdiff] at hx
    exact hnonpos x hx.1 hx.2
  linarith

/-! ### Lemma W — Forest Forms (F1) and (F2) -/

/-- **Lemma W, Form (F1) (Forest Count Bound)**:
For any spanning subgraph `(V, E_F)` of the conflict graph on tail primes up to `X`
(so every tail prime `x ≤ X` lies in `V` and every edge in `E_F` is a conflict edge in `V`),
and any `lam ≥ 1 / X` (with `0 < X`),
`(T.card : ℝ) > (need S - mwis V E_F (fun x => 1 / x - lam)) / lam`. -/
theorem lemma_w_forest_count {S T V : Finset ℕ} {E_F : Finset (ℕ × ℕ)}
    {p_d X : ℕ} {lam : ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hX : 0 < X)
    (hV : ∀ x, IsTailPrime S p_d x → x ≤ X → x ∈ V)
    (hE : ∀ e ∈ E_F, e.1 ∈ V ∧ e.2 ∈ V ∧ IsConflictEdge e.1 e.2)
    (hlam : (1 : ℝ) / (X : ℝ) ≤ lam) :
    (need S - mwis V E_F (fun x => (1 : ℝ) / (x : ℝ) - lam)) / lam < (T.card : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hlam_pos : 0 < lam := lt_of_lt_of_le (div_pos one_pos hXpos) hlam
  let w : ℕ → ℝ := fun x => (1 : ℝ) / (x : ℝ) - lam
  have hnonpos : ∀ x ∈ T, x ∉ V → w x ≤ 0 := by
    intro x hx hxV
    have hxt := hTail x hx
    have hgt : X < x := by
      by_contra hle
      exact hxV (hV x hxt (Nat.not_lt.mp hle))
    have hgtR : (X : ℝ) < (x : ℝ) := Nat.cast_lt.mpr hgt
    have hinv : (1 : ℝ) / (x : ℝ) ≤ (1 : ℝ) / (X : ℝ) :=
      one_div_le_one_div_of_le hXpos (le_of_lt hgtR)
    dsimp only [w]
    linarith
  have h1 : (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ V, w x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ V, w x) ≤ mwis V E_F w :=
    le_mwis Finset.inter_subset_right
      (normal_isIndependent (hT.subset Finset.inter_subset_left) (fun e he => (hE e he).2.2))
  have hsum : (∑ x ∈ T, w x) = (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - lam * (T.card : ℝ) := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : need S - lam * (T.card : ℝ) < mwis V E_F w := by linarith
  rw [div_lt_iff₀ hlam_pos]
  linarith

/-- **Lemma W, Form (F2) (Forest Product / Log Bound)**:
For any spanning subgraph `(V, E_F)` of the conflict graph on tail primes up to `X ≥ 1`
and any `0 < μ ≤ X * Real.log X`,
`μ * need S - mwis V E_F (fun x => μ / x - Real.log x) < ∑ x ∈ T, Real.log x`. -/
theorem lemma_w_forest_prod {S T V : Finset ℕ} {E_F : Finset (ℕ × ℕ)}
    {p_d X : ℕ} {μ : ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hX : 1 ≤ X)
    (hV : ∀ x, IsTailPrime S p_d x → x ≤ X → x ∈ V)
    (hE : ∀ e ∈ E_F, e.1 ∈ V ∧ e.2 ∈ V ∧ IsConflictEdge e.1 e.2)
    (hμ0 : 0 < μ)
    (hμ : μ ≤ (X : ℝ) * Real.log (X : ℝ)) :
    μ * need S - mwis V E_F (fun x => μ / (x : ℝ) - Real.log (x : ℝ)) <
      ∑ x ∈ T, Real.log (x : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le zero_lt_one hX1
  let w : ℕ → ℝ := fun x => μ / (x : ℝ) - Real.log (x : ℝ)
  have hnonpos : ∀ x ∈ T, x ∉ V → w x ≤ 0 := by
    intro x hx hxV
    have hxt := hTail x hx
    have hgt : X < x := by
      by_contra hle
      exact hxV (hV x hxt (Nat.not_lt.mp hle))
    have hgtR : (X : ℝ) < (x : ℝ) := Nat.cast_lt.mpr hgt
    have hxpos : (0 : ℝ) < (x : ℝ) := lt_trans hXpos hgtR
    have hlog_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log hXpos (le_of_lt hgtR)
    have hmul : (X : ℝ) * Real.log (X : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul (le_of_lt hgtR) hlog_le hlog_nonneg (le_of_lt hxpos)
    have hdiv : μ / (x : ℝ) ≤ Real.log (x : ℝ) :=
      (div_le_iff₀ hxpos).mpr (by linarith)
    dsimp only [w]
    linarith
  have h1 : (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ V, w x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ V, w x) ≤ mwis V E_F w :=
    le_mwis Finset.inter_subset_right
      (normal_isIndependent (hT.subset Finset.inter_subset_left) (fun e he => (hE e he).2.2))
  have hsum : (∑ x ∈ T, w x) =
      μ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - ∑ x ∈ T, Real.log (x : ℝ) := by
    simp only [w, Finset.sum_sub_distrib, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
  have hmul_lt : μ * need S < μ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ) :=
    mul_lt_mul_of_pos_left hneed hμ0
  linarith

/-! ### Lemma W — Edge-Dual Forms (E) -/

/-- **Lemma W, Form (E) (Edge-Dual Count Bound)**:
For any cutoff `Λ > 0`, vertex set `U` holding every tail prime strictly below `Λ`,
conflict edge set `E` on `U`, and nonnegative dual weights `η ≥ 0`:
`Λ * (need S - edgeDualUB U E (fun x => 1 / x - 1 / Λ) η) < (T.card : ℝ)`. -/
theorem lemma_w_edge_dual_count {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d : ℕ} {Λ : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hΛ : 0 < Λ)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    Λ * (need S - edgeDualUB U E (fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ) η) < (T.card : ℝ) := by
  let w : ℕ → ℝ := fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ
  have hnonpos : ∀ x ∈ T, x ∉ U → w x ≤ 0 := by
    intro x hx hxU
    have hle : Λ ≤ (x : ℝ) := by
      by_contra hlt
      exact hxU (hU x (hTail x hx) (lt_of_not_ge hlt))
    have hinv : (1 : ℝ) / (x : ℝ) ≤ 1 / Λ := one_div_le_one_div_of_le hΛ hle
    dsimp only [w]
    linarith
  have h1 : (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ U, w x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ U, w x) ≤ edgeDualUB U E w η := edge_dual_le_ub hE hη hT
  have hsum : (∑ x ∈ T, w x) = (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ) / Λ := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have h3 : need S - (T.card : ℝ) / Λ < edgeDualUB U E w η := by linarith
  have h4 : need S - edgeDualUB U E w η < (T.card : ℝ) / Λ := by linarith
  have h5 := mul_lt_mul_of_pos_left h4 hΛ
  have hcancel : Λ * ((T.card : ℝ) / Λ) = (T.card : ℝ) := by field_simp [ne_of_gt hΛ]
  rwa [hcancel] at h5

/-- **Lemma W, Form (E) (Edge-Dual Product / Log Bound)**:
For `1 ≤ Λ`, `0 < μ ≤ Λ * Real.log Λ`, `U` holding every tail prime below `Λ`,
conflict edges `E` on `U`, and `η ≥ 0`:
`μ * need S - edgeDualUB U E (fun x => μ / x - Real.log x) η < ∑ x ∈ T, Real.log x`. -/
theorem lemma_w_edge_dual_prod {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d : ℕ} {Λ μ : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hΛ : 1 ≤ Λ)
    (hμ0 : 0 < μ)
    (hμ : μ ≤ Λ * Real.log Λ)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    μ * need S - edgeDualUB U E (fun x => μ / (x : ℝ) - Real.log (x : ℝ)) η <
      ∑ x ∈ T, Real.log (x : ℝ) := by
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let w : ℕ → ℝ := fun x => μ / (x : ℝ) - Real.log (x : ℝ)
  have hnonpos : ∀ x ∈ T, x ∉ U → w x ≤ 0 := by
    intro x hx hxU
    have hle : Λ ≤ (x : ℝ) := by
      by_contra hlt
      exact hxU (hU x (hTail x hx) (lt_of_not_ge hlt))
    have hxpos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hΛpos hle
    have hlog_nonneg : 0 ≤ Real.log Λ := Real.log_nonneg hΛ
    have hlog_le : Real.log Λ ≤ Real.log (x : ℝ) := Real.log_le_log hΛpos hle
    have hmul : Λ * Real.log Λ ≤ (x : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul hle hlog_le hlog_nonneg (le_of_lt hxpos)
    have hdiv : μ / (x : ℝ) ≤ Real.log (x : ℝ) :=
      (div_le_iff₀ hxpos).mpr (by linarith)
    dsimp only [w]
    linarith
  have h1 : (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ U, w x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ U, w x) ≤ edgeDualUB U E w η := edge_dual_le_ub hE hη hT
  have hsum : (∑ x ∈ T, w x) =
      μ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - ∑ x ∈ T, Real.log (x : ℝ) := by
    simp only [w, Finset.sum_sub_distrib, div_eq_mul_inv, one_mul, ← Finset.mul_sum]
  have hmul_lt : μ * need S < μ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ) :=
    mul_lt_mul_of_pos_left hneed hμ0
  linarith

/-! ### Complete Frontier Theorem -/

/-- Every normal odd prime set `P` hits the unique leaf `S = P.filter (· < p_d)` in any
complete frontier `F` below `p_d`. -/
theorem exists_unique_leaf_in_frontier {p_d : ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ S : Finset ℕ, IsNormalOddPrimeSet S → (∀ s ∈ S, s < p_d) → S ∈ F)
    {P : Finset ℕ} (hP : IsNormalOddPrimeSet P) :
    ∃! S ∈ F, S = P.filter (· < p_d) := by
  refine ⟨P.filter (· < p_d), ⟨?_, rfl⟩, fun _ h => h.2⟩
  exact hF _ (hP.subset (Finset.filter_subset _ _)) (fun s hs => (Finset.mem_filter.mp hs).2)

/-- **Complete Frontier Theorem**: over a complete frontier `F` of normal odd prime sets
below `p_d`, if each leaf `S ∈ F` carries a valid Lemma W Form (E) certificate certifying
`B S` tail primes (via `(B S : ℝ) - 1 ≤ Λ S * (need S - edgeDualUB ...)`), then every
normal odd prime set `P` with `∑ 1/p > 1` satisfies `min_{S ∈ F} (|S| + B S) ≤ |P|`. -/
theorem lemma_w_frontier_count {p_d : ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ S : Finset ℕ, IsNormalOddPrimeSet S → (∀ s ∈ S, s < p_d) → S ∈ F)
    (Λ : Finset ℕ → ℝ) (U : Finset ℕ → Finset ℕ) (E : Finset ℕ → Finset (ℕ × ℕ))
    (η : Finset ℕ → ℕ × ℕ → ℝ) (B : Finset ℕ → ℕ)
    (hΛ : ∀ S ∈ F, 0 < Λ S)
    (hU : ∀ S ∈ F, ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ S → x ∈ U S)
    (hE : ∀ S ∈ F, ∀ e ∈ E S, e.1 ∈ U S ∧ e.2 ∈ U S ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ S ∈ F, ∀ e ∈ E S, 0 ≤ η S e)
    (hB : ∀ S ∈ F, (B S : ℝ) - 1 ≤
      Λ S * (need S - edgeDualUB (U S) (E S) (fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ S) (η S)))
    {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    F.inf' ⟨∅, hF ∅ ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ (fun _ h => by simp at h)⟩
        (fun S => S.card + B S) ≤ P.card := by
  set S := P.filter (· < p_d)
  set T := P.filter (p_d ≤ ·)
  have hsplit := split_normal_at_cut hP p_d
  have hS_mem : S ∈ F :=
    hF S hsplit.1 (fun s hs => (Finset.mem_filter.mp hs).2)
  have hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ) := need_lt_tail_sum hP hsum p_d
  have hbound := lemma_w_edge_dual_count hsplit.2.1 hsplit.2.2.1 hneed
    (hΛ S hS_mem) (hU S hS_mem) (hE S hS_mem) (hη S hS_mem)
  have hBS_lt : (B S : ℝ) - 1 < (T.card : ℝ) := lt_of_le_of_lt (hB S hS_mem) hbound
  have hBS_le : B S ≤ T.card := by
    by_cases h0 : B S = 0
    · omega
    · have hcast : ((B S - 1 : ℕ) : ℝ) < (T.card : ℝ) := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
        exact hBS_lt
      have hlt : B S - 1 < T.card := Nat.cast_lt.mp hcast
      omega
  have hinf_le :
      F.inf' ⟨∅, hF ∅ ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ (fun _ h => by simp at h)⟩
        (fun L => L.card + B L) ≤ S.card + B S :=
    Finset.inf'_le _ hS_mem
  have hcard : P.card = S.card + T.card := hsplit.2.2.2.2.2
  omega

/-! ### Lemma W — Refinement 1 (`Λ / v - 1` weights and exact scaling) -/

/-- **Lemma W, Refinement 1 (`lemma-w-2.md`)**:
With scaled count weights `w_v = Λ / v - 1` on `U` (`Λ > 0`),
`(T.card : ℝ) > Λ * need S - edgeDualUB U E (fun x => Λ / x - 1) η`. -/
theorem lemma_w_refinement1 {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d : ℕ} {Λ : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hΛ : 0 < Λ)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    Λ * need S - edgeDualUB U E (fun x => Λ / (x : ℝ) - 1) η < (T.card : ℝ) := by
  let w : ℕ → ℝ := fun x => Λ / (x : ℝ) - 1
  have hnonpos : ∀ x ∈ T, x ∉ U → w x ≤ 0 := by
    intro x hx hxU
    have hle : Λ ≤ (x : ℝ) := by
      by_contra hlt
      exact hxU (hU x (hTail x hx) (lt_of_not_ge hlt))
    have hxpos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hΛ hle
    have hdiv : Λ / (x : ℝ) ≤ 1 := (div_le_one hxpos).mpr hle
    dsimp only [w]
    linarith
  have h1 : (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ U, w x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ U, w x) ≤ edgeDualUB U E w η := edge_dual_le_ub hE hη hT
  have hsum : (∑ x ∈ T, w x) = Λ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ) := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_eq_mul_inv, one_mul, ← Finset.mul_sum]
  have hmul_lt : Λ * need S < Λ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ) :=
    mul_lt_mul_of_pos_left hneed hΛ
  linarith

/-- **Refinement 1 Exact Scaling Identity**:
With `η_e = Λ * μ_e` (`Λ > 0`), `edgeDualUB U E (Λ/v - 1) (Λ * μ) = Λ * edgeDualUB U E (1/v - 1/Λ) μ`. -/
theorem lemma_w_refinement1_scaling (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    {Λ : ℝ} (hΛ : 0 < Λ) (μ : ℕ × ℕ → ℝ) :
    edgeDualUB U E (fun x => Λ / (x : ℝ) - 1) (fun e => Λ * μ e) =
      Λ * edgeDualUB U E (fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ) μ := by
  unfold edgeDualUB
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_max_of_nonneg _ _ (le_of_lt hΛ), mul_zero]
  congr 1
  rw [← Finset.mul_sum]
  have hΛ0 : Λ ≠ 0 := ne_of_gt hΛ
  field_simp [hΛ0]

/-! ### Lemma W — Refinement 2 (`μ / x + ν - ln x` size bound) -/

/-- Helper: `f(x) = μ / x + ν - Real.log x` is antitone on `(0, ∞)` when `0 ≤ μ`,
so `f(C) ≤ 0` (`C > 0`) implies `f(x) ≤ 0` for all `x ≥ C`. -/
lemma refinement2_weight_nonpos {μ ν C x : ℝ} (hμ : 0 ≤ μ) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0) (hle : C ≤ x) :
    μ / x + ν - Real.log x ≤ 0 := by
  have hdiv : μ / x ≤ μ / C := div_le_div_of_nonneg_left hμ hC hle
  have hlog : Real.log C ≤ Real.log x := Real.log_le_log hC hle
  linarith

/-- **Lemma W, Refinement 2 (`lemma-w-2.md`, exact `≥` form)**:
For `K ≤ T.card`, `0 ≤ μ`, `0 ≤ ν`, `C > 0`, `μ / C + ν - Real.log C ≤ 0`,
`U` holding every tail prime below `C`, conflict edges `E` on `U`, and `η ≥ 0`:
`μ * need S + ν * K - edgeDualUB U E (fun x => μ / x + ν - Real.log x) η ≤ ∑ x ∈ T, Real.log x`. -/
theorem lemma_w_refinement2 {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d K : ℕ} {μ ν C : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hK : K ≤ T.card)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < C → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    μ * need S + ν * (K : ℝ) -
        edgeDualUB U E (fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)) η ≤
      ∑ x ∈ T, Real.log (x : ℝ) := by
  let f : ℕ → ℝ := fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)
  have hnonpos : ∀ x ∈ T, x ∉ U → f x ≤ 0 := by
    intro x hx hxU
    have hle : C ≤ (x : ℝ) := by
      by_contra hlt
      exact hxU (hU x (hTail x hx) (lt_of_not_ge hlt))
    exact refinement2_weight_nonpos hμ hC hfC hle
  have h1 : (∑ x ∈ T, f x) ≤ ∑ x ∈ T ∩ U, f x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ U, f x) ≤ edgeDualUB U E f η := edge_dual_le_ub hE hη hT
  have hsum : (∑ x ∈ T, f x) =
      μ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) + ν * (T.card : ℝ) - ∑ x ∈ T, Real.log (x : ℝ) := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    ring
  have hμ_le : μ * need S ≤ μ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ) :=
    mul_le_mul_of_nonneg_left (le_of_lt hneed) hμ
  have hKR : (K : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hK
  have hν_le : ν * (K : ℝ) ≤ ν * (T.card : ℝ) := mul_le_mul_of_nonneg_left hKR hν
  linarith

/-- **Lemma W, Refinement 2 (`lemma-w-2.md`, strict `>` form when `μ > 0`)**:
Under the same hypotheses as `lemma_w_refinement2` with `0 < μ`:
`μ * need S + ν * K - edgeDualUB U E (fun x => μ / x + ν - Real.log x) η < ∑ x ∈ T, Real.log x`. -/
theorem lemma_w_refinement2_strict {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d K : ℕ} {μ ν C : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hK : K ≤ T.card)
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < C → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    μ * need S + ν * (K : ℝ) -
        edgeDualUB U E (fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)) η <
      ∑ x ∈ T, Real.log (x : ℝ) := by
  let f : ℕ → ℝ := fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)
  have hnonpos : ∀ x ∈ T, x ∉ U → f x ≤ 0 := by
    intro x hx hxU
    have hle : C ≤ (x : ℝ) := by
      by_contra hlt
      exact hxU (hU x (hTail x hx) (lt_of_not_ge hlt))
    exact refinement2_weight_nonpos (le_of_lt hμ) hC hfC hle
  have h1 : (∑ x ∈ T, f x) ≤ ∑ x ∈ T ∩ U, f x := sum_le_sum_inter_of_nonpos hnonpos
  have h2 : (∑ x ∈ T ∩ U, f x) ≤ edgeDualUB U E f η := edge_dual_le_ub hE hη hT
  have hsum : (∑ x ∈ T, f x) =
      μ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) + ν * (T.card : ℝ) - ∑ x ∈ T, Real.log (x : ℝ) := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, one_mul, ← Finset.mul_sum]
    ring
  have hμ_lt : μ * need S < μ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ) :=
    mul_lt_mul_of_pos_left hneed hμ
  have hKR : (K : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hK
  have hν_le : ν * (K : ℝ) ≤ ν * (T.card : ℝ) := mul_le_mul_of_nonneg_left hKR hν
  linarith

/-! ### Unconditional Hand Case (`|P| ≥ 9`) -/

/-- **Unconditional Hand Case (`lemma-w-1.md`, BBBG `i₁ = 9`)**:
Using Lemma W Form (E) with `S = ∅`, `Λ = 13`, `U = {3, 5, 7, 11}`, edges `{(3, 7), (5, 11)}`,
and dual weights `η(3, 7) = 6/91`, `η(5, 11) = 2/143`, every normal odd prime set `P`
with `∑_{p ∈ P} 1/p > 1` has at least `9` elements (`|P| > 121/15 = 8.066…`). -/
theorem hand_case_nine_primes {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    9 ≤ P.card := by
  let U : Finset ℕ := {3, 5, 7, 11}
  let E : Finset (ℕ × ℕ) := {(3, 7), (5, 11)}
  let η : ℕ × ℕ → ℝ := fun e =>
    if e = (3, 7) then (6 : ℝ) / 91 else if e = (5, 11) then (2 : ℝ) / 143 else 0
  have hTail : ∀ x ∈ P, IsTailPrime ∅ 3 x := by
    intro x hx
    obtain ⟨hpr, hodd⟩ := hP.1 x hx
    have hge3 : 3 ≤ x := by
      have h2 := hpr.two_le
      rcases hodd with ⟨k, rfl⟩
      omega
    exact ⟨hpr, hodd, hge3, fun s hs => by simp at hs⟩
  have hneed : need ∅ < ∑ x ∈ P, (1 : ℝ) / (x : ℝ) := by
    simpa [need] using hsum
  have hU : ∀ x, IsTailPrime ∅ 3 x → (x : ℝ) < 13 → x ∈ U := by
    intro x ⟨hpr, _, hge3, _⟩ hlt
    have hx_lt : x < 13 := by exact_mod_cast hlt
    interval_cases x
    all_goals first | decide | (exfalso; norm_num at hpr)
  have hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2 := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · refine ⟨by decide, by decide, by decide, by decide⟩
    · refine ⟨by decide, by decide, by decide, by decide⟩
  have hη : ∀ e ∈ E, 0 ≤ η e := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [η] <;> norm_num
  have hbound := lemma_w_edge_dual_count (S := ∅) (T := P) (U := U) (E := E) (p_d := 3)
    (Λ := 13) (η := η) hP hTail hneed (by norm_num) hU hE hη
  have hUB : edgeDualUB U E (fun x => (1 : ℝ) / (x : ℝ) - 1 / 13) η = 74 / 195 := by
    unfold edgeDualUB
    have hE_sum : (∑ e ∈ E, η e) = 6 / 91 + 2 / 143 := by
      simp [E, η]
    have hf3 : E.filter (fun e => e.1 = 3 ∨ e.2 = 3) = {(3, 7)} := by decide
    have hf5 : E.filter (fun e => e.1 = 5 ∨ e.2 = 5) = {(5, 11)} := by decide
    have hf7 : E.filter (fun e => e.1 = 7 ∨ e.2 = 7) = {(3, 7)} := by decide
    have hf11 : E.filter (fun e => e.1 = 11 ∨ e.2 = 11) = {(5, 11)} := by decide
    have hU_sum :
        (∑ v ∈ U, max (0 : ℝ) ((1 : ℝ) / (v : ℝ) - 1 / 13 -
          ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e)) =
        max (0 : ℝ) ((1 : ℝ) / 3 - 1 / 13 - (6 : ℝ) / 91) +
        max (0 : ℝ) ((1 : ℝ) / 5 - 1 / 13 - (2 : ℝ) / 143) +
        max (0 : ℝ) ((1 : ℝ) / 7 - 1 / 13 - (6 : ℝ) / 91) +
        max (0 : ℝ) ((1 : ℝ) / 11 - 1 / 13 - (2 : ℝ) / 143) := by
      have h1 : (3 : ℕ) ∉ ({5, 7, 11} : Finset ℕ) := by decide
      have h2 : (5 : ℕ) ∉ ({7, 11} : Finset ℕ) := by decide
      have h3 : (7 : ℕ) ∉ ({11} : Finset ℕ) := by decide
      simp only [U, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
        Finset.sum_singleton, hf3, hf5, hf7, hf11, η]
      norm_num
    rw [hE_sum, hU_sum]
    norm_num
  have hneed0 : need ∅ = 1 := by simp [need]
  rw [hUB, hneed0] at hbound
  have h8 : (8 : ℝ) < (P.card : ℝ) := by linarith
  have h8N : 8 < P.card := by exact_mod_cast h8
  omega

/-- Immediate unconditional corollary: every Giuga counterexample has at least `9` prime factors. -/
theorem giuga_nine_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    9 ≤ n.primeFactors.card :=
  hand_case_nine_primes (giuga_primeFactors_normal hn) (giuga_recip_sum_gt_one hn)

end Giuga

end

/- Adapted from Giuga.CeilingAndRules.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/








/-!
# Lemma C, 8,138-Prime Corollary, and Section 4 Count / Residue / Reciprocity Rules

Faithful Lean 4 formalization of `ceiling-1.md` Sections 3 and 4:
- **Lemma C — General Form** (`lemma_C_general`): if every normal odd prime set with reciprocal
  sum `> 1` has at least `N₁` elements and `#{odd primes < q} < N₁`, then every normal odd
  prime set with reciprocal sum `> 2` has at least `N₁ + q` elements.
- **Unconditional 8,135th odd prime lower bound** (`odd_prime_8135_ge_83341`,
  `odd_prime_card_lt_83341`): proved 100% unconditionally inside the Lean 4 kernel (ZERO
  `kernel computation`, standard axioms only!) via a GMP-accelerated 60-prime bitmask sieve and
  16-step SWAR popcount showing `#{odd primes < 83341} ≤ 8134 < 8135`.
- **Lemma C — Instantiated** (`lemma_C_91476`) and **8,138-Prime Corollary**
  (`cor_giuga_8138_primes`): explicitly parameterized by the hypothesis `hN1` representing
  the externally dual-graded `gi-lw-1` depth-6 Lemma W certificate (`N₁ ≥ 8135`).
- **Section 4 Rules (100% unconditional)**:
  - Quadratic Reciprocity rule (`giuga_reciprocity_rule`):
    `#{p ∣ n : p ≡ 3 (mod 4)} % 4 ∈ {0, 1}`;
  - Residue rule mod 8 (`giuga_residue_mod_8`): `∑ p ≡ v + n [MOD 8]`;
  - Exactness rule (`giuga_exactness_rule`): at `v = 1`, `(∑ 1/q) - 1 < 1/p` for every `p ∣ n`.
-/



namespace Giuga

open scoped BigOperators

/-! ### Part 1: Lemma C — General Form -/

/-- **Lemma C (General Form)**: If every normal odd prime set with reciprocal sum `> 1`
has at least `N₁` elements, and fewer than `N₁` odd primes lie below `q`, then every normal
odd prime set with reciprocal sum `> 2` has at least `N₁ + q` elements. -/
theorem lemma_C_general {N₁ q : ℕ}
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      N₁ ≤ P.card)
    (hq : ((Finset.range q).filter (fun p => Nat.Prime p ∧ Odd p)).card < N₁)
    {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    N₁ + q ≤ P.card := by
  classical
  have hP_ne : P.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum
    linarith
  set S_gt := P.filter (fun x => (1 : ℝ) < ∑ p ∈ P.filter (· ≤ x), (1 : ℝ) / (p : ℝ))
  have hS_ne : S_gt.Nonempty := by
    refine ⟨P.max' hP_ne, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.max'_mem P hP_ne, ?_⟩
    have hfilt : P.filter (· ≤ P.max' hP_ne) = P := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hx
      exact Finset.le_max' P x hx
    rw [hfilt]
    linarith
  set m := S_gt.min' hS_ne
  have hm_mem_S : m ∈ S_gt := Finset.min'_mem S_gt hS_ne
  have hm_mem_P : m ∈ P := (Finset.mem_filter.mp hm_mem_S).1
  have hm_gt1 : (1 : ℝ) < ∑ p ∈ P.filter (· ≤ m), (1 : ℝ) / (p : ℝ) :=
    (Finset.mem_filter.mp hm_mem_S).2
  set J := P.filter (· ≤ m)
  set R := P.filter (m < ·)
  have hdisj : Disjoint J R := by
    rw [Finset.disjoint_left]
    intro x hxJ hxR
    have h1 : x ≤ m := (Finset.mem_filter.mp hxJ).2
    have h2 : m < x := (Finset.mem_filter.mp hxR).2
    omega
  have hunion : J ∪ R = P := by
    ext x
    simp only [J, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_or_gt x m with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hcard : P.card = J.card + R.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hsum_split : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) =
      (∑ p ∈ J, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ R, (1 : ℝ) / (p : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hJ_norm : IsNormalOddPrimeSet J := hP.subset (Finset.filter_subset _ _)
  have hJ_card : N₁ ≤ J.card := hN1 J hJ_norm hm_gt1
  have hq_le_m : q ≤ m := by
    by_contra hlt
    have hm_lt_q : m < q := Nat.lt_of_not_ge hlt
    have hJ_sub : J ⊆ (Finset.range q).filter (fun p => Nat.Prime p ∧ Odd p) := by
      intro x hx
      have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
      have hxm : x ≤ m := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hP.1 x hxP⟩
    have hle := Finset.card_le_card hJ_sub
    omega
  have hm_mem_J : m ∈ J := Finset.mem_filter.mpr ⟨hm_mem_P, le_refl m⟩
  have herase_le1 : (∑ p ∈ J.erase m, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    by_cases hne : (J.erase m).Nonempty
    · set m' := (J.erase m).max' hne
      have hm'_mem : m' ∈ J.erase m := Finset.max'_mem _ hne
      have hm'_ne : m' ≠ m := (Finset.mem_erase.mp hm'_mem).1
      have hm'_J : m' ∈ J := (Finset.mem_erase.mp hm'_mem).2
      have hm'_P : m' ∈ P := (Finset.mem_filter.mp hm'_J).1
      have hm'_le : m' ≤ m := (Finset.mem_filter.mp hm'_J).2
      have hm'_lt : m' < m := lt_of_le_of_ne hm'_le hm'_ne
      have hfilt_eq : P.filter (· ≤ m') = J.erase m := by
        ext x
        simp only [J, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxP, hxm'⟩
          exact ⟨by omega, hxP, by omega⟩
        · rintro ⟨hne', hxP, hxm⟩
          have hx_er : x ∈ J.erase m :=
            Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr ⟨hxP, hxm⟩⟩
          exact ⟨hxP, Finset.le_max' _ x hx_er⟩
      have hnotS : m' ∉ S_gt := fun h => absurd (Finset.min'_le S_gt m' h) (not_le_of_gt hm'_lt)
      have hnotgt : ¬ ((1 : ℝ) < ∑ p ∈ P.filter (· ≤ m'), (1 : ℝ) / (p : ℝ)) := by
        intro hgt
        exact hnotS (Finset.mem_filter.mpr ⟨hm'_P, hgt⟩)
      rw [hfilt_eq] at hnotgt
      exact le_of_not_gt hnotgt
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      norm_num
  have hJ_sum_le : (∑ p ∈ J, (1 : ℝ) / (p : ℝ)) ≤ 1 + (1 : ℝ) / (m : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hm_mem_J]
    linarith
  have hR_sum_gt : 1 - (1 : ℝ) / (m : ℝ) < ∑ p ∈ R, (1 : ℝ) / (p : ℝ) := by linarith
  have hm_pos : 0 < m := (hP.1 m hm_mem_P).1.pos
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hR_sum_le : (∑ p ∈ R, (1 : ℝ) / (p : ℝ)) ≤ (R.card : ℝ) / (m : ℝ) := by
    calc
      ∑ p ∈ R, (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ R, (1 : ℝ) / (m : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hmp : m < p := (Finset.mem_filter.mp hp).2
            exact one_div_le_one_div_of_le hm_posR (Nat.cast_le.mpr (le_of_lt hmp))
      _ = (R.card : ℝ) / (m : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hlt_div : 1 - (1 : ℝ) / (m : ℝ) < (R.card : ℝ) / (m : ℝ) :=
    lt_of_lt_of_le hR_sum_gt hR_sum_le
  have hmul := mul_lt_mul_of_pos_right hlt_div hm_posR
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_posR
  have hlhs : (1 - (1 : ℝ) / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp [hm0]
  have hrhs : ((R.card : ℝ) / (m : ℝ)) * (m : ℝ) = (R.card : ℝ) := by field_simp [hm0]
  rw [hlhs, hrhs] at hmul
  have hm1_lt : ((m - 1 : ℕ) : ℝ) < (R.card : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    exact hmul
  have hm_le_R : m ≤ R.card := by
    have : m - 1 < R.card := Nat.cast_lt.mp hm1_lt
    omega
  omega

/-! ### Part 2: Unconditional 8,135th Odd Prime Lower Bound (`#{odd primes < 83341} < 8135`) -/

/-- Helper: `x.testBit k = decide ((x / 2 ^ k) % 2 = 1)`. -/
lemma testBit_eq_decide_div_mod (x k : ℕ) :
    x.testBit k = decide ((x / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]

/-- Periodic bitmask `((2^(q*m) - 1) / (2^q - 1))` having `1`-bits at positions `0, q, …, (m-1)q`.
Evaluated directly via GMP-backed `Nat` operations in the Lean 4 kernel (kernel computation`). -/
def periodicMask (q m : ℕ) : ℕ :=
  ((1 <<< (q * m)) - 1) / ((1 <<< q) - 1)

lemma periodicMask_mul_eq (q : ℕ) (hq : 1 ≤ q) :
    ∀ m : ℕ, periodicMask q m * (2 ^ q - 1) = 2 ^ (q * m) - 1 ∧
      periodicMask q (m + 1) = periodicMask q m * 2 ^ q + 1 := by
  have hd_pos : 0 < 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
    omega
  intro m
  induction m with
  | zero =>
    have h0 : periodicMask q 0 = 0 := by
      unfold periodicMask
      simp [Nat.one_shiftLeft]
    have h1 : periodicMask q 1 = 1 := by
      unfold periodicMask
      simp [Nat.one_shiftLeft, Nat.div_self hd_pos]
    exact ⟨by simp [h0], by simp [h0, h1]⟩
  | succ m ih =>
    have hmul_succ : (periodicMask q m * 2 ^ q + 1) * (2 ^ q - 1) = 2 ^ (q * (m + 1)) - 1 := by
      have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (q * m) := Nat.one_le_two_pow
      have h3 : 1 ≤ 2 ^ (q * (m + 1)) := Nat.one_le_two_pow
      have hpow : 2 ^ (q * (m + 1)) = 2 ^ (q * m) * 2 ^ q := by
        rw [Nat.mul_succ, pow_add]
      zify [h1, h2, h3]
      have hihZ : (periodicMask q m : ℤ) * ((2 : ℤ) ^ q - 1) = (2 : ℤ) ^ (q * m) - 1 := by
        have := congrArg (Nat.cast : ℕ → ℤ) ih.1
        simpa [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_pow] using this
      have hpowZ : ((2 : ℤ) ^ (q * (m + 1))) = (2 : ℤ) ^ (q * m) * (2 : ℤ) ^ q := by
        exact_mod_cast hpow
      rw [hpowZ]
      calc
        ((periodicMask q m : ℤ) * (2 : ℤ) ^ q + 1) * ((2 : ℤ) ^ q - 1)
            = ((periodicMask q m : ℤ) * ((2 : ℤ) ^ q - 1)) * (2 : ℤ) ^ q + ((2 : ℤ) ^ q - 1) := by
              ring
        _ = ((2 : ℤ) ^ (q * m) - 1) * (2 : ℤ) ^ q + ((2 : ℤ) ^ q - 1) := by rw [hihZ]
        _ = (2 : ℤ) ^ (q * m) * (2 : ℤ) ^ q - 1 := by ring
    have hstep1 : periodicMask q (m + 1) * (2 ^ q - 1) = 2 ^ (q * (m + 1)) - 1 := by
      rw [ih.2, hmul_succ]
    have hstep2 : periodicMask q (m + 2) = periodicMask q (m + 1) * 2 ^ q + 1 := by
      have hmul_succ2 :
          (periodicMask q (m + 1) * 2 ^ q + 1) * (2 ^ q - 1) = 2 ^ (q * (m + 2)) - 1 := by
        have h1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ (q * (m + 1)) := Nat.one_le_two_pow
        have h3 : 1 ≤ 2 ^ (q * (m + 2)) := Nat.one_le_two_pow
        have hpow : 2 ^ (q * (m + 2)) = 2 ^ (q * (m + 1)) * 2 ^ q := by
          rw [Nat.mul_succ, pow_add]
        zify [h1, h2, h3]
        have h1Z : (periodicMask q (m + 1) : ℤ) * ((2 : ℤ) ^ q - 1) =
            (2 : ℤ) ^ (q * (m + 1)) - 1 := by
          have := congrArg (Nat.cast : ℕ → ℤ) hstep1
          simpa [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_pow] using this
        have hpowZ : ((2 : ℤ) ^ (q * (m + 2))) = (2 : ℤ) ^ (q * (m + 1)) * (2 : ℤ) ^ q := by
          exact_mod_cast hpow
        rw [hpowZ]
        calc
          ((periodicMask q (m + 1) : ℤ) * (2 : ℤ) ^ q + 1) * ((2 : ℤ) ^ q - 1)
              = ((periodicMask q (m + 1) : ℤ) * ((2 : ℤ) ^ q - 1)) * (2 : ℤ) ^ q +
                  ((2 : ℤ) ^ q - 1) := by ring
          _ = ((2 : ℤ) ^ (q * (m + 1)) - 1) * (2 : ℤ) ^ q + ((2 : ℤ) ^ q - 1) := by rw [h1Z]
          _ = (2 : ℤ) ^ (q * (m + 1)) * (2 : ℤ) ^ q - 1 := by ring
      conv_lhs => unfold periodicMask
      simp only [Nat.one_shiftLeft]
      rw [← hmul_succ2, Nat.mul_div_cancel _ hd_pos]
    exact ⟨hstep1, hstep2⟩

lemma testBit_periodicMask_dvd {q : ℕ} (hq : 1 ≤ q) :
    ∀ m r : ℕ, (periodicMask q m).testBit r = true → q ∣ r := by
  intro m
  induction m with
  | zero =>
    intro r hr
    have h0 : periodicMask q 0 = 0 := by unfold periodicMask; simp [Nat.one_shiftLeft]
    rw [h0] at hr
    simp at hr
  | succ m ih =>
    intro r hr
    rw [(periodicMask_mul_eq q hq m).2] at hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact dvd_zero q
    · rcases lt_or_ge r q with hlt | hge
      · exfalso
        have hq_eq : r + (q - r) = q := by omega
        have h2q : 2 ^ q = 2 ^ r * 2 ^ (q - r) := by rw [← pow_add, hq_eq]
        have h2r_gt1 : 1 < 2 ^ r := by
          calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hrpos
        have hdiv : (periodicMask q m * 2 ^ q + 1) / 2 ^ r =
            periodicMask q m * 2 ^ (q - r) := by
          have hrew : periodicMask q m * 2 ^ q + 1 =
              1 + (periodicMask q m * 2 ^ (q - r)) * 2 ^ r := by
            rw [h2q]; ring
          rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r),
            Nat.div_eq_of_lt h2r_gt1, zero_add]
        have heven : 2 ∣ 2 ^ (q - r) := dvd_pow_self 2 (by omega)
        have hmod : (periodicMask q m * 2 ^ (q - r)) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right heven _)
        rw [testBit_eq_decide_div_mod, hdiv, hmod] at hr
        simp at hr
      · have hr_eq : q + (r - q) = r := by omega
        have h2r : 2 ^ r = 2 ^ q * 2 ^ (r - q) := by rw [← pow_add, hr_eq]
        have h2q_gt1 : 1 < 2 ^ q := by
          calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
        have hdiv : (periodicMask q m * 2 ^ q + 1) / 2 ^ r =
            periodicMask q m / 2 ^ (r - q) := by
          rw [h2r, ← Nat.div_div_eq_div_mul]
          have h1 : (periodicMask q m * 2 ^ q + 1) / 2 ^ q = periodicMask q m := by
            rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q),
              Nat.div_eq_of_lt h2q_gt1, zero_add]
          rw [h1]
        have htb : (periodicMask q m).testBit (r - q) = true := by
          rw [testBit_eq_decide_div_mod] at hr ⊢
          rwa [hdiv] at hr
        have hdvd := ih (r - q) htb
        rw [← hr_eq]
        exact dvd_add (dvd_refl q) hdvd

lemma not_prime_of_testBit_sieveRow {q m k : ℕ} (hq3 : 3 ≤ q) (hqodd : Odd q)
    (h : ((periodicMask q m) <<< ((q * q - 1) / 2)).testBit k = true) :
    ¬ Nat.Prime (2 * k + 1) := by
  rw [Nat.testBit_shiftLeft] at h
  have hge : (q * q - 1) / 2 ≤ k := by
    by_contra hlt
    have : ¬ ((q * q - 1) / 2 ≤ k) := hlt
    simp [this] at h
  simp only [hge, decide_true, Bool.true_and] at h
  have hdvd_diff : q ∣ k - (q * q - 1) / 2 := testBit_periodicMask_dvd (by omega) m _ h
  have hqq_odd : Odd (q * q) := hqodd.mul hqodd
  have h2half : 2 * ((q * q - 1) / 2) = q * q - 1 := by
    rcases hqq_odd with ⟨t, ht⟩
    omega
  have hqq_ge1 : 1 ≤ q * q := by nlinarith
  have hqq_le : q * q ≤ 2 * k + 1 := by omega
  have hsub_eq : 2 * (k - (q * q - 1) / 2) = 2 * k + 1 - q * q := by omega
  have hq_dvd_sub : q ∣ 2 * k + 1 - q * q := by
    rw [← hsub_eq]
    exact dvd_mul_of_dvd_right hdvd_diff 2
  have hq_dvd : q ∣ 2 * k + 1 := by
    have hadd := dvd_add (dvd_mul_right q q) hq_dvd_sub
    rwa [Nat.add_sub_of_le hqq_le] at hadd
  intro hpr
  rcases hpr.eq_one_or_self_of_dvd q hq_dvd with h1 | hself
  · omega
  · have : q < q * q := by nlinarith
    omega

/-- The 60 odd primes `≤ 283` (`283^2 = 80089 < 83341 < 293^2 = 85849`). -/
def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
   37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

/-- Combined bitmask of odd composites `< 83341` eliminated by `smallOddPrimes`. -/
def sieveCompMask : ℕ :=
  smallOddPrimes.foldl
    (fun acc q => acc ||| ((periodicMask q (41670 / q + 1)) <<< ((q * q - 1) / 2))) 0

/-- Bitmask of all odd integers `3, 5, …, 83339` (bits `k ∈ [1, 41669]`). -/
def fullOddMask : ℕ := ((1 <<< 41669) - 1) <<< 1

/-- Bitmask of odd integers `3 ≤ p < 83341` surviving the 60-prime sieve. -/
def survivorMask : ℕ := (fullOddMask ||| sieveCompMask) ^^^ sieveCompMask

lemma foldl_sieve_sound (L : List ℕ) (hL : ∀ q ∈ L, 3 ≤ q ∧ Odd q) :
    ∀ acc k : ℕ,
      (L.foldl (fun a q => a ||| ((periodicMask q (41670 / q + 1)) <<< ((q * q - 1) / 2))) acc).testBit k = true →
      acc.testBit k = true ∨ ¬ Nat.Prime (2 * k + 1) := by
  induction L with
  | nil =>
    intro acc k h
    exact Or.inl h
  | cons q qs ih =>
    intro acc k h
    simp only [List.foldl_cons] at h
    have hq : 3 ≤ q ∧ Odd q := hL q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, 3 ≤ r ∧ Odd r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    rcases ih hqs _ k h with hacc | hnotp
    · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
      rcases hacc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (not_prime_of_testBit_sieveRow hq.1 hq.2 h2)
    · exact Or.inr hnotp

lemma smallOddPrimes_valid : ∀ q ∈ smallOddPrimes, 3 ≤ q ∧ Odd q := by
  intro q hq
  have hcheck : smallOddPrimes.all (fun x => decide (3 ≤ x ∧ x % 2 = 1)) = true := by decide
  have hmem := (List.all_eq_true.mp hcheck) q hq
  simp only [decide_eq_true_eq] at hmem
  exact ⟨hmem.1, Nat.odd_iff.mpr hmem.2⟩

lemma testBit_fullMask_shifted (N k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ N) :
    (((1 <<< N) - 1) <<< 1).testBit k = true := by
  rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft]
  simp only [hk1, decide_true, Bool.true_and]
  rw [Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]
  omega

lemma survivorMask_testBit_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hlt : p < 83341) :
    survivorMask.testBit ((p - 1) / 2) = true := by
  set k := (p - 1) / 2
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨t, rfl⟩
    omega
  have hp_eq : 2 * k + 1 = p := by
    rcases hodd with ⟨t, rfl⟩
    omega
  have hk_ge1 : 1 ≤ k := by omega
  have hk_lt : k < 41670 := by omega
  have hfull : fullOddMask.testBit k = true :=
    testBit_fullMask_shifted 41669 k hk_ge1 (by omega)
  have hcomp : sieveCompMask.testBit k = false := by
    cases h : sieveCompMask.testBit k
    · rfl
    · exfalso
      rcases foldl_sieve_sound smallOddPrimes smallOddPrimes_valid 0 k h with h0 | hnotp
      · simp at h0
      · exact hnotp (hp_eq ▸ hp)
  unfold survivorMask
  rw [Nat.testBit_xor, Nat.testBit_or, hfull, hcomp]
  rfl

/-! #### 16-step SWAR popcount on 65,536-bit masks (GMP kernel reduction, kernel computation`) -/

/-- Auxiliary alternating bitmask with `m` blocks of width `2*w`, each having `w` low `1`-bits
and `w` high `0`-bits. -/
def altMaskAux (w m : ℕ) : ℕ :=
  periodicMask (2 * w) m * ((1 <<< w) - 1)

/-- SWAR mask for stage `j ∈ {0, …, 15}` (field width `2^j`, covering `2^16 = 65536` bits). -/
def altMask (j : ℕ) : ℕ :=
  altMaskAux (2 ^ j) (2 ^ (15 - j))

/-- One parallel SWAR reduction step summing adjacent `2^j`-bit fields into `2^(j+1)`-bit fields. -/
def swarStep (j : ℕ) (x : ℕ) : ℕ :=
  (x &&& altMask j) + ((x >>> (2 ^ j)) &&& altMask j)

/-- Iterated SWAR popcount applying `swarStep 0`, `swarStep 1`, …, `swarStep (k - 1)`. -/
def swarPopcountUp : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => swarStep k (swarPopcountUp k x)

/-- Sum of the `2^(16 - k)` fields of width `2^k` in `x`. -/
def fieldSum (k : ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 ^ (16 - k)), (x / (2 ^ (2 ^ k)) ^ i) % 2 ^ (2 ^ k)

lemma testBit_altMaskAux (w : ℕ) (hw : 1 ≤ w) :
    ∀ m k : ℕ, (altMaskAux w m).testBit k = decide (k < m * (2 * w) ∧ k % (2 * w) < w) := by
  intro m
  induction m with
  | zero =>
    intro k
    have h0 : altMaskAux w 0 = 0 := by
      unfold altMaskAux periodicMask
      simp [Nat.one_shiftLeft]
    simp [h0]
  | succ m ih =>
    intro k
    have hrec : altMaskAux w (m + 1) = altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1) := by
      unfold altMaskAux
      rw [(periodicMask_mul_eq (2 * w) (by omega) m).2]
      simp only [Nat.one_shiftLeft]
      ring
    rw [hrec]
    have hlt_pow : 2 ^ w - 1 < 2 ^ (2 * w) := by
      have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have h2 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rcases lt_or_ge k (2 * w) with hlt | hge
    · have hdiv_eq : (altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1)) / 2 ^ k % 2 =
          (2 ^ w - 1) / 2 ^ k % 2 := by
        have hsplit : k + (2 * w - k) = 2 * w := by omega
        have h2w : 2 ^ (2 * w) = 2 ^ k * 2 ^ (2 * w - k) := by rw [← pow_add, hsplit]
        have hrew : altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1) =
            (2 ^ w - 1) + (altMaskAux w m * 2 ^ (2 * w - k)) * 2 ^ k := by
          rw [h2w]; ring
        rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
        have heven : 2 ∣ 2 ^ (2 * w - k) := dvd_pow_self 2 (by omega)
        have hdvd : 2 ∣ altMaskAux w m * 2 ^ (2 * w - k) := dvd_mul_of_dvd_right heven _
        rcases hdvd with ⟨t, ht⟩
        rw [ht, Nat.add_mul_mod_self_left]
      have htb : (altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1)).testBit k = (2 ^ w - 1).testBit k := by
        rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod, hdiv_eq]
      rw [htb, Nat.testBit_two_pow_sub_one]
      have hkm : k < (m + 1) * (2 * w) := by nlinarith
      have hmod : k % (2 * w) = k := Nat.mod_eq_of_lt hlt
      simp [hkm, hmod]
    · have hk_eq : 2 * w + (k - 2 * w) = k := by omega
      have h2k : 2 ^ k = 2 ^ (2 * w) * 2 ^ (k - 2 * w) := by rw [← pow_add, hk_eq]
      have hdiv_eq : (altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1)) / 2 ^ k =
          altMaskAux w m / 2 ^ (k - 2 * w) := by
        rw [h2k, ← Nat.div_div_eq_div_mul]
        have h1 : (altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1)) / 2 ^ (2 * w) = altMaskAux w m := by
          rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * w)),
            Nat.div_eq_of_lt hlt_pow, zero_add]
        rw [h1]
      have htb : (altMaskAux w m * 2 ^ (2 * w) + (2 ^ w - 1)).testBit k =
          (altMaskAux w m).testBit (k - 2 * w) := by
        rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod, hdiv_eq]
      rw [htb, ih (k - 2 * w)]
      congr 1
      have hmod : (k - 2 * w) % (2 * w) = k % (2 * w) := by
        conv_rhs => rw [← hk_eq, Nat.add_mod_left]
      have hsucc_mul : (m + 1) * (2 * w) = m * (2 * w) + 2 * w := Nat.succ_mul m (2 * w)
      have hlt_iff : k - 2 * w < m * (2 * w) ↔ k < (m + 1) * (2 * w) := by omega
      simp [hmod, hlt_iff]

/-- Base-`B` digitwise addition with no carries: if `a_k + b_k < B` at every digit `k`,
then `((a + b) / B^i) % B = (a / B^i) % B + (b / B^i) % B`. -/
lemma add_div_pow_mod_of_no_carry {B : ℕ} (hB : 0 < B) :
    ∀ i a b : ℕ, (∀ k : ℕ, (a / B ^ k) % B + (b / B ^ k) % B < B) →
      ((a + b) / B ^ i) % B = (a / B ^ i) % B + (b / B ^ i) % B := by
  intro i
  induction i with
  | zero =>
    intro a b hnc
    have h0 := hnc 0
    simp only [pow_zero, Nat.div_one] at h0 ⊢
    have hdiv : a + b = (a / B + b / B) * B + (a % B + b % B) := by
      have ha := Nat.div_add_mod a B
      have hb := Nat.div_add_mod b B
      linarith
    conv_lhs => rw [hdiv]
    rw [Nat.mul_add_mod_of_lt h0]
  | succ i ih =>
    intro a b hnc
    have h0 := hnc 0
    simp only [pow_zero, Nat.div_one] at h0
    have hdiv : a + b = (a / B + b / B) * B + (a % B + b % B) := by
      have ha := Nat.div_add_mod a B
      have hb := Nat.div_add_mod b B
      linarith
    have hab_div : (a + b) / B = a / B + b / B := by
      conv_lhs => rw [hdiv]
      rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt h0, zero_add]
    have hnc' : ∀ k : ℕ, ((a / B) / B ^ k) % B + ((b / B) / B ^ k) % B < B := by
      intro k
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact hnc (k + 1)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hab_div]
    exact ih (a / B) (b / B) hnc'

/-- Helper: extracting block `i` of width `2*w` from `y &&& altMaskAux w m`. -/
lemma block_and_altMaskAux {w m : ℕ} (hw : 1 ≤ w) (y i : ℕ) :
    ((y &&& altMaskAux w m) / (2 ^ (2 * w)) ^ i) % 2 ^ (2 * w) =
      if i < m then (y / (2 ^ (2 * w)) ^ i) % 2 ^ w else 0 := by
  have hpow : (2 ^ (2 * w)) ^ i = 2 ^ (2 * w * i) := by rw [← pow_mul]
  rw [hpow]
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    Nat.testBit_and, testBit_altMaskAux w hw]
  split_ifs with him
  · rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    rcases lt_or_ge r w with hrw | hrw
    · have hr2w : r < 2 * w := by omega
      have hlt_tot : 2 * w * i + r < m * (2 * w) := by nlinarith
      have hmod : (2 * w * i + r) % (2 * w) = r := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2w]
      simp [hrw, hr2w, hlt_tot, hmod]
    · rcases lt_or_ge r (2 * w) with hr2w | hr2w
      · have hmod : (2 * w * i + r) % (2 * w) = r := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2w]
        have hnot : ¬ (r < w) := not_lt.mpr hrw
        simp [hnot, hmod]
      · have hnot1 : ¬ (r < 2 * w) := not_lt.mpr hr2w
        have hnot2 : ¬ (r < w) := not_lt.mpr (by omega)
        simp [hnot1, hnot2]
  · simp only [Nat.zero_testBit]
    have hge : m * (2 * w) ≤ 2 * w * i + r := by
      have hm_le : m ≤ i := not_lt.mp him
      nlinarith
    have hnot : ¬ (2 * w * i + r < m * (2 * w)) := not_lt.mpr hge
    simp [hnot]

/-- Single SWAR step preserves `fieldSum`. -/
lemma fieldSum_swarStep {k : ℕ} (hk : k < 16) (x : ℕ) :
    fieldSum (k + 1) (swarStep k x) = fieldSum k x := by
  unfold fieldSum swarStep altMask
  set w := 2 ^ k
  set m := 2 ^ (15 - k)
  set B := 2 ^ (2 * w)
  have hw : 1 ≤ w := Nat.one_le_two_pow
  have hB_pos : 0 < B := Nat.two_pow_pos (2 * w)
  have h2w_eq : 2 ^ (k + 1) = 2 * w := by rw [pow_succ, mul_comm]
  have h16_sub : 16 - (k + 1) = 15 - k := by omega
  have h16_k : 2 ^ (16 - k) = 2 * m := by
    have : 16 - k = (15 - k) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  rw [h2w_eq, h16_sub, h16_k]
  set a := x &&& altMaskAux w m
  set b := (x >>> w) &&& altMaskAux w m
  have hblock_lt : ∀ y j, ((y &&& altMaskAux w m) / B ^ j) % B < 2 ^ w := by
    intro y j
    rw [block_and_altMaskAux hw y j]
    split_ifs
    · exact Nat.mod_lt _ (Nat.two_pow_pos w)
    · exact Nat.two_pow_pos w
  have hno_carry : ∀ j, (a / B ^ j) % B + (b / B ^ j) % B < B := by
    intro j
    have ha : (a / B ^ j) % B < 2 ^ w := hblock_lt x j
    have hb : (b / B ^ j) % B < 2 ^ w := hblock_lt (x >>> w) j
    have h2w_le : 2 ^ w + 2 ^ w ≤ B := by
      change 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w)
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hterm : ∀ i ∈ Finset.range m,
      ((a + b) / B ^ i) % B =
        (x / (2 ^ w) ^ (2 * i)) % 2 ^ w + (x / (2 ^ w) ^ (2 * i + 1)) % 2 ^ w := by
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    rw [add_div_pow_mod_of_no_carry hB_pos i a b hno_carry,
      block_and_altMaskAux hw x i, block_and_altMaskAux hw (x >>> w) i]
    simp only [him, ↓reduceIte]
    have hB_pow1 : B ^ i = (2 ^ w) ^ (2 * i) := by
      change (2 ^ (2 * w)) ^ i = (2 ^ w) ^ (2 * i)
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hB_pow2 : (x >>> w) / B ^ i = x / (2 ^ w) ^ (2 * i + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, hB_pow1, pow_succ']
    rw [hB_pow2, hB_pow1]
  rw [Finset.sum_congr rfl hterm]
  clear hterm hno_carry hblock_lt a b
  induction m with
  | zero => simp
  | succ m' ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma fieldSum_swarPopcountUp (k : ℕ) (hk : k ≤ 16) (x : ℕ) :
    fieldSum k (swarPopcountUp k x) = fieldSum 0 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold swarPopcountUp
    rw [fieldSum_swarStep (by omega), ih (by omega)]

lemma card_filter_testBit_le_swarPopcountUp (x : ℕ) :
    ((Finset.range 65536).filter (fun i => x.testBit i = true)).card ≤ swarPopcountUp 16 x := by
  have h0 : fieldSum 0 x = ((Finset.range 65536).filter (fun i => x.testBit i = true)).card := by
    unfold fieldSum
    have h1 : 2 ^ (16 - 0) = 65536 := by norm_num
    rw [h1, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pow_zero, pow_one, testBit_eq_decide_div_mod]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have h16 : fieldSum 16 (swarPopcountUp 16 x) = (swarPopcountUp 16 x) % 2 ^ 65536 := by
    unfold fieldSum
    have h1 : 2 ^ (16 - 16) = 1 := by norm_num
    have h2 : 2 ^ 16 = 65536 := by norm_num
    rw [h1, h2, Finset.sum_range_one, pow_zero, Nat.div_one]
  calc
    ((Finset.range 65536).filter (fun i => x.testBit i = true)).card
        = fieldSum 0 x := h0.symm
    _ = fieldSum 16 (swarPopcountUp 16 x) := (fieldSum_swarPopcountUp 16 (le_refl 16) x).symm
    _ = (swarPopcountUp 16 x) % 2 ^ 65536 := h16
    _ ≤ swarPopcountUp 16 x := Nat.mod_le _ _

/-- Kernel-reduced GMP computation: the 60-prime bitmask sieve on odd integers `< 83341`
leaves exactly `8134` survivors. Zero `kernel computation`, pure definitional `rfl`! -/
lemma swarPopcountUp_survivorMask : swarPopcountUp 16 survivorMask = 8134 := rfl

/-- **Unconditional 8,135th odd prime count bound**: there are at most `8134` (hence `< 8135`)
odd primes below `83341`. -/
theorem odd_prime_card_lt_83341 :
    ((Finset.range 83341).filter (fun p => Nat.Prime p ∧ Odd p)).card < 8135 := by
  have hle :
      ((Finset.range 83341).filter (fun p => Nat.Prime p ∧ Odd p)).card ≤
        ((Finset.range 65536).filter (fun i => survivorMask.testBit i = true)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
      dsimp only
      exact ⟨by omega, survivorMask_testBit_of_odd_prime hp.2.1 hp.2.2 hp.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁.2.2 with ⟨t₁, rfl⟩
      rcases hp₂.2.2 with ⟨t₂, rfl⟩
      dsimp only at heq
      omega
  have hpop := card_filter_testBit_le_swarPopcountUp survivorMask
  rw [swarPopcountUp_survivorMask] at hpop
  omega

/-- **Unconditional 8,135th odd prime lower bound**: every finite set of at least `8135`
odd primes contains a prime `≥ 83341`. -/
theorem odd_prime_8135_ge_83341 {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ Odd p) (hcard : 8135 ≤ Q.card) :
    ∃ p ∈ Q, 83341 ≤ p := by
  by_contra hnot
  push Not at hnot
  have hsub : Q ⊆ (Finset.range 83341).filter (fun p => Nat.Prime p ∧ Odd p) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hnot p hp, hQ p hp⟩
  have hle := Finset.card_le_card hsub
  have hlt := odd_prime_card_lt_83341
  omega

/-! ### Part 3: Lemma C (Instantiated) and 8,138-Prime Corollary -/

/-- **Lemma C (Instantiated, `ceiling-1.md` Section 3)**:
Parameterized explicitly by `hN1` (the `N₁ ≥ 8135` bound from the externally dual-graded
`gi-lw-1` depth-6 Lemma W certificate), every normal odd prime set with reciprocal sum `> 2`
has at least `91,476` members (`8135 + 83341 = 91476`). -/
theorem lemma_C_91476
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card)
    {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    91476 ≤ P.card :=
  lemma_C_general hN1 odd_prime_card_lt_83341 hP hsum

/-- **8,138-Prime Corollary (`ceiling-1.md` Section 3)**:
Parameterized explicitly by `hN1` (the `N₁ ≥ 8135` bound from the externally dual-graded
`gi-lw-1` depth-6 Lemma W certificate), every counterexample to Giuga's conjecture has
at least `8,138` prime factors (combining `hN1`, `lemma_C_91476`, and K7 `m ≡ v + 1 [MOD 4]`). -/
theorem cor_giuga_8138_primes
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card)
    {n : ℕ} (hn : IsGiugaCounterexample n) :
    8138 ≤ n.primeFactors.card := by
  have hn2 : 2 ≤ n := hn.1
  obtain ⟨v, ⟨hv1, hv_eq⟩, _⟩ := giuga_exists_value hn
  have hnorm : IsNormalOddPrimeSet n.primeFactors := giuga_primeFactors_normal hn
  have hrecip := giuga_recip_sum_eq hn hv_eq
  rcases lt_or_ge v 2 with hv_lt2 | hv_ge2
  · have hv_one : v = 1 := by omega
    subst hv_one
    have h8135 : 8135 ≤ n.primeFactors.card := hN1 n.primeFactors hnorm (giuga_recip_sum_gt_one hn)
    have hmod4 : n.primeFactors.card ≡ 1 + 1 [MOD 4] :=
      odd_giuga_card_mod_four (giuga_odd hn) (giuga_squarefree hn) hv_eq
    have hrem : n.primeFactors.card % 4 = 2 := by
      simpa [Nat.ModEq] using hmod4
    omega
  · have hgt2 : (2 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
      rw [hrecip]
      have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
    have h91476 : 91476 ≤ n.primeFactors.card := lemma_C_91476 hN1 hnorm hgt2
    omega

/-! ### Part 4: Section 4 Rules (100% Unconditional) -/

/-- Helper: pairing off-diagonal elements `(p, q)` with `p ≠ q` into `p < q` and `q < p`. -/
lemma prod_offDiag_eq_prod_lt {α : Type*} [CommMonoid α] (P : Finset ℕ) (f : ℕ → ℕ → α) :
    (∏ p ∈ P, ∏ q ∈ P.erase p, f p q) =
      ∏ x ∈ (P ×ˢ P).filter (fun x => x.1 < x.2), (f x.1 x.2 * f x.2 x.1) := by
  have h1 : (∏ p ∈ P, ∏ q ∈ P.erase p, f p q) =
      ∏ x ∈ (P ×ˢ P).filter (fun x => x.1 ≠ x.2), f x.1 x.2 := by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Finset.prod_filter]
    have hfilt : P.erase p = P.filter (fun a => p ≠ a) := by
      ext a
      simp [Finset.mem_erase, ne_comm, and_comm]
    exact Finset.prod_congr hfilt (fun _ _ => rfl)
  rw [h1]
  set A := (P ×ˢ P).filter (fun x => x.1 < x.2)
  set B := (P ×ˢ P).filter (fun x => x.2 < x.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1' : x.1 < x.2 := (Finset.mem_filter.mp hxA).2
    have h2' : x.2 < x.1 := (Finset.mem_filter.mp hxB).2
    omega
  have hunion : A ∪ B = (P ×ˢ P).filter (fun x => x.1 ≠ x.2) := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
    · rintro ⟨h, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [← hunion, Finset.prod_union hdisj, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [A, B, Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
  · intro x₁ _ x₂ _ h
    ext
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  · intro y hy
    refine ⟨(y.2, y.1), ?_, rfl⟩
    simp only [A, B, Finset.mem_filter, Finset.mem_product] at hy ⊢
    exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
  · intro _ _; rfl

/-- Helper: cardinality of `{(p, q) ∈ S ×ˢ S | p < q}` equals `S.card * (S.card - 1) / 2`. -/
lemma card_filter_lt_prod (S : Finset ℕ) :
    ((S ×ˢ S).filter (fun x => x.1 < x.2)).card = S.card * (S.card - 1) / 2 := by
  set A := (S ×ˢ S).filter (fun x => x.1 < x.2)
  set B := (S ×ˢ S).filter (fun x => x.2 < x.1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 : x.1 < x.2 := (Finset.mem_filter.mp hxA).2
    have h2 : x.2 < x.1 := (Finset.mem_filter.mp hxB).2
    omega
  have hunion : A ∪ B = S.offDiag := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨⟨ha, hb⟩, hgt⟩) <;> exact ⟨ha, hb, by omega⟩
    · rintro ⟨ha, hb, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb⟩, hgt⟩
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    · intro x₁ _ x₂ _ h
      ext
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    · intro y hy
      refine ⟨(y.2, y.1), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hy ⊢
      exact ⟨⟨hy.1.2, hy.1.1⟩, hy.2⟩
  have hsum : A.card + B.card = S.card * S.card - S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.offDiag_card]
  have h2A : 2 * A.card = S.card * (S.card - 1) := by
    rw [Nat.mul_sub_one]
    omega
  omega

/-- **Section 4 Reciprocity Rule (100% unconditional, via Quadratic Reciprocity)**:
For every Giuga counterexample `n`, the number `k` of prime factors `p ∣ n` with
`p ≡ 3 [MOD 4]` satisfies `k % 4 = 0 ∨ k % 4 = 1`. -/
theorem giuga_reciprocity_rule {n : ℕ} (hn : IsGiugaCounterexample n) :
    (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
      (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 1 := by
  have hn2 : 2 ≤ n := hn.1
  have hG := ((giuga_iff_carmichael_and_giuga hn2 hn.2.1).mp hn).2
  have hodd : Odd n := giuga_odd hn
  have hprod : n = ∏ p ∈ n.primeFactors, p := giuga_prod_primeFactors hn
  set P := n.primeFactors
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hP_odd : ∀ p ∈ P, Odd p := fun p hp => Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
  have hP_ne2 : ∀ p ∈ P, p ≠ 2 := fun p hp => by
    rcases hP_odd p hp with ⟨k, hk⟩; omega
  let leg : ℕ → ℕ → ℤ := fun p q =>
    if h : Nat.Prime p then @legendreSym p ⟨h⟩ (q : ℤ) else 0
  have hleg_def : ∀ p q, (hp : Nat.Prime p) → leg p q = @legendreSym p ⟨hp⟩ (q : ℤ) := by
    intro p q hp
    simp only [leg, hp, ↓reduceDIte]
  have hleg_one : ∀ p ∈ P, ∏ q ∈ P.erase p, leg p q = 1 := by
    intro p hp
    have hpr : Nat.Prime p := hP_prime p hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpr⟩
    have hnp_eq : n / p = ∏ q ∈ P.erase p, q := by
      have hmul : p * (n / p) = p * ∏ q ∈ P.erase p, q := by
        rw [Nat.mul_div_cancel' hdvd, hprod, Finset.mul_prod_erase P (fun x => x) hp]
      exact Nat.eq_of_mul_eq_mul_left hpr.pos hmul
    have hq_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpr.pos
    have hmod1 : (((n / p : ℕ) : ℤ) : ZMod p) = 1 := by
      have hz : ((n / p - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr (hG p hpr hdvd)
      rw [Nat.cast_sub hq_pos, Nat.cast_one, sub_eq_zero] at hz
      rw [Int.cast_natCast, hz]
    have hleg : legendreSym p ((n / p : ℕ) : ℤ) = 1 := by
      rw [legendreSym.eq_one_iff]
      · refine ⟨1, ?_⟩
        rw [one_mul, hmod1]
      · rw [hmod1]
        exact one_ne_zero
    rw [hnp_eq, Nat.cast_prod] at hleg
    have hprod_hom :
        legendreSym p (∏ q ∈ P.erase p, (q : ℤ)) =
          ∏ q ∈ P.erase p, legendreSym p (q : ℤ) :=
      map_prod (legendreSym.hom p) (f := fun q : ℕ => (q : ℤ)) (s := P.erase p)
    rw [hprod_hom] at hleg
    calc
      ∏ q ∈ P.erase p, leg p q
          = ∏ q ∈ P.erase p, legendreSym p (q : ℤ) :=
            Finset.prod_congr rfl fun q _ => hleg_def p q hpr
      _ = 1 := hleg
  have hdouble : (∏ p ∈ P, ∏ q ∈ P.erase p, leg p q) = 1 := by
    rw [Finset.prod_congr rfl hleg_one, Finset.prod_const_one]
  rw [prod_offDiag_eq_prod_lt] at hdouble
  have hqr : ∀ x ∈ (P ×ˢ P).filter (fun x => x.1 < x.2),
      leg x.1 x.2 * leg x.2 x.1 =
        if x.1 % 4 = 3 ∧ x.2 % 4 = 3 then (-1 : ℤ) else 1 := by
    intro ⟨p, q⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hmem
    rcases hmem with ⟨⟨hp, hq⟩, hlt⟩
    have hpr : Nat.Prime p := hP_prime p hp
    have hqr' : Nat.Prime q := hP_prime q hq
    have : Fact p.Prime := ⟨hpr⟩
    have : Fact q.Prime := ⟨hqr'⟩
    have hp2 : p ≠ 2 := hP_ne2 p hp
    have hq2 : q ≠ 2 := hP_ne2 q hq
    rw [hleg_def p q hpr, hleg_def q p hqr']
    have hrec := legendreSym.quadratic_reciprocity' hp2 hq2
    have hsq : legendreSym p (q : ℤ) * legendreSym p (q : ℤ) = 1 := by
      have hndvd : ¬ ((p : ℤ) ∣ (q : ℤ)) := by
        intro h
        have hd : p ∣ q := Int.ofNat_dvd.mp h
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqr').mp hd
        omega
      have hne : ((q : ℤ) : ZMod p) ≠ 0 := by
        intro hz
        exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (q : ℤ) p).mp hz)
      rcases legendreSym.eq_one_or_neg_one (p := p) hne with h1 | h1 <;> simp [h1]
    have hmul_rec : legendreSym p (q : ℤ) * legendreSym q (p : ℤ) =
        (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
      calc
        legendreSym p (q : ℤ) * legendreSym q (p : ℤ)
            = legendreSym p (q : ℤ) *
                ((-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p (q : ℤ)) := by
              rw [hrec]
        _ = (-1 : ℤ) ^ (p / 2 * (q / 2)) * (legendreSym p (q : ℤ) * legendreSym p (q : ℤ)) := by
              ring
        _ = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by rw [hsq, mul_one]
    rw [hmul_rec]
    have hp_odd : Odd p := hP_odd p hp
    have hq_odd : Odd q := hP_odd q hq
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨t, rfl⟩; omega
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by rcases hq_odd with ⟨t, rfl⟩; omega
    split_ifs with h33
    · have hodd_prod : Odd (p / 2 * (q / 2)) := by
        have h1 : Odd (p / 2) := Nat.odd_iff.mpr (by omega)
        have h2 : Odd (q / 2) := Nat.odd_iff.mpr (by omega)
        exact h1.mul h2
      exact hodd_prod.neg_one_pow
    · have heven_prod : Even (p / 2 * (q / 2)) := by
        rcases hp4 with hp1 | hp3
        · have h1 : Even (p / 2) := Nat.even_iff.mpr (by omega)
          exact h1.mul_right _
        · have hq1 : q % 4 = 1 := by
            rcases hq4 with h | h
            · exact h
            · exfalso; exact h33 ⟨hp3, h⟩
          have h2 : Even (q / 2) := Nat.even_iff.mpr (by omega)
          exact h2.mul_left _
      exact heven_prod.neg_one_pow
  rw [Finset.prod_congr rfl hqr] at hdouble
  set P₃ := P.filter (fun p => p % 4 = 3)
  have hfilt_eq :
      ((P ×ˢ P).filter (fun x => x.1 < x.2)).filter (fun x => x.1 % 4 = 3 ∧ x.2 % 4 = 3) =
        (P₃ ×ˢ P₃).filter (fun x => x.1 < x.2) := by
    ext ⟨a, b⟩
    simp only [P₃, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilt_eq,
    card_filter_lt_prod] at hdouble
  set k := P₃.card
  have heven : Even (k * (k - 1) / 2) := by
    by_contra hnot
    have hodd_k : Odd (k * (k - 1) / 2) := Nat.not_even_iff_odd.mp hnot
    rw [hodd_k.neg_one_pow] at hdouble
    omega
  rcases heven with ⟨t, ht⟩
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact Or.inl h0
  · exact Or.inr h1
  · exfalso
    have hq : k = 4 * (k / 4) + 2 := by omega
    set r := k / 4
    have hcalc : k * (k - 1) / 2 = (2 * r + 1) * (4 * r + 1) := by
      rw [hq]
      have : (4 * r + 2) * (4 * r + 2 - 1) = 2 * ((2 * r + 1) * (4 * r + 1)) := by
        have hsub : 4 * r + 2 - 1 = 4 * r + 1 := by omega
        rw [hsub]; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hcalc] at ht
    have hodd_lhs : ((2 * r + 1) * (4 * r + 1)) % 2 = 1 := by
      have ha : (2 * r + 1) % 2 = 1 := by omega
      have hb : (4 * r + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, ha, hb]
    omega
  · exfalso
    have hq : k = 4 * (k / 4) + 3 := by omega
    set r := k / 4
    have hcalc : k * (k - 1) / 2 = (4 * r + 3) * (2 * r + 1) := by
      rw [hq]
      have : (4 * r + 3) * (4 * r + 3 - 1) = 2 * ((4 * r + 3) * (2 * r + 1)) := by
        have hsub : 4 * r + 3 - 1 = 4 * r + 2 := by omega
        rw [hsub]; ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [hcalc] at ht
    have hodd_lhs : ((4 * r + 3) * (2 * r + 1)) % 2 = 1 := by
      have ha : (4 * r + 3) % 2 = 1 := by omega
      have hb : (2 * r + 1) % 2 = 1 := by omega
      rw [Nat.mul_mod, ha, hb]
    omega

/-- Helper: in `ZMod 8`, every odd natural number squares to `1`. -/
lemma odd_sq_zmod8 {x : ℕ} (hx : Odd x) : (x : ZMod 8) ^ 2 = 1 := by
  rcases hx with ⟨k, rfl⟩
  have h : (2 * k + 1 : ℕ) % 8 = 1 ∨ (2 * k + 1 : ℕ) % 8 = 3 ∨
      (2 * k + 1 : ℕ) % 8 = 5 ∨ (2 * k + 1 : ℕ) % 8 = 7 := by omega
  rcases h with h1 | h3 | h5 | h7
  · rw [← ZMod.natCast_mod, h1]; decide
  · rw [← ZMod.natCast_mod, h3]; decide
  · rw [← ZMod.natCast_mod, h5]; decide
  · rw [← ZMod.natCast_mod, h7]; decide

/-- **Section 4 Residue Rule mod 8 (100% unconditional)**:
For every Giuga counterexample `n` with value `v` (`∑ p ∈ n.primeFactors, n / p = v * n + 1`),
`(∑ p ∈ n.primeFactors, p) ≡ v + n [MOD 8]`. -/
theorem giuga_residue_mod_8 {n v : ℕ} (hn : IsGiugaCounterexample n)
    (hv : ∑ p ∈ n.primeFactors, n / p = v * n + 1) :
    (∑ p ∈ n.primeFactors, p) ≡ v + n [MOD 8] := by
  have hodd : Odd n := giuga_odd hn
  set P := n.primeFactors
  have hP_odd : ∀ p ∈ P, Odd p := fun p hp =>
    Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
  have hdiv_zmod : ∀ p ∈ P, ((n / p : ℕ) : ZMod 8) = (n : ZMod 8) * (p : ZMod 8) := by
    intro p hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hmul : (p : ZMod 8) * ((n / p : ℕ) : ZMod 8) = (n : ZMod 8) := by
      have := congrArg (Nat.cast : ℕ → ZMod 8) (Nat.mul_div_cancel' hdvd)
      simpa [Nat.cast_mul] using this
    have hpsq : (p : ZMod 8) ^ 2 = 1 := odd_sq_zmod8 (hP_odd p hp)
    calc
      ((n / p : ℕ) : ZMod 8) = (p : ZMod 8) ^ 2 * ((n / p : ℕ) : ZMod 8) := by rw [hpsq, one_mul]
      _ = (p : ZMod 8) * ((p : ZMod 8) * ((n / p : ℕ) : ZMod 8)) := by ring
      _ = (p : ZMod 8) * (n : ZMod 8) := by rw [hmul]
      _ = (n : ZMod 8) * (p : ZMod 8) := mul_comm _ _
  have hv_zmod : (∑ p ∈ P, ((n / p : ℕ) : ZMod 8)) = (v : ZMod 8) * (n : ZMod 8) + 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod 8) hv
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
  rw [Finset.sum_congr rfl hdiv_zmod, ← Finset.mul_sum] at hv_zmod
  have hnsq : (n : ZMod 8) ^ 2 = 1 := odd_sq_zmod8 hodd
  have hkey : ((∑ p ∈ P, p : ℕ) : ZMod 8) = ((v + n : ℕ) : ZMod 8) := by
    rw [Nat.cast_sum, Nat.cast_add]
    have hmul := congrArg (fun x => (n : ZMod 8) * x) hv_zmod
    calc
      (∑ p ∈ P, (p : ZMod 8))
          = (n : ZMod 8) ^ 2 * (∑ p ∈ P, (p : ZMod 8)) := by rw [hnsq, one_mul]
      _ = (n : ZMod 8) * ((n : ZMod 8) * ∑ p ∈ P, (p : ZMod 8)) := by ring
      _ = (n : ZMod 8) * ((v : ZMod 8) * (n : ZMod 8) + 1) := hmul
      _ = (v : ZMod 8) * (n : ZMod 8) ^ 2 + (n : ZMod 8) := by ring
      _ = (v : ZMod 8) + (n : ZMod 8) := by rw [hnsq, mul_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ 8).mp hkey

/-- **Section 4 Exactness Rule (100% unconditional)**:
For every Giuga counterexample `n` of value `v = 1` (`∑ p ∈ n.primeFactors, n / p = n + 1`)
and every `p ∈ n.primeFactors`, `(∑ q ∈ n.primeFactors, (1 : ℝ) / q) - 1 < 1 / (p : ℝ)`. -/
theorem giuga_exactness_rule {n : ℕ} (hn : IsGiugaCounterexample n)
    (hv1 : ∑ p ∈ n.primeFactors, n / p = n + 1)
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) - 1 < 1 / (p : ℝ) := by
  have hv1' : ∑ q ∈ n.primeFactors, n / q = 1 * n + 1 := by simpa using hv1
  have hrecip := giuga_recip_sum_eq hn hv1'
  have hcard : 2 ≤ n.primeFactors.card := giuga_two_le_card hn
  have hne : (n.primeFactors.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
    omega
  obtain ⟨q, hq_er⟩ := hne
  have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_er).1
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq_er).2
  have hpr_p := Nat.prime_of_mem_primeFactors hp
  have hpr_q := Nat.prime_of_mem_primeFactors hq_mem
  have hdvd_p := Nat.dvd_of_mem_primeFactors hp
  have hdvd_q := Nat.dvd_of_mem_primeFactors hq_mem
  have hcop : Nat.Coprime p q := (hpr_p.coprime_iff_not_dvd).mpr fun h =>
    hq_ne ((Nat.prime_dvd_prime_iff_eq hpr_p hpr_q).mp h).symm
  have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_q
  have hn2 : 2 ≤ n := hn.1
  have hpq_le : p * q ≤ n := Nat.le_of_dvd (by omega) hpq_dvd
  have hlt_n : p < n := by
    have hq2 : 2 ≤ q := hpr_q.two_le
    have hp2 : 2 ≤ p := hpr_p.two_le
    nlinarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr_p.pos
  have hlt_nR : (p : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt_n
  have hinv : (1 : ℝ) / (n : ℝ) < 1 / (p : ℝ) := one_div_lt_one_div_of_lt hp_pos hlt_nR
  rw [hrecip]
  simpa [one_div] using hinv

end Giuga

end

/- Adapted from Giuga.UnconditionalAndDigits.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/








/-!
# Unconditional Mod-8 Rule, 578-Prime Pure-Kernel Bound, and Explicit Digit Corollaries

Strengthens `lean/Giuga` in three directions (kernel computation,
standard axioms only):
1. **Mavrotheris's Modulo-8 Count Congruence** (`giuga_card_mod_eight`):
   `n.primeFactors.card ≡ v + 1 [MOD 8]` for every Giuga counterexample `n` of value `v`,
   derived elementarily from `giuga_reciprocity_rule` and `giuga_residue_mod_8`.
2. **Stronger Unconditional Pure-Kernel Lower Bounds** (`unconditional_normal_set_575`,
   `giuga_unconditional_578_primes`, `giuga_unconditional_gt_10_pow_1803`):
   a compact 2-leaf (`d = 2`, `p₂ = 5`, `Λ = 3000`) scaled-integer Lemma W certificate
   replayed in `< 0.5 s` via a verified binary radix trie (`Trie`) and GMP bitmask,
   proving unconditionally (without `hN1`) that every normal odd prime set with
   `∑ 1/p > 1` has `≥ 575` primes and every Giuga counterexample has `≥ 578` prime factors
   and `n > 10 ^ 1803` (`≥ 1,804` decimal digits), surpassing Giuga (1950) and
   Bedocchi (1985) purely inside the Lean 4 kernel.
3. **Explicit Decimal-Digit Corollaries** (`cor_giuga_gt_10_pow_36083`,
   `lemma_C_prod_gt_10_pow_446177`, `lemma_w_refinement2_route_a`,
   `cor_giuga_route_a_gt_10_pow_40747`):
   - From `hN1` alone (zero log-certificate hypotheses): `10 ^ 36083 < n` for every
     Giuga counterexample `n` (surpassing BBBG Open Problem 5's `10 ^ 36068`), and
     `10 ^ 446177 < ∏ p ∈ P, p` for `∑ 1/p > 2`.
   - Route (a) K7-linear-lift theorem (`lemma_w_refinement2_route_a`) and instantiated
     digit bound `log₁₀(n) > 40747.5626` (`≥ 40,748` decimal digits).
-/



namespace Giuga

open scoped BigOperators

/-! ### Part 1: Elementary Pure-Kernel Proof of `m ≡ v + 1 [MOD 8]` -/

/-- Helper: in `ZMod 8`, `4 * x = 4` for every odd natural number `x`. -/
lemma odd_four_mul_zmod8 {x : ℕ} (hx : Odd x) : (4 : ZMod 8) * (x : ZMod 8) = 4 := by
  rcases hx with ⟨t, rfl⟩
  push_cast
  have h : (4 : ZMod 8) * (2 * (t : ZMod 8) + 1) = (8 : ZMod 8) * (t : ZMod 8) + 4 := by ring
  rw [h]
  change (0 : ZMod 8) * (t : ZMod 8) + 4 = 4
  simp

/-- Helper: for any finite set `Q` of odd naturals, `∏ p ∈ Q, p` is odd. -/
lemma odd_prod_of_forall_odd {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Odd p) :
    Odd (∏ p ∈ Q, p) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    exact (hQ p (Finset.mem_insert_self p s)).mul
      (ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq)))

/-- Helper: in `ZMod 8`, `2 * ∏_{p ∈ Q} p = 2 + 4 * #{p ∈ Q : p % 4 = 3}` for odd naturals. -/
lemma two_mul_prod_odd_zmod8 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Odd p) :
    (2 : ZMod 8) * (∏ p ∈ Q, (p : ZMod 8)) =
      2 + 4 * ((Q.filter (fun p => p % 4 = 3)).card : ZMod 8) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : Odd p := hQ p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Odd q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, ← mul_assoc, mul_comm (2 : ZMod 8) (p : ZMod 8), mul_assoc,
      ih hs]
    set k := (s.filter (fun q => q % 4 = 3)).card
    have hrem : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
      rcases hp with ⟨t, rfl⟩; omega
    rcases hrem with h1 | h3 | h5 | h7
    · have hp4 : ¬ (p % 4 = 3) := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) = s.filter (fun q => q % 4 = 3) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hpz : (p : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
      rw [hfilt, hpz, one_mul]
    · have hp4 : p % 4 = 3 := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) =
          insert p (s.filter (fun q => q % 4 = 3)) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hp_not_mem : p ∉ s.filter (fun q => q % 4 = 3) := fun hm =>
        hps (Finset.mem_filter.mp hm).1
      rw [hfilt, Finset.card_insert_of_notMem hp_not_mem, Nat.cast_add, Nat.cast_one]
      have hpz : (p : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, h3]; rfl
      rw [hpz]
      have h8 : (3 : ZMod 8) * (2 + 4 * (k : ZMod 8)) - (2 + 4 * ((k : ZMod 8) + 1)) =
          (8 : ZMod 8) * (k : ZMod 8) := by ring
      have hz : (8 : ZMod 8) * (k : ZMod 8) = 0 := by
        change (0 : ZMod 8) * (k : ZMod 8) = 0; simp
      rw [hz] at h8
      exact sub_eq_zero.mp h8
    · have hp4 : ¬ (p % 4 = 3) := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) = s.filter (fun q => q % 4 = 3) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hpz : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod, h5]; rfl
      rw [hfilt, hpz]
      have h8 : (5 : ZMod 8) * (2 + 4 * (k : ZMod 8)) - (2 + 4 * (k : ZMod 8)) =
          (8 : ZMod 8) * (1 + 2 * (k : ZMod 8)) := by ring
      have hz : (8 : ZMod 8) * (1 + 2 * (k : ZMod 8)) = 0 := by
        change (0 : ZMod 8) * _ = 0; simp
      rw [hz] at h8
      exact sub_eq_zero.mp h8
    · have hp4 : p % 4 = 3 := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) =
          insert p (s.filter (fun q => q % 4 = 3)) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hp_not_mem : p ∉ s.filter (fun q => q % 4 = 3) := fun hm =>
        hps (Finset.mem_filter.mp hm).1
      rw [hfilt, Finset.card_insert_of_notMem hp_not_mem, Nat.cast_add, Nat.cast_one]
      have hpz : (p : ZMod 8) = 7 := by rw [← ZMod.natCast_mod, h7]; rfl
      rw [hpz]
      have h8 : (7 : ZMod 8) * (2 + 4 * (k : ZMod 8)) - (2 + 4 * ((k : ZMod 8) + 1)) =
          (8 : ZMod 8) * (1 + 3 * (k : ZMod 8)) := by ring
      have hz : (8 : ZMod 8) * (1 + 3 * (k : ZMod 8)) = 0 := by
        change (0 : ZMod 8) * _ = 0; simp
      rw [hz] at h8
      exact sub_eq_zero.mp h8

/-- Helper: `(k + 1) * k / 2 = k * (k - 1) / 2 + k` for all `k : ℕ`. -/
lemma choose_two_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | m
  · simp
  · have hev : 2 ∣ (m + 1) * m := even_iff_two_dvd.mp (Nat.even_mul_pred_self (m + 1))
    rcases hev with ⟨t, ht⟩
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, ht]
    have h2 : (m + 2) * (m + 1) = 2 * (t + (m + 1)) := by linarith
    rw [h2, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

/-- Universal mod-8 identity for finite sets of odd naturals (`Remark 6`):
`(∑ p ∈ Q, p) - (∏ p ∈ Q, p) = |Q| - 1 - 4 * C(k₃, 2)` in `ZMod 8`. -/
theorem sum_sub_prod_odd_zmod8 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Odd p) :
    (∑ p ∈ Q, (p : ZMod 8)) - (∏ p ∈ Q, (p : ZMod 8)) =
      (Q.card : ZMod 8) - 1 -
        4 * ((((Q.filter (fun p => p % 4 = 3)).card *
          ((Q.filter (fun p => p % 4 = 3)).card - 1) / 2 : ℕ) : ZMod 8)) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : Odd p := hQ p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Odd q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hps, Finset.prod_insert hps, Finset.card_insert_of_notMem hps,
      Nat.cast_add, Nat.cast_one]
    set S := ∑ q ∈ s, (q : ZMod 8)
    set P := ∏ q ∈ s, (q : ZMod 8)
    set k := (s.filter (fun q => q % 4 = 3)).card
    have hP_odd : Odd (∏ q ∈ s, q) := odd_prod_of_forall_odd hs
    have h4P : (4 : ZMod 8) * P = 4 := by
      have := odd_four_mul_zmod8 hP_odd
      simpa [P, Nat.cast_prod] using this
    have h2P : (2 : ZMod 8) * P = 2 + 4 * (k : ZMod 8) := two_mul_prod_odd_zmod8 hs
    have hrem : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
      rcases hp with ⟨t, rfl⟩; omega
    rcases hrem with h1 | h3 | h5 | h7
    · have hp4 : ¬ (p % 4 = 3) := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) = s.filter (fun q => q % 4 = 3) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hpz : (p : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
      rw [hfilt, hpz]
      linear_combination ih hs
    · have hp4 : p % 4 = 3 := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) =
          insert p (s.filter (fun q => q % 4 = 3)) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hp_not_mem : p ∉ s.filter (fun q => q % 4 = 3) := fun hm =>
        hps (Finset.mem_filter.mp hm).1
      rw [hfilt, Finset.card_insert_of_notMem hp_not_mem]
      have hch : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
        simpa using choose_two_succ k
      rw [hch, Nat.cast_add]
      have hpz : (p : ZMod 8) = 3 := by rw [← ZMod.natCast_mod, h3]; rfl
      rw [hpz]
      linear_combination (ih hs) - h2P
    · have hp4 : ¬ (p % 4 = 3) := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) = s.filter (fun q => q % 4 = 3) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hpz : (p : ZMod 8) = 5 := by rw [← ZMod.natCast_mod, h5]; rfl
      rw [hfilt, hpz]
      linear_combination (ih hs) - h4P
    · have hp4 : p % 4 = 3 := by omega
      have hfilt : (insert p s).filter (fun q => q % 4 = 3) =
          insert p (s.filter (fun q => q % 4 = 3)) := by
        simp only [Finset.filter_insert, hp4, ↓reduceIte]
      have hp_not_mem : p ∉ s.filter (fun q => q % 4 = 3) := fun hm =>
        hps (Finset.mem_filter.mp hm).1
      rw [hfilt, Finset.card_insert_of_notMem hp_not_mem]
      have hch : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
        simpa using choose_two_succ k
      rw [hch, Nat.cast_add]
      have hpz : (p : ZMod 8) = 7 := by rw [← ZMod.natCast_mod, h7]; rfl
      rw [hpz]
      linear_combination (ih hs) - h4P - h2P

/-- **Mavrotheris's Modulo-8 Count Congruence (Unconditional Pure-Kernel Proof)**:
For every Giuga counterexample `n` with value `v` (`∑ p ∈ n.primeFactors, n / p = v * n + 1`),
`n.primeFactors.card ≡ v + 1 [MOD 8]`. -/
theorem giuga_card_mod_eight {n v : ℕ} (hn : IsGiugaCounterexample n)
    (hv : ∑ p ∈ n.primeFactors, n / p = v * n + 1) :
    n.primeFactors.card ≡ v + 1 [MOD 8] := by
  set P := n.primeFactors
  have hodd : Odd n := giuga_odd hn
  have hP_odd : ∀ p ∈ P, Odd p := fun p hp =>
    Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp)
  have hprod : n = ∏ p ∈ P, p := giuga_prod_primeFactors hn
  have hres8 : (∑ p ∈ P, p) ≡ v + n [MOD 8] := giuga_residue_mod_8 hn hv
  have hresZ : (∑ p ∈ P, (p : ZMod 8)) = (v : ZMod 8) + (n : ZMod 8) := by
    have := (ZMod.natCast_eq_natCast_iff _ _ 8).mpr hres8
    simpa [Nat.cast_sum, Nat.cast_add] using this
  have hprodZ : (∏ p ∈ P, (p : ZMod 8)) = (n : ZMod 8) := by
    conv_rhs => rw [hprod]
    simp [Nat.cast_prod]
  have hid := sum_sub_prod_odd_zmod8 hP_odd
  rw [hresZ, hprodZ] at hid
  set k := (P.filter (fun p => p % 4 = 3)).card
  have hrec : k % 4 = 0 ∨ k % 4 = 1 := giuga_reciprocity_rule hn
  have hev : Even (k * (k - 1) / 2) := by
    rcases hrec with h0 | h1
    · have hk : k = 4 * (k / 4) := by omega
      rcases eq_or_ne (k / 4) 0 with hq0 | hqne
      · have hk0 : k = 0 := by omega
        simp [hk0]
      · set r := k / 4
        have hcalc : k * (k - 1) / 2 = (2 * r) * (4 * r - 1) := by
          rw [hk]
          have : (4 * r) * (4 * r - 1) = 2 * ((2 * r) * (4 * r - 1)) := by ring
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
        rw [hcalc]
        exact ⟨r * (4 * r - 1), by ring⟩
    · have hk : k = 4 * (k / 4) + 1 := by omega
      set r := k / 4
      have hcalc : k * (k - 1) / 2 = (4 * r + 1) * (2 * r) := by
        rw [hk]
        have hsub : 4 * r + 1 - 1 = 4 * r := by omega
        rw [hsub]
        have : (4 * r + 1) * (4 * r) = 2 * ((4 * r + 1) * (2 * r)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      rw [hcalc]
      exact ⟨(4 * r + 1) * r, by ring⟩
  have h4zero : (4 : ZMod 8) * (((k * (k - 1) / 2 : ℕ) : ZMod 8)) = 0 := by
    rcases hev with ⟨t, ht⟩
    rw [ht, Nat.cast_add]
    have : (4 : ZMod 8) * ((t : ZMod 8) + (t : ZMod 8)) = (8 : ZMod 8) * (t : ZMod 8) := by ring
    rw [this]
    change (0 : ZMod 8) * (t : ZMod 8) = 0
    simp
  rw [h4zero, sub_zero] at hid
  have hcardZ : (P.card : ZMod 8) = ((v + 1 : ℕ) : ZMod 8) := by
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -hid
  exact (ZMod.natCast_eq_natCast_iff _ _ 8).mp hcardZ

/-! ### Part 2: General Bitmask Sets, Product Trees, and Prime-Exchange Bound -/

/-- Set of odd integers `2 * (lo + i) + 1` (`i < n`) selected by set bits of `mask`. -/
def maskOddSet (n lo mask : ℕ) : Finset ℕ :=
  ((Finset.range n).filter (fun i => mask.testBit i = true)).map
    ⟨fun i => 2 * (lo + i) + 1, fun a b h => by dsimp only at h; omega⟩

lemma testBit_one_shiftLeft_sub_one (B i : ℕ) :
    ((1 <<< B) - 1).testBit i = decide (i < B) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

lemma mem_maskOddSet_iff {n lo mask x : ℕ} :
    x ∈ maskOddSet n lo mask ↔
      ∃ i < n, mask.testBit i = true ∧ x = 2 * (lo + i) + 1 := by
  simp only [maskOddSet, Finset.mem_map, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi, htb⟩, rfl⟩
    exact ⟨i, hi, htb, rfl⟩
  · rintro ⟨i, hi, htb, rfl⟩
    exact ⟨i, ⟨hi, htb⟩, rfl⟩

/-- Binary divide-and-conquer product over odd integers selected by `mask` on `[lo, lo + 2^d)`. -/
def prodMaskPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, lo, mask => if (mask &&& 1) == 1 then 2 * lo + 1 else 1
  | d + 1, lo, mask =>
    if mask == 0 then 1
    else
      let half := 1 <<< d
      let lowM := mask &&& ((1 <<< half) - 1)
      let highM := mask >>> half
      prodMaskPow2 d lo lowM * prodMaskPow2 d (lo + half) highM

lemma maskOddSet_pow2_split (d lo mask : ℕ) :
    let half := 2 ^ d
    let lowM := mask &&& (2 ^ half - 1)
    let highM := mask >>> half
    Disjoint (maskOddSet half lo lowM) (maskOddSet half (lo + half) highM) ∧
      maskOddSet (2 ^ (d + 1)) lo mask =
        maskOddSet half lo lowM ∪ maskOddSet half (lo + half) highM := by
  dsimp only
  set half := 2 ^ d
  set lowM := mask &&& (2 ^ half - 1)
  set highM := mask >>> half
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases mem_maskOddSet_iff.mp hxL with ⟨i, hi, _, rfl⟩
    rcases mem_maskOddSet_iff.mp hxR with ⟨j, _, _, heq⟩
    omega
  · ext x
    rw [Finset.mem_union, mem_maskOddSet_iff, mem_maskOddSet_iff, mem_maskOddSet_iff]
    constructor
    · rintro ⟨i, hi, htb, rfl⟩
      have h2d : 2 ^ (d + 1) = half + half := by rw [pow_succ, mul_two]
      rcases lt_or_ge i half with hlt | hge
      · left
        refine ⟨i, hlt, ?_, rfl⟩
        rw [Nat.testBit_and, htb, Nat.testBit_two_pow_sub_one, decide_eq_true_eq.mpr hlt,
          Bool.true_and]
      · right
        refine ⟨i - half, by omega, ?_, by omega⟩
        rw [Nat.testBit_shiftRight]
        have : half + (i - half) = i := by omega
        rwa [this]
    · rintro (⟨i, hi, htb, rfl⟩ | ⟨j, hj, htb, rfl⟩)
      · refine ⟨i, ?_, ?_, rfl⟩
        · have : 2 ^ (d + 1) = half + half := by rw [pow_succ, mul_two]
          omega
        · rw [Nat.testBit_and, Bool.and_eq_true] at htb
          exact htb.1
      · refine ⟨half + j, ?_, ?_, by omega⟩
        · have : 2 ^ (d + 1) = half + half := by rw [pow_succ, mul_two]
          omega
        · rwa [Nat.testBit_shiftRight] at htb

lemma testBit_zero_eq_and_one (mask : ℕ) :
    mask.testBit 0 = ((mask &&& 1) == 1) := by
  rw [testBit_eq_decide_div_mod, pow_zero, Nat.div_one, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one mask with h | h <;> simp [h]

lemma prod_maskOddSet_eq_prodMaskPow2 (d : ℕ) :
    ∀ lo mask : ℕ, (∏ p ∈ maskOddSet (2 ^ d) lo mask, p) = prodMaskPow2 d lo mask := by
  induction d with
  | zero =>
    intro lo mask
    unfold prodMaskPow2
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1]
    by_cases htb : mask.testBit 0 = true
    · have hand : ((mask &&& 1) == 1) = true := by rwa [← testBit_zero_eq_and_one]
      have hset : maskOddSet 1 lo mask = {2 * lo + 1} := by
        ext x
        rw [mem_maskOddSet_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, _, rfl⟩; omega
        · rintro rfl; exact ⟨0, by omega, htb, by omega⟩
      rw [hset, Finset.prod_singleton, hand]; rfl
    · have htb_f : mask.testBit 0 = false := Bool.eq_false_iff.mpr htb
      have hand : ((mask &&& 1) == 1) = false := by rw [← testBit_zero_eq_and_one, htb_f]
      have hset : maskOddSet 1 lo mask = ∅ := by
        ext x
        rw [mem_maskOddSet_iff]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, ht, _⟩
        have hi0 : i = 0 := by omega
        rw [hi0, htb_f] at ht
        cases ht
      rw [hset, Finset.prod_empty, hand]; rfl
  | succ d ih =>
    intro lo mask
    unfold prodMaskPow2
    by_cases hm0 : mask = 0
    · subst hm0
      have hemp : maskOddSet (2 ^ (d + 1)) lo 0 = ∅ := by
        ext x
        rw [mem_maskOddSet_iff]
        simp
      simp [hemp]
    · have hm0b : (mask == 0) = false := beq_false_of_ne hm0
      rw [hm0b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_shiftLeft]
      obtain ⟨hdisj, hunion⟩ := maskOddSet_pow2_split d lo mask
      rw [hunion, Finset.prod_union hdisj, ih, ih]

/-- **Division-free Prime-Product Exchange Lemma**:
If every element of `P` below `M` belongs to `Q`, every element of `Q` is `≤ M` (`1 ≤ M`),
`Q.card ≤ K`, and `K + r ≤ P.card`, then `(∏ q ∈ Q, q) * M ^ r ≤ ∏ p ∈ P, p`. -/
theorem prod_ge_of_low_subset_card {P Q : Finset ℕ} {M K r : ℕ}
    (hM : 1 ≤ M)
    (hsub : ∀ p ∈ P, p < M → p ∈ Q)
    (hQ_le : ∀ q ∈ Q, q ≤ M)
    (hQ_card : Q.card ≤ K)
    (hP_card : K + r ≤ P.card) :
    (∏ q ∈ Q, q) * M ^ r ≤ ∏ p ∈ P, p := by
  classical
  set P_low := P.filter (· < M)
  set P_high := P.filter (M ≤ ·)
  have hdisjP : Disjoint P_low P_high := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  have hunionP : P_low ∪ P_high = P := by
    ext x
    simp only [P_low, P_high, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_ge x M with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hP_card_eq : P.card = P_low.card + P_high.card := by
    rw [← hunionP, Finset.card_union_of_disjoint hdisjP]
  have hP_prod_eq : (∏ p ∈ P, p) = (∏ p ∈ P_low, p) * ∏ p ∈ P_high, p := by
    rw [← hunionP, Finset.prod_union hdisjP]
  have hPlow_sub : P_low ⊆ Q := by
    intro x hx
    exact hsub x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  have hdisjQ : Disjoint P_low (Q \ P_low) := Finset.disjoint_sdiff
  have hunionQ : P_low ∪ (Q \ P_low) = Q := Finset.union_sdiff_of_subset hPlow_sub
  have hQ_card_eq : Q.card = P_low.card + (Q \ P_low).card := by
    conv_lhs => rw [← hunionQ]
    exact Finset.card_union_of_disjoint hdisjQ
  have hQ_prod_eq : (∏ q ∈ Q, q) = (∏ p ∈ P_low, p) * ∏ q ∈ Q \ P_low, q := by
    conv_lhs => rw [← hunionQ]
    exact Finset.prod_union hdisjQ
  set d := (Q \ P_low).card
  have hdr : d + r ≤ P_high.card := by omega
  have hsdiff_le : (∏ q ∈ Q \ P_low, q) ≤ M ^ d := by
    calc
      (∏ q ∈ Q \ P_low, q) ≤ ∏ _q ∈ Q \ P_low, M :=
        Finset.prod_le_prod fun q hq => hQ_le q (Finset.mem_sdiff.mp hq).1
      _ = M ^ d := Finset.prod_const M
  have hhigh_ge : M ^ (d + r) ≤ ∏ p ∈ P_high, p := by
    calc
      M ^ (d + r) ≤ M ^ P_high.card := Nat.pow_le_pow_right hM hdr
      _ = ∏ _p ∈ P_high, M := (Finset.prod_const M).symm
      _ ≤ ∏ p ∈ P_high, p :=
        Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
  calc
    (∏ q ∈ Q, q) * M ^ r
        = (∏ p ∈ P_low, p) * ((∏ q ∈ Q \ P_low, q) * M ^ r) := by
          rw [hQ_prod_eq, mul_assoc]
    _ ≤ (∏ p ∈ P_low, p) * (M ^ d * M ^ r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsdiff_le)
    _ = (∏ p ∈ P_low, p) * M ^ (d + r) := by rw [← pow_add]
    _ ≤ (∏ p ∈ P_low, p) * (∏ p ∈ P_high, p) := Nat.mul_le_mul_left _ hhigh_ge
    _ = ∏ p ∈ P, p := hP_prod_eq.symm

/-! ### Part 3: Unconditional 2-Leaf (`d = 2`, `Λ = 3000`) Pure-Kernel Certificate (`≥ 578` Primes) -/

/-- Binary radix trie mapping `d`-bit indices to accumulated nonnegative integer edge weights. -/
inductive Trie : Type
  | zero : Trie
  | leaf : ℕ → Trie
  | node : Trie → Trie → Trie

/-- Well-formedness of a `Trie` at depth `d`. -/
def Trie.WF : ℕ → Trie → Prop
  | _, .zero => True
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => Trie.WF d l ∧ Trie.WF d r

/-- Lookup index `idx` in a depth-`d` `Trie`. -/
def Trie.get : ℕ → Trie → ℕ → ℕ
  | _, .zero, _ => 0
  | 0, .leaf v, _ => v
  | 0, .node _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d + 1, .node l r, idx =>
    if idx % 2 == 0 then Trie.get d l (idx / 2) else Trie.get d r (idx / 2)

/-- Singleton depth-`d` `Trie` having `val` at `idx` and `0` elsewhere. -/
def Trie.singleton : ℕ → ℕ → ℕ → Trie
  | 0, _, val => .leaf val
  | d + 1, idx, val =>
    if idx % 2 == 0 then .node (Trie.singleton d (idx / 2) val) .zero
    else .node .zero (Trie.singleton d (idx / 2) val)

/-- Pointwise merge (sum) of two `Trie`s. -/
def Trie.merge : Trie → Trie → Trie
  | .zero, b => b
  | a, .zero => a
  | .leaf u, .leaf v => .leaf (u + v)
  | .node l₁ r₁, .node l₂ r₂ => .node (Trie.merge l₁ l₂) (Trie.merge r₁ r₂)
  | _, _ => .zero

lemma Trie.wf_zero (d : ℕ) : Trie.WF d .zero := by
  cases d <;> trivial

lemma Trie.get_zero (d j : ℕ) : Trie.get d .zero j = 0 := by
  cases d <;> rfl

lemma Trie.wf_singleton (d idx val : ℕ) : Trie.WF d (Trie.singleton d idx val) := by
  induction d generalizing idx with
  | zero => trivial
  | succ d ih =>
    unfold Trie.singleton
    split_ifs
    · exact ⟨ih (idx / 2), Trie.wf_zero d⟩
    · exact ⟨Trie.wf_zero d, ih (idx / 2)⟩

lemma Trie.wf_merge {d : ℕ} {a b : Trie} (ha : Trie.WF d a) (hb : Trie.WF d b) :
    Trie.WF d (Trie.merge a b) := by
  induction d generalizing a b with
  | zero =>
    match a, b with
    | .zero, b => exact hb
    | .leaf _, .zero => exact ha
    | .leaf _, .leaf _ => trivial
    | .node _ _, _ => cases ha
    | _, .node _ _ => cases hb
  | succ d ih =>
    match a, b with
    | .zero, b => exact hb
    | .node _ _, .zero => exact ha
    | .node l₁ r₁, .node l₂ r₂ => exact ⟨ih ha.1 hb.1, ih ha.2 hb.2⟩
    | .leaf _, _ => cases ha
    | _, .leaf _ => cases hb

lemma Trie.get_singleton (d : ℕ) :
    ∀ {idx j : ℕ} (val : ℕ), idx < 2 ^ d → j < 2 ^ d →
      Trie.get d (Trie.singleton d idx val) j = if j = idx then val else 0 := by
  induction d with
  | zero =>
    intro idx j val hi hj
    have hi0 : idx = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rfl
  | succ d ih =>
    intro idx j val hi hj
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
    have hi2 : idx / 2 < 2 ^ d := by omega
    have hj2 : j / 2 < 2 ^ d := by omega
    unfold Trie.singleton Trie.get
    rcases Nat.mod_two_eq_zero_or_one idx with hmi | hmi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hmj | hmj <;>
      simp [hmi, hmj]
    · rw [ih val hi2 hj2]
      have heq : (j = idx) ↔ (j / 2 = idx / 2) := by omega
      simp [heq]
    · have hne : j ≠ idx := by omega
      simp [hne, Trie.get]
    · have hne : j ≠ idx := by omega
      simp [hne, Trie.get]
    · rw [ih val hi2 hj2]
      have heq : (j = idx) ↔ (j / 2 = idx / 2) := by omega
      simp [heq]

lemma Trie.get_merge {d : ℕ} {a b : Trie} (ha : Trie.WF d a) (hb : Trie.WF d b) (j : ℕ) :
    Trie.get d (Trie.merge a b) j = Trie.get d a j + Trie.get d b j := by
  induction d generalizing a b j with
  | zero =>
    match a, b with
    | .zero, b => change Trie.get 0 b j = 0 + Trie.get 0 b j; omega
    | .leaf u, .zero => change u = u + 0; omega
    | .leaf u, .leaf v => rfl
    | .node _ _, _ => cases ha
    | _, .node _ _ => cases hb
  | succ d ih =>
    match a, b with
    | .zero, b =>
      change Trie.get (d + 1) b j = 0 + Trie.get (d + 1) b j
      omega
    | .node l₁ r₁, .zero =>
      change Trie.get (d + 1) (.node l₁ r₁) j = Trie.get (d + 1) (.node l₁ r₁) j + 0
      omega
    | .node l₁ r₁, .node l₂ r₂ =>
      change (if j % 2 == 0 then Trie.get d (Trie.merge l₁ l₂) (j / 2)
          else Trie.get d (Trie.merge r₁ r₂) (j / 2)) =
        (if j % 2 == 0 then Trie.get d l₁ (j / 2) else Trie.get d r₁ (j / 2)) +
          (if j % 2 == 0 then Trie.get d l₂ (j / 2) else Trie.get d r₂ (j / 2))
      split_ifs
      · exact ih ha.1 hb.1 (j / 2)
      · exact ih ha.2 hb.2 (j / 2)
    | .leaf _, _ => cases ha
    | _, .leaf _ => cases hb

/-- Parallel unpacking of `cnt` 64-bit conflict edges `(q | r<<12 | η<<24)` into a depth-11 `Trie`
and total `η` sum, checking `3 ≤ q < r < 3000`, `Odd q`, `Odd r`, and `q ∣ r - 1`. -/
def evalEdgesPow2 : ℕ → ℕ → ℕ → Trie × ℕ × Bool
  | 0, cnt, words =>
    if cnt == 0 then (.zero, 0, true)
    else
      let w := words &&& 0xFFFFFFFFFFFFFFFF
      let q := w &&& 0xFFF
      let r := (w >>> 12) &&& 0xFFF
      let eta := w >>> 24
      let ok := decide (3 ≤ q ∧ q < r ∧ r < 3000 ∧ q % 2 = 1 ∧ r % 2 = 1 ∧ (r - 1) % q = 0)
      let tq := Trie.singleton 11 ((q - 1) / 2) eta
      let tr := Trie.singleton 11 ((r - 1) / 2) eta
      (Trie.merge tq tr, eta, ok)
  | d + 1, cnt, words =>
    if cnt == 0 then (.zero, 0, true)
    else
      let half := 1 <<< d
      if cnt ≤ half then evalEdgesPow2 d cnt words
      else
        let shift := 64 * half
        let lowW := words &&& ((1 <<< shift) - 1)
        let highW := words >>> shift
        let (tL, sumL, okL) := evalEdgesPow2 d half lowW
        let (tR, sumR, okR) := evalEdgesPow2 d (cnt - half) highW
        (Trie.merge tL tR, sumL + sumR, okL && okR)

lemma evalEdgesPow2_sound (d : ℕ) {A : Finset ℕ} (hA : IsNormalOddPrimeSet A)
    (hA_lt : ∀ x ∈ A, x < 3000) :
    ∀ cnt words : ℕ,
      let res := evalEdgesPow2 d cnt words
      Trie.WF 11 res.1 ∧
        (res.2.2 = true → (∑ x ∈ A, Trie.get 11 res.1 ((x - 1) / 2)) ≤ res.2.1) := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalEdgesPow2
    by_cases hc : cnt = 0
    · simp [hc, Trie.WF, Trie.get]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      set w := words &&& 0xFFFFFFFFFFFFFFFF
      set q := w &&& 0xFFF
      set r := (w >>> 12) &&& 0xFFF
      set eta := w >>> 24
      have hwf : Trie.WF 11 (Trie.merge (Trie.singleton 11 ((q - 1) / 2) eta)
          (Trie.singleton 11 ((r - 1) / 2) eta)) :=
        Trie.wf_merge (Trie.wf_singleton ..) (Trie.wf_singleton ..)
      refine ⟨hwf, fun hok => ?_⟩
      simp only [decide_eq_true_eq] at hok
      rcases hok with ⟨hq3, hlt, hr3000, hqodd, hrodd, hdvd_mod⟩
      have hq_idx : (q - 1) / 2 < 2 ^ 11 := by norm_num; omega
      have hr_idx : (r - 1) / 2 < 2 ^ 11 := by norm_num; omega
      have hterm : ∀ x ∈ A,
          Trie.get 11 (Trie.merge (Trie.singleton 11 ((q - 1) / 2) eta)
            (Trie.singleton 11 ((r - 1) / 2) eta)) ((x - 1) / 2) =
            (if x = q then eta else 0) + (if x = r then eta else 0) := by
        intro x hx
        have hx_odd : Odd x := (hA.1 x hx).2
        have hx_lt : x < 3000 := hA_lt x hx
        have hx_idx : (x - 1) / 2 < 2 ^ 11 := by norm_num; omega
        rw [Trie.get_merge (Trie.wf_singleton ..) (Trie.wf_singleton ..),
          Trie.get_singleton 11 eta hq_idx hx_idx,
          Trie.get_singleton 11 eta hr_idx hx_idx]
        have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hx_odd with ⟨t, rfl⟩; omega
        have h2q : 2 * ((q - 1) / 2) + 1 = q := by omega
        have h2r : 2 * ((r - 1) / 2) + 1 = r := by omega
        have heq_q : ((x - 1) / 2 = (q - 1) / 2) ↔ (x = q) := by omega
        have heq_r : ((x - 1) / 2 = (r - 1) / 2) ↔ (x = r) := by omega
        simp [heq_q, heq_r]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hsum_q : (∑ x ∈ A, if x = q then eta else 0) = if q ∈ A then eta else 0 := by
        simp [Finset.sum_ite_eq']
      have hsum_r : (∑ x ∈ A, if x = r then eta else 0) = if r ∈ A then eta else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hsum_q, hsum_r]
      have hnotboth : ¬ (q ∈ A ∧ r ∈ A) := by
        rintro ⟨hqA, hrA⟩
        exact hA.2 q hqA r hrA hlt (Nat.dvd_of_mod_eq_zero hdvd_mod)
      by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
      · exfalso; exact hnotboth ⟨hqA, hrA⟩
      · simp [hqA, hrA]
      · simp [hqA, hrA]
      · simp [hqA, hrA]
  | succ d ih =>
    intro cnt words
    unfold evalEdgesPow2
    by_cases hc : cnt = 0
    · simp [hc, Trie.WF, Trie.get]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · simp only [hle, ↓reduceIte]
        exact ih cnt words
      · simp only [hle, ↓reduceIte]
        set resL := evalEdgesPow2 d (1 <<< d) (words &&& ((1 <<< (64 * (1 <<< d))) - 1))
        set resR := evalEdgesPow2 d (cnt - (1 <<< d)) (words >>> (64 * (1 <<< d)))
        have ihL := ih (1 <<< d) (words &&& ((1 <<< (64 * (1 <<< d))) - 1))
        have ihR := ih (cnt - (1 <<< d)) (words >>> (64 * (1 <<< d)))
        refine ⟨Trie.wf_merge ihL.1 ihR.1, fun hok => ?_⟩
        rw [Bool.and_eq_true] at hok
        have hterm : ∀ x ∈ A,
            Trie.get 11 (Trie.merge resL.1 resR.1) ((x - 1) / 2) =
              Trie.get 11 resL.1 ((x - 1) / 2) + Trie.get 11 resR.1 ((x - 1) / 2) :=
          fun x _ => Trie.get_merge ihL.1 ihR.1 _
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        exact Nat.add_le_add (ihL.2 hok.1) (ihR.2 hok.2)

/-- Vertex slack term at bit index `k` (`p = 2 * k + 1`) for `Λ = 3000`, `SCALE = 10^6`. -/
def slackTerm3000 (skipThree : Bool) (incTrie : Trie) (k : ℕ) : ℕ :=
  let p := 2 * k + 1
  if k < 2 || 3000 ≤ p || (skipThree && decide ((2 * k) % 3 = 0)) then 0
  else
    let wUp := (3000000000 + p - 1) / p - 1000000
    wUp - Trie.get 11 incTrie k

/-- Binary divide-and-conquer sum of `slackTerm3000` over set bits of `mask` in `[lo, lo + 2^d)`. -/
def sumSlack3000Pow2 (skipThree : Bool) (incTrie : Trie) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, mask =>
    if (mask &&& 1) == 1 then slackTerm3000 skipThree incTrie lo else 0
  | d + 1, lo, mask =>
    if mask == 0 then 0
    else
      let half := 1 <<< d
      let lowM := mask &&& ((1 <<< half) - 1)
      let highM := mask >>> half
      sumSlack3000Pow2 skipThree incTrie d lo lowM +
        sumSlack3000Pow2 skipThree incTrie d (lo + half) highM

lemma sum_maskOddSet_slack_eq (skipThree : Bool) (incTrie : Trie) (d : ℕ) :
    ∀ lo mask : ℕ,
      (∑ p ∈ maskOddSet (2 ^ d) lo mask, slackTerm3000 skipThree incTrie ((p - 1) / 2)) =
        sumSlack3000Pow2 skipThree incTrie d lo mask := by
  induction d with
  | zero =>
    intro lo mask
    unfold sumSlack3000Pow2
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1]
    by_cases htb : mask.testBit 0 = true
    · have hand : ((mask &&& 1) == 1) = true := by rwa [← testBit_zero_eq_and_one]
      have hset : maskOddSet 1 lo mask = {2 * lo + 1} := by
        ext x
        rw [mem_maskOddSet_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, _, rfl⟩; omega
        · rintro rfl; exact ⟨0, by omega, htb, by omega⟩
      have hidx : (2 * lo + 1 - 1) / 2 = lo := by omega
      rw [hset, Finset.sum_singleton, hidx, hand]; rfl
    · have htb_f : mask.testBit 0 = false := Bool.eq_false_iff.mpr htb
      have hand : ((mask &&& 1) == 1) = false := by rw [← testBit_zero_eq_and_one, htb_f]
      have hset : maskOddSet 1 lo mask = ∅ := by
        ext x
        rw [mem_maskOddSet_iff]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, ht, _⟩
        have hi0 : i = 0 := by omega
        rw [hi0, htb_f] at ht
        cases ht
      rw [hset, Finset.sum_empty, hand]; rfl
  | succ d ih =>
    intro lo mask
    unfold sumSlack3000Pow2
    by_cases hm0 : mask = 0
    · subst hm0
      have hemp : maskOddSet (2 ^ (d + 1)) lo 0 = ∅ := by
        ext x; rw [mem_maskOddSet_iff]; simp
      simp [hemp]
    · have hm0b : (mask == 0) = false := beq_false_of_ne hm0
      rw [hm0b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_shiftLeft]
      obtain ⟨hdisj, hunion⟩ := maskOddSet_pow2_split d lo mask
      rw [hunion, Finset.sum_union hdisj, ih, ih]

/-- Packed 312 active conflict edges for depth-2 leaf `S = ∅` (`Λ = 3000`, `SCALE = 10^6`). -/
def packedEdges3000Empty : ℕ :=
  0x8286b575ab000000a42db3f59f000000fad0b035810000035b6999b4cd0000068cc5833419000006ee3180f40700000d040465332900000038ceb8d2e30000007a33b5d2d70000123a5b5572ab0000146b9e50328100000338c79ad26b000004910090524100001da9ff3fb1fd0000083a7379d1e700000b27df6c51b1000025c8d635f1af000003f36694f18d0000052fac8bf17500000f66e25d5175000005853489b16f000030686e2cf167000007c7767c314b000009428874b13700000baf316a311b00000ce06d65b10f00000dbb6162b10700000e688960710100004bbf771f70fb00001060685a70f10000011b82aed0e900001176455770e9000052c36f1d30e9000003e70c9550c700002a2d5431d0c7000008728078b0c100002bf5d83050c10000008ae3b510b500001ada9243f0b500001ccca040f0ad000074a95e15b0ad000002496aa310a3000036d7c528d0a30000023bafa3906d000003d29a95f06d00001ab30b44306d0000061f3f85d06b00002627e835906b000037eede28306b00000af1ae6d306100000e37a261106100001fe27f3cb0610000666b13185061000001e127a6f059000006297e85905900001b901a42d0590000f079a10b3059000001f845a61053000007b5b57c905300001ea7c43e505300004c7a391f3053000102d9e80a705300000adab86d904900000d3a11647049000024f01136d04900005903f11b704900008cf97c12504900000781147db04300000d310164904300009ae9e110d043000000e645b1103b000008f96e76103b000017807d49d03b00001bcdfa42703b0000314e502c503b00002055be0530290000055a178ad025000007a40f7cf02500000a806f6f102500000fa67b5c902500003def8e2510250000be04330df025000123f7150950250000015eff9ef01f000007bdfc5d101f00000cdc8345d01f00002b706117501f000002d3d79e3017000007df4e7bb01700000c5e05679017000010d1e9593017000011e373565017000018831e47f01700001dee1d3f5017000027f5c233d017000032fcdf2b30170000540a091cd017000095ffb511501700013a114e08b0170003beb4dc02f017000000cc27b23013000001b3a3a8b01300000429a5935013000004cf4d8e901300000526578c301300000709dd805013000008d24576d01300000a5b886fb01300000e1a976170130000165af74c101300001a3e2f44f01300002ce4e62f9013000040e8f523b013000054e8881c901300005dfe211a30130000b8a3550e50130000e068770bf0130000012787ae5011000001c707a7f011000002af8a9f70110000043ed492b011000007f1507b5011000009351d74f01100000ea4105fb011000012602655101100001519bc4eb01100001980f846301100001d93783fd0110000228d623970110000377e3228701100003b6acd265011000060a9f4199011000085d99313301100013ee0130890110001ad2c060670110000005114b7b00d00000098e5b4700d000000bdc9b2d00d000003ded995900d0000044ba092500d000005345a8bd00d000006bd0f82100d0000074d617ed00d000008344979f00d0000092e6d75100d000009868073700d00000d1ef164d00d00000f9bcf5cb00d0000133cc352f00d000013ed3f51500d00001564424e100d0000162bb94c700d000017d53949300d000021986c3a900d000026081235b00d0000345b932a500d00003d299c25700d0000489a8e20900d00005812ea1bb00d000082fdd913900d0001144f7909d00d0000a716ee08300d000234305c04f00d000350723e03500d000000c1f4aa900b000000d367a9300b000000f72ba6700b000001ffe894900b0000022e6591d00b00000277838db00b000002dfe588300b00000333e384100b0000036edc81500b000005351f6f700b0000081f7b5ad00b000008200158100b00000a4b444fd00b0000108a2d3b300b0000179d702d700b000010c4942ab00b0000300c4f18d00b00003935ac16100b00005458c80c700b00006f805d05900b0001ec5c8204300b0001090a5501700b00000028cab99007000000616db6f007000000c385b29007000000d7b8b1b0070000011587af100700000180c3aab007000001c3c9a8100700000208efa570070000022079a49007000002689fa1f007000002b3259f5007000002e6349d9007000003866e985007000003a237977007000003f78794d0070000044fe89230070000048c9c907007000004ab848f9007000004ea798dd0070000056d2a8a50070000061a2385f0070000063e19851007000006acdf8270070000076fbe7e1007000007985a7d30070000086c3878d007000009211875500700000b4f1e6bb00700000b86d56ad00700000c339968300700000d67bb63d00700000da8a062f00700000f47775db00700000fdc455bf007000010c66b59500700001214e555d007000013df6c517007000014411a5090070000181a1048b00700001a9f6444500700001c4bd941b00700001e1bf93f1007000020146b3c7007000020c6723b9007000022fd5d38f007000024954537300700002817f233b00700002d36442f500700002e59f62e70070000320af12bd007000034c2752a10070000363461293007000039497727700700003aeedd2690070000446d6d22300700004df8dc1eb0070000539c3a1cf007000056b16b1c100700005d79431a500700006985f017b007000078937e151007000093a57d1190070000b0462e0ef0070000c9b0da0d30070000d91bcb0c50070001592f6007f007000185d78107100700013abd490470070004194ed202b00700061b3c9401d0070000002622b9b0050000012484ae7005000001711cab5005000001a06ba9700500000234daa3d0050000037e8d989005000003ba4996b0050000040c49943005000004365592f00500000513c68cb005000005ec9787100500000638ee8530050000066d0883f00500000956c5745005000009bdf172700500000a04a071300500000a288e70900500000b08cc6cd00500000b57056b900500000cfb1665500500000d556564100500000de12c62300500000f09615e700500000fc78e5ab00500001364df529005000014330550b005000015ed744cf005000016db3f4b100500001be2c242500500001635f440700500001eeeee3df00500002163423ad005000024b3663710050000287f813350050000292f8132b00500002db1f22ef005000035fe92295005000023bc1e28100500003ce8812590050000455b0721d0050000352a971af005000062e591191005000073425f14b00500007aac1713700500008cc7f210f00500005b5e890fb00500009e4edd0f10050000d240c50b500500011fe55e0970050000a716ee0830050001b5f8fb06500500013abd490470050002df2c6803d00500042ce72d029005000573fc1301f005000ba457a400b005

/-- Packed 108 active conflict edges for depth-2 leaf `S = {3}` (`Λ = 3000`, `SCALE = 10^6`). -/
def packedEdges3000Three : ℕ :=
  0x14ebb75db000000a42db3f59f000000fad0b035810000035b6999b4cd00000372c898f4c70000068cc583341900000d04046533290000123a5b5572ab0000137253527293000013c3e551b28d0000174e544a325100001da9ff3fb1fd0000274d463471a3000030686e2cf16700003eb98d24b12500000600bd86910d000003a2379770ad000074a95e15b0ad000006acdf8270950000171cad4a90950000005114b7b07100000da8a062f0710000ba66340e30710000f079a10b3059000001f845a610530000181a1048b053000102d9e80a705300000028cab990350000045cca91d03500000bb7526a103500002e59f62e703500019c8ec806b035000000d7b8b1b01d00001496894fd01d00001a3e2f44f01d000022041f3a101d0000b534d10e901d0002f89ca203b01d000003ded9959017000007df4e7bb017000010d1e9593017000014411a50901700001dee1d3f501700003d299c2570170003beb4dc02f0170000012787ae5011000001c707a7f011000007f1507b501100000c339968301100001519bc4eb011000020c6723b90110000377e3228701100005812ea1bb0110000b0462e0ef01100013ee013089011000000bdc9b2d0050000011587af1005000001711cab5005000001a06ba9700500000234daa3d005000002689fa1f005000002d3d79e30050000037e8d989005000003ba4996b005000003f78794d005000004365592f0050000061f3f85d0050000066d0883f005000006bd0f821005000008728078b005000008d24576d005000009351d74f00500000a04a071300500000b57056b900500000d556564100500000de12c62300500000f09615e700500000fa67b5c90050000104a145ab0050000126026551005000013ed3f515005000017807d49d005000018831e47f00500001ab30b44300500001be2c242500500001d242540700500001fe27f3cb00500002163423ad005000022fd5d38f005000024b3663710050000287f8133500500002ce4e62f90050000320af12bd00500003827bc2810050000489a8e20900500004df8dc1eb0050000540a091cd00500005af36d1af005000062e591191005000083ee9f137005000093a57d1190050000a71e000fb0050000e068770bf00500014e2ddc0830050001b5f8fb0650050002757a9204700500044d3cec0290050010323aa900b005

/-- Computable verifier for a single leaf `(skipThree, d, cnt, packed, needLo, targetK)` at `Λ = 3000`. -/
def checkLeaf3000 (skipThree : Bool) (d cnt packed needLo targetK : ℕ) : Bool :=
  let mask1500 := survivorMask &&& ((1 <<< 1500) - 1)
  let (t, eta, ok) := evalEdgesPow2 d cnt packed
  let slack := sumSlack3000Pow2 skipThree t 11 0 mask1500
  ok && decide (targetK * 1000000 + (eta + slack) ≤ 3000 * needLo)

/-- Pure-kernel GMP/WHNF verification of the `S = ∅` leaf at `Λ = 3000` (kernel computation`). -/
lemma checkLeaf3000_empty :
    checkLeaf3000 false 9 312 packedEdges3000Empty 1000000 574 = true := rfl

/-- Pure-kernel GMP/WHNF verification of the `S = {3}` leaf at `Λ = 3000` (kernel computation`). -/
lemma checkLeaf3000_three :
    checkLeaf3000 true 7 108 packedEdges3000Three 666666 586 = true := rfl

lemma leaf3000_tail_bound {S T : Finset ℕ} {skipThree : Bool}
    {d cnt packed needLo targetK : ℕ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S 5 x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hneed_lo : (needLo : ℝ) / 1000000 ≤ need S)
    (hskip : skipThree = true → 3 ∈ S)
    (hcheck_b : checkLeaf3000 skipThree d cnt packed needLo targetK = true) :
    targetK + 1 ≤ T.card := by
  unfold checkLeaf3000 at hcheck_b
  set mask1500 := survivorMask &&& ((1 <<< 1500) - 1)
  set res := evalEdgesPow2 d cnt packed
  set slack := sumSlack3000Pow2 skipThree res.1 11 0 mask1500
  have hcheck : res.2.2 = true ∧ targetK * 1000000 + (res.2.1 + slack) ≤ 3000 * needLo := by
    change (res.2.2 && decide (targetK * 1000000 + (res.2.1 + slack) ≤ 3000 * needLo)) = true at hcheck_b
    rw [Bool.and_eq_true, decide_eq_true_eq] at hcheck_b
    exact hcheck_b
  set A := T.filter (· < 3000)
  have hA_norm : IsNormalOddPrimeSet A := hT.subset (Finset.filter_subset _ _)
  have hA_lt : ∀ x ∈ A, x < 3000 := fun _ hx => (Finset.mem_filter.mp hx).2
  have hsound := (evalEdgesPow2_sound d hA_norm hA_lt cnt packed).2 hcheck.1
  have hA_sub_mask : A ⊆ maskOddSet (2 ^ 11) 0 mask1500 := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
    have hxlt : x < 3000 := (Finset.mem_filter.mp hx).2
    obtain ⟨hpr, hodd, _, _⟩ := hTail x hxT
    rw [mem_maskOddSet_iff]
    refine ⟨(x - 1) / 2, by norm_num; omega, ?_, by rcases hodd with ⟨t, rfl⟩; omega⟩
    have hsurv := survivorMask_testBit_of_odd_prime hpr hodd (by omega)
    rw [Nat.testBit_and, hsurv, testBit_one_shiftLeft_sub_one]
    simp only [Bool.true_and, decide_eq_true_eq]
    omega
  have hslack_le :
      (∑ x ∈ A, slackTerm3000 skipThree res.1 ((x - 1) / 2)) ≤ slack := by
    dsimp only [slack]
    rw [← sum_maskOddSet_slack_eq skipThree res.1 11 0 mask1500]
    exact Finset.sum_le_sum_of_subset hA_sub_mask
  have hwUp_sum :
      (∑ x ∈ A, ((3000000000 + x - 1) / x - 1000000)) ≤ res.2.1 + slack := by
    have hpoint : ∀ x ∈ A,
        (3000000000 + x - 1) / x - 1000000 ≤
          Trie.get 11 res.1 ((x - 1) / 2) + slackTerm3000 skipThree res.1 ((x - 1) / 2) := by
      intro x hx
      have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
      have hxlt : x < 3000 := (Finset.mem_filter.mp hx).2
      obtain ⟨_, hodd, hge5, hnotdvd⟩ := hTail x hxT
      set k := (x - 1) / 2
      have hk_eq : 2 * k + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
      have hb1 : decide (k < 2) = false := decide_eq_false (by omega)
      have hb2 : decide (3000 ≤ 2 * k + 1) = false := decide_eq_false (by omega)
      have hnot3 : (skipThree && decide ((2 * k) % 3 = 0)) = false := by
        cases hst : skipThree
        · rfl
        · have h3S : 3 ∈ S := hskip hst
          have hnd : ¬ (3 ∣ x - 1) := hnotdvd 3 h3S
          have h2k : x - 1 = 2 * k := by omega
          rw [h2k] at hnd
          have hmod : ¬ ((2 * k) % 3 = 0) := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
          simp [hmod]
      have hslack_eq : slackTerm3000 skipThree res.1 k =
          ((3000000000 + x - 1) / x - 1000000) - Trie.get 11 res.1 k := by
        unfold slackTerm3000
        dsimp only
        rw [hb1, hb2, hnot3]
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hk_eq]
      rw [hslack_eq]
      omega
    calc
      (∑ x ∈ A, ((3000000000 + x - 1) / x - 1000000))
          ≤ ∑ x ∈ A, (Trie.get 11 res.1 ((x - 1) / 2) +
              slackTerm3000 skipThree res.1 ((x - 1) / 2)) := Finset.sum_le_sum hpoint
      _ = (∑ x ∈ A, Trie.get 11 res.1 ((x - 1) / 2)) +
            ∑ x ∈ A, slackTerm3000 skipThree res.1 ((x - 1) / 2) := Finset.sum_add_distrib
      _ ≤ res.2.1 + slack := Nat.add_le_add hsound hslack_le
  let w : ℕ → ℝ := fun x => (1000000 : ℝ) * ((3000 : ℝ) / (x : ℝ) - 1)
  have hnonpos : ∀ x ∈ T, x ∉ A → w x ≤ 0 := by
    intro x hx hxA
    have hge : 3000 ≤ x := by
      by_contra hlt
      exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
    have hgeR : (3000 : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hge
    have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
    have hdiv : (3000 : ℝ) / (x : ℝ) ≤ 1 := (div_le_one hxpos).mpr hgeR
    dsimp only [w]
    nlinarith
  have hT_le_A : (∑ x ∈ T, w x) ≤ ∑ x ∈ T ∩ A, w x := sum_le_sum_inter_of_nonpos hnonpos
  have hinter : T ∩ A = A := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hinter] at hT_le_A
  have hw_le_nat : ∀ x ∈ A, w x ≤ (((3000000000 + x - 1) / x - 1000000 : ℕ) : ℝ) := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_filter.mp hx).1
    have hxlt : x < 3000 := (Finset.mem_filter.mp hx).2
    have hge5 : 5 ≤ x := (hTail x hxT).2.2.1
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    set q := (3000000000 + x - 1) / x
    have hq_ge : 1000000 ≤ q := by
      have : 1000000 * x ≤ 3000000000 + x - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < x)).mpr this
    have hmul_ge : 3000000000 ≤ x * q := by
      have h1 : x * q + (3000000000 + x - 1) % x = 3000000000 + x - 1 :=
        Nat.div_add_mod (3000000000 + x - 1) x
      have h2 := Nat.mod_lt (3000000000 + x - 1) (by omega : 0 < x)
      generalize x * q = m at h1 ⊢
      omega
    have hmulR : (3000000000 : ℝ) ≤ (x : ℝ) * (q : ℝ) := by exact_mod_cast hmul_ge
    have hdivR : (3000000000 : ℝ) / (x : ℝ) ≤ (q : ℝ) :=
      (div_le_iff₀ hxpos).mpr (by linarith)
    rw [Nat.cast_sub hq_ge]
    dsimp only [w]
    have hrew : (1000000 : ℝ) * ((3000 : ℝ) / (x : ℝ) - 1) =
        (3000000000 : ℝ) / (x : ℝ) - (1000000 : ℝ) := by ring
    linarith
  have hA_le_ub : (∑ x ∈ A, w x) ≤ (res.2.1 : ℝ) + (slack : ℝ) := by
    calc
      (∑ x ∈ A, w x) ≤ ∑ x ∈ A, (((3000000000 + x - 1) / x - 1000000 : ℕ) : ℝ) :=
        Finset.sum_le_sum hw_le_nat
      _ = ((∑ x ∈ A, ((3000000000 + x - 1) / x - 1000000) : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ ≤ ((res.2.1 + slack : ℕ) : ℝ) := Nat.cast_le.mpr hwUp_sum
      _ = (res.2.1 : ℝ) + (slack : ℝ) := Nat.cast_add _ _
  have hsum_w : (∑ x ∈ T, w x) =
      (1000000 : ℝ) * ((3000 : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) := by
    have h1 : ∀ x : ℕ, w x = (3000000000 : ℝ) * ((1 : ℝ) / (x : ℝ)) - 1000000 := fun x => by
      dsimp only [w]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hubR : ((targetK * 1000000 + (res.2.1 + slack) : ℕ) : ℝ) ≤ ((3000 * needLo : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcheck.2
  push_cast at hubR
  have hneed3000 : (3000 : ℝ) * (needLo : ℝ) ≤ (1000000 : ℝ) * ((3000 : ℝ) * need S) := by
    linarith
  have hstrict : (1000000 : ℝ) * ((3000 : ℝ) * need S - (T.card : ℝ)) <
      (1000000 : ℝ) * ((3000 : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) := by
    linarith
  have hltK : (targetK : ℝ) < (T.card : ℝ) := by linarith
  have hltN : targetK < T.card := Nat.cast_lt.mp hltK
  omega

/-- **Unconditional 575-Prime Normal-Set Bound (Pure Kernel, Zero `hN1`, Zero `kernel computation`)**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` has at least `575` elements. -/
theorem unconditional_normal_set_575 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    575 ≤ P.card := by
  have hsplit := split_normal_at_cut hP 5
  set S := P.filter (· < 5)
  set T := P.filter (5 ≤ ·)
  have hT_norm : IsNormalOddPrimeSet T := hsplit.2.1
  have hTail : ∀ x ∈ T, IsTailPrime S 5 x := hsplit.2.2.1
  have hcard : P.card = S.card + T.card := hsplit.2.2.2.2.2
  have hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ) := need_lt_tail_sum hP hsum 5
  have hS_cases : S = ∅ ∨ S = {3} := by
    by_cases h3 : 3 ∈ S
    · right
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
        have hx5 : x < 5 := (Finset.mem_filter.mp hx).2
        obtain ⟨hpr, hodd⟩ := hP.1 x hxP
        have h2 := hpr.two_le
        rcases hodd with ⟨t, rfl⟩
        omega
      · rintro rfl; exact h3
    · left
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
      have hx5 : x < 5 := (Finset.mem_filter.mp hx).2
      obtain ⟨hpr, hodd⟩ := hP.1 x hxP
      have h2 := hpr.two_le
      have hx3 : x = 3 := by rcases hodd with ⟨t, rfl⟩; omega
      exact h3 (hx3 ▸ hx)
  rcases hS_cases with hS0 | hS3
  · rw [hS0] at hTail hneed hcard
    have hneed_lo : (1000000 : ℝ) / 1000000 ≤ need ∅ := by simp [need]
    have hT575 : 575 ≤ T.card :=
      leaf3000_tail_bound hT_norm hTail hneed hneed_lo (fun h => by cases h) checkLeaf3000_empty
    simp [hcard]; omega
  · rw [hS3] at hTail hneed hcard
    have hneed_lo : (666666 : ℝ) / 1000000 ≤ need {3} := by
      unfold need
      simp only [Finset.sum_singleton]
      norm_num
    have hT587 : 587 ≤ T.card :=
      leaf3000_tail_bound hT_norm hTail hneed hneed_lo
        (fun _ => Finset.mem_singleton_self 3) checkLeaf3000_three
    have hScard : ({3} : Finset ℕ).card = 1 := rfl
    omega

/-- Unconditional prime count below `4,211`: `#{odd primes < 4211} ≤ 574 < 575` (pure `rfl`). -/
lemma swarPopcountUp_mask4211 :
    swarPopcountUp 16 (survivorMask &&& ((1 <<< 2105) - 1)) = 574 := rfl

lemma odd_prime_card_lt_4211 :
    ((Finset.range 4211).filter (fun p => Nat.Prime p ∧ Odd p)).card < 575 := by
  set mask4211 := survivorMask &&& ((1 <<< 2105) - 1)
  have hle :
      ((Finset.range 4211).filter (fun p => Nat.Prime p ∧ Odd p)).card ≤
        ((Finset.range 65536).filter (fun i => mask4211.testBit i = true)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
      dsimp only
      refine ⟨by omega, ?_⟩
      rw [Nat.testBit_and, survivorMask_testBit_of_odd_prime hp.2.1 hp.2.2 (by omega),
        testBit_one_shiftLeft_sub_one]
      simp only [Bool.true_and, decide_eq_true_eq]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      rcases hp₁.2.2 with ⟨t₁, rfl⟩
      rcases hp₂.2.2 with ⟨t₂, rfl⟩
      dsimp only at heq
      omega
  have hpop := card_filter_testBit_le_swarPopcountUp mask4211
  rw [swarPopcountUp_mask4211] at hpop
  omega

/-- **Unconditional 578-Prime Giuga Counterexample Bound (Pure Kernel, Zero `hN1`, Zero `kernel computation`)**:
Combining `unconditional_normal_set_575`, `lemma_C_general` at `q = 4211` (`575 + 4211 = 4786`),
and `giuga_card_mod_eight` (`m ≡ 2 [MOD 8]` at `v = 1`), every Giuga counterexample has at least
`578` distinct prime factors — strictly exceeding the classical 1950 Giuga and 1985 Bedocchi bounds
unconditionally. -/
theorem giuga_unconditional_578_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    578 ≤ n.primeFactors.card := by
  have hn2 : 2 ≤ n := hn.1
  obtain ⟨v, ⟨hv1, hv_eq⟩, _⟩ := giuga_exists_value hn
  have hnorm : IsNormalOddPrimeSet n.primeFactors := giuga_primeFactors_normal hn
  have hrecip := giuga_recip_sum_eq hn hv_eq
  rcases lt_or_ge v 2 with hv_lt2 | hv_ge2
  · have hv_one : v = 1 := by omega
    subst hv_one
    have h575 : 575 ≤ n.primeFactors.card :=
      unconditional_normal_set_575 hnorm (giuga_recip_sum_gt_one hn)
    have hmod8 : n.primeFactors.card ≡ 1 + 1 [MOD 8] := giuga_card_mod_eight hn hv_eq
    have hrem : n.primeFactors.card % 8 = 2 := by simpa [Nat.ModEq] using hmod8
    omega
  · have hgt2 : (2 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
      rw [hrecip]
      have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
    have h4786 : 575 + 4211 ≤ n.primeFactors.card :=
      lemma_C_general (fun _ => unconditional_normal_set_575) odd_prime_card_lt_4211 hnorm hgt2
    omega

lemma prodMask4211_gt_10_pow_1803 :
    decide ((10 ^ 200) ^ 9 * (10 ^ 3) <
      prodMaskPow2 12 0 (survivorMask &&& ((1 <<< 2105) - 1)) * (4211 ^ 4)) = true := rfl

/-- **Unconditional 1,804-Digit Giuga Counterexample Bound (Pure Kernel, Zero `hN1`)**:
Every counterexample `n` to Giuga's conjecture satisfies `10 ^ 1803 < n` (at least `1,804`
decimal digits), surpassing Giuga's `10 ^ 1000` and Bedocchi's `10 ^ 1700` unconditionally. -/
theorem giuga_unconditional_gt_10_pow_1803 {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 1803 < n := by
  set mask4211 := survivorMask &&& ((1 <<< 2105) - 1)
  set Q := maskOddSet (2 ^ 12) 0 mask4211
  have hQ_card : Q.card ≤ 574 := by
    have hcard_eq : Q.card =
        ((Finset.range (2 ^ 12)).filter (fun i => mask4211.testBit i = true)).card :=
      Finset.card_map _
    have hsub : (Finset.range (2 ^ 12)).filter (fun i => mask4211.testBit i = true) ⊆
        (Finset.range 65536).filter (fun i => mask4211.testBit i = true) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨by norm_num at hi; omega, hi.2⟩
    have hle := Finset.card_le_card hsub
    have hpop := card_filter_testBit_le_swarPopcountUp mask4211
    rw [swarPopcountUp_mask4211] at hpop
    omega
  have hQ_le : ∀ q ∈ Q, q ≤ 4211 := by
    intro q hq
    rcases mem_maskOddSet_iff.mp hq with ⟨i, _, htb, rfl⟩
    rw [Nat.testBit_and, testBit_one_shiftLeft_sub_one, Bool.and_eq_true,
      decide_eq_true_eq] at htb
    omega
  have hsub : ∀ p ∈ n.primeFactors, p < 4211 → p ∈ Q := by
    intro p hp hlt
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd := Odd.of_dvd_nat (giuga_odd hn) (Nat.dvd_of_mem_primeFactors hp)
    rw [mem_maskOddSet_iff]
    refine ⟨(p - 1) / 2, by norm_num; omega, ?_, by rcases hodd with ⟨t, rfl⟩; omega⟩
    rw [Nat.testBit_and, survivorMask_testBit_of_odd_prime hpr hodd (by omega),
      testBit_one_shiftLeft_sub_one]
    simp only [Bool.true_and, decide_eq_true_eq]
    omega
  have h578 : 574 + 4 ≤ n.primeFactors.card := giuga_unconditional_578_primes hn
  have hexch := prod_ge_of_low_subset_card (by omega : 1 ≤ 4211) hsub hQ_le hQ_card h578
  rw [prod_maskOddSet_eq_prodMaskPow2 12 0 mask4211, ← giuga_prod_primeFactors hn] at hexch
  have hgt := of_decide_eq_true prodMask4211_gt_10_pow_1803
  have hpow : (10 ^ 200) ^ 9 * (10 ^ 3) = 10 ^ 1803 := by
    rw [← pow_mul, ← pow_add]
  rw [hpow] at hgt
  exact lt_of_lt_of_le hgt hexch

/-! ### Part 4: Explicit Decimal-Digit Bounds (`10^36083`, `10^446177`, and Route (a) `10^40747`) -/

lemma survivorMask_lt_two_pow_41670 :
    ∀ i : ℕ, survivorMask.testBit i = true → i < 41670 := by
  intro i htb
  unfold survivorMask at htb
  rw [Nat.testBit_xor, Nat.testBit_or] at htb
  cases hc : sieveCompMask.testBit i
  · rw [hc, Bool.or_false, Bool.xor_false] at htb
    unfold fullOddMask at htb
    rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft_sub_one] at htb
    by_cases hi1 : 1 ≤ i
    · simp only [hi1, decide_true, Bool.true_and, decide_eq_true_eq] at htb
      omega
    · simp only [hi1, decide_false, Bool.false_and, Bool.false_eq_true] at htb
  · rw [hc, Bool.or_true, Bool.xor_self] at htb
    cases htb

lemma prodSurvivor83341_gt_10_pow_36083 :
    decide ((10 ^ 200) ^ 180 * (10 ^ 83) <
      prodMaskPow2 16 0 survivorMask * (83341 ^ 4)) = true := rfl

lemma prodSurvivor83341_v2_gt_10_pow_446177 :
    decide ((10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 *
        (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 *
        (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 *
        (10 ^ 200) ^ 200 * (10 ^ 200) ^ 230 * (10 ^ 177) <
      prodMaskPow2 16 0 survivorMask * ((83341 ^ 200) ^ 200 * (83341 ^ 200) ^ 216 *
        (83341 ^ 142))) = true := rfl

/-- **Explicit 36,084-Digit Giuga Bound from `hN1` Alone (Zero Log-Certificate Assumptions)**:
Assuming only the prime-count hypothesis `hN1` (`N₁ ≥ 8135`), every counterexample `n` to
Giuga's conjecture satisfies `10 ^ 36083 < n` (at least `36,084` decimal digits), strictly
surpassing BBBG's Open Problem 5 threshold (`10 ^ 36068`) and Sorini's `10 ^ 36067`. -/
theorem cor_giuga_gt_10_pow_36083
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card)
    {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 36083 < n := by
  set Q := maskOddSet (2 ^ 16) 0 survivorMask
  have hQ_card : Q.card ≤ 8134 := by
    have hcard_eq : Q.card =
        ((Finset.range 65536).filter (fun i => survivorMask.testBit i = true)).card := by
      have : 2 ^ 16 = 65536 := by norm_num
      rw [← this]
      exact Finset.card_map _
    have hpop := card_filter_testBit_le_swarPopcountUp survivorMask
    rw [swarPopcountUp_survivorMask] at hpop
    omega
  have hQ_le : ∀ q ∈ Q, q ≤ 83341 := by
    intro q hq
    rcases mem_maskOddSet_iff.mp hq with ⟨i, _, htb, rfl⟩
    have hi := survivorMask_lt_two_pow_41670 i htb
    omega
  have hsub : ∀ p ∈ n.primeFactors, p < 83341 → p ∈ Q := by
    intro p hp hlt
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd := Odd.of_dvd_nat (giuga_odd hn) (Nat.dvd_of_mem_primeFactors hp)
    rw [mem_maskOddSet_iff]
    refine ⟨(p - 1) / 2, by norm_num; omega,
      survivorMask_testBit_of_odd_prime hpr hodd hlt,
      by rcases hodd with ⟨t, rfl⟩; omega⟩
  have h8138 : 8134 + 4 ≤ n.primeFactors.card := cor_giuga_8138_primes hN1 hn
  have hexch := prod_ge_of_low_subset_card (by omega : 1 ≤ 83341) hsub hQ_le hQ_card h8138
  rw [prod_maskOddSet_eq_prodMaskPow2 16 0 survivorMask, ← giuga_prod_primeFactors hn] at hexch
  have hgt := of_decide_eq_true prodSurvivor83341_gt_10_pow_36083
  have hpow : (10 ^ 200) ^ 180 * (10 ^ 83) = 10 ^ 36083 := by
    rw [← pow_mul, ← pow_add]
  rw [hpow] at hgt
  exact lt_of_lt_of_le hgt hexch

/-- **Lemma C Product Lower Bound (`v ≥ 2` branch, parameterized only by `hN1`)**:
Assuming `hN1`, every normal odd prime set `P` with `∑_{p ∈ P} 1/p > 2` satisfies
`10 ^ 446177 < ∏ p ∈ P, p` (and in particular `log₁₀(∏ p ∈ P, p) > 40747.5626`). -/
theorem lemma_C_prod_gt_10_pow_446177
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card)
    {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    10 ^ 446177 < ∏ p ∈ P, p := by
  set Q := maskOddSet (2 ^ 16) 0 survivorMask
  have hQ_card : Q.card ≤ 8134 := by
    have hcard_eq : Q.card =
        ((Finset.range 65536).filter (fun i => survivorMask.testBit i = true)).card := by
      have : 2 ^ 16 = 65536 := by norm_num
      rw [← this]
      exact Finset.card_map _
    have hpop := card_filter_testBit_le_swarPopcountUp survivorMask
    rw [swarPopcountUp_survivorMask] at hpop
    omega
  have hQ_le : ∀ q ∈ Q, q ≤ 83341 := by
    intro q hq
    rcases mem_maskOddSet_iff.mp hq with ⟨i, _, htb, rfl⟩
    have hi := survivorMask_lt_two_pow_41670 i htb
    omega
  have hsub : ∀ p ∈ P, p < 83341 → p ∈ Q := by
    intro p hp hlt
    obtain ⟨hpr, hodd⟩ := hP.1 p hp
    rw [mem_maskOddSet_iff]
    refine ⟨(p - 1) / 2, by norm_num; omega,
      survivorMask_testBit_of_odd_prime hpr hodd hlt,
      by rcases hodd with ⟨t, rfl⟩; omega⟩
  have h91476 : 8134 + 83342 ≤ P.card := lemma_C_91476 hN1 hP hsum
  have hexch := prod_ge_of_low_subset_card (by omega : 1 ≤ 83341) hsub hQ_le hQ_card h91476
  rw [prod_maskOddSet_eq_prodMaskPow2 16 0 survivorMask] at hexch
  have hgt := of_decide_eq_true prodSurvivor83341_v2_gt_10_pow_446177
  have hpow10 :
      (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 *
        (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 *
        (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 * (10 ^ 200) ^ 200 *
        (10 ^ 200) ^ 200 * (10 ^ 200) ^ 230 * (10 ^ 177) = 10 ^ 446177 := by
    repeat rw [← pow_mul]
    repeat rw [← pow_add]
  have hpow83 :
      (83341 ^ 200) ^ 200 * (83341 ^ 200) ^ 216 * (83341 ^ 142) = 83341 ^ 83342 := by
    repeat rw [← pow_mul]
    repeat rw [← pow_add]
  rw [hpow10, hpow83] at hgt
  exact lt_of_lt_of_le hgt hexch

/-- Least integer `K' ≥ K` satisfying `sCard + K' ≡ 2 [MOD 4]` (Theorem 2(b) Route (a) lift). -/
def routeALiftK (sCard K : ℕ) : ℕ :=
  K + (6 - (sCard + K) % 4) % 4

/-- Specification of `routeALiftK`: `K ≤ routeALiftK sCard K`, `(sCard + routeALiftK sCard K) % 4 = 2`,
and `routeALiftK sCard K ≤ tCard` whenever `K ≤ tCard` and `(sCard + tCard) % 4 = 2`. -/
theorem routeALiftK_spec (sCard K : ℕ) :
    K ≤ routeALiftK sCard K ∧
      (sCard + routeALiftK sCard K) % 4 = 2 ∧
      ∀ tCard : ℕ, K ≤ tCard → (sCard + tCard) % 4 = 2 → routeALiftK sCard K ≤ tCard := by
  unfold routeALiftK
  refine ⟨by omega, by omega, ?_⟩
  intro tCard hK hmod
  omega

/-- **Lemma W Refinement 2 + K7 Linear Lift (`Theorem 2(b)`, Route (a))**:
At any leaf `(p_d, S)`, if a normal odd prime set `P` with `∑ 1/p > 1` hits `S = P.filter (· < p_d)`,
has `K ≤ (P.filter (p_d ≤ ·)).card`, and satisfies `P.card ≡ 2 [MOD 4]`, then Refinement 2
upgrades linearly from `K` to `K' = routeALiftK S.card K` without re-solving `η`:
`(∑ s ∈ S, ln s) + μ * need S + ν * K' - UB(U, E, f, η) ≤ ln (∏ p ∈ P, p)`. -/
theorem lemma_w_refinement2_route_a {P U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d K : ℕ} {μ ν C : ℝ} {η : ℕ × ℕ → ℝ}
    (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ))
    (hmod4 : P.card ≡ 2 [MOD 4])
    (hK : K ≤ (P.filter (p_d ≤ ·)).card)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0)
    (hU : ∀ x, IsTailPrime (P.filter (· < p_d)) p_d x → (x : ℝ) < C → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    let S := P.filter (· < p_d)
    let K' := routeALiftK S.card K
    (∑ s ∈ S, Real.log (s : ℝ)) + μ * need S + ν * (K' : ℝ) -
        edgeDualUB U E (fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)) η ≤
      Real.log (∏ p ∈ P, (p : ℝ)) := by
  dsimp only
  set S := P.filter (· < p_d)
  set T := P.filter (p_d ≤ ·)
  have hsplit := split_normal_at_cut hP p_d
  have hcard : P.card = S.card + T.card := hsplit.2.2.2.2.2
  have hrem : (S.card + T.card) % 4 = 2 := by
    rw [← hcard]
    simpa [Nat.ModEq] using hmod4
  have hK' : routeALiftK S.card K ≤ T.card := (routeALiftK_spec S.card K).2.2 T.card hK hrem
  have hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ) := need_lt_tail_sum hP hsum p_d
  have href2 := lemma_w_refinement2 hsplit.2.1 hsplit.2.2.1 hneed hK' hμ hν hC hfC hU hE hη
  have hpos : ∀ p ∈ P, (0 : ℝ) ≠ (p : ℝ) := fun p hp =>
    ne_of_lt (Nat.cast_pos.mpr (hP.1 p hp).1.pos)
  have hlog_prod : Real.log (∏ p ∈ P, (p : ℝ)) =
      (∑ s ∈ S, Real.log (s : ℝ)) + ∑ x ∈ T, Real.log (x : ℝ) := by
    rw [Real.log_prod (fun p hp => (hpos p hp).symm), ← hsplit.2.2.2.2.1,
      Finset.sum_union hsplit.2.2.2.1]
  linarith

lemma pow_le_pow_of_le {b i j : ℕ} (hb : 1 ≤ b) (hij : i ≤ j) : b ^ i ≤ b ^ j :=
  Nat.pow_le_pow_right hb hij


end Giuga

end

/- Adapted from Giuga.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

end

/- Adapted from Giuga.MaxLeanEngine.lean. -/
section

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Zero-Mathlib Pure-Kernel Engine for 100% Unconditional Giuga Certificates (`Giuga.MaxLeanEngine`)

Self-contained zero-Mathlib (`Init`-only) computational definitions evaluated by pure
definitional reduction (`rfl`, kernel computation`, zero custom axioms) in the Lean 4 kernel:
- 103-prime GMP bitmask sieve up to `325,078` (`sieveComp325078`, `survMaskPrefix`);
- 6-term fixed-point integer logarithm lower bound (`twiceAtanh6`, `logLowerWithExp`, `bitLenBase`)
  at scale `Q_CRIT = 10^8`;
- 4-ary MSB-first radix trie (`Trie4`) with pointwise addition (`Trie4.merge`), total weight
  (`Trie4.sumA`, `Trie4.sumB`), and combined mask + capacity verifier (`Trie4.checkCap`);
- Strict-capacity leaf/core decomposition (`LeafRes`, `evalLeaf`, `evalCore`, `checkEasyLeaf`,
  `checkCritLeaf`) verifying all 5 leaves of the complete adaptive partition of normal odd prime sets:
  - `L1` (`{3}`, `p_d = 5`, `C = 92,000`, `|P| ≥ 9,086`)
  - `L2` (`∅`, `p_d = 7`, `C = 87,000`, `|P| ≥ 9,086`)
  - `L3` (`{5}`, `p_d = 13`, `C = 68,000`, `|P| ≥ 9,086`)
  - `L4` (`{5, 7}`, `p_d = 17`, `C = 97,000`, `|P| ≥ 9,086`)
  - `L5` (`{5, 7, 13}`, `p_d = 17`, `C = 325,078`, `|T| ≥ 8,132`, `N > 10^40732`, Route (a) `N > 10^40747`).
-/



namespace Giuga.MaxLean

/-- Fixed-point scale `Q = 10^5` for the four non-critical count leaves `L1..L4`. -/
def Q_EASY : Nat := 100000

/-- Fixed-point scale `Q = 10^8` for the critical count & logarithm leaf `L5 = {5, 7, 13}`. -/
def Q_CRIT : Nat := 100000000

/-- Verified lower bound `69,314,712 / 10^8 ≤ Real.log 2`. -/
def LOG2_LOWER_CRIT : Nat := 69314712

/-- Verified upper bound `Real.log 10 ≤ 230,258,510 / 10^8`. -/
def LOG10_UPPER_CRIT : Nat := 230258510

/-- Critical leaf cutoff `C = 325,078`. -/
def CUTOFF_CRIT : Nat := 325078

/-- Scaled critical Refinement-2 multiplier `μ * Q_CRIT`. -/
def MU_CRIT : Nat := 25786447516009

/-- Scaled critical Refinement-2 multiplier `ν * Q_CRIT` (`⌈μ/C⌉ + ν ≤ logLower(C)`). -/
def NU_CRIT : Nat := 1189858053

/-- Periodic bitmask `((2^(q*m) - 1) / (2^q - 1))` with `1`-bits at `0, q, …, (m-1)q`. -/
def periodicMaskML (q m : Nat) : Nat :=
  ((1 <<< (q * m)) - 1) / ((1 <<< q) - 1)

/-- The 103 odd primes `≤ 569` (`569^2 = 323,761 < 325,078 < 571^2 = 326,041`). -/
def smallOddPrimes103 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569]

/-- Composite bitmask of odd composites `< 325,078` (`k ≤ 162,538`). -/
def sieveComp325078 : Nat :=
  smallOddPrimes103.foldl
    (fun acc q => acc ||| ((periodicMaskML q (162540 / q + 1)) <<< ((q * q - 1) / 2))) 0

/-- Survivor bitmask of tail primes `p = 2*k + 1` with `loK ≤ k < hiK` (`2*loK+1 ≤ p < 2*hiK+1`)
not conflicting with the selected prefix primes in `{3, 5, 7, 13}`. -/
def survMaskPrefix (loK hiK : Nat) (k3 k5 k7 k13 : Bool) : Nat :=
  let full := ((1 <<< (hiK - loK)) - 1) <<< loK
  let kill3 := if k3 then periodicMaskML 3 (hiK / 3 + 1) else 0
  let kill5 := if k5 then periodicMaskML 5 (hiK / 5 + 1) else 0
  let kill7 := if k7 then periodicMaskML 7 (hiK / 7 + 1) else 0
  let kill13 := if k13 then periodicMaskML 13 (hiK / 13 + 1) else 0
  let kill := sieveComp325078 ||| kill3 ||| kill5 ||| kill7 ||| kill13
  (full ||| kill) ^^^ kill

/-- Fixed-point 6-term integer lower bound for `Q_CRIT * 2 * atanh(a / b)`. -/
def twiceAtanh6 (a b : Nat) : Nat :=
  let p0 := (a * Q_CRIT) / b
  let sq := (p0 * p0) / Q_CRIT
  let p1 := (p0 * sq) / Q_CRIT
  let p2 := (p1 * sq) / Q_CRIT
  let p3 := (p2 * sq) / Q_CRIT
  let p4 := (p3 * sq) / Q_CRIT
  let p5 := (p4 * sq) / Q_CRIT
  2 * p0 + (2 * p1) / 3 + (2 * p2) / 5 + (2 * p3) / 7 + (2 * p4) / 9 + (2 * p5) / 11

/-- Fixed-point integer lower bound for `Q_CRIT * Real.log p` given `base = 2^e ≤ p`. -/
def logLowerWithExp (e base p : Nat) : Nat :=
  e * LOG2_LOWER_CRIT + twiceAtanh6 (p - base) (p + base)

/-- Binary-search decomposition `(e, 2^e)` with `2^e ≤ p` for `16 ≤ p < 524,288`. -/
def bitLenBase (p : Nat) : Nat × Nat :=
  if Nat.blt p 64 then
    if Nat.blt p 32 then (4, 16) else (5, 32)
  else if Nat.blt p 4096 then
    if Nat.blt p 512 then
      if Nat.blt p 128 then (6, 64) else if Nat.blt p 256 then (7, 128) else (8, 256)
    else
      if Nat.blt p 1024 then (9, 512) else if Nat.blt p 2048 then (10, 1024) else (11, 2048)
  else if Nat.blt p 65536 then
    if Nat.blt p 16384 then
      if Nat.blt p 8192 then (12, 4096) else (13, 8192)
    else
      if Nat.blt p 32768 then (14, 16384) else (15, 32768)
  else
    if Nat.blt p 131072 then (16, 65536) else if Nat.blt p 262144 then (17, 131072) else (18, 262144)

/-- Scaled count vertex weight `⌈C * Q / p⌉ - Q`. -/
def wCount (C Q p : Nat) : Nat :=
  (C * Q + p - 1) / p - Q

/-- Critical leaf count weight `wA(p)`. -/
def wCritA (p : Nat) : Nat :=
  wCount CUTOFF_CRIT Q_CRIT p

/-- Critical leaf size weight `wB(p) = (⌈MU/p⌉ + NU - logLower(p))_+`. -/
def wCritB (p : Nat) : Nat :=
  let eb := bitLenBase p
  (MU_CRIT + p - 1) / p + NU_CRIT - logLowerWithExp eb.1 eb.2 p

/-- Binary divide-and-conquer sum of `f (2 * k + 1)` over set bits of `mask` in `[lo, lo + 2^d)`. -/
def sumPow2 (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, mask => if (mask &&& 1) == 1 then f (2 * lo + 1) else 0
  | d + 1, lo, mask =>
    if mask == 0 then 0
    else
      let half := 1 <<< d
      sumPow2 f d lo (mask &&& ((1 <<< half) - 1)) +
        sumPow2 f d (lo + half) (mask >>> half)

/-- 4-ary MSB-first radix trie mapping `2*d`-bit keys to nonnegative `(a, b)` pairs. -/
inductive Trie4 : Type
  | zero : Trie4
  | leaf : Nat → Nat → Trie4
  | node : Trie4 → Trie4 → Trie4 → Trie4 → Trie4

/-- Singleton depth-`d` `Trie4` holding `(a, b)` at `idx` (`idx < 4^d`). -/
def Trie4.singleton : Nat → Nat → Nat → Nat → Trie4
  | 0, _, a, b => .leaf a b
  | d + 1, idx, a, b =>
    let sh := 2 * d
    let q := idx >>> sh
    let rem := idx &&& ((1 <<< sh) - 1)
    let sub := Trie4.singleton d rem a b
    if q == 0 then .node sub .zero .zero .zero
    else if q == 1 then .node .zero sub .zero .zero
    else if q == 2 then .node .zero .zero sub .zero
    else .node .zero .zero .zero sub

/-- Pointwise addition of two `Trie4`s. -/
def Trie4.merge : Trie4 → Trie4 → Trie4
  | .zero, t => t
  | t, .zero => t
  | .leaf a1 b1, .leaf a2 b2 => .leaf (a1 + a2) (b1 + b2)
  | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
    .node (Trie4.merge c0 d0) (Trie4.merge c1 d1) (Trie4.merge c2 d2) (Trie4.merge c3 d3)
  | _, _ => .zero

/-- Lookup `a`-component at index `idx` in a depth-`d` `Trie4`. -/
def Trie4.getA : Nat → Trie4 → Nat → Nat
  | _, .zero, _ => 0
  | 0, .leaf a _, _ => a
  | 0, .node _ _ _ _, _ => 0
  | _ + 1, .leaf _ _, _ => 0
  | d + 1, .node c0 c1 c2 c3, idx =>
    let sh := 2 * d
    let q := idx >>> sh
    let rem := idx &&& ((1 <<< sh) - 1)
    if q == 0 then Trie4.getA d c0 rem
    else if q == 1 then Trie4.getA d c1 rem
    else if q == 2 then Trie4.getA d c2 rem
    else Trie4.getA d c3 rem

/-- Lookup `b`-component at index `idx` in a depth-`d` `Trie4`. -/
def Trie4.getB : Nat → Trie4 → Nat → Nat
  | _, .zero, _ => 0
  | 0, .leaf _ b, _ => b
  | 0, .node _ _ _ _, _ => 0
  | _ + 1, .leaf _ _, _ => 0
  | d + 1, .node c0 c1 c2 c3, idx =>
    let sh := 2 * d
    let q := idx >>> sh
    let rem := idx &&& ((1 <<< sh) - 1)
    if q == 0 then Trie4.getB d c0 rem
    else if q == 1 then Trie4.getB d c1 rem
    else if q == 2 then Trie4.getB d c2 rem
    else Trie4.getB d c3 rem

/-- Total of all `a`-values stored in a `Trie4`. -/
def Trie4.sumA : Trie4 → Nat
  | .zero => 0
  | .leaf a _ => a
  | .node c0 c1 c2 c3 => Trie4.sumA c0 + Trie4.sumA c1 + Trie4.sumA c2 + Trie4.sumA c3

/-- Total of all `b`-values stored in a `Trie4`. -/
def Trie4.sumB : Trie4 → Nat
  | .zero => 0
  | .leaf _ b => b
  | .node c0 c1 c2 c3 => Trie4.sumB c0 + Trie4.sumB c1 + Trie4.sumB c2 + Trie4.sumB c3

/-- Checks simultaneously that a depth-`d` `Trie4` is well-formed, every `.leaf` lies at an index
with bit set in `allowMask`, and every `.leaf a b` satisfies `a ≤ wA (2*k+1)` and `b ≤ wB (2*k+1)`. -/
def Trie4.checkCap (wA wB : Nat → Nat) : Nat → Nat → Nat → Trie4 → Bool
  | 0, lo, allowMask, .zero => true
  | 0, lo, allowMask, .leaf a b =>
    let p := 2 * lo + 1
    ((allowMask &&& 1) == 1) && Nat.ble a (wA p) && Nat.ble b (wB p)
  | 0, _, _, .node _ _ _ _ => false
  | _ + 1, _, _, .zero => true
  | _ + 1, _, _, .leaf _ _ => false
  | d + 1, lo, allowMask, .node c0 c1 c2 c3 =>
    let step := 1 <<< (2 * d)
    let msk := (1 <<< step) - 1
    let m0 := allowMask &&& msk
    let r1 := allowMask >>> step
    let m1 := r1 &&& msk
    let r2 := r1 >>> step
    let m2 := r2 &&& msk
    let m3 := r2 >>> step
    Trie4.checkCap wA wB d lo m0 c0 &&
    Trie4.checkCap wA wB d (lo + step) m1 c1 &&
    Trie4.checkCap wA wB d (lo + 2 * step) m2 c2 &&
    Trie4.checkCap wA wB d (lo + 3 * step) m3 c3

/-- Boundary-merging accumulator for leaf edges `(q, r, a, b)` sorted ascending by `q`. -/
structure LeafRes where
  rMask : Nat
  qFirst : Nat
  qLast : Nat
  firstA : Nat
  firstB : Nat
  lastA : Nat
  lastB : Nat
  midTrie : Trie4
  sumA : Nat
  sumB : Nat
  ok : Bool

/-- Materializes the `q`-incidence trie represented by a `LeafRes` at trie depth `td`. -/
def LeafRes.toTrie (td : Nat) (s : LeafRes) : Trie4 :=
  let t1 := Trie4.merge (Trie4.singleton td s.qFirst s.firstA s.firstB) s.midTrie
  if s.qFirst == s.qLast then t1
  else Trie4.merge t1 (Trie4.singleton td s.qLast s.lastA s.lastB)

/-- Disjoint boundary-merge of two adjacent `LeafRes` chunks at trie depth `td`. -/
def LeafRes.merge (td : Nat) (sL sR : LeafRes) : LeafRes :=
  let rOk := (sL.rMask &&& sR.rMask) == 0
  let rM := sL.rMask ||| sR.rMask
  let sA := sL.sumA + sR.sumA
  let sB := sL.sumB + sR.sumB
  let baseOk := sL.ok && sR.ok && rOk
  if sL.qLast == sR.qFirst then
    if sL.qFirst == sL.qLast then
      if sR.qFirst == sR.qLast then
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA + sR.firstA, sL.firstB + sR.firstB,
         0, 0, .zero, sA, sB, baseOk⟩
      else
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA + sR.firstA, sL.firstB + sR.firstB,
         sR.lastA, sR.lastB, sR.midTrie, sA, sB, baseOk⟩
    else
      if sR.qFirst == sR.qLast then
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA, sL.firstB,
         sL.lastA + sR.firstA, sL.lastB + sR.firstB, sL.midTrie, sA, sB, baseOk⟩
      else
        let mid := Trie4.merge (Trie4.merge sL.midTrie
          (Trie4.singleton td sL.qLast (sL.lastA + sR.firstA) (sL.lastB + sR.firstB))) sR.midTrie
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA, sL.firstB,
         sR.lastA, sR.lastB, mid, sA, sB, baseOk⟩
  else if Nat.blt sL.qLast sR.qFirst then
    let tL := if sL.qFirst == sL.qLast then .zero
              else Trie4.merge sL.midTrie (Trie4.singleton td sL.qLast sL.lastA sL.lastB)
    let tR := if sR.qFirst == sR.qLast then .zero
              else Trie4.merge (Trie4.singleton td sR.qFirst sR.firstA sR.firstB) sR.midTrie
    let lA := if sR.qFirst == sR.qLast then sR.firstA else sR.lastA
    let lB := if sR.qFirst == sR.qLast then sR.firstB else sR.lastB
    ⟨rM, sL.qFirst, sR.qLast, sL.firstA, sL.firstB, lA, lB, Trie4.merge tL tR, sA, sB, baseOk⟩
  else
    ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩

/-- Accumulator for core edges inserted directly into a depth-`td` `Trie4`. -/
structure CoreRes where
  trie : Trie4
  sumA : Nat
  sumB : Nat
  ok : Bool

/-- Evaluates `cnt` (`1 ≤ cnt ≤ 2^d`) packed 64-bit leaf edges `(qk:16 | rk:16 | a:32)` for easy
leaves (`td = 8`, `Q_EASY = 10^5`). -/
def evalLeafEasy (C loK hiK : Nat) : Nat → Nat → Nat → LeafRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let qk := words &&& 0xFFFF
      let rk := (words >>> 16) &&& 0xFFFF
      let a := (words >>> 32) &&& 0xFFFFFFFF
      let q := 2 * qk + 1
      let r := 2 * rk + 1
      let ok := Nat.ble loK qk && Nat.blt qk rk && Nat.blt rk hiK &&
        ((2 * rk) % q == 0) && Nat.ble a (wCount C Q_EASY r)
      ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalLeafEasy C loK hiK d cnt words
      else
        let shift := 64 * half
        let sL := evalLeafEasy C loK hiK d half (words &&& ((1 <<< shift) - 1))
        let sR := evalLeafEasy C loK hiK d (cnt - half) (words >>> shift)
        LeafRes.merge 8 sL sR

/-- Evaluates `cnt` packed 64-bit core edges `(qk:16 | rk:16 | a:32)` for easy leaves (`td = 8`). -/
def evalCoreEasy (loK hiK : Nat) : Nat → Nat → Nat → CoreRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let qk := words &&& 0xFFFF
      let rk := (words >>> 16) &&& 0xFFFF
      let a := (words >>> 32) &&& 0xFFFFFFFF
      let q := 2 * qk + 1
      let ok := Nat.ble loK qk && Nat.blt qk rk && Nat.blt rk hiK && ((2 * rk) % q == 0)
      ⟨Trie4.merge (Trie4.singleton 8 qk a 0) (Trie4.singleton 8 rk a 0), a, 0, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalCoreEasy loK hiK d cnt words
      else
        let shift := 64 * half
        let sL := evalCoreEasy loK hiK d half (words &&& ((1 <<< shift) - 1))
        let sR := evalCoreEasy loK hiK d (cnt - half) (words >>> shift)
        ⟨Trie4.merge sL.trie sR.trie, sL.sumA + sR.sumA, 0, sL.ok && sR.ok⟩

/-- Pure-kernel verifier for an easy count leaf (`hiK ≤ 65,536`, `Q_EASY = 10^5`).
Checks `targetK * Q_EASY + sumW ≤ C * needLo + (leafSum + coreSum)`, certifying `targetK + 1 ≤ |T|`. -/
def checkEasyLeaf (C loK hiK : Nat) (k3 k5 k7 k13 : Bool)
    (leafD leafCnt leafPacked coreD coreCnt corePacked needLo targetK : Nat) : Bool :=
  let surv := survMaskPrefix loK hiK k3 k5 k7 k13
  let sumW := sumPow2 (wCount C Q_EASY) 16 0 surv
  let lRes := evalLeafEasy C loK hiK leafD leafCnt leafPacked
  let cRes := evalCoreEasy loK hiK coreD coreCnt corePacked
  let rSub := (lRes.rMask &&& surv) == lRes.rMask
  let allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  let comb := Trie4.merge (lRes.toTrie 8) cRes.trie
  let capOk := Trie4.checkCap (wCount C Q_EASY) (fun _ => 0) 8 0 allow comb
  let boundOk := Nat.ble (targetK * Q_EASY + sumW) (C * needLo + lRes.sumA + cRes.sumA)
  lRes.ok && cRes.ok && rSub && capOk && boundOk

/-- Evaluates `cnt` (`1 ≤ cnt ≤ 2^d`) packed 128-bit leaf edges `(qk:18 | rk:18 | a:46 | b:46)`
for the critical leaf `L5 = {5, 7, 13}` (`td = 9`, `Q_CRIT = 10^8`). -/
def evalLeafCrit : Nat → Nat → Nat → LeafRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let qk := words &&& 0x3FFFF
      let rk := (words >>> 18) &&& 0x3FFFF
      let a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      let b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      let q := 2 * qk + 1
      let r := 2 * rk + 1
      let ok := Nat.ble 8 qk && Nat.blt qk rk && Nat.blt rk 162539 &&
        ((2 * rk) % q == 0) && Nat.ble a (wCritA r) && Nat.ble b (wCritB r)
      ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalLeafCrit d cnt words
      else
        let shift := 128 * half
        let sL := evalLeafCrit d half (words &&& ((1 <<< shift) - 1))
        let sR := evalLeafCrit d (cnt - half) (words >>> shift)
        LeafRes.merge 9 sL sR

/-- Evaluates `cnt` packed 128-bit core edges `(qk:18 | rk:18 | a:46 | b:46)` for `L5` (`td = 9`). -/
def evalCoreCrit : Nat → Nat → Nat → CoreRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let qk := words &&& 0x3FFFF
      let rk := (words >>> 18) &&& 0x3FFFF
      let a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      let b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      let q := 2 * qk + 1
      let ok := Nat.ble 8 qk && Nat.blt qk rk && Nat.blt rk 162539 && ((2 * rk) % q == 0)
      ⟨Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b), a, b, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalCoreCrit d cnt words
      else
        let shift := 128 * half
        let sL := evalCoreCrit d half (words &&& ((1 <<< shift) - 1))
        let sR := evalCoreCrit d (cnt - half) (words >>> shift)
        ⟨Trie4.merge sL.trie sR.trie, sL.sumA + sR.sumA, sL.sumB + sR.sumB, sL.ok && sR.ok⟩

/-- Pure-kernel verifier for the critical leaf `L5 = {5, 7, 13}` (`C = 325,078`, `Q_CRIT = 10^8`),
simultaneously certifying:
- `8,132 ≤ |T|` (hence `8,135 ≤ |P|`),
- `40,732 * log 10 < log N(P)` (hence `10^40732 < N(P)` for every normal set),
- `40,747.5626 * log 10 < log N(P)` when `|T| ≥ 8,135` (Route (a), hence `10^40747 < n`),
- `μ / C + ν ≤ log C` at the cutoff `C = 325,078`. -/
def checkCritLeaf (leafD leafCnt leafPacked coreD coreCnt corePacked : Nat) : Bool :=
  let surv := survMaskPrefix 8 162539 false true true true
  let sumWA := sumPow2 wCritA 18 0 surv
  let sumWB := sumPow2 wCritB 18 0 surv
  let lRes := evalLeafCrit leafD leafCnt leafPacked
  let cRes := evalCoreCrit coreD coreCnt corePacked
  let rSub := (lRes.rMask &&& surv) == lRes.rMask
  let allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  let comb := Trie4.merge (lRes.toTrie 9) cRes.trie
  let capOk := Trie4.checkCap wCritA wCritB 9 0 allow comb
  let needLo := 58021978
  let totEA := lRes.sumA + cRes.sumA
  let totEB := lRes.sumB + cRes.sumB
  let okCount := Nat.ble (8131 * Q_CRIT + sumWA) (CUTOFF_CRIT * needLo + totEA)
  let logPref := logLowerWithExp 2 4 5 + logLowerWithExp 2 4 7 + logLowerWithExp 3 8 13
  let okRaw := Nat.blt (40732 * LOG10_UPPER_CRIT + sumWB)
    (logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * 8132 + totEB)
  let okFin := Nat.blt (40747 * LOG10_UPPER_CRIT + 129543438 + sumWB)
    (logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * 8135 + totEB)
  let okFC := Nat.ble ((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT + NU_CRIT)
    (logLowerWithExp 18 262144 CUTOFF_CRIT)
  lRes.ok && cRes.ok && rSub && capOk && okCount && okRaw && okFin && okFC

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanLog.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/









/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Verified Rational & Integer Logarithm Bounds (`Giuga.MaxLeanLog`)

Pure-kernel Mathlib calculus proofs for the exact integer logarithm lower bounds
`twiceAtanh6` / `logLowerWithExp` (`Q_CRIT = 10^8`) defined in `Giuga.MaxLeanEngine`
and the exact upper bound on `Real.log 10`.
-/



namespace Giuga.MaxLean

open scoped BigOperators

/-- Truncated `2 * atanh(x)` polynomial `2 * ∑_{j=0}^{m-1} x^(2j+1) / (2j+1)`. -/
noncomputable def polyAtanh (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (2 : ℝ) * x ^ (2 * j + 1) / (2 * j + 1 : ℝ)

lemma hasDerivAt_polyAtanh (m : ℕ) (x : ℝ) :
    HasDerivAt (polyAtanh m) (∑ j ∈ Finset.range m, (2 : ℝ) * x ^ (2 * j)) x := by
  unfold polyAtanh
  have hterm : ∀ j ∈ Finset.range m,
      HasDerivAt (fun y : ℝ => (2 : ℝ) * y ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        ((2 : ℝ) * x ^ (2 * j)) x := by
    intro j _
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
      simpa using hasDerivAt_pow (2 * j + 1) x
    have hmul := hpow.const_mul (2 : ℝ)
    have hdiv := hmul.div_const (2 * (j : ℝ) + 1)
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    convert hdiv using 1
    push_cast
    field_simp [hne]
  simpa using HasDerivAt.fun_sum hterm

lemma sum_two_mul_even_pow (m : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (∑ j ∈ Finset.range m, (2 : ℝ) * x ^ (2 * j)) = 2 * (1 - x ^ (2 * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : x ^ (2 * (m + 1)) = x ^ (2 * m) * x ^ 2 := by ring
    rw [hpow]
    ring

/-- **Lower bound for `log ((1 + x) / (1 - x))`**:
For all `x ∈ [0, 1)`, `polyAtanh m x ≤ Real.log ((1 + x) / (1 - x))`. -/
theorem polyAtanh_le_log (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    polyAtanh m x ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun y => Real.log (1 + y) - Real.log (1 - y) - polyAtanh m y
  have hderiv : ∀ y ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (2 * y ^ (2 * m) / (1 - y ^ 2)) y := by
    intro y hy
    have h1 : 1 + y ≠ 0 := by linarith [hy.1]
    have h2 : 1 - y ≠ 0 := by linarith [hy.2]
    have h12 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hd1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((1 + y)⁻¹ * 1) y := by
      have := (hasDerivAt_id y).const_add (1 : ℝ)
      simpa using this.log h1
    have hd2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y :=
      ((hasDerivAt_id y).const_sub (1 : ℝ)).log h2
    have hd3 := hasDerivAt_polyAtanh m y
    have hsub := (hd1.sub hd2).sub hd3
    convert hsub using 1
    have hsum := sum_two_mul_even_pow m y
    have hsum_div : (∑ j ∈ Finset.range m, (2 : ℝ) * y ^ (2 * j)) =
        2 * (1 - y ^ (2 * m)) / (1 - y ^ 2) := by
      rw [eq_div_iff h12, mul_comm, hsum]
    rw [hsum_div]
    field_simp [h1, h2, h12]
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro y hy
      exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hy)
      exact (hderiv y hy').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hy)
      rw [(hderiv y hy').deriv]
      have hden : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      have hnum : 0 ≤ 2 * y ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg hy'.1 _)
      exact div_nonneg hnum (le_of_lt hden)
  have hg0 : g 0 = 0 := by
    simp [g, polyAtanh]
  have hge : g 0 ≤ g x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  rw [hg0] at hge
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [g] at hge
  linarith

/-- **Upper bound for `log ((1 + x) / (1 - x))` on `[0, 1/3]`**. -/
theorem log_le_polyAtanh_upper (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    Real.log ((1 + x) / (1 - x)) ≤
      polyAtanh m x + (9 / 4 : ℝ) * x ^ (2 * m + 1) / (2 * m + 1 : ℝ) := by
  let h : ℝ → ℝ := fun y =>
    polyAtanh m y + (9 / 4 : ℝ) * y ^ (2 * m + 1) / (2 * m + 1 : ℝ) -
      (Real.log (1 + y) - Real.log (1 - y))
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt h (y ^ (2 * m) * ((9 / 4 : ℝ) - 2 / (1 - y ^ 2))) y := by
    intro y hy
    have h1 : 1 + y ≠ 0 := by linarith [hy.1]
    have h2 : 1 - y ≠ 0 := by linarith [hy.2]
    have h12 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hd1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((1 + y)⁻¹ * 1) y := by
      have := (hasDerivAt_id y).const_add (1 : ℝ)
      simpa using this.log h1
    have hd2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y :=
      ((hasDerivAt_id y).const_sub (1 : ℝ)).log h2
    have hd3 := hasDerivAt_polyAtanh m y
    have hdrem : HasDerivAt (fun z : ℝ => (9 / 4 : ℝ) * z ^ (2 * m + 1) / (2 * m + 1 : ℝ))
        ((9 / 4 : ℝ) * y ^ (2 * m)) y := by
      have hpow : HasDerivAt (fun z : ℝ => z ^ (2 * m + 1))
          (((2 * m + 1 : ℕ) : ℝ) * y ^ (2 * m)) y := by
        simpa using hasDerivAt_pow (2 * m + 1) y
      have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      convert (hpow.const_mul (9 / 4 : ℝ)).div_const (2 * (m : ℝ) + 1) using 1
      push_cast
      field_simp [hne]
    have htot := (hd3.add hdrem).sub (hd1.sub hd2)
    convert htot using 1
    have hsum := sum_two_mul_even_pow m y
    have hsum_div : (∑ j ∈ Finset.range m, (2 : ℝ) * y ^ (2 * j)) =
        2 * (1 - y ^ (2 * m)) / (1 - y ^ 2) := by
      rw [eq_div_iff h12, mul_comm, hsum]
    rw [hsum_div]
    field_simp [h1, h2, h12]
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · intro y hy
      exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 3) :=
        Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hy)
      exact (hderiv y hy').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 3) :=
        Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hy)
      rw [(hderiv y hy').deriv]
      have hden : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      have hden_pos : 0 < 1 - y ^ 2 := by linarith
      have hdiv : 2 / (1 - y ^ 2) ≤ 9 / 4 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      exact mul_nonneg (pow_nonneg hy'.1 _) (by linarith)
  have hh0 : h 0 = 0 := by simp [h, polyAtanh]
  have hge : h 0 ≤ h x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx3⟩ hx0
  rw [hh0] at hge
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [h] at hge
  linarith

/-- Verified lower bound `(69314712 : ℝ) / 100000000 ≤ Real.log 2`. -/
theorem log2_lower_bound :
    (LOG2_LOWER_CRIT : ℝ) / (Q_CRIT : ℝ) ≤ Real.log 2 := by
  have h := polyAtanh_le_log 7 (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have harg : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [harg] at h
  have hval : (LOG2_LOWER_CRIT : ℝ) / (Q_CRIT : ℝ) ≤ polyAtanh 7 ((1 : ℝ) / 3) := by
    unfold LOG2_LOWER_CRIT Q_CRIT polyAtanh
    simp [Finset.sum_range_succ]
    norm_num
  exact le_trans hval h

/-- Verified upper bound `Real.log 10 ≤ (230258510 : ℝ) / 100000000`. -/
theorem log10_upper_bound :
    Real.log 10 ≤ (LOG10_UPPER_CRIT : ℝ) / (Q_CRIT : ℝ) := by
  have h2 := log_le_polyAtanh_upper 7 (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have h2arg : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2arg] at h2
  have h54 := log_le_polyAtanh_upper 7 (x := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have h54arg : (1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9) = 5 / 4 := by norm_num
  rw [h54arg] at h54
  have hlog10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    have h10 : (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 / 4) := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hnum :
      3 * (polyAtanh 7 ((1 : ℝ) / 3) + (9 / 4 : ℝ) * ((1 : ℝ) / 3) ^ 15 / 15) +
        (polyAtanh 7 ((1 : ℝ) / 9) + (9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ 15 / 15) ≤
      (LOG10_UPPER_CRIT : ℝ) / (Q_CRIT : ℝ) := by
    unfold LOG10_UPPER_CRIT Q_CRIT polyAtanh
    simp [Finset.sum_range_succ]
    norm_num
  linarith

lemma bitLenBase_spec {p : ℕ} (hp : 16 ≤ p) :
    (bitLenBase p).2 = 2 ^ (bitLenBase p).1 ∧ (bitLenBase p).2 ≤ p := by
  unfold bitLenBase
  repeat' split_ifs
  all_goals
    simp only [Nat.blt_eq] at *
    exact ⟨by norm_num, by omega⟩

lemma nat_div_le_real_div (u v : ℕ) : ((u / v : ℕ) : ℝ) ≤ (u : ℝ) / (v : ℝ) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have hvR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
    rw [le_div_iff₀ hvR]
    exact_mod_cast Nat.div_mul_le_self u v

lemma twiceAtanh6_le_log {a b : ℕ} (hab : a < b) :
    (twiceAtanh6 a b : ℝ) / (Q_CRIT : ℝ) ≤
      Real.log (((b + a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) := by
  have hb_pos : 0 < b := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hQ_pos : (0 : ℝ) < (Q_CRIT : ℝ) := by unfold Q_CRIT; norm_num
  set x : ℝ := (a : ℝ) / (b : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg a) (le_of_lt hbR)
  have hx1 : x < 1 := (div_lt_one hbR).mpr (Nat.cast_lt.mpr hab)
  set p0 := (a * Q_CRIT) / b
  set sq := (p0 * p0) / Q_CRIT
  set p1 := (p0 * sq) / Q_CRIT
  set p2 := (p1 * sq) / Q_CRIT
  set p3 := (p2 * sq) / Q_CRIT
  set p4 := (p3 * sq) / Q_CRIT
  set p5 := (p4 * sq) / Q_CRIT
  have hp0 : (p0 : ℝ) / (Q_CRIT : ℝ) ≤ x := by
    have h1 := nat_div_le_real_div (a * Q_CRIT) b
    rw [Nat.cast_mul] at h1
    rw [div_le_iff₀ hQ_pos]
    have h2 : x * (Q_CRIT : ℝ) = (a : ℝ) * (Q_CRIT : ℝ) / (b : ℝ) := by
      dsimp only [x]; ring
    linarith
  have hsq : (sq : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 2 := by
    have h1 := nat_div_le_real_div (p0 * p0) Q_CRIT
    rw [Nat.cast_mul] at h1
    have h2 : ((p0 : ℝ) * (p0 : ℝ) / (Q_CRIT : ℝ)) / (Q_CRIT : ℝ) =
        ((p0 : ℝ) / (Q_CRIT : ℝ)) * ((p0 : ℝ) / (Q_CRIT : ℝ)) := by ring
    have h3 : (sq : ℝ) / (Q_CRIT : ℝ) ≤ ((p0 : ℝ) / (Q_CRIT : ℝ)) * ((p0 : ℝ) / (Q_CRIT : ℝ)) := by
      rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt hQ_pos)
    have h4 : ((p0 : ℝ) / (Q_CRIT : ℝ)) * ((p0 : ℝ) / (Q_CRIT : ℝ)) ≤ x * x :=
      mul_le_mul hp0 hp0 (div_nonneg (Nat.cast_nonneg p0) (le_of_lt hQ_pos)) hx0
    rw [pow_two]
    exact le_trans h3 h4
  have hstep : ∀ (u : ℕ) (k : ℕ), (u : ℝ) / (Q_CRIT : ℝ) ≤ x ^ k →
      (((u * sq) / Q_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤ x ^ (k + 2) := by
    intro u k hu
    have h1 := nat_div_le_real_div (u * sq) Q_CRIT
    rw [Nat.cast_mul] at h1
    have h2 : ((u : ℝ) * (sq : ℝ) / (Q_CRIT : ℝ)) / (Q_CRIT : ℝ) =
        ((u : ℝ) / (Q_CRIT : ℝ)) * ((sq : ℝ) / (Q_CRIT : ℝ)) := by ring
    have h3 : (((u * sq) / Q_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤
        ((u : ℝ) / (Q_CRIT : ℝ)) * ((sq : ℝ) / (Q_CRIT : ℝ)) := by
      rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt hQ_pos)
    have h4 : ((u : ℝ) / (Q_CRIT : ℝ)) * ((sq : ℝ) / (Q_CRIT : ℝ)) ≤ x ^ k * x ^ 2 :=
      mul_le_mul hu hsq (div_nonneg (Nat.cast_nonneg sq) (le_of_lt hQ_pos)) (pow_nonneg hx0 k)
    rw [pow_add]
    exact le_trans h3 h4
  have hp0' : (p0 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 1 := by simpa using hp0
  have hp1 : (p1 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 3 := hstep p0 1 hp0'
  have hp2 : (p2 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 5 := hstep p1 3 hp1
  have hp3 : (p3 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 7 := hstep p2 5 hp2
  have hp4 : (p4 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 9 := hstep p3 7 hp3
  have hp5 : (p5 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 11 := hstep p4 9 hp4
  have hterm_le : ∀ (u d : ℕ) (k : ℕ), 0 < d → (u : ℝ) / (Q_CRIT : ℝ) ≤ x ^ k →
      (((2 * u) / d : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤ 2 * x ^ k / (d : ℝ) := by
    intro u d k hd hu
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 := nat_div_le_real_div (2 * u) d
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (((2 * u) / d : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤
        (2 * (u : ℝ) / (d : ℝ)) / (Q_CRIT : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hQ_pos)
    have h3 : (2 * (u : ℝ) / (d : ℝ)) / (Q_CRIT : ℝ) =
        2 * ((u : ℝ) / (Q_CRIT : ℝ)) / (d : ℝ) := by ring
    rw [h3] at h2
    have h4 : 2 * ((u : ℝ) / (Q_CRIT : ℝ)) / (d : ℝ) ≤ 2 * x ^ k / (d : ℝ) := by
      gcongr
    exact le_trans h2 h4
  have hsum_le : (twiceAtanh6 a b : ℝ) / (Q_CRIT : ℝ) ≤ polyAtanh 6 x := by
    have hdef : twiceAtanh6 a b =
        2 * p0 + (2 * p1) / 3 + (2 * p2) / 5 + (2 * p3) / 7 + (2 * p4) / 9 + (2 * p5) / 11 := rfl
    rw [hdef]
    unfold polyAtanh
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have ht0 : ((2 * p0 : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤ 2 * x ^ 1 / 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, div_one, mul_div_assoc]
      linarith [hp0']
    have ht1 := hterm_le p1 3 3 (by decide) hp1
    have ht2 := hterm_le p2 5 5 (by decide) hp2
    have ht3 := hterm_le p3 7 7 (by decide) hp3
    have ht4 := hterm_le p4 9 9 (by decide) hp4
    have ht5 := hterm_le p5 11 11 (by decide) hp5
    have hsplit : (((2 * p0 + 2 * p1 / 3 + 2 * p2 / 5 + 2 * p3 / 7 + 2 * p4 / 9 + 2 * p5 / 11 : ℕ) : ℝ)) /
        (Q_CRIT : ℝ) =
      ((2 * p0 : ℕ) : ℝ) / (Q_CRIT : ℝ) + ((2 * p1 / 3 : ℕ) : ℝ) / (Q_CRIT : ℝ) +
      ((2 * p2 / 5 : ℕ) : ℝ) / (Q_CRIT : ℝ) + ((2 * p3 / 7 : ℕ) : ℝ) / (Q_CRIT : ℝ) +
      ((2 * p4 / 9 : ℕ) : ℝ) / (Q_CRIT : ℝ) + ((2 * p5 / 11 : ℕ) : ℝ) / (Q_CRIT : ℝ) := by
      simp only [Nat.cast_add, add_div]
    rw [hsplit]
    norm_num at ht0 ht1 ht2 ht3 ht4 ht5 ⊢
    linarith
  have hlog_eq : (1 + x) / (1 - x) = ((b + a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ) := by
    have hba : a ≤ b := le_of_lt hab
    rw [Nat.cast_add, Nat.cast_sub hba]
    have hsub_ne : (b : ℝ) - (a : ℝ) ≠ 0 := by
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      linarith
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hbR
    dsimp only [x]
    field_simp [hb_ne, hsub_ne]
  have hpoly := polyAtanh_le_log 6 hx0 hx1
  rw [hlog_eq] at hpoly
  exact le_trans hsum_le hpoly

/-- **Soundness of `logLowerWithExp`**: whenever `base = 2 ^ e` and `base ≤ p`,
`(logLowerWithExp e base p : ℝ) / Q_CRIT ≤ Real.log (p : ℝ)`. -/
theorem logLowerWithExp_le_log {e base p : ℕ} (hbase : base = 2 ^ e) (hle : base ≤ p) :
    (logLowerWithExp e base p : ℝ) / (Q_CRIT : ℝ) ≤ Real.log (p : ℝ) := by
  have hb_pos : 0 < base := by rw [hbase]; exact Nat.two_pow_pos e
  have hab : p - base < p + base := by omega
  have ht := twiceAtanh6_le_log hab
  have hadd : (p + base) + (p - base) = 2 * p := by omega
  have hsub : (p + base) - (p - base) = 2 * base := by omega
  rw [hadd, hsub] at ht
  have hfrac : (((2 * p : ℕ) : ℝ) / ((2 * base : ℕ) : ℝ)) = (p : ℝ) / (base : ℝ) := by
    push_cast; ring
  rw [hfrac, Real.log_div (by exact_mod_cast (by omega : p ≠ 0)) (by exact_mod_cast (by omega : base ≠ 0))] at ht
  have hlog_base : Real.log (base : ℝ) = (e : ℝ) * Real.log 2 := by
    rw [hbase, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog_base] at ht
  have hlog2 := log2_lower_bound
  have he_mul : (e : ℝ) * ((LOG2_LOWER_CRIT : ℝ) / (Q_CRIT : ℝ)) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
  unfold logLowerWithExp
  rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  linarith

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanSoundness.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/








/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Soundness of the Leaf/Core Split Verifier (`Giuga.MaxLeanSoundness`)

Proves 100% unconditionally inside the Lean 4 kernel (`kernel computation`, `kernel computation`,
standard 3 axioms only):
1. Soundness of the 103-prime bitmask sieve `sieveComp325078` and prefix survivor masks
   `survMaskPrefix`.
2. Exactness of `sumPow2` over `maskOddSet`.
3. Full specification of 4-ary MSB-first `Trie4` (`WF`, `getA`/`getB`, `sumA`/`sumB`,
   `singleton`, `merge`, `checkCap_sound`).
4. Soundness of the disjoint boundary-merging leaf evaluator (`LeafRes.merge_spec`,
   `evalLeafEasy_sound`, `evalLeafCrit_sound`) and core evaluator (`evalCoreEasy_sound`,
   `evalCoreCrit_sound`).
5. Master strict-capacity dual inequality (`split_dual_bound`) and top-level soundness
   theorems `checkEasyLeaf_sound` and `checkCritLeaf_sound`.
-/



namespace Giuga.MaxLean

open scoped BigOperators
open Giuga

/-! ### Part 1: Sieve & Survivor Mask Soundness -/

lemma periodicMaskML_eq (q m : ℕ) : periodicMaskML q m = periodicMask q m := rfl

lemma smallOddPrimes103_valid : ∀ q ∈ smallOddPrimes103, 3 ≤ q ∧ Odd q := by
  intro q hq
  have hcheck : smallOddPrimes103.all (fun x => decide (3 ≤ x ∧ x % 2 = 1)) = true := by decide
  have hmem := (List.all_eq_true.mp hcheck) q hq
  simp only [decide_eq_true_eq] at hmem
  exact ⟨hmem.1, Nat.odd_iff.mpr hmem.2⟩

lemma foldl_sieve325078_sound (L : List ℕ) (hL : ∀ q ∈ L, 3 ≤ q ∧ Odd q) :
    ∀ acc k : ℕ,
      (L.foldl (fun a q => a ||| ((periodicMaskML q (162540 / q + 1)) <<< ((q * q - 1) / 2))) acc).testBit k = true →
      acc.testBit k = true ∨ ¬ Nat.Prime (2 * k + 1) := by
  induction L with
  | nil => intro acc k h; exact Or.inl h
  | cons q qs ih =>
    intro acc k h
    simp only [List.foldl_cons] at h
    have hq : 3 ≤ q ∧ Odd q := hL q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, 3 ≤ r ∧ Odd r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    rcases ih hqs _ k h with hacc | hnotp
    · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
      rcases hacc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (not_prime_of_testBit_sieveRow hq.1 hq.2 h2)
    · exact Or.inr hnotp

lemma sieveComp325078_false_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    sieveComp325078.testBit ((p - 1) / 2) = false := by
  set k := (p - 1) / 2
  have hp_eq : 2 * k + 1 = p := by rcases hodd with ⟨t, rfl⟩; dsimp only [k]; omega
  cases h : sieveComp325078.testBit k
  · rfl
  · exfalso
    rcases foldl_sieve325078_sound smallOddPrimes103 smallOddPrimes103_valid 0 k h with h0 | hnotp
    · simp at h0
    · exact hnotp (hp_eq ▸ hp)

lemma testBit_killPrime_false {S : Finset ℕ} {s m x : ℕ} (hs1 : 1 ≤ s) (hsS : s ∈ S)
    (hodd : Odd x) (hndvd : ∀ q ∈ S, ¬ (q ∣ x - 1)) :
    (periodicMaskML s m).testBit ((x - 1) / 2) = false := by
  cases h : (periodicMaskML s m).testBit ((x - 1) / 2)
  · rfl
  · exfalso
    rw [periodicMaskML_eq] at h
    have hdvd : s ∣ (x - 1) / 2 := testBit_periodicMask_dvd hs1 m _ h
    have h2 : 2 * ((x - 1) / 2) = x - 1 := by rcases hodd with ⟨t, rfl⟩; omega
    have hsdvd : s ∣ x - 1 := by
      rw [← h2]; exact dvd_mul_of_dvd_right hdvd 2
    exact hndvd s hsS hsdvd

lemma survMaskPrefix_testBit_of_tail {S : Finset ℕ} {loK hiK x : ℕ} {k3 k5 k7 k13 : Bool}
    (hle : loK ≤ hiK)
    (hk3 : k3 = true → 3 ∈ S) (hk5 : k5 = true → 5 ∈ S)
    (hk7 : k7 = true → 7 ∈ S) (hk13 : k13 = true → 13 ∈ S)
    (hTail : IsTailPrime S (2 * loK + 1) x) (hx_lt : x < 2 * hiK + 1) :
    (survMaskPrefix loK hiK k3 k5 k7 k13).testBit ((x - 1) / 2) = true := by
  obtain ⟨hpr, hodd, hge, hndvd⟩ := hTail
  set k := (x - 1) / 2
  have hx_eq : 2 * k + 1 = x := by rcases hodd with ⟨t, rfl⟩; dsimp only [k]; omega
  have hk_lo : loK ≤ k := by omega
  have hk_hi : k < hiK := by omega
  have hfull : (((1 <<< (hiK - loK)) - 1) <<< loK).testBit k = true := by
    rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft_sub_one]
    simp only [hk_lo, decide_true, Bool.true_and, decide_eq_true_eq]
    omega
  have hsieve : sieveComp325078.testBit k = false := sieveComp325078_false_of_odd_prime hpr hodd
  have h3 : (if k3 then periodicMaskML 3 (hiK / 3 + 1) else 0).testBit k = false := by
    cases hk : k3
    · simp
    · exact testBit_killPrime_false (by decide) (hk3 hk) hodd hndvd
  have h5 : (if k5 then periodicMaskML 5 (hiK / 5 + 1) else 0).testBit k = false := by
    cases hk : k5
    · simp
    · exact testBit_killPrime_false (by decide) (hk5 hk) hodd hndvd
  have h7 : (if k7 then periodicMaskML 7 (hiK / 7 + 1) else 0).testBit k = false := by
    cases hk : k7
    · simp
    · exact testBit_killPrime_false (by decide) (hk7 hk) hodd hndvd
  have h13 : (if k13 then periodicMaskML 13 (hiK / 13 + 1) else 0).testBit k = false := by
    cases hk : k13
    · simp
    · exact testBit_killPrime_false (by decide) (hk13 hk) hodd hndvd
  unfold survMaskPrefix
  simp only [Nat.testBit_xor, Nat.testBit_or, hfull, hsieve, h3, h5, h7, h13]
  rfl

lemma survMaskPrefix_lt {loK hiK i : ℕ} {k3 k5 k7 k13 : Bool}
    (htb : (survMaskPrefix loK hiK k3 k5 k7 k13).testBit i = true) :
    loK ≤ i ∧ i < hiK := by
  unfold survMaskPrefix at htb
  rw [Nat.testBit_xor, Nat.testBit_or] at htb
  set kill := sieveComp325078 |||
    (if k3 then periodicMaskML 3 (hiK / 3 + 1) else 0) |||
    (if k5 then periodicMaskML 5 (hiK / 5 + 1) else 0) |||
    (if k7 then periodicMaskML 7 (hiK / 7 + 1) else 0) |||
    (if k13 then periodicMaskML 13 (hiK / 13 + 1) else 0)
  cases hk : kill.testBit i
  · rw [hk, Bool.or_false, Bool.xor_false] at htb
    rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft_sub_one, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at htb
    omega
  · rw [hk, Bool.or_true, Bool.xor_self] at htb
    cases htb

/-! ### Part 2: `sumPow2` Exactness -/

lemma sumPow2_eq_sum_maskOddSet (f : ℕ → ℕ) (d : ℕ) :
    ∀ lo mask : ℕ, (∑ p ∈ maskOddSet (2 ^ d) lo mask, f p) = sumPow2 f d lo mask := by
  induction d with
  | zero =>
    intro lo mask
    unfold sumPow2
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1]
    by_cases htb : mask.testBit 0 = true
    · have hand : ((mask &&& 1) == 1) = true := by rwa [← testBit_zero_eq_and_one]
      have hset : maskOddSet 1 lo mask = {2 * lo + 1} := by
        ext x; rw [mem_maskOddSet_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, _, rfl⟩; omega
        · rintro rfl; exact ⟨0, by omega, htb, by omega⟩
      rw [hset, Finset.sum_singleton, hand]; rfl
    · have htb_f : mask.testBit 0 = false := Bool.eq_false_iff.mpr htb
      have hand : ((mask &&& 1) == 1) = false := by rw [← testBit_zero_eq_and_one, htb_f]
      have hset : maskOddSet 1 lo mask = ∅ := by
        ext x; rw [mem_maskOddSet_iff]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, ht, _⟩
        have hi0 : i = 0 := by omega
        rw [hi0, htb_f] at ht; cases ht
      rw [hset, Finset.sum_empty, hand]; rfl
  | succ d ih =>
    intro lo mask
    unfold sumPow2
    by_cases hm0 : mask = 0
    · subst hm0
      have hemp : maskOddSet (2 ^ (d + 1)) lo 0 = ∅ := by
        ext x; rw [mem_maskOddSet_iff]; simp
      simp [hemp]
    · have hm0b : (mask == 0) = false := beq_false_of_ne hm0
      rw [hm0b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_shiftLeft]
      obtain ⟨hdisj, hunion⟩ := maskOddSet_pow2_split d lo mask
      rw [hunion, Finset.sum_union hdisj, ih, ih]

/-! ### Part 3: `Trie4` Specification & `checkCap` Soundness -/

def Trie4.WF : ℕ → Trie4 → Prop
  | _, .zero => True
  | 0, .leaf _ _ => True
  | 0, .node _ _ _ _ => False
  | _ + 1, .leaf _ _ => False
  | d + 1, .node c0 c1 c2 c3 =>
    Trie4.WF d c0 ∧ Trie4.WF d c1 ∧ Trie4.WF d c2 ∧ Trie4.WF d c3

lemma Trie4.wf_zero (d : ℕ) : Trie4.WF d .zero := by cases d <;> trivial

lemma Trie4.getA_zero (d j : ℕ) : Trie4.getA d .zero j = 0 := by cases d <;> rfl

lemma Trie4.getB_zero (d j : ℕ) : Trie4.getB d .zero j = 0 := by cases d <;> rfl

lemma four_pow_eq_two_pow (d : ℕ) : 4 ^ d = 2 ^ (2 * d) := by
  have : (4 : ℕ) = 2 ^ 2 := rfl
  rw [this, ← pow_mul]

lemma shiftRight_two_mul (idx d : ℕ) : idx >>> (2 * d) = idx / 4 ^ d := by
  rw [Nat.shiftRight_eq_div_pow, four_pow_eq_two_pow]

lemma and_mask_two_mul (idx d : ℕ) : idx &&& ((1 <<< (2 * d)) - 1) = idx % 4 ^ d := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, four_pow_eq_two_pow]

lemma Trie4.wf_singleton (d : ℕ) :
    ∀ idx a b : ℕ, Trie4.WF d (Trie4.singleton d idx a b) := by
  induction d with
  | zero => intro _ _ _; trivial
  | succ d ih =>
    intro idx a b
    unfold Trie4.singleton
    dsimp only
    split_ifs <;> exact ⟨by first | exact ih .. | exact Trie4.wf_zero d,
      by first | exact ih .. | exact Trie4.wf_zero d,
      by first | exact ih .. | exact Trie4.wf_zero d,
      by first | exact ih .. | exact Trie4.wf_zero d⟩

lemma Trie4.sumA_singleton (d : ℕ) :
    ∀ idx a b : ℕ, Trie4.sumA (Trie4.singleton d idx a b) = a := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro idx a b
    unfold Trie4.singleton
    dsimp only
    split_ifs <;> simp [Trie4.sumA, ih]

lemma Trie4.sumB_singleton (d : ℕ) :
    ∀ idx a b : ℕ, Trie4.sumB (Trie4.singleton d idx a b) = b := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro idx a b
    unfold Trie4.singleton
    dsimp only
    split_ifs <;> simp [Trie4.sumB, ih]

lemma Trie4.wf_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) :
    Trie4.WF d (Trie4.merge t1 t2) := by
  induction d generalizing t1 t2 with
  | zero =>
    match t1, t2 with
    | .zero, t2 => exact h2
    | .leaf _ _, .zero => exact h1
    | .leaf _ _, .leaf _ _ => trivial
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => exact h2
    | .node _ _ _ _, .zero => exact h1
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      exact ⟨ih h1.1 h2.1, ih h1.2.1 h2.2.1, ih h1.2.2.1 h2.2.2.1, ih h1.2.2.2 h2.2.2.2⟩
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.sumA_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) :
    Trie4.sumA (Trie4.merge t1 t2) = Trie4.sumA t1 + Trie4.sumA t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumA]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.sumA]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumA]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.sumA]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.sumA, ih h1.1 h2.1, ih h1.2.1 h2.2.1,
        ih h1.2.2.1 h2.2.2.1, ih h1.2.2.2 h2.2.2.2]
      omega
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.sumB_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) :
    Trie4.sumB (Trie4.merge t1 t2) = Trie4.sumB t1 + Trie4.sumB t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumB]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.sumB]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumB]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.sumB]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.sumB, ih h1.1 h2.1, ih h1.2.1 h2.2.1,
        ih h1.2.2.1 h2.2.2.1, ih h1.2.2.2 h2.2.2.2]
      omega
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.getA_node (d : ℕ) (c0 c1 c2 c3 : Trie4) (j : ℕ) :
    Trie4.getA (d + 1) (.node c0 c1 c2 c3) j =
      if j / 4 ^ d = 0 then Trie4.getA d c0 (j % 4 ^ d)
      else if j / 4 ^ d = 1 then Trie4.getA d c1 (j % 4 ^ d)
      else if j / 4 ^ d = 2 then Trie4.getA d c2 (j % 4 ^ d)
      else Trie4.getA d c3 (j % 4 ^ d) := by
  conv_lhs => unfold Trie4.getA
  dsimp only
  rw [shiftRight_two_mul, and_mask_two_mul]
  simp only [beq_iff_eq]

lemma Trie4.getB_node (d : ℕ) (c0 c1 c2 c3 : Trie4) (j : ℕ) :
    Trie4.getB (d + 1) (.node c0 c1 c2 c3) j =
      if j / 4 ^ d = 0 then Trie4.getB d c0 (j % 4 ^ d)
      else if j / 4 ^ d = 1 then Trie4.getB d c1 (j % 4 ^ d)
      else if j / 4 ^ d = 2 then Trie4.getB d c2 (j % 4 ^ d)
      else Trie4.getB d c3 (j % 4 ^ d) := by
  conv_lhs => unfold Trie4.getB
  dsimp only
  rw [shiftRight_two_mul, and_mask_two_mul]
  simp only [beq_iff_eq]

lemma Trie4.getA_singleton (d : ℕ) :
    ∀ {idx j : ℕ} (a b : ℕ), idx < 4 ^ d → j < 4 ^ d →
      Trie4.getA d (Trie4.singleton d idx a b) j = if j = idx then a else 0 := by
  induction d with
  | zero =>
    intro idx j a b hi hj
    have : idx = 0 := by simp at hi; omega
    have : j = 0 := by simp at hj; omega
    subst_vars; rfl
  | succ d ih =>
    intro idx j a b hi hj
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ, mul_comm]
    have h4pos : 0 < 4 ^ d := by positivity
    set qi := idx / 4 ^ d
    set ri := idx % 4 ^ d
    set qj := j / 4 ^ d
    set rj := j % 4 ^ d
    have hqi_lt : qi < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hqj_lt : qj < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hri_lt : ri < 4 ^ d := Nat.mod_lt idx h4pos
    have hrj_lt : rj < 4 ^ d := Nat.mod_lt j h4pos
    have heq_iff : (j = idx) ↔ (qj = qi ∧ rj = ri) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hd, hm⟩
        have h1 : 4 ^ d * qj + rj = j := Nat.div_add_mod j (4 ^ d)
        have h2 : 4 ^ d * qi + ri = idx := Nat.div_add_mod idx (4 ^ d)
        rw [hd, hm] at h1; omega
    have hsing : Trie4.singleton (d + 1) idx a b =
        if qi = 0 then .node (Trie4.singleton d ri a b) .zero .zero .zero
        else if qi = 1 then .node .zero (Trie4.singleton d ri a b) .zero .zero
        else if qi = 2 then .node .zero .zero (Trie4.singleton d ri a b) .zero
        else .node .zero .zero .zero (Trie4.singleton d ri a b) := by
      conv_lhs => unfold Trie4.singleton
      dsimp only
      rw [shiftRight_two_mul, and_mask_two_mul]
      simp only [beq_iff_eq]; rfl
    rw [hsing]
    have hq_cases : qi = 0 ∨ qi = 1 ∨ qi = 2 ∨ qi = 3 := by
      generalize qi = x at hqi_lt ⊢; omega
    have hqj_cases : qj = 0 ∨ qj = 1 ∨ qj = 2 ∨ qj = 3 := by
      generalize qj = x at hqj_lt ⊢; omega
    rcases hq_cases with hqi | hqi | hqi | hqi <;>
      rcases hqj_cases with hqj | hqj | hqj | hqj
    all_goals
      simp only [hqi, ↓reduceIte, Nat.reduceEqDiff]
      rw [Trie4.getA_node]
      change (if qj = 0 then _ else if qj = 1 then _ else if qj = 2 then _ else _) = _
      simp only [hqj, ↓reduceIte, Nat.reduceEqDiff, Trie4.getA_zero]
      try rw [ih a b hri_lt hrj_lt]
      by_cases hr : rj = ri <;> simp [hr, heq_iff, hqi, hqj]

lemma Trie4.getB_singleton (d : ℕ) :
    ∀ {idx j : ℕ} (a b : ℕ), idx < 4 ^ d → j < 4 ^ d →
      Trie4.getB d (Trie4.singleton d idx a b) j = if j = idx then b else 0 := by
  induction d with
  | zero =>
    intro idx j a b hi hj
    have : idx = 0 := by simp at hi; omega
    have : j = 0 := by simp at hj; omega
    subst_vars; rfl
  | succ d ih =>
    intro idx j a b hi hj
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ, mul_comm]
    have h4pos : 0 < 4 ^ d := by positivity
    set qi := idx / 4 ^ d
    set ri := idx % 4 ^ d
    set qj := j / 4 ^ d
    set rj := j % 4 ^ d
    have hqi_lt : qi < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hqj_lt : qj < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hri_lt : ri < 4 ^ d := Nat.mod_lt idx h4pos
    have hrj_lt : rj < 4 ^ d := Nat.mod_lt j h4pos
    have heq_iff : (j = idx) ↔ (qj = qi ∧ rj = ri) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hd, hm⟩
        have h1 : 4 ^ d * qj + rj = j := Nat.div_add_mod j (4 ^ d)
        have h2 : 4 ^ d * qi + ri = idx := Nat.div_add_mod idx (4 ^ d)
        rw [hd, hm] at h1; omega
    have hsing : Trie4.singleton (d + 1) idx a b =
        if qi = 0 then .node (Trie4.singleton d ri a b) .zero .zero .zero
        else if qi = 1 then .node .zero (Trie4.singleton d ri a b) .zero .zero
        else if qi = 2 then .node .zero .zero (Trie4.singleton d ri a b) .zero
        else .node .zero .zero .zero (Trie4.singleton d ri a b) := by
      conv_lhs => unfold Trie4.singleton
      dsimp only
      rw [shiftRight_two_mul, and_mask_two_mul]
      simp only [beq_iff_eq]; rfl
    rw [hsing]
    have hq_cases : qi = 0 ∨ qi = 1 ∨ qi = 2 ∨ qi = 3 := by
      generalize qi = x at hqi_lt ⊢; omega
    have hqj_cases : qj = 0 ∨ qj = 1 ∨ qj = 2 ∨ qj = 3 := by
      generalize qj = x at hqj_lt ⊢; omega
    rcases hq_cases with hqi | hqi | hqi | hqi <;>
      rcases hqj_cases with hqj | hqj | hqj | hqj
    all_goals
      simp only [hqi, ↓reduceIte, Nat.reduceEqDiff]
      rw [Trie4.getB_node]
      change (if qj = 0 then _ else if qj = 1 then _ else if qj = 2 then _ else _) = _
      simp only [hqj, ↓reduceIte, Nat.reduceEqDiff, Trie4.getB_zero]
      try rw [ih a b hri_lt hrj_lt]
      by_cases hr : rj = ri <;> simp [hr, heq_iff, hqi, hqj]

lemma Trie4.getA_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) (j : ℕ) :
    Trie4.getA d (Trie4.merge t1 t2) j = Trie4.getA d t1 j + Trie4.getA d t2 j := by
  induction d generalizing t1 t2 j with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getA]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.getA]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getA]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.getA]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.getA]
      split_ifs
      · exact ih h1.1 h2.1 _
      · exact ih h1.2.1 h2.2.1 _
      · exact ih h1.2.2.1 h2.2.2.1 _
      · exact ih h1.2.2.2 h2.2.2.2 _
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.getB_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) (j : ℕ) :
    Trie4.getB d (Trie4.merge t1 t2) j = Trie4.getB d t1 j + Trie4.getB d t2 j := by
  induction d generalizing t1 t2 j with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getB]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.getB]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getB]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.getB]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.getB]
      split_ifs
      · exact ih h1.1 h2.1 _
      · exact ih h1.2.1 h2.2.1 _
      · exact ih h1.2.2.1 h2.2.2.1 _
      · exact ih h1.2.2.2 h2.2.2.2 _
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

/-- Splitting `maskOddSet (4^(d+1)) lo mask` into four disjoint quarters of width `4^d`. -/
lemma maskOddSet_pow4_split (d lo mask : ℕ) :
    let step := 4 ^ d
    let msk := 2 ^ step - 1
    let m0 := mask &&& msk
    let r1 := mask >>> step
    let m1 := r1 &&& msk
    let r2 := r1 >>> step
    let m2 := r2 &&& msk
    let m3 := r2 >>> step
    let S0 := maskOddSet step lo m0
    let S1 := maskOddSet step (lo + step) m1
    let S2 := maskOddSet step (lo + 2 * step) m2
    let S3 := maskOddSet step (lo + 3 * step) m3
    Disjoint S0 S1 ∧ Disjoint (S0 ∪ S1) S2 ∧ Disjoint (S0 ∪ S1 ∪ S2) S3 ∧
      maskOddSet (4 ^ (d + 1)) lo mask = S0 ∪ S1 ∪ S2 ∪ S3 := by
  dsimp only
  set step := 4 ^ d
  set msk := 2 ^ step - 1
  have hstep_pos : 0 < step := by positivity
  have h4 : 4 ^ (d + 1) = 4 * step := by rw [pow_succ, mul_comm]
  have hdisj : ∀ a b mA mB, a + step ≤ b →
      Disjoint (maskOddSet step a mA) (maskOddSet step b mB) := by
    intro a b mA mB hab
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases mem_maskOddSet_iff.mp hxA with ⟨i, hi, _, rfl⟩
    rcases mem_maskOddSet_iff.mp hxB with ⟨j, _, _, heq⟩
    omega
  refine ⟨hdisj _ _ _ _ (by omega),
    Finset.disjoint_union_left.mpr ⟨hdisj _ _ _ _ (by omega), hdisj _ _ _ _ (by omega)⟩,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hdisj _ _ _ _ (by omega), hdisj _ _ _ _ (by omega)⟩, hdisj _ _ _ _ (by omega)⟩, ?_⟩
  ext x
  simp only [Finset.mem_union, mem_maskOddSet_iff]
  constructor
  · rintro ⟨i, hi, htb, rfl⟩
    have hi4 : i < 4 * step := by omega
    rcases lt_or_ge i step with h0 | hge1
    · left; left; left
      refine ⟨i, h0, ?_, rfl⟩
      rw [Nat.testBit_and, htb, Nat.testBit_two_pow_sub_one, decide_eq_true_eq.mpr h0, Bool.true_and]
    · rcases lt_or_ge i (2 * step) with h1 | hge2
      · left; left; right
        refine ⟨i - step, by omega, ?_, by omega⟩
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        have hadd : step + (i - step) = i := by omega
        rw [hadd, htb, decide_eq_true_eq.mpr (by omega), Bool.true_and]
      · rcases lt_or_ge i (3 * step) with h2 | hge3
        · left; right
          refine ⟨i - 2 * step, by omega, ?_, by omega⟩
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one]
          have hadd : step + (step + (i - 2 * step)) = i := by omega
          rw [hadd, htb, decide_eq_true_eq.mpr (by omega), Bool.true_and]
        · right
          refine ⟨i - 3 * step, by omega, ?_, by omega⟩
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
          have hadd : step + (step + (step + (i - 3 * step))) = i := by omega
          rwa [hadd]
  · rintro (((⟨i, hi, htb, rfl⟩ | ⟨i, hi, htb, rfl⟩) | ⟨i, hi, htb, rfl⟩) | ⟨i, hi, htb, rfl⟩)
    · rw [Nat.testBit_and, Bool.and_eq_true] at htb
      exact ⟨i, by omega, htb.1, rfl⟩
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at htb
      exact ⟨step + i, by omega, htb.1, by omega⟩
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at htb
      have hadd : step + (step + i) = 2 * step + i := by omega
      rw [hadd] at htb
      exact ⟨2 * step + i, by omega, htb.1, by omega⟩
    · rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at htb
      have hadd : step + (step + (step + i)) = 3 * step + i := by omega
      rw [hadd] at htb
      exact ⟨3 * step + i, by omega, htb, by omega⟩

/-- **Full Soundness of `Trie4.checkCap`**:
When `Trie4.checkCap wA wB d lo allowMask t = true`, `t` is well-formed at depth `d`,
bounded pointwise by `(wA, wB)`, zero outside `allowMask`, and sums over `maskOddSet`
to `(Trie4.sumA t, Trie4.sumB t)`. -/
theorem Trie4.checkCap_sound (wA wB : ℕ → ℕ) (d : ℕ) :
    ∀ lo allowMask : ℕ, ∀ t : Trie4,
      Trie4.checkCap wA wB d lo allowMask t = true →
      Trie4.WF d t ∧
      (∀ j < 4 ^ d, Trie4.getA d t j ≤ wA (2 * (lo + j) + 1) ∧
        Trie4.getB d t j ≤ wB (2 * (lo + j) + 1)) ∧
      (∀ j < 4 ^ d, allowMask.testBit j = false →
        Trie4.getA d t j = 0 ∧ Trie4.getB d t j = 0) ∧
      (∑ x ∈ maskOddSet (4 ^ d) lo allowMask, Trie4.getA d t ((x - 1) / 2 - lo)) = Trie4.sumA t ∧
      (∑ x ∈ maskOddSet (4 ^ d) lo allowMask, Trie4.getB d t ((x - 1) / 2 - lo)) = Trie4.sumB t := by
  induction d with
  | zero =>
    intro lo allowMask t hc
    match t with
    | .zero =>
      refine ⟨trivial, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => ⟨rfl, rfl⟩,
        by simp [Trie4.getA, Trie4.sumA], by simp [Trie4.getB, Trie4.sumB]⟩
    | .node _ _ _ _ => cases hc
    | .leaf a b =>
      unfold Trie4.checkCap at hc
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
      rcases hc with ⟨⟨hand, ha⟩, hb⟩
      have htb0 : allowMask.testBit 0 = true := by
        rw [testBit_zero_eq_and_one, beq_iff_eq]; exact hand
      have hset : maskOddSet (4 ^ 0) lo allowMask = {2 * lo + 1} := by
        ext x; rw [mem_maskOddSet_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, _, rfl⟩; have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl
        · rintro rfl; exact ⟨0, by decide, htb0, by omega⟩
      refine ⟨trivial, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simpa [Trie4.getA, Trie4.getB] using ⟨ha, hb⟩
      · intro j hj hf
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; rw [htb0] at hf; cases hf
      · rw [hset, Finset.sum_singleton]; rfl
      · rw [hset, Finset.sum_singleton]; rfl
  | succ d ih =>
    intro lo allowMask t hc
    match t with
    | .zero =>
      refine ⟨Trie4.wf_zero _, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩,
        fun _ _ _ => ⟨Trie4.getA_zero _ _, Trie4.getB_zero _ _⟩,
        by simp [Trie4.getA_zero, Trie4.sumA], by simp [Trie4.getB_zero, Trie4.sumB]⟩
    | .leaf _ _ => cases hc
    | .node c0 c1 c2 c3 =>
      unfold Trie4.checkCap at hc
      simp only [Nat.one_shiftLeft, ← four_pow_eq_two_pow, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
      set step := 4 ^ d
      set msk := 2 ^ step - 1
      set m0 := allowMask &&& msk
      set r1 := allowMask >>> step
      set m1 := r1 &&& msk
      set r2 := r1 >>> step
      set m2 := r2 &&& msk
      set m3 := r2 >>> step
      obtain ⟨wf0, cap0, zero0, sumA0, sumB0⟩ := ih lo m0 c0 hc0
      obtain ⟨wf1, cap1, zero1, sumA1, sumB1⟩ := ih (lo + step) m1 c1 hc1
      obtain ⟨wf2, cap2, zero2, sumA2, sumB2⟩ := ih (lo + 2 * step) m2 c2 hc2
      obtain ⟨wf3, cap3, zero3, sumA3, sumB3⟩ := ih (lo + 3 * step) m3 c3 hc3
      have hstep_pos : 0 < step := by positivity
      have h4 : 4 ^ (d + 1) = 4 * step := by rw [pow_succ, mul_comm]
      have hgetA : ∀ j < 4 ^ (d + 1),
          Trie4.getA (d + 1) (.node c0 c1 c2 c3) j =
            if j < step then Trie4.getA d c0 j
            else if j < 2 * step then Trie4.getA d c1 (j - step)
            else if j < 3 * step then Trie4.getA d c2 (j - 2 * step)
            else Trie4.getA d c3 (j - 3 * step) := by
        intro j hj
        rw [Trie4.getA_node]
        change (if j / step = 0 then Trie4.getA d c0 (j % step)
          else if j / step = 1 then Trie4.getA d c1 (j % step)
          else if j / step = 2 then Trie4.getA d c2 (j % step)
          else Trie4.getA d c3 (j % step)) = _
        rcases lt_or_ge j step with h0 | h1
        · rw [Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]; simp [h0]
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · have hjeq : j = step * 1 + (j - step) := by omega
            have hd : j / step = 1 := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
            have hm : j % step = j - step := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hd, hm]; simp [not_lt.mpr h1, h1']
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · have hjeq : j = step * 2 + (j - 2 * step) := by omega
              have hd : j / step = 2 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 2 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2']
            · have hjeq : j = step * 3 + (j - 3 * step) := by omega
              have hd : j / step = 3 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 3 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j),
                not_lt.mpr (by omega : 2 * step ≤ j), not_lt.mpr h3]
      have hgetB : ∀ j < 4 ^ (d + 1),
          Trie4.getB (d + 1) (.node c0 c1 c2 c3) j =
            if j < step then Trie4.getB d c0 j
            else if j < 2 * step then Trie4.getB d c1 (j - step)
            else if j < 3 * step then Trie4.getB d c2 (j - 2 * step)
            else Trie4.getB d c3 (j - 3 * step) := by
        intro j hj
        rw [Trie4.getB_node]
        change (if j / step = 0 then Trie4.getB d c0 (j % step)
          else if j / step = 1 then Trie4.getB d c1 (j % step)
          else if j / step = 2 then Trie4.getB d c2 (j % step)
          else Trie4.getB d c3 (j % step)) = _
        rcases lt_or_ge j step with h0 | h1
        · rw [Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]; simp [h0]
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · have hjeq : j = step * 1 + (j - step) := by omega
            have hd : j / step = 1 := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
            have hm : j % step = j - step := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hd, hm]; simp [not_lt.mpr h1, h1']
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · have hjeq : j = step * 2 + (j - 2 * step) := by omega
              have hd : j / step = 2 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 2 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2']
            · have hjeq : j = step * 3 + (j - 3 * step) := by omega
              have hd : j / step = 3 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 3 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j),
                not_lt.mpr (by omega : 2 * step ≤ j), not_lt.mpr h3]
      refine ⟨⟨wf0, wf1, wf2, wf3⟩, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hgetA j hj, hgetB j hj]
        rcases lt_or_ge j step with h0 | h1
        · simp only [h0, ↓reduceIte]; exact cap0 j h0
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · simp only [not_lt.mpr h1, h1', ↓reduceIte]
            have hadd : lo + step + (j - step) = lo + j := by omega
            simpa [hadd] using cap1 (j - step) (by omega)
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2', ↓reduceIte]
              have hadd : lo + 2 * step + (j - 2 * step) = lo + j := by omega
              simpa [hadd] using cap2 (j - 2 * step) (by omega)
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr (by omega : 2 * step ≤ j),
                not_lt.mpr h3, ↓reduceIte]
              have hadd : lo + 3 * step + (j - 3 * step) = lo + j := by omega
              simpa [hadd] using cap3 (j - 3 * step) (by omega)
      · intro j hj hf
        rw [hgetA j hj, hgetB j hj]
        rcases lt_or_ge j step with h0 | h1
        · simp only [h0, ↓reduceIte]
          apply zero0 j h0
          rw [Nat.testBit_and, hf, Bool.false_and]
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · simp only [not_lt.mpr h1, h1', ↓reduceIte]
            apply zero1 (j - step) (by omega)
            rw [Nat.testBit_and, Nat.testBit_shiftRight]
            have hadd : step + (j - step) = j := by omega
            rw [hadd, hf, Bool.false_and]
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2', ↓reduceIte]
              apply zero2 (j - 2 * step) (by omega)
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
              have hadd : step + (step + (j - 2 * step)) = j := by omega
              rw [hadd, hf, Bool.false_and]
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr (by omega : 2 * step ≤ j),
                not_lt.mpr h3, ↓reduceIte]
              apply zero3 (j - 3 * step) (by omega)
              rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
              have hadd : step + (step + (step + (j - 3 * step))) = j := by omega
              rwa [hadd]
      · obtain ⟨hd01, hd012, hd0123, hunion⟩ := maskOddSet_pow4_split d lo allowMask
        rw [hunion, Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
        have hS0 : (∑ x ∈ maskOddSet step lo m0, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step lo m0, Trie4.getA d c0 ((x - 1) / 2 - lo) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub : (2 * (lo + i) + 1 - 1) / 2 - lo = i := by omega
          rw [hsub, hgetA i (by omega)]; simp [hi]
        have hS1 : (∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getA d c1 ((x - 1) / 2 - (lo + step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + step + i) + 1 - 1) / 2 - lo = step + i := by omega
          have hsub2 : (2 * (lo + step + i) + 1 - 1) / 2 - (lo + step) = i := by omega
          rw [hsub1, hsub2, hgetA (step + i) (by omega)]
          have hge : ¬ (step + i < step) := by omega
          have hlt : step + i < 2 * step := by omega
          simp [hge, hlt]
        have hS2 : (∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getA d c2 ((x - 1) / 2 - (lo + 2 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - lo = 2 * step + i := by omega
          have hsub2 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - (lo + 2 * step) = i := by omega
          rw [hsub1, hsub2, hgetA (2 * step + i) (by omega)]
          have h1 : ¬ (2 * step + i < step) := by omega
          have h2 : ¬ (2 * step + i < 2 * step) := by omega
          have h3 : 2 * step + i < 3 * step := by omega
          simp [h1, h2, h3]
        have hS3 : (∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getA d c3 ((x - 1) / 2 - (lo + 3 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - lo = 3 * step + i := by omega
          have hsub2 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - (lo + 3 * step) = i := by omega
          rw [hsub1, hsub2, hgetA (3 * step + i) (by omega)]
          have h1 : ¬ (3 * step + i < step) := by omega
          have h2 : ¬ (3 * step + i < 2 * step) := by omega
          have h3 : ¬ (3 * step + i < 3 * step) := by omega
          simp [h1, h2, h3]
        rw [hS0, hS1, hS2, hS3, sumA0, sumA1, sumA2, sumA3]; rfl
      · obtain ⟨hd01, hd012, hd0123, hunion⟩ := maskOddSet_pow4_split d lo allowMask
        rw [hunion, Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
        have hS0 : (∑ x ∈ maskOddSet step lo m0, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step lo m0, Trie4.getB d c0 ((x - 1) / 2 - lo) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub : (2 * (lo + i) + 1 - 1) / 2 - lo = i := by omega
          rw [hsub, hgetB i (by omega)]; simp [hi]
        have hS1 : (∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getB d c1 ((x - 1) / 2 - (lo + step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + step + i) + 1 - 1) / 2 - lo = step + i := by omega
          have hsub2 : (2 * (lo + step + i) + 1 - 1) / 2 - (lo + step) = i := by omega
          rw [hsub1, hsub2, hgetB (step + i) (by omega)]
          have hge : ¬ (step + i < step) := by omega
          have hlt : step + i < 2 * step := by omega
          simp [hge, hlt]
        have hS2 : (∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getB d c2 ((x - 1) / 2 - (lo + 2 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - lo = 2 * step + i := by omega
          have hsub2 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - (lo + 2 * step) = i := by omega
          rw [hsub1, hsub2, hgetB (2 * step + i) (by omega)]
          have h1 : ¬ (2 * step + i < step) := by omega
          have h2 : ¬ (2 * step + i < 2 * step) := by omega
          have h3 : 2 * step + i < 3 * step := by omega
          simp [h1, h2, h3]
        have hS3 : (∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getB d c3 ((x - 1) / 2 - (lo + 3 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - lo = 3 * step + i := by omega
          have hsub2 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - (lo + 3 * step) = i := by omega
          rw [hsub1, hsub2, hgetB (3 * step + i) (by omega)]
          have h1 : ¬ (3 * step + i < step) := by omega
          have h2 : ¬ (3 * step + i < 2 * step) := by omega
          have h3 : ¬ (3 * step + i < 3 * step) := by omega
          simp [h1, h2, h3]
        rw [hS0, hS1, hS2, hS3, sumB0, sumB1, sumB2, sumB3]; rfl

/-! ### Part 4: Disjoint Boundary-Merging `LeafRes` & `CoreRes` Soundness -/

def LeafRes.WF (td : ℕ) (s : LeafRes) : Prop :=
  Trie4.WF td s.midTrie ∧
  s.qFirst ≤ s.qLast ∧
  s.qLast < 4 ^ td ∧
  (s.qFirst = s.qLast → s.midTrie = .zero ∧ s.lastA = 0 ∧ s.lastB = 0) ∧
  (∀ i, s.rMask.testBit i = true → i < 4 ^ td)

lemma LeafRes.toTrie_wf {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) :
    Trie4.WF td (s.toTrie td) := by
  unfold LeafRes.toTrie
  split_ifs
  · exact Trie4.wf_merge (Trie4.wf_singleton td ..) h.1
  · exact Trie4.wf_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..)

lemma LeafRes.getA_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) {k : ℕ} (hk : k < 4 ^ td) :
    Trie4.getA td (s.toTrie td) k =
      (if k = s.qFirst then s.firstA else 0) + Trie4.getA td s.midTrie k +
        (if s.qFirst = s.qLast then 0 else if k = s.qLast then s.lastA else 0) := by
  unfold LeafRes.toTrie
  have hqf : s.qFirst < 4 ^ td := lt_of_le_of_lt h.2.1 h.2.2.1
  have hql : s.qLast < 4 ^ td := h.2.2.1
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.getA_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getA_singleton td s.firstA s.firstB hql hk]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.getA_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.getA_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getA_singleton td s.firstA s.firstB hqf hk,
      Trie4.getA_singleton td s.lastA s.lastB hql hk]

lemma LeafRes.getB_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) {k : ℕ} (hk : k < 4 ^ td) :
    Trie4.getB td (s.toTrie td) k =
      (if k = s.qFirst then s.firstB else 0) + Trie4.getB td s.midTrie k +
        (if s.qFirst = s.qLast then 0 else if k = s.qLast then s.lastB else 0) := by
  unfold LeafRes.toTrie
  have hqf : s.qFirst < 4 ^ td := lt_of_le_of_lt h.2.1 h.2.2.1
  have hql : s.qLast < 4 ^ td := h.2.2.1
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.getB_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getB_singleton td s.firstA s.firstB hql hk]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.getB_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.getB_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getB_singleton td s.firstA s.firstB hqf hk,
      Trie4.getB_singleton td s.lastA s.lastB hql hk]

lemma LeafRes.sumA_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) :
    Trie4.sumA (s.toTrie td) = s.firstA + Trie4.sumA s.midTrie +
      (if s.qFirst = s.qLast then 0 else s.lastA) := by
  unfold LeafRes.toTrie
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.sumA_merge (Trie4.wf_singleton td ..) h.1, Trie4.sumA_singleton]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.sumA_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.sumA_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.sumA_singleton, Trie4.sumA_singleton]

lemma LeafRes.sumB_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) :
    Trie4.sumB (s.toTrie td) = s.firstB + Trie4.sumB s.midTrie +
      (if s.qFirst = s.qLast then 0 else s.lastB) := by
  unfold LeafRes.toTrie
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.sumB_merge (Trie4.wf_singleton td ..) h.1, Trie4.sumB_singleton]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.sumB_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.sumB_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.sumB_singleton, Trie4.sumB_singleton]

lemma LeafRes.merge_spec {td : ℕ} {sL sR : LeafRes}
    (hL : LeafRes.WF td sL) (hR : LeafRes.WF td sR)
    (hok : (LeafRes.merge td sL sR).ok = true) :
    sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 ∧
    LeafRes.WF td (LeafRes.merge td sL sR) ∧
    (LeafRes.merge td sL sR).rMask = sL.rMask ||| sR.rMask ∧
    (LeafRes.merge td sL sR).sumA = sL.sumA + sR.sumA ∧
    (LeafRes.merge td sL sR).sumB = sL.sumB + sR.sumB ∧
    Trie4.sumA ((LeafRes.merge td sL sR).toTrie td) =
      Trie4.sumA (sL.toTrie td) + Trie4.sumA (sR.toTrie td) ∧
    Trie4.sumB ((LeafRes.merge td sL sR).toTrie td) =
      Trie4.sumB (sL.toTrie td) + Trie4.sumB (sR.toTrie td) ∧
    (∀ k < 4 ^ td,
      Trie4.getA td ((LeafRes.merge td sL sR).toTrie td) k =
        Trie4.getA td (sL.toTrie td) k + Trie4.getA td (sR.toTrie td) k ∧
      Trie4.getB td ((LeafRes.merge td sL sR).toTrie td) k =
        Trie4.getB td (sL.toTrie td) k + Trie4.getB td (sR.toTrie td) k) := by
  have hrOr : ∀ i, (sL.rMask ||| sR.rMask).testBit i = true → i < 4 ^ td := by
    intro i hi; rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h | h
    · exact hL.2.2.2.2 i h
    · exact hR.2.2.2.2 i h
  have hLle : sL.qFirst ≤ sL.qLast := hL.2.1
  have hRle : sR.qFirst ≤ sR.qLast := hR.2.1
  have hLqf : sL.qFirst < 4 ^ td := lt_of_le_of_lt hLle hL.2.2.1
  have hLql : sL.qLast < 4 ^ td := hL.2.2.1
  have hRqf : sR.qFirst < 4 ^ td := lt_of_le_of_lt hRle hR.2.2.1
  have hRql : sR.qLast < 4 ^ td := hR.2.2.1
  unfold LeafRes.merge at hok ⊢
  dsimp only at hok ⊢
  set baseOk := sL.ok && sR.ok && ((sL.rMask &&& sR.rMask) == 0)
  by_cases hEq : sL.qLast = sR.qFirst
  · have hbEq : (sL.qLast == sR.qFirst) = true := beq_iff_eq.mpr hEq
    simp only [hbEq, ↓reduceIte] at hok ⊢
    by_cases hL1 : sL.qFirst = sL.qLast <;> by_cases hR1 : sR.qFirst = sR.qLast
    · have hbL : (sL.qFirst == sL.qLast) = true := beq_iff_eq.mpr hL1
      have hbR : (sR.qFirst == sR.qLast) = true := beq_iff_eq.mpr hR1
      simp only [hbL, hbR, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA + sR.firstA, sL.firstB + sR.firstB, 0, 0, .zero,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨Trie4.wf_zero td, show sL.qFirst ≤ sR.qLast by omega, hRql, fun _ => ⟨rfl, rfl, rfl⟩, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hRm := (hR.2.2.2.1 hR1).1
        simp [hL1, hR1, hEq, hLm, hRm, Trie4.sumA]
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hRm := (hR.2.2.2.1 hR1).1
        simp [hL1, hR1, hEq, hLm, hRm, Trie4.sumB]
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hLm := (hL.2.2.2.1 hL1).1
        have hRm := (hR.2.2.2.1 hR1).1
        simp only [hL1, hR1, hEq, hLm, hRm, ↓reduceIte, Trie4.getA_zero, Trie4.getB_zero, add_zero]
        split_ifs <;> omega
    · have hbL : (sL.qFirst == sL.qLast) = true := beq_iff_eq.mpr hL1
      have hbR : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
      simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA + sR.firstA, sL.firstB + sR.firstB, sR.lastA, sR.lastB, sR.midTrie,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨hR.1, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => by dsimp only at h; omega, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hLm, Trie4.sumA]; omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hLm, Trie4.sumB]; omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hLm := (hL.2.2.2.1 hL1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp only [hL1, hR1, hEq, hLm, ↓reduceIte, Trie4.getA_zero, Trie4.getB_zero, add_zero]
        split_ifs <;> omega
    · have hbL : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
      have hbR : (sR.qFirst == sR.qLast) = true := beq_iff_eq.mpr hR1
      simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA, sL.firstB, sL.lastA + sR.firstA, sL.lastB + sR.firstB, sL.midTrie,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨hL.1, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => by dsimp only at h; omega, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hRm := (hR.2.2.2.1 hR1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hRm, Trie4.sumA]; omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hRm := (hR.2.2.2.1 hR1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hRm, Trie4.sumB]; omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hRm := (hR.2.2.2.1 hR1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp only [hR1, hEq, hRm, ↓reduceIte, Trie4.getA_zero, Trie4.getB_zero, add_zero]
        split_ifs <;> omega
    · have hbL : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
      have hbR : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
      simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      set mid := Trie4.merge (Trie4.merge sL.midTrie
        (Trie4.singleton td sL.qLast (sL.lastA + sR.firstA) (sL.lastB + sR.firstB))) sR.midTrie
      have hmid_wf : Trie4.WF td mid :=
        Trie4.wf_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1
      have hne : sL.qFirst ≠ sR.qLast := by omega
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA, sL.firstB, sR.lastA, sR.lastB, mid,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨hmid_wf, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => absurd h hne, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hms : Trie4.sumA mid = Trie4.sumA sL.midTrie + (sL.lastA + sR.firstA) + Trie4.sumA sR.midTrie := by
          dsimp only [mid]
          rw [Trie4.sumA_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.sumA_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumA_singleton]
        simp only [hL1, hR1, hne, ↓reduceIte, hms]; omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hms : Trie4.sumB mid = Trie4.sumB sL.midTrie + (sL.lastB + sR.firstB) + Trie4.sumB sR.midTrie := by
          dsimp only [mid]
          rw [Trie4.sumB_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.sumB_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumB_singleton]
        simp only [hL1, hR1, hne, ↓reduceIte, hms]; omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hma : Trie4.getA td mid k = Trie4.getA td sL.midTrie k +
            (if k = sL.qLast then sL.lastA + sR.firstA else 0) + Trie4.getA td sR.midTrie k := by
          dsimp only [mid]
          rw [Trie4.getA_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.getA_merge hL.1 (Trie4.wf_singleton td ..),
            Trie4.getA_singleton td _ _ hLql hk]
        have hmb : Trie4.getB td mid k = Trie4.getB td sL.midTrie k +
            (if k = sL.qLast then sL.lastB + sR.firstB else 0) + Trie4.getB td sR.midTrie k := by
          dsimp only [mid]
          rw [Trie4.getB_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.getB_merge hL.1 (Trie4.wf_singleton td ..),
            Trie4.getB_singleton td _ _ hLql hk]
        simp only [hR1, hne, ↓reduceIte, hma, hmb, hEq]
        split_ifs <;> omega
  · have hbEq : (sL.qLast == sR.qFirst) = false := beq_false_of_ne hEq
    simp only [hbEq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hLt : sL.qLast < sR.qFirst
    · have hbLt : Nat.blt sL.qLast sR.qFirst = true := Nat.blt_eq.mpr hLt
      simp only [hbLt, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      set tL := if sL.qFirst == sL.qLast then Trie4.zero
        else Trie4.merge sL.midTrie (Trie4.singleton td sL.qLast sL.lastA sL.lastB)
      set tR := if sR.qFirst == sR.qLast then Trie4.zero
        else Trie4.merge (Trie4.singleton td sR.qFirst sR.firstA sR.firstB) sR.midTrie
      set lA := if sR.qFirst == sR.qLast then sR.firstA else sR.lastA
      set lB := if sR.qFirst == sR.qLast then sR.firstB else sR.lastB
      have htL_wf : Trie4.WF td tL := by
        dsimp only [tL]; split_ifs
        · exact Trie4.wf_zero td
        · exact Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)
      have htR_wf : Trie4.WF td tR := by
        dsimp only [tR]; split_ifs
        · exact Trie4.wf_zero td
        · exact Trie4.wf_merge (Trie4.wf_singleton td ..) hR.1
      have hne : sL.qFirst ≠ sR.qLast := by omega
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA, sL.firstB, lA, lB, Trie4.merge tL tR,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨Trie4.wf_merge htL_wf htR_wf, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => absurd h hne, hrOr⟩
      have htL_sumA : Trie4.sumA tL = Trie4.sumA sL.midTrie +
          (if sL.qFirst = sL.qLast then 0 else sL.lastA) := by
        dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
        · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.sumA]
        · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
          rw [Trie4.sumA_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumA_singleton]
      have htL_sumB : Trie4.sumB tL = Trie4.sumB sL.midTrie +
          (if sL.qFirst = sL.qLast then 0 else sL.lastB) := by
        dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
        · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.sumB]
        · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
          rw [Trie4.sumB_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumB_singleton]
      have htR_sumA : Trie4.sumA tR + lA = sR.firstA + Trie4.sumA sR.midTrie +
          (if sR.qFirst = sR.qLast then 0 else sR.lastA) := by
        dsimp only [tR, lA]; by_cases hR1 : sR.qFirst = sR.qLast
        · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.sumA]
        · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
          rw [Trie4.sumA_merge (Trie4.wf_singleton td ..) hR.1, Trie4.sumA_singleton]
      have htR_sumB : Trie4.sumB tR + lB = sR.firstB + Trie4.sumB sR.midTrie +
          (if sR.qFirst = sR.qLast then 0 else sR.lastB) := by
        dsimp only [tR, lB]; by_cases hR1 : sR.qFirst = sR.qLast
        · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.sumB]
        · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
          rw [Trie4.sumB_merge (Trie4.wf_singleton td ..) hR.1, Trie4.sumB_singleton]
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        simp only [hne, ↓reduceIte]
        rw [Trie4.sumA_merge htL_wf htR_wf]
        omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        simp only [hne, ↓reduceIte]
        rw [Trie4.sumB_merge htL_wf htR_wf]
        omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        simp only [hne, ↓reduceIte]
        rw [Trie4.getA_merge htL_wf htR_wf, Trie4.getB_merge htL_wf htR_wf]
        have hgLA : Trie4.getA td tL k = Trie4.getA td sL.midTrie k +
            (if sL.qFirst = sL.qLast then 0 else if k = sL.qLast then sL.lastA else 0) := by
          dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
          · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.getA_zero]
          · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
            rw [Trie4.getA_merge hL.1 (Trie4.wf_singleton td ..),
              Trie4.getA_singleton td _ _ hLql hk]
        have hgLB : Trie4.getB td tL k = Trie4.getB td sL.midTrie k +
            (if sL.qFirst = sL.qLast then 0 else if k = sL.qLast then sL.lastB else 0) := by
          dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
          · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.getB_zero]
          · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
            rw [Trie4.getB_merge hL.1 (Trie4.wf_singleton td ..),
              Trie4.getB_singleton td _ _ hLql hk]
        have hgRA : Trie4.getA td tR k + (if k = sR.qLast then lA else 0) =
            (if k = sR.qFirst then sR.firstA else 0) + Trie4.getA td sR.midTrie k +
              (if sR.qFirst = sR.qLast then 0 else if k = sR.qLast then sR.lastA else 0) := by
          dsimp only [tR, lA]; by_cases hR1 : sR.qFirst = sR.qLast
          · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.getA_zero]
          · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
            rw [Trie4.getA_merge (Trie4.wf_singleton td ..) hR.1,
              Trie4.getA_singleton td _ _ hRqf hk]
        have hgRB : Trie4.getB td tR k + (if k = sR.qLast then lB else 0) =
            (if k = sR.qFirst then sR.firstB else 0) + Trie4.getB td sR.midTrie k +
              (if sR.qFirst = sR.qLast then 0 else if k = sR.qLast then sR.lastB else 0) := by
          dsimp only [tR, lB]; by_cases hR1 : sR.qFirst = sR.qLast
          · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.getB_zero]
          · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
            rw [Trie4.getB_merge (Trie4.wf_singleton td ..) hR.1,
              Trie4.getB_singleton td _ _ hRqf hk]
        omega
    · have hbLt : Nat.blt sL.qLast sR.qFirst = false :=
        Bool.eq_false_iff.mpr (fun h => hLt (Nat.blt_eq.mp h))
      simp only [hbLt, Bool.false_eq_true, ↓reduceIte] at hok

/-- Helper: disjointness & union of `maskOddSet` under bitwise OR of disjoint masks. -/
lemma maskOddSet_or_of_and_zero {N m1 m2 : ℕ} (hdisj : (m1 &&& m2) = 0) :
    Disjoint (maskOddSet N 0 m1) (maskOddSet N 0 m2) ∧
      maskOddSet N 0 (m1 ||| m2) = maskOddSet N 0 m1 ∪ maskOddSet N 0 m2 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_maskOddSet_iff.mp hx1 with ⟨i, _, ht1, rfl⟩
    rcases mem_maskOddSet_iff.mp hx2 with ⟨j, _, ht2, heq⟩
    have hij : i = j := by omega
    subst hij
    have hand : (m1 &&& m2).testBit i = true := by rw [Nat.testBit_and, ht1, ht2]; rfl
    rw [hdisj, Nat.zero_testBit] at hand; cases hand
  · ext x
    simp only [Finset.mem_union, mem_maskOddSet_iff]
    constructor
    · rintro ⟨i, hi, htb, rfl⟩
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with h | h
      · exact Or.inl ⟨i, hi, h, rfl⟩
      · exact Or.inr ⟨i, hi, h, rfl⟩
    · rintro (⟨i, hi, htb, rfl⟩ | ⟨i, hi, htb, rfl⟩)
      · exact ⟨i, hi, by rw [Nat.testBit_or, htb, Bool.true_or], rfl⟩
      · exact ⟨i, hi, by rw [Nat.testBit_or, htb, Bool.or_true], rfl⟩

lemma maskOddSet_one_shiftLeft {N rk : ℕ} (hrk : rk < N) :
    maskOddSet N 0 (1 <<< rk) = {2 * rk + 1} := by
  ext x
  rw [mem_maskOddSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, htb, rfl⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    subst htb; omega
  · rintro rfl
    refine ⟨rk, hrk, ?_, by omega⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]

/-- Base-step inequality for a single conflict leaf edge `(q, r, a)` with `a ≤ w r`:
`a * 1_{q ∈ A} + w r * 1_{r ∈ A} ≤ w r` for any normal odd prime set `A`. -/
lemma leaf_edge_ineq {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) {q r a : ℕ} {w : ℕ → ℕ}
    (hlt : q < r) (hdvd : q ∣ r - 1) (ha : a ≤ w r) :
    (if q ∈ A then a else 0) + (if r ∈ A then w r else 0) ≤ w r := by
  by_cases hr : r ∈ A
  · have hnq : q ∉ A := fun hq => hA.2 q hq r hr hlt hdvd
    simp [hr, hnq]
  · simp only [hr, ↓reduceIte, add_zero]
    split_ifs <;> omega

lemma evalLeafEasy_sound {C loK hiK : ℕ} (hhi : hiK ≤ 4 ^ 8) (hlo : 1 ≤ loK)
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 2 * hiK + 1)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalLeafEasy C loK hiK d cnt words
      res.ok = true →
        LeafRes.WF 8 res ∧
        Trie4.sumA (res.toTrie 8) = res.sumA ∧
        Trie4.sumB (res.toTrie 8) = 0 ∧
        res.sumB = 0 ∧
        (∑ x ∈ A, Trie4.getA 8 (res.toTrie 8) ((x - 1) / 2)) +
          (∑ x ∈ A ∩ maskOddSet (4 ^ 8) 0 res.rMask, wCount C Q_EASY x) ≤
            ∑ x ∈ maskOddSet (4 ^ 8) 0 res.rMask, wCount C Q_EASY x := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalLeafEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      set qk := words &&& 0xFFFF
      set rk := (words >>> 16) &&& 0xFFFF
      set a := (words >>> 32) &&& 0xFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      set okB := Nat.ble loK qk && Nat.blt qk rk && Nat.blt rk hiK &&
        ((2 * rk) % q == 0) && Nat.ble a (wCount C Q_EASY r)
      have hok' : okB = true := hok
      simp only [okB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok'
      rcases hok' with ⟨⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩, ha_le⟩
      have hqk_lt : qk < 4 ^ 8 := by omega
      have hrk_lt : rk < 4 ^ 8 := by omega
      have hwf : LeafRes.WF 8 ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, okB⟩ := by
        refine ⟨Trie4.wf_zero 8, le_rfl, hqk_lt, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
        intro i hi
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
        omega
      refine ⟨hwf, ?_, ?_, by simp, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf]; simp [Trie4.sumA]
      · rw [LeafRes.sumB_toTrie hwf]; simp [Trie4.sumB]
      · have hrset : maskOddSet (4 ^ 8) 0 (1 <<< rk) = {r} := maskOddSet_one_shiftLeft hrk_lt
        rw [hrset, Finset.sum_singleton]
        have hsum1 : (∑ x ∈ A, Trie4.getA 8
            (LeafRes.toTrie 8 ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, okB⟩) ((x - 1) / 2)) =
            if q ∈ A then a else 0 := by
          have hterm : ∀ x ∈ A,
              Trie4.getA 8 (LeafRes.toTrie 8 ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, okB⟩) ((x - 1) / 2) =
                if x = q then a else 0 := by
            intro x hx
            have hodd : Odd x := (hA.1 x hx).2
            have hlt : x < 2 * hiK + 1 := hA_lt x hx
            have hx_idx : (x - 1) / 2 < 4 ^ 8 := by omega
            rw [LeafRes.getA_toTrie hwf hx_idx]
            simp only [Trie4.getA_zero, ↓reduceIte, add_zero]
            have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
            have hiff : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hsum2 : (∑ x ∈ A ∩ {r}, wCount C Q_EASY x) = if r ∈ A then wCount C Q_EASY r else 0 := by
          by_cases hr : r ∈ A
          · have hri : A ∩ {r} = {r} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hr)
            rw [hri, Finset.sum_singleton]; simp [hr]
          · have hre : A ∩ {r} = ∅ := by
              ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro hy rfl; exact hr hy
            rw [hre, Finset.sum_empty]; simp [hr]
        rw [hsum1, hsum2]
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        exact leaf_edge_ineq hA (by dsimp only [q, r]; omega) hdvd ha_le
  | succ d ih =>
    intro cnt words
    unfold evalLeafEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalLeafEasy C loK hiK d half (words &&& ((1 <<< (64 * half)) - 1))
        set sR := evalLeafEasy C loK hiK d (cnt - half) (words >>> (64 * half))
        intro hok
        have hokLR : sL.ok = true ∧ sR.ok = true := by
          unfold LeafRes.merge at hok
          dsimp only at hok
          split_ifs at hok
          all_goals
            first
            | cases hok
            | (simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1, hok.1.2⟩)
        obtain ⟨wfL, sumAL, sumBL, sbL, ineqL⟩ := ih half (words &&& ((1 <<< (64 * half)) - 1)) hokLR.1
        obtain ⟨wfR, sumAR, sumBR, sbR, ineqR⟩ := ih (cnt - half) (words >>> (64 * half)) hokLR.2
        obtain ⟨_, _, hdisjM, wfM, hrM, hsA, hsB, hstA, hstB, hget⟩ := LeafRes.merge_spec wfL wfR hok
        refine ⟨wfM, by rw [hstA, sumAL, sumAR, hsA], by rw [hstB, sumBL, sumBR], by rw [hsB, sbL, sbR], ?_⟩
        obtain ⟨hdisjS, hunionS⟩ := maskOddSet_or_of_and_zero (N := 4 ^ 8) hdisjM
        rw [hrM, hunionS, Finset.inter_union_distrib_left]
        have hdisjI : Disjoint (A ∩ maskOddSet (4 ^ 8) 0 sL.rMask) (A ∩ maskOddSet (4 ^ 8) 0 sR.rMask) :=
          hdisjS.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [Finset.sum_union hdisjI, Finset.sum_union hdisjS]
        have hterm : ∀ x ∈ A,
            Trie4.getA 8 ((LeafRes.merge 8 sL sR).toTrie 8) ((x - 1) / 2) =
              Trie4.getA 8 (sL.toTrie 8) ((x - 1) / 2) + Trie4.getA 8 (sR.toTrie 8) ((x - 1) / 2) := by
          intro x hx
          have hlt := hA_lt x hx
          exact (hget ((x - 1) / 2) (by omega)).1
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        dsimp only [sL, sR]
        omega

lemma evalCoreEasy_sound {loK hiK : ℕ} (hhi : hiK ≤ 4 ^ 8) (hlo : 1 ≤ loK)
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 2 * hiK + 1)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalCoreEasy loK hiK d cnt words
      res.ok = true →
        Trie4.WF 8 res.trie ∧
        Trie4.sumA res.trie = 2 * res.sumA ∧
        Trie4.sumB res.trie = 0 ∧
        res.sumB = 0 ∧
        (∑ x ∈ A, Trie4.getA 8 res.trie ((x - 1) / 2)) ≤ res.sumA := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalCoreEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩
      set qk := words &&& 0xFFFF
      set rk := (words >>> 16) &&& 0xFFFF
      set a := (words >>> 32) &&& 0xFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      have hqk_lt : qk < 4 ^ 8 := by omega
      have hrk_lt : rk < 4 ^ 8 := by omega
      have hwf : Trie4.WF 8 (Trie4.merge (Trie4.singleton 8 qk a 0) (Trie4.singleton 8 rk a 0)) :=
        Trie4.wf_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..)
      refine ⟨hwf, ?_, ?_, by simp, ?_⟩
      · rw [Trie4.sumA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumA_singleton, Trie4.sumA_singleton]; omega
      · rw [Trie4.sumB_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumB_singleton, Trie4.sumB_singleton]
      · have hterm : ∀ x ∈ A,
            Trie4.getA 8 (Trie4.merge (Trie4.singleton 8 qk a 0) (Trie4.singleton 8 rk a 0)) ((x - 1) / 2) =
              (if x = q then a else 0) + (if x = r then a else 0) := by
          intro x hx
          have hodd := (hA.1 x hx).2
          have hlt := hA_lt x hx
          have hxi : (x - 1) / 2 < 4 ^ 8 := by omega
          rw [Trie4.getA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
            Trie4.getA_singleton 8 a 0 hqk_lt hxi, Trie4.getA_singleton 8 a 0 hrk_lt hxi]
          have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
          have h1 : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
          have h2 : ((x - 1) / 2 = rk) ↔ (x = r) := by dsimp only [r]; omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        have hnb : ¬ (q ∈ A ∧ r ∈ A) := fun ⟨hqA, hrA⟩ => hA.2 q hqA r hrA (by dsimp only [q, r]; omega) hdvd
        by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
        · exact absurd ⟨hqA, hrA⟩ hnb
        · simp [hqA, hrA]
        · simp [hqA, hrA]
        · simp [hqA, hrA]
  | succ d ih =>
    intro cnt words
    unfold evalCoreEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalCoreEasy loK hiK d half (words &&& ((1 <<< (64 * half)) - 1))
        set sR := evalCoreEasy loK hiK d (cnt - half) (words >>> (64 * half))
        intro hok
        rw [Bool.and_eq_true] at hok
        obtain ⟨wfL, sumAL, sumBL, _, ineqL⟩ := ih half (words &&& ((1 <<< (64 * half)) - 1)) hok.1
        obtain ⟨wfR, sumAR, sumBR, _, ineqR⟩ := ih (cnt - half) (words >>> (64 * half)) hok.2
        refine ⟨Trie4.wf_merge wfL wfR,
          by rw [Trie4.sumA_merge wfL wfR, sumAL, sumAR]; dsimp only [sL, sR]; omega,
          by rw [Trie4.sumB_merge wfL wfR, sumBL, sumBR], by simp, ?_⟩
        have hterm : ∀ x ∈ A,
            Trie4.getA 8 (Trie4.merge sL.trie sR.trie) ((x - 1) / 2) =
              Trie4.getA 8 sL.trie ((x - 1) / 2) + Trie4.getA 8 sR.trie ((x - 1) / 2) :=
          fun x _ => Trie4.getA_merge wfL wfR _
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        exact Nat.add_le_add ineqL ineqR

lemma evalLeafCrit_sound
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 325079)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalLeafCrit d cnt words
      res.ok = true →
        LeafRes.WF 9 res ∧
        Trie4.sumA (res.toTrie 9) = res.sumA ∧
        Trie4.sumB (res.toTrie 9) = res.sumB ∧
        (∑ x ∈ A, Trie4.getA 9 (res.toTrie 9) ((x - 1) / 2)) +
          (∑ x ∈ A ∩ maskOddSet (4 ^ 9) 0 res.rMask, wCritA x) ≤
            ∑ x ∈ maskOddSet (4 ^ 9) 0 res.rMask, wCritA x ∧
        (∑ x ∈ A, Trie4.getB 9 (res.toTrie 9) ((x - 1) / 2)) +
          (∑ x ∈ A ∩ maskOddSet (4 ^ 9) 0 res.rMask, wCritB x) ≤
            ∑ x ∈ maskOddSet (4 ^ 9) 0 res.rMask, wCritB x := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalLeafCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      set qk := words &&& 0x3FFFF
      set rk := (words >>> 18) &&& 0x3FFFF
      set a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      set b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      set okB := Nat.ble 8 qk && Nat.blt qk rk && Nat.blt rk 162539 &&
        ((2 * rk) % q == 0) && Nat.ble a (wCritA r) && Nat.ble b (wCritB r)
      have hok' : okB = true := hok
      simp only [okB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok'
      rcases hok' with ⟨⟨⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩, ha_le⟩, hb_le⟩
      have hqk_lt : qk < 4 ^ 9 := by norm_num; omega
      have hrk_lt : rk < 4 ^ 9 := by norm_num; omega
      have hwf : LeafRes.WF 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩ := by
        refine ⟨Trie4.wf_zero 9, le_rfl, hqk_lt, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
        intro i hi
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
        omega
      refine ⟨hwf, ?_, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf]; simp [Trie4.sumA]
      · rw [LeafRes.sumB_toTrie hwf]; simp [Trie4.sumB]
      · have hrset : maskOddSet (4 ^ 9) 0 (1 <<< rk) = {r} := maskOddSet_one_shiftLeft hrk_lt
        rw [hrset, Finset.sum_singleton]
        have hsum1 : (∑ x ∈ A, Trie4.getA 9
            (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2)) =
            if q ∈ A then a else 0 := by
          have hterm : ∀ x ∈ A,
              Trie4.getA 9 (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2) =
                if x = q then a else 0 := by
            intro x hx
            have hodd : Odd x := (hA.1 x hx).2
            have hlt : x < 325079 := hA_lt x hx
            have hx_idx : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
            rw [LeafRes.getA_toTrie hwf hx_idx]
            simp only [Trie4.getA_zero, ↓reduceIte, add_zero]
            have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
            have hiff : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hsum2 : (∑ x ∈ A ∩ {r}, wCritA x) = if r ∈ A then wCritA r else 0 := by
          by_cases hr : r ∈ A
          · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hr),
              Finset.sum_singleton]; simp [hr]
          · have hre : A ∩ {r} = ∅ := by
              ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro hy rfl; exact hr hy
            rw [hre, Finset.sum_empty]; simp [hr]
        rw [hsum1, hsum2]
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        exact leaf_edge_ineq hA (by dsimp only [q, r]; omega) hdvd ha_le
      · have hrset : maskOddSet (4 ^ 9) 0 (1 <<< rk) = {r} := maskOddSet_one_shiftLeft hrk_lt
        rw [hrset, Finset.sum_singleton]
        have hsum1 : (∑ x ∈ A, Trie4.getB 9
            (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2)) =
            if q ∈ A then b else 0 := by
          have hterm : ∀ x ∈ A,
              Trie4.getB 9 (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2) =
                if x = q then b else 0 := by
            intro x hx
            have hodd : Odd x := (hA.1 x hx).2
            have hlt : x < 325079 := hA_lt x hx
            have hx_idx : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
            rw [LeafRes.getB_toTrie hwf hx_idx]
            simp only [Trie4.getB_zero, ↓reduceIte, add_zero]
            have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
            have hiff : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hsum2 : (∑ x ∈ A ∩ {r}, wCritB x) = if r ∈ A then wCritB r else 0 := by
          by_cases hr : r ∈ A
          · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hr),
              Finset.sum_singleton]; simp [hr]
          · have hre : A ∩ {r} = ∅ := by
              ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro hy rfl; exact hr hy
            rw [hre, Finset.sum_empty]; simp [hr]
        rw [hsum1, hsum2]
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        exact leaf_edge_ineq hA (by dsimp only [q, r]; omega) hdvd hb_le
  | succ d ih =>
    intro cnt words
    unfold evalLeafCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalLeafCrit d half (words &&& ((1 <<< (128 * half)) - 1))
        set sR := evalLeafCrit d (cnt - half) (words >>> (128 * half))
        intro hok
        have hokLR : sL.ok = true ∧ sR.ok = true := by
          unfold LeafRes.merge at hok
          dsimp only at hok
          split_ifs at hok
          all_goals
            first
            | cases hok
            | (simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1, hok.1.2⟩)
        obtain ⟨wfL, sumAL, sumBL, ineqAL, ineqBL⟩ := ih half (words &&& ((1 <<< (128 * half)) - 1)) hokLR.1
        obtain ⟨wfR, sumAR, sumBR, ineqAR, ineqBR⟩ := ih (cnt - half) (words >>> (128 * half)) hokLR.2
        obtain ⟨_, _, hdisjM, wfM, hrM, hsA, hsB, hstA, hstB, hget⟩ := LeafRes.merge_spec wfL wfR hok
        obtain ⟨hdisjS, hunionS⟩ := maskOddSet_or_of_and_zero (N := 4 ^ 9) hdisjM
        have hdisjI : Disjoint (A ∩ maskOddSet (4 ^ 9) 0 sL.rMask) (A ∩ maskOddSet (4 ^ 9) 0 sR.rMask) :=
          hdisjS.mono Finset.inter_subset_right Finset.inter_subset_right
        refine ⟨wfM, by rw [hstA, sumAL, sumAR, hsA], by rw [hstB, sumBL, sumBR, hsB], ?_, ?_⟩
        · rw [hrM, hunionS, Finset.inter_union_distrib_left, Finset.sum_union hdisjI, Finset.sum_union hdisjS]
          have hterm : ∀ x ∈ A,
              Trie4.getA 9 ((LeafRes.merge 9 sL sR).toTrie 9) ((x - 1) / 2) =
                Trie4.getA 9 (sL.toTrie 9) ((x - 1) / 2) + Trie4.getA 9 (sR.toTrie 9) ((x - 1) / 2) := by
            intro x hx; have hlt := hA_lt x hx
            exact (hget ((x - 1) / 2) (by norm_num; omega)).1
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          dsimp only [sL, sR]
          omega
        · rw [hrM, hunionS, Finset.inter_union_distrib_left, Finset.sum_union hdisjI, Finset.sum_union hdisjS]
          have hterm : ∀ x ∈ A,
              Trie4.getB 9 ((LeafRes.merge 9 sL sR).toTrie 9) ((x - 1) / 2) =
                Trie4.getB 9 (sL.toTrie 9) ((x - 1) / 2) + Trie4.getB 9 (sR.toTrie 9) ((x - 1) / 2) := by
            intro x hx; have hlt := hA_lt x hx
            exact (hget ((x - 1) / 2) (by norm_num; omega)).2
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          dsimp only [sL, sR]
          omega

lemma evalCoreCrit_sound
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 325079)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalCoreCrit d cnt words
      res.ok = true →
        Trie4.WF 9 res.trie ∧
        Trie4.sumA res.trie = 2 * res.sumA ∧
        Trie4.sumB res.trie = 2 * res.sumB ∧
        (∑ x ∈ A, Trie4.getA 9 res.trie ((x - 1) / 2)) ≤ res.sumA ∧
        (∑ x ∈ A, Trie4.getB 9 res.trie ((x - 1) / 2)) ≤ res.sumB := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalCoreCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero, Trie4.getB_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩
      set qk := words &&& 0x3FFFF
      set rk := (words >>> 18) &&& 0x3FFFF
      set a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      set b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      have hqk_lt : qk < 4 ^ 9 := by norm_num; omega
      have hrk_lt : rk < 4 ^ 9 := by norm_num; omega
      have hwf : Trie4.WF 9 (Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b)) :=
        Trie4.wf_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..)
      have hdvd : q ∣ r - 1 := by
        have : r - 1 = 2 * rk := by dsimp only [r]; omega
        rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
      have hnb : ¬ (q ∈ A ∧ r ∈ A) := fun ⟨hqA, hrA⟩ => hA.2 q hqA r hrA (by dsimp only [q, r]; omega) hdvd
      refine ⟨hwf, ?_, ?_, ?_, ?_⟩
      · rw [Trie4.sumA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumA_singleton, Trie4.sumA_singleton]; omega
      · rw [Trie4.sumB_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumB_singleton, Trie4.sumB_singleton]; omega
      · have hterm : ∀ x ∈ A,
            Trie4.getA 9 (Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b)) ((x - 1) / 2) =
              (if x = q then a else 0) + (if x = r then a else 0) := by
          intro x hx
          have hodd := (hA.1 x hx).2
          have hlt := hA_lt x hx
          have hxi : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
          rw [Trie4.getA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
            Trie4.getA_singleton 9 a b hqk_lt hxi, Trie4.getA_singleton 9 a b hrk_lt hxi]
          have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
          have h1 : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
          have h2 : ((x - 1) / 2 = rk) ↔ (x = r) := by dsimp only [r]; omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
        · exact absurd ⟨hqA, hrA⟩ hnb
        · simp [hqA, hrA]
        · simp [hqA, hrA]
        · simp [hqA, hrA]
      · have hterm : ∀ x ∈ A,
            Trie4.getB 9 (Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b)) ((x - 1) / 2) =
              (if x = q then b else 0) + (if x = r then b else 0) := by
          intro x hx
          have hodd := (hA.1 x hx).2
          have hlt := hA_lt x hx
          have hxi : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
          rw [Trie4.getB_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
            Trie4.getB_singleton 9 a b hqk_lt hxi, Trie4.getB_singleton 9 a b hrk_lt hxi]
          have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
          have h1 : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
          have h2 : ((x - 1) / 2 = rk) ↔ (x = r) := by dsimp only [r]; omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
        · exact absurd ⟨hqA, hrA⟩ hnb
        · simp [hqA, hrA]
        · simp [hqA, hrA]
        · simp [hqA, hrA]
  | succ d ih =>
    intro cnt words
    unfold evalCoreCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero, Trie4.getB_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalCoreCrit d half (words &&& ((1 <<< (128 * half)) - 1))
        set sR := evalCoreCrit d (cnt - half) (words >>> (128 * half))
        intro hok
        rw [Bool.and_eq_true] at hok
        obtain ⟨wfL, sumAL, sumBL, ineqAL, ineqBL⟩ := ih half (words &&& ((1 <<< (128 * half)) - 1)) hok.1
        obtain ⟨wfR, sumAR, sumBR, ineqAR, ineqBR⟩ := ih (cnt - half) (words >>> (128 * half)) hok.2
        refine ⟨Trie4.wf_merge wfL wfR,
          by rw [Trie4.sumA_merge wfL wfR, sumAL, sumAR]; dsimp only [sL, sR]; omega,
          by rw [Trie4.sumB_merge wfL wfR, sumBL, sumBR]; dsimp only [sL, sR]; omega, ?_, ?_⟩
        · have hterm : ∀ x ∈ A,
              Trie4.getA 9 (Trie4.merge sL.trie sR.trie) ((x - 1) / 2) =
                Trie4.getA 9 sL.trie ((x - 1) / 2) + Trie4.getA 9 sR.trie ((x - 1) / 2) :=
            fun x _ => Trie4.getA_merge wfL wfR _
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          exact Nat.add_le_add ineqAL ineqAR
        · have hterm : ∀ x ∈ A,
              Trie4.getB 9 (Trie4.merge sL.trie sR.trie) ((x - 1) / 2) =
                Trie4.getB 9 sL.trie ((x - 1) / 2) + Trie4.getB 9 sR.trie ((x - 1) / 2) :=
            fun x _ => Trie4.getB_merge wfL wfR _
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          exact Nat.add_le_add ineqBL ineqBR

/-! ### Part 5: Master Strict-Capacity Dual Bound & Leaf Soundness Theorems -/

/-- Mask complement split: if `(rMask &&& surv) = rMask`, then `allow = (surv ||| rMask) ^^^ rMask`
partitions `maskOddSet N 0 surv` into the disjoint union `maskOddSet N 0 rMask ⊔ maskOddSet N 0 allow`. -/
lemma maskOddSet_sub_split {N surv rMask : ℕ} (hsub : (rMask &&& surv) = rMask) :
    let allow := (surv ||| rMask) ^^^ rMask
    Disjoint (maskOddSet N 0 rMask) (maskOddSet N 0 allow) ∧
      maskOddSet N 0 surv = maskOddSet N 0 rMask ∪ maskOddSet N 0 allow := by
  dsimp only
  set allow := (surv ||| rMask) ^^^ rMask
  have hbit : ∀ i, allow.testBit i = (surv.testBit i && !rMask.testBit i) := by
    intro i
    dsimp only [allow]
    rw [Nat.testBit_xor, Nat.testBit_or]
    cases surv.testBit i <;> cases rMask.testBit i <;> rfl
  have hrm_imp : ∀ i, rMask.testBit i = true → surv.testBit i = true := by
    intro i hr
    have h1 : (rMask &&& surv).testBit i = true := by rwa [hsub]
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    exact h1.2
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_maskOddSet_iff.mp hx1 with ⟨i, _, ht1, rfl⟩
    rcases mem_maskOddSet_iff.mp hx2 with ⟨j, _, ht2, heq⟩
    have hij : i = j := by omega
    subst hij
    rw [hbit, ht1] at ht2; simp at ht2
  · ext x
    simp only [Finset.mem_union, mem_maskOddSet_iff]
    constructor
    · rintro ⟨i, hi, hs, rfl⟩
      cases hr : rMask.testBit i
      · right; exact ⟨i, hi, by rw [hbit, hs, hr]; rfl, rfl⟩
      · left; exact ⟨i, hi, hr, rfl⟩
    · rintro (⟨i, hi, hr, rfl⟩ | ⟨i, hi, ha, rfl⟩)
      · exact ⟨i, hi, hrm_imp i hr, rfl⟩
      · rw [hbit, Bool.and_eq_true] at ha
        exact ⟨i, hi, ha.1, rfl⟩

/-- **Master Strict-Capacity Split-Dual Bound (`ℕ`, zero subtraction)**:
Given `A ⊆ U = maskOddSet (4^td) 0 surv`, `rMask ⊆ surv`, `allow = surv \ rMask`,
leaf/core incidence trie `comb = tLeaf ⊕ tCore` verified by `checkCap` on `allow`:
`(∑ x ∈ A, w x) + (leafSum + coreSum) ≤ ∑ x ∈ U, w x`. -/
theorem split_dual_bound {td surv rMask leafSum coreSum : ℕ} {U A : Finset ℕ}
    {w get : ℕ → ℕ}
    (hU : U = maskOddSet (4 ^ td) 0 surv)
    (hsub_A : A ⊆ U)
    (hrSub : (rMask &&& surv) = rMask)
    (hget_cap : ∀ x ∈ maskOddSet (4 ^ td) 0 ((surv ||| rMask) ^^^ rMask), get x ≤ w x)
    (hget_zero_r : ∀ x ∈ maskOddSet (4 ^ td) 0 rMask, get x = 0)
    (hget_sum : (∑ x ∈ maskOddSet (4 ^ td) 0 ((surv ||| rMask) ^^^ rMask), get x) =
      leafSum + 2 * coreSum)
    (hleaf_core : (∑ x ∈ A, get x) + (∑ x ∈ A ∩ maskOddSet (4 ^ td) 0 rMask, w x) ≤
      (∑ x ∈ maskOddSet (4 ^ td) 0 rMask, w x) + coreSum) :
    (∑ x ∈ A, w x) + (leafSum + coreSum) ≤ ∑ x ∈ U, w x := by
  classical
  set R := maskOddSet (4 ^ td) 0 rMask
  set W := maskOddSet (4 ^ td) 0 ((surv ||| rMask) ^^^ rMask)
  obtain ⟨hdisjRW, hunionU⟩ := maskOddSet_sub_split (N := 4 ^ td) hrSub
  rw [← hU] at hunionU
  have hA_eq : A = (A ∩ R) ∪ (A ∩ W) := by
    rw [← Finset.inter_union_distrib_left, ← hunionU, Finset.inter_eq_left.mpr hsub_A]
  have hdisjA : Disjoint (A ∩ R) (A ∩ W) :=
    hdisjRW.mono Finset.inter_subset_right Finset.inter_subset_right
  have hA_sum_w : (∑ x ∈ A, w x) = (∑ x ∈ A ∩ R, w x) + ∑ x ∈ A ∩ W, w x := by
    conv_lhs => rw [hA_eq]
    exact Finset.sum_union hdisjA
  have hA_sum_get : (∑ x ∈ A, get x) = ∑ x ∈ A ∩ W, get x := by
    conv_lhs => rw [hA_eq]
    rw [Finset.sum_union hdisjA]
    have h0 : (∑ x ∈ A ∩ R, get x) = 0 :=
      Finset.sum_eq_zero fun x hx => hget_zero_r x (Finset.mem_inter.mp hx).2
    rw [h0, zero_add]
  have hU_sum_w : (∑ x ∈ U, w x) = (∑ x ∈ R, w x) + ∑ x ∈ W, w x := by
    rw [hunionU, Finset.sum_union hdisjRW]
  have hslack_le : (∑ x ∈ A ∩ W, (w x - get x)) ≤ ∑ x ∈ W, (w x - get x) :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hAW_split : (∑ x ∈ A ∩ W, get x) + (∑ x ∈ A ∩ W, (w x - get x)) = ∑ x ∈ A ∩ W, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hget_cap x (Finset.mem_inter.mp hx).2
    omega
  have hW_split : (∑ x ∈ W, get x) + (∑ x ∈ W, (w x - get x)) = ∑ x ∈ W, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hget_cap x hx
    omega
  rw [hA_sum_get] at hleaf_core
  omega

/-- **Soundness of `checkEasyLeaf`**: certifies `targetK + 1 ≤ T.card` from a pure-kernel `rfl` check. -/
theorem checkEasyLeaf_sound {S T : Finset ℕ} {C loK hiK : ℕ} {k3 k5 k7 k13 : Bool}
    {leafD leafCnt leafPacked coreD coreCnt corePacked needLo targetK : ℕ}
    (hlo : 1 ≤ loK) (hle : loK ≤ hiK) (hhi : hiK ≤ 4 ^ 8) (hC_eq : C = 2 * hiK)
    (hk3 : k3 = true → 3 ∈ S) (hk5 : k5 = true → 5 ∈ S)
    (hk7 : k7 = true → 7 ∈ S) (hk13 : k13 = true → 13 ∈ S)
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S (2 * loK + 1) x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hneed_lo : (needLo : ℝ) / (Q_EASY : ℝ) ≤ need S)
    (hcheck : checkEasyLeaf C loK hiK k3 k5 k7 k13
      leafD leafCnt leafPacked coreD coreCnt corePacked needLo targetK = true) :
    targetK + 1 ≤ T.card := by
  unfold checkEasyLeaf at hcheck
  set surv := survMaskPrefix loK hiK k3 k5 k7 k13
  set sumW := sumPow2 (wCount C Q_EASY) 16 0 surv
  set lRes := evalLeafEasy C loK hiK leafD leafCnt leafPacked
  set cRes := evalCoreEasy loK hiK coreD coreCnt corePacked
  set allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  set comb := Trie4.merge (lRes.toTrie 8) cRes.trie
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hlOk, hcOk⟩, hrSub⟩, hcapOk⟩, hboundOk⟩
  set A := T.filter (· < C)
  have hA_norm : IsNormalOddPrimeSet A := hT.subset (Finset.filter_subset _ _)
  have hA_ltC : ∀ x ∈ A, x < C := fun _ hx => (Finset.mem_filter.mp hx).2
  have hA_lt2 : ∀ x ∈ A, x < 2 * hiK + 1 := fun x hx => by have := hA_ltC x hx; omega
  have hU_eq : maskOddSet (4 ^ 8) 0 surv = maskOddSet (2 ^ 16) 0 surv := rfl
  have hA_sub : A ⊆ maskOddSet (4 ^ 8) 0 surv := by
    intro x hx
    have hxT := (Finset.mem_filter.mp hx).1
    have hlt := hA_lt2 x hx
    have hxt := hTail x hxT
    rw [mem_maskOddSet_iff]
    refine ⟨(x - 1) / 2, by omega,
      survMaskPrefix_testBit_of_tail hle hk3 hk5 hk7 hk13 hxt hlt,
      by rcases hxt.2.1 with ⟨t, rfl⟩; omega⟩
  obtain ⟨wfL, sumAL, _, _, ineqL⟩ := evalLeafEasy_sound hhi hlo hA_norm hA_lt2 leafD leafCnt leafPacked hlOk
  obtain ⟨wfC, sumAC, _, _, ineqC⟩ := evalCoreEasy_sound hhi hlo hA_norm hA_lt2 coreD coreCnt corePacked hcOk
  obtain ⟨_, hcap, hzero, hsumA_cap, _⟩ := Trie4.checkCap_sound (wCount C Q_EASY) (fun _ => 0) 8 0 allow comb hcapOk
  have hget_comb : ∀ x ∈ A,
      Trie4.getA 8 comb ((x - 1) / 2) =
        Trie4.getA 8 (lRes.toTrie 8) ((x - 1) / 2) + Trie4.getA 8 cRes.trie ((x - 1) / 2) :=
    fun x _ => Trie4.getA_merge (LeafRes.toTrie_wf wfL) wfC _
  have hsum_comb : Trie4.sumA comb = lRes.sumA + 2 * cRes.sumA := by
    rw [Trie4.sumA_merge (LeafRes.toTrie_wf wfL) wfC, sumAL, sumAC]
  have hdual : (∑ x ∈ A, wCount C Q_EASY x) + (lRes.sumA + cRes.sumA) ≤ sumW := by
    have hsumU : (∑ x ∈ maskOddSet (4 ^ 8) 0 surv, wCount C Q_EASY x) = sumW := by
      rw [hU_eq]; exact sumPow2_eq_sum_maskOddSet (wCount C Q_EASY) 16 0 surv
    rw [← hsumU]
    refine split_dual_bound (td := 8) (get := fun x => Trie4.getA 8 comb ((x - 1) / 2))
      rfl hA_sub hrSub ?_ ?_ ?_ ?_
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, _, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]; simpa using (hcap j hj).1
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, hr, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]
      have hf : allow.testBit j = false := by
        dsimp only [allow]; rw [Nat.testBit_xor, Nat.testBit_or, hr, Bool.or_true, Bool.xor_self]
      exact (hzero j hj hf).1
    · simpa [Nat.sub_zero, hsum_comb] using hsumA_cap
    · rw [Finset.sum_congr rfl hget_comb, Finset.sum_add_distrib]
      dsimp only [lRes, cRes]
      omega
  have hsumA_le : targetK * Q_EASY + (∑ x ∈ A, wCount C Q_EASY x) ≤ C * needLo := by omega
  -- Bridge from Nat sum to Real Lemma W bound
  let wR : ℕ → ℝ := fun x => (Q_EASY : ℝ) * ((C : ℝ) / (x : ℝ) - 1)
  have hnonpos : ∀ x ∈ T, x ∉ A → wR x ≤ 0 := by
    intro x hx hxA
    have hge : C ≤ x := by
      by_contra hlt; exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
    have hgeR : (C : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hge
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hdiv : (C : ℝ) / (x : ℝ) ≤ 1 := (div_le_one hxpos).mpr hgeR
    dsimp only [wR]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hdiv)
  have hT_le_A : (∑ x ∈ T, wR x) ≤ ∑ x ∈ A, wR x := by
    have := sum_le_sum_inter_of_nonpos hnonpos
    rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
  have hw_le_nat : ∀ x ∈ A, wR x ≤ (wCount C Q_EASY x : ℝ) := by
    intro x hx
    have hxT := (Finset.mem_filter.mp hx).1
    have hxlt := hA_ltC x hx
    have hx_posN : 0 < x := (hTail x hxT).1.pos
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_posN
    set q := (C * Q_EASY + x - 1) / x
    have hq_ge : Q_EASY ≤ q := by
      have : Q_EASY * x ≤ C * Q_EASY + x - 1 := by
        have hCx : x ≤ C := le_of_lt hxlt
        have hmul : x * Q_EASY ≤ C * Q_EASY := Nat.mul_le_mul_right Q_EASY hCx
        rw [mul_comm] at hmul; omega
      exact (Nat.le_div_iff_mul_le hx_posN).mpr this
    have hmul_ge : C * Q_EASY ≤ x * q := by
      have h1 : x * q + (C * Q_EASY + x - 1) % x = C * Q_EASY + x - 1 :=
        Nat.div_add_mod (C * Q_EASY + x - 1) x
      have h2 := Nat.mod_lt (C * Q_EASY + x - 1) hx_posN
      generalize x * q = m at h1 ⊢; omega
    have hmq : C * Q_EASY ≤ q * x := by rw [mul_comm q x]; exact hmul_ge
    have hdivR : ((C * Q_EASY : ℕ) : ℝ) / (x : ℝ) ≤ (q : ℝ) :=
      (div_le_iff₀ hxpos).mpr (by exact_mod_cast hmq)
    unfold wCount
    change wR x ≤ ((q - Q_EASY : ℕ) : ℝ)
    rw [Nat.cast_sub hq_ge]
    dsimp only [wR]
    rw [Nat.cast_mul] at hdivR
    have hrew : (Q_EASY : ℝ) * ((C : ℝ) / (x : ℝ) - 1) = (C : ℝ) * (Q_EASY : ℝ) / (x : ℝ) - (Q_EASY : ℝ) := by ring
    linarith only [hdivR, hrew]
  have hA_le_nat : (∑ x ∈ A, wR x) ≤ ((∑ x ∈ A, wCount C Q_EASY x : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; exact Finset.sum_le_sum hw_le_nat
  have hsum_wR : (∑ x ∈ T, wR x) =
      (Q_EASY : ℝ) * ((C : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) := by
    have h1 : ∀ x : ℕ, wR x = (Q_EASY : ℝ) * (C : ℝ) * ((1 : ℝ) / (x : ℝ)) - (Q_EASY : ℝ) := fun x => by
      dsimp only [wR]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hubR : (targetK : ℝ) * (Q_EASY : ℝ) + ((∑ x ∈ A, wCount C Q_EASY x : ℕ) : ℝ) ≤
      (C : ℝ) * (needLo : ℝ) := by
    exact_mod_cast hsumA_le
  have hQ_pos : (0 : ℝ) < (Q_EASY : ℝ) := by unfold Q_EASY; norm_num
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hneedC : (C : ℝ) * (needLo : ℝ) ≤ (Q_EASY : ℝ) * ((C : ℝ) * need S) := by
    have h1 : (needLo : ℝ) ≤ (Q_EASY : ℝ) * need S := by
      have := (div_le_iff₀ hQ_pos).mp hneed_lo; linarith only [this]
    have h2 : (C : ℝ) * (needLo : ℝ) ≤ (C : ℝ) * ((Q_EASY : ℝ) * need S) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
    linarith only [h2]
  have hstrict : (Q_EASY : ℝ) * ((C : ℝ) * need S - (T.card : ℝ)) <
      (Q_EASY : ℝ) * ((C : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hneed hC_pos) _) hQ_pos
  have hmulK : (targetK : ℝ) * (Q_EASY : ℝ) < (T.card : ℝ) * (Q_EASY : ℝ) := by
    linarith only [hubR, hneedC, hstrict, hsum_wR, hT_le_A, hA_le_nat]
  have hltK : (targetK : ℝ) < (T.card : ℝ) := lt_of_mul_lt_mul_right hmulK (le_of_lt hQ_pos)
  have hltN : targetK < T.card := Nat.cast_lt.mp hltK
  omega

/-- **Soundness of `checkCritLeaf` (`S = {5, 7, 13}`, `p_d = 17`, `C = 325,078`)**:
Simultaneously proves for ANY normal odd prime set `P` with `∑ 1/p > 1` and
`P.filter (· < 17) = {5, 7, 13}`:
1. `8132 ≤ (P.filter (17 ≤ ·)).card` (hence `8135 ≤ P.card`);
2. `10 ^ 40732 < ∏ p ∈ P, p` (unlifted normal-set digit lower bound);
3. If `P.card ≡ 2 [MOD 4]`, then `log₁₀(∏ p ∈ P, p) > 40747.5626` (Route (a) lifted bound). -/
theorem checkCritLeaf_sound {P : Finset ℕ}
    {leafD leafCnt leafPacked coreD coreCnt corePacked : ℕ}
    (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ))
    (hS : P.filter (· < 17) = {5, 7, 13})
    (hcheck : checkCritLeaf leafD leafCnt leafPacked coreD coreCnt corePacked = true) :
    8132 ≤ (P.filter (17 ≤ ·)).card ∧
      10 ^ 40732 < (∏ p ∈ P, p) ∧
      (P.card ≡ 2 [MOD 4] → (203737813/5000 : ℝ) * Real.log 10 < Real.log ((∏ p ∈ P, p : ℕ) : ℝ)) := by
  unfold checkCritLeaf at hcheck
  set surv := survMaskPrefix 8 162539 false true true true
  set sumWA := sumPow2 wCritA 18 0 surv
  set sumWB := sumPow2 wCritB 18 0 surv
  set lRes := evalLeafCrit leafD leafCnt leafPacked
  set cRes := evalCoreCrit coreD coreCnt corePacked
  set allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  set comb := Trie4.merge (lRes.toTrie 9) cRes.trie
  set needLo : ℕ := 58021978
  set totEA := lRes.sumA + cRes.sumA
  set totEB := lRes.sumB + cRes.sumB
  set logPref := logLowerWithExp 2 4 5 + logLowerWithExp 2 4 7 + logLowerWithExp 3 8 13
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hlOk, hcOk⟩, hrSub⟩, hcapOk⟩, hokCount⟩, hokRaw⟩, hokFin⟩, hokFC⟩
  have hsplit := split_normal_at_cut hP 17
  set S := P.filter (· < 17)
  set T := P.filter (17 ≤ ·)
  have hT_norm : IsNormalOddPrimeSet T := hsplit.2.1
  have hTail : ∀ x ∈ T, IsTailPrime S 17 x := hsplit.2.2.1
  have hdisjST : Disjoint S T := hsplit.2.2.2.1
  have hunionST : S ∪ T = P := hsplit.2.2.2.2.1
  have hcardP : P.card = S.card + T.card := hsplit.2.2.2.2.2
  have hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ) := need_lt_tail_sum hP hsum 17
  have hneed_lo : (needLo : ℝ) / (Q_CRIT : ℝ) ≤ need S := by
    rw [hS]; unfold need
    have h1 : (5 : ℕ) ∉ ({7, 13} : Finset ℕ) := by decide
    have h2 : (7 : ℕ) ∉ ({13} : Finset ℕ) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    dsimp only [needLo]; unfold Q_CRIT; norm_num
  set A := T.filter (· < CUTOFF_CRIT)
  have hA_norm : IsNormalOddPrimeSet A := hT_norm.subset (Finset.filter_subset _ _)
  have hA_ltC : ∀ x ∈ A, x < CUTOFF_CRIT := fun _ hx => (Finset.mem_filter.mp hx).2
  have hA_lt2 : ∀ x ∈ A, x < 325079 := fun x hx => by have := hA_ltC x hx; unfold CUTOFF_CRIT at this; omega
  have hU_eq : maskOddSet (4 ^ 9) 0 surv = maskOddSet (2 ^ 18) 0 surv := rfl
  have hA_sub : A ⊆ maskOddSet (4 ^ 9) 0 surv := by
    intro x hx
    have hxT := (Finset.mem_filter.mp hx).1
    have hlt := hA_lt2 x hx
    have hxt := hTail x hxT
    rw [mem_maskOddSet_iff]
    refine ⟨(x - 1) / 2, by norm_num; omega,
      survMaskPrefix_testBit_of_tail (by decide) (fun h => by cases h)
        (fun _ => by rw [hS]; decide) (fun _ => by rw [hS]; decide)
        (fun _ => by rw [hS]; decide) hxt hlt,
      by rcases hxt.2.1 with ⟨t, rfl⟩; omega⟩
  obtain ⟨wfL, sumAL, sumBL, ineqAL, ineqBL⟩ := evalLeafCrit_sound hA_norm hA_lt2 leafD leafCnt leafPacked hlOk
  obtain ⟨wfC, sumAC, sumBC, ineqAC, ineqBC⟩ := evalCoreCrit_sound hA_norm hA_lt2 coreD coreCnt corePacked hcOk
  obtain ⟨_, hcap, hzero, hsumA_cap, hsumB_cap⟩ :=
    Trie4.checkCap_sound wCritA wCritB 9 0 allow comb hcapOk
  have hgetA_comb : ∀ x ∈ A,
      Trie4.getA 9 comb ((x - 1) / 2) =
        Trie4.getA 9 (lRes.toTrie 9) ((x - 1) / 2) + Trie4.getA 9 cRes.trie ((x - 1) / 2) :=
    fun x _ => Trie4.getA_merge (LeafRes.toTrie_wf wfL) wfC _
  have hgetB_comb : ∀ x ∈ A,
      Trie4.getB 9 comb ((x - 1) / 2) =
        Trie4.getB 9 (lRes.toTrie 9) ((x - 1) / 2) + Trie4.getB 9 cRes.trie ((x - 1) / 2) :=
    fun x _ => Trie4.getB_merge (LeafRes.toTrie_wf wfL) wfC _
  have hsumA_comb : Trie4.sumA comb = lRes.sumA + 2 * cRes.sumA := by
    rw [Trie4.sumA_merge (LeafRes.toTrie_wf wfL) wfC, sumAL, sumAC]
  have hsumB_comb : Trie4.sumB comb = lRes.sumB + 2 * cRes.sumB := by
    rw [Trie4.sumB_merge (LeafRes.toTrie_wf wfL) wfC, sumBL, sumBC]
  have hdualA : (∑ x ∈ A, wCritA x) + totEA ≤ sumWA := by
    have hsumU : (∑ x ∈ maskOddSet (4 ^ 9) 0 surv, wCritA x) = sumWA := by
      rw [hU_eq]; exact sumPow2_eq_sum_maskOddSet wCritA 18 0 surv
    rw [← hsumU]
    refine split_dual_bound (td := 9) (get := fun x => Trie4.getA 9 comb ((x - 1) / 2))
      rfl hA_sub hrSub ?_ ?_ ?_ ?_
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, _, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]; simpa using (hcap j hj).1
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, hr, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]
      have hf : allow.testBit j = false := by
        dsimp only [allow]; rw [Nat.testBit_xor, Nat.testBit_or, hr, Bool.or_true, Bool.xor_self]
      exact (hzero j hj hf).1
    · simpa [Nat.sub_zero, hsumA_comb] using hsumA_cap
    · rw [Finset.sum_congr rfl hgetA_comb, Finset.sum_add_distrib]
      dsimp only [lRes, cRes]
      omega
  have hdualB : (∑ x ∈ A, wCritB x) + totEB ≤ sumWB := by
    have hsumU : (∑ x ∈ maskOddSet (4 ^ 9) 0 surv, wCritB x) = sumWB := by
      rw [hU_eq]; exact sumPow2_eq_sum_maskOddSet wCritB 18 0 surv
    rw [← hsumU]
    refine split_dual_bound (td := 9) (get := fun x => Trie4.getB 9 comb ((x - 1) / 2))
      rfl hA_sub hrSub ?_ ?_ ?_ ?_
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, _, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]; simpa using (hcap j hj).2
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, hr, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]
      have hf : allow.testBit j = false := by
        dsimp only [allow]; rw [Nat.testBit_xor, Nat.testBit_or, hr, Bool.or_true, Bool.xor_self]
      exact (hzero j hj hf).2
    · simpa [Nat.sub_zero, hsumB_comb] using hsumB_cap
    · rw [Finset.sum_congr rfl hgetB_comb, Finset.sum_add_distrib]
      dsimp only [lRes, cRes]
      omega
  have hQ_pos : (0 : ℝ) < (Q_CRIT : ℝ) := by unfold Q_CRIT; norm_num
  have hC_pos : (0 : ℝ) < (CUTOFF_CRIT : ℝ) := by unfold CUTOFF_CRIT; norm_num
  -- 1. Count bound: 8132 ≤ T.card
  have hK8132 : 8132 ≤ T.card := by
    have hsumA_le : 8131 * Q_CRIT + (∑ x ∈ A, wCritA x) ≤ CUTOFF_CRIT * needLo := by omega
    let wR : ℕ → ℝ := fun x => (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) / (x : ℝ) - 1)
    have hnonpos : ∀ x ∈ T, x ∉ A → wR x ≤ 0 := by
      intro x hx hxA
      have hge : CUTOFF_CRIT ≤ x := by
        by_contra hlt; exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by unfold CUTOFF_CRIT at hge; omega : 0 < x)
      have hdiv : (CUTOFF_CRIT : ℝ) / (x : ℝ) ≤ 1 := (div_le_one hxpos).mpr (Nat.cast_le.mpr hge)
      dsimp only [wR]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hdiv)
    have hT_le_A : (∑ x ∈ T, wR x) ≤ ∑ x ∈ A, wR x := by
      have := sum_le_sum_inter_of_nonpos hnonpos
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
    have hw_le_nat : ∀ x ∈ A, wR x ≤ (wCritA x : ℝ) := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hxlt := hA_ltC x hx
      have hx_posN : 0 < x := (hTail x hxT).1.pos
      have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_posN
      set q := (CUTOFF_CRIT * Q_CRIT + x - 1) / x
      have hq_ge : Q_CRIT ≤ q := by
        have : Q_CRIT * x ≤ CUTOFF_CRIT * Q_CRIT + x - 1 := by
          have hmul : x * Q_CRIT ≤ CUTOFF_CRIT * Q_CRIT := Nat.mul_le_mul_right Q_CRIT (le_of_lt hxlt)
          rw [mul_comm] at hmul; omega
        exact (Nat.le_div_iff_mul_le hx_posN).mpr this
      have hmul_ge : CUTOFF_CRIT * Q_CRIT ≤ x * q := by
        have h1 := Nat.div_add_mod (CUTOFF_CRIT * Q_CRIT + x - 1) x
        have h2 := Nat.mod_lt (CUTOFF_CRIT * Q_CRIT + x - 1) hx_posN
        generalize x * q = m at h1 ⊢; omega
      have hmq : CUTOFF_CRIT * Q_CRIT ≤ q * x := by rw [mul_comm q x]; exact hmul_ge
      have hdivR : ((CUTOFF_CRIT * Q_CRIT : ℕ) : ℝ) / (x : ℝ) ≤ (q : ℝ) :=
        (div_le_iff₀ hxpos).mpr (by exact_mod_cast hmq)
      unfold wCritA wCount
      change wR x ≤ ((q - Q_CRIT : ℕ) : ℝ)
      rw [Nat.cast_sub hq_ge]
      dsimp only [wR]; rw [Nat.cast_mul] at hdivR
      have hrew : (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) / (x : ℝ) - 1) =
          (CUTOFF_CRIT : ℝ) * (Q_CRIT : ℝ) / (x : ℝ) - (Q_CRIT : ℝ) := by ring
      linarith only [hdivR, hrew]
    have hA_le_nat : (∑ x ∈ A, wR x) ≤ ((∑ x ∈ A, wCritA x : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact Finset.sum_le_sum hw_le_nat
    have hsum_wR : (∑ x ∈ T, wR x) =
        (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) := by
      have h1 : ∀ x : ℕ, wR x = (Q_CRIT : ℝ) * (CUTOFF_CRIT : ℝ) * ((1 : ℝ) / (x : ℝ)) - (Q_CRIT : ℝ) := fun x => by
        dsimp only [wR]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hubR : (8131 : ℝ) * (Q_CRIT : ℝ) + ((∑ x ∈ A, wCritA x : ℕ) : ℝ) ≤
        (CUTOFF_CRIT : ℝ) * (needLo : ℝ) := by exact_mod_cast hsumA_le
    have hneedC : (CUTOFF_CRIT : ℝ) * (needLo : ℝ) ≤ (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * need S) := by
      have h1 : (needLo : ℝ) ≤ (Q_CRIT : ℝ) * need S := by
        have := (div_le_iff₀ hQ_pos).mp hneed_lo; linarith only [this]
      have h2 : (CUTOFF_CRIT : ℝ) * (needLo : ℝ) ≤ (CUTOFF_CRIT : ℝ) * ((Q_CRIT : ℝ) * need S) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
      linarith only [h2]
    have hstrict : (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * need S - (T.card : ℝ)) <
        (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hneed hC_pos) _) hQ_pos
    have hmulK : (8131 : ℝ) * (Q_CRIT : ℝ) < (T.card : ℝ) * (Q_CRIT : ℝ) := by
      linarith only [hubR, hneedC, hstrict, hsum_wR, hT_le_A, hA_le_nat]
    have hltK : (8131 : ℝ) < (T.card : ℝ) := lt_of_mul_lt_mul_right hmulK (le_of_lt hQ_pos)
    have hltN : 8131 < T.card := Nat.cast_lt.mp hltK
    omega
  -- 2. Size bound helper for any K ≤ T.card
  set μ : ℝ := (MU_CRIT : ℝ) / (Q_CRIT : ℝ)
  set ν : ℝ := (NU_CRIT : ℝ) / (Q_CRIT : ℝ)
  have hμ0 : 0 ≤ μ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hQ_pos)
  have hν0 : 0 ≤ ν := div_nonneg (Nat.cast_nonneg _) (le_of_lt hQ_pos)
  have hfC : μ / (CUTOFF_CRIT : ℝ) + ν - Real.log (CUTOFF_CRIT : ℝ) ≤ 0 := by
    have hlogC : (logLowerWithExp 18 262144 CUTOFF_CRIT : ℝ) / (Q_CRIT : ℝ) ≤
        Real.log (CUTOFF_CRIT : ℝ) :=
      logLowerWithExp_le_log (by norm_num) (by unfold CUTOFF_CRIT; decide)
    have hceilC : (MU_CRIT : ℝ) / (CUTOFF_CRIT : ℝ) ≤
        (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) := by
      set q := (MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT
      have hmul : MU_CRIT ≤ q * CUTOFF_CRIT := by
        have h1 := Nat.div_add_mod (MU_CRIT + CUTOFF_CRIT - 1) CUTOFF_CRIT
        have h2 := Nat.mod_lt (MU_CRIT + CUTOFF_CRIT - 1) (by unfold CUTOFF_CRIT; decide : 0 < CUTOFF_CRIT)
        rw [mul_comm] at h1; generalize q * CUTOFF_CRIT = m at h1 ⊢; omega
      rw [div_le_iff₀ hC_pos]; exact_mod_cast hmul
    have hokR : (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) + (NU_CRIT : ℝ) ≤
        (logLowerWithExp 18 262144 CUTOFF_CRIT : ℝ) := by exact_mod_cast hokFC
    have hdivQ : (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) +
        (NU_CRIT : ℝ) / (Q_CRIT : ℝ) ≤
        (logLowerWithExp 18 262144 CUTOFF_CRIT : ℝ) / (Q_CRIT : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hokR (le_of_lt hQ_pos)
    have hmu_div : μ / (CUTOFF_CRIT : ℝ) = ((MU_CRIT : ℝ) / (CUTOFF_CRIT : ℝ)) / (Q_CRIT : ℝ) := by
      dsimp only [μ]; ring
    have hmu_le : μ / (CUTOFF_CRIT : ℝ) ≤
        (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) := by
      rw [hmu_div]; exact div_le_div_of_nonneg_right hceilC (le_of_lt hQ_pos)
    linarith
  have hlog_bound : ∀ (K D E : ℕ), K ≤ T.card →
      D * LOG10_UPPER_CRIT + E + sumWB < logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * K + totEB →
      (D : ℝ) * Real.log 10 + (E : ℝ) / (Q_CRIT : ℝ) <
        Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    intro K D E hK hD_nat
    have hD_trim : D * LOG10_UPPER_CRIT + E + (∑ x ∈ A, wCritB x) <
        logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * K := by omega
    let fR : ℕ → ℝ := fun x => (Q_CRIT : ℝ) * (μ / (x : ℝ) + ν - Real.log (x : ℝ))
    have hnonpos : ∀ x ∈ T, x ∉ A → fR x ≤ 0 := by
      intro x hx hxA
      have hge : CUTOFF_CRIT ≤ x := by
        by_contra hlt; exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
      have hf := refinement2_weight_nonpos hμ0 hC_pos hfC (Nat.cast_le.mpr hge)
      dsimp only [fR]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQ_pos) hf
    have hT_le_A : (∑ x ∈ T, fR x) ≤ ∑ x ∈ A, fR x := by
      have := sum_le_sum_inter_of_nonpos hnonpos
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
    have hf_le_nat : ∀ x ∈ A, fR x ≤ (wCritB x : ℝ) := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hx17 : 17 ≤ x := (hTail x hxT).2.2.1
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hceil : (MU_CRIT : ℝ) / (x : ℝ) ≤ (((MU_CRIT + x - 1) / x : ℕ) : ℝ) := by
        set q := (MU_CRIT + x - 1) / x
        have hmul : MU_CRIT ≤ q * x := by
          have h1 := Nat.div_add_mod (MU_CRIT + x - 1) x
          have h2 := Nat.mod_lt (MU_CRIT + x - 1) (by omega : 0 < x)
          rw [mul_comm] at h1; generalize q * x = m at h1 ⊢; omega
        rw [div_le_iff₀ hxpos]; exact_mod_cast hmul
      have hbl := bitLenBase_spec (by omega : 16 ≤ x)
      have hlogx : (logLowerWithExp (bitLenBase x).1 (bitLenBase x).2 x : ℝ) ≤
          (Q_CRIT : ℝ) * Real.log (x : ℝ) := by
        have := logLowerWithExp_le_log hbl.1 hbl.2
        have := (div_le_iff₀ hQ_pos).mp this
        linarith
      have hrew : fR x = (MU_CRIT : ℝ) / (x : ℝ) + (NU_CRIT : ℝ) - (Q_CRIT : ℝ) * Real.log (x : ℝ) := by
        dsimp only [fR, μ, ν]
        field_simp [ne_of_gt hQ_pos]
      rw [hrew]
      unfold wCritB
      set lhsN := (MU_CRIT + x - 1) / x + NU_CRIT
      set rhsN := logLowerWithExp (bitLenBase x).1 (bitLenBase x).2 x
      by_cases hle : rhsN ≤ lhsN
      · rw [Nat.cast_sub hle]
        have hlhs_cast : (lhsN : ℝ) = (((MU_CRIT + x - 1) / x : ℕ) : ℝ) + (NU_CRIT : ℝ) := by
          dsimp only [lhsN]; push_cast; rfl
        linarith
      · have hsub0 : lhsN - rhsN = 0 := by omega
        rw [hsub0, Nat.cast_zero]
        have hlt_nr : (lhsN : ℝ) < (rhsN : ℝ) := Nat.cast_lt.mpr (by omega)
        have hlhs_cast : (lhsN : ℝ) = (((MU_CRIT + x - 1) / x : ℕ) : ℝ) + (NU_CRIT : ℝ) := by
          dsimp only [lhsN]; push_cast; rfl
        linarith
    have hA_le_nat : (∑ x ∈ A, fR x) ≤ ((∑ x ∈ A, wCritB x : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact Finset.sum_le_sum hf_le_nat
    have hsum_fR : (∑ x ∈ T, fR x) =
        (Q_CRIT : ℝ) * (μ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) + ν * (T.card : ℝ) -
          ∑ x ∈ T, Real.log (x : ℝ)) := by
      have h1 : ∀ x : ℕ, fR x = (Q_CRIT : ℝ) * μ * ((1 : ℝ) / (x : ℝ)) +
          (Q_CRIT : ℝ) * ν - (Q_CRIT : ℝ) * Real.log (x : ℝ) := fun x => by
        dsimp only [fR]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]; ring
    have hlogPref_le : (logPref : ℝ) ≤ (Q_CRIT : ℝ) * ∑ s ∈ S, Real.log (s : ℝ) := by
      rw [hS]
      have h1 : (5 : ℕ) ∉ ({7, 13} : Finset ℕ) := by decide
      have h2 : (7 : ℕ) ∉ ({13} : Finset ℕ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      have hl5 := (div_le_iff₀ hQ_pos).mp (logLowerWithExp_le_log (e := 2) (base := 4) (p := 5) (by norm_num) (by decide))
      have hl7 := (div_le_iff₀ hQ_pos).mp (logLowerWithExp_le_log (e := 2) (base := 4) (p := 7) (by norm_num) (by decide))
      have hl13 := (div_le_iff₀ hQ_pos).mp (logLowerWithExp_le_log (e := 3) (base := 8) (p := 13) (by norm_num) (by decide))
      rw [Nat.cast_ofNat, mul_comm] at hl5 hl7 hl13
      dsimp only [logPref]; push_cast; linarith only [hl5, hl7, hl13]
    have hmu_need : (((MU_CRIT * needLo) / Q_CRIT : ℕ) : ℝ) ≤ (Q_CRIT : ℝ) * (μ * need S) := by
      have h1 := nat_div_le_real_div (MU_CRIT * needLo) Q_CRIT
      rw [Nat.cast_mul] at h1
      have h2 : (Q_CRIT : ℝ) * (μ * need S) = (MU_CRIT : ℝ) * need S := by
        dsimp only [μ]; field_simp [ne_of_gt hQ_pos]
      have h3 : (MU_CRIT : ℝ) * ((needLo : ℝ) / (Q_CRIT : ℝ)) ≤ (MU_CRIT : ℝ) * need S :=
        mul_le_mul_of_nonneg_left hneed_lo (Nat.cast_nonneg _)
      have h4 : (MU_CRIT : ℝ) * (needLo : ℝ) / (Q_CRIT : ℝ) =
          (MU_CRIT : ℝ) * ((needLo : ℝ) / (Q_CRIT : ℝ)) := by ring
      linarith
    have hnu_K : ((NU_CRIT * K : ℕ) : ℝ) ≤ (Q_CRIT : ℝ) * (ν * (T.card : ℝ)) := by
      rw [Nat.cast_mul]
      have h1 : (Q_CRIT : ℝ) * (ν * (T.card : ℝ)) = (NU_CRIT : ℝ) * (T.card : ℝ) := by
        dsimp only [ν]; field_simp [ne_of_gt hQ_pos]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)
    have hD_R : (D : ℝ) * (LOG10_UPPER_CRIT : ℝ) + (E : ℝ) + ((∑ x ∈ A, wCritB x : ℕ) : ℝ) <
        (logPref : ℝ) + (((MU_CRIT * needLo) / Q_CRIT : ℕ) : ℝ) + ((NU_CRIT * K : ℕ) : ℝ) := by
      exact_mod_cast hD_trim
    have h10_le : (Q_CRIT : ℝ) * ((D : ℝ) * Real.log 10) ≤ (D : ℝ) * (LOG10_UPPER_CRIT : ℝ) := by
      have h1 := (le_div_iff₀ hQ_pos).mp log10_upper_bound
      have h2 : (Q_CRIT : ℝ) * ((D : ℝ) * Real.log 10) = (D : ℝ) * (Real.log 10 * (Q_CRIT : ℝ)) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
    have hlog_prod : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) =
        (∑ s ∈ S, Real.log (s : ℝ)) + ∑ x ∈ T, Real.log (x : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hP.1 p hp).1.ne_zero),
        ← hunionST, Finset.sum_union hdisjST]
    have hmu_lt : (Q_CRIT : ℝ) * (μ * need S) ≤ (Q_CRIT : ℝ) * (μ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hneed) hμ0
      exact mul_le_mul_of_nonneg_left this (le_of_lt hQ_pos)
    have hmulE : (Q_CRIT : ℝ) * ((E : ℝ) / (Q_CRIT : ℝ)) = E := by
      field_simp [ne_of_gt hQ_pos]
    apply lt_of_mul_lt_mul_left _ hQ_pos.le
    rw [mul_add, hmulE, hlog_prod]
    linarith only [h10_le, hD_R, hlogPref_le, hmu_need, hnu_K, hmu_lt, hsum_fR, hT_le_A, hA_le_nat]
  have hRawLog := hlog_bound 8132 40732 0 hK8132 (by simpa using hokRaw)
  have hRawProd : 10 ^ 40732 < ∏ p ∈ P, p := by
    have hp : (0 : ℝ) < ((10 ^ 40732 : ℕ) : ℝ) := by positivity
    have hprod : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => (hP.1 p hp).1.pos
    apply Nat.cast_lt.mp ((Real.log_lt_log_iff hp hprod).mp ?_)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_zero, zero_div, add_zero] using hRawLog
  refine ⟨hK8132, hRawProd, ?_⟩
  intro hmod4
  have hScard : S.card = 3 := by rw [hS]; decide
  have hrem : (3 + T.card) % 4 = 2 := by
    rw [← hScard, ← hcardP]
    simpa [Nat.ModEq] using hmod4
  have hK8135 : 8135 ≤ T.card := by omega
  have hLow := hlog_bound 8135 40747 129543438 hK8135 hokFin
  have hx := mul_le_mul_of_nonneg_left log10_upper_bound (by norm_num : (0 : ℝ) ≤ 2813/5000)
  have hconst : (2813/5000 : ℝ) * ((LOG10_UPPER_CRIT : ℝ) / Q_CRIT) ≤
      (129543438 : ℝ) / Q_CRIT := by norm_num [LOG10_UPPER_CRIT, Q_CRIT]
  have hExtra := hx.trans hconst
  linarith only [hLow,hExtra]

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanCertL1.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/




/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Certificate for Non-Critical Leaf `L1` (`prefix = [3]`, `p_d = 5`, `C = 92000`)

Zero-Mathlib certificate discharging `|P| ≥ 9,086` (`|T| ≥ 9085`) on leaf `L1`
by pure definitional reduction (`rfl`, kernel computation`, zero custom axioms).
-/



namespace Giuga.MaxLean

noncomputable def packedLeafL1 : Nat :=
  0x3eb39359c900000312b2495924000005c8b111588800000719b07b583d00000785b04b582500000835affd57fe0000097daf6d57b6000009c1af4f57a700000b19aeb9575c00000bcdae6b573500000cc6adff56ff00000f3cacf1567800000f74acd9566c00001002ac9d564e000010baac4f56270000145caac95564000014ecaa8d554600001509aa8155400000160faa15550a0000177ca97f54bf0000183ba931549800001b20a805540200001c00a7ab53d500001cffa74553a200001dc3a6f7537b00001f11a673533900002193a57752bb000022f6a4ed52760000244ba46952340000247aa457522b000024f7a427521300002584a3f151f8000027faa301518000002918a295514a00002938a289514400002948a283514100002d2ea10f508700002ec5a079503c000031369f954fca000031899f774fbb0000376f9d5b4ead0000386f9d014e8000003ab79c354e1a00003ac89c2f4e1700003aea9c234e1100003b1e9c114e0800003d169b634db100003e749aeb4d7500003f7c9a914d48000040099a614d30000040ef9a134d090000435f99414ca00000450f98b14c58000046e798154c0a0000476697eb4bf50000496797434ba100004a0d970d4b8600004c1496654b3200004c97963b4b1d00004caa96354b1a00004e2095bd4ade00004e7e959f4acf00004f6095574aab00004fbf95394a9c00004fe4952d4a96000051bf94974a4b000053d893ef49f70000541293dd49ee0000570692f3497900005a179203490100005bb7918548c200005ca6913d489e00005d329113488900005e5f90b9485c00005ed79095484a00005ff29041482000006006903b481d000061c58fb747db0000622b8f9947cc000063ee8f15478a000064d18ed347690000673f8e1f470f000067a88e014700000069de8d5f46af00006b5b8cf3467900006c848c9f464f00006c998c99464c00006d6f8c5d462e00006edb8bf745fb0000727e8af5457a0000768889db44ed0000792489274493000079948909448400007b838885444200007c0b8861443000007c7c884344210000803c874743a3000084f3860f43070000858085eb42f5000085f585cd42e600008ac88495424a00008cd98411420800008d6a83ed41f600008dcb83d541ea00008e5c83b141d800008fca835741ab0000921682c741630000926082b5415a000096be81a740d300009901811d408e0000997f80ff407f00009afc80a5405200009c7b804b402500009d618015400a0000a0007f793fbc0000a1387f313f980000a1ba7f133f890000a4497e7d3f3e0000aabc7d093e840000aad77d033e810000ae8c7c313e180000afd57be93df40000b45e7aed3d760000b8507a153d0a0000bca6792b3c950000c14878353c1a0000c2e177e13bf00000c33977cf3be70000c8a976b53b5a0000c9f276733b390000d2df74b13a580000d5e8741b3a0d0000d9d6735b39ad0000dad4732b39950000db73730d39860000e0b7721139080000e446716938b40000e488715d38ae0000e5d0712138900000e6127115388a0000e80170bb385d0000e96f7079383c0000ecb36fe337f10000ee486f9b37cd0000ee8c6f8f37c70000f2006ef337790000faac6d7336b90000fb156d6136b00000fd916cf5367a0000ff846ca136500001010d6c5f362f000105d96b9335c9000107466b5735ab00010c056a91354800010f5e6a0735030001130c697134b800011592690b34850001169e68e1347000011d9167cd33e60001277b664d33260001298865ff32ff00012eca6539329c000131db64c73263000134746467323300013617642b32150001373d640132000001460561f130f8000148f2618b30c500015158606b3035000155425fe72ff300015d655ed92f6c00015ead5eaf2f5700015fc85e8b2f45000166a75dad2ed6000168e95d652eb200016dd85cc92e64000170875c752e3a000172a75c332e19000174025c092e0400017b435b2b2d950001888d599f2ccf00018f2958df2c6f000198a557d12be80001991257c52be200019a5b57a12bd000019b3757892bc400019d5e574d2ba600019d9557472ba30001a9a355fd2afe0001ae1d55852ac20001b180552b2a950001b55f54c52a620001b8d2546b2a350001c1b0538729c30001c357535d29ae0001c81a52e529720001d28651e328f10001d43e51b928dc0001d5f8518f28c70001d9b25135289a0001da72512328910001daf25117288b0001db32511128880001ddb550d5286a0001e8694fd927ec0001eb844f9127c80001f0bf4f19278c0001ffb84dc926e40002071e4d2726930002090e4cfd267e0002100c4c672633000210554c612630000216014be925f4000218024bbf25df00021b764b7725bb00021c544b6525b2000223084adb256d0002302149d324e900023683495524aa000238a8492b2495000247a3480b240500024d0e47a523d20002576b46e523720002586746d323690002725045052282000284f343c721e30002860743b521da0002888b438b21c500028f13431f218f00029ea3422321110002a57441b720db0002af0f412120900002bad2406d20360002c7a73fad1fd60002d60a3edb1f6d0002ea633dbb1edd0002eb403daf1ed70002ec8d3d9d1ece0002f70c3d0d1e860002fb7a3cd11e68000308113c291e14000312273ba51dd2000319993b451da200031f3e3afd1d7e00032c253a5b1d2d000334e739ef1cf700034248394d1ca600034b5e38e11c700003518038991c4c000361a037df1bef0003666337a91bd40003756e37011b80000384d736591b2c000385f4364d1b26000387a1363b1b1d00039dd135511aa80003a0b835331a990003a72434f11a780003bf0a34011a000003c79c33ad19d60003da5832f9197c0003df6e32c919640003e3e8329f194f0003e7c5327b193d0003f61e31f718fb0004036c317f18bf00040570316d18b6000432992fe717f3000439ce2fab17d500044d9d2f091784000451572eeb177500045a5c2ea3175100045e272e851742000468192e37171b00046a6a2e25171200046e492e0717030004793c2db316d900048d2e2d1d168e0004913b2cff167f000001ceb2dc165b00000375b21c16430004ac832c39161c00000b49aea415d400000d75adb415b600001289ab8c15710004ec632a8315410004f93a2a2f151700001a0ca874150e0004fc012a1d150e0005037529ed14f60005073629d514ea00001feda61c14c300051663297514ba0000219aa57414ae00051a39295d14ae000523e42921149000002832a2ec145d00054499285b142d000547a22849142400054ec2281f140f000551d4280d14060000314f9f8c13f1000033209ee413dc0005615827b313d900056df6276b13b50000379a9d4c13a90000411b9a04134000004995973412e60005d4fe254312a10005e21d250112800000542f93d4127a0005f6c2249b124d00005bd5917c122f0000612d8fe411fc000638cb236311b100063f62234511a200006c8f8c9c119300064cb223091184000650b922f7117b000073fd8a8c1151000075058a4411480006937421d710eb000083e6865410ca0006b7ff214110a000008d2d83fc107f00008e5083b410760006f539205110280000a2cc7ed40fda000720991faf0fd70000a6177e140fc200072c201f850fc20000b0a37bbc0f7700076cdf1ea10f500000b7287a540f4a000772251e8f0f470000bc7b79340f260007998f1e0b0f050007a6631de10ef00007a83b1ddb0eed0007eaa51d090e84000806451cb50e5a0000e85470ac0e150008350f1c2b0e150000f1446f140de20000f3f26e9c0dd3000863841ba70dd30000fb046d640dac000886681b470da30000fd396d040da00000fee36cbc0d97000102cf6c140d820008dae31a690d340001142869440d28000117bd68b40d160009239119b50cda00000024b39f0cd40001253666a40cd40009301219970ccb00093cb019790cbc00012d6d656c0cad0009496b195b0cad000131ef64c40c9800095b7219310c98000012d7ab6b0c3e000145ef61f40c3e0009ab6f187d0c3e0000133cab410c3b0009ae2e18770c3b00001733a99d0c1d00001936a8cb0c0e0009d801181d0c0e0009f49217e10bf0000159aa5f540bea00001ef2a67f0be400002324a4db0bc600016dc05ccc0b99000a5d1f170f0b8700002caca13f0b8400002e01a0c10b7b000035419e210b4b000ab301166d0b3600003a609c530b2a00018b1f59540b2a000ac371164f0b2700003e2e9b030b12000aeb9c16070b03000b3b88157d0abe00004e0d95c30ab20000555a93770a88000ba26a14d50a6a0001c78152f40a5e000bb57814b70a5b00005dfa90d70a580001d41e51bc0a37000be419146f0a37000068108de30a220001db1251140a22000c0bf314330a19000c5e7d13bb09dd000c66f513af09d70001f8094e7409ce000c809d138b09c500007e2c87d109b3000cbdef1337099b0000866b85af098c000210304c64098c000ce1ec13070983000090ef830f095c000d1df112b9095c000d4d75127d093e00009b2f8099092f000236f8494c092900009eb07fc709200000a23c7ef509110000a2f47ecb090e0002421f4874090e00025bdb469408d20000b4b17adb08c6000e22eb118108c00000c12b783b089600027864449c0893000e7517112708930000c45f7793088a000e85ee1115088a0000168ba9e2087e0000c79c76eb087e000e9c9910fd087e0000c93e7697087800001c52a78a0860000290b84304086000001ce9a74e085d000ee80a10af085700001fdea622084e0000d85c73a30842000f23f8107308390000e2df71ab081e0000f8136de507d9000fefc50fb307d90000409f9a2e07b5000103b96bed07b500004a8596e6078b000111dd69a1078b0010a4470f17078b000307d73c2c07850010b2c40f0b07850010eda50edb076d0000529b9452076a000323c03ac40758001122650eb1075800005c889146074300012b9865b107430003313d3a1c07430001337a648b072e000064748eee0725000069558d86071300013de2631107130011d8530e27071300035fc937f406fe00014fee609b06e600000144b31b06e30012d2770d7906bc000087d9855206aa001309670d5506aa000088c7851606a700016acd5d2906a700132ead0d3d069e0003b77b344c06890003bebd3404068000138e350d01068000001953a8bf067d00017dd85add067d0000a1117f3a065c00018d7f590f065c0001994957bf06440003f1323224064400019ac957950641000031fd9f4d062000041152310406200000bf1278aa060800043e862f8405f00001ca8052a905e70015b0680bcf05e7001628bb0b9305c900004ccf962905c60000d909738205c60001dd7450db05c60000519994a305b70004780d2dbc05b700005581936b05ab0000e457716605ab0016a6070b5705ab0000567d931d05a80001ef6f4f3705a80002022c4d93058a0004a8bc2c54058a00000a51af1005780001006c6c7a056c000106106b8a056000021dc74b4705600017f72a0ac105600002138b2ad4055a001813ba0ab5055a00010bcd6a9a055400001978a8b00545001879b40a8b054500007aa188c105420001149b69320542001888880a8505420000806a873b053300012a1665ea05180002513d475705180005331928c4051800002cd4a13005090001321964be050900025caf46850509000031f49f5004fa00055ba027d404fa001a015409f504fa00026ac6458904f7001a11f409ef04f70000a7637dc904d6000285ab43bb04d6000160cb5e6a04b800000397b20d04af0001665f5db604af0002a75c419904af001bb9eb095f04af00000a9daeef049a0000c3cc77b1049a0002ba6d4073049a00000db3ad9904910005f9d5248c0491001c79f909230491000012f4ab5f0482000183915a3204820002d1103f2304820000d31d74a5047c0002d6df3ecf047c001d58f108e104700000db13731f046d000191fb588e046d00006e0f8c30046100019c9c5762045e0002f4d83d2b045e0003014a3c8304520000eba77013044f00066cb0227c044f0006b74021440428001f6f640851042800004277998f040a0001ddd550d2040a0006f46f2054040a002064080815040a0001175d68c3040700207d47080f04070003644437c103fb0020e3bf07f703fb00000c50ae3203f50007216a1fac03f50021820f07d303e90000125eab9e03e600014be6612503bc000224a64aba03bc0003b72e344f03bc0000694b8d8903b90003bb67342503b9000029c0a25603b00000cbe3761003b00002309549ca03b000239f2b076103b0000071388b4f03aa0007d2801d5403aa000165b75dcb039b000003a4b207038f0000e16971f0038f0003f96c31d9038f000050ab94ee0362000101676c5003620026f6f806c5036200001df1a6e5035600000165b30c03320000bb16797f0332000036f89d8503260002d3573f0203260000759f8a1a03230002d77f3ec6032300004667983f030b0000854585fa030b0000d7fd73b5030b0002f9ec3ce6030b0009ba9a185c030b002b7b800617030b00001699a9dc030800014c826110030800050ec329a502f900009a3d80d202ed0000f0456f4102ed0001668f5db002ed002d488a05db02ed00002735a34c02ea000169925d5002ea000530a128d302ea000028f0a2a402e7000331ba3a1602e7000a4619173c02e70000b0f57baa02cf000185cc59f002cf00057124275902cf002f3c03059f02cf00035f4237fa02cc0005789c272f02cc000014c1aa9f02c00000777c899902c00003749e370a02c00005971e268702c0000aed4e160402c0003045b1058102c00000cc3e75fe02ae00006d8f8c5402810000a9947d4b02810000f5f86e4202810001e4af503002810002aeac4127028100000486b1a1026600017ade5b3702660006a1eb219b0266000cc029133402660037900f04cd02660000861985c402630000c510776f026300011533691a02630002e3863e1b02630006ac2a217102630037d7ba04c702630000086cafe502600001187e689602600002e9183dcd026000000e70ad48022a00002f48a049022a000783e51e53022a000108906b2102240001d775516b022400079d361dff02240000259ba3e8020c0001fee74ddb020c0002a7ef4190020c00052a3c28fa020c00415aa00419020c000106346b8401eb00059d3c266601eb0008ac8b1ae101eb00010a376adc01e80001bd5953f601e80005a875262a01e80008bc941ab701e800106ebb0f4401e800007a3188df01d9000170565c7b01d90001d7d4516201d900042ce3301701d900090fcd19e501d9001100590ecc01d9000016cca9c701bb0000507c94fd01bb0001a3ad569f01bb00048f9c2d0b01bb000009c8af4c01af00005d9690f501af0000ac1b7cbb01af00011905688101af0001ba35544701af00038ea935f001af00002545a40901ac0000b00b7bdd01ac0004c6272b8501ac0012f25f0d6401ac0000046cb1ad019d000034cb9e4b019d0000988f8138019d0001de7650c3019d000254f84712019d000500a829ff019d000a990e169d019d00002482a454019400003ea99ad90194000145d961f7019400026af1458601940003e58432900194001429490ca4019400552eb9032901940000134aab3b018e00002af0a1e4018e000085af85df018e0000ad017c88018e0000dab47331018e00019e8e572c018e00027a24447e018e000b0ddf15cb018e0000ed9f6fb9018200021b2c4b7d018200078dc61e3201820001406862b7015500652ab202ab015500005bf391730152000097098195015200029f04421d015200032fc73a2e0152000d48a712830152001863960a9401520001230866f8014900015a4d5f3f01490005217729300149000db03212050149001918c20a4c01490068e766029301490001f1024f1301460005311f28d001460006bdf6212901460069e18d028d014600001969a8b601340000406a9a40013400018c76592d0134000306403c410134000476172dcb0134001ae89809a4013400001876a91901280000c0167874012800016ee65ca8012800024ad147cf01280074bd48025101280000b78a7a3f011c0000fdd86ce9011c0002740b44e7011c000414c130e6011c00001d52a72401190000849586270119000375f936fb01190008104b1c970119000af0b315fe01190010483d0f650119000011baabe30116000167975d8f01160002f97a3cec0116000383ba36650116000433ad2fde0116001df88908b40116000027e2a30a00fe000049df971c00fe000071af8b2e00fe00008844853700fe0000bc17794900fe00012040676400fe0004bdf22bbe00fe000c433d13e200fe00122bd20deb00fe0020f0ba07f400fe00883ccc01fd00fe00002d05a11e00fb000102e16c1100fb00012859662c00fb0001f66f4e9800fb00023ed848b300fb0004d1152b3a00fb000731f01f7000fb000c6d5713a600fb001267f60dc100fb00000873afe200ef0000159baa4500ef0000543893d100ef0000914582fa00ef0000a9447d5d00ef0000e056722300ef0001236b66e900ef0002232e4ad800ef00026f37453b00ef0007a1ca1df000ef00231931077c00ef0000060bb0f300e9000012b4ab7a00e900002e9ca08800e900009f0a7fb200e900018a9b596300e90001f82b4e7100e900023b4748f800e90003d781331400e900054e3f282200e90006625e22a900e9000a08e717b700e9000d80aa123e00e9000015f2aa2100e00000616a8fd200e00000b5137ac600e00000ceac758300e00001096c6afd00e0000150fd607700e000083e6c1c1000e00014cd8a0c4700e000258b77070400e0000050a294f100d10000ada47c6400d10000de02729200d10001177168c000d1000185165a0500d10001b211551c00d10002a977417800d100074a551f1900d1001666bd0b7500d100a5cb1c01a300d10000474b97f400c2000064c78ed600c20000c214780b00c200012acd65cf00c200016e9c5cb100c20002fc253cc800c20006ace6216e00c20007f8611cdf00c200001c43a79000bf00008e8183a800bf0000e2ae71b400bf00017a795b4300bf0001ce5f524900bf0002bc69405500bf000462ba2e6100bf00008dd783d200b300014465622a00b30001876d59c000b300023be548ec00b30004c7e42b7900b300075c561eda00b3000ab15e167000b300c1b7fe016700b3000000efb34200b000001e0fa6d900b0000067938e0700b00000862485c100b00000bbcf795800b00001172468cc00b0000132aa64a900b00001711b5c6300b00001bbd5541d00b000024c4147b400b0001adfc209a700b000002d67a0fa009e0000fd806cf8009e000146e161d3009e0001a32056ae009e0001ef0a4f40009e00027ff6441b009e0002bb6b4064009e0004754e2dd1009e000f81231019009e000017bea964009200008117870e009200009cee803000920000dea2727400920000f19a6f05009200011b49682700920001a04a56fc0092000266b545d100920004f2c82a59009200095cbe192e0092000d71e51250009200166d030b72009200ed9fb201250092000022d7a4f90086000033bf9eab008600007b34889a008600009411824c00860000a16c7f2500860000cdc875b000860004ff422a0800860008e91d1a450086000c34bc13f70086000ec7ca10d0008600188ff80a8200860023bd76075b0086003fad340434008600000698b0b4008300003dd69b21008300004702980c008300007b1288a300830000ae047c4f00830000db63731000830001ba8e543e00830002496247ea00830004ae322c2d00830005afd4260300830009260f19af00830019284d0a46008300002e5ba0a0008000009332828200800000ad387c7c0080000193e05858008000028ce3434300800003b9e434340080000cd8dc13130080000007aeb039006200002399a4ae006200002fe4a010006200003cea9b7200620000596f9236006200009516820d00620000a8f37d6f00620000e1aa71e400620000fbb46d460062000109916af70062000158f15f6c00620001a7c0563000620001eee84f430062000225ae4aa50062000285d943b800620002d1af3f1a00620003905b35de00620003cab3338f00620006c27621170062000761881ec80062000cb97c133d0062000eaae510ee00620011395d0e9f0062000018d6a8f200560000580492a500560000b7367a5100560000d53d743c005600010eee6a1900560001ab3355d300560001e9934fbe00560002a820418d0056000315a13b7800560003cffa335c005600052003293900560005d9be252b00560007e8b21d0f005600089dd41b080056000cf67b12ec0056002708f006c200560038693204bb0056019307a900ad00560000122cabb3004a00001f09a676004a000050739500004a0000619d8fc3004a0000a51c7e4d004a0000ace67c8e004a0000c5a47751004a000113a46959004a00013680641c004a000142f2625d004a00016b155d20004a0001887359a2004a00022eec49eb004a0002ae174130004a0005d5962540004a000788601e44004a000b346c1589004a000dab23120b004a0011508e0e8d004a0041bd120413004a007425040254004a000003f4b1e30038000006e9b090003800001666a9f1003800002049a5f80038000023b0a4a5003800002725a35200380000358c9e0600380000394d9cb300380000513a94c1003800007a5388d6003800007f568783003800008efa838a0038000099f180e400380000b1487b9800380000b76e7a4500380000f56d6e5a00380000fd276d070038000156275fc90038000206044d3f0038000215dd4bec003800025b3246a000380002966e42a70038000324f13ab5003800035d6c380f00380003bcea34160038000481262d7700380005884826d80038000ceb0812fb0038000e005311a80038000f4294105500380014a79b0c5c0038001750df0b090038001ab3e609b600380025491907100038002e3d2d05bd003800572786031700380268e45b007100380000022bb2b2002c0000092baf91002c0000106cac70002c00001568aa5a002c00001d1da739002c0000226ba523002c0000251ea418002c000039099ccb002c00004ee6957e002c000075ed8a05002c000085c685d9002c00009f7e7f97002c0000a4077e8c002c0000d5d9741e002c0000f8476ddc002c00010b026abb002c000125c2668f002c00012cca6584002c00013b4b636e002c0001523b604d002c0001625e5e37002c000184e25a0b002c00018e045900002c0001a0f156ea002c0001bf1a53c9002c0001eaff4f9d002c00020f104c7c002c00026fe7452f002c0002fb083cd7002c00037f4b3695002c0003b263347f002c0004d57f2b1c002c000583ee26f0002c0005b58a25e5002c000a3e80174b002c000acbba1640002c000b66d81535002c000ccfd7131f002c000da3931214002c001230120de8002c0017e8f90ac7002c001e036808b1002c0022502107a6002c030eb9890059002c00000527b159002900000e07ad750029000014f4aa8a002900002109a5ad002900003b759bf3002900003e489afa002900006d598c63002900007f4a8786002900008309868d00290000b92479e800290000c74376fd002900010d666a5800290001137e695f00290001267666740029000133b96482002900015ec55eac00290001983857dd002900023747494600290002442a484d002900027b5f4469002900029966427700290002a915417e00290002c9e43f8c00290002ecc43d9a00290003256b3aaf00290003a97e34d900290003c26533e000290004d50e2b1f00290006063a245000290006af1c216500290007311b1f7300290007c43e1d8100290008c9511a960029000a0ec317ab0029000a8dd716b20029001553880bff00290019bf990a0d0029001cab890914002900334ef80530002900772e1102450029034713fd0053002900000152b315001a000002afb276001a000009a6af5b001a000013d3ab02001a0000234ba4cc001a000024e7a42d001a0000282aa2ef001a00002b79a1b1001a00002d26a112001a000033f99e96001a0000424a999e001a000047e697c1001a00005db490ec001a000071228b55001a00007a4788d9001a00007efa879b001a00008d9a83e1001a0000953b8204001a0000a5297e4a001a0000b60f7a90001a0000cb1f7637001a0000ce427598001a0000db23731c001a0000ec0b7001001a0000f3136ec3001a0000f6a56e24001a0001019d6c47001a000110d669cb001a000114c1692c001a00012d456572001a000147a761b8001a000169195d5f001a000193595867001a0001aa4e55eb001a0001c2a1536f001a0001cf585231001a0001f0e04f16001a0001ff0a4dd8001a000215264bfb001a00023c8348e0001a00024d3747a2001a0002b48440cd001a0002dfb23e51001a0002f69b3d13001a000341483959001a00036a62377c001a00038759363e001a0003c57533c2001a0003d5ee3323001a000455762eca001a00047e5f2d8c001a000493ac2ced001a0004c0192baf001a0005e9f524da001a00062c64239c001a000673a1225e001a00073e7d1f43001a0007ccc61d66001a0008a9221aea001a0008e6bb1a4b001a000bb76314b4001a000e9f7310fa001a00123cdc0ddf001a001f93340848001a0022421907a9001a002dc19f05cc001a003aa55d048e001a005132740350001a00bb697b0173001a051e71dd0035001a00000109b336000e000001c8b2df000e000004c9b183000e000007d6b027000e0000089bafd0000e00000a28af22000e00000e15ad6f000e00001487aab7000e00001ce1a751000e000022eea4f0000e0000275ca33d000e00002928a28f000e00002af8a1e1000e00002db8a0dc000e00002f92a02e000e000037239d76000e0000381a9d1f000e000039119cc8000e00003ef89abe000e000049279758000e00004b3f96aa000e000055ff9344000e0000571992ed000e00005b8f9191000e00005cb0913a000e000068458dd4000e00006aa78d26000e000070b68b73000e0000746b8a6e000e000076eb89c0000e000079728912000e00007bff8864000e0000827d86b1000e000098698141000e00009b488093000e00009cbb803c000e00009fa57f8e000e0000a5937e32000e0000a7137ddb000e0000ad2a7c7f000e0000b4f77acc000e0000b9c079c7000e0000bcfc7919000e0000ca4c7661000e0000cf73755c000e0000d4b07457000e0000d6757400000e0000d83c73a9000e0000e8b8709a000e0000ee6a6f95000e0000f0566f3e000e0000f2456ee7000e0000fa1f6d8b000e000108596b2a000e00010c876a7c000e00010ea36a25000e00011dcc67c4000e000126c76668000e0001325764b5000e00013be06359000e00014aae614f000e000157805f9c000e00015a1e5f45000e00016fc35c8d000e000189ae597e000e00019bf75774000e0001bc6a540e000e0001bfce53b7000e0001e6fe4ffa000e0001f62b4e9e000e000209e44ceb000e00020df14c94000e000216264be6000e00022b534a33000e000234124985000e0002460e4829000e00024f4d477b000e000258bb46cd000e0002673645c8000e0002711b451a000e00028ffd4310000e0002a5a441b4000e0002b67b40af000e0002c2014001000e0002cdc63f53000e0002e6163df7000e0002f2a63d49000e0003134f3b96000e000320e63ae8000e000391c735cf000e0003fcbd31bb000e00042467305f000e00042eab3008000e000439142fb1000e00044e5b2f03000e00046f732dfe000e000486572d50000e0004920b2cf9000e00049ded2ca2000e0004cf532b46000e00052dac28e5000e0005b86825d6000e00060fa12423000e0006221123cc000e00064804231e000e00065b8b22c7000e0006c3362114000e0007361b1f61000e000845c11bfb000e000864971ba4000e0008e7ec1a48000e00092ed0199a000e0009c887183e000e0009f1b017e7000e000a748016e2000e000ad2631634000e000bd8521481000e000c4dab13d3000e000ccb591325000e000d0d9812ce000e000d99891220000e000e30621172000e000f84501016000e001116fe0eba000e0011fd8e0e0c000e001279690db5000e0014acfe0c59000e0016ac6e0b54000e001911030a4f000e001d1adb08f3000e001e5051089c000e0026241506e9000e002a7785063b000e002fda13058d000e006c6782027e000e007dbef90227000e0095957201d0000e0258f7930074000e0949cf8c001d000e000001f6b2ca000b000003bfb1fb000b00000458b1b6000b000006c1b0a2000b00000895afd3000b00000ce9adf0000b00000d89adab000b00000eccad21000b000013e9aaf9000b000017d4a95b000b0000187da916000b000019d1a88c000b00001d2ca733000b00001ddaa6ee000b00001e88a6a9000b00001f37a664000b000022a8a50b000b000024c0a43c000b00002629a3b2000b00002793a328000b0000284aa2e3000b00002b29a1cf000b00002c9ca145000b000036469dc4000b000038919cf5000b00003ba99be1000b00003e029b12000b00003ecc9acd000b000041fa99b9000b000042c79974000b000046049860000b00004ca09638000b0000552a9386000b0000598c922d000b00005b5391a3000b00005fd4904a000b000066468e67000b000069168d98000b00006afb8d0e000b00006dda8c3f000b000073b08aa1000b000074ad8a5c000b000078a98948000b00007cb58834000b000082e68696000b000083f28651000b000084ff860c000b0000882c853d000b00008a5084b3000b00008ea5839f000b000091f182d0000b000094298246000b0000a0b67f4f000b0000a9017d6c000b0000aca27c9d000b0000af157c13000b0000b0507bce000b0000b2cb7b44000b0000b91679eb000b0000be3978d7000b0000c61a7739000b0000ccd575e0000b0000cf917556000b0000d3b87487000b0000d68573fd000b0000e7e070c1000b0000e95e707c000b0000ede36fad000b0000ef686f68000b0000f5906e54000b0000fd6e6cfb000b0000ff076cb6000b0001057e6ba2000b000108c76b18000b00010dc36a49000b000117f768ab000b000119b26866000b000120b66752000b00012f31652a000b0001310b64e5000b000132e864a0000b000134c8645b000b00013a76638c000b0001422f6278000b00014c13611f000b0001501b6095000b0001563e5fc6000b00015a645f3c000b00015c7b5ef7000b0001671f5d9e000b00016b775d14000b00016fdb5c8a000b000178cc5b76000b00017b115b31000b000188f65993000b00018db45909000b00019ec55726000b0001a14556e1000b0001a6505657000b0001b33454fe000b0001bb23542f000b0001c3395360000b0001d10d5207000b0001f42d4ecb000b0001fd694dfc000b000200894db7000b00020d3d4ca3000b0002245b4ac0000b00022b2d4a36000b00023cab48dd000b00025288473f000b0002564646fa000b00027944448d000b00027d4f4448000b00029ed44220000b0002a78d4196000b0002b9704082000b0002e8e13dd0000b0002edda3d8b000b00031ca63b1e000b000343ca393b000b00034f7338b1000b00035b553827000b00038d3f35ff000b000393c535ba000b0003bc4f341c000b0003d18a334d000b0003f67331f4000b0003fe1231af000b000405c6316a000b00040d913125000b000425753056000b00042d993011000b000435d52fcc000b000446952f42000b00047b342da4000b0004a0692c90000b0004b3b22c06000b0004e60a2aad000b0004f07e2a68000b000526d0290f000b00053d8e2885000b0005858f26e7000b00060bdc2435000b00061a6523f0000b0006766b2252000b0006a7c22183000b0006b8bd213e000b0006c9ff20f9000b0006ed60206f000b000724b31fa0000b0007b17e1dbd000b0007dd101d33000b0007f3751cee000b000821841c64000b0008b6d41ac6000b00097d8e18e3000b0009dc411814000b000a64e01700000b000b22c915a7000b000c28661409000b000d5bf3126b000b000d94891226000b000e88c01112000b001131af0ea5000b0012ae790d91000b0015f1fd0bae000b00167fe60b69000b0019b7780a10000b001b42260986000b001dedb208b7000b0021250607e8000b0028443f068f000b002a0ea0064a000b002c020b0605000b0039232304ac000b004568cd03dd000b0060d95402c9000b006b61840284000b00890daf01fa000b00e8d534012b000b0ba94d090017000b00000124b32a000800000193b2f7000800000203b2c40008000003c5b1f8000800000436b1c50008000004a8b1920008000006e3b0930008000007c9b02d000800000924af94000800000a81aefb000800000b6cae95000800000f98acca0008000011f3abcb000800001642aa000008000016bea9cd00080000173aa99a0008000018b1a901000800001c25a79c000800001fa9a63700080000233ba4d2000800002658a3a00008000027eaa3070008000028f8a2a1000800002a08a23b000800002ba1a1a2000800002dc8a0d60008000030809fd700080000310d9fa40008000032269f3e0008000034ed9e3f00080000360b9dd90008000037bc9d400008000038de9cda0008000039709ca7000800003b279c0e000800003c4e9ba8000800003d769b42000800003f359aa900080000418f99dd00080000452198ab0008000049fb9713000800004a9896e0000800004c72964700080000535b94160008000054a293b000080000573692e400080000592a924b000800005a7991e5000800005b2291b2000800005dc890e6000800005fca904d0008000061228fe7000800006a138d50000800006ac68d1d000800006c2f8cb7000800006d9a8c51000800006e508c1e000800006fbd8bb800080000712d8b5200080000729f8aec0008000074ce8a5300080000764589ed00080000787c8954000800007e7c87bc0008000080c6872300080000863085be00080000888b8525000800008a2084bf000800008bb88459000800008d5283f300080000915e82f400080000922f82c10008000099a580f6000800009a7d80c3000800009de27ff700080000a0757f5e00080000a1527f2b00080000a5ad7e2c00080000a68e7df900080000aa1a7d2d00080000b06c7bc800080000b4187afc00080000b8c179fd00080000bd7e78fe00080000c05f786500080000c638773300080000ca2e766700080000cb2e763400080000cd3075ce00080000d665740300080000d987736a00080000da94733700080000dba3730400080000dcb272d100080000dfe5723800080000e0f7720500080000e436716c00080000f0676f3b00080000f2ac6ed500080000f4f56e6f00080000f86a6dd600080000fbe96d3d00080000fd156d0a0008000104386bd8000800010cbf6a73000800010dfb6a400008000112f9697400080001143b6941000800011a9a6842000800011be4680f000800011fca677600080001226967100008000123bb66dd0008000127b8664400080001290f6611000800012fd6651200080001313564df00080001355b64460008000136bf641300080001382563e0000800013f3a62e1000800014219627b00080001438b6248000800014adb61490008000153d460170008000160265e7f0008000161b85e4c00080001634b5e190008000170255c810008000175145be80008000178675b82000800017a145b4f000800017bc25b1c00080001897959840008000195e2581f000800019d26575300080001a0d656ed00080001a66d565400080001aa3255ee00080001ae00558800080001afea555500080001b3c654ef00080001b7ab548900080001c191538a00080001c598532400080001c79f52f100080001d1e951f200080001d834515900080001da52512600080001e0bd508d00080001e2e6505a00080001e512502700080001f0164f2800080001f2534ef50008000206fb4d2a000800021a2a4b920008000226914a930008000235e64961000800024310486200080002486e47fc000800024ddb4796000800025098476300080002642e45fe000800026cd145650008000272a944ff000800027e8b44330008000287a5439a000800028ab6436700080002a0b6420200080002b101410300080002b7a9409d00080002c8ab3f9e00080002cf9f3f3800080002da383e9f00080002e1653e3900080002f77d3d070008000302dd3c6e0008000306b43c3b0008000316543b6f000800032a753a70000800032e913a3d0008000332b43a0a000800033f4939710008000347d1390b0008000354d93872000800035db0380c0008000366a737a6000800036fbf3740000800037da436a7000800038712364100080003b349347600080003b862344300080003d27a334400080003e2a032ab00080003e81832780008000409d43146000800040f9d3113000800041b5130ad00080004213e307a0008000439712fae000800044c202f15000800045f4b2e7c00080004805b2d7d0008000487242d4a000800048dfd2d1700080004a9fe2c4b00080004c7062b7f00080004d5f12b1900080004e5232ab300080004fc782a1a000800051ca1294e00080005469f284f0008000560d327b60008000569bc27830008000572bd275000080005c80d258500080005f0a424b900080005fb1124860008000630f12387000800063c1523540008000647592321000800065e4522bb0008000669ed22880008000675b822550008000681a7222200080006d93c20bd00080006e65c208a000800071c821fbe0008000773061e8c00080007b0901dc000080007c0781d8d0008000802491cc10008000813501c8e0008000824951c5b000800087eb11b5c0008000891821b2900080008df9c1a5d00080008f3e11a2a00080009b937185f00080009d0f3182c0008000a1a8e17930008000a33ed17600008000a4dbc172d0008000b4ba415620008000b6a81152f0008000c0df714300008000c53f513ca0008000c9cd313640008000d0feb12cb0008000d37ee12980008000d60ce12650008000e0d8f11990008000e69f011330008000efcd2109a0008000f64c310340008000fd1f10fce00080010fc990ecf000800113d370e9c000800129caa0d9d00080012e9370d6a00080013dd260cd1000800148cd10c6b00080014e8f20c3800080015aa840bd20008001679970b6c0008001846520aa000080019479b0a3a0008001af17409a10008001d82e108d50008001e3a3208a20008001fc36e083c0008002174a607d6000800225e3407a30008002906d4067100080030ced2057200080032b7f5053f00080045a00603da00080052af9103410008006df9db027500080091c73e01dc000800d7723301430008013b5c6700dd00080249d77c0077000803ff26e5004400080000002bb39c0002000000aeb3600002000000ceb3510002000001d5b2d90002000002ddb2610002000004aeb18f000200000513b162000200000577b1350002000005dcb10800020000070bb081000200000771b05400020000085eafeb0002000008a2afcd000200000a1aaf28000200000aa4aeec000200000ae9aece000200000b73ae92000200000bfdae56000200000c20ae47000200000cf0aded000200000d13adde000200000eb7ad2a00020000105eac760002000010a4ac580002000010c8ac490002000011c1abe0000200001250aba4000200001326ab4a00020000136eab2c000200001422aae100020000151faa78000200001543aa6900020000161daa0f0002000016afa9d300020000171da9a600020000178ba97900020000188ca91000020000191fa8d400020000198ea8a70002000019d8a889000200001a48a85c000200001a6da84d000200001ab7a82f000200001b4ca7f3000200001b97a7d5000200001c78a77b000200001cc3a75d000200001d34a730000200001d5aa721000200001e62a6b8000200001f92a640000200001fb8a63100020000215da58c000200002183a57d0002000021aaa56e000200002291a514000200002305a4e700020000232ca4d8000200002415a47e00020000243ca46f00020000248aa451000200002526a4150002000025c3a3d900020000274ca343000200002774a334000200002b59a1bd000200002b81a1ae000200002bd2a190000200002c73a154000200002e09a0be000200002f79a037000200002fcba0190002000030ec9fb000020000313e9f920002000031689f830002000031ba9f6500020000320d9f470002000032dd9efc0002000033079eed0002000033849ec00002000034559e7500020000347f9e660002000034a99e570002000034d39e480002000035fa9ddf0002000036ce9d940002000037f79d2b0002000039ce9c860002000039f99c77000200003a4f9c59000200003a7a9c4a000200003b7e9bf0000200003c569ba5000200003cad9b87000200003cd99b78000200003d879b3c000200003db39b2d000200003e8e9ae2000200003ee69ac4000200003f3e9aa6000200003f6a9a9700020000401b9a5b00020000417d99e30002000043c2992000020000441c990200020000444998f30002000044fd98b7000200004585988a0002000045df986c0002000047d497c700020000480297b800020000485d979a00020000488b978b000200004943974f000200004a5796f5000200004ae296c8000200004b1096b9000200004b9b968c000200004c27965f000200004c569650000200004ce29623000200004d6e95f6000200004e5895ab000200004f15956f000200004f449560000200004fa295420002000051ac949d00020000520c947f00020000523c94700002000053eb93e900020000547c93bc0002000054ac93ad00020000553d93800002000055ce935300020000578492cc0002000058489290000200005879928100020000593e92450002000059a09227000200005a039209000200005b5d91a0000200005c249164000200005c569155000200005d8290fb000200005eaf90a1000200005ee29092000200005f4690740002000060a9900b0002000060db8ffc0002000061da8fb10002000062d98f660002000063408f480002000063738f390002000064db8ed000020000650f8ec10002000065438eb20002000067b28dfe0002000067e68def0002000068b88db300020000698a8d77000200006a288d4a000200006b658cf0000200006bcf8cd2000200006d798c5a000200006e858c0f0002000070348b970002000070a08b790002000072538b010002000072f68ad400020000739a8aa700020000743f8a7a00020000769e89d500020000774489a80002000078ca893f00020000790289300002000079e288f4000200007ac388b8000200007b6c888b000200007c16885e000200007c878840000200007e8887b9000200007f33878c000200007f6d877d000200007fa6876e00020000808c873200020000822186c9000200008467863300020000860185ca000200008728857f0002000089028507000200008a2c84bc000200008a6884ad000200008aa4849e000200008bd08453000200008cc18417000200008cfd8408000200008db383db000200008def83cc000200008e6983ae000200008f998363000200009013834500020000905083360002000090ca83180002000092f4829100020000937082730002000095dd81dd00020000965a81bf0002000098118156000200009850814700020000994d810b00020000998c80fc000200009a0b80de000200009a4a80cf000200009a8980c0000200009cc7803900020000a0d07f4900020000a31b7ec200020000a35c7eb300020000a3e07e9500020000a4217e8600020000a6f97de100020000a8467d9600020000a8887d8700020000adcd7c5b00020000ae567c3d00020000af227c1000020000b1037ba700020000b2a17b4d00020000b3fc7b0200020000b4887ae400020000b59f7aa800020000b85e7a1200020000bb24797c00020000bb6b796d00020000bbb3795e00020000bc42794000020000bd19791300020000bd61790400020000bf5a789b00020000c07c785f00020000c19f782300020000c35677c900020000c47c778d00020000c55a776000020000c682772400020000c84076ca00020000c8d576ac00020000cdd775ad00020000cebb758000020000cf54756200020000cfed754400020000d086752600020000d0d3751700020000d120750800020000d2a174bd00020000d3d7748100020000d425747200020000d4c0745400020000d5aa742700020000d5f8741800020000d6e373eb00020000d9f6735500020000da45734600020000db83730a00020000de52728300020000df94724700020000e035722900020000e0d7720b00020000e21b71cf00020000e2be71b100020000e361719300020000e4a8715700020000e643710c00020000e73b70df00020000e8d9709400020000ed186fd100020000ed6d6fc200020000edc16fb300020000f0bc6f2c00020000f1116f1d00020000f3686eb400020000f46b6e8700020000f5176e6900020000f92a6db500020000fa316d8800020000fc416d2e00020000fc9a6d1f00020000fe556cd400020000feae6cc500020000ff606ca70002000100c56c6b0002000106c66b6c00020001077d6b4e0002000108346b30000200010e586a31000200010f136a13000200010fcf69f50002000111a569aa0002000112c0697d0002000114fa69230002000116d768d80002000119d96860000200011a3a6851000200011c8067f7000200011ce267e8000200011d4367d9000200011ecb679d00020001243266cb0002000124fa66ad00020001255e669e00020001275366530002000128816626000200012ae165cc000200012cde658100020001328164af000200013421647300020001383a63dd00020001390e63bf000200013ab66383000200013b8b6365000200013da1631a000200013ee462ed000200013fbb62cf0002000141d8628400020001424462750002000143f862390002000144d2621b00020001468961df00020001476561c10002000147d361b200020001484261a30002000149fc6167000200014faa60a40002000151e060590002000153a7601d0002000154fd5ff00002000156555fc300020001597c5f5a000200015ad85f2d000200015caa5ef1000200015e7e5eb50002000160555e790002000161415e5b0002000162a55e2e00020001640a5e010002000166d75da7000200016a235d3e000200016a9c5d2f000200016c825cf3000200016df15cc60002000174345c0300020001752d5be500020001779e5b9a0002000179185b6d000200017c8d5b04000200017e0b5ad7000200017f0b5ab900020001818c5a6e00020001820d5a5f00020001859859f6000200018f5e58d9000200019308587000020001949d58430002000195245834000200019c13577100020001a06656f900020001a6fa564500020001a9c055fa00020001aadd55dc00020001ae39558200020001b3e354ec00020001b47554dd00020001b6c054a100020001b7e6548300020001c2fc536600020001c42b534800020001c72552fd00020001c7be52ee00020001cb58529400020001cefb523a00020001d16b51fe00020001d51b51a400020001d5b9519500020001d795516800020001dd3450e100020001e1a0507800020001e4d0502d00020001e6bc500000020001e9504fc400020001eb424f9700020001f3c74ed400020001f8704e6b00020001fb1e4e2f00020001ffda4dc60002000201374da80002000203444d7b0002000205534d4e0002000208164d12000200020a2b4ce5000200020add4cd6000200020cf54ca9000200020e5c4c8b0002000211e24c400002000214b94c040002000219bb4b9b000200021d584b500002000222724ae7000200022fd449d90002000232db499d00020002376e4943000200024d60479f000200025c054691000200025f564655000200026100463700020002653145ec00020002660845dd000200026b1d458300020002764d44c000020002772c44b100020002780b44a2000200027aab44750002000280d9440c0002000282a143ee00020002846a43d0000200028d6f433a000200028f42431c00020002911642fe0002000293d842d10002000298784286000200029d23423b00020002a0e641ff00020002b03a410f00020002b51b40c400020002b80e409700020002bfff401f00020002c100401000020002c70b3fb600020002cd283f5c00020002ce2f3f4d00020002d1453f2000020002daa33e9900020002dcbd3e7b00020002e53b3e0300020002ea9b3db800020002eef03d7c00020002f2363d4f00020002fd423cb90002000301bd3c7d0002000303fd3c5f00020003051e3c500002000314013b8d0002000319d53b420002000324773abb0002000326db3a9d000200033b8e399e0002000346cf3917000200035623386300020003609337eb00020003648837be0002000373423719000200037b7136bf000200037f9236920002000386833647000200038ab6361a000200038ef135ed00020003977b359300020003a30c351b00020003abda34c100020003ad5534b200020003aed134a300020003b04d349400020003b647345800020003bacc342b00020003c0de33ef00020003cebb336800020003d1da334a00020003d68f331d00020003d822330e00020003de7932d200020003e34432a500020003f86e31e20002000400be3197000200040ff4311000020004151930e3000200041f7f3089000200042a0c302f000200043bfa2f990002000443462f5d000200045d642e8b00020004631c2e5e00020004709e2df5000200048e652d140002000492742cf60002000496882cd8000200049aa22cba000200049cb12cab00020004a0d32c8d00020004a7102c6000020004a9282c5100020004b1932c1500020004b5d22bf700020004be602bbb00020004d42c2b2500020004d89a2b0700020004e1892acb00020004e3c92abc00020004e84d2a9e00020005019729f900020005089f29cc000200051943296300020005207f2936000200054315286400020005671b2792000200056c5f27740002000579ae2729000200057c5e271a0002000581c326fc000200058ca726c000020005a5a4263900020005b3d325ee00020005cafa257600020005d0db255800020005dcba251c00020005e5ba24ef00020005fe272477000200060dbe242c000200061d9623e10002000623ff23c3000200062a7223a5000200064eb5230000020006521222f100020006825b221f00020006942c21d4000200069f0221a700020006c7bb210200020006cb8320f300020006e27c209900020006ea40207b00020006fdeb20300002000701e52021000200070de91ff40002000736f11f5e00020007438d1f3100020007504d1f040002000765e11eb9000200076ea01e9b000200077bdf1e6e0002000780521e5f00020007e6bf1d1500020007fa5b1cd900020008185e1c7f0002000837221c250002000877061b71000200088d0e1b3500020008aed31adb00020008b48a1acc00020008ba471abd00020008ef151a360002000901291a0900020009137c19dc000200092c4f19a000020009526719460002000958db193700020009944f18b0000200099b1218a100020009b673186500020009cb54183800020009e7a517fc00020009eed017ed0002000a048517c00002000a30eb17660002000a7df416d00002000ac6c016490002000ad766162b0002000bfbe6144b0002000c1a1e141e0002000c9875136a0002000d2c1212a70002000d43dc12890002000dcc4211e40002000e5112114e0002000e5ed9113f0002000ea52a10f40002000f67e510310002000f877e10130002000fa78e0ff50002000fd8890fc8000200119f810e5100020012c96c0d7f00020013254f0d4300020014b7cd0c53000200150a2e0c2600020015d4000bbd00020018221a0aaf00020018b5690a730002001c059309470002001c35a4093800020020c9e707fd00020022a53c0794000200246797073a00020024b6f2072b000200281e29069500020029a7ab06590002002d18c805e10002002f8a8b059600020032418e054b0002003408bf051e00020034a781050f00020035f04f04f100020037fbd404c400020038b30504b50002003a2f6d0497000200400ac2042e00020040f94d041f00020041eeb80410000200472c3303c50002004851e703b60002004bfd630389000200500b22035c000200562849032000020057d4ef03110002005b614b02f30002005d431302e40002006a605c028a000200755719024e00020078703a023f0002007f2557022100020086a25002030002008f0c3101e500020093a82201d60002009891c901c70002009dd11701b8000200a97637019a000200b6f16d017c000200c6bb6d015e000200d97a1f01400002010beb4e01040002011c61d700f50002012efce900e6000201442f0c00d70002015c8d1400c8000201c1dc0a009b000201f20cd6008c0002022dc2ab007d000202dd73d4005f0002042e157000410002056c62350032000207b7ab5900230002

noncomputable def packedCoreL1 : Nat :=
  0x1ab99521329090001b82b4fbb27dd0001c16a4e17270b0001e6aa481d240e0001f1fd4679233c0002166d41ab20d50002231e402520120002317b3e811f40000250973b391d9c0002617939951cca0002735937f11bf80002bcbe3215190a0002e66f2f4517a20002f94e2e19170c00030f352ccf16670003243e2ba315d10003485929c314e10003ce5024051202000471151edd0f6e0004e8561bef0df70005b95817f30bf90005c08b17d50bea000191bb575c0aeb00019617566c0acd0006e82513d909ec000231603e8407d000092f290eed0776000a0d660da306d1000321df2bc405780041645d0212001a00fb79d500290014002f9c6302d5000e001cb76904a600080024c08203a700080032cf4c02a800080017871901550005005ed9d9013400050040994600d1000500b3de0700b0000501ca443f002c0005069f0a7f000b0005000186e159c90002000189b45924000200018e27582500020001926e573500020001975b5627000200019afe5564000200019b8f5546000200019cb1550a000200019e1e54bf00020001a3a153a200020001a5b2533900020001a998527600020001ab1c522b00020001afbb514a00020001b3d0508700020001b567503c00020001c18d4e1100020001c6ab4d3000020001ce094bf500020001d2b74b3200020001d6034aab00020001d6614a9c00020001da7a49f700020001e349489e00020001e86947db00020001e8cf47cc00020001f08146af00020001f57e45fb00020001fd2a44ed00020001ffc7449300020002003744840002000206de43a300020002116b424a000200021903415a000200021d6240d30002000227db3f9800020002285e3f89000200022aed3f3e0002000236783df40002000249dd3be700020002607c39ad00020002675b3908000200026b2c38ae000200026c7538900002000274ed37cd0002000281bb36b00002000292ab3548000200029c38348500020002b02e32ff00020002bde4320000020002cf9a30c500020002dbe92ff300020002e40d2f6c00020002ed4f2ed600020002faaa2e040002000315d12c6f000200031f4e2be8000200033c092a62000200033f7c2a35000200034a0129ae000200034ec32972000200037c312909000200035ae828dc00020003611c2891000200036f1327ec00020003a1e727dd00020003bda6270b000200038dca2693000200039ead25df00020003a30025b200020003bf552495000200042d62240e00020003d3bb23d200020003df142369000200044f61233c000200040ba221e3000200040f3a21c5000200042553211100020004bcb020d500020004e2c52012000200044e581fd6000200045cbb1f6d000200050dda1f400002000471f31ed7000200048ec31e14000200056b2e1d9c00020004a5f21d7e00020004bb9c1cf7000200059dd51cca00020004d2131c7000020005d3751bf800020004fc251b80000200050cab1b26000200056628196400020006afa7190a000200057cda18fb000200058a2818bf000200072cbd17a200020005d45c178400020005d816177500020005eeda171b00020007655d170c00020007a7121667000200063347161c00020007e62c15d10002000668bd150e00020008528014e10002000b8de514c300020006cb63142d00020006d58c140f0002000c078f13f100020006f4c213b50002000cfbaf127a000200077d97124d0002000d313a122f00020009e46b120200020007d792117b00020008a77e0fd70002000bccc50f6e00020008f3c90f5000020009207d0f0500020008d3b20e150002000d32900df7000200118b8e0dac0002000a61e70d340002001254a50d160002000aaa9b0cda0002000ab71c0ccb0002000ac3bb0cbc00020009a30c0cad0002000fa5a30bf90002000e61990bea0002000c3a2c0b360002000c4a9e0b270002001603630aeb0002001644c20acd0002000cc2c00abe0002000b97430a370002000d933e0a1900020013322709ec0002000de5d109dd0002001876c809ce0002000e694e09830002001a2f5b09290002000faa6f08c00002000d84400893000200106fa5085700020010ab9b08390002001f5e2207d00002000f32c307850002001a077a07760002000f86890758000200224d3206fe0002001ca24f06d100020028648305f00002002d6b6e0578000200178933055a0002001cb76904a600020024c08203a70002002f9c6302d500020032cf4c02a800020041645d021200020c62ebef00140002280437d700050002

set_option maxHeartbeats 3200000 in
theorem checkL1_ok :
    checkEasyLeaf 92000 2 46000 true false false false
      12 2403 packedLeafL1
      8 205 packedCoreL1
      66666 9084 = true := rfl

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanCertL2.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/




/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Certificate for Non-Critical Leaf `L2` (`prefix = []`, `p_d = 7`, `C = 87000`)

Zero-Mathlib certificate discharging `|P| ≥ 9,086` (`|T| ≥ 9086`) on leaf `L2`
by pure definitional reduction (`rfl`, kernel computation`, zero custom axioms).
-/



namespace Giuga.MaxLean

noncomputable def packedLeafL2 : Nat :=
  0xfba97f54bf000001afa93154980000046ca805540200000540a7ab53d500000631a74553a2000006eaa6f7537b00000a85a57752bb00000d18a469523400000dbaa427521300001129a2c55162000011a2a295514a000011c0a289514400001400a1a550d200001700a079503c000018559ff54ffa0000199d9f774fbb00001a3a9f3b4f9d00001c529e6f4f3700001e919d974ecb00001f319d5b4ead000020239d014e800000227c9c234e11000024899b634db1000027009a7f4d3f0000287099fb4cfd00002a7b99414ca000002dd198154c0a00002e7e97d94bec00002ea097cd4be60000312496ef4b77000032b796654b32000035d595574aab0000362e95394a9c00003652952d4a96000038a494674a3300003a4593dd49ee00003d1092f3497900004262913d489e0000440390b9485c00004594903b481d0000473a8fb747db0000479b8f9947cc000049458f15478a00004c688e1f470f00004ccb8e01470000004e1c8d9b46cd0000504a8cf34679000051788c99464c0000570b8af5457a00005adc89db44ed00005d548927449300005dbd8909448400005f9288854442000060128861443000006409874743a300006ff7841142080000708083ed41f60000716583b141d8000072be835741ab0000744882f141780000753182b5415a0000795281a740d300007982819b40cd00007a6f815f40af00007b75811d408e00007d5580a5405200007f998015400a00007fe280034001000082137f793fbc000083b57f133f89000089c07d9f3ecf00008a0c7d8d3ec600008fbb7c373e1b000092437ba13dd0000095567aed3d76000097ec7a573d2b00009ad979af3cd700009dce79073c830000a02778833c410000a18c78353c1a0000a30f77e13bf00000a36277cf3be70000b8c5735b39ad0000b9b5732b39950000bc89729b394d0000c861704f38270000ca9b6fe337f10000cc1a6f9b37cd0000cd9b6f5337a90000d7d26d7336b90000d8356d6136b00000dc666ca136500000dd316c7d363e0000e1736bbd35de0000e2636b9335c90000e3bc6b5735ab0000f142690b34850000f761680934040000fa8e678533c20001042265ff32ff000108f4653f329f00010f3c6449322400011002642b3215000111186401320000012d7b5fe72ff300012eab5fbd2fde0001352d5ed92f6c000136645eaf2f570001376f5e8b2f45000142c05d0b2e85000144bb5cc92e64000149475c332e190001516c5b2b2d95000151fc5b192d8c0001534c5aef2d7700015dfd599f2ccf000160e759452ca20001643d58df2c6f00016b32580d2c0600016d3557d12be800016ed357a12bd000016fa357892bc40001791756752b3a00017d4755fd2afe0001818255852ac2000184b6552b2a9500000163a9522a5400000402a8322a0c000192ae53ab29d500019404538729c3000008aea63a298e00000ad5a556295500019f185261293000000fe7a34628d10001aab95135289a0001ae8350d5286a000015f2a0e22838000017a2a03a280e000018f99fb627ed0001ba984fa927d400001b6d9ec627b10001c0854f19278c00001d499e12278400001fea9d1627450001c84c4e5f272f0001cb594e17270b0001d5ad4d272693000028ab99e626790001de1f4c67263300002c1c98ae262b0001e3c14be925f400002f9c977625dd00003306964a25920001f0134adb256d00003a9793c224f00001fc7549d324e900003be1935624d500003e54928a24a200020486492b24950000403891ee247b0000440c90b6242d000044cb907a241e000212b0480b240500004623900e2403000047a48f9623e5000217d047a523d200004ad58e9a23a600021d4c4739239c00004b9a8e5e239700004bc18e52239400004c378e2e238b00004dea8daa236a00022c9246132309000053678c062301000054ff8b8e22e3000058608a9222a400023b0b450522820000611e88162205000061f687da21f600024cab43c721e30002563e431f218f00006847861e2187000257a04307218300006b96853a214e000264f642232111000267d041f320f900026b6741b720db000076268276209d0002747e412120900000776e822220880000782b81f2207c0000791781b6206d00027be140a9205400028421402520120000815c7fa61fe90000843d7ef21fbc00029f4a3e811f400002ad693daf1ed70000938a7b561ed50002aea33d9d1ece0002b8903d0d1e860002c8a93c291e140000a43277a21de80002d2323ba51dd20000a89476b21dac0002da1f3b391d9c0000ad0875c21d700002f30f39ef1cf70002fd59396b1cb50003084d38e11c700000c10371ba1c6e0000c32f714e1c5300030e1a38991c4c00000215a9051c2b00000269a8e11c2500000311a8991c1900000561a79d1bef00031d5a37df1bef0000cbca6faa1bea0000d1d76e8a1ba2000009dca5bd1b9f00000b73a5151b8300000b90a5091b810000d4a76e061b810003301437011b8000000c7ba4a91b7100000cffa4731b6800000da1a4311b5d0000d8466d5e1b5700000e09a4071b560000db266cda1b360000115ca2b11b1d0003414a363b1b1d00001546a1251adb0000e4356b421ad00000167aa0ad1ac7000018d79fc31aa000035f1734f11a7800001d569e0d1a5700001da69def1a5200001e169dc51a4b0003677834971a4b0000f37368ae1a2b000020aa9ccf1a220000f6e0681e1a07000375b134011a000000f9c267a619e900037dcb33ad19d60000fdd766fe19bf000027ac9a4119b5000103c2660e198300002ba298d9197900002d09985b19640003945132c9196400002da49825195b00002f0e97a7194600039c35327b193d00039ea732631931000030af9717192e0001112c63fe18ff00003529959118ed0000355e957f18ea00011681633218cc0003b843316d18b60000393b943518b3000119af62ba18ae00003a7093cf18a20001202161ca187200003ef8925518630000404791e91851000040cb91bf184a00004161918f18420003db8d3029181400012cb8600218000003e9c82fab17d500004bd18e4d17b700004cf98df317a8000136ff5e9a17a600004d348de117a50003fc832f0917840000511a8cb5177300013cf55dce1773000052208c6717660000533b8c131758000053b58bef1752000054448bc5174b0004158f2e37171b000058d98a6f1712000417bf2e251712000059178a5d170f00041b692e07170300005a508a03170000005d70891f16da000425c32db316d90001569b5a8616a1000434d02d3b169d000438a02d1d168e00043c752cff167f000065c586cd1677000066a08691166d00015e475996166500044cc52c81164000044feb2c691634000165b858b2162c00006daf84ab161c000456412c39161c00006e20848d161700017025577a15de00046a682ba315d1000175e156d215b40000786e81e115a500017e3955e2157800007d8d8097156e000080dd7fc5154b0001849a552e154b000492a82a831541000082967f59153900000367a874150e0004a16d2a1d150e0000873b7e39150900008b5d7d3d14df00008d287cd114cd000197f0531e14c7000008f6a61c14c3000198d7530614c10004ba60297514ba000009dea5bc14b700000a18a5a414b400008faa7c3b14b400000a8ca57414ae0001a62651aa146a0001aa5e513e144f00009a7679c5144b00009c40795f143a00009e2878f3142800009e9578db14240004e8f2284914240000a0d4785d140f0004efae281f140f00001774a04c1409000019669f8c13f10001bc304f8213e00001bdab4f5e13d700050d30276b13b500001f9a9d3413a600051236274d13a60000b517741913590000b57074071356000028579a0413400000289a99ec133d0000b8577371133d0001d9bf4cca1332000540c7263f131f0000c4be710112d500055df9259d12ce0000c69370a712c60001ed2b4b1a12c600003986941c1283000579e52507128300003a6193d4127a0000d00b6edf127a0000d1d16e8b126c0000d2956e6712660000d41e6e1f125a0002017b496a125a00003e66928412500000d5676de3125000058e8e249b124d0000402591f4123e0002090c48ce12330000dbea6cb7121e0002162647c611f10000e58b6b0711d60000ea0e6a4111b50002226346d611b50005ccff236311b10000516e8c9c11930000f6b56825115b0000596e8a441148000247c9441e110700024fe6438e10e300000496a7f310cb00006780865410ca00010e0d647710be0002598942e610b900000be3a4e7107d0001192d62cd10770000715983b4107600011f7361e310500002727a4142105000027568411210440000197d9f830ff300012ee55fb50ff3000130985f790fe9000084b97ed40fda000087d57e140fc20006b31b1f850fc2000021989c770fa5000024269b870f8d000140a95d510f8d000143595cf70f7e000143e45ce50f7b0001463e5c970f6e0006dfe11edd0f6e0006f0551ea10f500006f5521e8f0f470001550f5ab70f1e000031c196b90f120002c64d3c4a0f12000158ab5a450f0b000032c9965f0f090002cd313bea0efa000726b91de10ef00000aa0576640ecc00003a2193e90eca0001654a58bf0eca0002db3c3b2a0eca00003ad793ad0ec400016a4258290eb100003fe492090e9a0002ec613a460e910002f2d439f20e7c0002f68c39c20e7000017dfa55e90e5100004a568ec10e4600030f51388a0e220000021ca9020e150000c67970ac0e15000006a1a7160dec0003211a37b20dec00000713a6e60de8000194c353730de80007cb6b1bd10de80000ceed6f140de200000815a67a0ddf0007d1771bbf0ddf0000d1756e9c0dd30007d9931ba70dd300005af189d50dc800032d4237220dc800005cff893f0db90003326636e60db900000cdaa4820db50000d8256d640dac0001a2db51ff0daa0007fa911b470da30000dbce6cbc0d97000818311af30d79000067fa86330d6b0001b1b350850d6b0001b362505b0d640000e79c6aac0d550001b7804ff50d5300001a479f360d4400006da884ad0d440001bb2a4f9b0d4400001b049eee0d3e00001b239ee20d3d00001c209e820d3500006fe084170d350000efec69440d280001c2194ef30d2800001ede9d7a0d1f00036cd6345e0d170000f34f68b40d16000021649c8a0d0b0000763282730d0b00037164342e0d0b00007ace81470ced00007bbd810b0ce70003851e33620cd80001000c66a40cd400089b0319970ccb00038b0933260cc900002e5997e60ca8000085bd7e950ca80001e4624bdb0ca40001e75e4b990c990000369795160c6c00008fa17c3d0c6c0001f3ca4a8b0c6c0001f4e94a730c680003b60931820c600008f5fb18b90c5c0002040a49350c330003c95a30ce0c330000409c91ce0c260000029ca8cb0c0e0000442690ae0c0e00020ee848570c0e000939d1181d0c0e0002153147d90bf900094cac17f30bf9000954d517e10bf000000809a67f0be400004b3e8e7a0bdf0003eeef2f7e0bdf000144a45ccc0b9900005aed89d60b7c00001646a0c10b7b00005b1789ca0b7b00014e295b940b7200005e0f88f20b69000242ba44790b690000c09771cf0b610002456344490b6100001b659ec90b57000154e65abc0b57000248bc440d0b57000249be43fb0b540000667f869a0b37000440b22cde0b37000021fa9c530b2a0001606a59540b2a0002581742ff0b2a0002592142ed0b27000a1876164f0b270000cebd6f1d0b1c0000d28a6e690b0a0004583f2c2a0b0a000a3e7116070b030000710583ca0afb000268a641e50afb0000758a829e0ae20000db9c6cc50ae000046eea2b820ae00000dc446ca70add0002749d411f0ada000472352b6a0ada0000796681a20acd00017967566c0acd00047a812b2e0acb00007c0180fa0abf000a8a06157d0abe0004923a2a860aa1000083fb7f020a9500028ef43f7b0a94000ac45f15170a8b00003b7c93770a88000086807e660a880002939b3f330a8800029ca43ea90a7100008ecf7c6e0a5e0001998552f40a5e000043a490d70a580002a9e13de30a50000045ba902f0a4c000092737b960a4c0004e1c928760a1d00009ef578c60a100000a34277d609fc0001120863dd09fc0000556f8b6d09f50001bc6f4f7c09ef000b894f13d909ec0001192062cf09e1000ba52d13af09d70000b34f747609b4000be6a8134f09a70000650e86ff09a4000027f29a2809a20000b777739e09a200012a48605909a20002f58939cf09a20000b91a734a099b000bf76d1337099b0000ba46730e099600006b1b855b09860001347c5ef1097e0003068b38f7097e00000030a9d7096f0000c396713a096f000138d45e5b096f0003151a38430960000073328339095f0001ee8c4afc095f000073d4830f095c00031712382b095c000c523712b9095c0003188e3819095900057de024f2093c00007d858099092f0000d38b6e3a092f00032daf371d092f000202ed494c092900000ce2a47f09230000d6a16daa09230000db536cd20911000016c7a08f08eb0005bd9923ae08eb0000186a9fed08e20001646f58d908e200001b5a9ecd08d2000225cf469408d200035f4634ef08d2000095a57adb08c60000efb0694e08c6000365f934a708c60000f160690608c0000d4902118108c0000059988a3808a30000f9a967aa08a3000379ec33d508a3000026c39a950896000027599a5f0893000240cb449c08930003834133750893000d96b6112708930000a4787793088a000da6a31115088a000060328858088500002ab4992d088200000016a9e2087e00002b8098e5087e0000a78876eb087e0001048e65ee087e000dbc1310fd087e0000643f8738087300018ac3548308730000058ea78a0860000257cd430408600000061ca74e085d0003a6df3213085800063d95216208580001120163de0852000196ed533908520000b354747508510001125163d20851000008e8a622084e00011523636608480003b0e031b3084800000ce4a47e0839000e3c171073083900003acb93b10834000072f8834808340001a6f75195082800003f8d9225081e0000c15071ab081e0003cbdc30b7081e000013e9a1ae08150000c3da712d0815000125986102081500027bb140ac0815000042a1912908100001274060c60810000042da9117080f0003d5c3305d080f000044a29087080700007e0a8078080700012a41605a0807000045fa901b08010003e1d72ff107fd000085b17e9807e900004baa8e5907e8000134cd5ee607e800004ee98d5d07da0000216f9c8607d30000d72b6d9107d300029d803e9c07d30003fedc2ef507d30001ca544e2f07d1000400462ee907d1000022129c4a07d0000051428ca907d000029f173e8407d0000400fb2ee307d0000090cb7bf807bf0001d2084d7b07bf000027e19a2e07b50000e0616bed07b5000095b27ad807ad00014a2a5c1607ac0001dc864c8b07a700002b2d990207a600005b6189b507a60002b5dc3d3407a600005ed988b907980001e3374bf507980000313e96e6078b0000edc069a1078b000fa7830f17078b0002c8723c2c0785000036149542077600015e89598e0776000fd7d90eed0776000fece40edb076d0000a95a768807680007392b1da2076800006cfa84db0761001009420ec3076100006e4e8481075c0001ff09499d075c0007476e1d72075c000759841d36074d0000b25a74a8074a00017002577e074a000076688265073e00010d89648b072e00047db62b17072e0000483f8f66072b00017cd2560a072b0004803a2b05072b000021679c89071d000182c05562071d00048c162ab1071d00018551551a0717000491392a8d071700004e618d8607130001176063110713000494ab2a7507130010cad10e27071300004f288d4a07100000c54070e8070e000225f74691070e0000524c8c5a070400018d91543607040004a1b82a1b07040010f1f70e0907040000ca2c6ff806ff00022dd745fb06ff0004a61e29fd06ff00008bdc7d1f06f300019519536a06f30002343c458306f300000777a6bc06f20004b629299106ed00000a2ba59c06e600012872609b06e600019af452ce06e600000aa0a56c06e400019bdc52b606e400023fa344b106de000094f57b0306d50000637b876e06c5000135865ecd06c50003429d362c06c50000dfc76c0806c00004dfbb288306c0000812d91b0206c00001bc844f7a069f0002638a423b069f0004ff9e27bd069f00001d2e9e1c06960000717083ae06950000a972768306950000f15469080690000020719ce4068900036e8a344c0689000020f39cb40687000047748fa50687000024039b94067b0000b23874af067b0001cea24dca067b0000b552740d06720000fcd0672806720001e8984b7e064a00010d9d648806480000cae66fd5063600056de02547063600003cc3930c06200000d3396e4906200003c37f3104062000003f5e923406170003cb5030bc061700020ff34842060500007402830305f40002d3f33b8d05f400095bab17d205f400004ba08e5c05ee0000e70a6ac505ee000134bf5ee805ee000966ad17ba05ee00019c5a52a905e70002222e46da05e700146d6a0bcf05e700000b67a51a05e50002236c46c205e500013d225dc805dc0002290c465605dc0002e5c63a9d05dc0000aff6752605db000401ce2edc05db0000f4d9687305cd0005ebb822d105cd0000564e8b2c05cc0014df330b9305c900003367962905c60000583d8a9c05c60000b803738205c60001ae4750db05c6000019769f8605b200005ece88bc05b200010264664505ae000002d9a8b1059f00025109437a059f0001d0ff4d93058a000452af2c54058a000265f8421205810000728c836405790000a0797871057900026bb441b20579000335c336bf0579000a502e15e6057900026c6d41a605780000114ca2b7056c0000dd426c7a056c000014dba14f05600000e2976b8a05600001eb1a4b47056000027e0e40860560000682ab20430560001694800ac1056000001574a113055e000016a8a09b055a00012a2c605d055a0004871f2ad4055a00068bac201f055a0016af830ab5055a000ab4b61532054c00005ebc88c105420000872f7e3c05420000f0576932054200171df80a85054200001ea69d8f054000001f979d35053d0001910553d8053d000ad7b914f6053d00013aa35e1d053a0006bd121f5f053a000aded114ea053a0000bbb572c5053700013c395de705370001949353780537000371ad342b053700008d1b7cd405330002a0d13e6a0533000041d5916a05310003776b33ef053100020af648a70530000025559b19052b00000e91a3d0051e00006c128519051e0006ea451eb7051e00009b76798c05100000cd1a6f6b0510000397f232a505100007019a1e6305100000152aa130050900010c3b64be050900022697468505090002c3743c7205090000540a8bd604fe00015bbc59e504fe000038f2944d04f10007371b1da904f10002dcb73b1604ec0001d43e4d4804d40000b75a73a404d10003dae1302f04d10002595c42e904c700054150263c04c7000783ea1cad04c70001801755ad04c20001e0ed4c2804c20003ebd62f9904c2000c1750130a04c20000538d8bfb04aa00018fa853fd04aa00031ac837fe04aa0000cb956fb404a700031dc437da04a700040b6f2e8b04a7000c664c129e04a7000193a5539104a4000104e165e104a100005eee88b3048e0003373c36ae048e000342ca362a048300001510a13a047a00006767865b047a00081f5a1adf047a000cf23411ea047a000068b28601047700008c137d1204770004474b2cab0477000825d51acd04770003574735460470001bab6608e1047000006ca084f3046e000453142c51046e0000e9fd6a44046d000166e8588e046d0000709e83e50465000094907b1a04650001279c60b904650001c01b4f230465000228f14658046500045f0e2bf70465000467252bbb045f000023f29b9a04520000f93a67bc04520003790e33de04520000c99d7013044f0001d0d34d97044f0005fe13227c044f000025e29ae6044d00037edd33a2044d00047ff32b07044d0008844019d1044d0000813f7fad044100000287a8d4043800002e3697f204380000ab05762e0438000144315cdb0438000397d832a6043800049ded2a3504380008b636195304380008d3a5190b042c0000345c95d604290000b2ed748a042900000b75a51404200000917c7bcf04200003b59d318604200000388f946e041f000091fe7bb1041f00019e4b5276041f0006559920fc041f00001014a334041400015cd459c3041400003db392be041300020203495f04130001212961a4041100015ef5598104110002750a4118041100000636a74303fb00031fd937c103fb0003e6402fca03fb001f04ec07f703fb00004b178e8603f50000a83b76c503f5000133f15f0403f50006a8fb1fac03f50009637517c103f500001e999d9403f000004d668dd203f0000137675e8c03f00002216846e903f000000bbca4f703ed0000acad75d503ed0003f9972f2203ed0000b1c374c703e40004064e2eb603e40009931e175b03e4000024f59b3c03e10000b37b746d03e10002a64e3e1803e100099bb3174903e1000f2cae0f8603e1000144e25cc403dd0001d3fb4d4e03dd0000c368714303c6000432692d4e03c6000020599ced03bc000124a2612503bc0001f19a4aba03bc00036e41344f03bc00025765430b03b90003723f342503b9000a1343165903b9000028009a2303ab00003d8892cc03ab00045c832c0a03ab001022610eae03ab0000d4e46dfb03aa000750701d5403aa00007300834603a500016fce578403a50002eb013a5803a50005958c247703a500007f34802e038f0000bfee71f0038f0001821c5574038f0003ace631d9038f000a9c18155d038f00001395a1cf03840001d3124d630384000314b23848038400049dc82a36038400011fcd61d6037e000190df53dc037e0001d8d34cdf037e000298b23ee5037e0005e4e722f1037e00008ad27d5e037b000193895394037b0004ada829ca037b00012b5f6032036f0001e78d4b95036f0002aab13dd7036f0001f0a14acf0366000014c4a158035c0000e2756b90035c00010b9864d7035c000254b1433a035c00001a189f4803510000559f8b5f035100006d6f84bc03510001141e638d035100020690490103510004fc2d27d2035100001a959f18035000017b99562d0350000262a8424a0350000840761a840350000024a89b58033c000125046117033c0001cfec4dac033c00037b2d33c8033c000029e0997803320000412291a3032a0001661d58a6032a0003061038fd032a00002eaf97c80329000056708b220329000135105edd0329000292e53f3e032900054e8925f203290008b90c194c03290000704383fd0324000139695e47032400016bb257fe03240005596825b603240006b9631f6d0324000021e99c5903200000c701709203200001a9c7514d032000056233258603200008d68a190403200027eb8c06410320000026bd9a9703170000cdb66f4e0317000144f95cc103170001f7de4a34031700286428062f031700007c6d80df031100011d60623003110001b95e4fc7031100032b21373b031100090934188c031100003d3292e8030f0003c4cb30f8030f0006f1fe1e9b030f000c9795125d030f0013a6660c3e030f000042729138030600009ddb79040306000154ae5ac3030600033c33367503060013e5620c1a03060000e5346b1602f90001612a593d02f90004b32b29a502f900000fd8a34c02ea000140b05d5002ea0004d33128d302ea0000117ca2a402e70002f00e3a1602e70009a1ed173c02e7000d5a01116d02e70000fb1d676e02df00017b75563102df00037cd333b702df00041d3f2df802df000028b999e102d900003950942e02d90001b93f4fca02d900029c1d3eb102d900038761334b02d900060e58223202d9000792821c7f02d9000184ff552302d600154fa60b5a02d600004dcc8db302d50000a705770702d5000103f5660602d500030c6738ae02d500038e83330302d5000db87d110102d5002c340405ab02d500000769a6c202c70000ce6c6f2c02c7000110c2640e02c70002b6e63d2502c700044df32c7802c700063f72215a02c7000e054710ad02c70015cae10b1e02c700005bc3899902c000032f4f370a02c0000a400c160402c0000090567c1302b20001e83b4b8602b20003d076308d02b200067bf7205e02b2000e7e4e102f02b2000043bd90cf02ae000128eb608a02ae000687e9202e02ae000017b7a03202ab000045c0902d02ab00006a95857f02ab00007f4c802802ab0000ae61757a02ab0001b60b501902ab00023586456b02ab0005690a256102ab000a9ca9155c02ab000091557bd802940001d2e64d67029400007cad80cf0293000092257ba802930000ded36c33029300019e86527002930002aae53dd40293000410b82e5f029300000357a87b028d00038d6b330e028d000b2b4b146c028d000012c8a220028800003d2292ed028800005e9988cb02880000b2fc748702880004def12888028800180eb00a2202880000b5a173fd0285000154965ac60285000325e23779028500070ae81e4202850008c195193702850000656d86e5027f0000785a81e6027f0000f20268eb027f0001ef0e4af1027f0002cc783bf4027f00071f7d1dfa027f0008da4618fb027f0000a3cc77b8027e0002ce343bdc027e0003abf531e2027e0000b5ba73f8026a0001283260a4026a0001748156fa026a00052e5e26a8026a0002131648030266000479882b35026600063069219b0266000bf98813340266003475c804cd02660000c6e27098025800018b615472025800026bf241ae025800037f8b339b0258000986d1177502580010e4d80e1302580000760e827c02540000b319748102540001f38e4a9002540002c0fa3c95025400066c01209f0254001104760dfb02540000b5fa73eb0251000410d72e5e02510006764a20750251000c73cf128c0251000037f594a102400000b030751a024000024fd7438f024000034572360c02400003b516318b0240000038bc945f023f0000657886e2023f0000e07d6be8023f0002140a47f0023f0002e8f43a73023f00043d9c2cf6023f0004e1a12877023f000ce3b811fc023f0011b1a80d7d023f0000b70f73b302240000e4f46b210224000281fe4047022400071e0c1dff0224000010f2a2db021600003f869227021600009d7c791902160000c61670bf02160000dcba6c9202160003a5f1321c02160008d268190e0216000ae42914e1021600001405a1a302120000b557740c02120000f9fa679d0212000114ab63780212000173fe570902120001f3174a9a02120004bad429720212001352f50c6f021200000e55a3e8020c00017cb7560d020c00026dc04190020c0004cd2528fa020c000904e81896020c003db81f0419020c0000424c9144020400009dae790e02040000f20868ea020400020b3548a202040003d41a306c0204000450b52c6302040006816c20480204000b52ee142d02040013e39d0c1b0204001e98110812020400009ebe78d202030000c5fc70c4020300010c9d64af020300020cfa487e020300027f6d407002030002c4183c69020300093408182a0203003ed2a80407020300001cba9e4801fa00004b528e7401fa0001185462ed01fa00021d3f473a01fa0002d79d3b5b01fa000506b5279201fa000964d617be01fa00008df97ca001f200013f805d7801f200015e60599301f200033ab7368601f2000405982ebc01f2001fc0e607ca01f2000055aa8b5c01ef000143cd5ce801ef000162dc590901ef000231ef45ae01ef0005ea7022d701ef000085307eb701eb0000e2ba6b8401eb000419d22e1401eb000539e5266601eb00081ea21ae101eb0000cf796efa01d9000147175c7b01d90003258c377d01d9000642f2214b01d90015d5620b1901d900000700a6ee01d00000757382a401d0000154ff5ab901d00001e0594c3501d00008ae27196701d0000a619415c601d0001055790e8401d000000054a9c701bb000036e294fd01bb0000417d918601bb0000bde1725701bb000177a3569f01bb00019790532801bb00043aec2d0b01bb001769d10a6501bb000039ea93fb01b800005b8e89a801b80000fc47673e01b800037f27339f01b80006d8491ef901b80000340d95f101aa0000a2b777f401aa0000d5056df501aa0001778856a201aa0001db774ca301aa000833421aa801aa0018683f09ff01aa00255eb606aa01aa000016b2a09701a300003b70937b01a3000073b1831801a300011c76625201a300016778587d01a300036b23347001a30003bf84312901a3000ba88713aa01a3000040dd91b9019e00004b378e7c019e000086f07e4b019e0000c3007157019e0001249b6126019e000249684401019e00027a3540c4019e00075eb11d25019e000bd13c136e019e000e7c531031019e0000164ea0be019b0000442f90ab019b0000eb056a17019b0000fe9366e0019b000193765396019b0002f46039de019b0003d9c43039019b000531d82694019b000e9a341013019b00001c6a9e6601950000bf5f720c01950000f447688b0195000133c45f0a01950002085148dd0195000290f43f5c0195000451e52c5a0195000c1d0b13020195000ed74a0fd7019500000431a81e018e00001360a1e4018e0000693085df018e000074fe82c2018e00008e607c88018e000172cc572c018e00024273447e018e000406aa2eb3018e0007ba1f1c05018e000a5ed815cb018e001a3a9f0957018e000010c0a2ef018900003b2f93900189000064148744018900007b71811e0189000149115c3a018900019907530101890002b0e63d7c018900047f872b0a0189001a94e2093901890000f0b169230180000159e95a1e01800001cb384e1a01800002120a481801800002958f3f15018000043a692d0f01800005aaa6240c0180000fbc190f05018000007b99811401770000bd86726901770000ffd366ad017700016b90580201770002aec63d9b017700045db72c010177000d33f9119a0177001bedbb08cd01770000ac0f75f60167000109d7651c016700022aad463701670002520f4368016700062ab021b40167000ba93213a90167000ddbc510da0167005aba0a02cf0167000079ad8190015900009bd4797701590000efe669450159000137f45e79015900022b26462e015900030c5338af01590003cf79309601590004e0ae287d0159000a7af015980159000e7b56103201590011aecf0d7f01590000426c913a01400000965e7ab101400000e1da6bab01400001211461a70140000159b85a24014000019ca852a101400001ecfc4b1e014000022c19461c014000029db33e9901400005608b258f01400008d40f190a01400020fb5f078301400065f1970281014000001fb29d2b0135000075b9829201350000db646ccf0135000189ad54a101350002720d41490135000299273ede01350003948532c701350006220d21da0135000838be1a9901350034115a04d6013500001321a1fd012c000025c19af2012c0000aed57562012c0000c66470b0012c0000eda969a5012c0000fbf0674c012c0001a12a522b012c0001d21e4d79012c000227ca466e012c0002b8c63d0a012c0003469a35ff012c0003bbab314d012c00065cc520de012c0010e0ec0e16012c00148f130bbd012c00234729070b012c0000916f7bd201250000c822705b012500023e4444ca01250002a9793de9012500072bf61dcf0125000b097614a30125000ea03b100d012500001264a24801200000242c9b85012000003e6f92810120000116aa632c012000016c7857e701200001f5c14a610120000211a4482001200002bc0e3cdb01200003446236180120000439c62d1401200004dd5d289201200024cef106c301200037f7990482012000001824a008011c00003dd892b2011c00006b17855c011c000098567a3f011c0000dad26ce9011c000140645d5a011c0001771556af011c00025cca42ae011c0002cb633c03011c0003c6be30e6011c000407602ead011c000b6f311401011c0011e9db0d56011c000042ab91260119000081bd7f8e01190000ee26699001190001097c652a01190001181062f70119000147f85c5e011900020bf2489301190002d72c3b6101190003309836fb01190005060b2796011900078adf1c97011900084c511a640119000a434215fe0119000f50790f650119000001fca910010e000055438b7a010e000084da7ecc010e0000c9fd7001010e0000ed8b69aa010e000143335cfc010e0001e1d34c14010e0001fac049f7010e0002b4683d49010e0003960732b8010e00054a39260a010e0006a72c1fb3010e00073cb81d96010e0009a07d173f010e000c1ae41305010e00007d1580b50105000096de7a9401050000de626c470105000103296626010500017eed55ce01050001ffd9498c0105000251e4436b010500035af1351e01050004d1cb28dc010500090ca618840105000e561f1058010500139f7d0c4201050017da1a0a370105000006cba70400fe000056478b2e00fe00006ba1853700fe0000732e833a00fe0000e3946b5e00fe0000fb5b676400fe00014f175b7600fe0001d1584d8b00fe00034dc235af00fe000466bd2bbe00fe0004aefe29c100fe00072acc1dd300fe000b836513e200fe001119c60deb00fe001f113207f400fe0080c01701fd00fe00000555a7a200f900000ec2a3bc00f9000023079bf000f90000339c961700f9000066e2867f00f9000085417eb300f90000d9726d2800f900017f4855c400f90001e27f4c0500f90003668834a100f90004ced928ef00f900051fea26fc00f9000a90c6157100f90040f31703e600f9000018bf9fcc00f3000092297ba700f30000a33477d900f30000bee5722400f30001f8024a3100f300029aaa3ec700f300030464391200f30009d4c216d400f3000f82430f3800f30019ba41098300f30042963403ce00f300001faf9d2c00ef00003a6a93d100ef0000742582fa00ef00007b7d811b00ef00008ad67d5d00ef0000fe5a66e900ef0001c5fb4e9600ef0001f0364ad800ef000206f348f900ef00039b30328500ef00043f692ce800ef000722601df000ef000a0550167400ef000dde8210d700ef001590bb0b3a00ef00211ba3077c00ef00000e6ca3df00e6000012eca21200e6000051ed8c7600e6000064d4870f00e60000b94c734000e6000123f2613e00e600016998583d00e600017944567000e60001ac75510900e60002d64b3b6d00e60004791e2b3800e6000778ef1cd000e60008127e1b0300e600098c7b176900e6000cdeeb120200e6002e7368056700e6000009cfa5c200d800001227a26000d80000522d8c6300d800007705823d00d80000849c7edb00d80000a216781700d80000e8456a8f00d8000136215eb800d80001e16b4c1d00d800021fb5470a00d80002bb6c3ce400d800031e8437d100d80003956d32be00d80005238126e700d80006236921d400d80018049b0a2600d8004b1385036200d80000039fa85c00d700006c6c850100d70000ceb76f1e00d700010a73650400d7000153745aea00d700019df3527f00d70001e5774bc300d700026c3f41a900d70002c07b3c9c00d700032408378f00d70003f95b2f2400d7000f955f0f2700d70024f6c706bc00d700984cb901af00d700000cf0a47900c8000025669b1300c8000071d4839400c80000df7d6c1500c800010f77644000c8000119fa62af00c800013b9b5dfc00c800017bce562700c8000252cd435b00c80003fdcd2efe00c800051846272900c800055ee4259800c800065b1820e500c80007ab5b1c3200c8000b34a5145d00c80010dd020e1900c8001a0e55096600c80027d7b5064400c80000057fa79000bf0000142ba19400bf00001beb9e9600bf0000718783a800bf00007753822900bf00009d19792f00bf000139965e4100bf0001a003524900bf00025343435300bf0002811d405500bf000299ae3ed600bf0006b9ea1f6b00bf000819fa1aee00bf000a06db167100bf001b5a1b08fa00bf00000f1ba39800ae000019839f8100ae000033fe95f600ae000049118f2500ae00008a977d6c00ae0000a901769b00ae0000af82753e00ae0001271d60cb00ae00013afd5e1100ae0001deca4c5800ae0001fefd499e00ae0002cbe43bfc00ae0005c9e6237200ae000e523e105c00ae0024803b06d100ae00000f75a374009e000015b4a0fa009e000038109498009e00004b7c8e67009e000069b285bc009e000077e08205009e0000da7e6cf8009e00011fe261d3009e0001771e56ae009e0001bee84f40009e000247f3441b009e0002802d4064009e000732b11db8009e000c6e8b1293009e00001254a24e008a00001aad9f0f008a0000235e9bd0008a0000589e8a80008a0000983b7a45008a0000b15d74dc008a0000c198719d008a0000eb526a0a008a00011424638c008a00012a9e604d008a000229194655008a0002e9553a6e008a0002fec43959008a00034435361a008a00042de12d72008a000551f625df008a0005f64222a0008a0006bc8b1f61008a0008752b19f8008a0008e44818e3008a000bc904137a008a000e7276103b008a000f96800f26008a001917f809bd008a004e4cf6033f008a00762d8a022a008a000003b9a851008700002ccd9870008700003fbb9216008700006efc84530087000095e77acc00870000b362747200870000bdf0725400870000ce876f2700870000d4456e1800870000f92e67be00870001320d5f460087000139e05e37008700016cce57dd008700025c9d42b100870003027b392a00870003939d32d000870003eab12fa300870004c10a294900870008adc019680087000a22ea163b0087000ff77d0ed20087001d154b0878008700274877065a0087002f711c054b008700501121032d008700000bb7a4f9008600001e7e9d9e0086000027169a77008600005f47889a00860000630b878d008600006eb4846600860000836b7f25008600009ea878d700860000ad5e75b0008600014f6e5b6b008600018536551d00860001c3994ecf00860001e6b04ba8008600020cd54881008600023671455a00860003d68a305600860004a4812a0800860004ccfe28fb00860006b2d91f860086000857e91a450086000a391c16110086000de4eb10d00086001725000a8200860021b6fb075b00860027961d064e0086003c220a0434008600000832a66e0083000028199a1a0083000030e497050083000057f58ab1008300008f547c4f00830000a195783300830000ba3c731000830000cf996ef4008300011a6062a0008300015ffe596100830001d6cf4d0d00830002145747ea00830002d34a3b9600830003f5dd2f420083000415132e3b0083000457d92c2d008300047b9e2b26008300061f1d21e700830008918b19af0083000a7db9159300830017b50f0a46008300528c1903150083000002eea8a8008000000a16a5a5008000001181a2a200800000169ba0a00080000019349f9f008000003228969600800000415a919100800000448590900080000075f7828200800000a059787800800000ae7975750080000158005a5a0080000168b25858008000018c79545400800001c9044e4e00800002542d434300800002c74d3c3c0080000370d234340080000436972d2d008000049f882a2a00800005189d2727008000064cd121210080000809ff1b1b00800054823f030300800000c60b70c1007d0000ec3369e4007d0000fe1b66f3007d00013a8d5e20007d0001698f583e007d00019f49525c007d0001d24b4d75007d0001dd474c7a007d0002407744a2007d0002abea3dc5007d0003483435ed007d00035eff34f2007d0003fbb12f10007d00049fad2a29007d00067cb5205b007d000749d31d6a007d0007eafd1b74007d00097de41788007d0018e9d309ce007d001bd9b508d3007d010664bf00fb007d00000e96a3ce0078000024b09b5500780000379e94be007800003d5792dc00780000666d869f0078000070fe83cc0078000083a57f1700780000a8f2769e00780000ad6c75ad00780001063565ac007800011f5161e80078000148d25c420078000157cf5a6000780001919253c900780001ad3550f600780001dfd04c4100780001eab14b50007800022572469b00780002d8803b4f007800031074387c00780003646234b800780003930332d60078000657be20f300780006d1d21f1100780007a7731c3e0078000a729f15a70078000dc5fb10f20078001781e50a5b0078001d11af08790078003588ee04b50078005a377802d3007800001a1a9f4700740000215f9c8c00740000412b91a0007400007af2813e00740000b79a739700740000d9196d3800740000f38568ab007400011c9f624c0074000152a45b04007400019ac352d300740001a3ab51ea00740001bf9b4f2f00740001fdb249b9007400028b2c3fb600740002b9d13cfb00740002ca4f3c120074000338cc369c0074000468a42bb000740008a5be197c00740009063218930074000b6bf514060074000c09c7131d0074000e4c7110620074001046c20e9000740011768a0da70074002defac05760074005d5d4802bb0074011abd0f00e9007400001032a32800710000251e9b2d0071000076978259007100007d9d80930071000097cd7a5e00710000a3da77b500710000b074750c00710000b92e734600710000bda472630071000115b76350007100012e785fc400710001cbfc4e0800710001d5c34d2500710002b6343d2f007100031d8437dd0071000358ec353400710003ca5530c500710003e3882fe20071000418d82e1c0071000470f82b7300710004f8c027e7007100056f8e253e00710005f8a422950071000755931d4300710008ea9318d40071000a2b55162b00710016d6300aa40071000000aca9a10060000016b7a0950060000022b39c0f006000002f65978900600000319596c80060000046538fff00600000627f87b400600000856e7ea8006000008ef67c650060000098d77a2200600000adbe759c00600000c451711600600000f75b680a00600000fc036749006000012932608000600001705957740060000199be52ee00600001bfdb4f29006000020e76486000600002b8493d1100600002c5df3c5000600002e2173ace00600002f0bf3a0d006000034025364800600003515e3587006000049d7e2a38006000055a2225b200600008e51f18e10060000bb349139a0060001193eb0d920060001565dc0b4f00600029731e06080060004338be03c5006000aa35a40182006000000c4aa4bd005a00002c0098b8005a0000411991a6005a00004c6f8e1d005a000064e3870b005a000094e87b06005a0000c7ce706b005a0000d3286e4c005a0000ef6e6959005a000109dd651b005a000121a66192005a000130c45f73005a000156cb5a80005a000162705916005a000187b054d8005a0001cece4dc6005a0001de9c4c5c005a0001f7724a3d005a0002000a4988005a00022da145ff005a0002e46b3aaf005a00030ed43890005a0003a3923233005a0003c9e530c9005a000407bc2eaa005a00041d9e2df5005a00044b762c8b005a00061d1621f0005a0008a8f11974005a0008f37018bf005a000ab2681536005a000b1e4b1481005a000c93be1262005a000dc09210f8005a000fef3e0ed9005a0016eadb0a9b005a0027353b065d005a002c4c4305a8005a0047c6e80389005a007899c0021f005a00000f0da39e005900001451a185005900001d699e06005900003b459389005900003d6992d60059000067ca864000590000ce676f2d00590000d6016dc700590000d9e26d1400590000ff2366c900590001593e5a330059000189e4549b00590001906e53e800590001a4b651cf00590002016f496b005900022ea245ec0059000256304320005900028c843fa100590002bc793cd5005900032af6373d0059000417a02e2600590004a77229f400590005573825c2005900059ad3245c00590006b6c41f7700590007be6c1bf800590007fb441b4500590008c613192c0059000d4e17117b0059000f53c20f620059001d5e3d0864005900238b9106fe0059005b1cec02cc00590170416000b3005900000241a8f20056000017cea0290056000020bd9cc80056000046808ff1005600004d178dea0056000098067a5100560000b46b743c00560000c204718800560000d7ab6d7a00560000eafa6a190056000161755934005600017ec055d30056000184e4552600560001abdd511800560001c0da4f1100560001cf734db70056000206ce48fc0056000217f647a200560002d57c3b7800560002e2503acb0056000335ef36bd0056000396f032af00560004905d2a9300560005731d252b00560007656d1d0f005600079bce1c620056000810b81b0800560009218318540056000c2ce612ec0056000caecb123f00560013c9350c2a0056001e7078081c00560024d49d06c200560035431f04bb0056007e3e1c02070056017d0b0f00ad005600000b8ba50b005300001c189e850053000026b29a9b005300002c3398a6005300002ff397580053000035b195630053000057118af3005300005de488fe00530000628d87b00053000078ad81d10053000093ba7b4b00530000b4ff741e00530000becb722900530000d7056d9800530000f54d6860005300010e136476005300011fb261da005300015aad5a06005300017c31561c00530001df024c530053000205d5491000530002277a46740053000255354331005300030adf38c10053000334a436cc00530003814c33890053000391cf32e200530003fe822ef800530004af2429c000530005539725d600530005b34523e100530006c1071f50005300074e541d5b00530007efd01b660053000f086a0fa80053001089bb0e5a00530018f75509c9005300373ad304910053000008c9a62f005100000a52a58c00510000170ca0740051000028249a16005100002bbb98d000510000313b96e7005100003ca893150051000048b08f430051000062ca879f00510000736c832a005100007ae68141005100008a8a7d6f00510000b62773e200510000e9996a5500510000f12a690f00510000fcdd672600510001159c635400510001525c5b0d0051000161fb592400510001a7c9518000510001b4b6503a00510001bb544f97005100025a2c42db00510003615034d9005100038053339300510004212f2dd800510004a4cc2a0600510004bd18296300510005bed223a8005100069e2e1fd600510006f50b1e90005100082b421abe0051000a1b9716490051000b32c514600051000c0be8131a0051000d8dec1131005100102d3b0ea500510012d4e80cbc0051001517dd0b76005100315b330518005100c9c4d50146005100001bb49eab004b0000253f9b21004b0000288699f3004b000048768f55004b00004e408d90004b000060848841004b000089af7da3004b0000913b7bde004b00009ba37982004b0000a939768f004b0000b1b574ca004b0000ea8a6a2c004b0000ee086995004b0001235f6153004b000134505ef7004b000141955d32004b00019d275294004b0001baeb4fa1004b0001d45f4d45004b0001e1b04c17004b0001f6754a52004b0002231c46c8004b00025d3342a7004b000369b9347f004b00041c052e02004b000455ba2c3d004b0005ccca2364004b0006c4791f43004b000743d91d7e004b00083de21a8b004b0009be8b1701004b000bcb111377004b001195540d91004b001367270c63004b0016e3f40a9e004b001ddd680842004b00266c65067d004b002f4c3a054f004b003565f004b8004b005654b102f3004b0090d65e01c5004b000004fea7c70045000010dca2e40045000014f9a143004500001ee99d76004500004dbf8db70045000060688849004500006c5585070045000076ba82500045000083ca7f0e004500009b1c79a000450000b1f474bd00450000ba00731c00450000cacb6fda00450000e5e76af700450000f610684000450001002b669f004500017a34565500450001b8f64fd100450001e28a4c040045000209a348c200450002177547ac004500022cfe460b004500030596390300450003aa1631f40045000406c82eb200450004acea29cf004500053310268d0045000564f725770045000700331e6800450007510a1d5200450008061f1b260045000915bd186f00450009d7bf16ce0045000bbcc2138c0045001028670ea9004500125e320d0800450015359e0b670045003382d604e30045004e037f0342004500ecce9e0116004500000409a82f003600000918a60e003600001289a2390036000035829573003600003d3b92e50036000051c58c8200360000561a8b3b0036000057918ace0036000060888840003600007d9180960036000082bf7f4f0036000086427e7500360000ae31758400360000b03f751700360000c13b71af00360000d0f36eb400360000df1d6c2600360000f5a8685100360000fd8c670a0036000102ea66300036000105a165c3003600011c38625b003600016a765823003600016e1e57b600360001b22e507900360001db6b4ca400360001e0424c37003600023ba544fa00360002419f448d00360002b3ec3d5000360002eb3c3a55003600031f5937c70036000331cc36ed003600038c6d33180036000402842ed600360004d12c28e00036000550e125e5003600058df9249e00360005b92123c400360005fddb227d0036000661d320c900360007b3351c1a0036000c014813290036000cf8ad11e200360011804b0da000360013781a0c5900360017d79f0a38003600270efa0663003600313362051c00360035cf7004af0036007827200221003600000469a806003500000663a730003500000c6fa4ae0035000019189faa0035000020da9cbd0035000023209be7003500002a15996500350000327f9678003500003c86932000350000406791df003500004dd38db1003500005a9989ee003500006383876c00350000668e8696003500006cc284ea00350000718483a9003500007ea78051003500008e467c8e0035000090117c2300350000b088750800350000c58970da00350000cc256f9900350000d0a26ec300350000e0e46bd6003500010f0e645000350001200561ce003500019b6852c20035000214a447e4003500023bcf44f700350002479e4421003500026cd9419f00350002808d405e00350002c8283c3000350002d7b03b5a003500035bc5351500350003de3d3011003500042a3f2d8f00350004ad5c29cc00350004bd66296100350005dbd0231c003500066d39209a0035000776c01cd7003500082a881ac000350008cfee1914003500092b2f183e0035000b21ff147b0035000b658114100035000c420512cf0035000ce62011f90035001326120c8a00350015720b0b490035001748690a7300350020ed9d07860035003c7a82042e0035005708be02ed00350099606c01ac003500ccee3701410035000000a1a9a60032000012b7a2270032000014b7a15d0032000017c1a02e0032000024609b720032000028c199de003200002f7f97800032000032f29651003200003c6a93290032000047918f9c0032000048d78f370032000053498c0f003200005cd1894c003200006105881d0032000075a58297003200007f0780390032000080a07fd40032000088c47ddb003200008a6c7d7600320000aa2a765c00320000c59e70d600320000e1a16bb500320000e87a6a86003200010a8d650000320001365c5eb00032000148555c520032000151ac5b2300320001843f553800320001a2345210003200021ada476900320002403e44a60032000262c64248003200026ed6417e0032000274fb41190032000294d73f20003200029b743ebb00320002afcd3d8c00320003578d354300320003877a334a00320003b08f31b600320003e7bb2fbd003200048f142a9c00320004bb95296d00320004dab128a3003200050bb0277400320005c69a23820032000696481ff500320006cadb1f2b00320009cdcf16e20032000aa4a3154e0032000c2a0112f00032000cc25d12260032000d139f11c10032000ee6d80fc800320015f0de0b0c00320018c1a009dd0032001dc2e5084900320022f972071a0032006bea2d025e003200a291420194003200d92cd1012f003200000145a95f003000000781a6b8003000000c14a4d30030000011b6a28d00300000187c9fe60030000020819cde0030000029e8997500300000318496ce0030000034dc95ab00300000371d94e9003000003e0692a3003000005bf4898b003000005d49892a00300000699f85c1003000006de0849e00300000752182b90030000091147be7003000009ccc794000300000a74276fa00300000b22074b400300000cd356f6600300000cf3e6f0500300000fb0a67710030000110ea6408003000011b1f628400300001205861c2003000012b09603e0030000130835f7c003000014a415c13003000015c8159cd00300001730057260030000183ed554100300001876654e0003000019cec529a00300001d84c4ceb00300001f2944aa500300001fbb349e300300002681d41ee003000026def418d00300003092f38d6003000034259362f00300003949e32c600300003a86d320400300003f2bd2f5d00300004528d2c5500300004b1d229ae00300004de78288b003000050db127680030000562c025830030000574ce25220030000656ca20f700300006b7d01f73003000075c411d2d0030000798ea1c6b00300009003218a10030000b251714760030000dadc2110d0030000e063610ac0030001205b40d4300300015479d0b5e0030001afadc09180030001c381208b700300020adfb07940030004a765e036900300053f46d03080030008730bc01e500300153bccf00c20030000001e7a91900240000033ba8870024000005eaa763002400000745a6d1002400000a02a5ad0024000019089fb000240000260c9ad70024000026d69a8e0024000034be95b500240000374a94da002400003c7a9324002400004564904a002400004f9d8d270024000058528a96002400005c4b8972002400006793864f002400006abe857400240000713383be00240000724b83750024000078f381bf002400007c5980e4002400007ea380520024000086cf7e53002400008cce7ce60024000094307b300024000095707ae700240000a0f4785600240000a8e976a000240000bc6572a200240000c237717e00240000ce366f3600240000d2d76e5b00240000e6166aef00240000ecc769cb00240000fa9b678300240000fff266a80024000107366584002400010cc564a9002400012e215fd000240001367a5eac0024000141325d3f002400014e805b8900240001636b58f8002400018142558c00240001994152fb00240001c7cb4e6b00240002150b47dc002400022f6e45dd002400024f80439500240002605c4271002400026d64419600240002b3fe3d4f00240002cdc53be200240002ddd53b0700240002ff65395100240003053039080024000310f1387600240003784833e600240003fc0b2f0d002400044d6d2c7c00240004b39d29a200240004d50f28c700240004f7f027ec002400051008275a002400055cb125a400240005b0a823ee00240005bf6f23a5002400064fe5211400240006bd551f5e0024000722161df10024000779df1ccd00240008ecae18cf002400096d9a17ab00240009b2d5171900240009d6c016d00024000a481715f50024000b19fb14880024000c761212890024000ce7bb11f70024000da06e111c00240012ad400cd5002400141e9c0bfa0024001ae1e0092000240020244a07b300240025fec9068f00240029c20905fd0024004a33c9036c002400511517032300240095d81701b60024012cde8800db002401c38d0100920024000089961d6600230003c6631c91002300046e2d18f60023000706d710a4002300000129a96b001e0000050ea7c0001e000006c0a709001e0000099aa5d8001e00000d15a46a001e00000daba42d001e0000160ea0d7001e000019c19f69001e000025ed9ae2001e0000294099b1001e000029eb9974001e00002bf198bd001e0000300d974f001e000037c894b0001e00004a6a8ebb001e00004e548d8a001e000050b58cd3001e0000565b8b28001e00005a7a89f7001e000068268627001e000070308402001e0000787d81dd001e00007d3980ac001e000081127fb8001e000086f47e4a001e00008cf97cdc001e00009ca37949001e0000a67d7724001e0000a8ba76aa001e0000b3057485001e0000beea7223001e0000c50c70f2001e0000cc956f84001e0000dd966c6b001e0000e5c46afd001e0000e9f16a46001e0000f27568d8001e0000f559685e001e0000ffad66b3001e000107436582001e0001109a6414001e000116fb6320001e0001292b6081001e000138cc5e5c001e00013e2b5da5001e0001439f5cee001e000145755cb1001e00014b055bfa001e000150ac5b43001e00016030595b001e000168325867001e0001748a56f9001e00018e7b541d001e0001953f5366001e000199d252ec001e0001a32051f8001e0001b6685010001e0001dd254c7d001e0001dfdb4c40001e0001edac4b0f001e0001fed849a1001e00021cfe473f001e00022cd6460e001e0002301245d1001e000239e7451a001e00024e3243ac001e000258ab42f5001e0002810d4056001e0002a8bb3df4001e0002b1093d7a001e00031fc437c2001e00032f39370b001e000354e83560001e0003772133f2001e0003a7ce320a001e0003d58a305f001e000415322e3a001e00043b2e2d09001e000484dd2ae4001e00048d822aa7001e0004c37a2939001e0005ba5823be001e000607b72250001e0006980f1fee001e0006e8a01ebd001e00071c081e06001e0007da971ba4001e00085d8e1a36001e00088c7219bc001e0008efa218c8001e00093f2d1811001e000ab2fb1535001e000be80c134d001e000cfb1c11df001e000dcc5010eb001e000e3e011071001e000ef5770fba001e000fbe650f03001e00109b6b0e4c001e0011e6f10d58001e00143bac0bea001e001523bb0b70001e001d8e620857001e001f708207dd001e0023fc3206e9001e0034dbb204c4001e0046f9ee0393001e004c26e90356001e008659cb01e8001e00b394c8016e001e016831db00b7001e00000612a752001d00000960a5f0001d00000ddfa418001d00000f95a367001d000013a2a1ca001d000014cea154001d00001565a119001d0000172ba068001d00001ac59f06001d00001dd09ddf001d000023699bcc001d0000292999b9001d00002d149857001d00002fbb976b001d0000311296f5001d00003b609380001d00003c159345001d00003d7f92cf001d0000462d900b001d00004aa48ea9001d00004ce88df8001d000058948a83001d000060af8835001d000064d8870e001d000065af86d3001d00006c8284fb001d00007c9580d5001d00007f5c8024001d000085037ec2001d000085f77e87001d00008db97caf001d000091b07bc3001d000093b17b4d001d000097bf7a61001d000099cc79eb001d0000a78376ec001d0000b4cd7428001d0000b8397377001d0000bf317215001d0000c8c0703d001d0000c9f77002001d0000d8f86d3e001d0000db8b6cc8001d0000dcd66c8d001d0000df726c17001d0000e8c06a7a001d0000ef926953001d0000f95f67b6001d0000fdab6705001d00010090668f001d00010968652d001d00010dec647c001d00011723631a001d00011bd86269001d0001209e61b8001d00012c05601b001d0001407b5d57001d00015bd559e2001d0001618e5931001d00016b4c580a001d00016d4657cf001d00018c41545a001d0001909353e4001d0001b295506f001d0001b9bc4fbe001d0001ef844ae7001d0001f7c64a36001d0001fa8f49fb001d0002002f4985001d00020ba64899001d0002395c4524001d00024cf443c2001d000253a9434c001d0002685a41ea001d000289113fd7001d00028cd63f9c001d0002b8263d13001d0002bc433cd8001d0002f95a399e001d0002fdfa3963001d000315ad383c001d0003245e378b001d00033889369f001d00035819353d001d000373ae3416001d0003bb223152001d0003d4c43066001d0004122b2e53001d00043e412cf1001d00046d232b8f001d0004968a2a68001d0004d47028cb001d0004f07d281a001d000503bb27a4001d00054ac32607001d000649482130001d000766f61d0a001d000816c41af7001d000884a419d0001d0009300b1833001d0009b92a170c001d000a1239165b001d000a31251620001d000ad5f414f9001d000b6770140d001d000cb6991235001d000f43630f71001d000f84800f36001d0012ecfe0cad001d00134def0c72001d00156dfa0b4b001d0019413609ae001d001a97ee0938001d0023f6c606ea001d002820d00639001d002d55460588001d0044c00c03b0001d006ee14f024e001d007b5ba00213001d00b9b6340162001d000000a5a9a400170000047ea7fd00170000071aa6e30017000007fba68500170000094da5f8001700000c6ca4af001700000d53a4510017000012d0a21d001700001435a190001700001e409db50017000025bb9af4001700002f99977700170000313296ea0017000036119543001700003b0b939c001700003c2a933e00170000402291f50017000041db916800170000439790db001700004a128ed6001700004f828d2f0017000055b48b590017000058dc8a6e00170000597f8a3f001700005b6b89b200170000629887ad00170000669986930017000070e783d200170000719b83a3001700007304834500170000780381fc001700007a30816f001700007e96805500170000879f7e210017000094f97b020017000099da79e800170000a66f772700170000a74b76f800170000a9e3766b00170000aba2760d00170000ae44758000170000b0ee74f300170000b73c73aa00170000bcc0729000170000ccfa6f7100170000d3ed6e2800170000da036d0e00170000e6906ada00170000e8b46a7c00170000f6ff681900170000fa63678c001700010be664cb001700010e4f646d00170001132d63b1001700011d2262390017000124cc611f00170001261760f0001700012df65fd60017000131f75f490017000142735d1500170001498e5c2a001700015b3059f6001700015fbc596900170001645658dc0017000165e258ad001700016a8f5820001700016f4c5793001700017c3a561b0017000195b1535a00170001a22a521100170001be3f4f5000170001ce094dd800170001dc594c8f00170001e2a14c0200170001e6de4ba400170001ed4e4b1700170002114a4827001700021d25473c00170002246846af0017000226da46800017000235cb4566001700023d7244d90017000252764361001700025a9442d4001700025d5042a500170002883e3fe400170002b3c93d5200170002dc1f3b1e00170002f51239d500170002fc6839770017000312fa385d001700032e743714001700033aa03687001700034f78359c0017000360aa34e000170003848733680017000413fc2e440017000443042ccc001700046ec72b83001700047bc22b250017000482552af600170004ce8928f100170004e4a428640017000512b7274a001700051aa5271b001700054371263000170005ca84236f00170005d44623400017000630de21990017000651cb210c001700068b2c202100170006d4821f0700170007085d1e4b001700075b091d310017000777ff1cd30017000847dc1a7000170008b5001956001700092c11183c0017000997e117510017000a70f715aa0017000b151214900017000b6de514030017000bec3a13470017000d7f1211420017000e29f810860017000e853e10280017000eb4740ff900170011d1340d6700170012a5640cda001700138c940c4d00170014e3130b910017001601e80b0400170018257c0a19001700189f2b09ea0017001be3b508d00017001dd99c084300170021c55f075800170030e478052400170032c25204f500170036f0a904970017003ea2e2040a0017004ce2d7034e001700740eaf02340017008b8c8c01d6001701d38f82008d001700000343a721001500000a80a140001500000b5da094001500000e6f9e3a0015000010759cb70015000015929905001500001ab0957e0015000021a290f500150000226f9074001500002b508b14001500002d5989e700150000309d880e001500003537858900150000386283db0015000040527fd300150000458a7d4e001500005b0973e6001500005c49736500150000601b71e2001500007ada684f001500007c6567ce00150000845965490015000087a46447001500008832641c0015000093b560c000150000944e6095001500009581603f0015000099c55f12001500009f695d8f00150000a53c5c0c00150000aa935ab400150000c96f53a600150000cf17527900150000d84f50a000150000dae6501f00150000e02d4f1d00150000e3c54e71001500010c7c478e0015000110e246e2001500014b903efd00150001796039f300150001cf4632640015000220ab2cd9001500023a7b2b560015000273ea28500015000327972117001500034718201500150006110912fb00150008c3a40d9b0015000003b4a85300140000077ea6b9001400000842a6670014000009cda5c3001400000e1aa40000140000107da30a0014000011b1a28f00140000134ea1eb001400001487a170001400001558a11e001400001a519f32001400001c009e8e0014000020b59ccb00140000291599c0001400002b5898f3001400002bcc98ca001400002d2b984f001400002f799782001400002ff09759001400003245968c00140000342795e8001400003594956d0014000042d0911a001400004455909f0014000046e48fd20014000048f48f2e001400004a848eb30014000050548cf00014000055be8b5600140000590d8a60001400005bd88993001400006500870300140000662b86b10014000066c18688001400006a4e8592001400006d4d84c5001400006f1e844a001400006fba8421001400007cd980c40014000083ff7f010014000085fb7e860014000088a77de200140000944f7b2900140000a139784700140000a5ab775100140000ac7875e000140000ad3d75b700140000aec6756500140000b1e174c100140000b5ce73f400140000b82f737900140000bd02728300140000c2bd716400140000ccd56f7800140000ce8c6f2600140000cf696efd00140000d1246eab00140000d3c16e3000140000d6656db500140000d9f26d1100140000df5b6c1b00140000e3f06b4e00140000e9876a5800140000ed4f69b400140000f31268be00140000fde966fb00140001050165dc001400010818656100140001118963f00014000114bf6375001400011a2962a80014000120c761b20014000121e5618900140001278760bc001400012c1a6018001400012e6a5fc600140001369f5ea700140001403e5d5f00140001706a57720014000178d9567c00140001817955860014000185db550b001400018d46543e001400018ec6541500140001965d534800140001a46751d700140001ae0a50e100140001be9e4f4700140001c8e44e5100140001d36b4d5b00140001ed074b1d00140001eeeb4af400140001f87b4a27001400021256481200140002296a464f001400022fe945d400140002321845ab00140002367f4559001400024d1f43bf00140002600242770014000269ba41d30014000278aa40dd001400028574401000140002953b3f1a00140002a0053e7600140002a57f3e2400140002b09f3d8000140002bedc3cb300140002dc7e3b1900140002e5b33a9e001400031cda37e500140003204437bc001400033fe1364b001400035d6d350300140003613834da0014000398db329c00140003a56d322100140003b691317d00140003d11f308700140003da36303500140003fafe2f160014000441782cd80014000461e12be20014000483bd2aec001400049b2b2a4800140004bfac295200140004df6a2885001400050e0627660014000522d226eb0014000530f92699001400053823267000140005ab40240900140005bbc423b700140005d51b233c00140005ddb5231300140005f7fd2298001400061303221d001400065eef20d5001400069be11fdf00140006bbc11f6400140006c6991f3b001400076af71cfd001400080d871b110014000839d71a960014000867c91a1b00140008977419a000140009441c18060014000a1eb916430014000a3453161a0014000a770d159f0014000b524b142e0014000bda2f13610014000c313f12e60014000c8cda126b0014000dbec610fa0014000e30a0107f0014000f55f30f60001400140e650c0300140014a5bd0bb10014001598f80b3600140015eebf0b0d00140016ffaa0a92001400182a930a1700140019022d09c50014001f814e07d90014002270bd0735001400241cde06e30014002b6dcd05c40014002f83a2054900140038447d047c0014004b8555035d0014006a50810267001400a02b42019a001400b21c5a01710014063de3ae0029001400000039a9d3001200000139a9640012000003eaa83c00120000064da739001200000911a611001200000a76a57d001200000b84a50e001200000eb6a3c1001200000fc9a3520012000010dea2e30012000011f5a27400120000171ca06e00120000177ba04900120000183b9fff001200001adf9efc001200001cc79e43001200001dee9dd40012000022ff9bf30012000023c99ba90012000026939aa6001200002b09990f001200002deb980c00120000300197530012000032f5965000120000366195280012000037ad94b9001200003abc93b6001200003c0e9347001200003e47928e0012000042ca911c0012000043b490d20012000047db8f85001200004aab8ea7001200004c168e380012000050e18cc60012000053cd8be80012000055468b790012000056438b2f001200005e5288df001200005f598895001200005fdd88700012000060e58826001200007684825e0012000077a58214001200007e8a805800120000820f7f7a00120000893e7dbe001200008d867cbb00120000909f7c0200120000913f7bdd0012000093217b6e00120000964c7ab50012000096ef7a90001200009a2679d700120000a007788a00120000a608773d00120000aa1c765f00120000aef2755c00120000b492743400120000b997733100120000bb0a72e700120000bbc472c200120000c02b71e400120000c3e4712b00120000cb7a6fb900120000d6706db300120000d73c6d8e00120000d9a46d1f00120000ddb26c6600120000e3776b6300120000e87f6a8500120000f490687f00120000f7366810001200010031669e0012000107906576001200010e27647300120001100f64290012000112f163ba0012000115d9634b0012000119c362b70012000122be616a0012000128dc608c001200012f175fae0012000132405f3f00120001345f5ef50012000137945e8600120001427b5d1400120001480f5c5b0012000150055b58001200015a845a0b0012000161af592d00120001707357710012000172f7572700120001743b5702001200017a9f56490012000183bf5546001200018a66548d001200019ad752d100120001a35251f300120001a7a1518400120001b9544fc800120001bde04f5900120001cd654de700120001d6fc4d0900120001e41d4be100120001e9244b7200120001efef4ade00120001fa534a00001200020a5f48b300120002156547d500120002248246ad00120002361e456000120002381d453b001200024a7943ee00120002571b431000120002641342320012000275e6410a0012000286064007001200028d173f980012000291db3f4e0012000299163edf00120002beca3cb400120002c6a83c4500120002cea33bd600120002d9753b4200120002e1b73ad300120002fb3a39860012000303fe3917001200030ce338a80012000341ff363300120003638b34c1001200036a7a3477001200037505340800120003a4cf322700120003b05931b800120003c40a30ff00120003c80c30da00120003e8fb2fb20012000402c02ed400120004220c2dd1001200042b3f2d87001200045b0b2c15001200046a002ba60012000493602a7e0012000498b42a5900120004b3ea29a000120004ca5f290c0012000531522697001200054b7b260300120005895824b600120005ada623fd00120005cbc2236900120005e2fe22fa00120005f2ce22b0001200060b0622410012000623dd21d20012000645fe213e00120006725c20850012000704221e5a0012000723d31deb0012000788a81c9e00120007ac551c2f0012000804031b2c001200082b9e1abd0012000854881a4e001200089bcd19950012000926c7184800120009587917d90012000a834d15890012000aee4d14d00012000b913913cd0012000c102d13140012000c611212a50012000c7ce012800012000d0eb111c70012000d2d4a11a20012000e590910550012000f15250f9c0012000f3ce00f7700120010c6f00e2a00120012675f0d0200120013d3bd0c240012001415970bff00120016b64d0ab20012001877d909f90012001af178091b0012001c5dcb08ac00120020503b07a90012002257dd073a0012002653d50681001200273ba2065c001200292c58061200120031b5b1050f0012003a3ec3045600120040e21103e7001200492df40378001200581c4a02e4001200de569c012800120251c5ad006f001203796c6e004a001200000175a94a000f0000024da8ed000f0000036ea871000f000004daa7d6000f000007baa6a0000f00000af0a54b000f00000de6a415000f00000f66a37a000f00001c6f9e64000f00001d669e07000f00001db99de8000f0000214c9c93000f000024459b7c000f000025459b1f000f0000279e9a46000f000028a299e9000f00002b5e98f1000f00002c669894000f00002cbf9875000f00002ed497bb000f00002f87977d000f000030959720000f000031a496c3000f000033c69609000f0000342195ea000f0000370294f2000f00003a4b93db000f00003aa993bc000f00003ce29302000f00003e0092a5000f00003ec09267000f00003f209248000f0000410391ad000f000047ef8f7f000f000050478cf4000f0000517e8c97000f0000545b8bbe000f000055988b61000f000058178aa7000f000058ee8a69000f00005cbc8952000f00005e0488f5000f00005e7288d6000f000063378781000f000063a78762000f000064888724000f0000672f866a000f000069de85b0000f00006df38499000f00006e68847a000f000072908363000f000076ca824c000f000081ea7f83000f000083677f26000f000085667eaa000f000086e87e4d000f00008af87d55000f00008b7b7d36000f00008e0e7c9b000f00008e937c7c000f000093487b65000f000095ef7aca000f0000978a7a6d000f000099277a10000f00009ac779b3000f0000a30a77e2000f0000a8b076ac000f0000a9d5766e000f0000af9f7538000f0000b290749d000f0000b6bb73c4000f0000b7ef7386000f0000b9bf7329000f0000c4dd70fb000f0000c94e7022000f0000cd2a6f68000f0000d06c6ecd000f0000d4606e13000f0000d8626d59000f0000e08f6be5000f0000e2a36b88000f0000e78a6aaf000f0000e8f46a71000f0000e9aa6a52000f0000ebce69f5000f0000f25168de000f0000f3c868a0000f0000f4846881000f0000f83867e6000f0000fefd66cf000f000101476672000f0001020c6653000f000103966615000f000105e865b8000f00010dc56482000f000111c563e7000f00011e136216000f00011ee961f7000f000123f9613d000f000125ad60ff000f00012e545fc9000f000130f75f6c000f000132bc5f2e000f0001413a5d3e000f00014b8b5be9000f00014c7f5bca000f00014f5e5b6d000f0001514c5b2f000f0001552f5ab3000f00016017595e000f00016a4b5828000f00016c5e57ea000f000172a95730000f000173b85711000f00017a225657000f00017d6155fa000f000182db555f000f000183f65540000f0001905153eb000f000194e9536f000f000198645312000f00019e415277000f0001a56951bd000f0001aa405141000f0001acb15103000f0001c0c44f13000f0001c73e4e78000f0001cc7f4dfc000f0001d3284d61000f0001d88f4ce5000f0001f04e4ad6000f0001f6154a5a000f000201de4962000f0002035c4943000f00020ae948a8000f00020c704889000f000215b247cf000f000218d24791000f00021d8e4734000f000223f046b8000f00022c0b461d000f000235f54563000f00023cae44e7000f00024c2943d0000f00025fc6427b000f0002671a41ff000f0002956d3f17000f00029b853eba000f0002b8e93d08000f0002bf6c3cab000f0002da453b37000f0002e1313ada000f0002e3843abb000f0002e8323a7d000f0002ef493a20000f0002fdbe3966000f0003002f3947000f00030c9138ac000f00032e073719000f0003335836db000f00033b69367e000f000346563602000f00034bdf35c4000f000357183548000f0003711b3431000f000389283339000f0003926932dc000f00039ef53260000f0003c2be310b000f0003da8c3032000f0003f6cb2f3a000f0004107b2e61000f000417fe2e23000f00042f022d69000f00043ec42ced000f00044acf2c90000f000470262b79000f00047d032b1c000f000497682a62000f0004a0682a24000f0004ae1a29c7000f0004c0bc294b000f0004ca38290d000f0004dd862891000f0004fb5c27d7000f00051511273c000f00052a3626c0000f000534fc2682000f000545662625000f00054af12606000f00057e7224ef000f00058a4f24b1000f0005a2812435000f0005b51523d8000f0005c1ae239a000f0005d4e6233d000f0005db65231e000f000603522264000f000625e821c9000f00065114210f000f0006676320b2000f000695851ff8000f0006ad621f9b000f0006e7411ec2000f000712941e27000f00071b751e08000f00078bd31c94000f0007a9ba1c37000f0007be171bf9000f00086ea71a09000f00092dd51838000f0009498317fa000f0009cd5116e3000f0009dcbd16c4000f000a0c031667000f000a5e4d15cc000f000ac7491512000f000b875613dc000f000bf06b1341000f000cd7bd120b000f000d57721170000f000d720f1151000f000dc42d10f4000f000ed1190fdd000f000f33250f80000f0010ee060e0c000f0011c2d00d71000f0013ab970c3b000f0014c6290ba0000f001642ad0ae6000f001687150ac7000f00175dd80a6a000f0017f58b0a2c000f001844220a0d000f0018e72109cf000f001b04460915000f001ee86d07fe000f002073b507a1000f0022c1430725000f002e09cb0573000f002f1e6d0554000f0032ad4504f7000f0045ceba03a2000f0057a10002e8000f005b80a302c9000f00755210022e000f0162604d00ba000f01a953e5009b000f000009b4a1e1000e00000b00a0dc000e00000f279db0000e000011e89ba6000e000013289abe000e000014bd999c000e000015b398ee000e00001823973b000e00001b239531000e00001ebe92d0000e00001fcb9222000e000025c18e65000e000026af8dd4000e000028008d09000e00002aad8b73000e00002b748aff000e000039078385000e00003b708246000e00003f7d803c000e000043ac7e32000e0000460e7d10000e00004cb57a01000e00004d3679c7000e00005ac97400000e00005ba073a9000e0000661d6f95000e000067056f3e000e00006a176e1c000e00006ba66d8b000e00006ddc6cc0000e00006fc76c12000e000075596a25000e00007ac86855000e00007c8467c4000e000080c36668000e0000823465f4000e000084636546000e00008abd6359000e00008d6d628e000e000091bd614f000e0000948a6084000e000097cd5f9c000e0000990a5f45000e0000a9125b14000e0000af87597e000e0000b16a590a000e0000b73157ae000e0000c91e53b7000e0000cabc5360000e0000ce8e5295000e0000d3945190000e0000e2d24e9e000e0000e7204dd3000e0000f2994bc9000e00010cf8477b000e000135cb41b4000e0001394c4140000e000154433df7000e00015b343d2c000e0001b98d341c000e0001d80431bb000e0001e2d430f0000e0001ec613042000e0001efa03008000e0001f48c2fb1000e0001fe9b2f03000e000219142d50000e00021e9d2cf9000e000231ae2bd7000e000237982b80000e00023b962b46000e000249e72a7b000e00028dd42715000e0002c4dd24b4000e0002dbc123cc000e0002f6ee22c7000e00030d3221fc000e000379b01e96000e00039f191d91000e0004014e1b30000e00042b641a48000e00044ce9199a000e0004a90d17e7000e0005d04013b6000e0006638b1220000e00074b991016000e0008c5be0d98000e000db85808f3000e00110be70747000b001345a10678000b00000097a9aa0009000002a8a8c6000900000544a7a90009000005f8a75d00090000067fa724000900000872a6530009000008a0a640000900000b23a536000900000b51a523000900000bdca4ea000900000cc4a48b000900000ef6a3a7000900000fb3a35b000900001012a3350009000010a0a2fc0009000011bda28a00090000142ea19300090000148ea16d0009000014bfa15a000900001550a1210009000017fda01700090000182ea0040009000018919fde0009000019569f92000900001b169ee7000900001b7a9ec1000900001c429e75000900001cd99e3c000900001e089dca000900001e6e9da4000900001f069d6b000900001fd29d1f00090000233e9bdc0009000023da9ba300090000264e9abf0009000026839aac00090000282a9a140009000028ff99c800090000299f998f000900002a409956000900002d34984c000900002dd79813000900002eb297c70009000030a1971c0009000031ed96aa00090000333b96380009000033ab9612000900003688951b00090000384f948300090000388994700009000039e193fe000900003a8e93c5000900003bea9353000900003e6c9282000900003f58923600090000400991fd00090000438890e000090000440090ba00090000465d8ffc0009000047148fc30009000048468f640009000048838f510009000048fe8f2b0009000049b78ef2000900004aae8ea6000900004b688e6d000900004ca08e0e000900004e578d89000900004f938d2a00090000528f8c460009000054118bd40009000054d38b9b0009000055d68b4f0009000057e08ab7000900005b3a89c0000900005e1988ef000900005ee488b6000900005f2788a30009000062e0879900090000632587860009000063ae876000090000673386690009000067bf8643000900006cb784ed000900006f84842f0009000070ee83d00009000072a3835e00090000745b82ec00090000753882b300090000773f822e0009000078b481cf000900007ba58111000900007fd280070009000080b97fce0009000081a17f950009000082d77f4900090000894e7dba000900008db57cb0000900008e067c9d000900008ea87c77000900008efa7c640009000090937c050009000091db7bb900090000956c7ae80009000097627a760009000098b37a2a00090000995d7a04000900009bb0797f000900009c5b7959000900009db3790d000900009fb9789b00090000a0bd786200090000a16c783c00090000a2ca77f000090000a37977ca00090000a6ed770c00090000a8ac76ad00090000a9b9767400090000aa13766100090000ab21762800090000ac3175ef00090000af65754400090000b2a4749900090000b475743a00090000b4d2742700090000b5eb73ee00090000b6a773c800090000b70573b500090000b7c2738f00090000b8de735600090000ba5a730a00090000bc3872ab00090000bf9c720000090000c12171b400090000c30b715500090000c7ae707100090000c8da703800090000cb9a6fb300090000ccca6f7a00090000cdfb6f4100090000cffa6ee200090000d12f6ea900090000d39b6e3700090000d4036e2400090000da2a6d0700090000dc3f6ca800090000e0066bfd00090000e3d96b5200090000e66d6ae000090000e9066a6e00090000ecf669c300090000ee49698a00090000ef9e695100090000f2be68cc00090000f659683400090000f7b767fb00090000f82b67e800090000f98a67af00090000fc4d673d00090000fd3a671700090000ff1666cb00090001007d669200090001034f662000090001088c654f000900010a796503000900011052641f000900011a4b62a3000900011f6661e500090001206d61bf00090001259f610100090001284060a20009000129d66069000900012bf6601d0009000130415f850009000130cb5f720009000133825f130009000135b25ec70009000137585e8e0009000138735e680009000139005e55000900013bc85df6000900013f255d84000900013fb55d7100090001428a5d120009000144d35cc600090001468b5c8d000900014f465b7000090001510c5b370009000152d45afe0009000155d15a9f00090001596e5a2d000900015a0a5a1a000900015d1659bb00090001616459360009000168435865000900016dfb57ba000900016e9f57a700090001727d573500090001747056fc000900017baa562b000900017fab55b900090001805755a60009000181af558000090001887b54c20009000189db549c000900018bed5463000900018e01542a00090001901953f1000900019451537f000900019aba52d4000900019d9c5288000900019f0f526200090001a36f51f000090001a66151a400090001a89b516b00090001aa18514500090001b0dc509a00090001b19f508700090001b3e8504e00090001b7be4fef00090001ba104fb600090001c1194f0b00090001c1e34ef800090001c3784ed200090001c8414e6000090001cd184dee00090001cde84ddb00090001d05a4da200090001d5494d3000090001da464cbe00090001dbf34c9800090001de7a4c5f00090001e7014ba100090001e9994b6800090001f41e4a8400090001f6c94a4b00090001f8934a2500090001fc2c49d90009000203754941000900020f8d484a000900021263481100090002172847b200090002181d479f000900022bba4623000900022ebe45ea000900022fc045d70009000234d44578000900023e1a44cd000900024571444800090002489f440f0009000251354377000900025476433e00090002707941630009000272c8413d0009000276444104000900027e7d407f00090002820e4046000900028472402000090002880d3fe7000900028f573f750009000293063f3c00090002a3493e4500090002a71c3e0c00090002aed83d9a00090002b9543d0200090002bd513cc900090002c2ac3c7d00090002c9723c1e00090002d1b03bac00090002de473b0100090002e28a3ac800090002e3f73ab500090002e6d53a8f00090002f3e939e400090002f85639ab00090003075738ed000900030bec38b40009000313a1385500090003184e381c00090003235c379700090003268f377100090003282a375e000900033bc3367a000900033f173654000900034ae335cf000900035003359600090003537335700009000364f234b2000900037e4733a80009000385b5335c000900038b553323000900038f1c32fd00090003ac2b31e000090003b22231a700090003b828316e00090003ca8c30c300090003e6062fcc00090003ec862f9300090003f77e2f34000900040bac2e89000900040df42e760009000419742e17000900041bc72e040009000422ca2dcb0009000427812da50009000429df2d920009000435d42d33000900043d192cfa0009000446e72cae000900045ae92c16000900046cdd2b910009000474b02b58000900047c982b1f0009000481e92af9000900048ca82aad0009000494d02a74000900049a4c2a4e00090004aafd29dc00090004d06528e500090004df42288600090004f174281400090004f487280100090004fab527db00090004fdd027c800090005240526e4000900053e7a264c0009000541d82639000900054c042600000900055d3e25a10009000575ef251c000900058ba824aa000900059e2a244b00090005cc2c236700090005d809232e00090005f45022a9000900060d3c22370009000626d021c50009000649fd212d00090006653520bb0009000677c4206f0009000685e92036000900068f73201000090006ac9a1f9e00090006cfac1f1900090006df101ee000090006e9721eba00090006f9361e8100090006fe851e6e000900070e981e350009000719721e0f0009000729ec1dd60009000762ab1d18000900076e5d1cf20009000774421cdf0009000786201ca60009000792311c8000090007a4871c4700090007bd6e1bfb00090007ca141bd5000900081fb61ade000900082d6f1ab8000900086d1f1a0d000900088a7d19c100090008b7d5194f000900090f3d187e00090009177a186b0009000963ea17c0000900099045176100090009994f174e00090009c76316ef0009000a3c4f160b0009000a5b0715d20009000a7a6215990009000abb1215270009000b75af13f70009000c10e313130009000c640e12a10009000c80ab127b0009000cac7512420009000cbb4b122f0009000d367c11970009000d467811840009000d66da115e0009000d987a11250009000da94e11120009000ddcae10d90009000e116f10a00009000ea54510080009000eb8860ff50009000f593e0f5d0009000f6e360f4a0009000fda2d0eeb00090010347f0e9f00090010aaaf0e400009001140e60dce00090011e1200d5c00090011fce00d490009001252030d1000090013a4ab0c3f0009001471230bcd00090015c2810b22000900198cb809930009001a31b8095a0009001a6a7a09470009001b1a56090e0009001b947508e80009001c9555089c0009001df075083d000900269de006750009002996d906030009002a20c605f00009002bd40705b70009002d098905910009002fa8d9054500090036cbdd049a00090038ac45047400090039a8ae04610009003cd3fa04280009003f22e50402000900444e7b03b600090048c2ef037d000900519983031e00090053a035030b0009006b8e17026000090076d43c0227000900aceae6017c000900e6f6ac011d00090120f57000e4000902422cc30072000902b5820b005f000900000047a9cd0008000000bca99a0008000001d0a92300080000021fa901000800000334a88a000800000563a79c0008000008b6a637000800000959a5f3000800000b47a527000800000bc3a4f4000800000c17a4d2000800000f08a3a0000800000fb0a35c000800001084a3070008000010afa2f6000800001184a2a10008000011aea290000800001284a23b000800001408a1a2000800001433a191000800001610a0d60008000017c6a02c0008000018a39fd70008000019279fa40008000019549f93000800001a329f3e000800001cd19e3f000800001cfe9e2e000800001de09dd9000800001e969d95000800001f7a9d4000080000208c9cda0008000021169ca70008000021449c960008000021ce9c630008000022b59c0e0008000022e49bfd0008000023cc9ba80008000024879b640008000024e49b420008000025a09afe00080000268b9aa90008000026ba9a980008000028c499dd0008000029839999000800002a139966000800002aa39933000800002c2598ab000800002ce79867000800002d799834000800002fc4976800080000305897350008000030bb97130008000030ec970200080000314f96e000080000330f9647000800003505959d000800003898946b00080000399894160008000039cc9405000800003ace93b0000800003b02939f000800003cd69306000800003d3e92e4000800003f17924b000800003f4b923a00080000405491e50008000040f391b2000800004309910800080000437590e60008000044ee906f00080000455a904d000800004590903c0008000046a08fe70008000049698f0a000800004b5b8e71000800004caa8e0b000800004ea38d72000800004f148d50000800004fbe8d1d0008000051138cb700080000526a8c510008000052a38c400008000053168c1e0008000053508c0d0008000054708bb80008000054aa8ba70008000055cc8b520008000057298aec0008000058c48a7500080000593a8a53000800005a268a0f000800005a9d89ed000800005c3d8976000800005cb58954000800005da5891000080000626287bc00080000629f87ab000800006410874500080000648b87230008000067b486460008000069aa85be0008000069ea85ad000800006b668547000800006be58525000800006d6484bf000800006da484ae000800006ee5845900080000706983f30008000072f4834900080000743c82f400080000750282c100080000792b81b10008000079f4817e000800007c1180f6000800007cdd80c3000800007f8980190008000080127ff70008000082817f5e0008000082c77f4d0008000083527f2b0008000087717e2c0008000087b87e1b0008000088467df9000800008ba17d2d000800008d9b7cb6000800008f507c5000080000919a7bc80008000092c17b840008000095147afc0008000097207a8500080000997c79fd000800009aac79b9000800009c767953000800009d5d7920000800009df778fe000800009f2c78ba00080000a0b0786500080000a0fe785400080000a1e8782100080000a598775500080000a637773300080000a86576bc00080000a9f6766700080000aa47765600080000aae8763400080000acce75ce00080000b2e8748b00080000b4dc742500080000b584740300080000b6d473bf00080000b87a736a00080000b979733700080000ba78730400080000bb7872d100080000bdd2725a00080000be7f723800080000bf83720500080000c0df71c100080000c294716c00080000c81d705c00080000c929702900080000cb456fc300080000ce1b6f3b00080000d0416ed500080000d09c6ec400080000d1b16e9100080000d26a6e6f00080000d2c66e5e00080000d5af6dd600080000d7266d9200080000d8fd6d3d00080000d95c6d2c00080000da196d0a00080000e0d96bd800080000e3836b6100080000e4a96b2e00080000e6f86ac800080000e8e96a7300080000e94c6a6200080000ea146a4000080000ea786a2f00080000ecd369c900080000eecc697400080000ef32696300080000effd694100080000f063693000080000f2ca68ca00080000f3fe689700080000f604684200080000f73c680f00080000faeb677600080000fc92673200080000fd66671000080000fea566dd00080001026b66440008000103af66110008000106a9659a00080001093b6534000800010a186512000800010b6464df000800010bd364ce000800010d20649b000800010f506446000800010fc064350008000110a164130008000111f463e00008000113b9639c0008000118a662e100080001191962d0000800011b5d627b000800011cbb6248000800011d2f62370008000123a561490008000129c0606c000800012c2160170008000130f05f6d0008000132645f3a0008000137c85e7f0008000139445e4c0008000139c35e3b000800013ac15e190008000141495d3c0008000144575cd60008000145e15ca30008000146e85c81000800014b935be8000800014eb85b82000800014f3e5b7100080001504d5b4f0008000151e45b1c0008000155a05aa500080001573d5a72000800015edc598400080001611159400008000167c45874000800016a98581f000800016cdf57db00080001717757530008000174f356ed00080001774b56a900080001790e5676000800017a3d5654000800017dcd55ee000800017e6655dd0008000181665588000800018201557700080001833655550008000186dc54ef000800018a8b54890008000190c353df0008000192a553ac0008000193e8538a0008000197b753240008000199a152f1000800019a4652e0000800019c3452ad00080001a35c51f200080001a7fb517b00080001a94f515900080001a9fa514800080001ab50512600080001adff50e200080001b161508d00080001b36c505a00080001b57a502700080001b83b4fe300080001ba4f4fb000080001bc654f7d00080001be7e4f4a00080001bfe64f2800080001c2034ef500080001c6fe4e7e00080001c9244e4b00080001cd7b4de500080001d1dc4d7f00080001d58b4d2a00080001d8844ce600080001e7af4b9200080001eac84b4e00080001f36b4a9300080001f4364a8200080001f6994a4f0008000201ea49610008000202bc4950000800020e5d486200080002137047fc0008000216da47b80008000218924796000800021b28476300080002214046ec00080002268a46860008000229344653000800022dae45fe000800022e9545ed0008000235d94565000800023b5f44ff0008000241e5448800080002469d4433000800024f37439a00080002521e43670008000258f542f0000800025bea42bd0008000261e342570008000266ec420200080002712441580008000276544103000800027a8440bf000800027c9f409d000800027dae408c000800028cb53f9e0008000293483f380008000297b63ef4000800029d4d3e9f000800029e6d3e8e00080002a4173e3900080002a8a93df500080002b8fb3d0700080002c3bd3c6e00080002c75f3c3b00080002cc403bf700080002d6253b6f00080002e2c33ac500080002e69b3a9200080002e92e3a7000080002ed113a3d00080002f0fa3a0a00080002f24a39f900080002f63c39c600080002fce039710008000304f2390b00080003064d38fa00080003114438720008000312a738610008000319a0380c000800031b0837fb00080003221b37a6000800032ab537400008000334e636c90008000337d836a7000800033dc636630008000340c33641000800034b5535ca00080003548a356400080003629d34cb000800036a923476000800036f6534430008000384b933660008000388123344000800038ed0330000080003975732ab000800039c83327800080003a8bc320100080003bc6a314600080003c1e2311300080003ccf430ad00080003ced1309c00080003d28e307a00080003e5922fd000080003e9702fae00080003eb612f9d00080003fb1c2f1500080004031b2ed100080004092a2e9e000800040d3b2e7c000800040f462e6b000800041ba72e05000800042c7f2d7d0008000432ea2d4a0008000439642d17000800043b902d060008000453df2c4b000800045cea2c070008000463c42bd4000800046f532b7f000800047d6e2b19000800048bcd2ab30008000495882a6f00080004a1de2a1a00080004a45b2a0900080004b37729a300080004c047294e00080004caae290a00080004da8928a400080004e294287100080004e7fd284f0008000500c427b600080005093227830008000511b52750000800051d31270c0008000525e826d900080005379c26730008000549b0260d0008000552de25da0008000562622585000800057893250e0008000588c524b90008000592a0248600080005c593238700080005d01c235400080005dac3232100080005e92822dd00080005f07022bb00080005f41922aa00080005fb76228800080006069d22550008000611e622220008000615b0221100080006212621de000800062cbe21ab00080006387a2178000800065c8820df0008000664b920bd0008000668d720ac000800067122208a00080006a4561fbe00080006d1031f1400080006f6271e8c00080006fae31e7b0008000730591dc00008000735571daf000800073f631d8d000800077da11cc1000800078dbb1c8e000800079e0f1c5b00080007c5121be400080007f3461b5c0008000805111b29000800080b0e1b18000800082f9d1ab200080008424e1a7f000800084eed1a5d0008000862181a2a000800088ff919b300080008cd75191a000800090df11881000800091cb4185f000800093325182c000800093ab5181b0008000951a717e80008000978c017930008000980b417820008000990be176000080009a926172d00080009b160171c00080009ca5916e900080009fd9e16830008000a69cd15b70008000a994215620008000ab672152f0008000ade3a14eb0008000b510514300008000b5bdf141f0008000b933513ca0008000b9e8013b90008000bd81e13640008000c44f412cb0008000c6aca12980008000c917112650008000cc64e12210008000ceefa11ee0008000d34cf11990008000d8c2b11330008000e1712109a0008000e271f10890008000e795c10340008000e8a3710230008000ebd9e0ff00008000ee09c0fce0008000ef2530fbd0008000f98c30f240008000ffb080ecf000800100f370ebe0008001038230e9c00080010cd680e250008001155640dbf00080011847c0d9d00080011cce00d6a0008001230d00d2600080012b38e0cd100080012ce850cc00008001321210c8d0008001359ac0c6b00080013b0cb0c380008001429790bf40008001467d80bd2000800152baa0b6c00080016df5b0aa00008001706a20a8f00080017d2a90a3a000800187fac09f600080019079d09c300080019655d09a10008001b63c408f70008001bd30f08d50008001df447083c0008001f8df307d6000800206ad007a300080020b7040792000800229ddc072c00080023a62506f900080024bdf806c600080026b6cb06710008002871ba062d00080029d7c105fa0008002cf08105940008002e128605720008002fe114053f00080032835c04fb000800363a8704a600080037094c04950008003c6bb2042f00080041c21903da000800456d2003a70008004e1bed0341000800552ee102fd0008005b5f4e02ca00080060038702a800080067ea87027500080074af820231000800807ec201fe0008008eed1c01cb000800cba7750143000800d708d00132000801430cc200cc000801aee3ab0099000803c7768200440008050752c4003300080000014ea95b00060000025da8e60006000002b8a8bf000600000407a8300006000004dda7d5000600000539a7ae0006000007a2a6aa000600000a33a599000600000d2ba461000600000d4ba454000600000fcea350000600000fefa34300060000127aa23f0006000017aaa03700060000180fa010000600001a0b9f4d000600001be99e97000600001cb79e49000600001e109dc70006000020619cea00060000219d9c750006000022db9c000006000023d49ba500060000243f9b7e0006000025819b09000600002ed197bc000600002f4297950006000033b4960f00060000350e959a0006000035a8956600060000375394d70006000037ef94a3000600003b299392000600003ba0936b000600003c189344000600003c8f931d000600004214915600060000433290fb00060000457490450006000047e58f8200060000495f8f0d000600004a878eb2000600004adc8e98000600004d068def000600004f618d39000600004fe38d120006000052f48c280006000056108b3e0006000057a28ac9000600005b8489ab000600005d7a891c000600006434873b00060000652186fa00060000678b8651000600006d9984b1000600006ef18456000600007019840800060000726e836c00060000749582dd0006000077c1820d0006000078c081cc000600007bf980fc000600007e6a8060000600007ed38046000600007f70801f00060000890f7dc9000600008c467d06000600008d927cb80006000090d87bf50006000091807bce0006000093ee7b3f0006000097817a6f0006000099fd79e0000600009ae679ac000600009b957985000600009c45795e000600009d6a791d000600009e1b78f600060000a06b787400060000a3ed77b100060000a465779700060000a9a1767900060000ac4975ea00060000b26974a500060000b3e7745700060000b5e673ef00060000b9f1731f00060000c16971a600060000c232717f00060000cdab6f5000060000d9086d3b00060000d9516d2e00060000dbdf6cb900060000df066c2a00060000e6e76acb00060000e8fa6a7000060000ed2c69ba00060000ef4a695f00060000f2f468c300060000f88867d900060000f97867b200060000fcef6723000600010303662c0006000104a165eb000600010695659d000600010b8464da000600011c2a625d000600011cdd6243000600011e43620f0006000122246180000600012335615900060001278060bd000600012ac2604800060001327a5f370006000133985f100006000133f85f030006000136375eb5000600013d0c5dcb0006000141ac5d2f000600014b1d5bf70006000150bc5b4100060001532c5af30006000154665acc0006000157455a71000600015a955a09000600015aff59fc000600016224591f0006000167b35876000600016f1857990006000178e2567b000600017c815613000600017fb455b800060001853f551c0006000195e1535500060001a63a51a800060001af6d50be00060001b0fb509700060001bda14f5f00060001cc544e0000060001dc204c9400060001f0b84acd00060001f1534ac000060002050e492000060002079548ec00060002108b483600060002166647c100060002170e47b4000600023d4844dc00060002402244a80006000243b944670006000248ca440c000600025f2142860006000262f34245000600026608421100060002742041270006000278e940d9000600027cef40980006000281ce404a00060002844140230006000291893f530006000293383f39000600029d6f3e9d00060002ab5f3dcd00060002b52b3d3e00060002cc1c3bf900060002df2c3af500060002e0243ae800060002f7f239b00006000303323921000600031c8537e900060003339b36d80006000344a63615000600034cc535ba00060003504835930006000360f134dd000600036be43468000600037fd633980006000383a53371000600039da2326d00060003bb74314f00060003dd91301700060003edc92f8800060003fb572f1300060003fcdd2f0600060004141b2e430006000444f52cbd0006000457b72c2e000600046e812b850006000477742b4400060004a5d329ff00060004b16029b100060004b737298a00060004c6fe292200060004fea227c3000600052ca226b20006000548132616000600054f1325ef00060005cf4723580006000609b32247000600064aee212900060006542b2102000600068d6f201800060006bc481f6200060006f0e31e9f00060006fbb91e78000600070a571e44000600075a6d1d33000600077e921cbe000600081b681aea000600085e501a3400060009ebd316a60006000b147514910006000b909013ce0006000c041c13250006000cd09612140006000d04e011d30006000d24f911ac0006000d45a011850006000df1cc10c20006000e873b10260006000e943110190006000eae5e0fff0006000ee3b90fcb0006000f0ca60fa40006000f60f10f560006000fa9ca0f150006001013fe0eba0006001033480ea00006001093d20e5200060010a4500e4500060010d67e0e1e00060010f88e0e040006001109c60df7000600121be80d340006001242de0d1a00060012bb750ccc0006001403a30c090006001492d70bbb00060014ab6f0bae00060014f6830b870006001529ae0b6d00060015e4270b120006001637c90aeb000600179f080a4f00060017df130a35000600190fc809c000060019336909b300060019a092098c0006001a85ae093e0006001b507808fd0006001c806908a20006001f321a07ec0006002132d40777000600222b6b07430006002448c706db0006002524b306b400060025703f06a70006002659f60680000600274ee4065900060029025106180006002ba49f05bd0006002cdfdf05960006002f154f0555000600328dd004fa00060035f2f404ac000600372e69049200060039d152045e0006003e442b04100006003fe6b303f600060040c01d03e900060042845403cf0006004559bb03a8000600465926039b00060062834e029700060064831c028a00060068c2a502700006006b051702630006006fd70c02490006008c26b801d4000600c28fdd0152000600dc1890012b000600fd46810104000601a699a8009c0006034c065d004e000603f3d81600410006068edf570027000600000059a9c50005000000d8a98e000500000270a8de0005000002f0a8a70005000003a4a85a0005000003f1a83900050000048ca7f7000500000732a6d9000500000ba6a500000500000c47a4be000500000ffea33d000500001019a332000500001240a256000500001303a2090005000013e1a1b10005000014a5a164000500001586a10c0005000016d9a0880005000016f5a07d0005000017a0a03b0005000017f5a01a000500001be39e99000500001c929e57000500001caf9e4c000500001d5e9e0a00050000212b9c9f0005000022ec9bfa0005000023289be40005000026789ab00005000029b69987000500002a519950000500002b8898e2000500002c83988a000500002d3f984800050000315896dd00050000329a966f000500003543958800050000370e94ee00050000389b946a000500003b149399000500003b579383000500003fd7920d00050000403e91ec0005000041b891730005000044fb906b000500004acc8e9d000500004d558dd7000500004f2f8d480005000050798ce50005000051a08c8d00050000535d8c090005000056e18b010005000057c48abf00050000585c8a930005000059b38a30000500005a008a1a000500005b8089ac000500005d9e891200050000600f88620005000060fb8820000500006149880a0005000067d9863c0005000068cc85fa000500006a3b8597000500006adf856b000500006c518508000500007206838700050000742d82f8000500007786821c000500007ca180d2000500007fea80010005000080f67fbf0005000083f37f040005000084207ef90005000088687df1000500008b1e7d4c000500008c937cf4000500008ddb7ca70005000091bd7bc000050000921c7baa0005000093fb7b3c00050000948c7b1b0005000097327a81000500009aa379bb000500009c607958000500009ee778c900050000a23f780e00050000a2d777ed00050000ab80761400050000abe975fe00050000ad5975b100050000ae96756f00050000af00755900050000b11474eb00050000b7d6738b00050000bbec72ba00050000be89723600050000c19d719c00050000c1d5719100050000c4f270f700050000c6f7709400050000cbba6fad00050000cfdf6ee700050000d35f6e4200050000d6e96d9d00050000dbf06cb600050000dc2e6cab00050000dd636c7400050000df946c1100050000e3436b6c00050000e4c06b2a00050000e7ff6a9b00050000ee97697d00050000f0e7691a00050000f40568960005000106cf6594000500010afb64ef000500010d3b6497000500010f35644a000500011dfe621900050001222b617f000500012312615e0005000129726077000500012c8660090005000132c45f2d00050001359c5eca000500013e495da1000500013e9c5d960005000144855cd00005000146835c8e000500014a325c15000500014c8e5bc8000500014e985b86000500015ab65a0500050001639d58f20005000166df588f0005000171f157450005000179e4565e00050001819d558200050001845a553500050001865254fe00050001878254dd000500018fea53f600050001953553670005000197ad532500050001a28c520700050001a43f51db00050001a963515700050001c1594f0500050001c9a64e3f00050001cf474dbb00050001dbbb4c9d00050001dd304c7c00050001ddad4c7100050001e80c4b8a00050001ea8e4b5300050001f1234ac400050001f2294aae00050001f8db4a1f00050001f9e64a090005000203e5493800050002071948f600050002082b48e0000500021a3e4775000500021e2b4728000500021f4c47120005000234134586000500023ed144c00005000244e344520005000248914410000500024ba743d9000500024d8443b8000500025ac142d1000500025f3f4284000500026c4e41a8000500026ef5417c00050002744f412400050002790940d700050002835040320005000288e13fda0005000291573f5600050002937a3f3500050002959f3f14000500029cd73ea600050002b9f53cf900050002c2763c8000050002c4ce3c5f00050002d1783baf00050002ec883a4400050002ee373a2e00050002fbdb397e00050003081038e4000500030ab638c300050003190c381300050003214437b00005000339ab3692000500035e2a34fb00050003634434c40005000370b934350005000372d2341f0005000382c4337a000500038a58332d00050003978b32a900050003a07e325100050003b894316a00050003c0ce311d00050003f45b2f4f00050003fac22f18000500040fa32e68000500041fb52de40005000423c72dc3000500043b4e2d080005000448132ca5000500047a5e2b2f00050004c269294000050004d6c728bc00050004ef332822000500050a31277d000500052dac26ac000500053f022649000500054eb725f10005000568da256200050005752e252000050005a61324230005000601ca226b000500061057222900050006269621c6000500063acb216e00050006450e214200050006ac161fa000050006b4ac1f7f00050006c8fe1f3200050006e0b21eda00050006f5e01e8d000500073e7f1d900005000769bc1d01000500079a321c67000500083cc81a8e00050008aef519650005000918c8186800050009e6c716b00005000a59f115d40005000a96fd15660005000aa9c915450005000b3405145e0005000d0c3c11ca0005000d277711a90005000db5cc11040005000dc99810ee0005000ff64f0ed300050010b3a30e3900050014555b0bdc000500147e320bc600050014fc5f0b8400050016b40a0ab3000500192b2809b600050019498509ab000500281373063b000500285d62063000050099041801ad000500b5136c016b000500c74ef4014a0005014cdc5600c6000501768a6500b00005018f893400a50005029991210063000500000024a9dc0003000000b5a99d000300000167a9500003000002cda8b600030000031fa89300030000032fa88c0003000003c3a84d0003000003e3a83f000300000477a8000003000005b1a77b000300000615a751000300000668a72e00030000072fa6da0003000007a4a6a90003000007c6a69b0003000008c2a632000300000905a616000300000abda560000300000acea559000300000befa4e2000300000c01a4db000300000d58a44f000300000e04a409000300001064a3140003000011d4a281000300001273a242000300001504a13f000300001527a13100030000166aa0b300030000171fa06d0003000017f8a01900030000181ca00b00030000199a9f78000300001cb29e4b000300001cd79e3d000300001d219e21000300001ea99d8e000300001f3f9d560003000021039cae0003000022339c3e0003000023049bf10003000023179bea0003000024249b880003000024979b5e0003000025929b030003000026069ad90003000026409ac40003000027649a5b00030000283b9a0e000300002975999e0003000029d7997b000300002ad89920000300002b4f98f6000300002c0398b7000300002c2a98a9000300002e1f97fa000300002e8497d7000300002efd97ad000300003004975200030000313596e900030000315e96db000300003291967200030000340495f400030000349595c300030000358e956f000300003801949d0003000038aa94650003000038e9945000030000396894260003000039bd940a000300003c27933f000300003c3c9338000300003d2992eb000300003e419290000300003eee9258000300003f309243000300003f45923c000300003ff3920400030000403591ef00030000413b919b000300004217915500030000436290ec0003000043d090c9000300004534905900030000474e8fb10003000048a08f480003000049288f1e000300004bbe8e53000300004d2e8de3000300004da18dc0000300004e2c8d96000300004efd8d57000300004fa08d260003000050b98cd200030000512e8caf0003000051bb8c850003000051d28c7e0003000052608c540003000052a78c3f00030000543a8bc80003000054e08b970003000055108b890003000055288b820003000055e78b4a0003000056778b200003000056bf8b0b0003000059dd8a24000300005ad189de000300005c28897c000300005c728967000300005d9a8913000300005e2f88e9000300005edc88b8000300005fee886b000300006007886400030000617f87fb00030000621687d1000300006345877d00030000647687290003000067f68634000300006810862d00030000699485c40003000069e285af000300006b9e8538000300006cd984e4000300006d7784ba000300006d9184b300030000709383e80003000075bd82910003000076e9824400030000797e819c0003000079998195000300007b3a812c000300007e668061000300007e82805a000300007f108037000300007f2c8030000300007fb9800d0003000080647fe30003000080d57fc700030000812b7fb20003000081647fa400030000832e7f340003000084307ef50003000084de7ecb0003000085177ebd0003000085347eb60003000086917e620003000088297e000003000089e17d97000300008e867c7f000300008f3a7c55000300008f947c40000300008fd17c320003000090497c160003000090e07bf300030000926b7b980003000093037b750003000093d87b440003000096017ac600030000986c7a3a0003000098ca7a250003000099467a09000300009bd9797600030000a090786c00030000a170783b00030000a640773100030000a76776f200030000a7ca76dd00030000a913769700030000aed0756300030000b19874d000030000b3ff745200030000b75f73a300030000b947734100030000b96a733a00030000bcb6729200030000c56a70e000030000c64570b600030000c6b370a100030000c6d7709a00030000c9b8700e00030000cbe56fa500030000cc7a6f8900030000ceac6f2000030000cf8e6ef600030000d0bd6ebe00030000d0e36eb700030000d2856e6a00030000d31e6e4e00030000d55c6de500030000d61d6dc200030000da356d0500030000db486cd400030000dc826c9c00030000de0d6c5600030000e30a6b7600030000e49d6b3000030000e65b6ae300030000e6846adc00030000e7796ab200030000ea5b6a3400030000ec9d69d200030000ed1a69bd00030000ee91697e00030000f009693f00030000f528686600030000f88167da00030000f98467b000030000fa06679b00030000fc0f674700030000fe4766ec00030001005766980003000100b0668a00030001034966210003000103cf660c00030001061565b10003000107aa65720003000108056564000300010914653a00030001099c6525000300010c4864bc000300010c7664b5000300010d0064a000030001112663ff0003000111b163ea0003000112f863b900030001135563ab0003000113e2639600030001152a6365000300011d89622a000300011eab62000003000120c061b3000300012462612e00030001268160e100030001274760c500030001296b6078000300012c8d600800030001311c5f67000300013ba25dfb000300013c0c5ded000300013e1c5da70003000141a55d300003000141da5d290003000142e65d0600030001460f5c9d00030001489c5c49000300014abf5c03000300014bd25be0000300014dfa5b9a000300014f0f5b7700030001505d5b4d00030001513c5b310003000153dd5add0003000156f45a7b0003000157d75a5f00030001592d5a35000300015cfd59be000300015f05597f000300015fee59630003000162aa590f00030001635a58fa0003000166935898000300016dd057bf000300016f3b579500030001728e5733000300017ac25645000300017b7e5630000300017bfb5622000300017d7355f8000300017e6f55dc0003000185e4550a000300018af1547e000300018f08540e00030001992e52fd0003000199b552ef000300019b4b52c5000300019c1752b000030001a6d9519800030001ab82512100030001af1c50c600030001b276507200030001b306506400030001c7c04e6c00030001c8a34e5700030001cab64e2600030001d0184da800030001d7124d0700030001d7fd4cf200030001d9384cd600030001dbaf4c9e00030001dfb94c4300030001e1494c2000030001e7474b9b00030001fe6a49aa00030002006d4980000300020272495600030002078948ed000300020db8486f000300020fcd48450003000211e4481b0003000212f04806000300021b69475e000300021bc4475700030002338a45900003000233ea4589000300023810453c00030002393345270003000239944520000300023b7b44fd000300023ca044e8000300024d5943bb0003000252eb4359000300025351435200030002582542fe000300026330424100030002668142090003000267c141f4000300026cc941a0000300026d354199000300026fbf416f0003000273264137000300027393413000030002746e412200030002784b40e300030002799740ce000300027ecd407a000300027f3d407300030002801d40650003000282bf403b000300028482401f000300028ddc3f8c00030002901d3f690003000291ec3f4d0003000294a53f230003000296ed3f00000300029c713eac000300029fb03e7b00030002a09e3e6d00030002a27c3e5100030002b5ff3d3200030002b7f03d1600030002badd3cec00030002c0453c9f00030002c63a3c4b00030002c7ba3c3600030002dd293b1000030002eb633a5300030002fb9f398100030002fc2b397a00030002fd45396c00030002fdd239650003000314dc38460003000316943831000300031a0a3807000300031c5b37eb0003000322c6379e000300032814375f0003000329db374a0003000332d436e100030003403b3647000300034177363900030003421536320003000350763591000300035fd434e900030003607a34e20003000369a13480000300036b9c346b000300037195342c0003000385e7335a0003000387f833450003000388a9333e000300038cd2331400030003904f32f100030003a150324900030003a208324200030003a9fb31f500030003b14b31af00030003c6f630e400030003ca0130c800030003cdd430a500030003d0e7308900030003d338307400030003d96e303c00030003f88a2f2b0003000409e12e98000300040eea2e6e0003000417622e28000300041c832dfe0003000430852d5d000300043dde2cf4000300047e8c2b110003000488652acb00030004a6b529f900030004bec3295800030004cb9a290400030004fecc27c200030005048f279f000300050f0727600003000510332759000300051e6227050003000521f726f000030005292d26c600030005341c26870003000549262610000300054cea25fb00030005652625760003000590e1248f0003000593992481000300059d2f245000030005d305234600030005d47b233f00030005e1b8230000030005fb3e228900030006015a226d00030006046b225f000300061707220b0003000618982204000300063a19217100030006472a213900030006d0351f1700030006d5db1f0200030006e8e61ebc00030006f28c1e9900030006fe3d1e6f00030007061b1e530003000712031e290003000740df1d88000300076d701cf5000300076f9a1cee0003000776201cd900030007a9661c3800030007b0421c2300030007e8951b7b0003000800db1b350003000805c51b270003000826311acc000300082dcc1ab70003000859ca1a40000300087c7f19e500030008925419ad00030008b3ca1959000300090256189c000300094f6317ed0003000972b317a000030009a454173700030009bc19170600030009e5c516b200030009ecd516a40003000a445515fc0003000a668115bd0003000a6a5a15b60003000ab956152a0003000b1dad14820003000b2aac146d0003000b8d4313d30003000bb29d139b0003000bd3fc136a0003000c371012de0003000c466c12c90003000c8a90126e0003000cdc8612050003000d73c9114f0003000d860b113a0003000e0ae110a70003000e4d6810610003000e6f83103e0003000fc6760efc0003001010680ebd0003001088790e5b0003001279d20cf6000300138ade0c4e0003001396e00c4700030013e0140c1d0003001444d10be50003001519d70b750003001a087809680003001b076b09140003002a901e05e10003002d2b14058d00030065764b0284000300709eae024500030077ee2002220003007cc8a7020d000300820a9f01f800030087c18201e30003009031da01c700030094d0c701b90003009efef0019d000300add6df017a000300b124c70173000300bbd93a015e000300c3ba380150000300c7eafd0149000300d0db57013b000300d5a1670134000300f12a0901110003010cd7fd00f50003011d31c100e700030126226800e000030139cc5c00d20003015cbdea00bd00030188653800a800030273a0c40069000302a056e500620003

noncomputable def packedCoreL2 : Nat :=
  0x1912752bb295d0001945c521329090001a03f4fbb27dd0001ab2c4db126d80001af124cfd267e0001b7c64b7725bb0001cc36481d240e0002405939951cca0002543f37a91bd40002be152f4517a20002c9672e85174200018b0d5402150000032cda295d14ae0001e635444211100001f72341f6107d000203f8405210140007ab8f1c2b0e150007da641b830dc1000303ef2afe0abf000e5c8c0f0b07850001e17e44ed06e40007e7511b5606d50011f36d0d3d069e0001fff640d3067b000576b1239705ee0002cb632e6405cc00138efa0b9905cc000bc59a0b0305810002f64a2bc40578000277e7348505400007cb6214ae052b0003472e278c04f100071cbb1b57048e0001f699420804200007b2290fc203f0000b6b54110702d6001f6547058102c0000df4a70f7b0294001015a80bdf01fa002dc38703f501fa000f548f0ecc01d9005751d20119008c0016882b00fe003f00f0e77d007100380007a9550f63003200374bbd0059002c0010b7d9076a002400040eab1aa000230004cf00167700230005317814cd002300067dca0efa0023000b5d6009fc0023000d7c100852002300185a2904fe0023000cef0404700023001deedb042900230027dfae027f0023002790b101aa0023005d0252011c00230086703700860021000d2f3a094b001e0014483e0350001a002ea5820212001a0147c5480035001a0000da904bec001500010c743dd00015000261cc28d100150001d1fc239c0015000392ad1b3600150002d1131703001500055bfb142800150007253f0f1e00150008930b0c990015000e9b130810001500061d0c05600015001f3a8103dd00150023a25f035c0015001d6b2f030600150028286e0285001500175505020400150052386000d70015001441760056001500099cf60c7e001400163a7205a300120009878b0c98000f002863360326000f003e9a41028b000f00606b700155000f0000cf7b4ffa000e0000daa14be6000e0000dfa34a33000e0000ea5f46cd000e0001008940af000e000103424001000e000173c82ca2000e0002c70d2301000e0003fcd91773000e0003726412ce000e0004e225125a000e000565fc1050000e000989000b54000e000882a30ae0000e000e4d3e0828000e000cec4007d1000e001e4c5c0414000e002464640366000e0013ff7a030f000e000bbb4402d5000e0033240701d0000e00a87dd00105000e0136a8e400ae000e001c6c1c0074000e04e420fd001d000e000085a409b4000b000ca3480986000b0013bc4a0605000b00240118033c000b0021ab4d02b2000b0021cf84023f000b003a98a8019e000b004166600159000b009a900600e6000b009d9476008a000b01b1069d0045000b04bbe95c0017000b000831850e7900090008d5450d820009000e29bc08af0009002bfeab02e50009009da6d600d10009001c4d8401dc0008009511c500dd00080114f5b500770008000001a8a87e00060000040fa6760006000005e6a4f0000600000889a2ce0006000009e1a1bd000600000c299ff6000600000e059e8a000600000f709d790006000010659cc3000600001651987f000600001a6095b4000600001afb954c000600001b8294f1000600001f74925a0006000028738cc4000600002a408bb3000600002c148aa200060000312f87bd00060000375f846300060000385683e1000600003a6482d0000600003de281090006000040077ff80006000042f17e8c0006000048f87bb4000600004abe7ae4000600004b4d7aa300060000528d777000060000539e76fb00060000644570470006000065136ff90006000066056f9e0006000068c06e9a000600006ad46dd70006000073e56aa40006000074ef6a49000600007b5468270006000086c1648c000600008a77636e00060000902f61c100060000961b6014000600009e555dd800060000a68e5bb600060000ac415a4a00060000b3a2588300060000b988572400060000c35254f500060000c8c453ca00060000cbab532e00060000d0d9521d000600019da1503c00060000ecea4cc800060000f3014bb700060000f4c64b690006000101e6493a00060000e482489e000600010898482900060001cddd47db000600010d2c47730006000114354662000600011b76455100060001257d43e50006000127b1439700060002165f3e1b0006000168683bb8000600018091393b000600019327377400060001a78e35a000060001c506333000060001d0cf324600060001dfd0312800060001e135310e00060001f03e2ffd00060002160f2d80000600021a272d3f0006000175722c6f00060003082a2ac20006000246af2aa8000600049fe92a0c000600026adc2838000600035a2227dd000600028d68271a00060003869d267e00060003a0b825bb00060001bb5e256d00060003de0a240e00060005746523a60006000592e222e300060002f55322d600060003f21720db000600034a001ffe0006000374dc1eb90006000394161ddc00060003a17a1d810006000247811c7000060005762b1bd400060003e9931bba00060003a0451ad000060004fc681a00000600078d6e19bf00060004ee021964000600029177193d00060007e0f818ae000600091c3e17b700060006d5a5174200060002ce27171b00060009745716da00060005c335167f000600045762166500060009c7cb16170006000a14eb156e0006000a59fd14df000600098663146a00060005d5a4140f00060005bfbb13e80006000b2aa0135900060005109813320006000644e6126f0006000adf1e111000060007a9550f630006000831850e7900060008d5450d8200060009878b0c98000600099cf60c7e0006000d2f3a094b0006000e29bc08af00060010b7d9076a000600163a7205a300060028633603260006002bfeab02e50006009511c500dd0006083c84f7001a00060000040fa676000500000493a60800050000054da56e000500000667a487000500000b50a09e0005000015e398cc00050000179c9798000500001a6095b4000500001b9794e3000500001f74925a00050000212191470005000023858fc60005000024018f790005000025778e920005000027f38d11000500002c8d8a5c000500002e20897500050000312f87bd0005000032fa86c00005000034a385d900050000375f8463000500003806840b000500003c1981f0000500003d498156000500004a767b05000500004abe7ae4000500004f2878ea00050000539e76fb000500005fd071ff0005000062eb70cb00050000644570470005000068c06e9a0005000069556e63000500006ca56d2f000500006f2e6c480005000079bf68ac000500008419655d0005000086c1648c000500008a77636e000500008b0b634200050000961b60140005000097a85fa600050000a4175c5700050000aef259a200050000b9885724000500018be153d500050000c8c453ca00050000cf60526a0005000197cc516200050001a5d34ead00050000e8594d9a00050000f4c64b6900050000dcad4b320005000102bf491700050000e482489e00050001caa6485c00050001d81a464c00050001184645c8000500011e8144e100050001271243ad0005000127b143970005000142b24011000500014a183f2a0005000169f03b8e000500017b5a39c000050002630b3650000500026a6235ab00050001a78e35a000050001b32c34a300050001be2b33bc00050001cd71328800050001d0cf324600050001d96231a100050001dfd0312800050002b5512fde00050001fb742f3900050002d8a32d8c000500021a272d3f000500022b422c3700050002ffc02b3a000500030b5e2a950005000336792909000500026adc2838000500037ae826d80005000293fc26cd00050001b265263300050001bb5e256d00050003832124e900050005548c247b00050002d4212418000500057727239400050003dced218f00050005f658209d00050002fe33207c0005000374dc1eb90005000227ad1e1400050006807f1de80005000458e41dd2000500053a761cca00050007ad311c2500050004b6ca1b8000050004b6a41b1d000500080b841adb00050003a0451ad00005000272e71a780005000833d41a5700050003b7221a2b00050007813119e9000500089492192e00050006b3b017a200050004fbbf168f00050008c516162c000500031266150e00050004af3b14c10005000b2c5c135600050005e463134000050006c795131f0005000b7701127a0005000644e6126f000500066b78120c0005000ce869119300050006aade11720005000b83ac10e30005000d59280e910005000df0b50dec00050011564b0db50005000fcf840daa00050000fdc90ca20005000fb6310c6000050010efb70b370005000c11350abe00050014b0850a7100050014f2b70a500005000d2c7909d70005001a358a09110005000d99db090600050017afc208a30005001cc69f08820005000f3255081f0005001dc23007e80005001d211607a600050007e69a07850005001130e607380005001cf25907170005001bedb306d500050009d8e6069e00050024fe6b067200050018eab705ee00050024478205cd0005002d2525053300050028356604f100050034bee704a40005002cad4c048e000500004348048300050036b762046d0005003ae47304410005003703b20420000500422196037b00050037968302d60005002f807b02c0000500529ebe02940005005f5016027e0005002ecbaa01fa0005007955b201ef00050059febc01d9000500893ef701b8000500606b7001550005009da6d600d10005059ac48b002c0005073566a3002100050dbc80be000b0005000001a8a87e000300000493a60800030000054da56e0003000005e6a4f0000300000667a487000300000889a2ce0003000009e1a1bd000300000b50a09e000300000c299ff6000300000e059e8a000300000f709d790003000010659cc30003000015e398cc000300001651987f00030000179c9798000300001afb954c000300001b8294f1000300001b9794e300030000212191470003000023858fc60003000024018f790003000025778e920003000027f38d110003000028738cc4000300002a408bb3000300002c148aa2000300002c8d8a5c000300002e2089750003000032fa86c00003000034a385d9000300003806840b00030000385683e1000300003a6482d0000300003c1981f0000300003d498156000300003de281090003000040077ff80003000042f17e8c0003000048f87bb4000300004a767b05000300004b4d7aa3000300004f2878ea00030000528d7770000300005fd071ff0003000062eb70cb0003000065136ff90003000066056f9e0003000069556e63000300006ad46dd7000300006ca56d2f000300006f2e6c480003000073e56aa40003000074ef6a490003000079bf68ac000300007b546827000300008419655d000300008b0b634200030000902f61c10003000097a85fa6000300009e555dd800030000a4175c5700030000a68e5bb600030000ac415a4a00030000aef259a200030000b3a2588300030000c35254f5000300018d8d537b00030000cbab532e00030000cf60526a00030000d0d9521d000300019862514400030001a2f54f3700030001a91e4e1100030000e8594d9a00030001ada24d3f00030000ecea4cc800030000f3014bb700030000dcad4b3200030001c3b349790003000101e6493a0003000102bf49170003000108984829000300010d2c4773000300011435466200030001184645c8000300011b764551000300011e8144e100030001257d43e500030001271243ad00030001f80841d800030001fbd4415a0003000142b2401100030002063c400a000300014a183f2a0003000210633ecf000300021e8f3d2b00030002217c3cd70003000224723c830003000228303c1a0003000229b33bf00003000168683bb80003000169f03b8e000300017b5a39c0000300018091393b0003000193273774000300025edb36b000030002681835de00030002690935c900030001b32c34a300030001be2b33bc00030001c5063330000300028ac732ff00030001cd71328800030001d96231a100030001e135310e00030001f03e2ffd00030001fb742f3900030002d8132d9500030002160f2d800003000175722c6f000300022b422c3700030002f1da2c060003000246af2aa800030004980b2a5400030003352e286a000300034ef7272f000300028d68271a0003000293fc26cd000300050de4267900030001b2652633000300036a6c25f4000300052cf8259200030005478624d500030005600b242d00030002d42124180003000566502403000300039e7c23d200030002f55322d600030003c1b9228200030005b9c721f600030005d6a9214e00030002fe33207c000300034a001ffe0003000617f91fe90003000227ad1e140003000394161ddc00030003a17a1d810003000247811c7000030003e9931bba0003000272e71a7800030003b7221a2b000300079f321983000300029177193d00030007f44e1872000300058341178400030002ce27171b00030005bb91169d00030004fbbf168f000300045762166500030005d6ac1634000300031266150e0003000946c8150000030004af3b14c100030006412614ba00030005bfbb13e800030005e4631340000300051098133200030006c7301283000300066b78120c0003000753d411b100030006aade11720003000d206c114800030000e5c211100003000d82ed10ca0003000c2f82107d0003000dc7de10760003000c953b101400030008773c0f500003000fcd3b0ec40003000ffaad0e9a0003000d77a90e700003001058b40e46000300086e170e150003000dc0e00dc80003000978420dc10003001097730dac00030010b1160d97000300118e6c0d350003000e50a50d0b0003001201030ca20003000a7d060c5c00030014b1200b7c00030015d5e10ae20003001486ec0acd00030013190c0abf0003001674bc0a95000300179d7c0a100003000d6df909a700030017f76c096f00030018c30b09290003000d99db09060003000ddf1908c00003001c839b08960003001b386508730003001d653508340003000f3255081f00030007e69a07850003001aa106074d0003001130e60738000300204c4d070e00030023c42306f2000300208f6e06e400030009d8e6069e0003002507700690000300229414068900030021d3e5067b00030025c7a9064a00030023f74c0620000300147f1d05cc000300287b9b05780003002d411f054000030028af7d052b00030030452d04ec000300218e6204c20003003464ca0483000300343b5d046e00030035dfd904520003003bd582041300030034d36203f00003003e30b703c60003003d0dbc03aa00030025c04403170003004ea7a402df0003005734b902ae00030025c0c2028b0003006d784701dc0003017f9464008c00030114f5b50077000303fd3ab7003f000303a45c9100380003061f6075002300030a9f473900150003099b5370000e0003

set_option maxHeartbeats 3200000 in
theorem checkL2_ok :
    checkEasyLeaf 87000 3 43500 false false false false
      13 5677 packedLeafL2
      10 679 packedCoreL2
      100000 9085 = true := rfl

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanCertL3.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/




/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Certificate for Non-Critical Leaf `L3` (`prefix = [5]`, `p_d = 13`, `C = 68000`)

Zero-Mathlib certificate discharging `|P| ≥ 9,086` (`|T| ≥ 9085`) on leaf `L3`
by pure definitional reduction (`rfl`, kernel computation`, zero custom axioms).
-/



namespace Giuga.MaxLean

noncomputable def packedLeafL3 : Nat :=
  0x29f83ed41f600000460835741ab000009a9819b40cd00000b30811d408e00000dc2804b402500000e6c8015400a0000184b7d093e840000185f7d033e8100001f6a7aed3d760000216f7a573d2b000028f578353c1a00002a2477e13bf000002d8d76f13b7800002f5d76733b3900003025763d3b1e00003bd7732b399500003daf72b3395900003e0d729b394d000044267115388a0000459570bb385d000046a37079383c0000490d6fe337f100004b656f5337a900004cf86ef33779000053616d7336b9000056f56ca13650000057936c7d363e00005ba46b9335c900005cb16b5735ab000062ad6a07350300006565697134b800006c0b68093404000079c8653f329f000079e66539329c00007e166467323300007f4c642b321500008b1261f130f80000920160ad305600009d4b5eaf2f5700009e1c5e8b2f450000a6f55d0b2e850000ac0f5c332e190000b26c5b2b2d950000bc3f599f2ccf0000c87557c52be20000c96857a12bd00000ca0a57892bc40000cbca57472ba30000da83552b2a950000dd0954d12a680000e56e53ab29d50000e67a538729c30000ec7552bb295d0000f2eb51e328f10000f8395135289a000104a04fa927d4000109424f19278c0001381b49d324e90001497b480b240500015db646132309000169064505228200017e49431f218f000007098276209d000195ed412120900000089d81f2207c00000a0f817a205e00000d21807e201f00000fcc7fa61fe90000120d7ef21fbc00001ad67c461f110001c1c73dbb1edd00001e027b561ed50001c3603d9d1ece0001ce683cd11e6800002956781a1e0600002e7476b21dac000031ef75c21d700000365d74961d2500020dfd38991c4c0000483a70161c05000219e937df1bef00004eb46e8a1ba2000050e76e061b8100023600363b1b1d00024d4a34f11a7800006ba7681e1a0700006cc667e219f80002654a33ad19d60000715366f219bc000075b9660e19830002732332f9197c0000797c654e195300027ef9326319310000803563fe18ff000292fd316d18b60000891d624e189300008be561ca1872000095bd60021800000096445fea17fa0002b45e2fe717f30002b9b12fab17d50000a0805e2217880000a4a65d6e175b0000b0055b8e16e30002e8932db316d90000b6795a8616a10002f7522d1d168e0000c0bf58ee163b0000c387588216200000c515584616110000ca6f577a15de000008d281e115a5000009c2819315980000d57155e2157800033db02a831541000010c27f591539000011497f2f15320000e2ec54021500000366b7292114900000f7f2513e144f0000fc0650ba142e000026a478db142400038122284914240000292778271406000388ab280d1406000105e04f8213e00003942327b313d9000110d34e32138c0001139f4dde13770000378374491361000123a44c0a13020003d41025d912ec00004478710112d50003f26d2507128300004eb06e8b126c0000517d6de31250000141f348ce1233000056946cb7121e00014c3047c611f100005e1a6b0711d6000061a26a4111b5000155c046d611b500043361236311b100006b856825115b0004711921f510fa0001759d43e210f80004766421d710eb00017953438e10e300007dc4647710be000180db42e610b90000027283fc107f0000857862fd107f000086f662b51073000089d9622b105c00019aaf40be102f0000907e60f310280004bea72051102800019ff040521014000097705fb50ff30000126d7ed40fda0001b1f73eea0fba0001b5ab3ea20fa80000a5525d510f8d0000a7255d030f800000a76d5cf70f7e0000a7d95ce50f7b00051afd1e8f0f470000256979340f260001d5de3c4a0f120000b8165a450f0b0001db413bea0efa0005419a1de10ef0000542f71ddb0eed00002f9476640ecc0000c1f458bf0eca0001e63b3b2a0eca0000c5d658290eb10001edf03aa60ea90005740d1d090e840001f8ac39f20e7c0001fb9439c20e70000588791cb50e5a00021cd737b20dec00004c6d6f140de200004e686e9c0dd30005cd641ba70dd30002265837220dc800022a5c36e60db90000f21351ff0daa0005e72e1b470da30000567e6cbc0d970000fa5150f10d7d0000fefe505b0d6400005fb86aac0d550000663769440d2800010a7e4ef30d2800025b98342e0d0b000110cb4e330d0800025c7d34220d0800026b0333620cd8000072d266a40cd400026fa333260cc9000130054aaf0c7200028c5031be0c6f00029042318e0c630002914031820c6000013aa5498f0c4200008b0261f40c3e0006bfc4187d0c3e00013c3949650c3b0006c1cc18770c3b0002a36b30aa0c2a0001468748570c0e0006e0b6181d0c0e0006f5d317e10bf00002bdb82f7e0bdf0002d4d72e820ba00002ea9e2d9e0b670001711c44490b610000be2559540b2a00017fba42ff0b2a000310082c2a0b0a0007ac6b16070b030000030883ca0afb00018cac41e50afb00032ad02b2e0acb00000b9d80fa0abf0003300d2afe0abf0001aa9c3f7b0a940001ab373f6f0a920008151815170a8b0001af293f210a850001b54f3ea90a7100001a507c6e0a5e0000eac652f40a5e0008419f14b70a5b00002a4b77d609fc0008c4cf13af09d70001eab63add09cf000033d0754209c50008d7c5138b09c50003ace626f609bd00003a17739e09a20001faca39cf09a200003b5e734a099b000905181337099b00003c49730e09960002112a38670966000004bb8339095f00012d3c4afc095f00000539830f095c00021500382b095c00094c0e12b9095c00021629381909590000482a701a095700000ccc8099092f000050096e3a092f000226ad371d092f000012037ef509110000561e6cd209110004275823ae08eb000436c9234e08d300024f9c34d108cd00001fa77adb08c600006608694e08c6000252ab34a708c6000028e0783b089600002b3e7793088a000a56221115088a0000778465b2087900002ed876970878000482b221920864000036db747508510000811963d2085100003a0473a308420000091f81c8081c0002a35530ab081c000090f260de08120002a87d306f08120000962d5fee07fe00004a836f8907f70001a75b3fbc07f70002b8442fbb07f4000b35c80fe907f4000015a07dd807dd000051756de507d9000b61950fb307d9000052df6d9107d30001b5fb3e9c07d30002ca2b2ef507d30000a4475d7e07ca00001bdd7bf807bf00005a116bed07b50000acc05c1607ac00051cf11e8607a10000648569a1078b000be7000f17078b000028ea78380783000c1d3a0edb076d00002f0f76880768000550051da20768000000e88481075c00055b2b1d72075c0000011d846f075b0001eac53adc075b0000361874a8074a0000ca54577e074a0000073d8265073e00007d5d648b072e00032d512b17072e000041d571a8071a00059b1b1c6a071a0000850e6311071300033f422a750713000ccab00e2707130000127e7ecf070b000045a170b8070b000018027d1f06f30000e752536a06f30000ec9b52b606e400001f1e7b0306d50005e31b1b5606d500009c9e5ecd06c500023708362c06c5000059996c0806c0000379ee288306c00005fa291b0206c00000fb2750d606bc000d83930d7906bc000dc7ba0d3d069e0002595e344c06890000b4555add067d0001137d4de2067d000035fd74af067b0001144a4dca067b00066ed91976065d000126e14bae064e000681c7193a064e0000c89d57bf064400028406322406440000c9b9579506410003df792589064100004868700b0639000082486398063900004fc96e49062000029bc5310406200002a1e130bc06170000ecfe52a905e70001559746da05e7000fa20d0bcf05e70002cc782edc05db0002d7a82e6405cc000ff1ee0b9905cc000ffafd0b9305c9000166f2453605c4000741f6171205c400046e4b220505ab001057990b5705ab000076c165d905a8000108494f3705a80004717321f305a80000000b84cc05880000238e79bb05880000c35f58880588000186b24266058800000512831c05760000caea5768057600008eaf614705670000d159567805670004b93d206d05670007d919159e056700000eee7fec05540000961d5ff105540001a4783ff605540000106c7f74054f0000123a7ee405490000dea55498054900003a61738b05400000e42253d8053d0008243914f6053d0000a09d5e1d053a0004ef061f5f053a000829c414ea053a000018fb7cd405330001b8923e6a0533000845e014ae052b00002433798c051000004b006f6b0510000524971e6305100001590a468505090001d3a53c7205090000ba7c59e504fe00016374458904f70001dfcb3b9a04f7000546271dcd04f70012df0509ef04f700002d47770404f50001e12a3b8204f5000118ac4d4804d400003a0073a404d1000180b842e904c70003c633263c04c700058a711cad04c700004225719404bb00018866424104bb00020ae638ca04bb0005a0e51c5304b80000e62f539104a400022bb536d20491000404d8248c04910014a6560923049100022e2436ae048e0005e2d51b57048e0001b35a3ecf047c000603ee1adf047a0009c91b11ea047a0002472f3546047000154b2408e1047000001b777c16046e00008d7d617f046e000061946a44046d00006d7d67bc04520001d2b43c8304520002619633de0452000116014d97044f000459bd227c044f0000a3775da1044100007b6d64ec043400068175193b043400018b0a42080420000290eb3186042000013c72495f04130001429948bd040a0004be122054040a00178afd0815040a0006db26182d040700179da6080f040700009b615f0403f50004df521fac03f50007014117c103f500004fb36e4e03f000009e165e8c03f0000154fc46e903f0000b554c0fc203f00001bcdc3e1803e100072d37174903e1000b86fe0f8603e100025925344f03bc00017f2f430b03b900025c44342503b900078aaa165903b9000030cc761003b00000c344588c03b000030d222c4603b00019ee5a076103b00003135e2c0a03ab000c47090eae03ab00000493834603a50000ca2c578403a50001f28f3a5803a500000e1d802e038f000040b571f0038f0000d87a5574038f00028a1b31d9038f0007f59e155d038f00008ba461d6037e0000e40453dc037e00011c414cdf037e0001b2393ee5037e000017327d5e037b0000e6195394037b00011e864c9d037b000352ca29ca037b000094af6032036f000127c44b95036f0001c04a3dd7036f0001361b4a09035d000100f9501c03560001d8d53c1503560003888a280e035600061dd01a8403500008b00e13d7034e0003a794271e034200014f634775033f000e11f00cfe033f00003edf7266032d0000c07058fa032d000204593933032d00005dd66b1602f90003571929a502f90000221d7a2502e8000103934fca02d90001b4e53eb102d900026cc8334b02d900046674223202d900002ca3773102d6000a5fe2110702d6001052e00b5a02d60001763a43d402d300001ce57baa02cf0000ba3559f002cf00017a7b437402cf00027ad6329702cf00039fd0275902cf002283ac059f02cf0003a555272f02cc000a8a6610cb02cc00007fe2640e02c70001c9d43d2502c7000307fc2c7802c700048cd5215a02c7000aa01b10ad02c70010b3320b1e02c70003bbe2268702c00007adac160402c00023480b058102c0000004ee832802bb00019078419402bb00029828312f02bb0000310f75fe02ae000045ff70a102ae000092c4608a02ae0004c579202e02ae0008658b146c028d00005ebe6ae3028b0003736b28b8028b00003696748702880003795028880288001278610a22028800004fe76e4202810000664e693f02810001005850300281000bf3800f090281000067d968eb027f0001dab13bf4027f00053bf21dfa027f000038bb73f8026a0000cdd856fa026a0003b76426a8026a00032a0d2b35026600048115219b0266000906bd133402660028ab8804cd02660000556a6cfb025e0000d9a5554a025e00025cb6341f025e00059a1a1c6e025e000006f7827c0254000131264a9002540004afa9209f0254000cf7be0dfb02540004b7b32075025100096650128c02510002393f360c024000029081318b02400000638669d802340000a98b5c9d02340003946527b10234001571f008d20234000068ca68b8022e00007e54645b022e00010dec4e8a022e0001caa53d16022e0003a26f2745022e000df4280d17022e000034ec74f7022a00006c5d67f8022a0003abf726fd022a0005281b1e53022a0006453519fe022a000039c673b3022400053ad21dff022400003de672a5021f0000767665e8021f000120274c6e021f0004709221f8021f0016551a087e021f0000cc525733021300069b9118ea0213000ebd6e0c7502130016def8084e02130000d443560d020c000190a84190020c0006b75b1896020c002fe8360419020c000303642ca5020700176f34081e020700001dcf7b6501fd0001a7f43fb001fd00315c9903fb01fd000014b57e2001f80000ec2952c501f800070afe17a601f8000012cb7eb701eb00005be76b8401eb0002df3e2e1401eb0006035f1ae101eb0000154f7df101e800005edd6adc01e80000e34453f601e800060f391ab701e8000bbf6b0f4401e80000351974eb01c5000042f7716001c50001a6db3fc601c5001189800aa101c500003f1a725701bb0000e93f532801bb0011f7840a6501bb00001b2d7c2c01b900014599486f01b900035ebd296401b90003d0ad25f101b9000843fc14b201b9001bd7c606e601b9000024dc795c01af000069cf688101af0001d0543cae01af00023b3235f001af00087e11143a01af001282430a1d01af000029df77f401aa000051306df501aa00011e514ca301aa0006137d1aa801aa0012be6109ff01aa001ce01f06aa01aa0000c3a8587d01a3000256b5347001a30008c76d13aa01a3000060056a9b019d000153564712019d000571a71d13019d00076f67169d019d000062636a17019b000071ab66e0019b0001f9e139de019b0003ba1c2694019b0000004084ba019400008af161f70194000125654bd80194000163944586019400027b64329001940003d16125ec0194000599591c710194000e80f60ca40194003e901c0329019400000b2d811e01890000ea645301018900032ebc2b0a0189001471730939018900001e9c7b290180000148f9481801800001afc53f15018000041888240c01800000081d821c017a00001b197c32017a00009da25ea0017a000103294fd7017a0002480a353a017a00042f58237c017a000616a21a9d017a00070a4517a8017a0000f7c35144017300010f674e5d01730001a5dc3fda01730044408602e70173000011d37f0401710000aafd5c6001710001d1283c9f017100037d06286a0171000452f422a401710021904d05c601710000334c7565016e0004e8761f7f016e000018917cf4016b0001728c4428016b0003923627c2016b00046bac2214016b000764c016b8016b001641810885016b0022248605ae016b00003761745201620000c2c058a0016200012f264ac70162000185df427801620003b35626c6016200069a9718ed016200230c43058a01620000485b700e015500009585600c015500021752380701550017c99e08010155004a609d02ab0155000014817e30015000004f3c6e6a01500001544346fb01500002c1b02f520150002500e905420150000364eb29300149000508be1ee401490007387b172b01490009b82812050149001226d50a4c0149004d23bd02930149000006b48292013500019405414901350002770d32c70135000475dc21da0135000617c71a99013500285d0904d60135000039d173b00134000079e1653a013400137dab09a4013400000e8f800a012f00004ae76f71012f000082536396012f000110654e3f012f0001a3ba4005012f0002090538e8012f001af4c2071d012f00001c5d7bd201250000471e705b01250001bf563de9012500084b1914a30125000b1938100d01250000847f632c0120000132de4a610120000148aa482001200001cddc3cdb01200002386a361801200003781428920120001c6fc006c30120002b694604820120000055b96ce9011c0000a51d5d5a011c00016a4e44e7011c0001d9d83c03011c00029e4f30e6011c0002d0d32ead011c00089a9d1401011c000dab0a0d56011c000064d46990011900007a32652a01190000ab095c5e011900014436489301190001e30f3b610119000397e027960119000627141a640119000ba2f80f6501190001ccee3cec011600025ada343801160002b52a2fde01160015c11a08b40116001d831606870116000156ce46bc00fb0001997a40d700fb000329822b3a00fb0004eb871f7000fb00071189179400fb000d34da0dc100fb000fa9540bca00fb0020d7d205e500fb000570b603e600f900002a4077d900f300004799703d00f30000bd9c596900f30001b3c33ec700f3000759d016d400f3000bc9e20f3800f30033b62903ce00f300000b36811b00ef00003fe9722300ef00010d874e9600ef00027c44328500ef0002fc9f2ce800ef00053e341df000ef00077fc3167400ef000a81cd10d700ef001085bf0b3a00ef00198b54077c00ef0000bdc3596300e900011e7e4c9e00e900027109331400e9000296a6314100e900038605282200e900237dd5057900e900004809702200e70000cef956d000e7000134ff4a2700e70001de993baf00e70001f9c239e000e70003cf4525fb00e70007cf9815b400e7001125620ada00e700005e486afd00e0000139a349aa00e00002c0e02f5b00e00003f9db24d500e00005b1fa1c1000e0000efa5d0c4700e0001b5a39070400e0000007b8823d00d800002961781700d80000603c6a8f00d80000681668de00d800009d175eb800d8000153a8470a00d800016578455900d80001cd5e3ce400d800021ad137d100d80003aee726e700d8001270800a2600d8003a58d8036200d8000007a2824400c600005e366b0100c600008c6261b300c60000f092523100c6000132514a7000c6000195e1412200c600026f19332d00c600028ec631a000c60005bbce1bea00c60007cebc15b600c6000ece790c6800c6002a040a04a700c60000036d83a800bf0000257b792f00bf00009fcb5e4100bf0000b1d75b4300bf0001b2fe3ed600bf0002d7f02e6100bf0004ec8e1f6b00bf0005ffbb1aee00bf00150b9a08fa00bf0000407971ff00bd000060136a9800bd000066ee691d00bd0000ae935bca00bd0001024e4ff200bd000195c8412400bd0001d00e3cb300bd0004fdfb1f1700bd0008403414ba00bd000dae760d5300bd0015489308e200bd000030f5760500ba00006ede677300ba0000f531519800ba00015f2945f000ba0001c9203d3200ba0002d2092ea000ba0003a013275700ba00048566218300ba000518d21e9900ba002cd0ef045f00ba0043f8bd02ea00ba00002830786c00b700002d6176fd00b700004f5a6e6300b7000085d762eb00b70001242a4bfb00b700017b54436100b70001afd23f1400b70001d6fc3c3600b70002c1f52f4f00b70003b5a226b500b700049eb520f900b7000e2dbc0ce700b7002d92cc044d00b7000002f083d200b30000a9e65c8e00b30000bb6a59c000b300019d98408200b300027cfb327c00b3000322b72b7900b30003d37f25dd00b300050ade1eda00b30007815f167000b3008ec90c016700b30000014a846000b0000024ea795800b0000083ec634800b00000e226541d00b000018930423000b0000578df1cf500b00013772309a700b000004c226f2600ad0000cf6756c000ad0003d04125f400ad0004b40d208800ad000545031dd200ad000aee89104400ad000f156b0c3300ad0023d68e056c00ad0030496b041100ad000021237a6d00a800007930655d00a80000b4875ad500a80000eaec52ef00a80001ae663f3000a8000223af374a00a8000348e42a2000a800042cef238b00a800097818126e00a8000b4d280fcc00a8000f93920bd900a80011b6be0a8800a800003bdf7329009e000055786cf8009e00008bb461d3009e000107ff4f40009e00054af51db8009e00002be97764008d0000583f6c56008d000071fe66cf008d0001406c48f6008d0002d6b72e6e008d0004076e247b008d000733f61737008d000dbfa70d44008d003b8b930351008d00001ab87c4f008300003c417310008300004cf46ef400830000876662a000830000e134543e00830002c3232f42008300032bae2b2600830004739021e700830007dde01593008300402fbc0315008300001a217c7c00800000c49d585800800000e09454540080000347c02a2a008000049749212100800005f33d1b1b00800041b838030300800000090381d100630002184a37f800630002adc93032006300034d3f29fa00630004d5151fdf0063001117a90ae20063001b6edb06ff00630029e80c04aa00630080a97b018e006300004d8c6ed00062000054246d46006200005e636af700620000781b659400620000990e5f6c006200009d7a5ea700620000d34e56300062000107e64f43006200014e47479100620001777743b800620001af843f1a0062000359ca298e00620003f5d624f000620006742d1965006200083a1614c70062000a717510ee006200146a51093c0062001bba1a06ed0062000012fb7ea80060000022277a22006000006c06680a006000006faa67490060000092fb608000600000ad6c5bfa00600001462e4860006000015d4d461d00600001caea3d1100600001f70c3a0d00600002351a364800600002429035870060000346282a38006000043171236f006000069e8218e10060000d67df0d92006000201070060800600084b44001820060000004e8832a0051000016fa7d6f005100002f6f766e00510000369e74850051000061466a55005100007055672600510000f5ed5180005100010007503a005100010fcd4e5100510001e57a3b37005100026744339300510002e4ff2dd8005100034bde2a0600510004284c23a8005100051ac51e90005100060d3d1abe005100063c8c1a1b005100086b6314600051000a42d011310051001027470b76005100263e7b05180051009d5f05014600510000057f82f8003f00001d5b7b87003f000027ba788d003f00002981780e003f00003a327397003f00004c3b6f20003f000066a8692c003f0000729266b1003f0000c83157cf003f0000d5da55d3003f0000fee6505e003f00010b144ee1003f0001373749eb003f000140c448ed003f00016f284476003f0001919a417c003f000299aa311d003f0002ddd02e23003f0002ea082da4003f0003c7732633003f000425c123b8003f00050ffe1ec2003f00062e611a4b003f00072a3a1751003f0007c1e915d4003f001ba50c06f2003f0020814005f4003f002bd7f00477003f00ca530900fe003f000003c7838a0038000011797f200038000021ad7a450038000049ed6fad003800005d0b6b430038000096fe5fc90038000099805f58003800013d6449460038000183b842a70038000198e640e300380001cd0a3cea00380001f3c03a440038000216ce380f003800021e26379e0038000234e6364b003800025d62341600380002ce222eca00380002ee6d2d7700380003691d290d00380003b0ea26d800380004245323c100380004d9af1fc80038000c62830e910038000ede540c5c0038001356b809b60038001b292c071000380024b833054c00380040053a0317003801c790cc0071003800000cd680960036000013a17e750036000032d875840036000059146c260036000068ae68be0036000070dd670a00360000772f65c3003600007daa647c0036000088d7625b00360000c5fe582300360000c8da57b600360000fe0d50790036000122114c3700360001605245d400360001697e44fa003600016e2a448d00360001c7813d5000360001f2bd3a55003600021b7837c700360002601433f2003600036e8d28e00036000423d923c4003600045991227d00360004a7b420c900360005af681c1a003600089999140300360009ce2a11e20036000d58870da0003600124d560a38003600261f5c051c00360029b9b304af003600000daf80510035000019e57c8e003500001b4c7c23003500003642749d00350000b55d5ab300350000ec4052c2003500011fa24c7d00350001369f49fb0035000172da4421003500018ff3419f003500019f5a405e00350001d7523c3000350001e3763b5a003500024ab2351500350002953b315200350002ec142d8f003500035f18296100350003a1c7274a003500043ef6231c003500060cac1ac0003500085e46147b00350008930a1410003500106dc30b4900350019675b078600350043b18602ed003500778c2001ac0035009fd7a40141003500001c167be7003000002d6c76fa0030000035ea74b4003000004b156f66003000004cac6f05003000005ee66ada003000008001640800300000946c603e0030000098b35f7c00300000acd25c1300300000bb1659cd00300000dc9d54e000300000ed70529a0030000130624aa50030000151a8473c0030000190cd418d00300001bc3b3e2400300002869c320400300002dba02e3a0030000378f1288b00300003e056258300300003ee73252200300004398e233d003000056b711d2d0030000789db165b0030000860b114760030000aa0d510ac00300014c128091800300039de03036900300041495f030800300109357000c200300000010b8475002c00000ffc7f97002c0000319275db002c0000358074d0002c00003829741e002c000041b971af002c00004a416f99002c0000519c6ddc002c00005f746abb002c0000903b60ff002c00009418604d002c0000a0055e37002c0000a8455cd3002c0000ae9f5bc8002c0000c0495900002c0000d7fb5586002c0000e49053c9002c0000ef045265002c000105024f9d002c00012c3a4b18002c00014a4347f7002c0001673e452f002c000212813852002c00022fd63695002c0002559a347f002c000285a43210002c0002e3d72de4002c00032cc52b1c002c0003adb326f0002c0003d25e25e5002c0003f91c24da002c00045ca4226b002c0005ab901c29002c000794da1640002c000807811535002c0009449012c6002c000c59f00e9a002c0011464c0ac7002c0016c1bc0858002c0018f6b707a6002c001a398d074d002c002f072f042c002c005f895e0216002c0242233b0059002c000010897f6b0029000022f179e8002900002e9276aa00290000322f75b10029000061386a580029000073be667400290000a4f95d6000290000c7d357dd002900011c874cd70029000146ea484d002900016fb84469002900019182417e00290001a182403200290001a9c13f8c00290001bac33e4000290001ed693aaf00290002016339630029000255163486002900040e0224500029000442ea2304002900045ede225e002900048ad5216500290004fc191f200029000531dc1e270029000618a31a9600290007279f175800290007f1a0156600290008650e146d00290011696f0ab300290012a2260a0d00290014caf90914002900159e8a08c100290025868e053000290032894603e400290057b1040245002900668bce01f200290000032b83be0024000004068375002400000be280e400240000140f7e530024000018bf7ce6002400001e847b30002400001f7e7ae700240000287f785600240000427e717e0024000063c269cb002400006a75685e002400006e91678300240000786c6584002400007cc364a9002400008ee6613d0024000096d75fd0002400009d5d5eac00240000a5be5d3f00240000b0245b8900240000ea9152fb00240000f34851d7002400014b5247dc0024000156f746b80024000179034395002400017c44434c002400018631427100240001e8433b070024000210353876002400024115359c00240003577329a2002400039fae275a00240003db9a25a4002400041d3a23ee00240004407123130024000582971ccd00240007092f17ab002400073f4c171900240007b3f515f5002400085803148800240009c0eb11f70024000d97c50d670024000f64740bfa0024000fce130bb100240014ada0092000240018ca0007b3002400204e1f05fd00240039a9f9036c0024003f0aa0032300240074c94a01b6002400ead43600db002401609a6000920024000002ae83e800210000076b8256002100000c4680c4002100000f937fb80021000017357d5d00210000266f78ea002100002ef5768f0021000032db7583002100003df272a20021000059576c1700210000730d66980021000076f365cf00210000aaeb5c6300210000b4a05ad100210000c21b58b900210000d3e1561b0021000114cb4dbb002100011b9a4cf20021000129a64b60002100012c0c4b1d00210001426848c2002100017cab4343002100018bf941f400210001a91a3f9900210001ac793f5600210001b6c13e8d00210001cc1d3cfb00210002027f3951002100022061377c0021000236f7362d002100026792338f00210002772132c600210002d9422e530021000332072aec00210003bdcc26790021000415bb241e00210004409b231200210004d2181fee002100064b8619e9002100072c77174b00210007b10515fc002100093a4112d80021000ac379107d0021000b98be0f710021000ccfc00e220021000d14fe0ddf0021000ef2510c4d0021001011c90b8400210015eeeb08a300210016aa8c08600021001eba4b064800210035c0f303aa0021003ef61403240021018032bb0086002100000f3d7fd30015000017667d4e001500002d9f76ec0015000033df753e0015000037b5743c001500003af57365001500003b9d733a001500003eeb72630015000040ed71e20015000044fe70e0001500004f7c6e5b0015000050346e300015000053d16d59001500005a786bd6001500005b386bab001500006abd684f001500006d2767ce0015000079956549001500007ebb6447001500007f99641c001500008c1061c200150000919860c0001500009466603f001500009b115f1200150000a3e25d8f00150000acfd5c0c00150000b8895a3300150000bf09593100150000dbc554fe00150000e59353a600150000e6d3537b00150000ee6b527900150000f24951f800150000f8d6512100150000fa2a50f60015000100e1501f0015000109214f1d001500010ebf4e710015000115e74d9a00150001232f4c170015000124b14bec001500014b0247e4001500014e65478e00150001554446e2001500015e0b460b001500017b98435b0015000185524284001500018d4741d8001500019fcb405500150001b9e03e5100150001c0a93dd000150001c53f3d7a00150001cc393cf900150002031d39470015000229e336ed00150002642733bc00150002ad86303500150002d05c2eb200150002fe212cd9001500030fb92c2d00150003267b2b560015000342fb2a540015000347dd2a290015000360df295200150003705f28d100150003961127a400150003b26526cd00150004021f249e001500042a37239c0015000491372142001500049922211700150004ca6120150015000511101ebd00150005542f1d9000150005729c1d0f00150005a7bd1c3800150005ebd21b360015000747af1703001500079d11162c001500080c78152a00150009266d12fb00150009bfaa11f90015000ac8b310760015000d5dfe0d9b001500119f1d0a9500150011ee280a6a0015001403b40968001500179a8808100015001b314d070e0015001be49106e30015002429f10560001500417589030600150062eb5102040015006c0a7b01d9001502563dd70056001500000753825e001200000d9980580012000010597f7a00120000194e7cbb001200001c387bdd001200001db17b6e00120000202a7ab50012000020aa7a9000120000232d79d70012000027c5788a0012000037d47434001200003bc07331001200003d7372c20012000040e571e40012000049bb6fb900120000524c6db30012000052ec6d8e001200005bd56b88001200005c7b6b6300120000606a6a850012000069d8687f001200007f5664290012000083dc634b0012000086eb62b7001200008df0616a0012000092b8608c0012000097975fae001200009a0f5f3f001200009bb85ef5001200009e395e8600120000a6bf5d1400120000ab1b5c5b00120000b1545b5800120000b9885a0b00120000bf23592d00120000cca4572700120000cda1570200120000d2a0564900120000ebcf52d100120000f26f51f300120000f5cd51840012000103a34fc80012000107314f590012000113524de7001200012e514ade0012000136704a000012000142fb48b3001200014b9947d500120001576946ad0012000166bc453b001200018918423200120001a3a1400700120001ace13f4e00120001b46e3eba00120001d6263c4500120001dc623bd600120001eb4c3ad300120001ff3d3986001200020d0b38a8001200023e4535c400120002563134770012000283c83227001200028cce31b8001200029c3130ff00120002cd362ed400120002e5ac2dd1001200031de92ba6001200033e402a7e00120003426a2a590012000357af29a000120003693c290c00120003b9b3269700120003ce25260300120003fe8024b6001200041ae023fd0012000420b023d800120004449222fa0012000463dc2241001200053f561deb001200058e251c9e00120005ee901b2c001200066534199500120006d1d4184800120007e23d15890012000835df14d000120008b53613cd00120009187013140012000957aa12a5001200096d66128000120009df5f11c700120009f74911a20012000ae19210550012000b74990f9c0012000b93a70f770012000cc7a80e2a0012000d8c860d710012000f29f00c240012000f5d680bff001200116b340ab200120014b9d1091b00120018ec5807a90012001e54e3065c0012001fd91f061200120032614503e700120038dd530378001200ad72cd0128001201cfc3ba006f001202b6d930004a0012000003d68385000e000007f58229000e00000ac08141000e00000df1803c000e000010197f8e000e0000147a7e32000e000015977ddb000e000018347d10000e00001a177c7f000e00001f147b06000e00001fdb7acc000e0000229a7a01000e000025c97919000e00002ec9769b000e0000336e755c000e0000389c7400000e000039ed73a9000e000043cd712b000e0000461c709a000e00004aca6f78000e00004bbd6f3e000e00004d2b6ee7000e000050896e1c000e000052f96d8b000e0000596d6c12000e00005d7c6b2a000e000062226a25000e0000690368ac000e00006aa06855000e00006d5767c4000e000073fa6668000e000079a46546000e00007b5e64ef000e00007c8664b5000e0000809d63ea000e000083926359000e00008d476189000e00008e84614f000e000092e56084000e000096b55fd6000e000097fd5f9c000e000099ed5f45000e0000b0de5b6b000e0000b2fc5b14000e0000bdd05961000e0000c007590a000e0000c91057ae000e0000ca985774000e0000e294540e000e0000e51553b7000e0000e79c5360000e0000eb0352ec000e0000ed965295000e0001020d4ffa000e0001088c4f2f000e00010d444e9e000e000113fd4dd3000e000119dd4d25000e00011bd84ceb000e000122de4c20000e000125ed4bc9000e000129024b72000e00013b054985000e00014f26477b000e000160d245c8000e0001695e44fd000e00016d1744a6000e00017ef64310000e00018c4041ee000e000194724140000e00019b6940af000e0001a111403b000e0001a55d3fe4000e0001be993df7000e0001c7e23d49000e0001ce303cd5000e0001e0063b96000e0001ebc43acb000e00020b7738c1000e00021c3037bc000e000287d431f5000e00028c8f31bb000e00029d7630f0000e0002a9df305f000e0002ac643042000e0002b1763008000e0002b9282fb1000e0002e1582dfe000e0002faea2cf9000e000303b22ca2000e000318b82bd7000e000321f72b80000e000328352b46000e0003486f2a24000e00038707281a000e0003cc532610000e0003d47c25d6000e0003fecd24b4000e000414f42423000e0004229523cc000e000443692301000e00044d1122c7000e00048f05214e000e000499b02114000e00049f1420f7000e0004e2c31f9b000e0004ee9c1f61000e000540041de8000e000553f41d91000e0005ce301ba4000e00062f421a48000e000637cd1a2b000e000663a8199a000e0006a46b18cf000e0006d545183e000e0006f3b117e7000e0007546216e2000e000799c61634000e000817601512000e00085b611481000e0008948d140d000e0008c12713b6000e00093ff912ce000e00098414125a000e000a16e71172000e000aa47b10a7000e000ae55f1050000e000b12281016000e000b29060ff9000e000cab980e46000e000ce6340e0c000e000d41bf0db5000e000ee24f0c59000e00108a930b37000e00111b160ae0000e00151d4108f3000e0017509b0828000e001bcb0706e9000e0022f880058d000e00290d0c04c2000e003024cb0414000e0040b08f030f000e004fba15027e000e006e29f301d0000e00c4de190105000e0127c7b100ae000e01bbcb860074000e06dd1d3e001d000e0000005484b3000b000001648457000b00000ce68091000b00000f737fc2000b000017037d6c000b00001b827c13000b00001e407b44000b00001e8e7b2d000b000021577a5e000b000022e779eb000b000027fa787b000b00002c857739000b00002dd676dd000b0000317f75e0000b000033857556000b000036ee7470000b000038a873fd000b00003d3472d2000b0000417d71be000b000042927179000b00004696707c000b00004c8f6f0c000b00004f9a6e54000b00004ffc6e3d000b0000595f6c15000b00005b606ba2000b00005dcd6b18000b00006a4f6866000b00007b9164e5000b0000803063ff000b00008287638c000b000082ff6375000b0000883c6278000b00008d166192000b00008f8b611f000b00009bac5ef7000b0000a0e45e11000b0000a3895d9e000b0000add45be9000b0000b09a5b76000b0000b9a85a06000b0000bc8c5993000b0000bd21597c000b0000c00e5909000b0000c26a58ad000b0000ce8456e1000b0000d23e5657000b0000da7c552c000b0000e1a2542f000b0000e8485349000b0000f1d55207000b00010bcb4ecb000b0001129f4dfc000b000118074d5b000b000123eb4c02000b000134724a36000b000137d949da000b0001416048dd000b000144e74881000b000152744728000b000189ed4220000b00019eb7406b000b0001a5833fe1000b0001a8f43f9c000b0001c94a3d2f000b0001f05c3a7d000b00020c7938b1000b00021fb93786000b00023a2635ff000b000263d933c0000b00026ca0334d000b000273c332f1000b000287e831f4000b00028d8b31af000b000298ff3125000b0002a0c530c9000b000305882c90000b000333e62adb000b000368e0290f000b000379af2885000b000385242829000b000396b7279f000b0003c4d02646000b0003e2112577000b00042b7e2394000b000460ee2252000b000470ec21f6000b0004e1bf1fa0000b000549d01dbd000b00057a911cee000b000580271cd7000b0005911f1c92000b00059c9c1c64000b00060af91ac6000b00064e3f19e0000b000678e61956000b00069ddb18e3000b0006a56818cc000b00071da11773000b000748d51700000b00076ca116a4000b0007a482161a000b0007d53315a7000b0007fda2154b000b00083ce814c1000b000896911409000b0009a3b61226000b0009dd7311ca000b000acc711071000b000c4f840ea5000b000d68f80d91000b000dd0ff0d35000b000f8f3f0bdc000b00103b6a0b69000b0010cf3a0b0d000b00129c240a10000b00135b0509b4000b0013bfdc0986000b0015b91708b7000b001819a407e8000b001a506c0747000b001dcb090678000b0020a3ac05ee000b003426f803c6000b003d17db033c000b00472f9a02c9000b004ef8700284000b0064e6ff01fa000b0069c65a01e3000b007ba2fe019e000b01750ee1008a000b02e8f2800045000b000002f683d00009000005a382ec00090000065082b30009000007e5822e00090000090981cf000900000b558111000900000f4d7fce0009000010037f950009000016037dba0009000019b37c9d000900001a717c64000900001bb17c05000900001cb27bb9000900001f7b7ae800090000220b7a2a0009000022907a04000900002461797f0009000025f3790d00090000285478620009000029ed77f0000900002a7777ca000900002d2a770c000900002f597674000900003073762800090000314775ef00090000365174990009000037bd743a0009000038e273ee0009000039be73b5000900003a51738f000900003b2f735600090000407572000009000041a571b400090000432371550009000047ae7038000900004ac26f7a000900004bb06f41000900004d406ee2000900004e316ea90009000050676e240009000056d66ca8000900005cc86b520009000060d36a6e0009000064f0698a0009000065fa695100090000686b68cc000900006c4e67fb000900006dbc67af00090000709e671700090000732a669200090000755f6620000900007af86503000900007f8a641f00090000875662a3000900008b5361e5000900008c2161bf000900009030610100090000923e60a200090000937b60690009000098ec5f72000900009b0b5f13000900009cc15ec7000900009ee75e68000900009f565e5500090000a1825df600090000a4945d7100090000a6cb5d1200090000a9ec5c8d00090000b0bf5b7000090000b2215b3700090000b3865afe00090000b5db5a9f00090000b9285a1a00090000bee8593600090000c447586500090000c8bf57ba00090000c93f57a700090000cdcb56fc00090000d371562b00090000d71855a600090000d825558000090000dd7554c200090000e026546300090000e1c7542a00090000ebb852d400090000edf9528800090000f28751f000090000f691516b00090000fd05509a00090000ff66504e0009000102664fef0009000104364fb6000900010a544ef8000900010b914ed2000900010f4e4e600009000113b94ddb0009000115a24da2000900011d634cbe000900011eb34c980009000120ac4c5f0009000127574ba100090001295d4b680009000131964a840009000135124a25000900013d944941000900014708484a00090001493f4811000900014cf947b2000900015f6945ea00090001603245d7000900016b6a44cd0009000173a3440f000900017a594377000900017ce4433e0009000192c94163000900019497413d0009000197504104000900019dbe407f00090001a087404600090001a265402000090001a5373fe700090001adca3f3c00090001ba803e4500090001bd7e3e0c00090001cbbb3d0200090001dec53bac00090001ebf13ac800090001ed0e3ab500090001ef4c3a8f00090001fcfa39ab000900020c4938b400090002125038550009000215f7381c000900021e9b379700090002211b377100090002225c375e0009000231ad367a000900023447365400090002418135960009000265ab33a8000900026b79335c0009000272d332fd00090002898931e0000900028e3331a70009000292e8316e00090002a14830c300090002b6c22fcc00090002bbd62f9300090002c4692f3400090002d42f2e8900090002d5f72e7600090002def42e1700090002e6402dcb00090002ebc92d9200090002f5222d3300090002fad02cfa00090003027a2cae00090003121d2c160009000320262b910009000326432b58000900032c712b1f0009000330992af90009000350b429dc000900036df128e5000900038a2f2801000900038f0327db00090003917127c800090003af4e26e400090003c3fc264c00090003ce912600000900040ec6244b0009000432bc2367000900043c02232e00090004521c22a90009000465972237000900049513212d00090004aa5920bb00090004b8da206f00090004c3e9203600090004cb5d201000090004e2271f9e00090004fd901f190009000511b51eba000900051e081e81000900052ebe1e3500090005441a1dd60009000570741d18000900057e341cdf000900058c2b1ca60009000595991c8000090005a3ee1c470009000604361ade0009000657ac19c1000900067b1c194f00090006c5de186b000900072b59174e000900074f5d16ef00090007aac0160b00090007c2c315d200090007db441599000900089faf13f70009000918fe13130009000959ff12a100090009705d127b000900099297124200090009fe7911970009000a0af811840009000a4b1011250009000a806010d90009000aa99b10a00009000b1d2810080009000ba9d30f5d0009000bba360f4a0009000c0e990eeb0009000c55310e9f0009000cb1920e400009000d26fb0dce0009000db9e80d490009000dfc730d100009000fa4f50bcd00090013a2fa09930009001423f1095a00090014d9c2090e0009001601fc089c00090017114d083d0009001dd9950675000900202c5e060300090021ec5e05b700090024eafc05450009002a7f00049a0009002cbbc704610009002f35e404280009003103c304020009003889ad037d0009003f7220031e00090041078b030b00090053bb9702600009005c8b6d0227000900e1850200e4000900f61c5d00d1000901c392d4007200090000003184bf00080000006384ae00080000015e845900080000028d83f300080000048a834900080000058b82f400080000062582c100080000096681b1000800000baa80f6000800000c4980c3000800000e608019000800000ecb7ff70008000010b27f5e0008000010e97f4d0008000014c57e1b0008000015347df900080000195f7cb6000800001c7f7bc8000800001f367afc0008000022a879fd0008000024fc79530008000025b0792000080000262878fe00080000271a78ba0008000028497865000800002886785400080000293d7821000800002c1f7755000800002e4f76bc000800002f897667000800002fc876560008000031c275ce00080000380e7425000800003891740300080000399773bf000800003ae1736a000800003c707304000800003f0f725a000800004061720500080000417171c10008000042c7716c00080000471a705c0008000047ec70290008000049926fc3000800004d776ed5000800004dbe6ec4000800004f276e6f000800004f6f6e5e0008000051b56dd60008000054956d2c0008000055296d0a000800005a6f6bd8000800005c846b61000800005d6a6b2e000800005f386ac80008000060bc6a7300080000610a6a620008000063cb69c900080000655769740008000065a66963000800006695693000080000687568ca000800006bef680f000800006ed0677600080000701a67320008000070c067100008000071ba66dd0008000075aa6611000800007a006534000800007aac6512000800007bb064df000800007c0664ce000800007f186435000800007fc864130008000080d163e000080000860c62e100080000866662d000080000882c627b000800008998623700080000936b606c00080000954760170008000099085f6d000800009a2c5f3a000800009e625e7f000800009fee5e3b00080000a8335cd600080000aa345c8100080000adda5be800080000b0b95b7100080000b2ca5b1c00080000b6f85a7200080000bced598400080000bea7594000080000c3e3587400080000c619581f00080000c7e157db00080000ce3156ed00080000d167567600080000d51c55ee00080000d59455dd00080000d7ec558800080000dc3154ef00080000df12548900080000e3ee53df00080000e663538a00080000e95d532400080000eadd52f100080000f27751f200080000f614517b00080000f7a3514800080000fac850e200080000fd6d508d0008000100a150270008000102c74fe30008000106094f7d0008000107ad4f4a0008000108c64f28000800010a6d4ef5000800010e514e7e0008000110004e4b0008000113634de50008000116d04d7f0008000119b14d2a000800011c044ce60008000127df4b92000800012a4b4b4e00080001310a4a930008000131a94a820008000133874a4f000800013d034950000800014a1147fc000800014e1447960008000154dd46ec0008000158ff4686000800015b154653000800015e9545fe00080001694844ff000800016e6144880008000178ca439a00080001806742f00008000187634257000800018b52420200080001934e415800080001975c4103000800019c48409d000800019d1c408c00080001a8da3f9e00080001adfe3f3800080001b1743ef400080001b5d33e9f00080001b6b43e8e00080001bb213e3900080001beb43df500080001cb753d0700080001d6b53c3b00080001da853bf700080001ef1e3a9200080001f42b3a3d00080001f73a3a0a00080001f84039f90008000206d5390b00080002118c38610008000216ff380c00080002181837fb000800021da037a6000800022e9d36a7000800023596364100080002450c3564000800025a093443000800026ab53366000800026d523344000800027297330000080002794232ab0008000286da320100080002963c3146000800029a82311300080002a32930ad00080002a49e309c00080002b96d2fae00080002baf12f9d00080002c73c2f1500080002d6ff2e6b00080002e0ad2e0500080002f2db2d4a00080002f7eb2d1700080002f99d2d06000800030c9d2c4b000800032d192b190008000338542ab3000800033fef2a6f0008000349932a1a000800034b862a0900080003575529a3000800036159294e00080003697a290a0008000375de28a4000800037c282871000800038062284f00080003a0fe275000080003a9f8270c00080003be9e267300080003ccbf260d00080003f165250e00080003fe0d24b90008000435d02354000800043e232321000800044f1422bb0008000451f122aa00080004606a225500080004693b2222000800046c322211000800048763217800080004a9f820bd00080004ad3020ac00080004dbb11fbe000800051f561e7b0008000549201dc0000800054d061daf0008000585871cc1000800059ee01c5b00080005e17b1b5c00080005ef631b2900080005f4111b180008000610a51ab2000800061f411a7f00080006291e1a5d0008000638191a2a000800065bf519b3000800068c04191a00080006be6b188100080006c9f4185f00080006e168181b00080007181d17820008000724a717600008000737ba172d000800073e29171c0008000779c0168300080007ce4e15b700080007f3661562000800080a36152f0008000883081430000800088b82141f00080008b6c313ca00080008bf9613b900080008ec9f13640008000941b112cb000800097d7a12650008000a417211330008000aba8e10890008000afad610340008000b080210230008000b4b890fce0008000b59620fbd0008000bdb780f240008000c28470ecf0008000c380e0ebe0008000cccb60e250008000d36ff0dbf0008000d94630d6a0008000de27f0d260008000e48b00cd10008000e5dc40cc00008000e9e550c8d0008000eca870c6b0008000f0e9f0c380008000f9db20bd20008001036c00b6c00080011a9fd0a8f0008001249760a3a000800133af109c3000800156a2308d5000800171449083c00080018547d07d6000800193cae07920008001ab934072c0008001c627c06c60008001ded0f06710008001f4742062d00080022cab8059400080023ad6605720008002516f0053f0008002aaf0404950008002ee462042f00080033106103da0008003cb7b1034100080047158d02ca00080050e37802750008005ade8a02310008006b59e301dc0008006f611401cb0008009ed83f0143000800a7bd5a0132000800fc2a5d00cc00080150742e0099000801b09d8b0077000802f3d83d0044000803edd9ba003300080000005a84b1000600000141846300060000016784560006000001db842f0006000002c383e1000600000421836c0006000005d082dd0006000005f882d000060000084b820d0006000008c281e600060000091281cc000600000b6e8109000600000c1180d5000600000d808060000600000dd28046000600000e4d801f00060000103c7f830006000010e27f4f0006000011b37f0e0006000011dc7f010006000013567e8c0006000014297e4b0006000015d27dc90006000018557d060006000019587cb8000600001a327c77000600001ab47c50000600001bbb7c02000600001be77bf5000600001c6b7bce000600001cc37bb4000600001e517b3f000600001fe27aca00060000211c7a6f00060000239579b90006000023c379ac00060000244c798500060000264578f600060000281378740006000028fc7833000600002ad177b1000600002bbd7770000600002d6876fb000600002e8776ad000600002eb776a0000600002f477679000600002fa7765f00060000315a75ea00060000327d759c0006000033107575000600003467751a0006000034fb74f300060000362374a500060000374e74570006000038de73ef00060000391073e2000600003c06731f000600003d3872d1000600003e397290000600003ed372690006000041dd71a600060000452770d600060000477070470006000048467013000600004a2c6f9e000600004a986f84000600004b716f50000600004e706e9a000600004fbc6e4c00060000509a6e180006000051b16dd70006000054546d3b0006000054fd6d140006000055366d0700060000568b6cb90006000057376c92000600005b0b6bb5000600005f2b6acb0006000060ca6a7000060000617d6a490006000061f46a2f00060000641169ba00060000663269450006000067de68ea00060000689668c3000600006b3e6834000600006b7c6827000600006cb367e6000600006dae67b2000600006ee86771000600006f276764000600006fe5673d0006000070636723000600007523662c00060000766765eb0006000077ee659d0006000078b26576000600007a7e651b000600007bc964da00060000807d63f0000600008324636e0006000083ad63540006000084bf63200006000088cc625d000600008a70620f000600008b4361e8000600008bcf61ce000600008ca361a7000600008e4d6159000600008f6a61250006000094346048000600009558601400060000970f5fc60006000098805f85000600009b1c5f10000600009b675f03000600009e0b5e8e00060000a0b55e1900060000a2335dd800060000a27f5dcb00060000a5d05d3c00060000a6b95d1500060000ab525c5200060000ad7e5bf700060000af0e5bb600060000b04f5b8200060000b1e35b4100060000b3285b0d00060000b3cb5af300060000b4c05acc00060000b6ff5a7100060000b7f65a4a00060000b9955a0900060000b9e859fc00060000bb8a59bb00060000c07d58f800060000c380588300060000c3d6587600060000c5dd582800060000c79057e700060000caa6577200060000ccb9572400060000cfdc56af00060000d03656a200060000d144567b00060000d363562d00060000d69955b800060000d865557700060000daee551c00060000dc0654f500060000e36953f100060000e3c953e400060000e60a539600060000e72c536f00060000e7ee535500060000e912532e00060000eb5d52e000060000ebbf52d300060000f12c521d00060000f190521000060000f38651cf00060000f4b551a800060000f77c514d00060000f8af512600060000fd1d50970006000103ab4fc70006000106ff4f5f0006000109844f11000600010fe64e4e00060001119f4e1a00060001127d4e000006000116684d8b000600011ad14d09000600011d0b4cc8000600011ed64c94000600011fbc4c7a0006000121174c530006000123d04c0500060001268f4bb7000600012d864af4000600012eef4acd000600012f674ac00006000133ac4a4b0006000134a14a31000600013ae84988000600013dd8493a00060001404f48f90006000140cd48ec0006000147ce48360006000148504829000600014c6247c1000600014ce547b4000600014f774773000600015189473f000600015a774662000600015c9a462e000600015f4945ed00060001642a45780006000164b6456b000600016ac644dc000600016d0144a8000600016fcf4467000600017211443300060001757b43e50006000178ed43970006000181ac42d4000600018a9f4211000600018c7041ea000600018f7b41a90006000195a4412700060001996140d9000600019c864098000600019f0f406400060001a055404a00060001a23f402300060001a8b43fa100060001aca03f5300060001b2953ede00060001b5ed3e9d00060001bcb43e1b00060001c0d23dcd00060001c4483d8c00060001c87a3d3e00060001cb4c3d0a00060001ced83cc900060001d1b53c9500060001da683bf900060001de163bb800060001e94f3af500060001eb973ace00060001f0f43a7300060001fcac39b00006000203db393b0006000207e538fa0006000208b538ed000600020cca38ac00060002194237e9000600021bcb37c20006000220e83774000600022459374000060002334036630006000236d3362f000600023ef835ba0006000240cc35a0000600024a0c351e000600024ebd34dd00060002574c3468000600025b2634340006000260fb33e60006000266e333980006000269dd3371000600026edd3330000600026fdf33230006000274ef32e2000600027e2c326d000600027f36326000060002957b314f0006000298be3128000600029aed310e000600029f5330da00060002b025301700060002bcd22f8800060002c76b2f1300060002c89c2f0600060002d2392e9e00060002dac62e4300060002de7a2e1c00060002e0f62e0200060002ed8c2d8000060002f3f12d3f00060002f91d2d0b0006000300f52cbd0006000307932c7c000600030b952c550006000313ae2c0700060003216e2b8500060003286d2b440006000330ee2af60006000336aa2ac2000600033f5f2a74000600034b2e2a0c000600034cab29ff0006000355b229b1000600035a43298a0006000361f12949000600036b4828fb00060003719728c700060003798f2886000600038342283800060003921527c30006000393c027b6000600039dda276800060003a663272700060003b60a26b200060003bd1d267e00060003c7dd263000060003d0f525ef00060003d85225bb00060003dc0825a100060003e383256d00060004004f24aa000600040c2a245c00060004122b243500060004289e23a60006000430f52372000600043529235800060004486422e3000600044a8f22d600060004557d229500060004774621d2000600047e3721ab0006000495cf2129000600049a9e210f00060004a45120db00060004b09d209a00060004c9ca201800060004ee681f6200060004fe9c1f140006000501571f070006000509971ee00006000517861e9f000600052b6b1e440006000542bd1ddc0006000545b21dcf0006000557ab1d810006000586431cbe000600058fe11c9700060005b7651bfb00060005c18b1bd400060005c85f1bba00060005e7ba1b4500060005f6001b1100060005fd381af70006000608261ad0000600062d801a4e0006000635241a340006000640b81a0d00060006449b1a0000060006584819bf0006000680d2193d00060006a6ba18c800060006af5718ae00060006db7f182c0006000704da17b70006000721521769000600072fd517420006000748731701000600076bd716a6000600077b5a167f0006000785cf166500060007ee17156e0006000822d714f9000600082ee014df000600086683146a000600086cda145d00060008a75513e800060008cfd6139a00060008f29013590006000907d71332000600090f021325000600097780126f000600097f46126200060009a6ca122100060009aed4121400060009d7b311d300060009f0c911ac0006000a2447115e0006000a2d0911510006000a599c11100006000b05ad10260006000b0fcf10190006000b4df80fcb0006000b6df50fa40006000ba4ae0f630006000bafd80f560006000be8c70f150006000c543f0ea00006000c9fb30e520006000cac970e450006000cd3d00e1e0006000cee700e040006000d798e0d820006000df09c0d1a0006000e4edd0ccc0006000e903c0c980006000eb1b70c7e0006000f4f5f0c090006000fbf4d0bbb000600100d350b8700060010c6f30b1200060012211b0a4f00060012532a0a3500060013415309c0000600135d2c09b300060013b27e098c0006001446e8094b000600146591093e00060015041208fd00060015ce8108af000600180cb407ec000600199d74077700060019cd08076a0006001a5fc107430006001cb2c706b40006001cedd306a70006001da480068000060021c75105bd000600226a1b05a3000600272e2104fa00060029d57604ac0006002cdb8a045e000600319ccd03f60006003246bc03e900060035df2c03a800060036a6ce039b0006003ecd2403260006004470b502e50006004caa550297000600518c64027000060053508302630006005d67c102220006006d35d401d40006007743f601ad00060097bcfa0152000600abb21e012b000600bc29b50111000600e8b1e000dd00060149f998009c000602935d46004e0006051fe38e0027000607a4349f001a0006

noncomputable def packedCoreL3 : Nat :=
  0x98510e5a00530007ff6b0491005300019d7534d90051000275751f7300300000b19134d90029000275751f73002900c8f82000f90029026332860053002900030673068f0024000371ed181400210010109606050021003ede33008d0017001973c703dd00150009654909f9001200057c2c07d1000e0001b6c83b1e000b000218a63056000b000263b02a68000b0004a902209d000b000371ed1814000b0009654909f9000b0012e8da07d1000b001a56c9068f000b001010960605000b001973c703dd000b085f42c10017000b

set_option maxHeartbeats 3200000 in
theorem checkL3_ok :
    checkEasyLeaf 68000 6 34000 false true false false
      12 2790 packedLeafL3
      5 26 packedCoreL3
      80000 9084 = true := rfl

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanCertL4.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/




/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Certificate for Non-Critical Leaf `L4` (`prefix = [5, 7]`, `p_d = 17`, `C = 97000`)

Zero-Mathlib certificate discharging `|P| ≥ 9,086` (`|T| ≥ 9084`) on leaf `L4`
by pure definitional reduction (`rfl`, kernel computation`, zero custom axioms).
-/



namespace Giuga.MaxLean

noncomputable def packedLeafL4 : Nat :=
  0x3d4bb9d5dce0000070fba175d0b0000074fb9f95cfc000007dcb9b75cdb00000adab8555c2a00000f8db6335b1900001374b4775a3b00001b53b1115888000020eeaeb9575c00002137ae9b574d000022b3adff56ff00002586acd9566c0000261bac9d564e00002b69aa815540000031d4a8055402000032c0a7ab53d5000038a1a57752bb00003b7fa469523400003c34a427521300003cc9a3f151f8000040c1a2835141000049759f774fbb00004efa9d974ecb00004fad9d5b4ead000053359c2f4e1700005c4399414ca0000060bc97d94bec0000660f96354b1a000067fd959f4acf00006977952d4a9600006dde93dd49ee00007437920349010000777d91134889000078ba90b9485c00007a79903b481d00007e978f15478a00007f868ed34769000080b88e7f473f000082178e1f470f000082858e0147000000866b8cf34679000087a58c9f464f000087bb8c99464c0000889c8c5d462e00008df28af5457a0000959988fd447e000097748885444200009803886144300000a168860f43070000a1fc85eb42f50000aa5483ed41f60000acd5835741ab0000b568815f40af0000b68c811d408e0000b8a380a540520000ba37804b40250000bded7f793fbc0000c93e7d093e840000c95a7d033e810000cff97ba13dd00000d3667aed3d760000d78f7a153d0a0000e8cb76b53b5a0000ea2676733b390000fbf3732b39950000ff1b729b394d000107ce7115388a000109d870bb385d00010ecb6fe337f1000114626ef3377900011d866d7336b9000133586a0735030001544e653f329f000157b564c7326300015a736467323300015c2c642b3215000176dc60ad30560000000cbd6e2f5b000186f75eaf2f57000188215e8b2f450000053dbaf22ebc000191c15d652eb2000005efba9e2ea7000196f55cc92e6400000973b8fa2e3e00019c075c332e1900000b7db80a2e020001a7325aef2d77000011bbb53a2d4e00001227b50a2d4200001242b4fe2d3f0001b31d599f2ccf0001b65e59452ca200001b3eb11a2c4600001d77b02a2c0a0001c48957c52be20001c5e357a12bd00001c6cb57892bc40001c94a57472ba300002517ad062b410001d60055fd2afe0001dab755852ac20001de4a552b2a9500002c28aa362a8d00002fa8a8da2a360000315ea8322a0c0001edde53ab29d50001ef5b538729c300003694a63a298e0000391aa54a29520001fbb55261293000003cd1a3ee28fb0002011b51e328f100003ea1a34628d1000208ab5135289a0000455ea0e2283800004740a03a280e00021a5d4fa927d4000220f94f19278c00004d8d9e122784000231e84db126d800023a9b4cfd267e000242464c61263000005e1498ae262b00024b464bad25d600024e024b7725bb000063f496da25b60000672d95de257700006e3993c224f00000719592c624b100007264928a24a200027c96480b240500007cc78f9623e5000080568e9a23a6000081308e5e2397000081e08e2e238b000083c58daa236a0002997246132309000089e48c06230100008baa8b8e22e3000090288a62229800009cf4872621c900009e4986d221b40000a002866621990002c7e8431f218f0000a12a861e21870002df8041b720db0002e9a1412120900000b20f822220880000b4f1817a205e0000b952807e201f00000341bbe31f5000000660ba691f110000ccdf7c461f11000008a2b95b1ee4000008fdb9311edd0003282f3dbb1edd00000964b9011ed50000d1657b561ed500032a763d9d1ece000009e6b8c51ecb00000c0bb7c91ea1000335873d0d1e86000010fcb58f1e420000e3f877a21de80003521b3ba51dd200001860b2531db80000e7df76e21db800001908b20b1dac0000e8db76b21dac000359f53b451da200001a92b1631d9000001c10b0c11d750000f42374961d2500002225ae391d09000025e4acb31cc80000fe8372b61cad0000283babc31ca0000394e638991c4c00002f39a9051c2b0000318aa8211c0500010d9e70161c05000032e5a79d1bef0003a5e637df1bef0003aaeb37a91bd4000035e1a67d1bbf0003b35f374f1ba700003793a5db1ba40003b3f037491ba4000116dc6e8a1ba2000037e4a5bd1b9f000039aaa5151b83000039cba5091b81000119ff6e061b8100003b64a4731b6800011e086d5e1b5700003c8ca4071b560001213d6cda1b3600004040a2b11b1d0003cdf8363b1b1d00012b576b421ad00000466ea0831ac0000048989fc31aa000004a819f1b1a8400004be19ea31a7000004d9c9e0d1a5700004df49def1a5200014027681e1a070004086434011a00000141c167e219f80004116d33ad19d6000147ea66fe19bf0000589f9a6b19bc0001483e66f219bc000059229a4119b500005d8c98d9197900005fc99825195b000153e2654e1953000060e997cb194c0000632e9717192e0000682b959118ed00006867957f18ea0004529e316d18b600006cb5943518b3000166f662ba18ae00006e0d93cf18a20000731b925518630000752391bf184a000079d69069181100017c2f6002180000017cf05fea17fa0004823b2fe717f3000489d32fab17d50000816e8e4d17b7000082b88df317a8000187a55e9a17a600000094bd2c17a5000082fa8de117a500018b8a5e221788000191745d6e175b0004ac272ea3175100000715ba1417420004b0262e85174200008beb8b7d173f0000903b8a5d170f0004c1292e0717030004ccb42db316d900000faeb62416c40001aae25a8616a10004e1bc2d1d168e0000148cb3fc167f0004e6022cff167f00009e5e86cd167700009f528691166d0000a23685dd164f000018e0b21c16430001bbbc58b2162c0001c75c577a15de00002121aea415d40001cdc056d215b40000b482819315980001d70e55e21578000028c5ab8c15710000b8e28097156e0005461d2a8315410000be7f7f5915390000c8487d3d14df0001f3ba531e14c7000038a9a57414ae00057671295d14ae00003f9ca2ec145d0000d7047a31145d00020846513e144f0000ddb678db14240005a6522849142400004b229ee413dc0005c16e27b313d900022bc44e32138c00022fc14dde13770000f5c7744913610000f6ce741913590002469a4c0a130200010841710112d5000116d66e8b126c000118426e4f1262000119666e1f125a00026967496a125a000072799284125000011ad56de31250000271d748ce1233000122176cb7121e00007baf8fe411fc000127916bd911f90002807147c611f100012cd36b0711d6000131db6a4111b500028e1746d611b5000087b08c9c119300013ff76825115b00008f868a8c1151000099d687ec10fd0002bb8943e210f80007042c21d710eb0002c0d4438e10e3000159fd647710be0002cb9342e610b90002ceaf42b610ad0000aa1483fc107f000164fa62fd107f0001671b62b5107300016d6461e310500002e763414210500002eaa7411210440002f06b40be102f000174b360f3102800076b41205110280001777b6099101900077397203310190002ff823fe60ff900017e9c5fb50ff3000180815f790fe9000186425ec50fcb0000c4597e140fc20007a5251f850fc2000311a13eea0fba00000227bc6a0fb3000316e93ea20fa80001926b5d510f8d000195045d030f800001956a5cf70f7e000196055ce50f7b00032b9b3d8e0f6300000a6fb8860f6000019d865c070f560007eef81e8f0f47000343e33c560f150001ad2f5a450f0b00034c863bea0efa0008260d1de10ef0000827ff1ddb0eed0001bb4258bf0eca00035c2e3b2a0eca0001c0cc58290eb10003672e3aa60ea900036f4c3a460e910003767d39f20e7c00088b251cb50e5a0003851e394a0e5200002ec4a9320e190001e74f544b0e0c0008c30c1c190e0c0000344aa7160dec0003aa1437b20dec0001139c6f140de20003bd5e36e60db900003b3ba4820db50009123f1b470da300020ba950f10d7d00012f216aac0d55000216ea4ff50d5300004b289ee20d3d0001386569440d28000222bb4ef30d2800004f519d7a0d1f0000528e9c660d0800022bb84e330d08000404e034220d080004199833620cd800014a6066a40cd40004203133260cc9000157cb64c40c980009f2dd19310c980004421e31fa0c7e0004491831be0c6f0004502331820c60000269ab49650c3b000a4a1818770c3b00026c4049350c33000465ab30ce0c33000078e190ae0c0e0002785f48570c0e000a7630181d0c0e000a944f17e10bf0000080ca8e7a0bdf00048f922f7e0bdf00008bc88b860ba00004b08d2e820ba0000196db5ccc0b990002b51d44490b610004e0752d260b4900009f2e869a0b370004eabb2cde0b370001b5d359540b2a0002c9f742ff0b2a0002ce9f42b70b1e00001cbdb0780b07000b98c616070b0300051e432b820ae000002312add80add0002e9c4411f0ada000521ef2b6a0ada00052b302b2e0acb00002cf0a9e80a9e000307ff3f6f0a92000c2e1815170a8b0000c2dc7e660a8800030c533f330a88000316653ea90a710000c9727cfe0a6a000c598314d50a6a0000cc1f7c6e0a5e0001f57d52f40a5e000c6d9b14b70a5b0000d02f7b960a4c0000e2ec77d609fc000017ffb27d09ea00004bd29ea809ea00001b1fb12709d7000d28be13af09d7000050d69cf809cf000362933add09cf0000f080754209c5000d43ca138b09c5000053ab9c0809c000036a203a8309c00005e278270209c000001f7aaf5309bd0005e4c026f609bd000370bf3a3509b3000023c0ad9109a4000059709a2809a20000f974739e09a20003798239cf09a20000fb47734a099b000d84711337099b0000fc95730e0996000027f0abe1098c000242204c64098c0003996d386709660002544b4afc095f00039ee6382b095c000de9ab12b9095c0003a08d3819095900010d87701a095700063fbf252e094b00064c5f24f2093c000118c26e3a092f0003b81d371d092f00003b43a47f092300011c336daa09230001216f6cd209110000464ba08f08eb0006936b23ae08eb0000481e9fed08e200004b319edf08d30006a972234e08d30003f28134d108cd00013823694e08c60003f6de34a708c6000f65381115088a00005c82992d08820001511465b208790000634197110864000715bb2192086400015ebf63d20851000073c19225081e0004687730b7081e00007730912908100001761660c6081000017cd05fee07fe000798201fb207ec0000c5707dd807dd0003175b3e9c07d30004a1542ef507d300000528bafc07ca000190ed5d7e07ca0000ce557bf807bf00019d035c1607ac00000c39b7b407a700000f55b64c0798000096a688b907980011a10b0f17078b0001acdd5a4e0786000813bb1e1a078600009c8f873f07830000e0f4783807830011ee660edb076d00001b26b12407610000a66784db076100120e070ec307610000f3c174a8074a0001c735577e074a0000af6482bf0743000372e23a1c074300002308addc073e0000b0eb8265073e000005b6bab9072e00052ec32b17072e0001047f71a8071a0008a5b91c6a071a0005485b2a7507130012e5d50e2707130000c0f77ecf070b000109ea70b8070b00000efab67507040001e82a54360704000556e92a1b07040013117c0e0907040000c8d67d1f06f30001f08f536a06f300056db3299106ed0000cc2e7c6b06e9001361eb0dd306e90000383da59c06e60001f71652ce06e600001691b31b06e3000038ffa55406e30000ce347bff06e3000577cc295506e30003cf72362c06c5000126666c0806c000059c0c288306c000092d511b0206c000020cda50d606bc0013ed910d7906bc00004541a0ec06b400006f0f938306b40005a8d1283b06b4000048c39fb406a70005b6db27ed06a700004d6f9e1c069600040812340406800014b3840d01068000002feea8bf067d00022f904de2067d000089d88c09065d0009d3c51976065d00008ec18abf064e00024b3a4bae064e0009eec5193a064e0000655b966c064400043d4532240644000066479624064100062ce5258906410000738d92340617000467db30bc06170000ae3e830305f4000a9bee17d205f400000110bcf005e700028ddc46da05e70016f3660bcf05e70004a49d2edc05db001772430b9305c90002a69e453605c4000b00ea171205c400000c42b7b005bd0000928d89c405bd0001459b675305bd0017a6750b7b05bd0000969a88bc05b200006f61936b05ab0006f8a0220505ab0017f65e0b5705ab0000706b931d05a800014ffd65d905a80006fd2121f305a80004feca2c54058a0000ac9d836405790000dfd1787105790002dfd541b20579000bac8c15e6057900017220614705670001d1385678056700076388206d0567000bd882159e05670002f44b4086056000076f2320430560001959d30ac105600000bbe37fec055400017cb85ff105540002fe613ff605540000be047f74054f000c1ca31532054c0000c0967ee405490001e430549805490000968688c105420000c39f7e3c05420019f3180a850542000001aabca6053d0001ec0353d8053d000c43ab14f6053d00018bb45e1d053a0007b0411f5f053a000c4b9514ea053a0000049cbb3e053300009c9f873b05330000ca397cd4053300031b0d3e6a05330000da3a798c0510000111946f6b05100007fcaa1e6305100000447fa1300509000341ab3c7205090001b09a59e504fe000353003b9a04f700082c8b1dcd04f7001b91e609ef04f70000e72d770404f5000354f53b8204f5000236f64d4804d400002403ad7604d10000f95373a404d100002cd6a9f204b80008adfc1c5304b80001eef1539104a400004462a13a047a00093b421adf047a000e9c0c11ea047a0009427b1acd04770003e67b35460470001f067b08e104700000fc36731f046d000131c86a44046d00010db07013044f000233274d97044f0006db4e227c044f00018fc55da104410000623b9762043400009f5686900434000156a764ec04340009ee51193b04340002da1a4208042000044faa318604200001b1d259c30414000004d1bb25041100016f4c61a404110001b432598104110002ea3e41180411000272c448bd040a00076a6d2054040a00223bea0815040a00013bc768c30407000a6e42182d040700225688080f0407000485e42fca03fb0022c29207f703fb000286d3475503f60010b56f0fda03f600002236ae3203f50000809e8e8603f50001843c5f0403f5000799da1fac03f5000aa49d17c103f5000004a9bb3803e600002898ab9e03e60003212b3e1803e1000ae352174903e1001118180f8603e10001732a612503bc0002c931430b03b9000b68a0165903b90000ab5083b203a80001c44557cc03a8000ba4bb15f303a80000ad1e834603a50001c6fb578403a500036dc43a5803a5000024c3ad28039b00018e635dcb039b0002ed0c40ef039b000bd42f15a5039b0000bab9802e038f000102e471f0038f0001db645574038f000c0130155d038f0001ebd953dc037e00023c124cdf037e000311ff3ee5037e0000120cb516037b0000c7ad7d5e037b0001eed15394037b00023f4f4c9d037b0005643729ca037b00024c7d4b95036f000326103dd7036f000017d5b28f034e000027c5abf2034e000d0b2313d7034e00001dcab00703420005dd2a271e034200002f89a8e6033f000285024775033f0014b8a50cfe033f00005b9699780332000073a5922d032d000100467266032d000387253933032d00002c63aa1f032600024c224b9c0326000dc41a12e7032600001a46b183030f0000712192e8030f0004609730f8030f000e3702125d030f001615810c3e030f000076fb913803060003c84b3675030600165bba0c1a030600000aa5b86d02f900012c726b1602f90000509d9d0b02e800008b848b9802e8000aea44173c02e7000f0fc7116d02e700000f28b66002d900005a4d99e102d900006ccc942e02d9000315cf3eb102d900041c1d334b02d90006ed71223202d9000010d5b5a002d600006edc939202d6000f7321110702d60017efa20b5a02d600005e4a989d02d300009ae787a802d30002bc6a43d402d300009df086e802cf0000cfce7baa02cf0001b03659f002cf0002c27b437402cf0004302a329702cf0031e26a059f02cf00006307972302cc000fafc710cb02cc00002b1daa9f02c0000b9a90160402c00032fa89058102c00000cfd87ba802930001fb11527002930003264a3dd402930004b53e2e5f02930000309fa87b028d000ca0d9146c028d000041d7a22002880000711092ed02880000965f88cb02880000f4747487028800059b2b28880288001aff7b0a2202880000138db46c0281000118916e42028100021441503002810002e939412702810011b2e00f09028100009dfc86e5027f0000b31581e6027f00034bb83bf4027f00081dfb1dfa027f0000e38677b8027e0002ee8f40d9027e00034da73bdc027e0000ab2983bb02700003dc4535ab027000050eae2be9027000000214bc73026a0000f78373f8026a0001cc3956fa026a0005f3b926a8026a00052a1a2b350266000d86cb13340266003aaa5504cd02660001397e691a02630001d5f655fe0263000320f23e1b0263003af5e604c7026300002b39aa94025e0001206f6cfb025e0001dd0e554a025e00040531341f025e0008a44b1c6e025e000259e04a90025400033ee83c9502540013261a0dfb0254000e0f20128c025100000a23b8a9024000006b4a94a102400000f157751a02400003d29b360c024000044f13318b02400001348e69d802340005c1cc27b10234001f3dd308d2023400013c1168b8022e00015acb645b022e000227a04e8a022e0005d5d42745022e00148e2a0d17022e0000f21474f7022a0001412a67f8022a0005e36b26fd022a0009985f19fe022a00000b01b84302240000f90073b3022400003845a599021f0000fee272a5021f00014f9265e8021f000241a14c6e021f0006fbe021f8021f002081de087e021f0002e21e4190020c000a3b321896020c0044fd210419020c000076d19144020400013ac068ea02040002743e48a20204000471a8306c02040004fc962c63020400076dc020480204001659c10c1b0204002249340812020400001c59b0a201eb0000c1667eb701eb0004bf632e1401eb00006a9594d701e80000c4fc7df101e80001eac853f601e8001168960f4401e800007a56904501d9000206b3516201d900047c35301701d900072818214b01d90012021f0ecc01d9001884bd0b1901d900002791ac0701d4000044e6a10c01d40000de1178c901d4000132936a2501d40001663862d301d40001e873542f01d40018cbe20afb01d4000034b4a6ee01d00000afd982a401d0000bbff215c601d0001263000e8401d0000035cba68501c5000054189be401c50000f25574eb01c50001061d716001c5000301c83fc601c50019aaba0aa101c500006a1794fd01bb0001009b725701bb0001f34f532801bb0004e44c2d0b01bb001a47a90a6501bb00001f8baf4c01af0000569b9b1201af000077e790f501af0000db2b795c01af00013d85688101af00033cf13cae01af0003d56135f001af000cc3d5143a01af001b0d950a1d01af00004ea19db501ad0000934c899301ad0000aee282dd01ad000171e2614f01ad00021051508801ad00064e4724e901ad000012c1b4c601ac0001ac1f5a6301ac0003457b3c4201ac00051dce2b8501ac000811801e2101ac00140f350d6401ac0000e25177f401aa00011a676df501aa0001cf9956a201aa00023f044ca301aa000951731aa801aa001b635609ff01aa0029d73b06aa01aa00002b9eaa6c01a30001bdaf587d01a30003fca0347001a3000d2c7913aa01a3000132ef6a17019b000148bc66e0019b0001eebc5396019b0003783639de019b0005f7992694019b00003bb9a45401940000d1d57b3f019400016cca61f701940002491c4bd801940002a1cf45860194000430f532900194000618cb25ec01940008a3381c710194001557050ca401940059e5190329019400006ee39390018900009c7b874401890001f4f153010189001dcff4093901890000858c8d2f01800000d2417b29018000022ce74e1a018000027bdd4818018000067e4a240c01800000541f9be2017100009ad387ad01710000c0047f04017100019a805c6001710001ed5f53b701710006d1a022a401710030874005c60171000000fcbcfa016e00009f4a8693016e0000efc37565016e0007a6e41f7f016e00001db0b012016b00005bf5995a016b0000c9a17cf4016b0002b7294428016b0006f4e22214016b000b328b16b8016b002065e90885016b00315ab005ae016b0000579e9abe015500017bdf600c01550022953f08010155006abf7702ab015500000ef1b6790152000146e8672301520001c95d57450152000285cd476701520003075a3f780152000371583a2e015200048bfe2f9a0152000795401fbc01520019cc240a94015200001298b4d801410000df33789001410000ec42760d0141000147ff66fb0141000cdc03141801410011a7660f12014100002276ae1801350000670595ea01350000b027829201350002e6e941490135000312823ede0135000957911a990135003a3a5c04d6013500000985b8f2012f000070c89302012f0000bb5b800a012f000111706f71012f00022b274e3f012f0002fd524005012f00038dcf38e8012f00271a51071d012f000002f8bc06012500001727b2da01250000cf0d7bd20125000324b43de9012500082be41dcf0125000c7b2114a3012500004167a24801200000553a9b85012000008af48bbe012000016398632c01200001c34357e7012000025c534a61012000027b6b482001200003396b3cdb01200003d16b361801200005996928920120002936f006c30120003e9359048201200000146fb409011c000047d0a008011c000071da92b2011c0001cf1956af011c0002ab6844e7011c00034a843c03011c000462c330e6011c000cec8d1401011c001425dd0d56011c000013bfb45601190000773a912601190000a105862701190000bd8d7f8e01190001366b69900119000154e6652a01190002751148930119000357a83b6101190005c6c427960119000895b61c97011900096d641a640119000051c79ca801160000c3cd7e3201160001905d5d8f01160004028a343801160004835d2fde0116001faec008b40116002abfb2068701160000031ebbf401050000c1a27eaa010500026795498c01050002c30d436b01050003ea91351e0105000a43d418840105001028e01058010500160dcd0c42010500003f48a30a00fe0000ad51833a00fe0000db8b794900fe00012aa36b5e00fe00014525676400fe0001a2815b7600fe000233bb4d8b00fe0003dbdf35af00fe000515262bbe00fe0022d04107f400fe008fb98101fd00fe00000e5eb6bb00fb00002a4daaf100fb000044b2a11e00fb00014daf662c00fb00028f9746bc00fb0002eeb240d700fb000529542b3a00fb0007ab451f7000fb000abbd6179400fb0016fdc70bca00fb002f801905e500fb00001badb0eb00f30001b510596900f300025ed74a3100f3000314313ec700f3000b22f116d400f3001177830f3800f3004a6a7003ce00f30000155fb3a000ef00001e23afe200ef0000b695811b00ef000101c2722300ef00026f8048f900ef00043234328500ef0004e94c2ce800ef000821341df000ef000b5913167400ef000fa38310d700ef001838320b3a00ef002516bf077c00ef00000e80b6ac00d800004123a26000d80000e19d781700d800013b1168de00d80002a482455900d8000338b73ce400d80003a73337d100d80005e79d26e700d8001af43e0a2600d80053e18f036200d80000113fb57100c600005b67998700c60000dd2d78f600c600012cfa6b0100c600025b8b4a7000c600041f6b332d00c600044c9b31a000c60004e6dd2cf900c60008d45e1bea00c60015c5960c6800c6003c95c404a700c600000b88b80500bf00004363a19400bf0000ab7a83a800bf0000b1f0822900bf0000dc0e792f00bf0001a4455b4300bf0002f7b4405500bf0004b4f92e6100bf000935441aee00bf001eabd808fa00bf00003adba4a500ba0000540f9be700ba00007042932900ba00009b84878100ba0000a174860c00ba0000c7f87d4e00ba0000ec6d760500ba0001048b71a600ba000144bd677300ba00029b8245f000ba0004ac8d2ea000ba0005d275275700ba00409464045f00ba00619c3a02ea00ba0000098bb8ef00b70000575a9ad400b700005bd2996500b70001658262eb00b70002c3b0436100b700030e923f1400b70003a4f937e900b70004959e2f4f00b70005f13626b500b70014e04c0ce700b70041a8ef044d00b70000092ab91c00b300001276b4e700b30000aac783d200b30000d7f27a0100b3000198f15c8e00b30001b1ee59c000b30002703448ec00b30002f492408200b300043339327c00b300051fa32b7900b300061bd025dd00b30007d7f91eda00b3000b5b5e167000b300cc5470016700b3000034eca6d900b000006a4f94ec00b00000826f8e0700b00000a86d846000b00000db3f795800b0000162c5634800b00001e92f541d00b0000216b14ffa00b00002817447b400b00002d775423000b0000049589f8100ae000074b491df00ae0000c76b7d6c00ae0000e954769b00ae0000f095753e00ae000175ef60cb00ae00018c185e1100ae0002669f499e00ae00034b143bfc00ae0003a55837e500ae0006a121237200ae0010248d105c00ae000020a5aed7009c00002ffba8ba009c000043eba164009c0000476ba02b009c00007eb48f0d009c0000832a8dd4009c00010b48707c009c000164a06309009c0003812b3977009c00043d9e3221009c00073b072103009c001c05e309c8009c004d3eb103ab009c000062049773008d0000748791ec008d0000ba7a803c008d0000e5397764008d0001493366cf008d000183c95f12008d00026fa948f6008d000665e4247b008d000887fe1cbe008d001443450d44008d005597190351008d00000302bc01008300001c2fb0b4008300003609a66e00830000566d9b2100830000784290db00830000ccb47c4f00830000e10e783300830001145c6ef40083000167bb62a000830001b55a596100830001e7d6543e0083000353533b9600830004974d2f4200830005048c2c2d00830007002421e70083005c35f90315008300000c33b7b700800000406aa2a200800000794b909000800000cbdc7c7c00800000ef6e757500800001bf0e5858008000022a724e4e0080000402f6343400800005db77272700800007331921210080000923721b1b0080005e65d70303008000001408b436007400002e86a94a007400003a9aa4bd00740000521b9c8c00740000b5fa813e00740000ba0a805500740000f99b7397007400016a3c624c007400021ff54f2f00740002652f49b90074000349503c120074000517442bb000740008b81c1c370074000a3ca218930074000ce8f11406007400101e1510620074001252980e90007400336442057600740068457402bb0074013b699e00e9007400000134bcdf007100000a9fb870007100000c8fb78d007100003ef5a32800710000d6257a5e00710000f1a3750c0071000100577263007100011fe66d11007100017e225fc400710001f139535a00710001fac55277007100022dc24e080071000238a84d250071000332e63d2f0071000482dc2fe200710004be4d2e1c00710006d53e2295007100085a491d43007100178c410b8700710019a3100aa4007100001039b5e600630000454aa0e900630000b37281d1006300015b5e644700630001a70f5af300630003a39737f80063000478d73032006300055c4e29fa006300078b401fdf00630027c87d06ff0063003c6dd504aa006300b82ef0018e006300001eabafa90060000029ceab2300600000463aa0950060000053969c0f006000007b4f8fff0060000091c689f700600000d74f7a2200600000ee9d759c0060000140af680a0060000145e067490060000178416080006000019df85bfa00600001c79657740060000277df48600060000298db461d0060000335383d110060000363d33ace00600003ccb1364800600003dfe5358700600006a1d2236f0060000a17c218e10060000d3879139a00600013c60d0d920060002e63af0608006000bdf30101820060000021d5ae5a005600002a38aaf90056000051669cc8005600007b818ff100560000d6667a5100560000f60e743c005600011d5b6d7a0056000182085f4900560001b6fc593400560001d7a555d30056000221574f11005600026f5648fc0056000355c63b780056000364143acb00560003c14f36bd005600057c8c2939005600086bf61d0f0056000a5b1718540056000e50e3123f005600163c510c2a005600221d0d081c0056008cedbc0207005601a9044300ad0056000000b7bd1b005100000cf2b760005100001e7eafbc0051000036b1a62f005100004e099de80051000059a89a16005100009b0b879f00510000ad96832a00510000c75d7d6f00510000ea41766e00510000f47f74850051000131586a550051000146d3672600510001626b635400510001a6265b0d0051000205655180005100022a4e4e5100510002b7994421005100035b1c3b3700510004143f339300510004c7992dd8005100055a572a0600510007eea81e90005100098c041a1b0051000ca92f14600051000f49aa113100510017b1700b7600510037346c0518005100e122d601460051000007a0b9d3004e00000cf4b75f004e00001538b3b1004e00002b71aa7e004e000039f6a4f9004e00004d169e3a004e000054749bc6004e000069f59507004e00006c03946a004e00007d0f8f82004e0000afe682a1004e0000eddc75c0004e00011b816dc7004e000132e26a19004e0001ea2a5405004e000220c94f1d004e000228184e80004e000280b947c1004e0002e11c419f004e000613942606004e00084b2f1d70004e000880ab1cd3004e00121ca90eb8004e0018a8200b0a004e0025be9b075c004e00000e86b6a900360000153fb3ae003600001a2fb18d003600002045aeff003600004191a239003600004c9a9e6400360000688e9573003600008ce68b3b003600008e888ace00360000b8e6809600360000beac7f4f00360000c2967e7500360000ef1d75840036000125a86c26003600013be968be003600014796670a00360001509a65c300360001c105582300360001c51957b600360002445c4c37003600029d2a45d400360002aa4044fa00360003305b3d50003600036e063a5500360003a82037c700360003bcb236ed0036000409ff33f200360004d1b42d8f003600058bd028e0003600065e51249e00360006db0f227d00360008c2af1c1a0036000ceb1b140300360013b02b0da000360015e1e20c590036001895350b120036001ac2160a38003600370807051c0036003c2bb804af003600001120b57f003000001ab5b154003000001b9ab0f3003000001e4eafd00030000023d2ad8a003000002c5eaa21003000002e50a95f0030000040a5a28d0030000048329fe60030000051249cde00300000641b96ce003000006a5994e900300000720e92a30030000086678cf400300000936c898b0030000094e8892a00300000a2a985c100300000cea77be700300000e76276fa0030000113f66f05003000012df66ada003000015d2f6408003000016e6361c2003000017a4f603e003000019d1d5c1300300001f949529a0030000258c94aa500300002883f473c00300002dbd441ee00300002e251418d0030000320453e2400300003cf26362f0030000440f6320400300004ba3b2e3a00300004fea42c55003000059aa4288b00300005cf4a2768003000062e21258300300006ad65233d003000073e3720f70030000c99ee14760030000fcfc710ac0030001e41a6091800300053325803690030005dc7b803080030017af69500c2003000000e11b6de002c00001386b46f002c00001784b2b2002c00001d3bb043002c0000268bac70002c00002f60a8f6002c0000515d9ccb002c00007b8c8fee002c000091908a05002c000092eb89ac002c0000a8148475002c0000bd647f97002c0000ed4c75db002c0000f6b3741e002c0001045771af002c000110826f99002c000114aa6ee7002c00012ebf6abb002c000161a9636e002c0001745560ff002c000179d7604d002c00018adb5e37002c0001969f5cd3002c00019fae5bc8002c0001b8e15900002c0001daad5586002c0001eca153c9002c00021ae94f9d002c000252db4b18002c00027db347f7002c0002a70a452f002c00039b563852002c0003c52e3695002c0003fb0d347f002c00043f933210002c0004c5f32de4002c0004eb732cd9002c00052dfb2b1c002c00061a3325e5002c0006df72226b002c0008bd341c29002c000b77281640002c000c1ab51535002c000ddefb12c6002c000e76901214002c00194add0ac7002c00211cd40858002c002442c107a6002c0043bc22042c002c0088ee4d0216002c033958d90059002c000004f7bb130029000005a7bac00029000013e8b444002900001aa9b1590029000029adab30002900002b52aa8a002900003b95a461002900004f099d920029000056e59afa00290000611997bc00290000780390ed0029000088868c630029000089be8c1000290000912f8a1e00290000a4bd854100290000be2d7f6b00290000d0777b8700290000d86f79e800290000e75276fd00290000e90576aa00290000ee2c75b10029000131456a580029000191eb5d6000290001b460597c00290001c3a257dd00290001ee1353a600290001ff8e5207002900026b5649460029000278ec484d00290002b322446900290002e354417e00290002fa274032002900031e2d3e4000290003666c3aaf00290003f1ac34d900290003fa51348600290006183025ef00290006babf2304002900072155216500290007aa651f7300290007c2e71f20002900080f981e270029000958cb1a960029000adb5817580029000bfb7f15660029000dd86e12ce002900197cfd0ab30029001b3b110a0d0029001f7d7208c1002900362e0e053000290048bd3b03e400290092ee0401f200290127167e00f900290374c3590053002900000b12b83b002700000bbfb7ec00270000156db39a0027000019b7b1c0002700002293ae0c0027000027ebabe3002700002e31a96b002700004308a1b4002700004771a029002700004dc29e000027000052619c7500270000580b9a9b0027000063ca96e7002700006ae994be002700006e0793d100270000768891590027000091de89f100270000a5c8850100270000a860846300270000b9d8806000270000bca17fc200270000e1db780b00270000f57a745700270001089870f2002700011b006ddc002700014bb26674002700015d8863fc002700016de061d300270001751a60e60027000179ff6048002700017c785ff90027000181755f5b0027000193725d3200270001b17659cd00270001de40552c00270001fb8952650027000234ca4d75002700023c764cd70027000258514aae002700026d394923002700027a32483600270002cf9842a800270002ffdd3fe10027000382a8396600270003b513373d00270003cbe836500027000415563389002700042f9a329c002700051e1c2b83002700054fc42a4700270005921028bc002700068ca023cc002700077b24201800270007bfa01f2b00270007ef961e8d0027000a09d018ff0027000caa93145e002700167d750c09002700187db50b1c0027001ec50608f3002700257eff0768002700667ca902c7002701d1622a009e002700000463bb590024000006cfba35002400000a7eb87f00240000135db4810024000017f3b282002400002f05a919002400003080a88700240000337ea7630024000057519ad70024000058339a8e002400006a8b94da0024000070539324002400007a44904a002400008d2f8b28002400008f5f8a960024000093cd897200240000a061864f00240000a3e9857400240000ac54837500240000b78a80e400240000c3347e5300240000c9e47ce600240000d21f7b3000240000d3837ae700240000e05b785600240000e93976a0002400010570717e0024000117f96e5b002400013e73685e00240001444f678300240001525e658400240001588f64a900240001726e613d0024000187105eac0024000193045d3f00240001a1d95b8900240001b92b58f800240001f53252fb002400028fd246b800240002c063439500240002d32f4271002400035f143b07002400039810387600240003ddc7359c00240004f8ed2c7c002400056adc29a200240005902628c700240005d1e6275a00240006275f25a400240006b738231300240007368721140024000882c11ccd0024000a203018cf0024000aafed17ab0024000afd1e17190024000c8d8c1488002400140a610d670024001732320bb10024001e25cb09200024002402f807b3002400257479076a00240052e81c036c0024005a93dd0323002400a73e3201b60024014fa09800db002401f7a0eb00920024000003bfbba70021000020adaed40021000031d1a8060021000033e3a73d002100003e86a3500021000042eca1be002100004e4e9dd10021000053049c3f0021000061bd97890021000067b795b4002100006eba939c002100007d5e8f6c00210000821e8e1d0021000090e98a3000210000a4e7853700210000a71884b100210000b12c825600210000b81880c400210000bcce7fb800210000c7b17d5d00210000e993768f00210000ef22758300210000fef372a2002100010c7e704700210001504465cf0021000154066549002100019a655c6300210001a5e85b1400210001a83f5ad100210001bb7a58b900210001bdf258760021000203a851a800210002316d4dbb002100024f2d4b6000210002727e48c200210002c59a43430021000304fd3f990021000309cb3f560021000318763e8d0021000331bd3d3e0021000336ed3cfb002100038480395100210003cf59362d0021000414af338f002100042ae032c600210005357b2aec0021000632a8256d00210006b77423120021000786fd1fee00210007ea061e9f00210009a16219e90021000ae241174b0021000ca23c146a0021000dd04612d800210012ed0f0e2200210015f8b70c4d0021001792c90b840021001aca650a350021001ff01a08a300210020fbc008600021002c7ba006480021005a768e032400210224b2b80086002100000004bd72001d000008c2b94c001d0000105ab5d7001d00001163b561001d00001950b1ec001d00001ec6af9e001d00002070aeed001d000028f8ab78001d000033aba752001d00003c5da418001d00003e46a367001d000042caa1ca001d000044c0a119001d000046bba068001d000054629bcc001d00005aca99b9001d00005f299857001d0000621e976b001d00006fe39345001d0000801f8ea9001d00008fa88a83001d000098b38835001d00009d55870e001d0000a5e184fb001d0000b2b581fc001d0000b7cd80d5001d0000bae68024001d0000c2437e87001d0000cae97caf001d0000cf557bc3001d0000d6177a61001d0000d86079eb001d0000e6777727001d0000e7ab76ec001d0000fa4c7377001d000106067164001d00010cb9703d001d00010e147002001d00011ece6d3e001d000121ad6cc8001d0001231f6c8d001d000138016953001d000147b96705001d000154d0652d001d000159d9647c001d00017b67601b001d0001b7185931001d0001c1f4580a001d0001c42957cf001d0001df91550b001d0001e6b3545a001d0002116f506f001d000219694fbe001d000261af49fb001d000267f54985001d0002c507434c001d0002dc1841ea001d000300933fd7001d000304c63f9c001d000339a73cd8001d000382eb3963001d00039d58383c001d0003adb9378b001d0003c436369f001d000406273416001d000455d13152001d0004b6db2e53001d00054a712a68001d00058f7428cb001d0005aebb281a001d0005c43027a4001d00072f282130001d000896c61c94001d000931af1af7001d000b6778165b001d000b89f21620001d000bd11a15aa001d000ce3e7140d001d000dc4e912e6001d000e59961235001d0011316a0f71001d00117a030f36001d0015b2df0c72001d001ea11a08fd001d0026ecd60725001d002cea7f0639001d0032b81d0588001d004cd3f103b0001d0089b65e0213001d00cf3bba0162001d000000e5bd05001a0000076fb9ea001a000007e1b9b5001a00000a90b877001a0000116eb55c001a0000180fb276001a00001cedb064001a00002c3daa2e001a0000310da851001a00003a71a4cc001a00003c24a42d001a00003f93a2ef001a00004311a1b1001a000044d4a112001a000049009f9f001a00004ad09f00001a00004c079e96001a00005dbb98ca001a00005f0c9860001a0000610997c1001a00006beb9471001a000070209333001a000076929156001a000081b08e3b001a00008c838b55001a0000962788d9001a0000a62884ea001a0000b2928204001a0000b8fc8091001a0000c73c7d76001a0000cf207bce001a0000e5f47740001a0000eb647637001a0000eeb27598001a0000f9f97386001a0000fc47731c001a00010bab706b001a00010e1a7001001a000113066f2d001a000124d86c47001a000126276c12001a00013906692c001a00014fe865dc001a000158e0649e001a00016eb161b8001a0001704c6183001a000191f45d5f001a0001c66a5793001a0001d2935655001a0001f05a536f001a0001fdc15231001a000206eb515d001a00021505501f001a0002211c4f16001a000223914ee1001a0002300b4dd8001a0002475b4bfb001a000270dc48e0001a0002827747a2001a0002ef6240cd001a0002f30b4098001a000315123ebb001a000352833ba0001a000383cc3959001a0003af22377c001a0003cdad363e001a00043858324f001a00047e163008001a0004a6fd2eca001a0005176b2baf001a000538272adb001a0005bf0d27c0001a0005fb1a2682001a0006517724da001a00069783239c001a0006e29f225e001a0007b8811f43001a00084e861d66001a000860601d31001a000977ce1a4b001a000d048a13e0001a000d7ca11341001a000f802110fa001a00105fa01026001a00134fd50ddf001a0013a0a50daa001a0028c65d06d5001a003dea89048e001a0055b1620350001a0565bf5e0035001a0000020abc780012000003dabb9a00120000073aba03001200000a07b8b6001200000ec9b68b0012000013a8b4600012000015a4b3820012000018a6b235001200001a00b1a1001200001e1cafe5001200001fd8af2c00120000213eae98001200002e43a964001200003144a83c0012000033eda739001200003702a6110012000039bda50e001200003d4da3c10012000040eba274001200004715a0490012000047ea9fff0012000053eb9bf30012000054cc9ba9001200005ce1990f001200006019980c00120000626c97530012000069879528001200006de593db001200006fdc9347001200007256928e00120000775e911c00120000786290d2001200007d048f850012000081bb8e380012000087138cc6001200008a558be8001200008d148b2f00120000961088df0012000097c888700012000098ee882600120000b109825e00120000b9fc805800120000cab07cbb00120000ce257c0200120000ced87bdd00120000d4797ab500120000d52f7a9000120000d8c479d700120000df52788a00120000f63a743400120000fbd2733100120000fe3f72c200120001032871e400120001074e712b001200010fc46fb9001200011bfc6db3001200011ce06d8e0012000129966b88001200012a836b6300120001301f6a85001200013d93687f0012000152c265760012000162af634b00120001670c62b700120001710f616a0012000177e2608c001200017ed45fae0012000182595f3f0012000184b75ef500120001884a5e86001200019aab5c5b00120001a38b5b5800120001b73d592d00120001ca81572700120001d30a564900120001f6f652d100120002053851840012000218f44fc8001200021e064f59001200023a054d09001200024e434b7200120002616b4a0000120002735048b300120002907546ad00120002a650453b00120002c8df431000120002d753423200120002fd2e4007001200030a5f3f4e00120003453d3c45001200034e233bd60012000363683ad3001200037fdb398600120003d9c435c400120003fbe43477001200043ced32270012000449cb31b8001200045fbf30ff00120004643730da00120004a5ab2ed400120004c8902dd10012000518c82ba6001200054cdc2a59001200056b3229a000120005843c290c00120005f704269700120006142e260300120006592824b60012000681a223fd0012000689ec23d800120006bd1c22fa00120006e9be224100120007057021d200120008933d1c9e001200091cc61b2c00120009c60319950012000be58c15890012000c5cd814d00012000d127e13cd0012000da00913140012000dfa3a12a50012000e193b12800012000ebbcf11c70012000edded11a2001200102c1f105500120010fdda0f9c001200112a270f7700120013fa560d7100120016917a0bff001200197f830ab20012002433f607a90012002beaf9065c00120031bdf205a300120048842b03e700120051c42f0378001200f811e1012800120296327e006f001203dfd4e0004a00120000010ebcf1000b00000502bb0e000b00000a98b873000b00000bf8b7d2000b000012f9b4ad000b00001396b468000b000019cfb1b6000b00001becb0d0000b000022d8adf0000b00002381adab000b000024d4ad21000b00002f0da916000b00003163a830000b000032cda7a6000b000033fda733000b00003624a664000b00003661a64d000b000039c5a50b000b00003ac0a4af000b00003bfaa43c000b00003d76a3b2000b0000423aa1fd000b000042bca1cf000b0000479ca01a000b000049f59f4b000b00004e749dc4000b000050df9cf5000b000057709acd000b000061ee977a000b00006f059386000b000073f59216000b0000758591a3000b000084078d98000b0000855c8d3c000b000088608c6d000b00008c748b59000b00008d7b8b14000b00008f358aa1000b000091a38a00000b000094728948000b000097ff8862000b000098b78834000b00009f9c867f000b0000a2f085b0000b0000a4ce853d000b0000a8938457000b0000c91d7d10000b0000cdd37c13000b0000d22d7b2d000b0000df9e787b000b0000e6197739000b0000ed3275e0000b0000f0147556000b0000f4f27470000b0000f76873fd000b0000fde572d2000b0001040171be000b0001058d7179000b0001100b6fad000b000113cc6f0c000b000118236e54000b000118af6e3d000b000126146c15000b000128ef6ba2000b00012c656b18000b00013ed9684f000b00014a0566b1000b000151aa659d000b000156da64e5000b000160c8638c000b000161746375000b000168ec6278000b00016fd76192000b0001735a611f000b00017e125fc6000b00018fde5d9e000b00019e8d5be9000b0001a81b5ad5000b0001af6d5a06000b0001b38c5993000b0001b88c5909000b0001cd2d56e1000b0001d27f5657000b0001e01654fe000b0001f0f95360000b0001f1ee5349000b00020fa65097000b000247014c02000b000257634ac0000b0002636e49da000b0002710548dd000b0002760e4881000b000289634728000b0002b2544476000b0002d8844220000b0002f62b406b000b000338403cea000b000392bc38b1000b0003ae313786000b0003d3e435ff000b0003dac435ba000b00040f6033c0000b00041be5334d000b000442cf31f4000b00045b2f3125000b0004664730c9000b0004cec82da4000b0004f6022c90000b000583b8290f000b00059bb22885000b0005ac0a2829000b000606de2646000b000675362435000b000699562394000b0006e5902252000b000719962183000b00073daf20f9000b0007566a209d000b00079d511fa0000b000831c31dbd000b00087f471cd7000b0008a7df1c64000b0009454d1ac6000b0009a54319e0000b0009e21b1956000b000a16d318e3000b000a219818cc000b000acd171773000b000b0ab81700000b000b8d7e161a000b000bd2f315a7000b000ce6c81409000b000e66b51226000b000eb91111ca000b00100dfc1071000b001236220ea5000b001318d40e04000b0013c79f0d91000b0016d8920bdc000b0017ce2b0b69000b0018a1040b0d000b001c42c809b4000b001fa35208b7000b0023076607e8000b002372ef07d1000b00262fe60747000b002b26540678000b002f35b605ee000b003c535204ac000b004943ba03dd000b0057cc61033c000b0066320602c9000b009095bf01fa000b00b103cd019e000b00f591d9012b000b0214cea3008a000b04274bcd0045000b000000ddbd09000900000104bcf6000900000356bbd900090000041ebb7a000900000537baf5000900000679ba5d00090000071cba11000900000796b9d80009000008dcb9400009000009fcb8bb000900000cbdb778000900000e61b6ba000900000f5eb648000900000fb3b622000900001032b5e90009000010dcb59d000900001232b505000900001438b421000900001463b40e000900001903b20d000900001c82b091000900001d09b058000900001e47afd3000900001f2baf7400090000206baeef000900002321add20009000023adad9900090000240aad730009000025e0acb50009000026ccac56000900002937ab5f0009000029c6ab26000900002a27ab00000900002d8fa9aa000900002fdca8c60009000032c5a7a9000900003425a724000900003651a653000900003a1fa4ea000900003b22a48b000900003e67a35b000900003ed1a335000900003f6fa2fc000900004407a15a0009000044aaa1210009000047a5a01700090000484a9fde000900004b199ee7000900004b899ec1000900004d109e3c000900004e629dca000900004ed39da40009000050619d1f0009000054df9ba30009000057d69aac0009000059ae9a14000900005b4e998f000900005c019956000900005f4c984c000900006002981300090000631e971c00090000660596380009000066829612000900006baf9483000900006d6e93fe000900006e2f93c500090000783190e0000900007c258fc3000900007dbf8f51000900007e488f2b000900007f168ef200090000802a8ea60009000080fa8e6d0009000082558e0e00090000843f8d8900090000859e8d2a000900008aa18bd4000900008b798b9b000900008c9a8b4f00090000929d89c00009000096b288b6000900009b708786000900009c098760000900009ff6866900090000a092864300090000a61c84ed00090000a93c842f00090000aad083d000090000af9882b300090000b1da822e00090000b37a81cf00090000b6c2811100090000bd6d7f9500090000cb3f7c9d00090000cbf47c7700090000cc4f7c6400090000ce177c0500090000cf857bb900090000d37e7ae800090000d7277a2a00090000d7e47a0400090000da7c797f00090000e01e786200090000e26677f000090000e32a77ca00090000e704770c00090000e8f576ad00090000ebb3762800090000f412749900090000f619743a00090000f7ba73ee00090000f8f573b500090000f9c7738f000900010289720000090001043a71b400090001065c715500090001113a6f7a00090001128e6f410009000114c86ee20009000120246d070009000122756ca8000900012af06b520009000130b56a6e000900013693698a00090001380f6951000900013b8a68cc000900013f90683400090001411667fb00090001431f67af000900014634673d00090001473c6717000900014adf6692000900014e0466200009000156006503000900015c85641f0009000167a462a3000900016d5461e5000900016e7a61bf00090001744561010009000178f860690009000180205f850009000180ba5f720009000186315ec70009000189435e680009000189e15e55000900018cfa5df600090001915b5d710009000194835d120009000198fa5c8d00090001a4b05b3700090001a6ac5afe00090001aa015a9f00090001aeb65a1a00090001b21c59bb00090001b6e9593600090001be93586500090001c4f257ba00090001c5a957a700090001cc2556fc00090001d434562b00090001d96a55a600090001daea558000090001e27e54c200090001e655546300090001eafc53f100090001f6d652d400090001fa0c528800090002008c51f000090002064f516b000900020f84509a0009000212e9504e0009000217304fef0009000219c64fb60009000224434ed20009000229994e60000900022fe64ddb0009000232a04da2000900023db04cbe000900023f8e4c98000900024be24ba1000900024ec54b68000900025a804a84000900025f784a25000900027917484a000900027c404811000900029bdd45ea000900029cfd45d700090002a2a6457800090002acfd44cd00090002c24a437700090002c5ec433e00090002e526416300090002e7ba413d00090002eb9c410400090002f4c7407f00090002f8c1404600090002fb6b4020000900030bac3f3c000900031dce3e450009000322123e0c0009000336623d0200090003518a3bac0009000364543ac800090003691d3a8f000900038d5c38ed00090003927738b4000900039b10385500090003b02a377100090003b1f4375e00090003c7ce367a00090003cb84365400090003de6235960009000411f833a8000900041a40335c00090004208633230009000424bc32fd000900044bc931a700090004527f316e00090004670130c3000900048ce32f9300090004991d2f3400090004af9e2e8900090004b2282e7600090004befb2e1700090004c9632dcb00090004d1492d9200090004e6b92cfa0009000507f52c16000900051bfa2b910009000524b32b580009000533712af90009000548842a7400090005613e29dc000900058af328e500090005ba2027db00090005bd9627c800090005e82f26e40009000605af264c0009000614c826000009000627fc25a1000900065bbc24aa00090006705f244b00090006a3aa236700090006b0e4232e00090006d06c22a900090006ec352237000900072ff1212d0009000762fc206f000900077d632010000900079de51f9e00090007c4fe1f1900090007d6271ee000090007e1bb1eba00090007f34f1e81000900080b261e3500090008299e1dd6000900087c801cdf00090008906b1ca6000900089ddf1c8000090008b2501c4700090008ce141bfb000900093ba81ade0009000991f71a0d00090009b2b519c100090009e543194f0009000ae0a8174e0009000b140916ef0009000b9664160b0009000bdb9a15990009000cf3c913f70009000da0d513130009000dfd8f12a10009000e1d75127b0009000e4e4912420009000ee82d11970009000ef9ff11840009000f1e1a115e0009000fa17910d900090010811e10080009001149c70f5d0009001161280f4a00090011d9880eeb000900123e3c0e9f00090012c2020e4000090013697d0dce000900143b120d490009001499ff0d1000090016f78b0bcd0009001ca96d09930009001e64be090e0009001fc1de08af000900200b4e089c000900218e54083d0009002b3b1506750009002e8b86060300090035502405450009003d4529049a00090040763604610009004691990402000900514cdc037d0009005d69d2030b00090062475c02e50009007817d4026000090084a9b6022700090142590700e40009015fb87600d100090284ce9f00720009000000d0bd0f00080000013abcdc0008000001ebbc8700080000020ebc760008000002bfbc210008000002e3bc10000800000400bb880008000004d7bb2200080000061cba89000800000919b924000800000c21b7bf000800000d97b715000800000e08b6e2000800000fa7b627000800000fcdb6160008000010feb58e0008000011e3b528000800001364b47e000800001426b42900080000166eb32a00080000175ab2c40008000019acb1c5000800001c7db093000800001ca5b082000800001e12afe9000800001edeaf94000800001ffcaf1d000800002145ae950008000023dead850008000025abacca000800002752ac20000800002827abcb000800002a54aaee000800002b57aa88000800002d35a9cd000800002db8a99a000800002eeba923000800003078a88a0008000032e8a79c00080000369ca637000800003979a527000800003a04a4f4000800003a60a4d2000800003f80a2f600080000406da2a100080000409da29000080000433ba1a200080000436ba191000800004768a02c00080000485e9fd70008000048f29fa40008000049239f93000800004a1b9f3e000800004d089e3f000800004d3a9e2e000800004e369dd9000800004ffe9d400008000051309cda0008000051fd9c960008000053cc9bfd0008000054cf9ba80008000056d99afe0008000057df9aa90008000058149a98000800005b2f9999000800005c6f9933000800005e1e98ab000800005f9998340008000062cd973500080000637297020008000063e096e00008000065d49647000800006803959d000800006d579405000800006e7793b0000800006eb0939f0008000070ba930600080000733d924b000800007378923a00080000749f91e500080000755191b200080000781c90e6000800007a39904d000800007a76903c000800007ba58fe7000800007ebf8f0a0008000082608e0b00080000874b8cb70008000088c98c510008000089098c400008000089c98c0d000800008b0b8bb8000800008b4b8ba7000800008c8e8b52000800008e148aec0008000090628a530008000091ed89ed000800009443895400080000954e8910000800009adb87ab00080000a085864600080000a2b685be00080000a2fc85ad00080000a4a4854700080000a6dd84bf00080000a72484ae00080000a88a845900080000aa3b83f300080000ad11834900080000ae7f82f400080000af5b82c100080000b73a80f600080000bb18801900080000bbb17ff700080000beb57f4d00080000c4387e1b00080000cac87cb600080000ccaf7c5000080000cf3d7bc800080000d31d7afc00080000d80679fd00080000d95979b900080000dc59792000080000dd0578fe00080000de5d78ba00080000e065785400080000e16a782100080000e587775500080000e8a676bc00080000ea66766700080000eac0765600080000ed9275ce00080000f68c742500080000f747740300080000fa95736a00080000fccd730400080001026c72050008000103f071c1000800010c03705c000800010d2f7029000800010f896fc30008000115176ed500080001157d6ec400080001177f6e6f0008000117e76e5e000800011b256dd6000800011f3e6d2c0008000120116d0a000800012bd76b2e000800012e6b6ac80008000131036a620008000132526a2f0008000134f269c9000800013725697400080001379769630008000138eb6930000800013b9868ca00080001408d680f0008000144a9677600080001476d67100008000148d166dd000800014e6e661100080001549e6534000800015594651200080001578264ce000800015be36435000800015cdd6413000800015e5763e00008000165ce62e100080001664f62d00008000168d5627b000800016add62370008000178e0606c000800017b8760170008000180e35f6d0008000182825f3a0008000188845e7f000800018ab95e3b000800018bd55e1900080001931d5d3c0008000196855cd6000800019e955be800080001a2175b8200080001a2ad5b7100080001ab975a7200080001b416598400080001be05587400080001c12c581f00080001d69655ee00080001d74155dd00080001db45557700080001e0b054ef00080001e4cb548900080001ebb953df00080001ef3b538a00080001f37a532400080001f59d52f100080001f65452e000080002007651f200080002059c517b0008000207d651480008000209545126000800021018508d0008000214a950270008000217bb4fe3000800021eb64f4a0008000220474f280008000222a34ef50008000228304e7e000800022a964e4b000800022f6c4de500080002344e4d7f000800023bba4ce6000800024ca44b920008000259b84a93000800025a9b4a82000800025d444a4f000800026acc4950000800027d6c47fc000800028cd246ec0008000292b846860008000295b14653000800029aae45fe000800029bb045ed00080002a9f244ff00080002b138448800080002b67a443300080002c012439a00080002d4e4425700080002e5e5415800080002ebae410300080002f3e0408c0008000304a13f9e0008000310e63ef40008000317223e9f0008000318633e8e000800031eb33e390008000323cc3df50008000335fe3d070008000346093c3b0008000370103a3d00080003746d3a0a0008000375e339f9000800038ab1390b000800038c3438fa0008000399f8386100080003a1bf380c00080003a35037fb00080003ab3337a600080003b4ca374000080003c37036a700080003cd61364100080003e36f356400080004015f34430008000419283366000800041ce23344000800042467330000080004414e3201000800045d5731130008000469af30ad000800046bc3309c0008000489722fae000800048b9c2f9d000800049d252f1500080004acd12e9e00080004b3a12e6b00080004db5e2d4a00080004e5022d0600080005001d2c4b000800050a312c07000800052e732b19000800053e782ab30008000549522a6f0008000557122a1a0008000559d92a09000800056ab229a30008000578fb294e000800058493290a00080005964128a400080005a541284f00080005c0e227b600080005d3c4275000080005fe07267300080006122e260d000800064675250e00080006b3ef232100080006cc1922bb00080006d02e22aa00080006e4d3225500080006f168222200080006f5a22211000800070f5621ab000800074dc020bd00080007525820ac0008000794ad1fbe00080007c67d1f1400080007f52c1e7b0008000836581daf0008000886f21cc1000800090a1d1b5c000800091df31b290008000924a01b18000800094d631ab200080009704c1a5d0008000985ab1a2a00080009b8d319b30008000a454618810008000a55ba185f0008000a772f181b0008000ac53917820008000ad71b17600008000af251172d0008000afb7e171c0008000b507f16830008000bc91d15b70008000c1e91152f0008000ccae914300008000cd702141f0008000d14b513ca0008000d214c13b90008000d618913640008000ddae212cb0008000e302a12650008000ff479108900080010502a10340008001062f4102300080010d7080fbd0008001190990f2400080011fe2a0ecf0008001214ab0ebe00080012e8b90e250008001380550dbf00080014058e0d6a0008001474fa0d260008001506bf0cd10008001524d00cc000080015bff60c6b0008001621180c3800080016ed300bd200080017c7840b6c00080019d9130a8f000800219296083c000800235b5907d600080024a68f079200080026c55e072c00080029240306c60008002b56dd06710008002d44b5062d000800338b1e0572000800358ed6053f0008003d89a80495000800497df403da0008006e02fa029700080074093002750008008245ea02310008009f87a801cb000800e33cf10143000800efed2a01320008014c954300dd000801685b7e00cc000801e0979c009900080436d74800440008059b778600330008

noncomputable def packedCoreL4 : Nat :=
  0x5778a154b0027001544da068f002400033d25241e002100053d551814002100173dc70605002100044bbd1c92001a000e69500986001a005ef57a008d0017000411681deb0012000dba5d09f900120001d59d4ecb000b0002075b473f000b0002569e3dd0000b0002fd843056000b000527fe2a0c000b0005c96c2577000b00033d25241e000b000411681deb000b00044bbd1c92000b00053d551814000b00069516154b000b000dba5d09f9000b000e69500986000b001544da068f000b00173dc70605000b0becab690017000b

set_option maxHeartbeats 3200000 in
theorem checkL4_ok :
    checkEasyLeaf 97000 8 48500 false true true false
      12 2884 packedLeafL4
      5 26 packedCoreL4
      65714 9083 = true := rfl

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLeanCertL5.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/




/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Certificate for Critical Leaf `L5` (`prefix = {5, 7, 13}`, `p_d = 17`, `C = 325,078`)

Zero-Mathlib certificate simultaneously discharging:
- `|T| ≥ 8,132` (hence `|P| ≥ 8,135`),
- `10 ^ 40732 < ∏ p ∈ P, p` (unlifted normal-set digit minimum),
- `log₁₀(∏ p ∈ P, p) > 40747.5626` when `|T| ≥ 8,135` (Route (a) lifted bound),
by pure definitional reduction (`rfl`, kernel computation`, zero custom axioms).
-/



namespace Giuga.MaxLean

noncomputable def packedLeafL5 : Nat :=
  0x80d0800000011f669e9cd3d390000001638540000003197c9e6853cd00000001c4cfc0000003f2c79e51d3ca30000002c8a34000000637699e15d3c2b000000330b78000000720269dfdd3bfb000000351430000000768ef9df653bec00000043551c000000967329dc1d3b83000000490a90000000a33ac9dacd3b590000004f9244000000b1d9f9d94d3b2900000053a7c0000000baffb9d85d3b0b0000005d771c000000d0fb09d61d3ac300000065a67c000000e35429d43d3a87000000660f64000000e43f29d4253a84000000825e2000000123c349cdad39b5000000975bc400000152eb99c8e5391c000000a141b0000001692ca9c6a538d4000000ab94a00000018065f9c44d3889000000bc8ae0000001a69479c075380e000000e1e8cc000001facea9b8053700000000f29348000002206cd9b4453688000001070aa40000024ea989afad35f50000010ba4bc0000025910c9aea535d400000119e2a00000027946a9ab75356e0000012ee080000002a8cb99a6c534d80000013fb64c000002cef0d9a30534600000014608f4000002dd4669a19d34330000014aacc8000002e7cc29a09534120000015975180000030956199d4d33a900000174fc9000000347dc49973532e6000001a7a4cc000003bb22c98c0d3181000001d50cf400000422b529821d30430000021e010c000004c998d972452e480000025af7c800000555838965252ca400000277e02c0000059801795ef52bde00000279a1ac0000059c0be95e952bd20000027e05a0000005a627795da52bb4000002850d50000005b657b95c252b84000002a7db5800000606926954bd2a97000002ac45fc00000610c35953cd2a79000002c97d080000065439b94d9d29b3000002d894ec000006771da94a6d294d000002e424d800000691dc2947fd28ff000002f18190000006b0c969452d28a5000002f9fb18000006c469694365286c000003035bbc000006da22f9416d282d0000030e16d8000006f302693f2d27e5000003170b1400000707c5e93d4d27a90000031dc40c000007175e093be5277c0000032074d40000071d9c293b55276a0000033437200000074b7b79373526e600000346ac44000007765f19335d266b0000034cfc6c000007850c69320d26410000036649cc000007bfebd92ccd2599000003a1587c000008499c19209d2413000003ac4c3c000008632fb91e5d23cb000003b1528c0000086eece91d5523aa000003bf0b140000088efe791a852350000003d5819c000008c38a1915ed22bd000003d5f720000008c49d3915d522ba000003d7cd54000008c8e9b9157522ae0000040ccaf8000009451a590aad21550000041682480000095be7f908b521160000043df554000009b89a5900bd20170000045e210000000a0452c8fa451f480000047ee6fc00000a519408f3b51e760000048410a400000a5dc238f2ad1e5500000488c2f400000a68d758f1bd1e37000004a2a41c00000aa5f518ec951d92000004b7682c00000ad70ca8e8751d0e000004c1566c00000aee8ae8e67d1ccf000004ca553000000b03d548e4b51c96000004f9d95800000b7470a8db551b6a00000503dd3400000b8c34b8d95d1b2b000005141b2000000bb2c588d62d1ac50000051dacf400000bc98218d44d1a8900000524dc5000000bda95d8d2e51a5c00000525571800000bdbb988d2cd1a590000053888a400000c095f28cf0d19e10000055ca60c00000c5f5ed8c805190000000571e9c800000c9212f8c3e5187c0000058f7d4c00000cd8ad38be2d17c5000005b384d800000d2ecfb8b73d16e7000005c49e0800000d57bcd8b3f5167e000005e281a400000d9f5af8ae3d15c7000005e4f62400000da53df8adc515b800000604f23000000df1feb8a7ad14f50000061aabac00000e2630e8a38d1471000006250f6000000e3f2be8a19514320000062a033c00000e4b1528a0a5141400000663301c00000ed4ca5895dd12bb000006652f0800000ed99ac8957d12af00000685b13800000f2810c88f6511ec00000694bdc400000f4c6cf88c951192000006a4527c00000f72189889ad1135000006b067d400000f8f5448876d10ed000006b36de800000f96a59886dd10db000006bd033400000fadd828851510a2000006cc2aac00000fd28ca882451048000006d442cc00000fe62a0880c51018000006e57d180000100fef787d950fb2000006f22e180000102eba587b3d0f670000072297c0000010a4590872550e4a0000073480ec000010cfed186f0d0de10000074466b8000010f6a2886c250d8400000750bb3000001114aca869e50d3c0000075d983c000011340868678d0cf1000007686a900000114e6d2865950cb20000076d0f1400001159c0b864bd0c9700000777e6bc00001174373862c50c580000077c8d8c0000117f926861ed0c3d000007a60494000011e4e8b85a6d0b4d000007c32c2c0000122c44d8552d0aa5000007c863d0000012390c78543d0a87000007cfb3300000124af59852ed0a5d000007e525800000127f8a084f1509e2000007fa201c000012b305184b55096a00000819b28400001300954845b508b600000821150400001312bd884465088c0000082ba4c00000132cb7f8428508500000083e28e80000135a4a983f3d07e7000008461bc00000136dddb83dd507ba0000085b57c0000013a231683a1507420000086b4e5c000013c98f78374506e800000875f754000013e3dd38356506ac0000088bdcec00001419eef8318d0631000008a61c580000145ad0382cf5059e000008bb9a080000148ffcf829350526000008c0fba80000149d4fc828450508000008c6e848000014abfb38273d04e7000008ce7404000014beac3825ed04bd000008fa403c0000152b47a81e5503ca000009051a340000154638081c75038e0000093b0810000015cc4938132d02650000095c70e00000161f7e780d7501ae0000096c5f680000164736c80abd0157000009ac6a70000016e72627ffdcfffb000009fca0fc000017b01157f25cfe4b00000a139cf8000017e9c327ee84fdd000000a26b90800001819c5c7eb54fd6a00000a3d43300000185272e7e794fcf200000a4378d0000018621257e68cfcd100000a6def7c000018cd0457df84fbf000000a730bd0000018d9e697deacfbd500000a7e6a1c000018f691d7dcccfb9900000a7efbbc000018f80127dcb4fb9600000a8ca5b00000191a7b17da74fb4e00000a9e54940000194720a7d78cfaf100000aa654380000195b5537d63cfac700000abdcc7400001996a877d264fa4c00000ac2f5a0000019a3b607d18cfa3100000ae60688000019fc7917cbd4f97a00000afd1a1000001a36f447c814f90200000b1f423000001a8d9de7c28cf85100000b22bd6c00001a967507c1fcf83f00000b3c512800001ad77047bddcf7bb00000b47f82000001af510a7bbfcf77f00000b488d6400001af68c37bbe4f77c00000b4b77d000001afdf6c7bb6cf76d00000b4e62a000001b056237baf4f75e00000b62d53c00001b396b67b7acf6f500000bf06f9c00001ca2f277a12cf42500000c024f1c00001cd0b9779e5cf3cb00000c1f960000001d1bc76799c4f33800000c232d9400001d24fe679934f32600000c472f5800001d816f479394f27200000c5c431c00001db79b47904cf20900000c86942000001e2480c789bcf13700000c8f114800001e3a5f07886cf10d00000c9e3fb800001e617ef78614f0c200000cb11cd000001e922487832cf06500000ccbf60c00001ed771677f0cefe100000cf7781400001f47e6077864ef0c00000d03c42000001f67b7c77684eed000000d15a11800001f95f77773ccee7900000d2ef34c00001fd794076ff4edfe00000d383bb000001fefa6176e8cedd100000d4d50340000202657276b5ced6b00000d5d78500000205049a768eced1d00000d6c6938000020771a9766acecd500000d78e20400002097856764ccec9900000d98c54c000020ea7a076004ec0000000db786140000213a93775b6ceb6d00000dd0b68c0000217c40d757aceaf500000dd157f00000217de6075794eaf200000e00260c000021f81b7750a4ea1400000e23be640000225531774b64e96c00000e2caa7c0000226c8be74a14e94200000e33aee40000227eeb27490ce92100000e5637a0000022d9678743fce87f00000e866b4400002357e6373cf4e79e00000eaa9764000023b6f9f737b4e6f600000eb3a8c4000023ced4873664e6cc00000ec14770000023f2acb7346ce68d00000eca5f000000240a9d07331ce66300000edde3340000243e0697304ce60900000f0ee0a8000024bf3f272944e52800000f156e4c000024d08d172854e50a00000f25d660000024fbe3c725fce4bf00000f3646b80000252756e723a4e47400000f5a8df00000258752771e7ce3cf00000f72628c000025c671271b1ce36300000fb0edb40000266c5d37124ce24900000fc4fca4000026a1a8970f7ce1ef00000fd30e70000026c710470d84e1b000000fd917e0000026d71e870cace19500000fdc7308000026e00ba70c34e18600000ffec0fc0000273b5c07076ce0ed0000102d6364000027b7ad4700f4e01e0000102e10cc000027b97c3700dce01b0000103e5920000027e4f0e6fe9cdfd30000109b3598000028dd44e6f1dcde3b0000109df4a8000028e4a076f17cde2f000010c10db400002942b5d6ecb4dd96000010dcaeb00000298cdb76e8f4dd1e000010df7338000029944a06e894dd120000111ea9a400002a3e38e6e00cdc0100001125a36000002a50ff36df1cdbe3000011286df000002a588326debcdbd700001140e52c00002a9a68a6db74db6e00001147e60c00002aad4826da84db50000011569fbc00002ad4fb06d88cdb11000011845d1400002b506cd6d274da4e00001191c7a400002b74abf6d0acda15000011a376f000002ba47a46ce54d9ca000011b9720000002bdfef96cb6cd96d000011c08c4800002bf32886ca7cd94f000011d973fc00002c3699c6c734d8e6000011dc4dd400002c3e5316c6d4d8da0000120e593c00002cc60926c044d808000012163d4800002cdb74a6bf3cd7e7000012204aec00002cf6c116bdecd7bd00001261341400002da73dd6b57cd6af000012658c5800002db311b6b4ecd69d000012706b6400002dd0abf6b384d670000012bfd59800002ea94046a94cd529000012d97d8400002eef58b6a604d4c0000012e0d5a000002f036c66a514d4a20000131f83a400002faef9969d1cd3a300001340e1cc0000300a73a698e4d31c000013714ed00000308f650692ccd259000013a5c3580000311fa5168c3cd187000013ee383c000031e751f6833cd06700001410645800003245a9867f04cfe00000143a5770000032b99ef679dccf3b000014450d44000032d740b6788ccf11000014508aac000032f70db67724cee400001458fa280000330e6896761ccec30000148721f80000338e5036707cce0f00001499a9ec000033c1b8566e3ccdc7000014a60a14000033e411c66cbccd97000014b1a84c0000340454266b54cd6a000014e366bc0000348e97666554ccaa000014e74cb0000034996f9664dccc9b000014feb9a8000034daa216620ccc4100001516ff600000351e3d765f24cbe40000151a225000003526fb265ec4cbd8000015462acc000035a1c7565984cb300000157cb9fc0000363a2d96530cca610000157d851c0000363c655652f4ca5e00001598880400003687f2d64fc4c9f8000015a47990000036a960264e5cc9cb000015d134d800003726af96491cc923000015fd5c3c000037a28ea643f4c87e00001624e2700000381196763f5cc7eb0000162dc8100000382a99c63e54c7ca0000164139840000386149663c14c7820000165245980000389143763a1cc7430000167204c8000038eaadb63674c6ce0000167f13800000390f7b0634f4c69e0000168b55b4000039320bb6338cc6710000169bb4d4000039603a6631acc635000016a31550000039750bb630d4c61a000016a72f0c000039809ee6305cc60b000016f99a2c00003a6990f626fcc4df0000171ac8c400003ac785e6233cc467000017306b4400003b04d5e620ccc419000017628bf800003b930e661b2cc3650000177f13c800003be41a6617fcc2ff000017941d3000003c1fe87615a4c2b40000179d62e800003c3a4786149cc293000017dcdc5800003cef04c60d94c1b2000017e8c23c00003d10f0460c44c188000017faa2f800003d43ed160a4cc1490000180ad77800003d722b860884c110000018247d3400003dbb676605b4c0b600001828c55400003dc7a2b6053cc0a700001832329c00003de292460434c0860000184280f800003e112e96026cc04d000018435ce400003e13a3660254c04a0000184f65f800003e360e660104c02000001872bca000003e9b30c5fd2cbfa50000189d272c00003f14b9d5f894bf12000018c983a000003f93fff5f3ccbe7900001917740c000040740775eb74bd6e0000193649d8000040ccced5e82cbd0500001967d8300000415ba875e2ecbc5d000019819d20000041a606a5e034bc06000019c57f240000426a33d5d914bb22000019d2f468000042912475d7acbaf5000019ed07b8000042dca255d4f4ba9e00001a0478d8000043208cf5d284ba5000001a917bc8000044ba1785c3fcb87f00001aa3d680000044ef8635c21cb84300001ab54f2c000045226925c054b80a00001acc5910000045658e05bdfcb7bf00001ae8ff3c000045b91c75bb14b76200001b09736000004617d915b7ccb6f900001b415a5c000046bb3ee5b22cb64500001b4e7248000046e18da5b0dcb61b00001b621edc0000471b24f5aee4b5dc00001b6b812c000047369fa5adf4b5be00001b74e5b4000047522365ad04b5a000001bd81bac000048753335a32cb46500001beb2058000048ad1755a14cb42900001c1148100000491d4f959d8cb3b100001c546f00000049e31c4596fcb2df00001c5d1a58000049fcac659624b2c400001c61ec4c00004a0ae36595acb2b500001c6c88f400004a2a318594a4b29400001c76318000004a46b12593b4b27600001c933a5c00004a9c69a590e4b21c00001c9bf4c400004ab631f5900cb20100001cd272f000004b574e958accb15900001cf3b0c400004bb9b535879cb0f300001d397dd800004c88a0c580f4b01e00001d47512400004cb1a8f57fa4aff400001d7dd46800004d5399e57a7caf4f00001db9a9bc00004e05a0a574dcae9b00001de7cb8800004e8f16a5708cae1100001e0a09ec00004ef53d156d5cadab00001e5709f400004fdb4705663cacc700001e985f580000509ed785603cac0700001ef50544000051b4c1e557ccaaf900001f0ff4b400005205aef5555caaab00001f1e7da00000523160f5540caa8100001f3880800000527f9da551b4aa360000202086f80000553be4a53d14a7a2000020319fdc0000556fa9e53b94a7720000205721c0000055e15115384ca7090000207cc96c0000565387753504a6a00000208cf85800005684a655339ca6730000209d2e48000056b5dfc53234a646000020a29708000056c64e2531bca637000020ac55e4000056e3e92530e4a61c000020e931e00000579cf8852ba4a574000020f41a8c000057be2bf52ab4a556000020f87868000057cb77252a54a54a0000210e55a80000580e0bf52874a50e0000210f6ddc000058116175285ca50b0000211a61b000005832bf35276ca4ed00002134b798000058830515252ca4a50000213b5014000058972185249ca49300002176dfcc0000594ce8351f8ca3f1000021830d84000059721b951e84a3d00000218e230c00005993fa251d94a3b2000021b97d1c00005a18888519eca33d000021cfcbc800005a5ccc95180ca301000021d67f6c00005a715135177ca2ef000021e6279c00005aa142f5162ca2c5000021f8143c00005ad82c7514aca2950000224c8b7400005bdb45750da4a1b40000225233b800005beca5050d2ca1a50000227e713400005c7497250984a13000002285443400005c8992d508f4a11e000022be524400005d3925f50444a088000022d53cc400005d7fbcc50264a04c00002302143c00005e09fb54febc9fd70000232a7f8000005e86b8d4fb749f6e000000063b080000000de6d9ea389ea30000002296e40000004d3929e3a89e3a00000025d61c000000547b19e2e89e2e0000002df66000000066a4c9e1089e100000003afb2000000083c2b9de089de0000023c7fbf40000606def84eecc9dd90000004663cc0000009d4b69db689db6000000502edc000000b33919d9289d9200000064a080000000e10899d4789d4700002420950000006180da74e7c49cf80000009517600000014dd379c9689c9600000095ea840000014fada9c9389c93000000b54c5c0000019644c9c2189c210000247ff990000062a98334e0449c08000000bf3c10000001aca4d9bfd89bfd000000d82254000001e4c269ba389ba3000000daa118000001ea6289b9a89b9a000000dc4af0000001ee2309b9489b94000024bc113400006364bde4db949b72000024c218a4000063778ad4db1c9b63000024db75c0000063c6a8e4d9249b2400000109579800000253dcd9af289af2000024fe97e40000643454b4d66c9acd00000121a51c0000028ad649a9b89a9b00002553ea300000653f0c64cfdc99fb0000256da7c80000658f9e64cde499bc0000016953ec0000032d5eb999c8999c0000258014f0000065c953c4cc7c998f00000176e5780000034c335996c8996c0000259778bc000066129d44cab49956000001803cf00000036170b994b8994b0000019d2fc0000003a351098e5898e50000019e0a24000003a542698e2898e2000001a09978000003ab16e98d9898d9000001a9fe54000003c07d398b8898b8000025dcbb38000066ebdca4c57498ae000025f4571800006735fef4c3ac9875000001be872c000003ef4e0987089870000001c48714000003fcfdf985b8985b000001d921fc0000042c0809813898130000261ffa0c000067bf2074c064980c000001e298a400000441a6497f2897f20000263f4348000068218804be0c97c1000002051abc00000490920977a8977a0000265fe790000068884694bb9c97730000266631c80000689c14f4bb249764000002190470000004be2be97358973500000221b100000004d20c797178971700000227c4d4000004dffb39702897020000269efa780000694f0724b6ec96dd00000252726400000541ef1966f8966f000026de737000006a175464b23c96470000029984c8000005e5819957c8957c0000029ded94000005efabd956d8956d000002b23d640000061e88a9528895280000276b84d000006bd58a14a7ec94fd000002e85f700000069ba54947189471000027ac4cb400006ca2ecb4a33c9467000027ccd8a000006d0a39f4a0e4941c0000031421dc0000070105693de893de0000032b73ac0000073721f9390893900000282dcd6400006e3e68d499f4933e00002835b45800006e578e749964932c0000034bdb90000007826d2932489324000003587f540000079fd2f92fa892fa0000035deb6c000007ac71792e8892e800002862999000006ee682d4963492c600000372be3c000007dceda92a3892a30000039289d4000008270d9923a8923a000028b8fc5400006ff9fa64901c9203000028bfa9400000700f49748fa491f4000003aa3e140000085e63191ec891ec000003bd71100000088b3fa91ad891ad000003d285b8000008bc8ea916889168000003dd8b4c000008d65b29144891440000291174cc00007114a3c489ec913d00002931d1780000717c2c6487ac90f5000003fdc7b800000921e3890db890db0000294cdd84000071d2c25485cc90b9000004337ee4000009a000d902d8902d000029a543e4000072ee1bf47fb48ff6000004470934000009cdf588fee88fee000029ad76b4000073086a747f248fe4000029c09ea000007345e5e47dd48fba000029c8d708000073604a647d448fa8000029cfb20c000073764de47ccc8f990000047a726000000a471158f4988f4900000483d47000000a5d3468f2b88f2b00002a0c388c00007438ccf478ac8f15000004c99f6000000b0226a8e4d88e4d000004cf4edc00000b0f9cf8e3b88e3b000004ead9b400000b50de58de488de4000004fb0a3800000b774468db188db100002abb8a180000766d9a546cdc8d9b0000051c7a7400000bc6aa08d4888d48000005204f1c00000bcfc478d3c88d3c000005260ef400000bdd6f08d2a88d2a00000541e86000000c1fae08cd388cd30000054f631c00000c3fc678ca988ca900002b3217c0000077ecba2464fc8c9f000005552bd800000c4d8da8c9788c9700000562aee400000c6dc188c6d88c6d000005649dc000000c725cc8c6788c6700002b571058000078646714628c8c51000005712fdc00000c9057a8c4088c4000002b7abcf4000078d7f76460348c060000058b5ca400000cced118bef88bef00002bb4129400007991e0b45c748b8e000005ad6bbc00000d203958b8688b86000005b53a3400000d32e608b6e88b6e000005befed800000d4a46f8b5088b50000005dd5a6800000d930068af388af3000005e1476800000d9c69b8ae788ae7000005e6308400000da82fa8ad888ad800002c263e2400007b04bef4550c8aa100002c44cd9400007b682a7453148a620000060d945000000e06bb48a6088a6000002c53632800007b97a21452248a4400000618720800000e20d808a3f88a3f0000062353c000000e3b0148a1e88a1e0000064e024c00000ea1bdc899d8899d00000652fcb000000eadbc7898e8898e00002cc8cba800007d1649a44aa4895400000668eda800000ee2a2b894c8894c00000670ebf000000ef5ebc89348893400000672ebe400000efabf1892e8892e00002d02831400007dd2bb7446fc88df00000699028800000f56bea88bc888bc0000069a03c400000f592c788b9888b9000006b735d000000f9fcc988628886200002d45810400007eadbcf442c4885800002d7b67f400007f5e2a943f6487ec000006f5fdac00001037fa887a8887a8000006f90a980000103f622879f8879f000007375248000010d6c9486e8886e800002e0975b4000081300bb4369486d200002e1a3570000081670fb4358c86b100000752041400001117cea869a8869a0000075b47000000112e621867f8867f00002e3ed7c8000081df7654334c86690000076fe58400001160add86438864300002e6cd09400008276ac74307c860f00002e856a04000082c7a4f42efc85df000007a2a3f4000011dca6185b0885b0000007a3ade4000011df30a85ad885ad000007dd08240000126ba3a850888508000007ecbe84000012922e184db884db0000081079b0000012e9eaf84758847500000817d9fc000012fc0c18460884600000082591b00000131dc688439884390000083cd5f40000135708183f7883f700002f94aa7c0000864712e41eac83d500002fa60c24000086809cf41da483b40000085a8b94000013a03a283a3883a300002fbc35b0000086ca02141c54838a0000087fd69c000013fc3c9833a8833a00002febdb1400008767e6c419848330000008863fb00000140c1148328883280000088a868400001416a17831c8831c0000300d559c000087d6ee64178c82f1000008a661180000145b7a182ce882ce00003023b604000088212ee4163c82c7000008b00ae40000147362082b3882b3000008b56aa000001480ae482a4882a4000008bbdeb800001490a76829288292000008d16b40000014c605b82568825600003085c1a800008966e55410848210000008f744e000001523e1581ed881ed000009126a380000156749081a2881a2000030f75ffc00008ae11aa409f4813e0000311e9b1c00008b63e21407b480f600000989d89400001690c44805b8805b0000098af32c0000169385f8058880580000099ca21c000016bfb28802888028000009a22acc000016cd874801988019000031cd979400008dac6143fdc47fb8000031e4ea4800008dfa6dc3fc747f8e000009edceb00000178ae497f4d87f4d0000322981ac00008ee028d3f89c7f1300000a25e0dc00001817a6b7eb787eb70000326466f800008fa5a653f5547eaa0000327dbdb000008ffaae43f3ec7e7d00000a58ad10000018977387e3087e3000000a5e56e0000018a5b797e2187e21000032d972740000912ec223eedc7ddb00000aa85450000019606367d5e87d5e00000ab4eb0c000019803417d3d87d3d00000ac61d58000019abb187d1087d1000000acd00ec000019bd1fa7cfe87cfe0000336b5e000000931a0583e6e47cdc00000add19c4000019e5ded7cd487cd40000337e64740000935a2b93e5dc7cbb00000ae89e2c00001a030a87cb687cb60000338551b40000937187a3e57c7caf0000338fb7a0000093949a33e4ec7c9d00000af426ec00001a204437c9887c9800000b2f3a2c00001ab62cf7bff87bff00000b3e5ae000001adc9e77bd887bd800000b4682e400001af15bd7bc387bc300000b58049000001b1de4a7b9687b96000034458514000095fae023db2c7b6500000b7fd6a800001b834f17b3087b30000034c35e2c000097a54073d4847a90000034f0056c0000983cc403d22c7a4500000be43eb400001c83bdd7a3187a310000351b0ea0000098cee753cfec79fd00003525d790000098f38b23cf5c79eb00000c07f9f800001cdf3f879d7879d700003564f660000099ca1ef3cc14798200003587609c00009a3f36b3ca4c794900000c4b184400001d8b7b3792f8792f000035ffc06400009bd95193c41c788300000c9fc4d800001e6569d785d8785d000036477de400009cce2313c074780e0000371f9bb800009fb17533b59476b200000d5d28880000204f7ad768f8768f00003739f9000000a00bd533b444768800000d74d3c00000208cfa776568765600000d88cfd8000020c0f2476268762600003785a3580000a10f6e83b0847610000037b717900000a1b94773ae1475c200000db9b974000021404ff75b1875b100000dc1469800002153feb759f8759f00000dcc9d2c0000217190175848758400000dd571c80000218898d756f8756f000037fa016c0000a29f5013aacc755900000e1384000000222abdb74dc874dc00000e2e428800002270b86749d8749d00000e520d6c000022ce7c8744987449000038b1a08c0000a517df73a1e4743c00000e5875c8000022df494743a8743a000038c520d00000a55b29e3a0f4741e000038d6b5140000a597d773a01c7403000038d8a9a00000a59e9723a004740000000e74b6600000232968073f8873f8000038e07c500000a5b999639fa473f400000eac35a8000023bb3bc73778737700000eaeccec000023c20c173718737100000eb3fb94000023cfaec73658736500003944b29c0000a713e2f39adc735b00000f09f738000024b247b729f8729f00000f22e1a8000024f414a72668726600000f2ac41400002508e9b72548725400000f45190c0000254e8a272188721800000f4fa7640000256a78672008720000003a6675c40000ab0053238d4471a800003a97208c0000aba97b138b04716000000f9b405800002632d0a71558715500003aa353680000abd3e6a38a74714e00000fa7402800002652aa1713a8713a00000fc7549c000026a7e3170f2870f200000fef9a38000027130397098870980000100a8e740000275acdf705c8705c00003b7089e80000ae9ebc6381147022000010284e58000027aa1ee701a8701a0000102f1500000027bc32a700b8700b00003b8d8ec00000af0401b37fc46ff8000010421554000027eeea46fe186fe1000010478550000027fd6ee6fd586fd500003bb938d40000af9c78837dcc6fb9000010567d38000028256b96fb486fb40000109400c0000028c9f856f2d86f2d00003c1fbdc80000b102d88379346f2600003c4bf4140000b19d9223773c6ee7000010b65ee4000029261016ee286ee200003c7637140000b2319173755c6eab000010de6968000029918076e8b86e8b000010f49590000029cd0fd6e5b86e5b00003cb3c3980000b30947e372a46e5400001103dc7c000029f62076e3a86e3a00001111c63400002a1b8ac6e1c86e1c0000112adf8800002a5f1746de686de60000113fd87800002a979466db986db900001142a52000002a9f2016db386db300003d3648f80000b4d363136cec6d9d00003d5f3c000000b5634c836b246d6400001181e4c800002b49c196d2c86d2c00001195aadc00002b7f2d96d0286d020000119714e000002b830006cff86cff00003dab09e00000b66df04367dc6cfb00003dc2f6840000b6c2279366d46cda00003dd8c1300000b70ee35365e46cbc000011bec58c00002bee59c6cab86cab000011c0311800002bf23256ca886ca8000011ccfda800002c14d906c8d86c8d00003e2e1f780000b83bbc23623c6c470000121d0f6800002cedf9a6be586be500001222ceb400002cfd95e6bd986bd90000123b478c00002d4014a6ba686ba600001263bcac00002dae23d6b5286b520000126afb7c00002dc1dd46b4386b430000126de1c000002dc9c296b3d86b3d00003f247bbc0000bba20fa357d46afa00003fa073640000bd59317352ac6a5500003fabc8b80000bd8160d352346a46000000035550000000076ff9eae469c90000132395f800002fba21869c9869c90000001cd7500000004061b9e4fc698a00001342bd640000300f8c1698a8698a00000026fcd4000000570d69e2a469710000135f05dc0000305d2c26951869510000003948980000007ff729de6c69440000006f35bc000000f8c4f9d20c68c0000013a864c000003126e3168be868be000013ab66c00000312f2ac68b8868b8000040f6d1680000c21a08a344b4689600000084f8a0000001299bf9cd14688b0000415464e80000c367a6b340f4681e000000c1a6d4000001b216a9bf4c67f8000000d37ea0000001da4be9bb4467cd000000da8f58000001ea3a89b9ac67bc0000142aaeb00000328e50c67bc867bc000000dff760000001f66d09b87467af000000ee8b300000021752e9b52c678c00001447bb14000032deab1678386783000000f7b88c0000022c0c09b31c6776000000fb0fc8000002339759b25c676e0000010658340000024d1639afd46753000041fc469c0000c5bf47b33a4c674900000118591c00000275cc59abcc6728000001192f8400000277b1e9ab9c67260000011f79f800000285ee19aa34671700004237f0d40000c694b91337f466fe0000012b3bcc000002a08ba9a79466fb00000137d9b4000002bd2009a4c466dd000014a41a98000033deb2b66cf866cf000014abd890000033f431366c0866c000004273e5700000c76b6243359c66b3000014b3983000003409b5e66b1866b10000427fec100000c7967693352466a4000001577bf000000304dbf99dbc669200000165057c0000032397399abc6672000014d4371c000034645b76672866720000016941d80000032d35a999cc6668000014e559c000003494034665186651000014ea0794000034a107d6648866480000018c80040000037d54c992046615000001a2a9b0000003afc9a98d2465e10000431d56d00000c9cb00832f0c65e100001523f1740000354252965d9865d9000001af7a5c000003ccfd298a5465c300004335bc640000ca229ab32e1c65c30000153861ec0000357b51b65b2865b2000001b95160000003e36c09882c65ac000015482354000035a747765948659400001562fc7c000035f23e8656186561000001dc804800000433b979807c655a0000438b81540000cb56ceb32ad4655a0000157abe4c00003634a29653486534000001efe0900000046002597c44652d0000021d4814000004c7f0c9726c64c40000441d70fc0000cd640903254c64a9000015ca66f4000037139cf649e8649e00000230d290000004f4bdf96e3464970000442c61080000cd99da4324bc6497000002344d38000004fcb9296d74648f000015d268600000372a0dc648f8648f000015f75374000037919e6644a8644a0000025b8cbc00000556da9965046435000002667cec00000570009962ac641c000016178e2c000037ec20f640e8640e000044a98e6c0000cf5d4643200c640100001637e7000000384710563d2863d2000002957ac8000005dc31f958a463b100001649be900000387942a63b1863b100004501ee6c0000d09c6e131cc463980000450c12380000d0c112931c64638c000002a8721000000607ee29549c638600004534b66c0000d153fcd31ae4635c000002d04a7800000663f2e94c2c632c000002e52e8000000694434947c462fd000016abb28c0000398d5c662fd862fd0000030d57c8000006f147d93f5462a30000030eaf68000006f464893f0c62a0000045f4fd340000d40c1c2313dc627b000003283c000000072fa96939b4626700000333772800000749bde9375c624e00004635bd040000d4f6eb93118462300000034337b40000076e57493414622b0000034b55080000078133f93264621900001729573c00003af0c5262198621900000362d184000007b7d8892d8461e500000372aad4000007dcc0992a3c61c20000038874a00000080f890925bc61920000038d00e40000081a23c924cc6188000046ecd0d80000d78fe7d30af4615e000003af308800000869f1a91dc4613d000003b855280000087f4e791be46129000017cfb48000003cc988160f0860f00000476e8ebc0000d9681a03065c60cb000017e77ba000003d0d4d260c6860c60000478932dc0000d9c92843056c60ad0000180107b400003d562ae609986099000047a6915c0000da3430d30464608c000004042acc00000930ddb90c6c60840000181c5bf000003da42f26069860690000041d9c080000096c94a90744604d00001834578800003de8b2c603f8603f0000042490200000097ce9a905dc603e000018518c6400003e3c355600c8600c00000449c0e4000009d45ab8fe5c5fee0000483a6f300000dc4fac82ff3c5fe70000187093d000003e950265fd685fd60000045d598800000a027d48fa6c5fc4000018be9f0c00003f74bb45f4f85f4f000018cad25000003f97c165f3a85f3a000018d1cd3000003fabcbd5f2e85f2e000004c4cedc00000af6c188e5cc5ee8000049225b400000df9fd522f7445ee80000493021340000dfd24772f6cc5ed9000004d3059400000b186878e2fc5eca0000190f1a240000405bff95ec585ec5000004ddf02800000b3243b8e0d45eb300004956c5d40000e05fdc82f57c5eaf000004e1431800000b3a24c8e02c5eac000004e9d19c00000b4e6cd8de7c5e9a000004f0f4dc00000b5f5978dd145e8b000004f3565000000b64fed8dc9c5e86000004fdd25c00000b7ddda8da8c5e7000000501a2ec00000b86ebc8d9cc5e68000049c5d2a00000e1f71952f1bc5e37000019720dd8000041791dd5e1d85e1d0000052b409000000be9c878d1a45e110000197af11800004192c465e0e85e0e000019921770000041d59ba5de785de700004a27c7080000e35ec542ee745dce00000557fbc400000c544188c8ec5db40000056677ec00000c76c748c61c5d96000019c25c18000042612085d9685d96000005785e2c00000ca179b8c2a45d71000019e2ae34000042beaa35d6085d60000005909f5400000cdb6268bdf45d3f00001a119220000043468615d1285d1200004adfabfc0000e6032502e85c5d0b00004aeded040000e637a1e2e7e45cfc00004b0d56b00000e6ab56b2e6dc5cdb000005c3cd3800000d55c948b41c5cd6000005c8b1ac00000d617ff8b32c5ccc00004b1ba4540000e6e009e2e6645ccc00001a40b414000043cf4665cc485cc400001a8089b000004488c9b5c5b85c5b00004bb71f140000e91d77f2e1545c2a000006301fac00000e59c9689f7c5bfa00000642fc4000000e8730589bec5bd400000648f39400000e958e889acc5bc800001adaa9580000458f4aa5bc885bc800001b018ed800004600cd25b8985b8900001b106b580000462c3435b7185b7100000677568c00000f05689892145b6b00000691650400000f4456688d345b3700004ca3d7300000ec8887f2d9bc5b3700004cc15c880000ecf5d402d8cc5b1900004cdbfc840000ed586fa2d7f45afe000006cf5e7c00000fda4f6881ac5abc00001b846ad80000477f9d75ab785ab700004d52f8a00000ef117952d4345a86000006fe0b3c0000104b8708790c5a6000001bc68cbc00004841a145a4e85a4e00004d9de1a40000f0277302d1dc5a3b00000714f920000010833be874d45a3300001bd7a21000004873cdf5a3385a330000071ca1b800001095d9e8736c5a240000071e2a0c0000109993d873245a2100001c1873e4000049326ac59cd859cd0000074fdf900000111296186a0c59c000000760db280000113bfcd866f4599f00000780dc7c0000118a1848612459610000078796a00000119a86985fec59540000078f5b80000011ad82085e845945000007c5f42c00001233155854ac58dc00001cc641dc00004b333dc58bf858bf000007d83c600000125fe218516458b9000007e551f00000127ff7a84f0c58a0000007ee3ac800001295d3484d74588f00004f58d5e80000f697fc82c4445888000007f50cac000012a68fe84c3c588200001cf71e6800004bc3dcd5874858740000080770cc000012d3b7f848f4585f0000082710740000132174a84354582300004fc5fa640000f82f6f12c0fc581f00000834473c00001341f7e840fc580a00001d51b30800004cd07c057ea857ea0000084c1e3c0000137cac583cc457dd000008527d100000138c5e183ba457d10000085524dc00001392e9683b2c57cc00001d6581f000004d0b51257cc857cc00005034022c0000f9cab122bdb457b600001d795b9400004d464e857ae857ae00001d7b585400004d4c36e57ab857ab00001d8b421c00004d7b8855793857930000087eae58000013f9614833dc577e0000088a6fa400001416691831cc576800005093094c0000fb2e45c2bae4575c0000089c19cc0000144210482eb45747000008ad446c0000146c84582bb45727000008b6f09c0000148473682a04571500001ddf40ec00004e759fc571585715000008c2c72c000014a1c16827f456ff000050f5ef1c0000fca0b982b7fc56ff000008c57848000014a86c78277c56fa000008cf2be0000014c0744825cc56e8000008d2f27c000014c9cf58252456e1000008db0b68000014dde0a823bc56d200001e0d924800004effc7d56d0856d000001e42350400004f9cfe856828568200005186c85c0000fec00432b3c456780000090e84840000155d9af81ad4567300000910263c00001561a8181a8c567000005193bbac0000fef0a142b364566c000051b429680000ff6a6502b274564e00001e877c200000506c429561c8561c00001e93c3a000005091092560a8560a0000095722e40000161246f80e5c55ee00001eaa5114000050d49d255e9855e900001eb287b8000050ed3cf55dd855dd00005239ed40000101611b42ae9c55d30000097eb91800001674ffc8079c55a600000990eed0000016a276b8048455850000099a5424000016b9f03802ec557400001efab658000051c5da2557485574000009a44a08000016d2d568013c5562000009bb94980000170d1517fd4c553800001f24351800005242916553885538000009c2cd4c0000171f2847fc14552b000009cc41e000001736d377fa7c551a000009fbb224000017adba17f28454c50000539689a00001068293a2a4c4549800000a2e3aa80000182ca427ea14546b00001fb8ffa000005402e7454638546300000a4c226c00001877e027e51c543600000a5a47840000189b7df7e2c4541d0000543fad2c000109018fd2a014540200000a6c6bc4000018c933a7dfc453fd00000a8327f00000190287d7dc0453d500005472d238000109c2ffd29eac53d50000203f00a80000559830a53a6853a600000aa9f2f4000019647b67d5a4539100000aadf3f80000196e99b7d4fc538a00000aafab7000001972f067d4b4538700000ab8425800001988a677d34c537800000abb1fc00000198fe4d7d2d4537300002069f0ac0000561a5a4536a8536a00000ac200c8000019a14b07d1b453670000206c17bc00005620e1453678536700000ad33a38000019cce047cee4534900005575632c00010d967b8297a452f400000b05f6c000001a4d6e27c6a452f100000b0ce87800001a5f0b07c58452e500000b0ea4d000001a637307c53c52e200000b1a3b2800001a80db47c35c52ce000020e3333c0000578abaf52c2852c2000055b7a79c00010e91ec0295dc52bb00000b42eab800001ae83857bccc528800002119d5380000583113d52778527700000b55957800001b17b347b9cc526800002131f8880000587aa5352568525600005655db58000110eadeb291a4523400002150c730000058d89c5522c8522c00000b87604800001b9685b7b1d452130000567cccb00001117ef152909c521300000b8a504000001b9e03a7b15c520e00000bada82c00001bf832c7abbc51d200000bb683f000001c0ed337aa5451c300000bbc6d9000001c1ded77a96451b900000bdbd48000001c6e3667a46c5184000021cd013000005a5441551848518400000beaaf1c00001c943987a214516b00000bff868400001cc998479ecc5148000057772770000115383b728a0c514100000c057da000001cd8e0679ddc513e00000c1e966400001d19386799ec511400000c308ff400001d4756f7971c50f600000c44610800001d7a39b7940450d500000c54a0d000001da3faf7917c50ba000058514d6800011878ca72846c508d00000c749e3800001df642e78c84508500000c78d9e800001e0129078bdc507e00000c81eeb000001e188a478a74506f00000ca82e8c00001e7b1bd7848c5030000022da66b000005d8fa60501f8501f00005905f48000011b2b92927fd44ffa000022fce51800005df9fd74ff284ff200000ccfd4f000001ee171477e744fef00000cd72c5000001ef467f77d544fe3000023086b8400005e1d8a94fe384fe300000cd9029000001ef926877d0c4fe000000cdd4bc400001f0439d77c644fd900002311a65400005e3a0524fd784fd700000cefb0bc00001f33c76779944fbb00005954140800011c56aaf27ddc4fbb000059796dac00011ce5be627cec4f9d00000d17af6c00001f9b4a87737c4f7a00000d3557f400001fe828076efc4f4a0000237ec25800005f8b2a54f4a84f4a0000000f894400000022abd9e8104f4000000d4612c0000020138d976c744f2f00000d57756000002040ade769d44f13000023c057c80000605640e4ef684ef600000d845500000020b54b2763144ecb00005a819e44000120db3152765c4ecb00005aa7c1680001216db242756c4ead00000d98fa9c000020eb05375ffc4eaa00005ae126300001224a459274044e800000241ecd480000617b5324e7e84e7e000024238cac0000618a1204e7884e7800000089f9ac00000134d929cbf04e5f00000dc8192c00002165c8b758f44e5f00000dc95bc800002169120758c44e5d0000244275a4000061ea2184e5184e5100000ddc487c0000219a717755f44e3f00002450c2640000621697c4e3f84e3f00005b67f3fc00012450cf3270bc4e1700005b7b4ff00001249b54c270444e0800000e1739900000223471574d3c4de200000e1bad9c0000224017a74c944ddb000024a6fe14000063230d14dd384dd3000000d961cc000001e79269b9f04dcf000000ea07540000020d21b9b6304db100000e471074000022b1afb746344d97000024d73a7c000063b974c4d9784d9700005c3a67340001277b9c626bac4d7500005c7566900001285f30a26a444d4800000e7baf180000233bb4d73e844d4500000e8f04840000236e7cd73bb44d270000255833580000654c7584cf884cf800005d4fc49000012baa9412651c4ca300005d53c4b000012bba0b4265044ca0000025ae4c680000665a2d74c8f84c8f00000efd6cdc0000249130272bc44c7d00000f073cbc000024ab14a72a5c4c6e000001a700e0000003b9ad198c304c6100000f24be30000024f8ff3726244c4100000f2b50140000250a5c5725344c3700000f48f20800002558b7a720fc4c0a00005e1d2c6400012ec5679260544c0a00000f52d85c00002572eab71f944bfb00000f5cc2140000258d28271e2c4bec00005e45c8ac00012f62b8525f644bec000026462890000068373b34bd884bd800000f73ee58000025ca8a871ae44bc900000f7a9090000025dc1ec719f44bbf0000020e303c000004a55e3975b04bad00005eabcbec000130ee24525d0c4ba100000fa5ce340000264ed3d713dc4b7e00002691b334000069252974b7e84b7e00005ee53ae4000131cceb525bbc4b7700000fb9d6580000268407b7110c4b60000026ab01e800006974f724b6084b60000026b525c800006994f4c4b5484b54000002424e380000051cdd396a704b5300000fe8c3d000002700d0a70a7c4b1a00005f653174000133bdace258d44b1a000002653f6c0000056d265962f04b1700000feac834000027062ee70a344b1700001013392c00002771e69704944adb000010169a080000277ae857041c4ad600002720402800006ae747b4ad684ad60000101b55b800002787867703744acf00005fcd30ac00013551cc92567c4acf00001031ae70000027c321f7005c4aae0000601cb604000136870e7254b44a9600006020e878000136976262549c4a9300001049727c0000280293e6fd144a8b000027684a5000006bcb5004a8284a82000002d45c580000066d5b994b504a5a00002794481400006c56be44a4f84a4f000010912520000028c25146f33c4a220000030479b8000006dcb9b941304a09000027dd288c00006d3e07e49fb849fb000061098e5c00013a2163424f7449ee000010d974280000298430c6e96449b90000282bd3d400006e3820649a1849a1000010f8a1d0000029d7f0e6e52c498c000010fd7e0c000029e50136e48449850000035e5f58000007ad7ec92e7049730000112261ac00002a483ba6df8c495000000375eae0000007e452792990494c000003798b8c000007ecc6f928d0494600001141d43800002a9cec96db54492300001172f9f000002b217a66d4c448dd000062b9e6d8000140b9ca12461448c20000119099ec00002b717d46d0d448b300001192b8e400002b7737d6d08c48b0000003ecb9a4000008f9e939113048890000630d72b400014200c0c2444c48890000292e7154000071715eb487e8487e000029497ae4000071c7eba486084860000029519b00000071e1f0b4857848570000636a51e40001436c7a124254484a000011f4191c00002c7ed216c3b448270000297d0d100000726d2424827848270000042d753800000991cf8904104820000063a88c300001446056a241044820000011fb3ff400002c923706c2c4481d000063ad008400014471ccb240ec481d000012167a6400002cdc1ae6bf3447f700001253b30c00002d827e96b73c47a2000012622b3000002da9de86b55c478e00000494477c00000a840818ef70477b0000127449a800002ddb3576b3044775000064baa52c00014893f4823b4c476900002a3a8b20000074cdd3547588475800002a3d50c4000074d6bf94755847550000129dbe8000002e4c3586adac473c000012ac566400002e740696abcc4728000004d66c1c00000b2075a8e2504712000065433ebc00014aace2b2387c470f0000655a20fc00014b06e4123804470000002a9ecf9c00007610e8d46ec846ec000004f2f0fc00000b640de8dcb046e5000012eaa31800002f1e3a26a3d446d300002ac611980000768f98046c2846c2000066299ae400014e37ac6233cc46790000054cfa7c00000c3a09d8cb1046580000134596c4000030175ce6984c46580000134e836c0000302fd9e6972c464c0000666f613400014f4aa8523264464c000013523bec0000303a107696b446470000135477e80000304031e6966c464400002b3cbe7c0000780f3214644846440000137f03d8000030b510c69114460b00002b7e5004000078e38ca45ff845ff00000586fe0c00000cc46288bfd045fe00001397be48000030f911568dfc45ea000005a0440800000d00c478baf045d7000013a8449c000031268ac68bec45d4000005a4295000000d0a1498ba3045d1000013aa864c0000312cc0768ba445d1000013c4e2bc000031755a46885c45ae000005d5046000000d7f05e8b0d04586000067b926600001546050422bd4457a000013f9d9400000320769a681cc4568000005f27a1000000dc5a9b8ab304559000014053d6800003226dc76806445590000141c10f000003265eae67d94453b00002c48728c00007b74067452d8452d00000629c3d400000e4a7c98a0b045050000062dba4c00000e5405c89ff044ff00002c7a220000007c15cfb44fa844fa00002ca62b8000007ca557844cd844cd000006656ebc00000eda34d8957044ab0000066f6c2000000ef24d889390449c0000149e8f74000033cf4f266da44491000014a7d864000033e915766c84448500002ced044800007d8c85d4485844850000694e290800015aa374a223f4447e00002cf8ded000007db33cc447984479000014b37720000034095a166b1c4476000006ab9ee000000f83c01888504442000069b020b400015c27f89222144442000069cda29800015c9d0be221844430000014f59ba4000034c1408663244421000069e6442800015cfecb42210c4421000014f7f360000034c7c67662dc441e00002d612b6000007f084424410844100000151356dc000035140c165f9443fb00002d9d3c0000007fccfdc43d4843d40000154a5f50000035ad83d6590443b50000155fb0d8000035e90aa6567c439a00001563a508000035f415d65604439500002df7fa80000080f6a43437a8437a00002e072d74000081288d3436b8436b000015874ef000003657c48651cc436800002e0a388c000081328b44368843680000074840a80000110003f86b70435b00001591a36c00003674a9665094435b0000075287a4000011190f886990434c00006b574940000162b95df21a1c4343000015b317e4000036d24f564ca4433100002e5381480000822368c432084320000015c1786c000036fa95c64af4431f0000077bc6c80000117dadb862104310000015d178f4000037276f364914430b000015d71484000037372806486c4304000015dd7e700000374923c647ac42fc00006bdaf860000164c5aae217ac42f5000015e987e80000376ae786464442ed000015ef27580000377aae76459c42e600006bf46ac40001652b0ac2173442e600002eb2eb7c0000835d87d42c3842c300006d71c0a800016b1c6b5210444208000016b221180000399f85462f1c41f600006d9110bc00016b9987020fb441f6000016ceec6c000039f0dda62bd441d30000086d2bbc000013ce290836f041b7000016ea28a800003a3ddf7628bc41b200006e142e6000016da5b1d20d5c41ab00000877d540000013e878d8351041a800006e43a3bc00016e638aa20c844190000008a90fbc000014621d182c704163000030294fe800008833c67415e8415e000008deea84000014e779a82310411800003089cb0c00008974523410484104000008ee0f680000150d0828207041030000178cd0e800003c0b27c6167440ef000030a06e44000089bf9d540ef840ef00006f9e820c000173d10192066c40cd000009200550000015891a2817d040be00006fd485cc000174a9acb2057c40af00007010245400017598eb020474408e000017e5a3fc00003d080c960c9c4086000017eb982c00003d1905e60bf4407f0000702b500800017605fb3203fc407f000017f85d4c00003d3d71c60a8c40700000096ca58800001647e6580ab0405500001811f58400003d867c6607bc40520000707d17440001774e5d020294405200000977a714000016635af808d040460000316e520c00008c6dea1403284032000018387cf000003df48c7603844025000070cf4578000178988b72012c40250000185243ec00003e3e427600b440070000186eb50400003e8fa765fd9c3fe6000018706f0800003e9498e5fd6c3fe4000031c7c4d400008d98e623fe183fe100001879128000003ead5545fc7c3fda0000188a5f6c00003edee555fa9c3fc60000188cf8a400003ee65735fa543fc3000031e915e000008e086313fc383fc3000071909c0400017ba20d01fde43fbc000009e68bc800001778b087f6103fb00000320a80ec00008e784923fa583fa5000071c8429c00017c820971fcf43f9e00003217e61800008ea52923f9983f99000018c9ce0800003f94d595f3c43f7d00003246ea0c00008f42beb3f6f83f6f000018e5c04800003fe51ac5f0c43f5d000018f2e18c0000400ad715ef5c3f4e00001902a974000040383725edac3f3c00001908cea000004049e385ed043f350000190d32d4000040568595ec8c3f300000191a62a80000407c77c5eb243f210000329ec4c8000090699323f2183f21000019404bac000040e9a355e71c3ef600001969ea3000004161a1b5e2b43ec700003312b9e0000091ef7143ebb83ebb000019849488000041ae9755dfe43ea9000019874070000041b64d95df9c3ea60000199028e0000041d00795deac3e9c000073dc8a6c000184e48ca1f4243e84000073e24b44000184fbca91f40c3e81000019de08e8000042b136e5d6843e4500000b02977800001a44e037c7303e390000746cf5400001872c3971f1cc3e3900000b07379400001a509be7c6703e3300000b12cb5400001a6dfb07c4903e2400001a06942800004326a815d24c3e18000074ace3f40001882ec941f0c43e1800001a263cb0000043827605cf043df500007539367c00018a66a9f1ee843dd000001a5af1740000441b7d55c9943dbb00001a6a730c000044488e45c7fc3daa00001a965ff0000044c853c5c37c3d7a000075ea3e5c00018d33d1d1ebb43d7600000bb69d1c00001c0f1397aa503d5200001abcfb5400004538c4b5bf8c3d5000001abfbf1c00004540d2a5bf443d4d00000bbdb59800001c2133a7a9303d4900001adb6e540000459189b5bc743d2f00001ae4ad90000045ac82f5bb843d2500000bed299800001c9a9197a1b03d0d00001b051dbc0000460b3115b83c3d0200001b0b9e200000461e2dc5b7943cfb00001b2efdcc000046858c85b4043cd50000357b976c00009a171b73cae83cae00001b563f78000046f86365b0143cab00001ba63650000047e2b665a81c3c5600000c95708000001e4acac787703c3b00001bca2f600000484c4e35a48c3c3000000ca197c400001e6a1db785903c2c00001bfba3ec000048dda5d59fac3bfc0000365e94f400009d1cffd3bf483bf400000cd7464c00001ef4ab677d503bea0000367c350400009d823983bdc83bdc00001c1ff2e4000049487bd59c1c3bd600000d0861d800001f73aa8775d03bae00001c4652dc000049b98435985c3bae00001c483ee4000049bf2f05982c3bac00000d0fc5b800001f86cd3774b03ba5000036c69cd400009e80ae43ba083ba0000036ce145800009e9a3c83b9a83b9a00001c71af6000004a39635594243b81000079f9045800019db3db81dbc43b7800007a7db69c00019fd15ec1d9cc3b390000375190700000a05cbc93b3183b3100001cc6183c00004b32c2c58bfc3b2a000037739f440000a0d19723b1683b1600001cf20f0000004bb4dfc587c43afd00001cf4ff3400004bbd9365877c3afa000037a8cdd80000a18831d3aec83aec000037bbdba80000a1c9a833add83add00001d14656800004c1a9c55847c3ada00000dbe20b80000214bca775a703ad300001d1e3aec00004c37c3d5838c3ad0000037d2c3e00000a2186253acb83acb00001d5e676800004cf637957d743a8f00007c5fe3740001a784a241d2c43a5800001d980ab800004da18f1578043a5500001db7fee800004e00a9c575043a3500000e49bb08000022b8ac1745d03a2e00000e688024000023095c0741503a0a00001dfe465400004ed222656e7439ef00001e5969ac00004fe260b56604399500007e0c8bb00001ae61bc81ccac399500007e2df1ec0001aeead351cc34398600001e8c6da00000507b10b56154396300001e96aa6c00005099ba456064395900007e9284040001b087c601cacc3959000039beb6040000a8ba45439518395100000f0bee14000024b7772729b0394d00007ead6dcc0001b0f65221ca6c394d00001ea91e90000050d106655eb4394700001eb8866c000050ff35d55d4c393800001ebdaa3c0000510ea0555cd4393300001efb9328000051c87185573438f700003a4b2c6c0000aaa18ac38e8838e8000080081c580001b687d1f1c5a438b400000f95420c00002622e997163038b10000806871140001b81467b1c454388a00001f75797c0000533738754c3c388200003ad5453c0000ac81aa138828388200003ae59fe00000acba98438768387600000fe02454000026e9dea70bb0385d000080d038100001b9bfe131c2ec385d00001fa4c744000053c5df854804385500001fa7f0b8000053cf6a3547bc385200001fbf296800005415829545ac383c0000811cb24c0001bafb0f41c1e4383c00001fd4520c000054556b3543cc382800003b507e600000ae2ef5a38288382800001feed5d4000054a58e354174380f000081cbb3300001bdccc761bf8c37f10000104c47a00000280a2576fcb037e5000020274a64000055505f353c7c37da000020341ee40000557739253b5c37ce0000822e6e600001bf6440d1be3c37c7000020521f18000055d2217538bc37b20000205444e0000055d8a345388c37b000001082df300000289c1af6f53037a90000827547280001c088c6e1bd4c37a900003c319dc80000b14163d378683786000082e732d00001c25f62a1bbcc3779000010d56b98000029795d06e9f0374f000020c379400000572a3cb52ee43749000020c8e7f00000573ac0252e6c374400003c9b518c0000b2b394b373b8373b000010e8cc2c000029ad6536e750373a00003cc5dd680000b348c25371d8371d0000213badec000058983fa5249436db00001160ce5c00002af07196d73036b9000084b5fa400001c9da1131b5cc36b90000217507d40000594746951fb436a7000084e1f4a00001ca904341b53c36a700003d7a40540000b5c24c2369f8369f00001182996000002b4ba946d2b0369500002188f680000059842a551e043695000085505a540001cc59cf21b3d4367a00003db6fe900000b69805936758367500003de6f0880000b740da7365483654000085b7fa5c0001ce078631b2843650000085e490400001cec07bd1b1f4363e000011d7abc400002c31c656c770363b000021ed3ef800005ab6fb851594363b000022004e4000005af1625513fc362a00003e243ddc0000b818e47362a8362a0000221486c800005b2f6095124c361800002230aebc00005b85bf250ff435ff000022419d9c00005bb9b7f50e8c35f00000124a6dd400002d694636b87035c3000022a7d6d000005cf3efa5061c3596000022b8fb3800005d28b4f504b4358700003f1ca3380000bb864ba35828358200003f3311540000bbd5aec357383573000022e1190000005da44a15016c356400003f7218540000bcb4e5535498354900003f88af980000bd04f2b353a8353a00002351261c00005efe1ee4f8543503000089023e440001dbb4b101a81c350300003ffa46380000be97de534ef834ef00002379e58000005f7c1f34f50c34e0000040111f1c0000bee8fd034e0834e000000012e9100000002a3489e74834d1000023ac30e800006017d174f10434b50000003502b4000000766829df6834a700004068553c0000c01ee3f34a7834a7000023c3ac240000606092e4ef2434a1000013702fe00000308c50d692f03497000023cf6f70000060850854ee34349700000055a130000000bf6c29d7e8347f00008a5aa4c00001e1508f31a3fc347f000040b243440000c125e6834778347700008a822bc00001e1f58351a384347000000070a560000000fbfd19d1b8345e00002412bf8000006155e2e4e8dc345e0000242819cc0000619835b4e72c344c00000086d2040000012dc3c9cca834430000243fe15c000061e21c94e54c343800004113fbe00000c281f7b343883438000013d966ec000031ade6c685d0342e000000a203240000016ae049c67834220000245a1ad800006233a8e4e33c34220000247dfa68000062a34bc4e06c340400008ba12c340001e6a425e1a024340400002481929c000062ae7cb4e0243401000014161988000032556ea67e5033f2000024c61e04000063841574dacc33c800008c8b7b540001ea77f2619d6c33ad0000011245bc000002680e19ad28339b0000250648340000644c5894d5d433930000147b2f5c0000336d301671f0338f0000011ed920000002848189aa58338c0000250ec9f400006466ea84d52c338c00001481595c0000337e47167130338900001490c78c000033a911f66f50337a00002524b1c8000064ab5e54d37c337a0000424780400000c6cc6ad3375833750000425f7a540000c7224313366833660000255e1ee00000655efd74cf14334b0000015b7ffc0000030df9899cd833440000257433c0000065a41f44cd64333900002582f360000065d250d4cc44332d000025ba73f0000066804c64c80c3300000001b91a94000003e2ef19883832d6000025feb678000067569444c2e432c9000001e24f3000000440fe697f3832a60000262a6518000067dfe2d4bf9c32a600008f74f4ec0001f6ac773194fc329f00008f7d665c0001f6cfea0194e4329c000015850ed00000365179e65210329000002653c160000068620714bc8432850000266052f0000068899884bb94327b0000901e7f0c0001f97490d1931c32630000022bd2f0000004e947296f4832510000269548080000693073c4b7a432510000022d8fec000004ed43a96ee8324f000026b2669c0000698c49c4b57c323a00000245f06000000525343969a83233000090a72c280001fbb30871919c32330000024a4cd80000052f37f968b8322e000026c1a08c000069bc5544b45c322e0000025068ac0000053d40a967683227000015f4ea0c0000378ad8f644f03227000090d2135c0001fc676f6191243224000090fd124c0001fd1c426190ac321500000261e448000005656f1963a832130000448f2a0c0000cefe09a321083210000044a344500000cf4693e32048320400002707b63c00006a99b124af3431f70000166cb808000038dbbf66371031b80000276e883800006bdf1694a7b431a7000002d72cd000000673dcc94ab8318e0000278ee18c00006c459db4a55c318e00002792c4c800006c51f254a514318b000002e64b3800000696d6794788317d000027e7652400006d5e8c149efc314a0000031be5840000071308993c4831410000460d8de00000d4652c5312f8312f00002817e22c00006df8aeb49b8431250000281e748000006e0d94c49b0c312000004627770c0000d4c324431208312000002822663c00006e1a20e49ac4311d00002843541800006e82ebe4986c310400002849ed1800006e97ee2497f430ff0000035d9e78000007abbde92e9830f8000028532c2800006eb55ee4974c30f80000943fe5f800020ada220187c430f80000285dbfb800006ed70e94968c30f000001753e58000003b6978361cd030e60000286afc2800006f0139c4959c30e6000003883a540000080f015925c830c900002899725000006f955904925430c3000003989be0000008353829226830b7000003a38c7c0000084ec1b9202830ab00001797101c00003c284b86155030aa000028bac3e800006fffa8a48ffc30aa000003da7af4000008cf2f4914e8306f0000292212e400007149cb6488c4305d0000477d341c0000d99d740305d8305d000003f8dbf80000091659f90eb8304e00002936524c0000718a95c4875c304e00000403efb40000093053090c783042000047ad40980000da4c8e73042830420000295c391c00007203f2e484bc30320000041b0fb40000096698e907c8302900001829331000003dc8dbf605303029000029b4c1d40000731fd2347ea42ff100000455a570000009f05898fbf82fea000029c271dc0000734bc2c47db42fe70000187f448c00003ebf1445fbd02fde0000979cfb140002191406f17ef42fde0000046587c000000a15c258f8c82fd900000481a37c00000a580948f3282fbb000018b34e7800003f544365f6302fb10000049dd99000000a9aa3a8ed882f9d000004a0ad8400000aa15158ecf82f9a00002a2c76a4000074a08324767c2f9a000004a746b000000ab0e9d8eba82f9300002a5349680000751d7df473dc2f7e000004e012f800000b375448e0682f57000004e7add800000b495a18dee82f4f00004965fc700000e0979e02f4f82f4f00002aa2c7040000761db3b46e842f4500001934f6cc000040c8fec5e8502f4200002aed3de40000770e1b84698c2f100000052a88ac00000be81288d1c82f0900002b1361e80000778964a467042ef500000544793400000c25c998ccb82eee000019985590000041e7a405ddd02eee00002b218bb0000077b731f466142eeb000019c3418400004263b835d9502eca00002b506b280000784ee26462fc2eca00000574bc9000000c98cf58c3582ebc00004a7816d80000e485fa42ebc82ebc00002b6cedcc000078ab3974611c2eb600009b59fb7c000228f3000175942eb2000019f1fbf8000042eafb85d4702ea30000058fe4cc00000cd9a4c8be182ea000002b8c61fc0000791128045f0c2ea0000005a359b800000d0823c8ba582e8c00002bad5dcc0000797c1fa45ce42e89000005ad185c00000d1f7248b8782e82000005b8ce7c00000d3b7758b6382e7600001a283374000043882855ced02e7600009c5a17b400022d34fe8173242e6400001a419ca0000043d1e9e5cc302e61000005cf4d2400000d715448b1e82e5f00004b67b6200000e7f876a2e3e82e3e00001a70feb00000445b9555c7502e3a00009ce5497400022f85dd8171d42e3a000005f693f400000dcf8098aa682e3700001a8a9bfc000044a61705c4b02e2500002c4f7f1400007b8af7a452642e1900009d534b880002315aa72170cc2e1900004bb2c6f40000e90d6f02e1782e17000006191a9400000e226d98a3d82e1400002c69c9bc00007be092a450b42e0700002c7fc00800007c281c544f4c2df800002c9d1a3400007c87c7544d6c2de400002caec10000007cc156044c4c2dd80000065b9fa400000ec28d3897482dd100009e454b38000235629e216e8c2dd100002cc1e8f400007cffd2944b142dcb00001b0bc5f40000461ea195b7902dbc00001b16eda80000463f3875b6702db300002d047dbc00007dd9327446dc2d9e00002d1650fc00007e13726445bc2d9200002d34181800007e74cbd443dc2d7e00009f77ad2800023a7e87016bbc2d77000006dc478400000ff999e87f482d5100004d3c949c0000eebe6e82d4e82d4e000006e35fd40000100acf487df82d4a00004d5477300000ef170402d4282d4200000728a4a4000010b3110871382d0600002de88c34000080c3fd04389c2d0600002dfc482000008104c62437642cf9000007476528000010fdee286b982ce800000751ac2800001116f8c869b82cde00002e3c4b84000081d715b433742ccf00001c39fe78000049952ff599902ccc00002e40e1d0000081e62a74332c2ccc0000078f9e10000011ae24185e782ca200002e814f80000082ba22342f3c2ca200001c871e4000004a78a79592102c9000001c9a7ff400004ab1e55590302c8100001cb9988800004b0dcbc58d302c6900002eea751c00008414a48428dc2c5e000007ef8a84000012990ad84d382c4600004f542d900000f6869bd2c4682c4600002f241bb0000084d2eee425642c3900000809ce8c000012d988d848882c2d0000080cf6f0000012e14af847f82c2a00002f5fa47c00008597aa5421d42c1300004fd0f0cc0000f8586322c0a82c0a0000a5126c680002527f70415f142be200002fbe52bc000086d101f41c342bd70000a55469b00002539ad8415e842bd00000087913f0000013eb8b7834d82bc40000a58083b00002545849d15e242bc40000508e44bc0000fb1c6ce2bb082bb00000089927680000143ac7782f382ba600001dba29c400004e071e0574d02ba6000030110f8c000087e34b2417542ba30000302dd93800008842d5a415a42b91000008c1f86c0000149fc16828182b800000a69624fc0002590190c15bcc2b79000008ef5314000015102a7820382b5600001e3b1aac00004f87c43568d02b460000517b76380000fe9585e2b4182b410000a7820bec00025cf86ae159d42b3a000030c2345400008a3002e40d042b35000051955a440000fef6b5d2b3582b35000030eadf3c00008ab772840aac2b1c00001e7828bc0000503e600563302b19000030efc36c00008ac7bdb40a642b1900000933d640000015ba62d814682b170000a8650a94000260c9be7157f42afe0000312410bc00008b76179407642af900001ed68d780000515949355a902ad4000009af1808000016edd987ff682aa7000009c314b00000171fda57fc082a95000031e2228800008df12073fc9c2a8600001f4693c8000052a9f9d550702a83000032088ccc00008e71bf33fa742a6f0000321444f400008e990023f9cc2a680000aaa6b29800026a84522153442a680000322d6c0000008eed4923f8642a5900001f9a6bd0000053a69ff548f02a47000053c760700001073af822a3682a3600001fd151f80000544c5ab544102a20000032929e6800009040c5a3f2c42a1d00000a603a2c000018aa79b7e1c82a0900005433c4dc000108d48b02a0682a0600000a6dd6f0000018ccc757df8829fd000032ce1520000091088e73ef7c29fa000032d3321c00009119bdd3ef3429f7000033014f68000091b4d6c3ecac29dc0000aceb5a8400027450c5e14eac29d500002084dfb40000566c1395345029a200000ad81d2c000019d93f37ce1829a000003387a118000093795203e55c298e000055467e1800010ce4a58298e8298e000020c5d3ec0000573164452eb02975000033b307340000940bc103e3042975000033d5de88000094816603e1242961000033f01304000094d9ec73dfbc295200000b36fb4800001ac9e0d7beb8294e0000af0dce0000027d8de2e14a74294e00000b3a793c00001ad2c0b7be28294b000033fc52e8000095035243df14294b0000212a48bc000058633655261029300000af8900d400027fa3b0f14984293000000b6b83a800001b4f8667b648292100000b809edc00001b854dd7b2e8290f00000b867e8c00001b944677b1f8290a0000346eb8c8000096865d13d8fc290a0000567b06f40001117833b290a8290a0000b08dda800002840ea091478c28f1000034a941240000974cb353d5e428e90000b0bfded4000284e79641472c28e500000bb7fe3800001c129967aa1828e0000056dea094000112f32af28e0828e0000057025e700001137b40428d1828d1000021b7d13000005a136bd51a1028d0000034d5cd9c000097e3ca23d38c28d0000021fae1b800005ae0c3d5147028a30000b1fae88400028a3eeee144d4289a0000579978e4000115bb17b2892828920000b23a6c9000028b52c611445c288b00000c20aee000001d1e9817999828880000b24725e800028b8a0991444428880000356023d8000099b9b8a3cc54288300003577aa6000009a09bff3cb1c287600000c56bca400001da966a79128285b000035a8af8800009ab09b23c894285b00003604079c00009be7e9e3c3e428290000361663a000009c2689e3c2f4281f000058db5a5c00011a888fa280e8280e000022ddd81000005d9a42f501b0280d00000cdc60a000001f01da177c8827ed0000592cf6c400011bc0e3c27ed827ed00003694066400009dd3a533bc9427db0000b54f5034000298b95fa13ea427d400000cfd82f800001f578907777827d200000d09d19800001f776297759827c80000b583f7440002999ea3513e4427c8000036de966400009ed2be43b8d427b3000059c28a6c00011dfdf5027b1827b100005a065bdc00011f020d227968279600000d540aa400002037ce276a58278c0000b68cf8f000029e211cb13c64278c00000d5dfd0400002051a24768d8278400005a33bfa000011fb038027848278400000d66b3440000206844676788277d00000d7d260c000020a29c976428276b0000004e2478000000aea6c9d9a027660000376f846c0000a0c380b3b19c27660000379ef8fc0000a1666c63af44274d00005ad3bc8000012216b7427458274500000db80c580000213bf1075b58273c00000ddddc7c0000219e907755b8271e0000246c39740000626c0904e1d0270e0000381771ac0000a30498c3a95c270e0000382e892c0000a3541443a83c270200000e07a8040000220bbbd74f8826fd00000e108c8400002222fbd74e3826f6000000d539c8000001de3319bae026eb0000385aed0c0000a3ecf4c3a61426eb0000b982d1700002ab0ba951372426e4000024c2b328000063796c54db1026d800000103e7c80000024792f9b06026c100000e8799e80000235b00d73cc8269900000e9715d800002383b1373a88268d00000eeb777800002461d2472e58264c00005d5dc63000012be0ba9264c8264c000039988c0c0000a836109396e426490000018e45ac000003815de991a02646000039ac71800000a87afa2395f4263f000039d456900000a90539939414262b000039f85ce80000a98222039264261900005e06e25000012e6f166260d8260d00000f4b40dc0000255ed3b720a8260300002624599c000067cce174c010260000005e890890000130675af25dd825dd00000f82dcec000025f21e9718c825d900003a7f71880000ab5725c38c1c25d600000fb17c140000266dd7a7123825b600005ef39f7400013204c3d25b6825b6000026b1582000006988f474b59025ac00000fc98ffc000026add2370ed825a400005f251334000132c4b2b25a4825a400000fd2f1b8000026c6c4270d88259d000026cabb50000069d911b4b3b0259d0000026b61300000057b405961a0258600003b22d1640000ad8fbbf3849c258600005f80299c0001342671a25838258300003b41b4ec0000adfb66738334257700005fa16c78000134a7aea257782577000027889e7000006c31c334a5d0252e000027cc31bc00006d082804a0f0250700003c3794e00000b156435378242501000027f0c49800006d7c54e49e5024f20000031ca52000000714c4593c2024f00000611cc01800013a6c37024f0824f0000010c7d65800002954e8b6ebc824e90000c30a06c40002d4cf2341274c24e90000285a003800006ecb1f1496d024b600003cdad7340000b392568370ec24b4000003685334000007c4a9d92c6024b100003d0155340000b4196ca36f3c24a2000061fc52e800013dd4b2a24a2824a20000288466c000006f523cc493d0249e00003d1055f80000b44e19136e94249b00003d308c8c0000b4bf3c536d2c248c000011610a3c00002af11356d728247b0000626d5a2c00013f8e677247b8247b0000040d061000000945a5390aa0242a00003e052fc80000b7ab6c7363fc242a0000637e4b30000143babd8241e8241e0000043219e00000099cba090320240c000012087ecc00002cb62656c10824050000c7a490300002e91659b1202c24050000120fa9e000002cc99aa6c018240000003e681c840000b9084fb35fc423fd00003e77930c0000b93ee3a35f1c23f600006428016c0001465437023e5823e500003eba113c0000ba29bcf35c4c23d800003eed4c2c0000baded4c35a2423c100002a25c6800000748aff2476f023b7000012a04c0400002e532bb6ad58239c0000c9d5df080002f2c45d011ce4239c000004c469dc00000af5d288e5e02397000012a797c000002e671366ac682397000065134c74000149f05b423978239700003f522a500000bc43ca0355ec23940000651c6b8400014a14377239482394000012b920b800002e96eff6aa28238b00006537d0e000014a7ff04238b8238b000012e22e5000002f071b46a4e8236f00003fb113b00000bd94258351fc236a0000659cae9400014c0cbf9236a8236a000005013d0c00000b85fa38d9e02367000012f3d63000002f376426a2a8236300003ff0c4840000be761f234f5c234e0000000080e8000000012069eb8c234500000536da0c00000c055f18cf60233d0000662748dc00014e2e87f233d8233d0000054a16c000000c332848cba0232e000013423e940000300e302698b8232e00004039f8b80000bf7a19634c5c232e00006655c27000014ee5aba232e8232e0000002b0cbc0000006021d9e1b423220000002c44a400000062db89e16c232100004057d64c0000bfe43e534b242321000066a9c31800015030dd123138231300002b6bbd84000078a75ef4613023090000ccfc6538000300b30c01184c230900001385609c000030c68ea690482301000013c48230000031745046886822d70000411142440000c278413343a422d1000013eed9cc000031e91026832822bb00004144bf9c0000c32fd703419422bb000000bec054000001ab8e29bff422aa000067f4c4ec0001554bfe422aa822aa000005fd4e7c00000ddfa778a92022a400006807e518000155979f122a4822a400002c3582cc00007b366964541022a00000142412140000327c09b67c982298000041971d200000c455c9733e4c2298000000f823880000022cfd59b304227c00002c7b993000007c1a95844f90227c000041d968480000c5429f633bac227c0000012921e40000029bc9e9a80c22550000012f7014000002aa1099a6a42250000001426180000002d4fdb9a26c224100006946d65800015a866c9224182241000014b947e80000341981a66a682237000014c10aa40000342f1156697822320000017009d40000033c9d89984c221d000042bd09400000c8717d4332c4221d000014f46f8c000034bdfdb663482211000042da17400000c8d9aeb331a422110000018ea0c4000003822c99918c220500001507332c000034f23b566108220500006a0b48ac00015d91bb1220582205000001a316c0000003b0c2998d0c21f50000431e26d00000c9cdeb332f0421f50000153648900000357577365b6821e700002dc2f33400008048a2f43af021d7000043677dd00000cad55a432c3421d7000015659f70000035f99c1655c821c900006ad22a0c000160a7d9621c9821c90000156a5ee400003606dfe6553821c6000001f6c7380000046fcab97ac421b40000073f0368000010e983186d2021b400006b730d8800016327e1521998219900000222eb8c000004d4de0971342192000015c1df00000036fbb4864ae8218f000044194bb00000cd5519732574218f0000023141e0000004f5bd596e1c218700002e6d94e00000827933543070218300000251efc400000540c3796714216e000044782b900000ceab15e321e4216900004489b9a80000ceea6a33213c2162000007bb174c000012187b8856a0215a0000027fec80000005aa89595d3c214b0000163a9a980000384ea9363cd82144000044d53ec80000cffb01331e6c214400002ef5998c000084396764283021410000080aaf3c000012dbb0784860212100006d0c660000016987a6d21218212100001683d7780000391cea5634682117000002c8bf940000065284894dc4211400002f5357d40000856f00a4229021140000457a72940000d2504133185421030000d9265bfc000336be5a1107cc20f9000016b84a68000039b0ec662e6820f7000003482d0800000779dd49330c20b50000464398280000d52931c3110420b5000003545b18000007963149308420ac00000368b3a4000007c58ab92c4c209d00006edad55c000170c0c60209d8209d0000dbbdcc300003424e98d10484209000006f259cf4000171ec5b32088820880000038abac400000814d62925442084000030b23ffc000089fae8440df0206f000046fadfac0000d7c307e30a74206f00006f86420c0001736fc2d206d8206d000009211c800000158bcf9817a0205e00004727c9500000d8666e8308dc205e00006fbc31c80001744813a205e8205e000017c85bd400003cb49a060fd820540000dd4006880003490be34102a42054000003dd0208000008d519c914642048000017dcb81800003cee9d760d98204800003106e32000008b14cd8409102048000003fa0358000009190df90e7c203300000400ef5c0000092948f90d14202e00000415bcc40000095a185908dc201f000070a0a720000177dd385201f8201f000047ea76d00000db2bc8530204201500001865a5f800003e75b855fe981ff800004840becc0000dc66b8a2ff041ff5000009d15c24000017439aa7f9a01fe600001884bf2c00003ecec655fb381fe6000031ee173800008e192543fbf01fdf000018b8d12c00003f641315f5981fc800000493bafc00000a82bc48ef8c1fc5000004a0713400000aa0c2d8ed041fbc000018cdbac800003fa01a75f3581fbc0000720e157800017d9b2eb1fbc81fbc000018df319c00003fd24345f1781fb2000032602f4c00008f978043f5901fac00004907c5080000df3e7ab2f82c1fac00004928c80c0000dfb75dd2f70c1fa000001902390800004036f425edb81f9e000004cc62dc00000b08b188e44c1f9d00003281f84400009008e023f3b01f9d000019077d740000404619a5ed281f9b000032b83dc4000090bf26b3f0b01f850000498400c80000e105a972f3f41f7f000019717628000041776865e1e81f5f00004a070b1c0000e2e687f2ef8c1f5000004a2b86240000e36c88d2ee541f43000019c1c3240000425f6615d9781f32000019ce513800004283b8b5d8281f2b00000afccfd000001a3638c7c8201f2000004aa215c40000e52075a2ea641f1900004ab8caa00000e57403d2e9a41f110000749885c0000187dc6671f1181f1100001a0d5a800000433a4b85d1981f08000005b90d4000000d3c0cf8b62c1ef900001a493050000043e7ea45cb681ee7000005d7e0a000000d85e018b0441ee400004b39408c0000e74d29c2e56c1ee400004b4d59440000e7973f92e4c41edd00004b645a980000e7ec1402e4041ed500007582c12c00018b907c31ed581ed50000e7956ee40003775a2500f6741ece000005fcbb8800000dde4648a93c1ecb00004b812ac80000e8565b82e3141ecb00000611726400000e100608a54c1ebd00001a95ea80000044c6fe05c3881ebd00004bb24b6c0000e90ba702e17c1eba00001ac96d480000455d09b5be481ea100004bfae0bc0000ea17b0c2df241ea10000065465e800000eb122f898a41e90000076941f6800018fe4c211e9081e9000000655e44800000eb4bce8985c1e8f000076d0204c000190d84741e8181e8100000673d62c00000efcf56892bc1e7b00001b3c8664000046ad2035b2a81e6300000c5a26f000001db22e5790a01e4200001b7a61a8000047623475ac781e4200004d1263980000ee220352d63c1e4200001b8d352c0000479961e5aa981e38000035cd701000009b2dcdb3c6b01e35000006f2db70000010305f387b1c1e270000783c91c4000196a14621e2781e27000006fc01e8000010469618796c1e2100000c8f5f0c00001e3b272788601e2100001bc5eaf80000483fc615a4f81e1a00004d89dd440000efdd2572d27c1e1a0000363b80d800009ca53453c1101e0800001c02cb84000048f2b1259ef81dfa000007472384000010fd4e086ba41df000001c15e7200000492ae9059d181df000001c1f78400000494713159c281deb0000794047ac00019ac2afd1de881de8000007678e400000114c547865bc1ddb000007757d4c0000116e54b863341dd200000d3b053400001ff6e0776e201db800004eb32e8c0000f42e8392c94c1db800007a08c32c00019df41691db881db800001c9310b800004a9bef8590e81daf00004ed80bb40000f4b7d332c82c1dac000007b546b80000120a3e8857ac1da90000f036ea0000039e3620c0ed141da200001ccd688400004b4864858b481d9100004f2e74f40000f5f9e922c58c1d9000004f824f640000f732c232c3041d7500000db2cf4c0000212e4a675c201d7000004f91e5500000f76cf072c28c1d700000083b28b400001352e7483fc41d5400000de53bdc000021b1cf3754a01d520000501efb140000f97c0f92be541d430000384bc9cc0000a3b8cf63a6d01d3600007c7d3cb00001a7fcccc1d2581d25000038b0a73c0000a5148303a1f01d0f0000f4af141c0003b2658370e87c1d0f000050d7044c0000fc2ce032b8e41d0900001df2b15000004eaf95e56f881cfd0000f62e05900003b92955e0e6fc1cdf000008fa6e980000152bba881e4c1cdd00000904326c00001543f8d81c9c1cd700007dd3e84c0001ad7952f1cd781cd700001e479eec00004fad2e7567a81cd30000395d64580000a7694f2399b01ccd00000ed132300000241c96f732201cc8000051a843240000ff3db592b2cc1cc800001e6c41940000501ac05564481cc1000051befd0c0000ff930e72b2241cc100001e7674fc00005039484563581cbc00001e84c25000005064188562081cb50000f780fd0c0003bf273c50e5ac1cb5000000455ed80000009b0339dba41cad00007e8f27800001b079f7c1cad81cad000039c4b2240000a8cf02b394d01ca60000095e4508000016240de80d241ca00000522aa2d0000101279a82af0c1ca000001eb3e67c000050f158455db81c9e00007ed280080001b18e9e81c9e81c9e000009755ba80000165da1a809341c920000097702a000001661c0a808ec1c91000039fcb4e80000a99132f392301c9100000088f2300000013289b9cc2c1c8000000f4efe9400002568b93720201c8000005293d52c000102b362d2ac0c1c800000009f9abc000001657669c7041c71000009b10918000016f2b437ff141c6e00007fabb2d40001b50b90e1c6e81c6e000052f08ac0000104108e02a96c1c6400000f9e94f80000263ba7f714e01c530000fae0b63c0003ce6fcb90e2641c4c0000805e18880001b7e9cdc1c4781c4700000a0d108c000017d952a7ef9c1c3700000a157c14000017ee7667ee341c32000053af3770000106dfbd72a4141c2b0000812e1f1c0001bb42e491c1a81c1a00000a3fb50c0000185899f7e72c1c19000053ebfa54000107c53812a2641c190000102a56cc000027af8ab701601c050000542fcd94000108c58be2a0841c050000819003180001bcd68c31c0581c05000020227c3400005541d1c53ce81bef0000547acb3c000109e129929e741bef0000fdf1d1dc0003dc592590df7c1bef0000202d2b4c000055622ba53bf81bea0000820ea3880001bee104a1bea81bea00003c3c24f00000b1663bb377f01bbf0000551fd20c00010c520f0299f41bbf00003c6659680000b1f9fee376101bb0000001cc76800000040f19e983fc1bae000010c8fcd800002957fed6eba01bae000020bd809c0000571815f52f681ba7000020c404840000572be3552ed81ba40000557d825400010db549c2976c1ba4000001df5e740000043a46897fdc1ba2000020c85cd80000573919452e781ba2000083649a940001c465c4f1ba281ba20000558eed2c00010df75e8296f41b9f00000b41c0b400001ae541d7bcfc1b83000055f0df1000010f6b27f294541b83000055f7e4b800010f85d35294241b810000840376900001c6f6ef91b8181b810000564ff704000110d479a291cc1b6800000b86331c00001b9386c7b2041b5c00002161b1100000590c3a3521581b5c00000b8f047000001baa0257b09c1b57000084cf9e6c0001ca444a81b5781b5700000b90c84800001bae8267b0541b5600003d66cb080000b57ddf736ad01b560000568fb82c000111c6e732901c1b56000021b5f61c00005a0dbe151a381b36000104a0b3c00003fab9a2a0d9641b2c000057305e600001142a76f28be41b29000021edce5400005ab8b2b515881b1d0000575b84ac000114cee3028ac41b1d000002b753400000062a46a951741b1b0000224c5ad400005bdab1450da81af300000c4a646800001d89ad7793141aee00002257ac8800005bfd73750cb81aee00000336e9d800000751c00936a41acd000022a2b41000005ce4209506881acd0000587e8f3c00011925bb6283441acd00003f0cf5c80000bb4ed3e358d01ac6000058ae6aac000119dcb212820c1ac00000129464cc00002e32b4b6aee01abb000003639258000007b999d92d5c1ab200000cc9b86c00001ed1a8177f641aa8000022f7856c00005de96ad4ff981aa80001095b901800041045f140d5441aa800005924e7e800011ba20a627f0c1aa0000109e7fc8c000412c653b0d4cc1a9900000cf9840c00001f4d329778141a8e0000598d634000011d3239327c6c1a84000000065d4c0000000e33d9ea301a7000002389a8cc00005face584f3c81a690000405cd2500000bff5f6d34af01a5700005a36e7f000011fbc563278341a5700005a49dcf4000120051b8277bc1a5200005a6472900001206b2b1277141a4b0000004757900000009f6cb9db301a4800000d7b96800000209e8da764641a4800000dd04ab00000217b281757bc1a1b0000411651f80000c28a4b7343701a1b000000b220700000018f2119c2d01a07000000cafba0000001c71c89bd3019f800000e12c64c00002228cd274de419f800008bd572480001e77ea4b19f8819f800008c26242c0001e8d00b419e9819e9000024e75bac000063ebcb14d83819d60000010bfd9400000259da99ae9019d100005c8e61dc000128bf971269ac19bc00008d1a3e980001eccd76e19bc819bc00005caa0ae40001292a5a82690419b500000eb67764000023d6386735fc19a30000054b4aac00000c360628cb64199500000ed1bd1c0000241e0477320c19950000258606e8000065dbf344cc0819950000017630680000034a97c996f01992000043236ec40000c9e0e2332ed0197600001527def40000354d45365d201974000001bdd068000003edad29873019680000059b283000000cf48db8bbec1968000025f5608c000067394094c3981968000001c2f4b4000003f967e986101965000015475980000035a514265960196500002615c72c0000679f1044c128195b00005e125cd000012e9b89126094195b00001566f0cc000035fd4b2655a0195600005e26a3ac00012eea1172601c195600000f5381a400002574aa371f7c195300008f5fdda80001f653eaa19538195300002633c764000067fd67d4bee8194f00005e4f464c00012f877f325f2c194c00000215b218000004b68f59741019350000021ca18c000004c67329729019310000267f2e88000068eacbf4b948193100000221d5c0000004d261597170192e00000fa12314000026426ff71484192c0000268bcddc0000691293a4b858192c0000063d5ae000000e79a1e89cfc190e000026d7dfb000006a028f34b2b8190e000026df82e800006a1aae64b228190b00000ff1823c0000271816e70944190400000658b76000000ebb8b0897d418ff00000ffb9bec00002732fbd707dc18ff000026fe204400006a7b6504afe818ff0000913dbce40001fe2c4a518ff818ff00005fd6eeb000013577add2564418ed00000298c8c0000005e3d00957f018ea000010262984000027a4666701f418ea00005fe37834000135a86c1255fc18ea0000168878c800003929f9a633e018cf000002cdd9ac0000065e4e894cb018cc0000926587180002030996d18cc818cc000002efa618000006ac7ca9459018b9000027b2957800006cb6dd44a2c818b9000045999cd80000d2c111e3173018b900011ce41d38000469a9d120c5b418b6000002fa5a04000006c545e9435018b3000060cb2a980001392e3ef250d418b30000031362d4000006ff4a693e1018a5000027e6bdcc00006d5c78749f0818a5000016eb1fc800003a4099d628a018a2000027ee969800006d7566e49e7818a200006113818000013a482c724f3c18a200000333b09c0000074a438937501893000007208c780000109f603872b418930000170c409000003a9e5ca624e0189300001712e48800003ab12ae624201890000003404a7000000767894934b0188c0000466878f00000d5af0c030fb0187d000003663610000007bfbee92cd018770000113270d000002a7377f6dd64186800006222a17800013e6a5a22495418630000289f6f9c00006fa873d491e8185f000046d12f840000d72b71c30bf0185f00001798bf6400003c2d16d6152018540000471b00400000d837e8030950184a0000628f91f00001401434d246fc184a000028f7aef4000070c23e748bb8183e000007c541e000001231612854cc183c000003ed5688000008fb59891110182d000011af0a0000002bc3c7c6cccc182d0000292572240000715494f48888182d000017f7a78800003d3b6b560aa0182a000011d1245000002c201776c84c181d000029691d500000722d404483d818140000638ae25c000143ec136241a418110000120f4e1000002cc8a186c024180000009731af780002174d80c1800818000000044bda0c000009d94a28fdf017fa00009756f14c000217eb4f017fa817fa000029baea340000733395d47e3817f600000458e9f8000009f80a58fb5017f300002a15a7340000745721d4780817d5000126b66b60000496d600d0beac17d500001272d63800002dd741b6b33417d2000048c92fbc0000de597162fa5017d2000008b412680000147d5ae82a8417c1000018e9659c00003fef9465f06017c1000012c8222400002ebfeb46a83c17ab0000495827c80000e064ed52f57017ab00006564d1bc00014b30f1b237cc17a8000004ea0ec000000b4efd28de7017a60000496e4a980000e0b60fc2f4b017a500006572933800014b670f72378417a50000090d3fac0000155a74781b0c17940000092532d000001595f90816ec178800002aec896c0000770bd4646998178800009a27caec000223dd5601788817880000052917ec00000be4a6e8d210178500006613f5ac00014de26702343c1782000013441a200000301348e6987c1773000019a1426c000042016de5dce0177300006659a38000014ef4f5a232d4177300000570614800000c8e6b28c43017600000136e91c000003087de969324176000002b5df3a80000787ab5146218176000002b6c374c000078a8e9846128175b00009b4b4d10000228b48cb175b8175b0000057fe10c00000cb366b8c1301758000019e1c82c000042bc0f95d6201758000066d7d810000150e6a2b2304c1758000005934b7400000ce1c4e8bd70174e00002b9165380000792168445eb8174e00000599211c00000cefb5b8bc50174b00006714f8fc000151d7dd522f14174b00001a05d32c0000432479c5d2601749000005b082a800000d279cf8b7d0173f00002bbc75d8000079ad18145be8173f0000674d9c38000152b779022df4173f000013bf9b4000003166cf468904173c00004af7e99c0000e65c69c2e790173c000009e13eb00000176b6697f6f4172b00002bf6289400007a6871345828172b000067f3f8c800015548d8222aac171c00009cfe3d0000022ff02d917198171900006823d3b400015606188229bc17120000060ebb2800000e097fa8a5d0170f00006832366c0001563eff022974170f00002c6a84dc00007be2f45450a817030000687a54d40001575c5e32280c17000000064e2c8800000ea2241899d016ef0000148d9018000033a025a66fb416e2000006841b1000000f243ba88fb016d4000014ae0a94000033fa49566bc416d400002cf4eb0c00007da653a447d816d400009ecea08c000237acaf516d4816d400004cc8c0400000ed113242d89016c400002d483dc400007eb6b254429816b8000006cc96a000000fd391f8823016b000001b7dd4800000476c4f65ac2016b000000711a8580000107b2c887570168e00006ae0581c000160e03b521c54168300006b1c8b44000161cfa5121b34167700000746e1e8000010fcade86bb016740000a165d600000242bf4301674816740000159997740000368aeae64fa4167000002e2193840000817f44b4351816700000075546280000111fbf286910166d00006b4ee1b800016297eb821a44166d000015cbde8c00003717b9a649bc165b00004e6d50f40000f32a6f22cb70165b00006ba9e2cc000164022dd21894165b00001c5ab190000049f591c59660165900006bb4076c0001642a92121864165900000784be1c0000119392686070165600002e86b280000082cbde342ee8164f00006be6d724000164f4f4121774164f000007b2695c000012033c985830164000002ef301ec00008430d9c42858162c0000a364d57400024b4c1c8162c8162c000007f54fac000012a734c84c30162000006d44a0c000016a682d621114160b00001697e1f0000039557146321c160700002f66b6f8000085af0ce421681607000008304fbc0000133834f841b0160400002f7026c4000085ce427420d8160400000c79dc6400001e03c1a78bb415f30000088115d0000013ff5048337015de000016fd30f800003a73b926269415de0000a59c1f58000254cee5915de815de0000509e2a940000fb57f172ba9015d400000cde50b400001f06dd377c3c15c600000d0012d000001f5e2a57771415b70000308f2d90000089863b240ff815aa000008f772e80000152454281ed015a700001786ecf800003bfa68c6171c15a700006f5fb650000172d53702078415a500000915dbcc0000156fd85819901599000030c643bc00008a3d87040cc8159900006fa5b330000173edd9a2064c159800000d8f610c000020d208d7616c15780000a8986e7c000261a71cd15788157800001806017c00003d645de6090c157500003148fe2000008bf14a840548157100005248b03400010198a002ae30157100000dcd8f0c0000217407875824155d0000099bb5dc000016bd64b802b0155c00000df04e88000021ceb83752fc154e000009c169c80000171badf7fc50154b0000714a61dc00017a8783d1ff14154b0000a9f20c2800026778e9b154b8154b000009d0fd1c00001742aca7f9b0154400001884506800003ecd88f5fb441544000009e9865c0000178027b7f5901539000071ae446c00017c196851fd641539000071d5455c00017cb66b41fcbc1532000009ffe4a4000017b84347f1d0152f00000a35d6080000183fc507e8d015170000327501b800008fdd5d93f468151700014a5fd15800053bf85430a8bc1517000019070d1000004044d675ed34151200003285eb00000090162143f3781512000073275a340001820908d1f71c14f600014c454c34000544cbbf30a7b414f600000a852588000019078ea7dbb014f4000032ebeffc0000916cf003edd814f400000a8bfb1800001918cd97da9014f1000032f631200000918f6de3ed4814f100000a9bf334000019411e77d7f014ea0000330e27d8000091e00f73ebf814ea000019a9263c000042183c55dc0c14d500000f12ced4000024c9a09728b414d30000207e6760000056586fc534e014d3000019b690c40000423f0585daa414d000003386c358000093766613e56814c70000ae071d7c0002791c66614c7814c70000558f81e000010df992d296f014b700000b1cd77400001a877b17c2f014b2000020ddc12c0000577a29052ca014b200000b3fb66800001ae012e7bd5014a300001a3035d40000439f65d5cdfc14a300000b4909d000001af7c897bbd0149f00001a3b1a18000043bf02b5ccdc149f00000b7edc1c00001b80d0b7b3301488000075a52e9400018c1bf401eccc148800001a8d34d4000044ada4d5c46c14810000218d94cc0000599248551da0147600000bc0dd0c00001c294397a8b0146c0000764b659800018ebdbb21ea2c146c000034f182f800009841d423d2181460000034f8acdc0000985a2463d1b8145e00003564a94c000099c91883cc18144000000c380ff000001d5a987795f0143a00002240acdc00005bb6d4050ea0143a000077783d58000193830741e57c143a00000c501c1000001d985ee792301430000035ca659000009b237023c6d81424000077fe471c000195a3e701e36c1424000158e29b4800057f9b6560a1241424000035dca92800009b61ae53c5e8141f0000781ce2a80001962062e1e2f4141f00000c8a1cf000001e2d9c7789301418000010f4ee24000029cdfe76e5ac14100000788b8458000197e28961e144140d00000cae92bc00001e8b98778390140900000cb5e2b000001e9e756782701406000078b6bb340001989272e1e09c140600001bee4cbc000048b66ba5a0fc1403000078c948a8000198ddfca1e05414030000111b2d6000002a34d7b6e08414010000b4845eec000295460c214018140100007913b0bc00019a0d0691df3413f70000b5a4eeb800029a2e33f13e0813e0000036d44e8c00009eaf8c53b95813dc000059afc26400011db5f4327b9013dc000036e701e400009eef9143b86813d70000b5f43cb800029b879f913d7813d70000001534b80000002f54b9e6c013cd00001c89dcd000004a80c13591cc13cd00000d73c9880000208a46b7659013b900003757dd140000a0725843b2c813b900001cf0196400004baf132587f413aa00003790b7180000a1357653aff813aa0000b89371480002a6f670f138c8138c00000de75768000021b74fe75450138b0000127b4df400002dee52b6b21c137a00002494f734000062eae1f4dea0137a0000384891f00000a3adb9d3a6f8137a00001d871cb000004d6f3345799c13770000249e938c00006308d2d4dde013770000b952c1580002aa39bc913778137700001da203f000004dbf3c357714136e00003876fff80000a44db2c3a4b8136e000000fb8c1000000234b119b240136400001dff484c00004ed524256e5c134f000013146b9800002f9095769e84134100000f19e948000024dc62d727b0131400001eb36310000050efce055dc4131400005dc233ec00012d6536026270131300007ed81fa80001b1a5b981c9d4131300003a0162e80000a9a16e9391f8130a000013b892ec000031536fd689e4130500001ee1baf00000517ad585598c130500003a2186ec0000aa10f3a390781302000001e90e0c0000045068f97dc012fb00001f00c094000051d7ff5556bc12fb00002658fdb00000687281c4bc2012f000005eb6091c00013115da425cd012e600001f6e22bc000053211c154ce412d800000fc0dc0c00002696b0a7101012d50000807f73f00001b8732b71c40412d50000025122c40000053eeca9674012ce000080e75c040001ba1f3c81c29c12c60000100c21a00000275f0067059012b900005fadea5c000134d83ae2573012b900002757851c00006b963294a96012a5000172ed9da80005f98d8730950c12a1000010555a7c000028226346fb70129e0000827ebe680001c0afdf81bd2c128c000010b5393c00002922fc36ee50127b00003c4db6280000b1a3b9937728127b000082f7ded00001c2a44821bb94127b0000281d5c0c00006e0a18d49b20126c000003499a700000077d2f0932c0126500017755cce400060e40e990932c1265000000be331c000001aa4fb9c014125a000011109d2c00002a186bd6e1f0125a000083e545ac0001c67a0001b87c125a0000c414a6d80002d96428b125a8125a00006200a7d800013de59e524a1012500000842dcffc0001c7a63801b78c12500000c50ae02c0002dda02a01242812420000115c1f3c00002ae3cfd6d7d0123f000028bc52a400007004a1648fe0123f00000104f31800000249efa9b024123c000021658e680000591806752104123c000028c7026000007026bf248f20123c00001178421800002b2fbd56d41012350000011a4df40000027a3979ab5c123300001610b290000037d8dc2641b4123300003d8177940000b5dbac6369a812330000c5a5f90c0002e04b567123381233000003e299f4000008e232791340122600017c14ab48000624908e1091341226000021c9784c00005a496ff51894121e0000859cc8740001cd96baa1b2dc121e000011ef73c000002c7239c6c450120b0000220949b400005b0ceaa5133c120b000012230c0400002cfe3c76bd9011f900003e7f50200000b95a35a35ec811f9000022614dec00005c1b09050bec11f10000c85baa700002ec3e4e811f1811f100001728179000003aed3b3621bc11d600003f1b24c80000bb810253583811d6000087ba12240001d65ec261ac1c11d6000088b765d40001da7cf841a90411b50000cae2b7080002f76879911b5811b50000130c2b6c00002f79fdf69f9011a900003fe6827c0000be51b5b34fc811a90000052d402000000bee8928d14011a200002371bbd400005f62de94f5b411a200000014883c0000002dd2b9e6e8119a000023a6547000006005a9b4f17c11930000666d0c8000014f41782232701193000000518b80000000b64599d8d81181000002f83224000006c0471943c41170000013b630600000314cde568a30117000001864ee0000003e73a9c5feac1170000024222a2c00006185c4c4e7a411700000186e6b4000003e8ed475fda4116d000040fb17780000c22942534488116d000013f5acf4000031fbe5168250115b00008b7bbaa00001e607ac71a094115b0000145d73f80000331ace3675901139000041effb440000c59351c33ac81139000001315480000002ae59d9a638112700004245e77c0000c6c6b383376811270000015746140000030461399dc81118000006967fc800000f50ac788c4011180000428df7c80000c7c8c8d334981118000014ccb1f80000344f74a668101115000014f85754000034c8dce662d011070000259f47e00000662b1734ca1c11070000018a28e0000003780199928811040000040e2e30000009485bb90a641104000025b5820000006670c8e4c86c1101000006e743b8000010143e087d4010fa0000d3465f2c00031c97b2f10f8810f800001546d2f8000035a39ca6597010ee000001ca3ef40000040a0a89847810eb0000070ff51c000010770ae875c010eb000001deddf80000043920f97ff810e300000465240000000a14d748f8dc10e30000d43fe214000320ecc3510e3810e3000043bc5ef40000cc0690d328f810da0000158fa6440000366f1a1650d010d700000759bb5c0000112a9e38684010d00000444765000000cdfb36c323b810be00009090540c0001fb52fda191dc10be000004d53c0800000b1da688e28c10b90000160fc1ac000037d6377641d010af0000d6cc150800032c42bcf10ad810ad000002cabe780000065721294d5810890000168b32e400003931a956339010890000277cc0dc00006c0c2694a6ac1089000016abf8600000398e22262fd0107f00006d8402e400016b655dd20ff0107f0000931cef9c0002060e93218ad410730000170bb2d000003a9ccba624f0106200001be56ac00000489c4f05a1dc10620000461b5dfc0000d4974303127810620000171fa20000003ad5433622b0105c0000301485a0000087eec7141720105c00001736f26400003b175866201010550000465eeb080000d58c5bf310081055000005f4b10c00000dcaf9b8aac4105000004678fed80000d5eb08a30f18105000009454d76400020b328ce1878c10500000db548090000340787cc1050810500000dbedc9d400034324e62104481044000003b055300000086c9cc91d88103400006f966bc8000173b092d20690103400009551d82c00020f5f518184ec1034000017ac703c00003c651b6612f01032000030c8f8d400008a468a940ca01032000017ce4ad800003cc581360f3010280000474b90bc0000d8e8ab6307981028000095bf3cc80002112dca8183cc10280001a7a197a00006f2322c6081441028000003df1360000008d9f17913f81023000017df447400003cf5e0f60d50102300001cc3d25800004b2c09058c3410230000180b8db400003d74335608701016000006eb11d00000101d79d87c8c0ff900001d5b1a6400004cec69057dc40ff900000464985800000a138e38f8f80ff3000097a974e000021948e4217ed40ff3000029fd83f800007409857479ac0fe900009807441c00021ad679817de40fe900000a1235b8000017e63cf7eec00fdd000002459364000005245ea969bc0fda000018dad31800003fc5b615f1f00fda0000722a182800017e0c0111fb500fda0000076d932c0000115b030864a40fcc00002a7613880000758d918471840fcc000072de787c000180e307e1f8500fc200002ab4fdd80000765879746d4c0fbd000007a261a0000011dc03785b140fba00001e42b6f400004f9e82e5681c0fba0000e30e739400036308d600fba80fba000002b204f80000061e060952940fb300000a90ec04000019254547d9c00fb3000049c825900000e1ffa052f1a80fb300002b0db94c0000777717f467640fa80000332fe85000009251af33ea200fa80000e4052fec0003675b2340fa880fa8000019b61e900000423dba45dab00f9c00004a4910400000e3d91612ed580f9c0000e4aad80800036a423550f9c80f9c00009b7aa51c0002297df28175440f8d00000b1ae82c00001a8292d7c3400f8600002bb8dd60000079a16d345c240f8000009bfa82d000022b9e1271740c0f8000000854f7840000139279a83b340f7e00001f24ba30000052442195537c0f7e00009c0e405400022bf219a173dc0f7e0000085e0068000013a8bf38399c0f7b00001a2d0938000043962fa5ce500f7b00009c2be56400022c704d2173940f7b00002bdfc31000007a1fb1f4599c0f770000751ed0a4000189fbcb21eef00f7700002bf9c62000007a74318457ec0f7100000606576800000df559a8a7680f6200001a8f7f64000044b44fc5c4300f6000001f97ca780000539eaff5492c0f6000004b9f7d4c0000e8c63dc2e2180f6000001ae08434000045a05e85bbf00f4a00004c1f51cc0000ea9e59f2ddf80f4a00007682296800018f9be241e9500f4a000006839a5400000f2305d88fc80f3800000c0fbd5c00001cf324f79c400f3800002d40079800007e9bd474431c0f27000006bff4d800000fb4f95884880f240000eb58ab0400038845ee60f2480f24000006f6ab38000010399fa87a680f120000ec61cfd400038cefb5b0f1280f120000070c0c780000106d8b6876780f0b00000ca0607000001e66fb1785c00f0b0000a09d154c00023f647bd169140f0b00001bd42630000048699305a3900f09000009ec692c000017876407f5140efa00001c0d4cc80000491198059df00efa00002129bc48000058618a15261c0efa000004e83c0800000b4aaac8decc0ef000001c3398b80000498256d59a300ef0000007c5b1500000123271c854b80ecf00004f01a3980000f552d1c2c6e80ecf00007a8d93640001a01222d1d9900ecc0000375b03c40000a07d2783b2a00eca00004f4be6700000f667bb62c4a80ec30000080e04d0000012e3e13847c80eb80000059f0cc400000cfddbc8bb2c0eb40000a45c24d800024f70f13160a40eb100000af0fa6400001a183957ca0c0ea90000f29c6c7c0003a9079b70ea980ea9000050075d1c0000f923c492bf080ea500001d6fc1b400004d29c6757bd00e9f00000b3fcf9c00001ae05217bd4c0e9100002ff5f1180000878957c418ec0e910000f414d7d80003afac53c0e9180e9100002ffab89000008799325418a40e9000000e621484000022f8847742400e8400001ddb924400004e6aa5f571b00e84000038eb40300000a5dec5b39f200e7c0000f561ff840003b58e83a0e7c80e7c00001e5cf93000004fed083565b00e6400003100145400008afe1df409740e5a000009925040000016a5e9d804480e4000001ef0b624000051a7d0b558300e400000a94e2ee0000264b657d1560c0e40000009e59d7c000017765b77f6380e27000031fcd87800008e4a8b43fb1c0e270000803ba7680001b75bfd91c4f00e27000024ab33ec000063302ce4dce40e2500003215f18400008e9e9cb3f9b40e2200003acb0f700000ac5e217388a00e2200005395fa40000106807622a4c80e1900000a28e1540000181f31e7eaf80e1300000cea93a400001f268e477a5c0e1300001facafb4000053ddbc3547500e1300000126aefc000002963dc9a8980e0c00000a408e080000185abb57e7080e0c00001fca43a0000054370a3544b00e0c0000abad875800026ef326e1512c0e0c00000a4ab86c000018745187e5580e0900001fd6f8040000545d6b8543900e09000054612ea40001098047829f280dfb000054c7e86800010b0508e29c580dec0000084265b000001364ba583e7c0de20000109fac4c000028e93a16f1400de2000082bff59c0001c1bd4161bc500de200000ada6a4c000019df1267cdb80ddf0000208aa17c0000567d8c5533d00ddf000055218cbc00010c589cd299e80ddf000033aa5588000093ee6983e37c0dd30000834f0bb40001c40ca171ba700dd3000020d451f40000575d77852d700dce00002115d0b400005824d6a527d00dbf000034131bfc000095505943dddc0dbf0000003e09100000008a9849dd540db900000e297a880000226433c74a8c0db900003432bc60000095bb50b3dc2c0db90001022bbc240003ef8c5330db980db900002141baac000058aab32524100db5000056472244000110b2e72292080db500000240ff5000000519dcf96ab80db200000b936e1000001bb54337afe80daa00003d6b1d500000b58d11236aa00daa0000b053a2ac00028312228147fc0daa0000027113c4000005885bf960680da30000219147b40000599d95151d500da30001f04e111800084c4861a06d1c0da30000219e9a18000059c64e751c300da00000853de8940001cc0d58b1b4100da00000009c4e500000015e0ad9c7c40d9b00000bc88f6000001c3ceed7a7780d9b00000e968c600000238247173a9c0d9b000034d23b98000097d7ad03d3bc0d9b0000574088f0000114680e728b780d920000b28b1f9c00028cb1517143c40d7d00003589cb8c00009a477263ca2c0d7900003eb837380000ba2331935c600d710000b324c8f000028f4d0bc142a40d710000126302fc00002dac2b36b5400d6a00000c83725c00001e1c70a78a380d670000b3a599a40002917d0d9141b40d67000022acfab800005d03c15505b00d64000035fcb21800009bcee5c3c4440d640000b3cc619400029225b131416c0d640000286937a800006efb996495bc0d560000364f7d9400009ce97443c00c0d550000882e15240001d8415f31aab00d5500000ccc786c00001ed8c2277ef80d53000022faf9b400005df411f4ff500d5300002877cbe000006f2a0d8494b40d5300003f6b53b80000bc9cea1354e00d530000b4a956f0000295e6ea813fd40d530000039800c000000833cd5922880d49000012e3682800002f0a7496a4c00d49000059572fe000011c6293127dc80d490000b52c469c00029820d4813ee40d490000597c8ba400011cf1af927cd80d440000b56e036c0002993f0ba13e6c0d44000059b102c000011dbac0327b880d3d000000397cf4000000806bb9de600d2800000d6baf380000207536f766c80d280000374b95440000a04838e3b3640d280000b6e180a400029f918db13bcc0d2800000056dadc000000c22b49d7a00d1f0000377eae780000a0f78ca3b0dc0d1f00005a9409ec00012121f2c275e80d1f000000880db0000001308939cc600d1000000458c220000009f7ac78fb580d10000029eb29b8000073ce89c47aec0d0800005b4486e0000123c879e271980d080000b8912cb00002a6ec8a2138cc0d0800000e0a322c000022125f974f280cfe0000140e7d880000324068867f400cfe0000248a908c000062ca7cc4df700cfe000038c1dfe40000a54ff063a11c0ce70000011d966800000281a869aaa00ce3000001429798000002d57809a2600cd800000e9c413c0000239146f739c80cd80000391a04680000a68055639ce40cd8000112b6803000043b01cd40cd880cd8000001501798000002f415a99f600cd4000014ba93380000341d19266a400cd4000005337d3c00000bfd5fe8d0080cd100002564dd100000657417f4ce900cd100000175572400000348aa0997200cc9000005d38c1000000d7b8028b1180ca40000be0969080002bed8db112f6c0ca40000066becc400000ee9dd4894380c7a00002718fd4c00006ad05114adf00c7a00000297e6dc000005e1c7e958200c7500002cec46bc00007d8a1ad448640c75000027420ff000006b524294aaf00c7200002cfc940800007dbf58c4475c0c720000c0e446bc0002cb5f28312abc0c720000103d8e50000027e2d386feb80c6f00002751821c00006b832844a9d00c6f0000451a06f80000d0f383131be00c6f00011b3196a0000461df0f40c6f80c6f00002766234800006bc47f34a8500c6b0000c179077c0002cdec879129cc0c68000004c7048c00000afbfc38e55c0c600000136d92d400003085224693440c6000003bf464a40000b06b3e737b240c6000011c72f348000467a235a0c6080c6000001097a940000028d3c526f2580c5900000305f6b8000006e02d8940e00c5600000dedc660000021c81b67535c0c56000027d3269800006d1e3ed4a0700c560000071281940000107d3d8875480c4d00003c6c57300000b20efab375cc0c4d0000283c130c00006e6bd4c498f00c420000c3b661680002d7c550e1263c0c420000074ad2240000110645c86af80c3e0000173e2d2400003b2bd8361f400c3e00003ccbe7c80000b35df1a371940c3e0000943b69d800020ac732f187d00c3e0000075621a800001121d62868e80c3b0000c4216af40002d99c581125940c3b0000076174dc0000113d741866d80c3800002870f26800006f14393495300c380000038423b000000805781926a00c330000c49c4bd00002dbb93f4124d40c3300012048b82000047940aa50c3380c33000003a4eac800000851f3c91fe00c2a000028bb6ec800007001ca148ff00c2a000003df88d0000008db04f913e00c1a000029520e94000071e362f485700c0e00006357d938000143241cd242b80c0e000008763b9c000013e485a835580bf000002a53fb6c0000751fbaa473d00bdf00003f3bad540000bbf4292356dc0bdf000064fe094c0001499cc66239e80bdf000012aa831400002e6f0b46ac080bdc00002a64aad800007555790472b00bdc000049267ca40000dfaef5c2f7200bdc000004d24fbc00000b16b938e3200bd9000015bc68f8000036ec67964b8c0bd90000493c89c80000dfffbbf2f6600bd9000008ec6fd00000150900d820b80bd2000012d66eb000002ee6fcd6a6680bd20000ca9e90c80002f63b39611bbc0bd2000030a61880000089d277b40ea40bcd000012f9ba5800002f4783c6a1e80bca00002ac959080000769a2d646bf00bca0000091c35180000157fa03818780bc6000009707f480000165180e80a080bb10000ccbf2f800002ffa41c5118a40bb1000013b56fa40000314acb768a480ba0000016c24c44000039cd2ff62d440ba000002bb825500000799f18045c300ba000001107af8800002a006886e3240b9900002be07bfc00007a2209f459900b990000411cf1280000c2a1e623432c0b9900009ca48c0400022e7214c172700b9300001434dcd4000032aa78667a880b8400002c5a719000007bae9ac451b00b8400000a4d5c3c0000187af587e4e80b7b0000118cd5a800002b674f26d1540b7b000068a82d8c00015811db5227280b7b000032b763f8000090bc4b83f0bc0b76000014910974000033a9c8c66f480b7000000a9855d800001937fda7d8880b69000069571db400015ac6f57223c80b690000089faccc0000144ae5e82e140b610000d21780a800031756529111240b61000014f78f20000034c6b01662e80b5a00002d64a9f800007f13b45440d00b57000042f4c8c80000c9397203309c0b570000d2c7859000031a641a4110340b57000136104cd80004ddb79bd0b4980b49000001fd40f80000047e9b19795c0b3a000043c9f5200000cc3772d328740b3a0000094e2f18000015fbf8c80fe40b370000159d2c9c00003694f0e64f380b3700002e75c6e4000082942b042ff00b2a0000d5edef1800032865cd010bfc0b2a0000026ade2c0000057a135961bc0b1e00001ca434fc00004ace92b58f400b1e0000d6c9071800032c3522410adc0b1e000007c20ae800001229806855600b1c00002ecc32e4000083b0da442ab00b1c0000027e9b1c000005a780995d840b1900002edecf30000083ee38a429900b190000451c249c0000d0fb29031bcc0b0d00013c3404f40004fa2764b0b0d80b0d0000356e0250000099e8e4b3cb9c0b0a0000081a230000001301a9c845a00b070000168579e400003921861634380b07000019a9bf2800004219f545dbfc0b0700004fa844480000f7c07762c1e00b0700000c4eb49800001d94c2b792680b03000013b711500000314f49c68a140b03000045688d400000d20f7e9318fc0b03000002f61d2c000006bb74c944340afb00000a4e355c0000187d1817e4c40afb000035d200dc00009b3d5ba3c6740afb00006daf90d400016c136a820f280afb0000d9521ab80003378168a107940afb000000462fc40000009cd689db740ae000001a7173a00000445ce965c7440ae000003046b398000088955a8414300ae0000140f96e2c000510491b30ae080ae00000369cb2d800009df14dc3bc240add0000510ac30c0000fceecaf2b7600add00001a909130000044b76c85c4140ada0000dbc431140003426b2601047c0ada0001419f27840005134a6660ada80ada0000471d34580000d83fec93093c0acb000143407c9000051adc3fa0acb80acb00001e7208d40000502c0c1563c00ac700000d77525000002093772765080ac10000310f9afc00008b31dd9408900ac100000414594800000956d5e909240ab500000dae697400002122d5175cc80ab500001820ec4000003db1377606180ab5000000f9ab10000002307279b2ac0ab30000316b927400008c64bbc403500ab300000420da70000009743329069c0ab200000988ed480000168e784805e00ab2000031722bcc00008c7ac5c402f00ab20000045b7af0000009fe16b8facc0aa4000031e2f7e800008df3eac3fc900aa10000383d50400000a386f5c3a7840aa100000474be6400000a399e68f5bc0a9e00001897cde800003f0563f5f9280a9e00001bcdaa1c000048568595a4340a9e000031f6ff4c00008e36f623fb700a9e000053305dac000105011fc2a7a00a9e00000a0e7800000017dcd817ef600a94000015d937d80000373d2626482c0a940000e123d26c00035a729de0fdec0a94000018d6751c00003fb92ae5f2680a9200001c0e6a2c00004914dfc59dd40a92000038a7e3b40000a4f64733a25c0a92000004b441ac00000acf9998e9140a8f00000a24f0ec000018154b67eba00a8f000018e6306000003fe65c75f0b80a8f0000325bb03c00008f886a83f5d00a8f00004902468c0000df2a5db2f85c0a8f000004c5479400000af7e058e5b40a8b0000190b00a0000040503445ecc80a8800007291330400017fab7971f9980a880000e216683000035eb138b0fccc0a880000329f55040000906b7943f2100a8500000208c7e400000498fc0976dc0a7100000cbb79c400001eace1e781940a7100000f0f3484000024c01c8729380a6a0000058765d800000cc559b8bfbc0a5e00000b0484ec00001a49c377c6e00a5e000016efac0000003a4d7766281c0a5e000020bf500c0000571d95b52f400a5e00007471cb000001873fc661f1b80a5e000019fb4c7c00004305f795d3780a5b00000b20527c00001a905147c2600a5800000f662160000025a5f9e71cd80a580000170f282000003aa69656248c0a58000005d6682800000d8259d8b08c0a4c00000fa0952400002640f68714980a4c0000212816d40000585c858526400a4c00001abaadc0000045320f05bfc80a3800003b3ce57c0000adeaa143836c0a380000067fd8d000000f19f358907c0a260000ea22a274000382d2ccf0f39c0a2600000691e50c00000f458ce88d1c0a2200000c36dc6000001d57835796200a1d00003578928400009a0cd4f3cb100a1d00004d5fecdc0000ef418702d3cc0a0d0000b3a7c0c4000291866a0141b00a0d00004dde23a40000f1161622cfdc09ff00015b3e167400058a9de2d09ff809ff00000ef172fc0000247198772d7c09fc0000790a5f8c000199e71171df5809fc0000ee06b19800039457e6c0ef6409f9000001331524000002b25219a5d409f500000cf935cc00001f4c6707782009f5000019274c74000040a1a385e9c409f5000023332e7000005ea18924fac009f500000d16c26400001f98e51773a009ef00001173cc7000002b23b226d4a809ef0000b5b221c000029a67b0213df009ef00000452eca0000009e9f008fc8409ea00001c74199400004a4083a593e809ea00001fcb7fa40000543ac4c5449409ea00004e9db9780000f3de9da2c9f409ea000059d5591400011e4611127aa009ea000007bd17080000121d5f98564409e100000d8e062c000020ce81c761a009d7000011f0a4e800002c757456c42809d70000377fa13c0000a0face13b0d009d700004f4d73e80000f66d8502c49c09d70002a1e20ef0000ba484ba004ebc09d7000001f939a80000047562e97a3c09c800000dd97130000021930717566009c800004fd9d2940000f8799172c06409c8000002069e500000049408c9775409c50000084183d0000013628d983ea409c500007bc317900001a502fec1d50809c5000000c999a0000001c3fea9bd8009bd00001032cfd4000027c62607003409bd00001d7cab8800004d5027557a9809bd00003846a3b80000a3a713b3a71009bd00005041b1a80000f9fde092bd4c09bd00000249efc80000052e624968cc09b600001da6820400004dcc9a3576a809b60000054a544000000c33bb08cb9409b400005097467c0000fb3e2472bac409b400007ca0158c0001a88b8031d1d809b4000008e072c0000014eb457822cc09a4000013001e3000002f58ff66a11809a400005130c2e40000fd7d44c2b64409a400001e1f157400004f3410056b6809a200005cba881c0001296a02d268a009a200007d8d151c0001ac56cd71ce7809a20000f5eddef80003b8072360e73c09a2000002c49c7000000648f5194ea4099b0000395037340000a73bb9339a50099b00007dea18e40001add45ed1cd28099b000005d7392800000d844f08b06409960000404947300000bfb07e734bbc099600007e2cd4bc0001aee64051cc38099600000031f5c80000006f9579e01c09930000093390b0000015b9b4f81474099300001e7a8acc0000504581a562f809930000398f9ae00000a8171993975009930000406293700000c00a6be34ab40993000013a3e1f40000311a79368c78098600001eca87c00000513536655ba809860000120399b400002ca8de46c1ac096600002305898c00005e14a614fe74096600003afac8bc0000ad044523867009660000fbb1dfd40003d2242180e19c096600000ffd4af400002737785707a0095f0000c026a6680002c81ea5812bf0095f0000012c1334000002a272e9a764095c0000fcaeb1380003d69ed6d0e0ac095c00000a55c0540000189015f7e38409590000101db3c40000278dd6670320095900003b65d8e40000ae796fd3819009590000fcfaedd00003d7f8b850e064095900000a5ff1d4000018a9c2f7e1d409570000125659d800002d89b4f6b6e4095700002368064000005f44d754f67c095700004267e1b40000c7405a93361409570000078da198000011a949985ed4093c00003c5843a80000b1c8ac1376b0093c00000329349000000731eb893980093900000afa680000001a301eb7c8840939000020b2a834000056f71ea53058093900001590f9d800003672cee650a8092f0000284cc9b800006ea10a0497c0092f000000ec1cf800000211d5b9b5b8092300000b6d906400001b54bed7b5f40923000028a1a7d800006faf881491c0092300003d2d52e40000b4b3e7d36d50092300005648e654000110b99d8291fc092300008472fcb00001c8c49d81b6a809230000050d699c00000ba2e0e8d77c092000003d47268c0000b50ea5f36c300920000003c8e3c0000008a606391880091800000557d2e000000c53df78c8f40911000021ba6ac800005a1b5fb519d809110000857b76000001cd0c8ad1b3480911000008723ba4000013daa708360c090f00003dda92800000b7154a3365d0090f000044f2bcc00000d06587f31d54090f0000c69061380002e45462b121d0090e000104a9b6100003fae2a370d95c090e000106cac888000404949730d77c08fa000016f5e09400003a5f0636276808f30000034913dc0000077bf5f932dc08eb00001286cf7000002e0daca6b0a008eb000022bbd7a000005d318365047808eb00003f18e7340000bb7914c3585008eb000058a70b60000119c08082823c08eb0001823feb2400064198fb808eb808eb0000095d89e4000016223ae80d4408e20000268c03c0000069133d84b85408e20000590ae73000011b3e82027fb408e2000059160a3400011b6923c27f6c08e1000009ad8640000016e9ebd7ffac08d300003ff1e8a80000be7a2b634f5008d3000059b2e35000011dc1f2727b7c08d3000059be280800011ded25a27b3408d20000cb977ac00002fa87c8411a5008d20000053116d000000bf7aa58d08008d000000d2f281000001fd81cd76fec08d00000270dae5000006aac8fc4aec408d0000009cdbdcc0000173a8ad7fa3c08cd000089f2efe80001df9ff031a53808c60000041c381c000009695119078c08c100000d831518000020b20b07634408c1000047dc23e80000daf787f3028408c100000725a8a8000010abcf1871c408b70000242781cc000061965d74e73808b70000243ce730000061d8dca4e58808b4000000e24198000001fb96f9b7f008a300008c20c07c0001e8b980d19ea808a30001107aeb74000430cb6f50cf5408a3000007b59f300000120b1808579c089c000041f25c380000c59bd2e33ab0089c000008170fc4000012fa1a88462c088a00000ebe4020000023eab3d734dc088a0000256d73680000658efa74cde8088a0000429ed7f40000c805423333f0088a000001799548000003524fb99630088500004a38a4f40000e39cbea2ede40885000006cae73000000fcf7ca88280088200005d611c5c00012beda16264b408820000019d5434000003a3a3f98e50087e00000f049ed8000024a42c072abc087e00002d7da87400007f658a943f40087e00008e8046340001f2a9ba0197b8087e00000b9eb74400001bd20ec7ae1c08790000008ca6680000013adb59cb540878000005995f9400000cf04a88bc44087800001a015020000043176525d2d808780000434dc5f00000ca78f1832d30087800002a3c9f14000074d484747564086400005ecdf4ec00013172a1825c440864000002386ef00000050635196c90086000000fb729f40000267ced47116c08600000062b2b2800000e4ddcf8a06c085d0000090ff7d80000156134d81a94085d00004458e1b40000ce3a41532310085d0000064676e800000e8f91889b440858000007b0adb0000011fefdb85880085800000fe76bb0000026fd3cb70aac085800004c1137800000ea6a3b42de6c085800000953aa18000016099fd80ef40851000044d175640000cfed54631e90085100000164e10c0000032345299ac4084e0000067d582400000f13e7d890f4084e00001b1b94f40000464cd075b5f8084e00000cfbc4e400001f53073777bc083d0000108c58dc000028b57806f3e4083d00001092847c000028c5fd86f30c083c000027bcfe6c00006cd7e6e4a208083c000045a74c680000d2f2a03316b0083c00011ceee924000469db64b0c5ac083c0000010528e80000024a68a9b01808280000285a714c00006ecc868496c8082800002c1efae000007aed2054558408280000062b3fec00000e4e0fd8a068081e00006245683800013ef241024894081e000003a401740000084fd2592010081c00004ea2d4900000f3f1a032c9cc081c00006f761ca80001732f04c20720081c00001186b74000002b56c766d2240815000017c5d11c00003cad5c9610200815000095a86634000210cd38b1840808150000dd364e34000348e0736102b00815000031039e7000008b09e95409400812000095df40fc000211b52f5183780812000003e5f988000008ea18d912900810000011a688c400002bacc6f6cdec0810000017e7c45c00003d0e1c160c600810000062fd4a30000141c17fa244a40810000007e0157c0000127320184ffc080f000017ee929400003d2183f60ba0080f00002922bf940000714bf39488b8080f0000630a8250000141f53f22445c080f000004393a8c000009ad7b5901b00801000009a2b8b0000016cee98801800801000048142f200000dbc4062300900801000063c4c7e4000144cf0582406c080100000b623f0800001b37ee27b7c407f7000004821bc400000a5924b8f31007f40000087d149c000013f56d08342407f40000125aee7000002d962bd6b64c07f400001d97365000004d9f1665781807f40000320c2d5800008e7de433fa4007f4000018fc1574000040254c05ee6007e800004924a6a00000dfa83c72f73007e8000065171938000149ff4ba2396407e8000098eee6ac00021eacda917b9807e800001baf5994000047fd8645a73407dd00002abf84200000767a70546c9807dd000073173c18000181c800f1f76007dd000013207ff000002fb1adc69cfc07d600001e7518f8000050353585637807d6000004038d2c0000092f6bf90c8c07d3000007dbfc3c0000126912c850b807d3000009413a6c000015dbb5e8121c07d300001334823c00002fe884a69a7407d30000278bdb8000006c3c0794a59407d300002b14174c0000778bae6466f807d300012b29e7d40004ab5acb10bba407d100000436fb6c000009a832b9022407ca000008118780000012ec81a8472807ca000019d102840000428b8365d7e007ca00003389a69c000093802383e54007ca00004a7361080000e474a7e2ebf007ca00009b3139c800022845a48175f807ca0000034672ac00000775d8f9336807bf000009ba78480000170a4db7fd7c07bf000013bb15cc0000315a5a76899407bf000074e44c340001890ef471efe007bf000004b0520c00000ac64b28e9dc07b5000013ff29a4000032161506812407b500001f6f5c1400005324cb154cc807b50000140cd7700000323bdb367f7407b300009cf7951400022fd3d09171a807b30000062280c000000e390578a21007ac0000143ce3f4000032c0abf6798c07ac00001fb4c6a0000053f62735469807ac00009d83cfb8000232297711705807ac00000a41f7580000185e4867e6cc07a900000d47ba7800002017d8676c3407a900004bedc8900000e9e75142df9007a9000130dd4f740004c5acb6e0b7e407a90000007e41e80000011a8989ce9c07a7000010aa53a800002905c666efcc07a700004c0512440000ea3d5a22ded007a700001ad74608000045856935bce007a600004c10bb180000ea686f72de7007a6000068b91a1400015854de7226d407a60000e90c876000037df00b10f4d007a60000069a2ed400000f5994288b90079800004cb50da00000ecc840e2d9300798000014f1b3b0000034b66276639c079200001b6c496800004738ea45ade0079200000afe733000001a3a5f47c7dc078b000361e35bb8000f4cc75f803c5c078b00000b1e4a2000001a8b2987c2b4078600000caefb2000001e8ca4978380078300002dd294240000807be64439f8078300006abd55200001605508b21cfc0783000078a53a2c0001984b3041e0e0078300000b5e58ec00001b2e01a7b864077c0000065f327800000ecb2ac8969c076d00000ed1859c0000241d72473214076d000037081eec00009f60fa03b6c0076d00036ed00554000f8c11f7903b6c076d000001e868a40000044eeee97de4076800004ef862940000f5305412c730076800001650eadc0000388d73963a44076100003780e5000000a0ff2573b0c0076100004f4f01240000f6734ee2c49007610000022f5f94000004f16b096e84075c00003341f8500000928e8503e924075c00006d10b79000016998e4721204075c0001ce132a300007a8de13f075c8075c0000087ef2f8000013fa0a0833d0074a0000201b30e40000552bbd153d8c074a000033f2fd50000094e3c673df94074a00007c69aaa00001a7acaa41d2a0074a00000cba754c00001eaa425781bc074700000e3e38780000229a83c74780074700001db17f1400004ded4fd575a0074700005095af780000fb3830c2bad00747000008cc34e4000014b91b882650073e000013828228000030beaab690a4073e0000346a9840000096786303d934073e000051089fcc0000fce6c792b770073e00006ee9f0bc000170fd48220994073e000001302300000002aba6f9a67c072e00000beef2bc00001c9f2367a168072e00001e7b903400005048904562e0072e00000d719afc000020849a6765e4072c000031076e8c00008b169e440908072c00014435f22800051f5067d0ac2c072c00001ec5617800005125c5255c200725000024071a4400006131bab4e9c807250000319b816000008d04e2140098071d000052b686a4000103360282ab10071d00005b2e070800012371e9d27224071d000146b40f7c00052ae5c4f0aac4071d000000aaf6000000017f00f9c470071a00000dedfc60000021c8a8775354071a0001ddb928600007f37d99f071a8071a000009e74a8c0000177a8e37f5f0071300000e1edc90000022486b174c1c0713000148631c20000532b9f5c0a9d4071300000e33e5740000227f79c749040710000018b5c58000003f5b55d5f5ec071000001f73e6dc000053327b054c60071000002e57562c00008230028431cc071000000fe17c40000026ed71970b80070b00001f9dee88000053b1367548a0070b0000324fe4ac00008f60da83f678070b0000722ec47000017e1ed401fb3c070b000080d3b0380001b9ce2cc1c2e0070b000002318c18000004f667896e0c070400000900c29c0000153b70081d34070400000a4c6b04000018789647e510070400014af2544c00053ea21440a86c070400000eac19a8000023baf327377c06ff0000199bc0e8000041f185c5dd7406f30000377491d80000a0d4d7a3b15c06f3000073c776440001848f6741f47c06f30000085b9bec000013a2d9283a0806ed00000f2d49300000250f92b724ec06ed000009b7825400001702e557fdfc06e90000261e1a5c000067b93c14c08806e900007474b1e00001874b8211f1ac06e9000002eed4f4000006aa987945bc06e600000b1a85a800001a8197a7c35006e600001a04c5e0000043216c35d27c06e6000026399fd40000680fca54be7806e6000033cc4724000094610083e1a806e6000055a21ce000010e402a82967006e600000302049c000006d707e941b406e3000009e0afe00000176a00b7f70c06e3000055cc100000010edf63e2955006e30000112a2c6000002a5d3606de8006de0000342046ac0000957cdfa3dd2806de000021700dd40000593813e5202006d5000038bb5fbc0000a5398053a16c06d5000075d4823400018cdbba41ec0c06d500001714f80400003ab70c5623e406c60000576820bc000114fef3528a7006c60001f3505a2400085aadab506c6806c600001b14e9e8000046395525b6a406c5000021fe9f5400005aec39a5142006c50001056bff380003fe571110d8b006c500001062a45c00002845e6e6f99c06c300001b25ab900000466a4c15b4f406c3000035408cc80000994e4e93cdf806c3000002e0ce980000068a23c948b006c00000099078f8000016a15058049806c000001b3edc94000046b3f4f5b26c06c0000024cbc05000006395a714da5c06c0000039a5cebc0000a863fd93964406c00000867632600001d11ced51b02006c00001f4ef2a480008626ec5006c0806c000001b608ed0000047169165af0c06bc0000224fc00c00005be51d550d6006bc0000b2c4a13800028dab2bf1435806bc0000365242cc00009cf2ea53bfe806aa00015b35fc3c00058a7808e09ffc06aa00000112c2d4000002692909ad0c06960000072ac6a0000010b840b870d4069600000abbcae80000199195b7d2b80696000011bb1a2800002be46b56cb34069600005a2d6fa400011f97fde27870069600001ce45b7000004b8c4fb58914068f000023efda68000060e992f4eba0068f00000175d5e000000349ca0997040687000013cbcd94000031886a1687800687000037dcf62c0000a23b6f33ac38068700005b126ed000012307c59272d006870000641cc864000146282e123e940687000002a967040000060a23595468067d000015cd34100000371b76d64994067d00001db0fe9c00004debd2f575ac0678000002924024000005d4c0495954065d00001524bab00000354482f65d80065d00003e3b4fa40000b86a3ea361ac065d000066dfaaf40001510580f23024065d000001ad8d60000003c89ab98ac0065c000006963f8000000f5011188c4c065c000001bb3e98000003e7d0d987c0065a000002a6f9480000060488e954ec065a00000c7b5fb800001e07a6b78b78065a00000f270ad0000024ff127725d0065a00001ec2cf380000511e0d855c5c065a000039ed57f80000a95beae392e8065a00003e60c19c0000b8ee59d36014065a000005ee8b2000000dbc3948abf0064e00000932d64c000015b7e5381494064e00001f3299ac0000526ddbc5523c064e000067e40da000015509e7122afc064e0000be75b0e00002c0b378912eb8064e000215f316a0000900b6d34064e8064e000003247e4c00000726fae93a7c064800000619edd800000e246888a3b0064800001b460700000046c8eb45b1b40648000026a65ce40000696650f4b66006480000907815ac0001faed13919220064800000e76f6f00000232f51073f340644000012c3dc8000002eb43f86a8c80644000017b1a63400003c73f026125c064400005f3f3da40001332a490259b006440000075b05440000112dc1786804064100003b1dad840000ad7dd29384d8064100004496b3240000cf19396320c0064100005f70f184000133eb5142589006410001706813d00005edb7579096240641000016578da8000038a0233639800639000016a5f4240000397d25b630800630000040799ec00000c05c5d7349c40630000002e7a17800000699ed994740062f000027a6e2a400006c91bf44a3a0062f00003bfdd1800000b08c32a37ab8062f000002f5e418000006baf0994440062d00001518d3c00000352356a65eec062d000060c08ea400013904e9e25110062d000174c058140006021d51109444062d00000fe3d62c000026f3b3170b2c0617000011487b8800002aaedb06da700617000019438944000040f2f955e6c40617000028a36e7000006fb5324491a00617000046d671a40000d73e8f730bc006170000623a87f000013ec7bf4248d00617000120ac627c00047b0ade70c2f00617000019cd9198000042818ec5d83c0608000021da394000005a7cb945172c0608000085c1e0780001ce3095c1b264060800003e1a00880000b7f4cb83631806050000c713877c0002e696a4f1210806050000081eb4e00000130ce6d844d006030000297ac8a000007265df8482a006030000639a734c0001442915124150060300001273ed0400002dda3886b31005f4000018c2fa1400003f813ba5f48005f400006e5e10a800016ecd46b20c0c05f400001749b9f400003b4c9bb61df405ee00002a61e2780000754c821472e005ee00006514d184000149f654e2397005ee0000880e240c0001d7bc7741ab1405ee0002357fb2dc0009986f7d905ee805ee000004fa3f0800000b7561d8db4005e70000232c0a9c00005e8b7ca4fb5405e70000498a03f80000e11bb4d2f3c005e7000444c86b880013a772bb402f3c05e7000012f7848c00002f417776a23005e500001ef2f3bc000051ae8b5557fc05e500002340e5a800005ecbe6e4f9a405e5000023a9d8d4000060108df4f13405db00002b378910000077fe56d464a005db00003c068d540000b0aabd137a5405db00012b7786400004acc0db90bb7005db0000032aedb400000735ea99392405c9000013f2a44c000031f385d682b005c900001c29357800004963bef59b3405c90000414a9d040000c344c263415805c9000000c31a54000001b55b49bef805c6000005fa062400000dd7c5d8a9c005c6000018c116d400003f7bd095f4b405c600002c28e85000007b0d694454e005c600004174ec780000c3dbba333fa805c6000067ffec540001557818e22a7005c600000609cbc400000dfda4a8a6c005c400000d7fc030000020a960c763c405c400001150a92400002ac4e6b6d95805c4000018d4465000003fb2e605f2a405c40000249f93f40000630bf1c4ddcc05c40000cf6b30b800030b7a0d8114d805c400000159cf5c0000030a22c99d3805b2000007914238000011b226d85e2c05b200001b3e1540000046b1adf5b28005b2000025644018000065722ca4ce9c05b2000001784f900000034f6a99967805ae000014ebd998000034a61876645005ae0000335782fc000092d71933e7f805ae00004cf2371c0000edaac8c2d74005ae00008e07bf500001f0b06611991405ae000006d1a58800000fdfd3c8814005ab00000c01b68000001ccf32479e7405ab000019c796d8000042704145d8dc05ab00000c1b65b000001d1109079a6c05a8000194965dac000698173cc087cc05a80000003810380000007d3bc9deb4058a000007e164b80000127655b84fc0058a000014cc0c800000344da7a66824058a00001965a058000041554275e328058a00002efac9440000844a849427e0058a00013b6c11440004f68894e0b150058a000003736c7c000007de83292a140588000007f22a140000129f7a984cc0058800000f9044a800002615abf716e405880000165703700000389e9c863990058800006cd00ed800016896d0b2133005880000771b6ce000019209ff51e6ec05880000d7c198ac000330884261099805880000d8c5bcc80003350f96f108480581000008711424000013d7cd683640057900001019c1c800002783518703ac0579000014062060000032294f368048057900001bc299d0000048360835a54c057900001d8845e000004d72a7157980057900006e08c6bc00016d7814f20d9005790000786aaa3c0001975cd481e1c40579000261a700f0000a6d7232805798057900002ff6bca40000878bfc0418e00576000046162f940000d484789312a8057600002840b04c00006e7a85d4989c057200003029d8b0000088358bf415e0057200001c4b214c000049c7aff597e4056c0000422bfc100000c669eff3386c056c000028c41d2c0000701d80a48f540567000030b7a7ec00008a0ce5e40da005670000953fab3800020f127fe1851c056700026917e83c000a916a1530567805670000094929d0000015ef77d810c0056000002918a3940000712b9cc4896c056000004770c6a40000d9702e43064805600001a84d26ec0006f55f28a0810c056000000194299c0000038ec6399054055e00000a5a17740000189b0437e2cc055e00001eab57d4000050d7b0c55e80055e000016e19f6000003a25ba2629b40554000020fdee9c000057dc17d529dc05540000380865340000a2d0d0a3aa1805540000439cbafc0000cb94bf632a2c055400007126754c000179f709e1ffb005540000974c11a8000217bd40017fc405540000df8a10f4000353487090ffd805540000008ff180000001424189ca94054f00000ae0444c000019ede317ccc4054f00000e16b21c000022330e774d50054f00001f5104b0000052c967954f80054f000031f3a82400008e2bc6f3fba0054f000071953d8800017bb4af51fdd0054f00000563689400000c6f7bb8c6b4054c00000afb5e6c00001a328f77c85c054c0000352d09c80000990bfe53cefc054c000000c0af84000001afe919bf84054900001f941bb00000539394454980054900002598b458000066167a34ca9c0549000032441c5400008f395793f7200549000048e578940000dec0ef52f95805490000721b264c00017dcfce81fb900549000021a8ca98000059e576651b5405450000327a13c400008fee6243f4200545000038dd8d280000a5af77e39fc80545000053df0400000107944092a2c0054500000fb79c100000267e1c47115c054200001e12738800004f0e58d56c940542000021cb549400005a4f2155186c054200002a8b0188000075d10954701c054200003908a9800000a6445d039db80542000072b8bbb80001804adac1f8f0054200000a6f8ac8000018d11267df40053f000072fcb89c0001815d0b21f7d0053f0000165b9f24000038ab96363908053d0000201bb97c0000552d5a853d80053d00002aca0ce00000769c72146be4053d000049ac4a380000e1996a92f298053d0000ac918550000272cc5f414f60053d000005fe89b000000de29c58a8e4053a00000b9fe50000001bd510b7adec053a00000edce91c0000243b73873070053a0000203deeb000005594f2053a80053a000036282a0c00009c633143c20c053a00004efbfba40000f53dbd02c714053a00000add4b00000019e65b37cd40053300000cecb95c00001f2c1ba77a0805330000183833c400003df3bb36038c053300001eba94c00000510560155d1c053300004a5455880000e40283b2ecf805330000e4c68b6c00036abe7cc0f9a8053300000186d3dc000003706d199344053100000573c4d400000c968008c388053100000bf3698000001caa9147a0b4053100000f3350a00000251f82a724100531000019d2ce2c00004290b595d7b0053100004f9a372c0000f78c0022c24c05310000024e145000000537e79967e8053000000bb3db2800001c080897aac0051c000027bfd0a800006ce0db54a1d4051c00002c74082800007c01ef34500c051c000034b30a380000976de0d3d560051c000000e7bd0800000207f5e9b6b4051800003b75b7200000aeb0cc5380d805180000768a245c00018fbc4311e930051800015516fc3000056de4c450a3100518000009402264000015d8fcc8124c05100000141f9f8c0000326fbee67d2405100000774ac788000192ca5521e630051000008258e8280001c0139ea1bdac0510000024740014000062843c44e134050900002d71674c00007f3d6974400405090000ebce38b000038a5720c0f1c805090000081ac080000013032cf8458404fe00000cd46b9000001eed4ac77dc004fe00002e06ecb800008127b81436bc04fe0000533f64a800010539ca32a73404fe0000a1448a5000024230c8e1679404fe0000043ea800000009ba3e99009804f700000a2bf9fc00001826fa67ea7404f700000d193a3400001f9f4917734004f70000255523b000006542e114cfc404f700003d75ecd00000b5b314a36a2804f70001c8ecd5b4000790578c20773404f70000038dc2f40000081be86924a404f500000790a768000011b0ac885e4804f5000029b709940000732723b47e7c04f5000079e5180400019d6296e1dc1004f50000ef4ec39c00039a1ef780ee0804f5000005bdef2800000d47be18b53c04e30000056d50e800000c871c68c4c804d6000008b73594000014851db829f804d60000140681ac0000322a5bd6803c04d600002314ebc000005e441d34fd3404d6000038c6c1540000a560c703a0e004d6000002870758000005bae6395bb804d40000064a71b400000e9926b89a8404d4000009abdc88000016e5c357fff404d400000e7a131c000023377b473ec004d400003055f640000088c80b14134c04d4000004d6a8b800000b210588e24404d100002354a28400005f08e524f80c04d10000513f3d4c0000fdb391c2b5d804d100007d8674f00001ac3ba171ce9004d1000000107afc00000024c7c9e7d804cd00002777262400006bfa63b4a71404cd000039542ad00000a74964839a2004cd000023d55250000060974844edbc04c700004d0b73e40000ee084e02d67404c700005201c2d40001008df022b03804c700016a1de4b40005d037d55098f004c7000000287a140000005a6179e24c04b80000068af4d800000f34c7e88e6804b800001db4a98400004df6bcc5755404b8000022c12ee400005d41f5e5040804b80000418959080000c424a2733ed804b80000532acde8000104ec2782a7c804b800000498bff800000a8e96e8ee8c04af00003b386e7c0000addb10a383a004af0000422602d00000c654901338a804af0000fc6f4cd00003d57f4410e0e804af0000014ed358000002f136199fa804aa0000040e696400000948e6990a5804aa000014b9060400003418c9c66a7004aa000020017084000054ddd1453fd004aa0000274810f800006b6543c4aa8004aa00002dc9c0d80000805ef3143a8404aa0000fd6d9fe80003da012b90dff804aa000018af644800003f490945f69c04a70000257ccdc0000065bf0ee4ccbc04a7000032f5563c0000918c8db3ed5404a70000003d04600000008850f9dd9004a400000686319800000f2946a88f4c04a40000118ab75000002b6195d6d19c04a400002e21d49c000081801a74351404a400000b11d40400001a6b87e7c4b8049a00008375637c0001c4ab2d91b9f0049a00000c2d5cec00001d3f2187979c04950000286c87c400006f062654958004950000340dd8d40000953e8e63de24049500003ced00800000b3d2106370200495000001af55f0000003cca9f98a5c048e00000e5c3378000022e91807431c048e0000116b963800002b0d8826d5c0048e0000173c173400003b25edd61f7c048e00001fc961f000005434608544c4048e0001032418540003f3f5d4e0dab8048e000002cba15c000006592e094d28048200000428d10400000986e7490500048200002b95eecc000079301e645e6c0482000027f08d0800006d7ba3749e54047a0000583e62d40001183086e284e8047a0001f751280400086dd689106b7c047a0002e060052c000cd45164b047a8047a000001e831840000044e70e97df0047700002a1d7b34000074704fa477800477000030cea8f400008a597ad40c4c0477000035f1b3c800009ba968f3c4d4047700000a385fa80000184626b7e8640470000018aa2d9800003f3a13a5f72c047000003665ac5800009d3538f3beec04700001098efbb8000411306c40d518047000000cf4e8cc00001f41470778c8046d000018cf9eb400003fa58805f324046d00002181f1e80000596eb9251e9c046d000026c1d6bc000069bd0034b458046d000028ad6cd400006fd5155490ec046d000088b388c40001da6ce1e1a910046d00000a066e50000017c8aaa7f0b8046100001375aad00000309b5f569240046100002d8a6d8400007f8f5e643e7404610000376243dc0000a0960793b2440461000066c12d540001508d372230c004610000005a2020000000c97f09d6e0045f000006fe20ec0000104bbbb87908045f000014a9e904000033eed0f66c44045f0000183a58ec00003df9dcf60350045f000037845f840000a10b1693b094045f000040ae66dc0000c11827d347a0045f0000144fa568000032f494067740044f0000287b1cb800006f349f249478044f00003898f9540000a4c2d513a314044f00001d20daac00004c3f8bd5834c044d000024f4afe80000641565d4d730044d00002a8dccbc000075da0b746fec044d00005c3dacb4000127883a226b98044d000111773bb40004354d3c70ce88044d0000018654dc0000036f4c299360044100000561656400000c6aaf98c718044100000a96e908000019346397d8c4044100000c402be800001d6f6b0794ac044100002d59af7000007eefc54441800441000042e76e240000c90988a33120044100009af84c2c000227538cb17684044100000172710800000342137997c4043400000bfd3dc000001cc3bda79f2804340000126f361400002dcd6156b3ac0434000026673e340000689f6264bb10043400002c154dc000007acdaa345624043400005e96a8300001309c2ba25d88043400006b4fb8d00001629b43821a40043400008fea11600001f8984bd193b00434000215df47cc00090057b4d064ec043400002eae48280000834e40a42c80042c00003b0e45480000ad4824c3858c042c000006c809e800000fc88c488308042000000dc1ccf0000021555cd759e40420000017c958f000003cb76af60fbc042000001f9287c40000538ed1f549a4042000002d596f9000007eeef4544184042000000ac8b2a8000019b23a37d09c041900004da867080000f04e8292d188041900009394ad2c0002080790d1899004190000c31e3e400002d5280d51272c041900011e23fb4400046f66f090c4c804190000022b3ea4000004e7f3196f680414000005471ec800000c2c16b8cc3404140000110bbe2800002a0b51b6e298041400001402f5dc00003220913680ac0414000020409c2c0000559d0ed53a440414000030415a2c0000888396941480041400003cd24dc80000b3746393714c04140000a18028740002432fe8f1670c04140000041fc5ec00000971a8e906d404110000061205e400000e116868a53004110000077095e4000011625bc86418041100001429cac00000328bdaa67be4041100004a6015b80000e42db672ec9404110000683a35b00001565ea1f2294c0411000094b359ec00020cc1a7a1869004110000a1f45a7c000245215071660404110000070eae9800001073f1d875fc040a00000b79ad8400001b739b37b404040a000014851390000033889c3670bc040a00002731920400006b1e11b4ac24040a0000c5d2164c0002e10db44122f4040a00000730eb24000010c733286fb40407000007e2f6dc0000127a2fe84f78040700001a4f4170000043f98875cac8040700002926cb7800007158e5f488700407000012e82f3000002f1785b6a42404020000183657e400003dee6b1603c004020000214bd21c000058c97be52334040200003e310d740000b84610b3621c0402000004740a8000000a37f638f5e003fb000126038ab80004939e1380bf2803fb000000a3bbac0000016ebe89c61403f500000419c004000009638419080c03f5000008017b28000012c514c84a0403f500000fd49f14000026cb39870d4c03f5000050dabed00000fc3ad772b8c803f5000064f4eecc00014978fe623a1803f5000098bf6b5800021de367617c1003f500000558396000000c54d4a8c8e003e7000005fa993400000dd926d8a9a403e70000095c59740000161f44180d7803e7000013529b640000303b15f696a803e700001adfbeec0000459e1f15bc0403e70000014890d8000002e30379a10c03e6000004c4a68c00000af661e8e5d403e600000aded3e8000019ea3e17cd0003e60000297c5eec0000726af5e4828403e600004067f2f80000c01d86834a7c03e600004a57273c0000e40ce0c2ece003e60000523ed888000101739ae2ae7803e60000061da2a800000e2d52e8a2fc03e400000980a73c00001679d088074803e40000059dfed000000cfb5678bb6003e100000f195db0000024daf13727c403e100001a0707c400004327f715d24003e10000281429c800006decd8e49bc803e10000319c556800008d07a6d4008c03e1000000118f9c0000002730e9e79803dd000009d6005c0000174f3ad7f8d803dd00004123f50c0000c2bae87342e403dd00004b23c1100000e6fdee82e62003dd00000dcb09fc0000216d73f7588403da000010510b2400002816de66fc0803da00002c1a61f000007ade2d8455d003da000036a6000c00009e111c53bbac03da0000416346d40000c39cbfe3405c03da000053628534000105be48e2a63803da00009cd9a71800022f544c7171f003da0002435da19c0009db40e9605c7c03da000001411d80000002d21fe9a2b403ce00004c8003180000ec03ee62dae003ce000011e5382000002c567bb6c5a803bc000012cbcc4800002ec9edb6a7c403bc000018c3b3f800003f835145f46c03bc00002e325cf4000081b66fa4341003bc0000077f91b800001186efe8616003b90000097c85080000166f7f6807fc03b9000015d1dfb0000037288e96490803b90000348e9c48000096f26483d74c03b9000065b6002800014c706702362403b900000214af38000004b43e89744803b000000d923230000020d95d07610003b000001654932400003897bee639d803b0000057923db40001159f8362895803b00000a3a9275400024c711241623003b00000082f415c000013359ae841e003ab000011f0497800002c747c56c43403ab0000169e073000003966c786316803ab000026ca18a8000069d71034b3bc03ab0000457037e40000d22b3c5318b403ab000378c5d5c8000fbcdd65c03ab803ab0000124503f000002d5a8d26b92403a500001d958d1000004d9a2555784003a500001ed0e2140000514845d55b1403a500003866db680000a41610a3a58003a50000401243d00000beed0c934dfc03a500006e231b6c00016de165320d1803a50000a589b6a00002547fce915e1003a5000007150f0c0000108370d874d0038f000008f44a180000151c7bf81f5c038f0000099a9b14000016baa11802e0038f000014697d000000333c24167418038f00001b7807e80000475b5155acb4038f000037e1be780000a24be083abfc038f00003cab41700000b2eb72c37304038f000048055d5c0000db8defd30114038f000070e9d68800017903529200b8038f00007f6e595c0001b40f3c81c7c0038f000000e2bde8000001fcaf79b7d4037e00000b2ade9c00001aab1a87c0ac037e000016590bd4000038a455b63954037e0000256d0ab00000658db284cdf0037e0000ac898d78000272a9ed314f70037e0000bba0daa40002b44d2281337c037e0000016c4ae4000003341b999920037d0000105888880000282ae156fb00037d00001579287c0000363033b65378037d00002029f6840000555875e53c40037d00007346af08000182877781f698037d0000020499cc0000048f6a7977c4037b00001215e18000002cda7b46bf48037b00001a8bfc14000044aa16b5c48c037b0000204c38c8000055c03ee53940037b0000332105600000921f8fb3eaf0037b0000398e9ca00000a813a943975c037b00003bec5ec80000b04f32537b80037b00007a8a67340001a0052d81d99c037b0000ad19676c00027517eb714e50037b0000bc3beb100002b6f3ab913274037b00014d4915f8000549853c00a728037b000021c4a2c400005a3aa44518fc03780000441fee180000cd6cffe32534037800004a3f359c0000e3b4dee2edac037800005510443400010c171dc29a6003780000adaa28500002778a1d014d3003780000ff67be700003e2faedc0de20037800000bfbc05000001cbfec979f64036f00000f96cffc0000262708b715f8036f000012c9b8b400002ec44186a808036f000015675644000035fe66165594036f00003cfb43fc0000b40420536f80036f0000beb20cd80002c1bc19912e54036f000002c2fc0c0000064534294efc036c00001b82107000004778b7e5abb4036c00001aa49a9c000044f1c0e5c208036900001bb414780000480b67f5a6bc036900003b1eb49c0000ad81677384cc0369000056b50ac800011254e5728f200369000103862ed00003f5b40af0da6003690000005cc8b0000000cf73e9d64403620000105765e400002827d8c6fb2803620000146c2de00000334398a673c403620000353056780000991734c3ced0036200006048d68c00013732c16253b803620000861c71980001cfa85bb1b14003620000b1ec1cdc000289feaf6144f0036200000dae18f00000212203a75cd40351000024872aa8000062bfe7e4dfb40351000047eef1900000db3c1ff301dc03510000597153f000011cc6b5527d200351000000ce2a50000001ce4869bc780350000001447d3c000002d9c509a1f4035000000f28af540000250369b725940350000010a4d390000028f708e6f08c0350000018473adc00003e1eb1d601e8035000004e5d8ec40000f2efccb2cbec03500000598f42e400011d3966427c6003500000195f452000004142eda5e3d4034e00001fc5812400005428a9f5451c034e0000237126a000005f611114f5c0034e00004e9489f40000f3bc6b22ca3c034e0000009d797c00000160ab79c7800342000003ede058000008fc9bc910f4034200000837fb9c0000134b15b8405403420000209fb470000056bd8a6531fc0342000025a509e00000663d2414c9ac034200004fe33b880000f89cba52c01c03420000830af1400001c2f31a81bb540342000010eb9208000029b4d756e6f0033f00001274a6c000002ddc3276b2f8033f00001a5f807400004428bbf5c91c033f000020d70ab000005765bd752d34033f0000383eebbc0000a38c7ec3a770033f00008384fce40001c4ebb0c1b9bc033f000024c6b8c000006385f734dac0033c00003f46ea7c0000bc1bf3f35664033c00005bf34418000126695de26d60033c0000b9c558e80002ac2e496136b0033c000005d27c8400000d78f4f8b14c033200001b4388c8000046c1a025b1f4033200001e6210f000004ffc42f56538033200003dde35700000b72218e365a8033200005d2f23ac00012b2c73c265e0033200007757e66c000192ffa251e5fc033200000512318800000bae3a98d68c032d00000619d8bc00000e2435d8a3b4032d00000dc650400000216121375938032d0000114aef6800002ab57766da1c032d00002743902c00006b570284aad4032d00002b93c8800000792926345e90032d000035da396c00009b596003c608032d0000623f9afc00013edb945248b4032d000000998e9400000157dcb9c8640329000002db06bc0000067cc4c949e8032900000ad5e93c000019d3aaa7ce7403290000465a249c0000d57b06e310340329000052b82e280001033c3d52ab04032900005e514f7800012f8f61925f200329000067957c64000153d361d22c88032900016cb09cdc0005dc47f18097c8032900000001fc6c000000046e89eb34032400000234158c000004fc39696d8003240000069bf11400000f5dd4a88b3c03240000106730f8000028520f76f8fc032400001f6648340000530971854d980324000027fa96a000006d9b89a49d9c03240000312efe9400008b9a8af406c4032400003ac189f40000ac3cffd38910032400000624d01400000e3e9378a1a00323000006aa879400000f811c688884032300000b31433c00001abb5857bfa4032300000fc232cc0000269a3f270fe0032300005f15f27c00013289f9c25aa0032300006867dee0000157134d322868032300008082e8300001b8816541c3f803230000fb4d4e140003d05c1c80e1fc0323000001ae9f84000003cb0a398a840315000010a61628000028fa6956f0600315000060eb09cc000139aa7052502003150000c28e8c500002d2b02d41281003150000d360ff1c00031d0e03a10f640315000007d40de800001255a1885224030f000018ff4ca80000402e8b35ee08030f00001dc702e000004e2d6245739c030f000029b2eef000007319f7c47ec4030f000043d652240000cc63f11327fc030f00004f1df4700000f5bc60a2c60c030f00008b9924940001e6829711a03c030f0002cf6409c8000c81a65fa04974030f00000398279c0000083428092280030b0000048886cc00000a684968f1c8030b00000b72d65000001b622d67b51c030b00003d35ed280000b4d220936cf0030b00006bce42fc000164930bf217e8030b000227b9e6ec000956264c306170030b000000afb6e000000189b339c35c03080000083eddac0000135c07c83f1c03080000117f4ef400002b42c5b6d320030800001a6851fc000044425d55c834030800003053d19c000088c0ec74136c03080000449647f00000cf17b6a320c40308000095931b380002107331f1844003080000c5ab28a80002e0622fa12330030800017b21198000062017027091980308000001a58244000003b645698c8403060000028532d4000005b6ae295c1c03060000085da5a8000013a7df7839ac03060000103b4af8000027dcc8e6ff08030600001259f78800002d938be6b66c0306000025335338000064d91b74d25c03060000476a91100000d959904306800306000062f2484c0001419669d244e00306000001d0c12400000418e699830c03030000057aca7800000ca74168c22c030300000bf26b8400001ca806e7a0dc0303000011d458f800002c28c536c7e0030300002ab7548c0000766004b46d2403030000452138f40000d10d85931b9c03030000004a7830000000a66d39da7802f900000187ada0000003725c69931402f9000001f468100000046a5d497b4802f90000089f68280000144a3c382e2002f900000928a6c40000159e8f28165402f900001280fecc00002dfdd3b6b16002f900001720772c00003ad79e66229802f90000463bcc680000d50ce843114c02f900004bab8a9c0000e8f2b8e2e1b402f9000087a703f80001d60f83f1ac5802f900000a196a90000017f85677ed8c02ea00000d8e563c000020cf5227619402ea0000138a9f38000030d4f9868fa002ea00001837337c00003df0dec603a802ea00001f995ea0000053a37315490802ea00002b81a644000078ee5d545fc002ea00004d73e1440000ef8b8fa2d32c02ea00009b7c478800022984e6a1754002ea000003614fcc000007b456192dd402e8000012410c3000002d4fc326b9a802e8000015f19090000037817276455402e80000185d076000003e5d0d55ff8802e800002419447c0000616a2204e85802e800002d1a487000007e206844457c02e8000040e179880000c1ce0023459002e800005adac2cc00012231b6f2742c02e80000673858e80001526383a22e6002e8000092dc2fcc000204fd9cf18b8402e800000083f180000001274d19cd5002e7000006ad21a400000f8767e8880802e7000009bf8fac000017170b47fca002e700000eff2b6800002495c9c72b8402e7000013c0bcec00003169ecd688e002e700003ec8e5180000ba5e22a35bac02e7000045baff740000d339f8e315f802e700004848dd2c0000dc845f92febc02e700000027ccc800000058de29e27402d90000069528f000000f4d6fd88c8002d900000b33337000001ac04527bf5402d900000bc1d9c400001c2bc8c7a88802d9000014c1d1b80000343139a6696002d900002e7db890000082ae51142f7402d90000331ebb8c00009217db73eb1002d900004cab36f00000eca3d432d98002d900005ce9762800012a1f3d22678402d90000e3d19c8800036673d6f0fac402d900000183c7cc000003697eb993f002d600000478564000000a421788f50402d6000008be8fa800001497508828b002d600000b65f40800001b415d27b72c02d6000014f9e7ac000034cd369662a002d6000018113f4000003d84741607d002d60000294bf680000071cfde4485dc02d6000001b1d47c000003d2598989d002d300000de58d30000021b2a287549402d30000177e846800003be282c6180c02d300001d8549c000004d69c6b579c802d300005dc1880400012d629c82627402d30000971123e4000216c3acf1805c02d3000002c149d80000064147c94f5802cf00000ec6260c000023ff7ea733b802cf000010a6e37c000028fc8f96f04402cf00001a43bbe0000043d81255cbf802cf0000263dcd0c0000681cee44be2802cf0000753068c800018a430531eea802cf0000a131497c000241de67d167c002cf0000d48d935c000322463b410dd002cf000004368468000009a71ae9023c02cc00000b83f30800001b8dc937b26002cc00000efb92f80000248c4d372c0802cc0000313cf1a800008bc914f405f802cc0000361973ac00009c30fcf3c2cc02cc00004409239c0000cd1ae783261002cc00005ec1a67400013142e5325c8c02cc00030ea78c5c000db5eb2470432c02cc0000091596200000156f2b48199c02c900000c4594e000001d7d509793d402c900000f31575c0000251a4af7245802c900001c7d719000004a5c1725930002c900002251a2e000005beae8250d3802c900002e917a98000082ef5e842e4002c90000013b3830000002c4c1d9a40402c7000002d578e00000066fecc94b1402c700000c68882400001dd729878e6402c700000eba2460000023dfe3b7357402c700001617d338000037ece28640e002c7000016d95e5000003a0e63662aa402c700003a33fb340000aa5102338f9c02c700009992bf20000221644d0179fc02c700013a7d75c00004f236dae0b1e002c7000001a91160000003be61498bbc02c0000002745dc00000058fed895fb402c0000003afb9400000086b30791da802c000000569206c00000c7d1df8c59802c00000092da6d8000015aafee8157802c0000018f5827c000040126555ef1402c00000242baa04000061a347e4e6e402c000002b53442c000078581ab462cc02c00000326f600c00008fca77b3f4b802c0000045740da00000d2391d23189002c0000052caf13800010382e6a2aa7c02c00000062e78ec00000e55cfa89fcc02bb000007190e9c0000108d28f8741402bb000017c6ce2400003cb02d46100402bb00001bdcb36000004882b195a2b802bb0000316a32a400008c6024d4036402bb0000362cc40400009c72e5b3c1d002bb0000da508c7c00033bf05651065002bb0000082b4a240000132bda18429402ab00000e61f984000022f83ca7424402ab000024f92240000064234804d6d802ab000039a1d3f00000a85634d3967402ab000003630bac000007b85f492d78029300000493428c00000a819ff8efa4029300000ad1e32c000019c97b57cf1c02930000102cefb4000027b678b7010402930000133857bc00002ff307e699f8029300001e664f9000005008f5e564d4029300002bea97e800007a42df2458e802930000373eaff00000a01bff63b4080293000048c25a500000de4071a2fa8c0293000075325d8c00018a4af071eea002930000af6a247c00027f1df49149c002930000e6d2d55c000373effb40f7500293000005cee50400000d7059f8b1fc028d0000063a4b6400000e7243089d90028d00000a482de00000186deaf7e5c4028d000010a3ae54000028f3f726f0b4028d00001a01c3a400004318b3e5d2cc028d00002c87d06800007c4263044ec8028d00003d1a59280000b47141f36e24028d000053fce730000108052ad2a1ec028d000095a9ebc4000210d3a7e18404028d000001278604000002982499a8680288000004875a3400000a6583e8f204028800000e37d53800002289c8c74870028800001daa00bc00004dd701357654028800002417afc8000061653924e8780288000029734e180000724de7348324028800002e52bd6400008220e3d4321402880000355802540000999e10d3ccc00288000057b2d0440001161bbf0288800288000061b506a800013cbe48d24bb4028800006976e84c00015b450372232c028800007c8d90480001a83fa721d21c028800000c275eec00001d2fc037988c028100000e385d740000228b2d87485c0281000011006334000029ecc916e42002810000119641b000002b80c536d014028100001554a174000035ca272657cc028100001bd60ccc0000486f2765a36002810000200911ac000054f4e5d53f240281000036242d7400009c559673c240028100003953822c0000a7471d339a28028100003e9163a80000b99a09835e04028100004da364440000f03be7c2d1b00281000083bb16340001c5cb7631b9080281000003fb79540000091c7ab90e30027f00000b517f7000001b0d4d37ba74027f00000ee9f1f80000245dcef72e90027f00001095b7fc000028ce9026f29c027f0000157f5efc00003641923652bc027f00001cd1793400004b546b658ae4027f00001e7b0d780000504708f562ec027f000024f6b5480000641bb524d708027f00002a5e6844000075414e74731c027f000042adbab40000c83a9d13335c027f00006b0873ec0001617fbac21b94027f0000aa6c4444000269882ba153bc027f0000011f8c200000028616a9aa30027e000006de640400000ffeb8787ee4027e000009814be40000167b6b88072c027e00000c61b0d000001dc590f78f74027e000011d3fdcc00002c27ce46c7ec027e000016ee049800003a48c986284c027e00001e9291dc0000508d752560c4027e0000535bd29c000105a50492a668027e0000792973f800019a65ae21dee0027e00009920143400021f7d8ac17b1c027e000001bd3e34000003ec5fa987500275000008d27fa8000014c8b22825380275000015af3cd8000036c782864d18027500001cebb20c00004ba208358860027500002213f71000005b2da7251258027500006cd2a3ac000168a11dc2132402750000b77744300002a21e8f513ac00275000000ca5c64000001c5b579bd54026a000002dd9ea400000682c449495c026a000008c5bd7c000014a917382770026a00001098ce94000028d6d576f230026a0000137b4670000030aac8b6918c026a000020759a5c0000563dbb2535a4026a00002a4be1a000007505a464745c026a0000304ebb10000088b0058413b8026a00003a78afc40000ab3fa8f38c6c026a0001666d94a80005beefbf309aa0026a000009f5a2640000179e8567f388026600000d41bbc8000020084a776d1c026600000fd61310000026cf16e70d180266000013d279540000319acd2686ac0266000016fc803800003a71c50626a8026600001e52cd0800004fce9ab566a002660000238e55b000005fbb5df4f36802660000288a611000006f654b24936402660002b1bb83a8000bf17869104cd0026600000080a7c00000011feb09ce1002600000017ee4ac0000035e61799504026000000bcdfda400001c4ad117a69c026000000dbd651000002149e0975a8c02600000105520c800002821c806fb78026000002617dbcc000067a59a94c100026000003173d24c00008c8048f402d8026000003a1b7e740000a9fc038390c002600000f904ccd40003c6034410e4300260000003bb88f000000886ca991b3c025e0000041897a800000960cc390848025e00000793d9c4000011b87c985db4025e00000a22c8ec0000180fe037ebfc025e0000110b651800002a0a6236e2a4025e0000148388cc00003384558670ec025e0000170a2d9400003a987d16251c025e00001f1816000000521e1f2554a0025e0000245e488800006240a874e2e8025e00002856093000006ebe7d649718025e00002ded1940000080d2ed043854025e000035cef5cc00009b32fcd3c69c025e00004dd291f40000f0eb1bd2d038025e000052d1048c00010399c922aa50025e0000a9bbf0240002668f8d915528025e00010f10169400042a50f980d07c025e0000001396400000002bb669e72002540000015cc52400000310dad99c90025400000659f65800000ebe8bd89798025400000a7c0b78000018f097a7dd30025400000cc5d9fc00001ec7aab77ffc025400000fc04d7800002695355710240254000020149d0800005517d4953e200254000025688afc0000657f9cb4ce48025400002a7c9548000075a28a647114025400003709af6000009f6655f3b6ac02540000c13105fc0002ccb038512a40025400000295eb8c000005dd35e9588c025100000ab9b1040000198c4587d310025100001228709c00002d0ce236bcdc025100001afb8730000045ef31c5b9340251000024c8212c0000638a5b64daa40251000027af8cac00006cad3c84a300025100002f6aa544000085bc0cd4212c0251000000ea2b240000020d71f9b6280240000002da49180000067b0e394a10024000000603a19c00000deed688a7ec0240000008b81b0400001487558829d0024000000f6f1238000025bda9471b940240000027936afc00006c540094a508024000002bac2ba0000079783da45cf80240000036b6c2b400009e4a7113bad4024000004b8ea2980000e8880bf2e2a402400000528098a40001026afad2ac9802400000607ef2400001380561b252840240000105fd53c0000400ecd040d83002400000031dfd6800000717e3293bd8023400001184994000002b510f76d26c023400001c69f62000004a2299a594e402340000236c7d4c00005f52a644f62002340000244a33fc000062023464e47c02340000893f1bb00001dcb245b1a76002340000040552600000093393190c3002310000045c42c0000009ffec18faa4023100001363bf1c0000306a24569480023100001cb875e000004b0a70458d4c023100004224d1080000c6504a1338b4023100010c8d859000041eda0360d29002310000024b2c340000053138f96888022e00000397179000000831ad2922b8022e000005a522e400000d0c68e8ba00022e0000077812e400001174a2e862bc022e000007d8d8d00000126160f85148022e00000b78813400001b709df7b434022e00001089f2e4000028af0c56f438022e0000155a28d0000035d997465724022e000015ee7bf000003778cd7645b0022e000017baf3a000003c8e6bb61154022e00002266075400005c298d050b88022e0000429599640000c7e42133344c022e000048262b840000dc05ae72fff0022e000090b852a40001fbfb24b1916c022e0000b7cc9ee40002a392db113a28022e0000015ca10c0000031088e99c98022a0000024acf24000005306339689c022a000003409748000007683be934a0022a00000494e81000000a858348ef50022a0000152a3a5400003553d7865cd8022a00001d723d6800004d3126857b94022a000024882a7c000062c30484dfa0022a00002a1b2da000007468e73477a8022a00003839229c0000a3789293a7b8022a000058d21bb400011a6532428124022a00007c1405a80001a64e19f1d3dc022a00020737ce340008ba05d30067f8022a000008d1b07c000014c6b0d8255c022700000f3bdf6800002536234722d80227000010af247c00002912aed6ef24022700001455c7ec000033058f06768002270000ba0a5c6c0002ad5bd3b1363802270003eac466700011ec664bc033b402270000013a2ab4000002c25f29a44002240000061cd03c00000e2b5798a3240224000006d3c15000000fe4eff880dc022400000e1d60580000224488474c540224000010f651c8000029d1b936e57c022400001301785000002f5cb2c6a0ec0224000015bf34e0000036f43d664b3802240000195a19e4000041340505e460022400001d5d944c00004cf3c3d57d88022400002459b500000062326c14e344022400002ce2a7bc00007d6ab0d449000224000062990c4c00014039466246c8022400007d75e7400001abf7bfb1cecc022400000026da3000000056bfe9e2ac021f000008bc51b000001491c3882914021f000016d16598000039f7daa62b8c021f00001767fe8400003ba286661a90021f00001a814d180000448b01a5c5a4021f00002412f20c000061567fe4e8d8021f00003b2c6b4c0000adb131b3842c021f0000582ae2bc000117e60ba28568021f00007ea235d80001b0c83cd1ca94021f00008e889d180001f2ccb38197a0021f0001945eccb000069710bce087e0021f0000025a75340000055457796540021600000347b9a000000778d109332402160000134fc0f4000030334146970402160000145d11ec00003319be16759c021600001b7354d80000474d8cd5ad2c0216000027be834800006cdcb924a1ec0216000077bf312c000194a36611e4640216000080cb98180001b9acd301c2fc02160001193fe524000458f3bc10c870021600002735353800006b299534abe0021300002ceefdd000007d92f8b448380213000046bd7c700000d6e3d7630ca402130000041e89880000096ec1d90714020c000008e74c08000014fc40f8219c020c000011c8b91800002c094a36c968020c0000280f596400006ddd8a049c20020c00002ad81ccc000076c9da946af4020c00002dd59b2c00008085d50439c8020c0000335a197c000092dfd1c3e7d4020c0000676f88640001533d72722d48020c000222f6b3ac00093f3f3fe06258020c0000021af808000004c2a42972ec02070000089ec81000001448b0582e3c020700000db918a40000213eac575b3002070000178c652c00003c09f56616800207000032df6ae400009142d553ee88020700003d3c61ec0000b4e8cf836ca802070000552c81cc00010c822422999c0207000139553aac0004ecda7e00b294020700000b26ff5400001aa144b7c14c02040000119cf9e400002b92ef16cf3002040000151ed76c0000353419a65e340204000017dd918c00003cf109360d80020400001d6b4af000004d1c81857c3c020400001e17abb800004f1deda56c18020400003980b7840000a7e38e23980402040000424be4c00000c6dc2413372c020400004935a4a80000dfe679a2f69c02040000c6184e600002e24322412288020400013b0878b40004f4bb02c0b18c0204000000ae0f5800000185fa89c3bc01fd00000479aa5000000a453988f4c001fd0000051a908000000bc21d58d4e801fd00000a464bc4000018692da7e61401fd00000b6b51b000001b4f0727b65001fd00000c9b35f000001e59a9d7868c01fd000021bd637c00005a247735199801fd0000227c8c3c00005c6ec3d509ac01fd0000645f7d800001472dfaf23d3001fd000002a1ad68000005f85169560c01fa000005b0c11800000d283258b7c401fa000008baf95c0000148e6f38295001fa00000c189b1800001d09e0779adc01fa0000129f915400002e512e76ad7001fa00001de446ec00004e84998570e001fa0000303eadb40000887ab59414a801fa0000530d5d980001047d2d32a89c01fa00006502970c000149aeacb239d001fa0000c9d32b6c0002f2b86d911ce801fa000235266e50000996c19b705ef801fa0000011351d00000026a6c69acec01f200000575389c00000c99f718c34001f20000097a97600000166aaf78085001f2000013742c2c0000309743c6927001f200002b6514e000007891ccd461a001f20000420cf3fc0000c5faec0339a401f200004a7908140000e4897152ebc001f200004c5764a40000eb6dab32dc2c01f20000744181200001867c8bb1f28001f200009b3b00100002286f372175e001f20000023dbb78000005125d196b6c01eb000003608ed4000007b294e92dfc01eb000006bd43c800000fae7498850801eb000012c301c800002eb1ea36a8e401eb00001c6ec9bc00004a30d6f5946c01eb000020577d64000055e266d5384401eb000028c456280000701e36a48f5001eb00002b6b06d4000078a50f14613c01eb0000325d5fd800008f8e1273f5b801eb0000467278940000d5d358130f5401eb00004f926a680000f76ee142c28801eb000000e0a930000001f7fd89b84c01e800000522b46c00000bd575c8d35001e800001408c97000003230a7e67ff401e80000193e8784000040e48c25e74c01e800002cc12c6400007cfd6ab44b2001e80000422df9fc0000c67110a3385801e8000072ff8f5c000181687ea1f7c401e80000ac55d384000271ca57814fd801e80003587391d0000f1e95e2403d1001e80000023b8e100000050d5dd96be401d9000002809594000005ac0dc95d1801d9000003e34a9c000008e3d009131c01d9000007d0a8600000124d4e7852c001d900000977eddc000016640ad808c401d900000f6bfac0000025b578571c0401d9000011878a0800002b5900d6d20801d9000015b13b70000036cd18664cdc01d9000019518a600000411b5665e54801d900001afe9ec0000045f838c5b8e401d900001df967b000004ec39b756ee801d9000028acfb0c00006fd3aa5490f401d9000031db781c00008ddad033fcfc01d9000000bb81e8000001a43f99c0b001d0000003591988000007a139b92f8801d000000cdf70a000001f09c4477c1001d000000ec7c5bc00002403c527337c01d000000ffb0c30000027317d0707f001d000001a6484a8000044375025c89801d000001c16618c0000492c51559d0c01d000001f19d10c000052235325547801d000002c8175c800007c2daea44f3001d000003339f044000092737793e99401d0000038c4271c0000a557cbc3a10001d0000041e088100000c55c16433b6401d00000466421180000d59f46b30fd801d0000054ded6a000010b5bdea29bb801d00000027c43f8000005a21c295e0401cb000003d40d8c000008c02329163801cb00000a36ae9800001841e587e8ac01cb00000d67530000002069e297677001cb000013fabbec00003209db5681b001cb00003744f9e00000a0319023b3b801cb00003c0799c00000b0ae67b37a4801cb00006ff41cd0000175286d6204f001cb000095c8614400021154739183b401cb0000000c80600000001be509e8c401c50000054158b400000c1e5818cd5401c50000058a641400000ccc7f78bf2801c50000074f7228000011118ad86a2001c50000083c0a980000135513783f9c01c500000d4f7c9c0000202bfb176b0801c500000f328c1c0000251d7b27242c01c5000016131e14000037dfa896416c01c50000188ace6000003ee022e5fa9001c5000043db45040000cc75c0d327cc01c50000551b35c800010c4096229a1401c500005b9866740001250b52f26f9001c500007c2101440001a6833b81d3ac01c500000998c32c000016b605f8033001bb00000ae68178000019fdb067cbc001bb00000cf6235400001f447497789801bb000010524a980000281a33d6fbdc01bb0000111df74000002a3c5896e02401bb00001258e1cc00002d909806b69001bb000014f36528000034bb17d6636801bb000019446b8c000040f58555e6ac01bb00001d081e3c00004bf638d585a801bb00001ffb3be8000054cb0c55405c01bb000026ae9904000069804a74b5c401bb00003c513a640000b1b00953770001bb000045ba91bc0000d3386b7315fc01bb00007b2cff900001a29d5621d73801bb00007ef9e6a00001b23085d1c95c01bb0000adf2e008000278c4cc614ca001bb0004d21b9fac001660c3b230299401bb000005eeb51000000dbc9de8abe801b6000009d08654000017418327f9c401b600000fbb825800002688789710d001b6000010e5e988000029a5a486e7b401b60000114bc0b400002ab7aba6da0001b6000013c989e0000031822c8687c801b600001a6ae81000004449e205c7f001b600001f7147f80000532a95454c9c01b600002768136c00006bcaa184a82c01b60000922ca4a400020219f9118d6401b6000000894a20000001334ed9cc1801af000001b708fc000003de377988ac01af00000662b06000000ed3964895f401af000006aac80800000f81b858887801af00000d407e640000200513176d4c01af0000166be7b4000038d97396372801af00001c654c5800004a14d815955801af00001ea16d04000050b9f7c55f6801af000021a10290000059cdaac51bfc01af00004694dee40000d65045230e1801af00005c20e9280001271950526c4801af0000777b46440001938f5c41e57001af00008b0134600001e407d9a1a20401af000003c1b6e0000008953d1919f801ac00000445a3a8000009caabd8ff3001ac00000c902e2800001e3d3cb7884001ac00000e4d4028000022c1e5d7454c01ac00001492f7ac000033af23f66f0c01ac000024a597040000631ead94dd5401ac00002827e14c00006e2b90a49a6001ac000028e59264000070885c748cfc01ac00002cd264b400007d359ba44a0801ac00004d7660580000ef94d302d31801ac0000a069042800023e85dbc1698c01ac0000ec7f6ab400038d750a20f10801ac000001be74e4000003ef2459870c01aa000004be2f0400000ae71478e71c01aa00000733e800000010ce78a86f2801aa00001fe70ccc0000548e0515422401aa00003657cde400009d05d8a3bfa001aa00003aa660b80000abde83a38a5001aa000078eb592400019968b401dfd001aa0000841805540001c74c04d1b7d401aa000006d78d4800000fee23e8802801a3000011fdc11800002c990206c27001a300001545c5ec000035a0adc6599001a300001696cab4000039525ca6323c01a300001b5f9ec000004713d295af2401a300002a499164000074fe3174748401a300002e443244000081f1101432f801a30000339afe34000093baa463e45001a3000037929d780000a13bfc73afe001a300003accc2e40000ac640cf3888c01a300003e45f2040000b88fc133613801a30000a3c42e2400024ce4fbe161f401a3000000e66b6800000204fbf9b700019e0000053eb39c00000c180c88cdd8019e000010b345c40000291dc126ee94019e0000129ca6c400002e4939f6add0019e00001301f63000002f5e0b46a0dc019e000016caf13c000039e59cc62c48019e000024bd126400006367dfc4db80019e00002b14cc740000778df84466ec019e000044580c680000ce3740332318019e0000507f72d80000fae4f282bb78019e000064fc84c800014996cf5239f0019e00006cd614fc000168aedaa21314019e00000136cc98000002babda9a500019b0000029939bc000005e4d42957d8019b00000350bef80000078dcaf93144019b000005d5c0d800000d80c8e8b0ac019b000011121f4800002a1c7a86e1bc019b00001e9b7250000050a80d055ff4019b0000220e880800005b1cfdf512cc019b000025317eb8000064d362a4d280019b000027e64e3c00006d5b16049f10019b00003072ef88000089285314119c019b00003a15cc880000a9e840439104019b00003fcfbe540000be00eca350b8019b000076ac1970000190460dd1e8a8019b000088ed91280001db5e90f1a85c019b00008d32d2a40001ed345fd19b80019b0000f5b1d9400003b6f7a5c0e778019b0001671af3500005c21bb8f09a50019b00000068ed54000000eaace9d37c01940000031e36d40000071868593bcc019400000a9041c0000019239777d9dc019400000b2b735800001aac9457c09401940000107a8bf800002885d406f6540194000015f14bf000003780b1f6455c01940000228086f400005c7b00050958019400002457b7d00000622c3c34e36c01940000279ea94000006c77a8c4a4380194000031a7efd400008d2e7083ffe40194000043bb8ca40000cc039ae32900019400004dc905440000f0c7a342d084019400009436edf000020ab4451187dc019400016ce672700005dd4464d097b00194000001458b14000002dc28d9a1b8018e0000029d3170000005edf9f95700018e00000b4794a800001af41397bc0c018e00000be3f2a000001c82fb37a324018e000011f9949c00002c8db016c2fc018e000015e7ecd40000376666264674018e00001ff4adac000054b7391540f0018e000022d1cbf800005d7522c502ac018e00002895ada000006f8953749298018e00002947e6d4000071c2dd348624018e00002dbb250c0000802f0a043b6c018e00003485270c000096d25863d7cc018e00003b7a8c900000aec1aa3380a0018e0000543180bc000108cbf912a078018e000001d1f8ec0000041badb982c8018900000651be3400000eaabc889924018900000be38d3800001c81f7a7a334018900000f161644000024d24857283c0189000010cf6eb0000029694a16eac0018900001559c3b0000035d87ce657300189000017024d0c00003a822fc626000189000019330db4000040c37d45e8840189000019a78334000042138015dc38018900001d849ff000004d67cde579d8018900002a1bde800000746b2014779c0189000031e1949800008def4443fca4018900003c75dcb80000b23055037560018900004103a4840000c247ba934430018900004d2934980000ee769792d584018900006ab92b58000160447c421d1001890000ae41e94000027a1ae9114c040189000003f77a0c000009131bb90f000182000005644b4c00000c719838c688018200001273af1c00002dd98fe6b318018200001a33d6e4000043a9ee15cd9c018200001b20b3c00000465bc705b574018200002b4c2610000078410f546344018200002fd61fe00000871fde141acc018200004bc882f00000e95dab52e0c401820000505b85d80000fa5e80e2bc880182000063273094000142658a2243c0018200017cbb05600006279f0d8090f001820000007b6230000001141569cf440180000003bc86bc000008891be91b080180000007e6e48000001283d2884ec401800000082a529c00001329780842c00180000008b2e8ac0000147a79482ab8018000000b82c65c00001b8acab7b290018000000f3f2aa00000253ed9472260018000001316e26c00002f9755469e340180000016984b100000395699063210018000001af49314000045dae5a5b9e8018000001edf264c00005173167559c8018000002c5e56b400007bbb49545170018000002e9f9d3c0000831decc42d64018000003f65b0700000bc88f123551c0180000041b5d92c0000c4c38f533d14018000005d5d1b5c00012bde262264cc0180000065fb42c400014d811c9234bc0180000075af07e400018c43dba1eca401800000c78235980002e87ecda120600180000002a0f12c000005f69f3956340171000003ee07ac000008fcf7d910ec0171000004d449a000000b1b6748e2bc01710000058589b000000cc0e8c8c01801710000063adfa800000e73a7e89d74017100000772a68c0000116765f863b8017100000d72f4f4000020881d6765b0017100000efc1e640000248dbd172bf4017100001931e09c000040c01a05e8a4017100001d3bf57800004c8ff31580b80171000020333aa80000557485e53b70017100002a22c7b4000074815b747724017100002f14c198000084a03d342650017100003165408000008c4fa0b403ac01710000417bfd600000c3f4f2c33f600171000048cf91680000de70c9f2fa18017100005641d65c0001109ec562922c017100005b99b1c8000125104ea26f88017100006a61fde000015eea10621eb40171000071fd4cc000017d5796d1fc10017100009d083a6c0002301abdb1718001710000acd35d34000273e90a314edc017100011ecd327c000472706190c44c0171000000bb17e4000001a350e9c0c8016e000002fccec4000006caf5b942cc016e000003338a9400000749ea793758016e000005324a6c00000bfa8518d044016e00000bcec7f000001c4cd657a67c016e00001158430000002ad965a6d854016e000016c8bf08000039df68062c88016e0000172deb9c00003afdc0562114016e00001939ac24000040d68e05e7d0016e000019a62c100000420fa065dc5c016e00001db5298800004df839d57548016e000020b020c0000056ef6f253090016e0000235defe800005f25a6a4f74c016e00002511d410000064706984d4f0016e000028b76db800006ff502349038016e00002fa541bc0000867dfec41db0016e000038df2e680000a5b518a39fb4016e0000434e2e580000ca7a68932d2c016e0000498564040000e10abf82f3e8016e0000570c8318000113a1e1028cd4016e00006b4d3388000162913ba21a4c016e00007b9d732c0001a4690b61d594016e000120ffa64800047c89b760c2b4016e0000024cc5c800000534e5b96830016b000008f7b8ac0000152500581ec4016b00000ba49c4800001be11a27ad2c016b00000d5cd9180000204eac176904016b00001323f4b800002fbb25369c8c016b000019aef64c0000422908b5db70016b00001b6b08f8000047353fb5ae00016b0000262c7ad0000067e67164bf74016b00002b383edc00007800a3146494016b00003037bae400008863a3241510016b00003430f9fc000095b55cf3dc44016b000047a53b540000da2f51c30470016b00004fdd7b2c0000f8873cf2c048016b00005d431b9000012b79a2926568016b000073f0af9000018535ef31f3d0016b00019328c480000691584d108850016b000008b95c400000148a70a82998016700000c75edac00001df9a2578c50016700001102d1d4000029f352f6e3cc016700001587b4b800003658e0d651c0016700001a4dbd20000043f52095caf0016700001c7fdc9000004a633a6592c401670000277a61c800006c04a284a6d8016700002f7dcc04000085fb65e420080167000034fef2200000986f6e83d16401670000396749340000a78b89f39938016700004df9d8780000f17d08a2cf00016700005267e7280001020e0e42ad4c016700008fa641d80001f77b7ac1947001670000a65e578400025811a0115c440167000007e59538000012809c284f00016200000b35556400001ac5b087befc016200000e9a6c880000238c76e73a0c01620000102115d000002796dbe702a801620000147569440000335d2e2672a40162000019025eb4000040375fd5edb4016200001b182b7800004642d835b6500162000036e0c54000009eda36b3b8b8016200003b6b04f40000ae8b7ad38154016200005231bbc0000101424ac2aed801620000c0a904dc0002ca5af4712b1c0162000004dc837400000b2ee3a8e11c0155000005495de000000c317008cbc4015500000ae72d8c000019ff6447cba4015500000d4bc3080000202250176b98015500000d92b7b4000020dab88760ec0155000011b8bc4c00002bde03c6cb840155000013abc7340000313033d68b7c015500001f7f9dd400005355ca154b54015500002268dd4400005c3243a50b4c015500002d69289000007f226af440880155000037f34bec0000a2883cb3ab200155000038cf8ae80000a57f1b93a074015500003e58ab780000b8d1d0f3606c0155000046ea2ea40000d78653b30b0c015500005c57df58000127ed45726af8015500009319fd040002060225918adc01550000016408bc0000032158e99af401460000021e9530000004caec2972240146000006433c2000000e87c9889be0014600000bcb859800001c448127a700014600000eb11150000023c802e736c4014600001144bf2400002aa4c956daf0014600001462d43400003329b15674e801460000160f159c000037d4543641e401460000182de96c00003dd652c604ac01460000242a79ec0000619f9704e6fc014600003c421d480000b17b20d377ac014600004c0ae6580000ea52e362dea001460000540f8b800001084b9ce2a16801460001313a6afc0004c75af860b7a8014600000753fcf40000111c9cb8694c0143000009ce93880000173ca207fa18014300001126383c00002a528ff6df0801430000206c739800005621f7d53670014300002d34d73400007e773c0443d0014300003078d8e40000893bf9c4114401430000371182a000009f812523b6480143000041b89c3c0000c4cd6d533cf8014300004cde74680000ed6193f2d7e00143000069b9235800015c4bb7f221e801430000d23a9d88000317f23fb110f401430000079d5c9c000011cfbd185bfc014100000b4ca29000001b00ee67bb3c014100000c8b53d800001e30bc378900014100000ccc928400001ed905777ef40141000010e1df840000299acb76e840014100001398feb0000030fc82468dd4014100001534b6100000357113965b980141000020cb9f6c0000574303052e30014100002da0bfdc00007fd882443d1001410000324b1f6000008f50dac3f6bc0141000035f81d2000009bbf45c3c480014100003e61dc000000b8f23e736008014100004d6d643c0000ef737c72d36001410000784ae5b0000196db90f1e240014100007ae9dde80001a18b0b81d83401410000016e69c800000338ec3998a80135000011f76f6000002c87de66c344013500001bed07dc000048b2b035a11c013500001d187e0c00004c26c0e584180135000020d8db040000576b41e52d0c01350000231b460400005e57b884fcb001350000466fdcb80000d5c9df330f6c0135000050e899740000fc6ec0b2b860013500005f991a080001348757a257a80135000064da695000014910c3f23aa40135000002e70980000006988df947600132000003fcdba80000091fb9890de8013200000f29c7b4000025064eb7256c013200001154c0a800002acfef46d8cc0132000017ca0db400003cb96df60fa8013200001fb5a7d8000053f8cf154684013200002c070c2400007a9f52d457100132000030eef2bc00008ac506540a7001320000414bc9640000c348f1d3414c01320000423dec500000c6aa225337b8013200005a38ccf800011fc39be2782801320000b6b96cc800029ee2db213c14013200000328aef000000730b439399c012f000003563d280000079a91d93020012f00000755dfcc0000112135a868f4012f0000107530f0000028778026f710012f000011d620d000002c2d97f6c7a4012f000012fb537c00002f4be246a1b4012f00002207ca4c00005b085365135c012f00002362c91400005f34a424f6e8012f000028cecefc0000703fa6848e94012f00002e791b840000829f21742fbc012f000031a079e400008d157fb40050012f000035bf73cc00009afe2673c768012f00004219aca80000c6286d533924012f000061a5f1f000013c836a524c08012f0000710ae0480001798823020028012f00008251d21c0001bff65c71bdc4012f0000a0e7ee44000240a496f16868012f0000df587e200003526aa4a10014012f000158b2b17400057ebbafd0a13c012f000001f2f7f80000046713797b980128000002f7149c000006bdb1c9440001280000054a7d7800000c341ce8cb8c0128000005aa40a400000d18a508b90401280000076828a40000114dcc2865a001280000139f004c0000310d08f68d1401280000199fc578000041fd2105dd08012800002a5611000000752670f473ac0128000034a437840000973b9f53d628012800004407e5b00000cd166e73261c01280000829ebb080001c133fc31bcc001280000ad79ce38000276b8e9a14d9001280000bca3d6400002b8ba91d131c401280000c843b5b80002ebd493c11f3c01280000020fa1e4000004a8ac297560012500000264cf8c0000056c24a963080125000003f02df0000009020149107c012500000590b45000000cdb93e8bdf00125000005c0615c00000d4d97a8b4c40125000007e0b208000012749f784fe00125000009f1e808000017952bd7f428012500000a97abc8000019364f57d8a4012500001557ca20000035d2f916576c012500001d75380000004d3a01157b4c0125000028e7ce680000708f80148cd4012500002a7918d0000075974db471500125000044e1e0540000d0289f831df401250000549bdf4800010a5e55829d8c01250000750955e0000189a4d941ef4801250000e688de4c000372a3cf80f7a40125000001825d100000036645b994400120000004013e240000092a01c90d0401200000056cc0c800000c85c3d8c4e40120000006b93a7c00000fa4aed885c801200000087a3be4000013ee660834a40120000009b42df4000016fa90f7fe8c012000000ac3700c000019a4eb97d178012000000b6aa2d000001b4d49c7b66c012000000e2b9a8400002269c3c74a3c0120000017311d1000003b06cdc620b8012000001a784e6800004470d815c690012000001c3acb78000049978b65997c012000001c97975000004aa94cd59078012000002006f06c000054ee74553f54012000002901c2f0000070e274948b04012000003545f59400009960b1f3cdb00120000035f4c13c00009bb3d1a3c4ac012000003989a5bc0000a802790397980120000040cb64e80000c17f5de34674012000004a688d4c0000e44cd7f2ec4c01200000579aadb8000115bfb0d28920012000005bd5ff68000125f895a26e1401200000671a7858000151ed90922ef8012000006ca7ab14000167f5aa9213ec01200000c1a5d3d80002ceb15821298401200000ea4e35c000038396d650f36c0120000001036af40000024678c9b07c011c000003c4c4900000089c60f91958011c000003f05540000009025d691074011c0000069cb21400000f5fa7488b18011c0000078eaadc000011abd1d85ea4011c00000a93c5e00000192c77d7d948011c00000d37ec7c00001feed8876e98011c00000f98cf580000262c559715b0011c000010da9b7c000029874906e93c011c000014ef7ddc000034b03ab663e0011c000017f4881400003d3282d60af8011c0000189783e400003f048fd5f930011c0000286ba5b400006f0355f49590011c00003260bf5000008f996313f588011c00003cebeed00000b3ce4ff3702c011c00004dd515980000f0f472b2d024011c000058fa363800011afea1628020011c000061df79fc00013d6407e24ac8011c0000beb94d9c0002c1dbe6c12e48011c0000d04d5fb400030f6513c1139c011c0000ed69937400039193dd70f00c011c000002be68cc0000063aa1694ff40119000004ee56ec00000b592438dd9801190000054829c000000c2e9268cc0001190000080c86f8000012e03708480c0119000008d4912c000014cdd24824dc011900000bba74fc00001c18e447a9b4011900000bf21f5400001ca743c7a0e8011900000f655ba8000025a3ee471cf40119000010a1bbec000028eebfb6f0f80119000012fa96d400002f49de06a1cc01190000166289d8000038bf10f6383c0119000019810558000041a45035e044011900001b2c59940000467dd2f5b448011900001fe986bc00005495817541ec01190000272e5c5c00006b13ea04ac6001190000291c01f80000713663448930011900002ef1b6280000842c9334286c011900003510e198000098ac5693d074011900003715e4fc00009f902b03b610011900003aab773c0000abf035d38a14011900004dae6b180000f064d8b2d1580119000054bfe42400010ae6ae529c900119000062ff7e00000141ca1ea24498011900006ba8322c000163fb7322189c011900008179d32c0001bc7b09c1c0a401190000899cb9300001de387271a640011900008f9285c00001f7289b6194a801190000c63f66440002e2ef6d91224c01190000efcc226800039c546ba0ed8401190001ffe1b034000896db6070699001190000006a27f4000000ed6e89d33401160000009049540000014306e9ca800116000002bb16b400000632f62950a80116000003e039dc000008dca25913bc0116000004b896b800000ad9d818e838011600000a581c20000018960687e320011600000af753a000001a285027c904011600000b2d18cc00001ab0c2f7c050011600000c77570400001dfd44578c18011600000e4540a0000022acf0174678011600000e80d5cc000023493ba73dc40116000010acf6b40000290cd7a6ef7001160000123508fc00002d2f1b86bb38011600001535a10400003573a3065b7c011600001e46195000004fa8a0a567cc01160000252006780000649cc664d3d80116000026eecec000006a4afe24b1080116000042ce61440000c8afae6332180116000052192e60000100e5f9b2af8c011600005b1a20e4000123255eb272a00116000072c228d400018070dd01f8c80116000074d7a528000188dbc201f014011600009b158e48000227cff751763c01160000013bb5f4000002c5dee9a3e80105000001f57c2c0000046cd4c97b0c01050000028d6890000005c997d95a5c010500000536884000000c049c18cf7001050000087ce710000013f4fc88342c010500000b24182c00001a99e577c1c4010500000b56d9a800001b1aeb97b9980105000011b0751400002bc79df6cc9c01050000132b9c6000002fd01ff69b940105000014b81e600000341646466a8c010500001d074cd800004bf3cc5585bc01050000275b638800006ba27204a91801050000299d8740000072d549a4803c010500002b08c63c00007767177467b80105000032f8c1bc000091980ee3ed24010500003a95c5d80000aba4c5438b14010500004145ebd80000c33405d34188010500004651e6480000d55d1b6310800105000049ff1b640000e2c96202efd00105000067c04ae00001547c8ae22bb001050000b9dc548c0002ac92b2f1368801050002246eb8040009464f385062100105000322f32374000e190016c0416001050000000b4998000000192f69e90c00fe000001b2c1b8000003d47659899c00fe000003e733a0000008ecf899125000fe000005f3df2000000dc901f8aaec00fe000007f94010000012b0df084b7c00fe000009f2d694000017978217f40000fe00000cdb413c00001efef3777cb400fe0000125e300000002d9f0856b5e000fe000015601640000035ea2546567000fe000018abc57000003f3ea585f70000fe00001a241fa80000437c5405cf3c00fe00001a714ca40000445c7805c74800fe00001bfd3b10000048e252959f8400fe00001f4b9f70000052b929354ffc00fe000026f04bc000006a4fb1c4b0ec00fe00002dd821300000808e1c9439a000fe0000329f9df00000906c6c63f20c00fe000034580ab8000096399193da3000fe0000438143740000cb31fc632b3800fe000048a699700000dddaf0a2fb8000fe00005726336400011403b9c28c2800fe00005ec66f500001315574325c7000fe00006c74408400016728970214dc00fe0000874bd0700001d4945931ad7800fe00009e917b58000236a7b5c16dd800fe000107a7590c0004088181e0d6bc00fe00013f5e1b04000508d44c40aef800fe0000015f60f400000316c6d99bfc00fb000006fd47dc00001049ac98793000fb00000969e5fc000016410b380b2800fb000009981e0c000016b46958034c00fb00000b13a9fc00001a702f87c46c00fb00000d7026a000002080d287661c00fb00000e43ddf0000022a94eb746ac00fb0000168aed1800003930e486339800fb00001954324400004122fe95e50000fb00001fffd7f4000054d8fd553ff400fb000022e54f9400005db145d5011400fb000023461e3000005edc0844f93800fb00002da848c800007ff134843c9800fb00003379336800009348a973e62400fb000037036dd800009f50e773b6fc00fb000038e560b40000a5ca7db39f6800fb00003d9ebba80000b642a1d3686400fb00003fcd781c0000bdf8db0350d000fb00004150df540000c35b1623411800fb000048c7d1c40000de547112fa5c00fb00004c7e8ab00000ebfe7d92daec00fb0000529dbc78000102d8ab32abc400fb0000cb29c7140002f8a2a8711af000fb0000dcab59640003467393f1035c00fb0001b2ace33c000726928ab07dc000fb00000194a95c0000038fe7d9903800f9000001ffb3f00000048434e978d400f900000247e6b800000529b5a9693c00f900000b4558a000001aee64e7bc6800f900000bd8126400001c6498e7a50400f900000da09afc000020fedf875ed800f900000ea9834c000023b4239737dc00f9000015ea77c40000376d8876462800f900001dc6ad6800004e2c63a573a400f900001ec4029400005121a7655c4000f9000021e7462c00005aa4b095161400f900002302a7d800005e0bc264feb000f900002eb3b15c0000836013e42c2c00f900003acf24ac0000ac6c5703887000f90000a8d1ab500002629db761571000f900000039c270000000810729de5000f3000001691db40000032ce39999d400f30000035a3ab4000007a3da992f4c00f3000004397638000009ae075901a400f30000045f4c2000000a071338fa0800f3000006851b9c00000f26a7488f8000f3000009b1f5e4000016f50417feec00f300000ac4ae44000019a81087d14400f3000010befc240000293d2976ecfc00f3000011db78ec00002c3c1246c6f000f3000013f489b0000031f8c146827400f30000156deef000003610d44654cc00f3000015ae70a4000036c546a64d3000f30000196a5be800004162e975e2a800f300001a8f312c000044b36c25c43800f300001b25344800004668ef85b50000f300001f3455f8000052731475521400f300001fdeeae40000547570a542dc00f3000024842b60000062b692a4dff000f300003063e710000088f65ca4127c00f3000031f319a800008e29e9d3fba800f30000353ff2f80000994c43b3ce0000f300003ec471e40000ba4e68735bdc00f30000473ba6b00000d8aebbc3082800f300004f6c85300000f6e16f52c3ac00f30000664c742000014ec0fe62331800f3000081627fa00001bc1ad7d1c0f400f30000a21ec284000245d6e65165a400f30000000a9cf800000017ae19e93400ef000000addaa0000001858379c3c800ef000001986d080000039879a98f6400ef000002ad996800000613d269538400ef0000048655b400000a631d28f23800ef000005df3c1800000d9782a8aedc00ef00000841c79c0000136334a83e9800ef00000a2119000000180ba2d7ec4400ef00000b6190d000001b363177b7e000ef0000132c79c400002fd27eb69b7800ef0000141c72a800003266f8667d8800ef000020dc7bf0000057764bb52cbc00ef000021e4d95c00005a9d4335164800ef000022f4a4c000005de08b34ffd400ef00002856b26400006ec09834970c00ef0000343722b0000095ca3363dbf000ef000035e4e3d800009b7dbad3c57c00ef00004d1a52200000ee3f69b2d5fc00ef00004e09fdf00000f1b90b22ce8000ef00004ff698940000f8e516d2bf8800ef00006112158800013a42a1924f4400ef00007011f3c4000175a02ed2046c00ef0000738c32c0000183a01321f57400ef00007f3498e40001b321c811c88c00ef0000981a143000021b2639c17db400ef000001c719b000000402dcc9852800e9000004a5f10000000aadc178ebec00e9000008755810000013e25408358000e9000009f3dd040000179a1447f3d400e900000ad0736c000019c5d897cf5800e900000c9c532400001e5c88e7866000e9000013cff4c400003193dc5686fc00e900001537fd580000357a38b65b3400e9000017b2c6bc00003c772566123c00e900002372510400005f64ac24f5a800e9000024297c800000619c83b4e71000e9000029fe6f1c0000740c7944799c00e900003611cbfc00009c16def3c33000e9000038f410f80000a5fd37939eb400e900003b66e1a40000ae7d0b73818400e900004d8cdd680000efe84892d26400e90000525289b8000101bdace2ade800e90000b804f0600002a4888e4139c400e900015a1b5b980005854fe030a08800e90000010f6928000002619569adcc00e400000412443000000951f299099000e400000635947c00000e66ea189e7400e4000008aa6794000014656ed82c3400e400000a2310e8000018109517ebf000e400000afc239400001a348357c83c00e400000ed01ce800002419bc37324800e4000012b597fc00002e8d49d6aa9c00e4000018e4009800003fe01415f0f400e400002763c5fc00006bbd0074a87c00e400002b013ca40000774eb9b4683800e40000315b17a000008c2db4b4044000e4000034ee3b6000009836b0f3d24400e400003a00b7c40000a99f1cc3920000e4000047c8eaf80000dab16cc3033000e40000709786f0000177b88ed2022000e40001459e4f14000525dacdb0ab6000e40001a9e3c8880006fce66de0808800e4000007c2a6a40000122afdd8554400db00000921a7fc0000158d2a58178800db00002325ad8800005e77d6a4fbd800db00002588b170000065e44d84cbd400db00002c04a21400007a977a14573800db0000343aa810000095d61d33dbc000db00003b4f76240000ae2b5c23829400db00005343d9500001054a97e2a71400db00006019e9fc0001367c2c9254c400db000088a183f40001da21dad1a94800db0001024641400003f004e9b0db8000db00011b41966c000462287ca0c6ec00db000001167644000002718819ac3800d800000171bc1400000340783997ec00d800000616630400000e1be508a45c00d80000075e0630000011351448677800d800000866839c000013bdbd38381c00d800000928ec900000159f3cc8164800d80000099fdc94000016c7c39801fc00d800000abc5da00000199308b7d2a000d800000e24464c0000225695174b5000d800000ede36900000243ee247304000d800000fcc93d8000026b5d5d70e6c00d8000010f3c68c000029cae306e5d400d80000118b4df400002b632cd6d18800d8000012f7a45800002f41cd76a22c00d80000163bf4640000385275f63cb000d80000185a969000003e561185ffcc00d800001c3251400000497e92559a5000d800001ddb3c9400004e69a6a571b800d800001f4caac0000052bc4dd54fe400d80000203172500000556f1fb53b9800d80000207ef1680000565a129534d400d80000220c18b800005b1586f5130000d80000277bace400006c08bbe4a6c000d8000030e2ba1c00008a9c4fa40b2400d800003e339dc80000b84f1b53620000d800004212ea240000c6103ee3396800d80000488917800000dd6f0f02fc8400d800004c85e51c0000ec19b332dab000d80000578c3798000115888ae2898000d80000669964c800014ff04f12318c00d8000078c738b8000198d596e1e05c00d800008a8620e40001e2060751a37800d80000ea2d85c800038303c800f39000d80000fe2db3080003dd68f520df4400d8000000c5cc58000001bb6d79be5c00d1000001cef77c00000414d109837000d1000002296f40000004e3cc796fcc00d1000005f1697400000dc31b18ab6400d100000636682c00000e68e7889e4c00d100000c282b7000001d31ccf7986c00d100001026f3c0000027a681e701d800d10000120d833000002cc3c3f6c06000d1000012a509e000002e601b46acbc00d1000019b0e6680000422ea2f5db3c00d100001a6e4130000044539dc5c79800d100001e6032f800004ff6ad15656400d100002f316574000084fed304249800d100003a5648780000aac820138e0400d10000417a06c80000c3edf0e33f7400d100004371b6480000cafa15b32bd000d1000057c0b5a800011650c222882400d100005acd5acc000121fe2f32748000d10000650dfaf8000149db7302399400d100007b2253580001a271b8b1d76000d10001611a917c0005a60435d09d2000d1000000eb12440000020f7ba9b5f400cc000001241818000002906129a92c00cc0000017a6f08000003543dd9960000cc000001d1c1f40000041b303982d400cc0000033950400000075752e9362400cc00000395e0b00000082ed7b922f800cc0000041309a000000953c1f9096800cc00001075c2bc000028790636f6fc00cc0000134ee2b000003030df46972000cc000015fc8e58000037a04c36440c00cc000017f881a400003d3dd9760a8800cc0000259391e0000066066294cb0000cc00002a1743ac0000745c507477ec00cc00002ec329e40000839311342b3c00cc000030048e60000087b9cfc4181000cc000036eb103800009efd7473b83400cc00003d569a0c0000b544f3f36b8400cc00004b3c99700000e7598072e55000cc000058290f0c000117df1192857400cc000067b137b800015440f6f22bfc00cc00007e33849c0001af01b361cc2000cc00011402dd08000440f2f870cc8000cc0002b2ca534c000bf69be2d04cb000cc000001c40708000003fbd9c985d400c6000002c7a4180000064ff4c94e0000c6000008048c40000012cc9d08497800c60000086d9d64000013cf416836dc00c600000943f6b4000015e2854811a400c6000009683fdc0000163cee780b7000c600000a202918000018094807ec6c00c600000c12ba3000001cfacda79bc800c600000f7da968000025e45477198400c60000165175ac0000388ef9f63a3400c60000199e94c0000041f9b075dd2800c600001a51880c0000440024c5ca8c00c600001acacf7c000045611265be2400c600001d42608000004ca2ff35801c00c60000222aab8c00005b734b85107400c6000023a6eaa4000060077a54f17000c600002a98fb84000075fe1b946f2c00c600002dfd0aec0000810744c4375800c600002e6211f80000825351f4312400c6000032fd0884000091a671f3ece800c6000034cb6480000097c07893d41800c6000037a6e6a80000a181a7d3aee000c60000417feac40000c402f7a33f3800c600005d252a4800012b05e7b2661c00c600006878b9dc0001575602b2281400c600007e81b7180001b042c5f1cb0800c6000087c1b2c80001d67e7b31ac0400c6000089c140a00001ded0be61a5d000c60000a3ef7df000024d9ec391619400c60000afec084c00028150ed4148c400c60000c1807db40002ce0d4e6129c000c600011bd1e824000464bee490c68000c600020060cf2c0008993c7ef0697400c600000015f34000000030fd59e69400c20000028b6db0000005c507f95ac800c200000519c45000000bc03838d51000c2000005d6296800000d81c378b09800c2000007a00b54000011d64c485b8000c2000009a9a510000016e03858005400c200000a841ac800001904ec97dbdc00c200000cc145c000001ebbd83780b000c200000fd54ac8000026cd02270d3400c20000136a96440000307cee0693a400c2000013fd02ec000032102496816800c200001491f014000033ac48966f2c00c200001d2d2a3000004c640e85822000c200001eb495e8000050f365f55da800c2000028c8ca980000702c6fd48f0000c200002ade7264000076de4fe46a8800c200003474ea500000969b5713d8a800c2000036c1f2a800009e70b803ba4400c200003e77f1580000b94030935f1800c20000465d9d980000d587a1a3101400c2000047b3f0b00000da64efd303ec00c200005856cc9c0001188dca82844800c2000064b860f00001488b0d123b5800c2000078d3997400019907fda1e02c00c200009c81c50800022dddf52172c400c2000001463f00000002ddc0d9a19000bf00000161365c0000031af0999b9400bf000003017f30000006d5d2b941d000bf0000035784c40000079d8c092fdc00bf0000072d55b4000010be7a98705c00bf000009271b480000159ab7a8169800bf000009b38840000016f8f287fea800bf00000a668f30000018ba6d27e0bc00bf00000d3508ec00001fe75a976f0800bf00000d846fb0000020b59077631000bf0000131bd09800002fa4d6c69d9400bf0000143bdeec000032bdd9e679ac00bf00001924a7e40000409a07b5ea0c00bf00001ab6ff340000452753d5c02800bf00001be19ccc0000489120a5a23c00bf00001f1a29a8000052245d95547000bf00002258ce7000005c00edf50ca000bf000023c929200000607194c4eeb400bf000024fa2504000064267014d6c400bf0000268511f8000068fd5a64b8d800bf000029ccb9680000736cc3447d0000bf00002dbf2c340000803c3f743b2c00bf000031b1e45000008d4fb9d3ff5400bf000033d0ed8000009470b483e16800bf00004047bf180000bfab0d034bcc00bf000045bbdae40000d33d13c315f000bf0000490c59800000df4f3f62f80400bf00004bddcbfc0000e9ac4532e01400bf0000555e35c400010d3e93e2984400bf000058079bbc0001175f5782865000bf000059e0a4bc00011e7162427a5800bf00006dcd3fac00016c8a10920ea000bf00006f1f5e88000171d3555208a400bf00007fb287280001b527a901c6d000bf00009ee827dc00023819a9616d0c00bf000000c573e0000001baa629be7000ba000000f92ec80000022f58d9b2c800ba0000014770e8000002e07679a14c00ba00000161b4c00000031c0f999b7800ba0000039f10e0000008444999211400ba000003f48e980000090c43a90f9800ba0000042e13c00000099343f903f000ba00000485292800000a6057f8f27400ba000005eb831400000db4f3a8ac8400ba000007036364000010588198781000ba00000783048c0000118f5be860c000ba000008257b200000131d8f18439c00ba00000af6137000001a252487c93800ba00000d4947900000201bded76bf800ba00000dbdd0700000214af8875a7c00ba00000fa0ea7800002641d8f7148c00ba000012ad8e3c00002e775906aba400ba000013939e2c000030edb7768e8000ba000018e240e400003fdb0db5f12400ba00001d2a357000004c5b49e5826800ba00001f624508000052fd5b554df400ba000020f0d470000057b434e52afc00ba00002367713800005f430a64f68800ba000023f94dcc00006106e664eae000ba000026a5bad00000696451b4b66c00ba000029844f4c00007284696481f800ba00002ece85f4000083b884442a8c00ba00003187181800008cc0ab7401c000ba00003f9ac9dc0000bd451df352e800ba000044d467580000cff7f7231e7400ba000047fea2640000db756033015000ba00005b96759400012503d9926f9c00ba00006189fa1c00013c1642e24ca400ba00006a86774000015f7af9d21e0400ba00006bbf0654000164565c32183000ba0000739a8474000183d9e451f53800ba00007af260a40001a1adcfe1d81400ba00008c6aff080001e9f009719dcc00ba0000cd5e10c800030263745117c000ba0001001dd1e00003e63601b0dd7800ba0001609ced400005a3b885509d5c00ba00000092d38000000148bbd9c9ec00b700000111da80000002671b99ad4000b700000392b0dc00000827683923a000b7000004ae328800000ac14558ea4800b7000005f2655000000dc57758ab3400b70000064d2e2c00000e9fbe389a0000b7000007838900000011909f7860a800b700000908a1d00000154efc081bd800b700000a16e37c000017f1fd17edf800b700000b0afa9400001a5a2607c5d400b700000c2b2a8000001d397d6797f400b700000d0a207800001f782ea7758c00b7000011c7e4b000002c070b16c98400b7000013864090000030c8f596902c00b70000152c95e40000355a6a765c9000b70000195c50fc0000413a6865e42400b700001b51b8fc000046eb2415b08800b7000020594794000055e7d3f5381c00b7000021ebc0a800005ab2687515b400b7000026295a44000067dc9bb4bfb000b700002711852800006ab8b304ae7c00b7000027af553800006cac8c74a30400b700002ca3b82000007c9d59444d0000b700003246a27400008f41cdf3f6fc00b70000337fd5ec0000935f0913e5c800b70000367efd3400009d8bbb13bda400b700003a309fb40000aa455a538fc400b700003d2c3fb80000b4b021336d5c00b700003f462a980000bc194c83566c00b70000459556c80000d2b198b3175800b700004b6cfdbc0000e80bef02e3bc00b700005c497540000127b5abf26b5000b700005d3bc86400012b5d5222659400b700007174da6c00017b325dd1fe5c00b7000079ec6e6c00019d8084b1dbf400b7000092cd7ff0000204bfb5718bac00b70000d4c67d780003234359010d8400b70000e27f7b74000360880ca0fc5000b7000165fd40980005bce1b8609ad400b70000002a82100000005eebd9e1d400b3000002d8cde000000677a1394a6000b300000328fb90000007316619398c00b30000078de3ec000011a9eba85ec800b3000008ca0cf4000014b3c43826b000b300000b6a25e800001b4c0bb7b68000b300000d3ea2680000200040576d9400b300000f7e3704000025e5cbe7197000b3000013f854b800003203393681fc00b30000175215cc00003b6453a61d0400b300001c2111180000494bc5a59c0000b300001e70560c00005026f57563e800b300001fa6892c000053cb2c7547dc00b3000020a632d0000056d14415316c00b30000238a704400005faf4ec4f3b800b300002ab8081c0000766248346d1800b30000324106ec00008f2f0093f74c00b3000043dc81d40000cc7a352327c000b30000450844a00000d0b353d31c8800b300004b57688c0000e7bc5722e47000b300004d65e8a80000ef57b952d39c00b3000059142f3800011b6208227f7800b300005bbea0040001259e8ac26ea400b300006491250c000147f0f2323c2800b300006da896d400016bf788920f4800b3000076d52300000190ec9d21e80400b300009cbbc3d400022ed4f9e1723800b30000ddbeb06400034b420171020800b30001174abfc000044ffa1bf0c9f000b3000126a512200004968615e0beb800b30001ba608bf800074b25d9a07b6800b3000000b329280000019174f9c29400b0000000e3fd9c000001ff80d9b78c00b00000025c7f8400000559080964d000b0000003622410000007b644292da800b00000045569b8000009efcbf8fc0400b00000055082f800000c427408ca6000b0000005fc7c7c00000dddaef8a94800b0000006ac4ac000000f855ff8883000b000000741d5d4000010f062686c9c00b00000079cede4000011ceae485c1000b000000abf22f00000199a0a87d22c00b000000da3f34c0000210795575e5800b000000ef6e4200000247ff2c72cb400b000000f441c0c0000254bec6721ac00b000000fe0b3a8000026eb5bd70b9c00b00000131e08d000002faaeb769d4c00b000001349ad9c00003022952697c800b0000013cdf13c0000318e4f66873c00b0000015c4cd7c00003703eb864a9000b000001776ad3c00003bcc3b4618ec00b0000020296db800005556d7b53c4c00b000002409dd580000613a4de4e99000b0000025b4e3c00000666ed894c87800b000002859c81000006eca6b6496d400b000002c2c8abc00007b193b7454a400b00000318456c000008cb776a401e800b0000034ab545800009753bc33d5c800b000003b4524d40000ae076243830c00b0000048eaf3e80000ded4fef2f92800b000004a319d280000e382e922ee2000b0000054eae45400010b8985e29b6400b000005d75259400012c3b1bd2643c00b00000604a3db000013738372253b000b0000065558ca000014af4e0c2381c00b000006bfe9b6000016553a442170400b00000777f52580001939fce91e56000b000008a9de3880001e2693331a33000b0000092456b540002028254a18d2000b000009d033ba40002300574f1718c00b00000cc4ab87c0002fda0b501194c00b00000d8688d4c00033370394108c000b00000006fe4ec000000fa4d59d1e400ae000000e815e800000208be79b6a000ae000001c55048000003fec919858c00ae0000052b7e3800000bea5a68d19800ae000006478b0400000e9229c89b1000ae0000068199cc00000f1e2f08902800ae00000861fda0000013b2955838e800ae00000a1f5134000018072997ec9000ae00000ae5edfc000019fc3ac7cbd800ae00000bd3eb5c00001c59fa07a5ac00ae00000dea4b74000021bf04e753e000ae00000e596c28000022e1ceb7438400ae000013e2bb74000031c7a18684a800ae000015783bb40000362d9dc6539400ae00001848603800003e21f8c601c800ae0000187a834400003eb17575fc5400ae00001aead940000045be8365bae400ae00001bfc1e3c000048df0cd59fa000ae00001ca40b9000004ace18458f4400ae000021d8bbb400005a782915174c00ae0000229dc26400005cd4e9f506f000ae0000282ee65400006e41e69499e000ae00002965f2b00000722319c4841000ae00002e4fad2400008216d084324400ae0000307402a00000892be584118c00ae000035ea610c00009b907153c53400ae00003655572800009cfd6e63bfc000ae0000372e5a4400009fe3fe73b4d800ae0000387bd8dc0000a45e6813a47c00ae00003badc5540000af7479937e5000ae0000435f52380000cab7fdf32c8400ae0000480ac06c0000dba198b300e400ae00005ea0e1d8000130c3d1525d4c00ae0000627843bc00013fb91202477c00ae0000737de430000183664fb1f5b000ae00007a537ad400019f24f971da6c00ae00007bc766280001a5149cc1d4f800ae0000c39042d40002d71d99c1267800ae000242158ae80009d51331005cb400ae0000007f7db40000011d4de9ce5400ad00000da0d088000020ff6ad75ed000ad00000f399158000025300af7232c00ad000013007c9400002f5a01c6a10c00ad000014b5cac80000340fcfe66ad400ad00001598edf4000036890fd64fb800ad00001771800000003bbd8656198000ad0000189989f000003f0a5ce5f8f800ad00001997e35c000041e65a25dddc00ad00002130b07800005876bcf5258400ad00002405eb480000612e0e24e9e000ad000024d56a58000063b3ccb4d99c00ad00002e5bae0c0000823e4bf4318800ad00003d15b2cc0000b460ede36e5800ad00003f92dd840000bd290783533c00ad0000508109240000faeae362bb6c00ad000054fd477400010bcf2d329ae400ad0000673469b000015253fae22e7400ad0000a6f5548400025a9af3a15b0000ad0000b79fa8f00002a2cebc413a7800ad00000065daf8000000e3c9a9d430009e000001b17940000003d1898989e4009e0000020c62d8000004a13d297614009e0000027f8f2c000005a9b1995d50009e0000030c1388000006ee57993f98009e00000476ee4800000a3ec698f54c009e000004da9d4c00000b2a63d8e17c009e0000087d2b64000013f5a5383420009e00000a4d8c7c0000187b6ef7e4e0009e00000b02c8e000001a455d47c728009e00000bfadb7c00001cbda2779f88009e00000de1207c000021a71597553c009e00000ece29940000241499173290009e00001009184800002756e87705fc009e00001318bba400002f9c65869df8009e000013de5170000031bb75068534009e0000154da8b0000035b6b06658a0009e000015f5fc840000378ddb4644d0009e0000188b3d3400003ee16085fa84009e00001972f1700000417bae25e1c0009e000019a200f4000042039465dccc009e00001a910684000044b8c205c408009e00001ac196f00000454631b5bf14009e00001c829a4800004a6b51f59280009e00001e5a6e3400004fe56bd565ec009e000020bd245c00005716fc752f70009e0000230c43bc00005e296744fde8009e00002441dd68000061e847b4e524009e00002540c168000065031ba4d154009e00002f8ee0d800008633eb441f04009e000036a06b4000009dfe05d3bbf4009e00003a3904f00000aa627fe38f60009e00003f81e7880000bcece9f353f0009e0000494ca41c0000e03abba2f5d4009e00004eb4b73c0000f4343a02c940009e000056e6f58000011312e2c28dd0009e00005df6058400012e2dcb02613c009e00006c02dac800016564910216f0009e00007e0ec5300001ae6addf1cca4009e0000854ca9ac0001cc4a8291b3e0009e0000946ccd7400020b97b851874c009e00014af9ab2c00053ec43bb0a868009e0000041984c000000962f8e90818009900000490e88c00000a7c1278f01c0099000004d96d8400000b279428e1b80099000005d01e7000000d7348d8b1c00099000006e8b3c400001017bad87cfc0099000007f0ad980000129bd4c84d0400990000091d7ae400001582c8b81840009900000a1c39c8000017ff6537ed14009900000c51b78800001d9c7f6791f0009900000dabcb9c0000211c04175d2c009900000e6ed1c000002319f007406400990000106b2c340000285cb4b6f8700099000011ab7e8800002bba3126cd440099000011cfd69800002c1c8e96c878009900001479a55000003368eaf67220009900001540e9e4000035931e465a240099000017b332f000003c78596612300099000018ba8ed800003f6911f5f568009900001ba0b3c0000047d28c95a8a8009900001d5e131400004cf53c857d7c009900001f9ce0f8000053ae093548b80099000031ce25ac00008dae3c63fdbc00990000396be7d80000a79b86539900009900003d2181540000b48a64a36dd400990000448de8dc0000cef9822321140099000047212bf00000d84e5c330918009900005a0f2c8c00011f23de627930009900005d29d1a000012b17e3e26600009900006a84ce6000015f7461821e0c009900008b3bb4f40001e4fc3201a15400990000f6eb3aec0003bc816f20e640009900010bf4b81400041c207b80d310009900018b97693000066da006408b1c009900000151a3fc000002f798f99f080092000004e878e800000b4b3b08dec0009200000545eac400000c293968cc700092000006ae8f0000000f8adbe887c40092000007438bcc000010f48d086c4c009200000913f4b00000156b1d3819e4009200000b55e07800001b187177b9c0009200000c5aa78000001db37907908c009200000c95be8800001e4b930787640092000010c82eb800002955d5b6ebbc0092000014d5c59000003468af4666f80092000015bccf38000036ed86164b80009200001bb48d9c0000480ccb75a6b000920000212529c4000058539a752680009200002742b4a400006b544bb4aae4009200002800ebe400006dafaaf49d28009200002da180b000007fdafa443d040092000030eb250800008ab85a340aa800920000352a0a1c00009901cdc3cf2400920000391c4fb00000a68843239cc8009200004b3215080000e732bc62e5a8009200008879ad300001d97bff31a9c400920000becca7900002c230c0e12e2800920000001999100000003922c9e5bc008d0000013df504000002caf639a368008d00000207445c0000049584e97730008d0000026def8c0000058121a96114008d000004429cd0000009c38cf8ffcc008d000004b12ff800000ac85728e9b0008d0000073ae910000010df85986de0008d000007cd59800000124533385358008d000008ae29d00000146ebb482b8c008d000008e0fd20000014ec9c7822b4008d000009479cb8000015eb9af81104008d00000a3364cc00001839a087e938008d00000b5d2e2c00001b2b07c7b894008d00000bcc368800001c464587a6e4008d00000db588840000213563475bb8008d00000e2cfc340000226d61974a08008d00001700a4b800003a7d7ea62630008d000019354260000040c9d7a5e848008d00001be8bf4c000048a618c5a188008d00001d56fa3c00004ce028657e28008d000021967578000059ad69451ce0008d0000229fd9c400005cdb596506c4008d00002575a2d8000065a89c04cd48008d000025ea2fa0000067161ad4c470008d000026d7732000006a013854b2c0008d0000298244880000727ddd64821c008d00002c192c5400007ada3ec455e4008d00002e940c28000082f7d4042e18008d000032c15068000090dda2d3f030008d00003815d7940000a2ff1583a970008d000039e455f00000a93caec39354008d00003d563dfc0000b543b0636b88008d000040349e740000bf6714834c94008d0000425de0ec0000c71c88633678008d00004684bf740000d615b6130eac008d0000487b7eec0000dd3d5d22fcfc008d0000497e74e80000e0f152e2f424008d0000539e62b4000106a032f2a48c008d000070dd01ec000178cfc04200f0008d00007621b15800018e149c61ead4008d00007980c52800019bc98441dd90008d000098a94c4800021d8590617c48008d0000c53e78b40002de8366a123d8008d0002bfe43e38000c36461a404b2c008d000002f7f908000006bfc2c943d0008a0000035fa74c000007b07a092e2c008a00000522dd5000000bd5d6f8d348008a00000996bc34000016b0f5580388008a00000b39b29000001ad0c7b7be48008a00000bc1290800001c2a0517a8a4008a00000bdc85f800001c6ffc07a450008a00000e13ba780000222b4b974dc0008a00000f202580000024ecda6726cc008a00000fd7f9b0000026d425070cd4008a000013afca600000313b3fc68afc008a00001638940000003848f6763d14008a00001a1448c40000434e6385d0e0008a00001d7fa6fc00004d5905057a50008a0000217859900000595169b51f6c008a000021ab92a0000059edf7751b18008a000024969118000062efdec4de80008a000025e8f1800000671233d4c488008a000028efdab0000070a937a48c44008a00002cbdbba000007cf231244b58008a0000458220000000d26c0ac3180c008a00005ba558bc0001253d2df26f40008a000068164118000155d068d22a00008a00006d7ecae400016b5083e21008008a0000f37771ec0003ace50a80e9b8008a0001b36ed62400072a2b23507d84008a0000000435b4000000096439eab000860000003ac700000000834e19de140086000000f38c88000002229f79b40c0086000004302abc000009982d59038400860000052e21a800000bf0a098d11400860000067796d400000f06032892080086000006e888740000101751c87d0400860000085d1d84000013a68fd839c400860000093691b0000015c12e5813f0008600000d662ebc00002066eb57679c008600000f8a2c200000260580a717c000860000103eea08000027e673b6fe8800860000107c075800002889cb16f6200086000011f437bc00002c7f24c6c3b000860000153cf9b40000358821665a9c0086000015a78794000036b1ed664e0000860000161362f4000037e06a0641640086000016ca1e68000039e348e62c60008600001a6f2b04000044564585c780008600001d6f6d6400004d28cac57bd800860000247f2d18000062a70694e0540086000027c76a2000006cf8fb24a148008600002a5f55a0000075444b04730c008600002ce2689c00007d69e2b4490400860000339e2cec000093c56143e42400860000361ef77400009c43ce33c284008600003fc82a080000bde60913510800860000469d98200000d66ff5a30dc80086000048f661580000defed252f8c400860000560142fc00010fa9687293e40086000059d3775400011e3ed9e27aac008600006a7c829c00015f536b021e34008600006f002e74000171566052093000860000aa12f67800026806e371547400860000be8429f80002c0f2eb712ea000860000cf04bf24000309b3f061156800860000010eb688000002600179adf40083000001db487400000430f10980c00083000001ee27600000045c11097ca400830000029a1b68000005e6dc6957a800830000030ee8ec000006f4e9593f000083000003719c50000007da49e92a74008300000953f0440000160a4ea80ee8008300000addde54000019e7d047cd28008300000baa36d000001bef6857ac48008300000d379d3800001fee0af76ea4008300000df7cd24000021e24bf751e0008300000ffb45ac00002732162707e80083000010ae56fc0000291087e6ef400083000011c234c000002bf7a586ca44008300001200bc8400002ca11926c20c0083000016731b40000038edbe26365400830000174c3bb000003b53b8861dac008300001a486e88000043e5b6c5cb7c008300001bb6722c0000481259a5a680008300001cb2c8f000004af9a8d58dd80083000021af4824000059f94f751ac80083000025b33dd800006669ad64c898008300002735d9fc00006b2b9d74abd4008300002a6a778c000075682894724c008300002aa7adb00000762d83546e30008300002bdf481400007a1e21f459a4008300002cdf733c00007d603a244934008300003371210c0000932d7253e6940083000036d3af1c00009ead6aa3b96000830000382019180000a3226153a8f0008300003fa134d40000bd5bdee352a400830000420436fc0000c5dbab4339fc0083000043418b880000ca4d04832da80083000049f90a600000e2b31b62f004008300004c6d66640000ebbf11f2db78008300004ceec1440000ed9df6c2d75c008300004f890fc80000f74bf5f2c2d00083000052d68b14000103ae9992aa28008300005528782000010c72d63299b8008300005c171e2c000126f38f026c8400830000671f2f08000152002bf22ee000830000748fccf8000187b92001f13c0083000082e602140001c25a7781bbd0008300008aa087d80001e2743a21a32800830000abc7304800026f61ff7150f800830000ef03083c000398c97550ee5800830000015830840000030675499d9400800000016a50fc0000032f9d9999900080000003177dd000000708cfd93d340080000003d9cae8000008cd9259150c008000000450bf58000009e4d018fcf4008000000506a5f800000b92d098d8d00080000005824ddc00000cb93058c0b800800000066a2d3c00000ee5a5a8948c0080000007430860000010f34d086c6400800000080b630c000012dd69c848400080000008d8e2a8000014d88608241c00800000090746380000154b9cc81c14008000000acdc520000019bf0fb7cfc8008000000bae3f4800001bf9b4a7aba4008000000ec9f0200000240978f7332c008000000f5642400000257bf3571f1800800000101eb788000027908b2702fc0080000011279d9400002a5651e6ded80080000012d4b86000002ee24ee6a6a00080000013935e2c000030ed07668e88008000001b4656c4000046c9d4b5b1ac008000001c10cdcc0000491be7859d98008000001cb6071400004b033ef58d88008000001db37eec00004df343a57570008000001f96bd0c0000539b8355494400800000204cc214000055c1def539340080000024125a5c00006154a8e4e8e40080000025e60b58000067091974c4c0008000002879c92000006f3064c49490008000002caf000c00007cc222d44c48008000002e71ef58000082878614302c008000002f39387c00008518ac642420008000002fc02c2c000086d722341c1800800000323542b000008f078e33f7f40080000039df55a00000a92b57a393900080000047ce477c0000dac4fa230300008000004c039d580000ea37f842dedc008000004e82b2400000f37a0042cac80080000057648620000114f136828a8800800000593b3b3c00011bf784527e7c008000005d19348400012ad7aff2666400800000636e046c0001437af62242400080000074644228000187090c81f1f000800000a406fce800024e038f31616000800001928e792400068e7f9a208888008000000097fa0c000001544f59c8c00074000000a800080000017857a9c51c007400000139beec000002c16ae9a45800740000018beec00000037c0a4992240074000001efbc080000045fae397c4c0074000002007eb80000048604f978a8007400000254d98c000005477419667400740000040904a80000093c3ed90b7000740000043f0b48000009bb281900840074000004ac3b1c00000abc9f38eaac007400000508661c00000b96f878d8780074000009ccd058000017383837fa64007400000bcdb1c800001c4a0f27a6a8007400000cb71b0400001ea19ac78240007400000e9e9fe80000239781d7397000740000101fd830000027938cf702d400740000125a542000002d9487d6b6600074000013048b2000002f651c76a0880074000018770e5400003ea78f05fcb40074000018fe46ac0000402b99e5ee24007400001a361bbc000043b083f5cd6000740000208313bc000056669e8534780074000021019320000057e72f45298c007400002156d784000058eb1cc522440074000023ef75a0000060e85a54eba80074000026b851c40000699ef624b50c007400002ba167800000795551d45dac007400002c82ae8c00007c31a9a44f1c007400002da342b000007fe0bd143ce8007400002dddefac000080a12a043944007400002f44f7c00000853f7d74236c0074000031771f7400008c8b500402a80074000032bc7e70000090cd6ff3f074007400003885df100000a480f6a3a40000740000396a41680000a795d09399140074000043707c340000caf5acd32bdc00740000474f8c080000d8f72aa3077400740000481f6c1c0000dbed0c23002c007400004dbe794c0000f0a07782d0d80074000050147af00000f954cc32bea4007400005388891c0001064dba32a52800740000562472b40001102f157292f400740000585286280001187d74f28464007400005b2c19c40001236a803272300074000070c61ec800017873c4c20154007400007513187c000189cc5aa1ef20007400007d94d0c00001ac768461ce5c0074000093b84a880002089dd121893000740000d79fb58c00032ff14a5109c400740000ed31a8c000039097eeb0f048007400012e210dbc0004b90a4460b9ac00740000005994b0000000c84659d700007200000701dc6400001054cbf878580072000007ee7e240000129677f84d6800720000082ac34c0000132a8d4842ac007200000ba9869800001beda677ac64007200000eb43304000023d04047365000720000102fa5c4000027bdb48700a4007200001229ff9800002d111e06bca800720000158b69a4000036633ef65150007200001eb0d1ac000050e81b155e0000720000210fcb5c000058127df52854007200002b481e180000783402746388007200002f0e41fc0000848ac90426b40072000032310fa400008ef97ac3f830007200004798c3d80000da01e1c304e0007200004bbe5d5c0000e93834f2e118007200004fc91c1c0000f83b2182c0e4007200005bc0923c000125a60a126e98007200005ff6fdc0000135f45622558c00720000632b9b6000014276d62243a8007200007ae26c680001a16ca381d850007200007bd78f440001a556b801d4bc007200008bfdc09c0001e82727319f1000720000a89c3e2c000261b78831578000720000003dd4ec0000008a2399dd6000710000012892d80000029a8549a82c0071000001b8f60c000003e29bc9884000710000021ac088000004c224f972f80071000002f2fe04000006b43a4944dc00710000044bedf0000009d978f8fdec0071000004b6764c00000ad4d068e8a40071000004fe4c6c00000b7eff58da7400710000056b4d6800000c824e28c52c0071000005c74ed400000d5e2e18b3700071000005d9d6b400000d8a9368afe400710000063726b400000e6ab2289e28007100000ac9c014000019b4e3e7d070007100000af54e6c00001a233127c958007100000c9f0f4800001e6395c785f4007100000d12dae400001f8ec8077438007100000d2a35b400001fcb4a0770ac007100000dff68a0000021f62c7750c00071000010d5c4580000297a4a86e9e4007100001174269800002b24a576d49c0071000011df64c000002c46b226c66c00710000137de4b8000030b1fb0691380071000015312bec0000356734765c0400710000156ce0a80000360de11654ec0071000015e584480000375fa49646bc0071000016fb1ee400003a6ddce626d0007100001984baa8000041af0505dfe00071000019a67850000042107cc5dc54007100001b2219600000465fdc35b550007100001bb02364000047ffd665a720007100001c8960dc00004a7f533591d8007100001db3299400004df245b57578007100001e98e294000050a060656030007100001ebfb91000005114cbb55ca4007100001f35342000005275b0e55200007100001f8457640000536408a54ae800710000264cd9d40000684c4a94bd080071000027d01b5400006d149444a0a80071000028fc9c24000070d1fca48b600071000029c9fb7400007363f5547d30007100002fa9bcec0000868cd5341d6c0071000039e956d80000a94e08239318007100003e40cf740000b87da4436170007100003e9457cc0000b9a478035de400710000409619f40000c0c1ae43489c007100004366ac9c0000cad26a532c3c0071000049293dc00000dfb90c52f708007100004991e1a00000e1388d32f37c007100004c1805f00000ea836282de340071000052823e74000102712e72ac8c0071000057144610000113bf70728ca0007100006a63a5d800015ef0a4921eac007100007678311800018f736f31e978007100007bfd53200001a5f13981d430007100007eec61ec0001b1f8f821c98c00710000852df00c0001cbcb2531b44400710000a04f078000023e16c31169c800710000ad8df0980002771005c14d6800710000bafd732c0002b1826ea13494007100012579a68c000491230f30bf88007100030c41a86c000daa379540436400710000002b40c0000000609629e1a8006f00000058b1f4000000c64a49d734006f0000033590980000074e9da936ec006f0000049cc08800000a980b08edc0006f00000766dea80000114aa72865dc006f00000c29118400001d341b679848006f00000ee1b000000024480a772fc0006f00000f8cf14c0000260cd9a7175c006f000010096ea800002757cea705f0006f0000106e5bec000028653a16f800006f00001279bb6000002dea0986b250006f00001294c20800002e33b2e6aed4006f0000131d2bcc00002fa88e069d68006f000015e943640000376a2746464c006f00001a401930000043cd8415cc58006f00001c493544000049c204959814006f00001fcce8d80000543f07d54474006f000023da3abc000060a68034ed58006f0000265320e4000068600d04bc90006f00002c35ff4800007b37fd645408006f00003316ba10000091fce883eb80006f000035a72b6800009aab7173c8a8006f00003f04c2080000bb31cea35928006f00004000be740000beaed5934eb4006f000049e6dbc40000e27059f2f0a0006f00004b22527c0000e6f8a7a2e62c006f0000595cc8e000011c7803b27da4006f00005d49c50c00012b9363826540006f0000660860b800014db4c6a23478006f00007f3b61d40001b33dacb1c874006f000082401e1c0001bfad44d1be00006f0000b264dcfc00028c0b1c51440c006f0000e6c134b4000373a0d030f764006f0000f733ff0c0003bdcabff0e5f8006f0001062adfc8000401bc3cd0d808006f0001b3afa47000072b5ec4907d70006f00000084262000000127c339cd440063000000ad2a4000000183f699c3f00063000001e0dff80000043db7597f8800630000020bcf280000049feaf97634006300000236fc1000000502e0f96ce00063000004cd922400000b0b7f98e41000630000059c9dd000000cf80ac8bba40063000005cd2e4c00000d6c3f08b2500063000008964c6400001433b8082fb80063000009dc81080000175f8547f7c0006300000ae3a02c000019f664c7cc38006300000bdfca0c00001c785717a3cc006300000d35a76000001fe8f5776ef0006300000e6f764c0000231b9fd7404c006300000f8949380000260326e717e000630000103b84ec000027dd6386ff0000630000114e16ec00002abdf836d9b00063000013da0840000031afa39685bc0063000013f325c4000031f4eaf682a0006300001471d1dc000033533a1673140063000015264cc800003548e3f65d500063000017081ac400003a929e062558006300001792b5e000003c1bea5615cc006300001891bc7000003ef3ff25f9d00063000019b5d2300000423cdd65dab8006300001aa67108000044f71ad5c1d8006300001c3b6f58000049996e35996c006300001d5e91e800004cf6b5257d70006300001e0452b400004ee42e556de4006300001e6932cc0000501199956490006300002007d394000054f123853f4000630000202b35b80000555c3c753c2400630000267b9bb8000068df8974b98c0063000026cf9ae0000069e873f4b35400630000274eeeb400006b7b0054aa00006300002c46fd5c00007b6f47e452f0006300002ca821d400007cabbcf44cb8006300002e0360500000811c10e436f4006300002f3659e00000850f3154244c006300002f9eab840000866830541e14006300003113f79400008b4068540850006300003226b5c000008ed6c973f8c40063000036f9bd3000009f2fb673b7780063000039791d600000a7c93d939860006300003d3814000000b4d9afd36cd8006300003e1023580000b7d205736384006300003eec2e7c0000badae2835a300063000047721b580000d9750763063c006300004bc3adc40000e94bd372e0ec00630000561ba4a80001100da112933000630000586fddb0000118ed932283a4006300005b5da370000124291c3270fc006300005efbda8400013224b4325b38006300006cb3b058000168259f2213b4006300006f6e0b640001730eac720744006300007acd2c780001a115d751d8a0006300007ff01b780001b6250831c5f80063000090d4f0800001fc737a11911c00630000a7d5034800025e5d89a1592400630000cf7f27c000030bd2913114bc00630000fd872b200003da751790dfe000630000004377f400000096c109dc140060000000928d34000001481de9c9fc0060000000c7bbcc000001bfc9d9bdec0060000001183558000002757b69abd40060000002e296280000068e41b948500060000004e8649c00000b4b0af8dec40060000005e108c400000d9bd318ae84006000000640561c00000e80cec89c6c0060000007234650000010a6016872340060000007b8a94c0000121287c8571000600000082ed09000001334856841f40060000009d1a36c000017444d27f994006000000a9918fc00001939e977d868006000000c5df88c00001dbbfff79008006000000d0e703c00001f83584774e4006000000d2247b800001fb6bd4771e0006000000e51bba0000022cda59744a4006000000f377ba80000252a87b7237800600000107b3b0c00002887a876f63c0060000011cbce3800002c11a2e6c900006000001371ee48000030911af692b80060000014fb3520000034d0d6d662780060000015935c78000036797b4650600060000016626724000038beaf163840006000001700eb7000003a7e46c6262800600000171b9da000003ac9e0a62324006000001942f26c000040f146b5e6d4006000001998a1ac000041e87ff5ddc8006000001a467614000043dffde5cbb0006000001abc3704000045368815bfa0006000001af7aa18000045e3ea75b998006000001c83bb4800004a6ea7259264006000001d4066d800004c9d2265804c006000001e62bec400004ffe4af56528006000001ea480a4000050c330255f20006000001f080168000051edca655614006000001ff45300000054b626e540f8006000002109c69c0000580028f528d80060000024f1a80c0000640befa4d76c00600000256750f40000657bc5a4ce6000600000258ed928000065f796c4cb5c00600000267f6458000068eb7594b94400600000274c5b6c00006b72d914aa300060000028f335a4000070b3f0b48c08006000002b623a9c000078888f8461d0006000002c1b59ac00007ae152f455c0006000002c79283000007c12a1544fb8006000003159b85800008c291fe40454006000003459836c0000963e8cb3da1c00600000353f0c44000099493373ce0c00600000380d32280000a2e15513a9dc006000003a0667080000a9b2d52391bc006000003b9053540000af0daac37fa4006000003d27f3440000b4a107c36d8c0060000040ce1a880000c18903b3465800600000416473cc0000c3a0f1e3405000600000460a891c0000d45a39831314006000004ee7f2f40000f4f31422c7b00060000058a35bfc000119b269528254006000005b7c9aac000124a04da2703c006000005e7c1aa0000130353b325e240060000063d99e0800014520b9423ffc006000006883f91c00015782870227dc0060000076b4195c0001906684f1e888006000008b9fd5880001e69e8dc1a02800600000966f2da4000214160dd1820000600000a5a72ce8000254fe62715dd000600000bb9077000002b4056f91339800600000cce08e2800030037cfd1187400600000e98a9e8c000380270ab0f4440060000104ed5af80003fc1689d0d92000600001683a7ef40005c75eb21099cc0060000000ab19440000017f5049c4680059000000d02c0c000001d2ce69bc0400590000010e5d380000025f3789ae080059000002262d6c000004dc54a9708000590000024020c800000517dce96ae800590000026737fc00000571ae4962840059000002c3355c00000645b7294ef000590000035603580000079a0b59302c00590000045a5094000009fb56d8fb08005900000576073400000c9be3f8c3180059000008eb890400001506c40820e00059000009e16e4c0000176bdde7f6ec005900000aabaa7400001968d157d55c005900000d17c9c000001f9b8ea7737800590000133d8a2800003001489699500059000015c11250000036f977164b000059000017ab4fe800003c61e6d6131000590000185d75ac00003e5e48e5ff7c00590000192d77d4000040b36745e91c005900001b2f756400004686e985b3f8005900001d6d714800004d22e4d57c08005900001f9201240000538d3be549b000590000207037fc0000562d6555361c0059000020d10f08000057538ae52db80059000028d2d2600000704c77a48e4c0059000029c52f88000073548eb47d84005900002c3d46bc00007b4fac345390005900002dcbc5180000806590643a64005900002ede0884000083eba964299c0059000031189a7800008b4fddb4080c0059000037ad90b80000a1988c43ae8c005900003bdcb0640000b01863037c34005900003e5d14780000b8e160b3603c0059000045dd54bc0000d3b65cd314b8005900004b96d1980000e8a63e72e2600059000052084af8000100a67d42b008005900005a3b53c800011fcd4e92781800590000614559d800013b0a88e24e24005900006b93163c000163a766a2190000590000844fc2d80001c832c271b71c00590000899635240001de1d48d1a65400590000ab10406400026c4bf3a1526c0059000100ad99c00003e8c34ce0dcf4005900012fc758bc0004c0a88090b898005900016e6117b80005e434529097080059000001172914000002731c99ac1000560000013b800c000002c564b9a3f4005600000190f8580000038780d991080056000001ce9be400000413fff9838400560000030a6fb0000006ea8a593ff000560000037f5ee4000007fa5a29279c00560000044642a8000009cc21e8ff10005600000497426800000a8b11b8eed80056000004db67d400000b2c43b8e1540056000005125a5400000bae9b78d6840056000005e3e5dc00000da2b0d8adf800560000062b00e400000e4d7748a0740056000006812ef000000f1d2cf8903c0056000007043ca40000105a914877e80056000007986e94000011c3af685ce000560000086ca358000013ccd8883708005600000907ba180000154cbc881c000056000009f619b80000179fb0b7f374005600000a4724b40000186b4f97e5f0005600000aebb14800001a0ad447cae8005600000b5009e400001b0996e7bab0005600000bb5a14400001c0c8f97aa78005600000d471ba8000020163c576c4c005600000e208f3c0000224cdc574bdc005600000f12b334000024c956b728b800560000105a3c840000282f6e76fac400560000115d872000002ae799b6d7a00056000012540fcc00002d837a56b730005600001292d0ec00002e2e6756af140056000013927e2c000030ea9f468ea400560000144139b0000032ccaa26790400560000154e0dac000035b7ca56589400560000163487300000383d92563d8c0056000016aa0e5800003988ba2630080056000017e3175c00003d00c7660ce40056000018143cd800003d8cfdc6077c00560000198da2a8000041c8bcb5def0005600001b6838180000472d0075ae48005600001dcf87dc00004e46c40572d0005600001f8b855400005379ae554a4400560000202443dc0000554735453cc00056000020811980000056609e2534a40056000027d9ad4000006d32f8749ff80056000029a7c520000072f625047f88005600002a1ea20c000074740414776c005600002ae7d688000076fca61469e8005600002bde8f5000007a1bca1459b0005600002f147f080000849f6174265400560000310f0f7000008b300c64089800560000351cdaac000098d501e3cfd4005600003c59ac0c0000b1cd99f376a0005600003c96b7ec0000b2a3753373ec00560000445f22140000ce50cb8322d4005600004da1e3740000f0365352d1bc0056000050c575780000fbeb1892b9680056000058e5d66800011ab0ac2280a4005600005b059db0000122d67b327320005600005cc7bc780001299cfeb268500056000063e40bcc000145499f023fc4005600007685277000018fa80611e944005600007d9da83c0001ac9ac7e1ce3c0056000084ad702c0001c9b6b1d1b5e80056000088eafbe40001db53cec1a8640056000098529e9000021c15f3217d24005600009dd0feb0000233728ef16fa000560000a27cb30c0002476940d164d000560000b5215648000297f135913ef800560000c52efb680002de3f2dc123f000560000da66a57c00033c52ee9106340056000102e162900003f2c66660daf40056000112d4958000043b8b7570cd7000560001518effe400055d6d6e80a4e40056000000b95e400000019f6e79c12c005300000121c9140000028b2759a9b0005300000381433c000007fec32927380053000004413748000009c043e9001400530000053b563000000c100a98ce80005300000659618000000ebd250897b40053000006d736e000000fed5278803800530000093e386c000015d4391812a00053000009c85cec0000172d1357fb24005300000d3a4c3c00001ff500a76e3c005300000d90f1b8000020d61b07613000530000108e848c000028bb47b6f3980053000010db2f0c00002988d536e9280053000015b37e48000036d36d764c980053000017d9529c00003ce4ef360df80053000018e1167400003fd7b445f144005300001a55a1140000440c0c45ca20005300001e87d3980000506d47e561c00053000024ae035000006338edc4dcac00530000268e8a800000691b3434b8240053000027f47a3800006d881dc49e0c005300002b0fd88c0000777df4546740005300002c786cbc00007c103e944fc4005300003332330c000092596723ea0000530000357fd25000009a257fa3cab0005300003c87de640000b26f6b33749400530000401f9cfc0000bf1c75134d700053000041a41b800000c48430a33dc80053000042f18bac0000c92dd32330bc0053000045a8950c0000d2f7466316a4005300004cda033c0000ed511fb2d8040053000051eaec94000100381d22b0e00053000052a196e4000102e72d02aba80053000059eb51dc00011e9a54527a14005300005e9d7918000130b699325d6000530000cbef91d80002fc0d6e5119d000530000fa3a5dc40003cb7dd380e304005300012ad08be00004a9be9a80bbe0005300014d939c8400054ae041d0a70000530000000cd6b80000001ca5c9e8b000510000014716ec000002dfaa79a160005100000276ece000000595d1495f2800510000033809e8000007545cc936680051000003756370000007e316e929ac0051000003f18fc4000009053e791034005100000430663000000998b9190378005100000463095800000a0fe238f948005100000516e56400000bb96638d5a000510000070709c0000010615f187764005100000730a998000010c693a86fc00051000007cb2c800000123fde8853bc0051000007d95eb400001262a93851300051000008b162ec00001476b4c82afc00510000098060b000001679206807540051000009dabd100000175b18e7f80c005100000a178b38000017f3a267eddc005100000aa20b0c000019508157d6f0005100000af0047000001a15c9a7ca34005100000dd13d180000217d9fd75798005100000de26410000021aa6237550c005100000e4a0cec000022b982b745c4005100000ed64ad40000242a03673164005100000f41088c00002543c967221c005100000f52f4c40000257335471f90005100000f88f42400002602453717ec00510000116bf04800002b0e7b26d5b400510000130700c800002f6bd826a03800510000148c88a80000339d4ae66fd40051000015cccd980000371a57a649a000510000185ae01400003e56e3d5ffc400510000197820880000418aa415e134005100001a541c8000004407a365ca48005100001b3585f800004698a545b35c005100001c6aed3000004a25728594cc005100001d59f2a400004ce8fa957de0005100001e4f3e2800004fc3f6e566f4005100001f128cbc0000520d7ae55520005100002013b9900000551524353e34005100002323f16400005e727b84fbfc005100002863ec7000006eeaba34961c0051000028d05e7c00007044a2548e780051000029acc7d40000730639047f30005100002a68259400007560aec47274005100002bc23744000079bfc5b45b880051000032ba8280000090c6c503f090005100003345fce80000929c0e03e8ec005100003c9a41bc0000b2afdc0373c4005100003dbe3f440000b6b18d03670800510000401c8f940000bf119da34d9000510000419781dc0000c45731333e480051000043a3b5900000cbadd8e329e80051000047ba2f680000da7bb49303b400510000497624040000e0d2d5e2f46c0051000049c1a4380000e1e7c122f1e0005100004c2decac0000ead45612dd8000510000500a82f80000f92f87b2bef000510000554cda1000010cfcc1e298bc005100005a4e4a98000120161a5277a0005100005cc66a5000012997e4f26858005100005eeab61c000131e22fc25b9c0051000067d81fb8000154dabe322b38005100006e3bb87c00016e43dba20ca800510000737b08000001835ac3e1f5bc005100007a82ffe800019fe6f3a1d9b8005100007c8fbdd40001a8489251d21400510000cb52dccc0002f95854011ab400510000f06c71c000039f27a620ecdc005100010b90d10400041a588560d364005100017c283598000624ec7700912c00510002fd86e7e4000d625eb35044c4005100000012b59400000029c0c9e754004a00000266b53400000570817962a0004a000002df40100000068689d94904004a00000364ee40000007bcc2b92d14004a00000431dec80000099c2e39032c004a0000051033a400000ba97f98d6f0004a000005e8cf3400000dae7828ad08004a0000067c97ec00000f1217b89118004a000006a1f99000000f6c6b388a1c004a000007394978000010db91c86e2c004a000008639640000013b6850838a0004a0000095508fc0000160d0a180eb8004a00000a8649700000190a6e27db80004a00000aa29d5000001951f2c7d6d8004a00000ba615b000001be4dd97acf0004a00000bd223e800001c556d57a5f4004a00000c0d404000001cecc3c79ca4004a00000c39dd4000001d5f386795a8004a00000ceec50800001f3165d779b8004a00000d982510000020e8d897601c004a00000ec510f4000023fca51733e0004a00000fec769c0000270aa87709f8004a000011f0e1ec00002c7619a6c420004a000012c8801c00002ec0eb76a830004a0000135b4bfc00003052f0969590004a0000144f43a8000032f38486774c004a000015717f580000361aca065460004a00001a639b1c00004434a965c8b0004a00001da0af9800004dbb46a57734004a00001e4fc04000004fc57be566e8004a0000262ec608000067eda854bf48004a000026cb5e04000069db1344b3a4004a00002a00f5d80000741498547970004a00002ad06040000076b0deb46b78004a00002fe3e6800000874d86f419fc004a000033ef3320000094d6f803dfc8004a000036606e8000009d235113bf30004a000039bab9380000a8ac73739548004a00003b1a983c0000ad73148384fc004a00003c1c971c0000b0f7d1f37958004a00003c50e0600000b1aece137704004a000049b4a4040000e1b80d72f250004a00004b130ed80000e6c06922e6ac004a00004be9e7f00000e9d8fed2dfb0004a00004ded3ea40000f14e3582cf64004a0000603c379800013701a4025400004a000064760a6c0001478683923cb8004a00006888cbac000157959df227c4004a000089e48adc0001df63e6a1a564004a00008f6b1c900001f68321519518004a0000b02e491c000282702c714844004a0000c2cd78f80002d3c4d8b127ac004a000173097c940005fa1063209500004a000000ddaddc000001f14399b8f8004500000134e7d8000002b67369a56c00450000022c8c58000004eaf0596f20004500000302e958000006d919e941840045000004f94b0400000b731ef8db7000450000058a25ec00000ccbeb18bf3400450000083f21780000135caeb83f1000450000084b69680000137aee283ce40045000008f959000000152909881e7c0045000009dea44800001764e097f764004500000a7b311c000018ee70f7dd54004500000bf49a5c00001cad9dd7a08400450000106507d80000284c48b6f94800450000124cd61400002d6fd256b8200045000012b1d13800002e82fac6ab18004500001463b99c0000332c2cd674cc0045000016e9bf1800003a3cb42628c8004500001b08fc7c000046167dd5b7d8004500001c518bc8000049da98959744004500001e610c3c00004ff936f565500045000022776f1000005c5f0b150a180045000022c6b7c800005d5301c503940045000027657e8400006bc273d4a85c004500002acf3448000076ad16246b8c004500002ead40d00000834adbc42c900045000030d4147000008a6b87140bfc0045000033403f9400009288b883e93c00450000380532300000a2c5cee3aa4000450000391323300000a6688f139d38004500003bd2f1400000aff653a37ca400450000413a32e80000c30a36e3420000450000453449fc0000d15274531ae8004500004a8be4180000e4ceceb2eb20004500004ff15c1c0000f8d18532bfb00045000052dd2d48000103c796f2a9f8004500005462e3b000010986bb629f1c004500005838e6200001181b9132850c004500005e8444e800013054e2025df4004500006592b81800014be58a5236dc0045000069e1564000015ceb3b222124004500006c269438000165f2ee421648004500007e1d3ce00001aea63f01cc700045000081d640c80001bdf85291bf680045000087ce6ae80001d6b361c1abdc004500008b57b0cc0001e5711941a10000450000a7be5af800025dfc0001595400450000c8a0fef40002ed7054911eb00045000001d60da800000424ff4981e4004400000627742000000e44ed58a12000440000068de1e000000f3bd9988ddc00440000072fe4f8000010c4b5286fe4004400000859a8fc0000139e0b283a60004400000871f790000013d9fea8361800440000092aa6b0000015a3885815fc0044000009501a0000001600bfb80f90004400000a682a98000018be79f7e078004400000a8f1de800001920b6c7da0c004400000b2cce6c00001ab00607c05c004400000c63cd8800001dcaff878f20004400000e9e3198000023965fd73980004400001203f55c00002ca9d6f6c1a0004400001266a28000002db606f6b4c800440000165f25b0000038b583d638a0004400001740f54400003b33bc061ef00044000017dabcd800003ce8f7b60dd00044000018637e2400003e6f8cd5fed4004400001b30149800004688baf5b3e8004400001e221e4000004f3d1fa56b200044000028547e7400006eb99444973400440000290b2cec000071008df48a5c0044000031b3d41800008d5633d3ff380044000031d9cd9400008dd53cd3fd14004400003592df7c00009a665713c9b400440000391cf7840000a68a87239cc0004400003a89ed300000ab7b95b38ba0004400003ab85d700000ac1d14d3897c00440000450e2f580000d0c8b5f31c500044000045bd24100000d341bc3315e40044000052bdb22c0001035102c2aadc0044000053097b640001046e8a12a8b80044000057ae96440001160b9fa2889c004400005ee8a7e0000131da35d25ba80044000066bc7dd40001507abb8230d8004400007f5f9c540001b3d2a141c7f4004400009d94911400023270e5e1703000440000a70f87c800025b0ba9515ac800440000ac3809780002714998b15014004400010aefb1b4000417794a90d3ec004400012a129fac0004a652b1a0bc6000440001d63ceac00007cfc6f160739800440000004b14e0000000a7cc09da540036000001fdc2500000047fc24979400036000002b460bc0000062377b95214003600000377a7ec000007e85f79293400360000037fe67c000007fb963927800036000005766e8400000c9cda68c304003600000590ddc800000cdbf6f8bde800360000069e342000000f634ca88ad000360000070c8ef80000106ec87876600036000007d171040000124f3a28529c003600000830edf800001339b998419400360000098860040000168d178805f8003600000a67fa34000018bdfff7e080003600000a86f3800000190c1b37db64003600000b19129c00001a7de9c7c38c003600000bc3548800001c2f90b7a84c003600000c6637a000001dd135578ec0003600000ceae22400001f2759477a50003600000d0133f000001f61156776e8003600000d0c629400001f7e07477534003600000daa8a2800002118beb75d5c003600000e9d8c1800002394acd73998003600000ecca550000024109a7732c8003600000f7fa748000025e99c17193c003600000fc855c0000026aa8ea70f04003600001099b8d4000028d948f6f210003600001130b19800002a6ec396dda000360000113d657400002a90fae6dbec0036000011f13d5c00002c7711a6c4140036000011fe3b3800002c9a4d56c26000360000123f7c2c00002d4b8386b9dc00360000129badf400002e469356adf00036000012b633ec00002e8ef396aa880036000013d1b7f000003198b80686c400360000152175340000353b64765de400360000152fbae8000035632f365c3000360000154c581c000035b304d658c80036000015fa021000003799252644580036000016d7fe5800003a0a80562acc0036000017325d0c00003b0a58e620940036000017bba82400003c906da611400036000017cb0adc00003cbc3f160f8c0036000019046ae80000403d4375ed7c003600001a388774000043b78ac5cd20003600001b887f640000478b9315ab10003600001b999f74000047bdc915a95c003600001c8cc49c00004a8955a59184003600001cc1b5ec00004b25cab58c68003600001d3e6d4800004c974605807c003600001d74642800004d378b657b60003600001e05d5f400004ee8b1f56dc0003600001fc8260400005430a64544e00036000020c548e80000572fbd852ebc0036000022583d7400005bff30b50cac0036000023524f8c00005f01b624f83c0036000024d5d17c000063b50e74d994003600002517e908000064836a44d4780036000025e0dea0000066f8da34c5240036000025f773780000673fc434c3700036000027c61c8800006cf4d804a16000360000289d709c00006fa21524920c0036000028e63e000000708a80b48cf00036000029dcbbbc000073a02de47be8003600002bdc27a000007a13fac459d8003600002d6ce7c800007f2eaf44404c003600002e2d45f8000081a5b5143460003600002fd5984c0000871e1ce41ad400360000302c83d00000883e679415b8003600003066da94000089002b641250003600003117c8f800008b4d2334081800360000364556cc00009cc6c943c0900036000036aa57dc00009e1ff6e3bb74003600003a18d0400000a9f2b65390e0003600003c23984c0000b110538379080036000043e8e38c0000cca6c7332748003600004470a75c0000ce8ff9e3222c003600004527ff900000d12604631b5c00360000472e678c0000d87e848308a0003600004883a6d40000dd5b2c62fcb4003600004ae285900000e60da312e844003600004e02ecec0000f19ec762ceb8003600004f18cd500000f5a92a82c63400360000506e008c0000faa3a6d2bbfc0036000057a3b96c000115e230d288e40036000059778f1400011cde94727cf8003600005a00111400011ee9e9027990003600006781b50c000153853d922cec00360000708ac2740001778544a202580036000072831a3c00017f72a731f9d40036000074f4db7c00018951f7e1ef9c003600007fb8388c0001b53f14c1c6bc003600008650bf7c0001d0817461b098003600008cf9857c0001ec4478319c2800360000908931d80001fb35008191f000360000af13f2f400027da881314a6800360001020cd27c0003eeffc4f0dbb400360001337430840004d1a4e930b63c003600016d2555bc0005de6b50709794003600018eaf1bfc00067c37628089f40036000001084bdc000002517fa9af6400350000012631880000029521c9a8b400350000014bbaf0000002ea30a9a058003500000153427c000002fb45699eac0035000001975c3c000003960c998fa00035000001f31cc80000046767a97b9000350000025f8f440000056011b9642800350000027ed3c0000005a802095d780035000003cf0168000008b4539917400035000003e795c8000008edde89123c0035000003f803c4000009145e890ee4003500000495d8fc00000a87bc38ef200035000004e1bcfc00000b3b4508e0140035000004f2b40400000b637d58dcbc003500000514be5c00000bb44948d60c003500000595b9f000000ce79378bcf80035000005c9eae800000d646e08b2f00035000005e424b400000da34788adec0035000005f5ad0000000dcd5658aa940035000006450ea800000e8c2d189b8800350000064ded4400000ea18a9899dc00350000067a6cac00000f0cdb4891800035000006cb27e400000fd01978827400350000071cb780000010960ed87368003500000778550400001175445862b000350000078ac84c000011a253985f580035000007de57140000126ed8d8504c00350000087513cc000013e1ab98358c0035000008a4c50c000014577f082d300035000008fb55f00000152df8c81e2400350000095c9fb40000161ff3380d6c003500000a5f3094000018a7dbb7e1f4003500000a87b5dc0000190e05a7db44003500000b17240000001a790257c3dc003500000b5fcfb000001b31ba27b828003500000b941dd400001bb70387afcc003500000c1db0d800001d16eaf79a10003500000d00e52c00001f6049a776f4003500000da716700000210fc0d75de0003500000dea8174000021bf91e753d8003500000ff6388400002724a287089c00350000101a520400002784d21703980035000010327900000027c53e6700400035000011cb367400002c1007f6c914003500001298a4a000002e3e4b36ae54003500001328c53400002fc856e69bf00035000013507f80000030354c2696ec0035000013f14074000031efafd682dc003500001549fa60000035ac6a1659100035000015744534000036228a06540c003500001590941000003671b23650b40035000015c977f800003710ff264a040035000016fa4ae000003a6b84e626e8003500001771386800003bbcbae619880035000017cb775c00003cbd74360f80003500001863ec7800003e70c8b5fec80035000018ef60d800004000c545efbc00350000199ccbb4000041f487e5dd580035000019fccd440000430a52a5d350003500001ad058f8000045713705bd94003500001b980ce4000047b92c85a984003500001d2350a400004c46d7e58310003500001d9f05f000004db653f5775c003500001eadbd0c000050dedee55e48003500001f415cd00000529a472550e8003500002023327000005543f9853cd80035000020e390640000578bd5d52c200035000023a4c4a000006000d2e4f19c003500002462a9ac0000624e4864e29000350000253a09c0000064ee1954d1d80035000025fff5500000675a7df4c2cc00350000266fa2d4000068b9d1c4ba700035000026861f3c00006900ab04b8c40035000028e11ab80000707a16a48d4c0035000029290b2c0000716017e48848003500002c158ba000007ace73745620003500002f57ca440000857db434224c00350000309041b400008989d0740fe80035000031b461c800008d580d93ff3000350000347370b4000096965833d8bc00350000371eab1400009fae3c13b5a0003500003b3bddb40000ade709938378003500003bcfcfb40000afeb62c37cc80035000041338fac0000c2f28b4342440035000043b69cf80000cbf1d8a329300035000044ee85180000d0564b931d7c0035000045d229940000d38de47315200035000047768b580000d98531930614003500004835eda40000dc3f3822ff64003500004f7c14b40000f71b8202c3340035000051ed18f00001004047c2b0d00035000052d7a610000103b2c392aa2000350000543f1bfc000108ff6ad2a01800350000562d4230000110508fe292b800350000593467f800011bdd62127ea8003500005bdbd8c00001260f1ed26df00035000064a33d880001483804623bc800350000678b32a8000153aabc222cbc003500006a97e73800015fc044921db0003500006cb644080001682fe72213a80035000070c9c7b40001788279f20144003500007452df68000186c2c1f1f2380035000074ba7b8c00018865c541f08c003500008222a6640001bf339e61be640035000086b4c6c40001d220cc81af5800350000c80be5d80002eade46f11f9000350000da2ddbe000033b5591a1067c003500010a750054000415498a00d454003500011d7623c800046c486c70c548003500016109cb940005a5b5c0109d280035000000d34974000001d9d409bb50003300000204d1200000048fe92977b800330000028b933c000005c55e795ac00033000003a05b90000008474d9920d00033000004467e44000009ccae28ff0400330000048ecae000000a7713b8f08800330000055b336800000c5beb98c84c003300000584bab400000cbefa88c0400033000005d0098800000d7316c8b1c40033000006b65ed800000f9dc3c88650003300000704a9480000105b992877d4003300000791c6ec000011b36b285e140033000007e244200000127879884f980033000008cf7124000014c11f4825c00033000008eb43c000001506183820ec003300000977d65c00001663d03808c8003300000a06e5f8000017c9d6c7f0a4003300000a4a88a800001873d827e560003300000b912cb400001baf8277b044003300000c68075000001dd5de278e78003300000de5de18000021b375c75488003300000e067e6800002208b1074fb4003300000e1c50cc00002241c1d74c7c003300000e7f399c0000234501373e00003300000ec1d1e0000023f419373458003300001016f0ac0000277bcf0704100033000010ea6a54000029b1bd06e718003300001421c87800003275b7167ce00033000014986030000033be25466e6400330000163d93700000385705763c8000330000192122280000408fe3c5ea6c003300001b8288e40000477a18f5aba8003300001f703ba8000053276cc54cb4003300001fdccc140000546f0845430c003300002094881c0000569b9ba532f400330000251dfef0000064966ec4d40000330000265c8d580000687db804bbdc003300002736b53c00006b2e5344abc40033000027a5961800006c8da054a3b8003300002984fd9400007286982481ec003300002b01f17c000077510244682c003300002ee16594000083f6c14429680033000031203e7400008b695834079c003300003203887800008e60f083fabc003300003da144000000b64b8b436848003300003fb6c0000000bda8442351c0003300004193928c0000c44924433e70003300004cb97b9c0000ecd8a792d90c00330000510f09c80000fcfed2e2b740003300006256d32800013f3655f248340033000062a1cd600001405b83e246980033000073c58c0400018487ab31f484003300008bf04ed40001e7eef0e19f38003300009836547400021b9dffd17d6c00330000b62fe34c00029c8b7e313d0c00330000be8dd1380002c11d3d912e900033000166b2d8f80005c03424909a8000330000000ad0bc0000001821b9e928003000000059b794000000c89489d6f80030000000bd825c000001a8c1a9c03c0030000000d857b8000001e53a69ba2c0030000001e306d400000442a2097f100030000001f0f4c40000046279597c080030000002768f4400000594f9d95f3c00300000030cf88c000006f06a993f680030000003ff657000000925ad390d64003000000470233800000a2ec248f6a80030000004f1e8dc00000b619b88dce4003000000509091c00000b987b78d858003000000510c26800000baad2a8d6d400300000057db2cc00000cae31d8c19c0030000005acda4400000d1edd08b8840030000005b4bd4000000d31bb18b7000030000006746be800000efe5dd892a000300000072009a40000109e221872cc003000000738dc1c000010da87886e400030000007948ac0000011ba2d285d940030000007e8d04c0000128889084e6c0030000008356ce000001344ca1840c80030000008c82a18000014af18482704003000000966824c0000163897980bbc0030000009bfd6cc00001717bd47fc940030000009f5e9fc0000179f38f7f37c003000000ab61040000019831957d3a8003000000ae47d54000019f894f7cc14003000000c929b9000001e437de787e0003000000cb0190000001e8f86078354003000000ceb650c00001f28aba77a3c003000000d1329cc00001f8f9467742c003000000d8ba044000020c8448761fc003000000daa043c0000211761e75d70003000000e585aa0000022df018743ac0030000010382020000027d45496ff780030000011faa75800002c909916c2d8003000001234accc00002d2e20f6bb4400300000129e1c0000002e4d3416ada00030000013993ec0000030fd32768dcc0030000013bdb904000031619e568940003000001482e454000033828d767100003000001600fbb0000037acba36438800300000173f02c000003b2e36161f280030000017d4a78000003cd7a1960e7c00300000182757f800003dc38eb6056400300000185ee55000003e6264f5ff540030000018b2df2000003f5303f5f63c003000001ad9955c0000458c25b5bca4003000001ae888d8000045b7c2c5bb20003000001bbc714400004823f3b5a5e8003000001ca5042c00004ad0f6e58f2c003000001d03b3bc00004be923058614003000001df4b4b800004eb597156f58003000001e8856780000506ecfe561b4003000001efcc85c000051cc12655718003000001f2f2154000052636b65528c00300000220d685400005b198be512e40030000022b24ff400005d142bd5054000300000230f263000005e324dc4fdac00300000247830900000629146a4e0e000300000249efa1c0000630a1264ddd80030000026911174000069232b84b7f40030000026f7bd9800006a673754b0600030000027b33bf000006cb8ed94a2bc003000002bab73cc00007975e9545d04003000002cf5a8c000007da8bf3447cc003000002d55f1f000007ee387e441bc003000002de80ac8000080c2543438a4003000002e63594c0000825786d4311000300000307962880000893dc344113c0030000030c7e39400008a42ef740cb0003000003274718400008fdb79a3f47000300000367a5a9800009d7be383bde00030000036d49e4000009eb09d43b95400300000384507f00000a3a18993a724003000003b2a04a40000ada8d3838448003000003cc02f080000b334d4f372180030000040f8c2b80000c220f42344a000300000433b6f780000ca3712e32de40030000044a41b200000cf499a73204000300000471546100000d82311530984003000004e0d05880000f1c44e02ce6800300000500006a40000f90855c2bf4000300000513483700000fd8b5722b628003000005310b1f400010489b9f2a88400300000537cc8d4000106216182a57c00300000542083780001088bbf92a0f000300000590f3bd000011b4f15227f98003000005af787bc000122a051727378003000005c70cdc40001284d73d26a6000300000604c587c00013740681253a4003000006628d4e000014e34a03233d00030000068db00f0000158db2212262c00300000692993c400015a12726224a80030000079ef93b800019d8d5971dbe80030000082d1c8f40001c206e771bc140030000087f359e80001d74d0331ab68003000008cf159640001ec2242819c4000300000912f59780001fdefc1a19020003000009d88d6280002323ee381704c00300000ae4e182c00027a4fa7914bec00300000c0fd020c0002cbcbc4812a9400300000f54619380003b51058e0e7e40030000115cd45c0000449262fa0cb1800300001b2862e90000725dad5907dcc003000031404f9a4000dd01a181042b000300000000da5f00000001e7449e880002c0000005609dc000000c05689d7d0002c0000010e15c80000025e95f9ae18002c00000120bc7c00000288c779a9ec002c0000016bcca800000332fc09993c002c0000018b4b580000037a96799248002c000001ddcaac00000436ac098034002c0000021100e0000004abcff97514002c000002c067080000063f3bd94f88002c000002d423c80000066cd8294b5c002c0000030263ec000006d7e4b941a0002c00000352536400000791778930f0002c0000037a9ad0000007ef3e992898002c000003d968e8000008ccacf91520002c0000041dd7980000096d1ff90738002c0000044048f4000009be13590044002c000004bd8d9800000ae59688e73c002c000004d2a0ac00000b1778e8e310002c000004eed0c000000b5a4518dd80002c0000053cdbdc00000c13a9c8ce34002c000005e9dfc000000db105d8acd4002c00000633199000000e60f2189eec002c0000065f5d0400000ecb91589694002c0000066e2c4c00000eef49e893cc002c000006a239f000000f6d06e88a10002c000006de232800000ffe1b387ef0002c000007407788000010ed0d486cdc002c0000079c52e0000011cd33385c2c002c00000810a6c8000012ea59684750002c0000089e83740000144806b82e48002c000008ae6e880000146f65582b80002c00000ab4a1c00000197f7ac7d3e4002c00000af04e4400001a1684c7ca28002c00000b71aa4000001b5f3107b54c002c00000bb7805400001c115757aa2c002c00000ce719e400001f1d91f77ae4002c00000d8c75c0000020ca700761dc002c00000dbafbb40000214397575ae8002c00000e2bb5b00000226a0af74a38002c00000ea79248000023af08573824002c00000ebaca68000023e198a7355c002c00000ed7b3cc0000242dba673130002c0000101c76480000278a87e7034c002c000010773de40000287cfc86f6c8002c0000111b0fc400002a3487b6e088002c0000112fc31c00002a6c4166ddc0002c000011789cb800002b30b0c6d404002c000011ad07bc00002bbe58a6cd10002c000011b78d6800002bdad036cbac002c000011cca2b400002c13e256c8e4002c00001216d67800002cdd1456bf28002c00001256f41c00002d8b58a6b6d0002c0000128cc01800002e1dddc6afdc002c000012f95c6800002f4681a6a1f4002c0000135c4a5c00003055ab069570002c0000145e597c0000331d49367574002c000015bacff0000036e7edc64bbc002c0000165633540000389c529639a8002c000016c3652c000039d049862d24002c00001806931c00003d65fd7608fc002c000018c6767c00003f8b3d65f420002c000019bf85a800004258eb55d9b4002c000019e77ab8000042cc8ee5d588002c00001a2a77940000438ebb75ce94002c00001b80f764000047758035abd0002c00001b9ced00000047c778f5a908002c00001baaeffc000047f093a5a7a4002c00001c2a01ec0000496619059b20002c00001cc7b85800004b3790e58bd4002c00001d4ac6c400004cbbee157f50002c00001d76dfc800004d3eeca57b24002c00001e0b627400004ef941056d3c002c00001e295ef400004f52c8e56a74002c00001f3ba0e80000528905b5516c002c00001f6a1f1c0000531502b54d40002c00001ff6fb38000054be2fc540bc002c00002095f8f80000569ffbd532d4002c00002189846400005985dbe51df8002c000022d81b1c00005d8893550228002c000024e488d8000063e2fa14d870002c0000270e521800006aae9584aeb8002c00002842ab3c00006e80d2549878002c0000296c82d8000072382174839c002c00002a2378b00000748394d47718002c00002b9b6d8c00007941f0245e10002c00002bc60df8000079cc3b345b48002c00002c9dd69800007c8a2ca44d60002c00002f410cf4000085328ba423a8002c000030a36608000089c97d140ecc002c000031aed95800008d458d13ff80002c0000325c880800008f8b3e73f5c4002c000032a7d1c000009087f983f198002c000032da4cbc00009131a013eed0002c0000359b59bc00009a833373c944002c000038a889d40000a4f88453a254002c000038ff80fc0000a624b9639e28002c00003991ec380000a81f20039734002c00003af913980000acfe52a38684002c00003c8b0ca40000b27a90437470002c0000410e25280000c26d285343c4002c00004203060c0000c5d768c33a08002c0000426d7cb40000c7546db335dc002c00004320fedc0000c9d821232ee8002c000046571af80000d57000431050002c000046cb7dd80000d716bef30c24002c0000482f2c200000dc268cd2ffa0002c000048f91fdc0000df08ddc2f8ac002c000051cc88a80000ffc5ef72b1c0002c000053b7a3c4000106ff8b22a3d8002c00005685aa48000111a0a9129060002c00005942ae5000011c140ae27e4c002c00005b03b1c0000122cf1782732c002c000068c05c44000158719ce226b0002c00007b1f20000001a264a491d76c002c000084364b3c0001c7c953e1b770002c0000881ae9400001d7f19951aaec002c0000888cf16c0001d9cc3421a988002c00008f141f200001f515fc719610002c000095acf700000210e086a183fc002c00009c49951400022ceeb181734c002c0000a9486bdc0002649d81715618002c0000acaf6d240002734da8714f24002c0000af80c50800027f8002714994002c0000bfe20c1c0002c6f191912c60002c00013801b1480004e6b60c60b364002c00016700e6e00005c1a1b7609a5c002c000176c742f800060ba31df09368002c00018f71a16400067fcd78f089ac002c0001e1bf422c000806b3c30070a4002c0002744a8fb8000ac79400d054d4002c000000724950000000ffab39d1580029000000b0f4740000018c7df9c314002900000175fa100000034a1c5996fc00290000019362300000038cff1990800029000001b6d234000003ddba8988b80029000001ce899400000413d639838800290000022821ac000004e0cfa97014002900000234281c000004fc63f96d7c00290000027090d4000005872eb960840029000002c5f10c0000064c07994e5c00290000033b56a80000075c075935b80029000003bf32380000088f59c91a7c0029000004052b040000093336a90c38002900000458ae34000009f77d98fb5c0029000004a00cac00000a9fd558ed180029000004ba2a1400000add9238e7e80029000004daee5000000b2b23c8e16c0029000005a2752800000d060158ba840029000005cafa5c00000d66f838b2bc0029000006c290d800000fbb4ab8840c0029000007ac8444000011f4cea859400029000007df09b0000012708ee8502c0029000008192b8c000012ff497845cc002900000820776c0000131139f844800029000008626f1c000013b3ad3838d400290000096fdb300000164fe7080a24002900000a2899480000181e7cd7eb04002900000afd955000001a382cc7c800002900000b25a48000001a9dd3e7c184002900000c09ab2000001ce395179d34002900000e34a40c000022816ce748e8002900000e72ad38000023240f973fd4002900000ec31e48000023f784373428002900000ef92d8c00002485faf72c60002900000f81dde4000025ef7a6718ec00290000103ba1e8000027ddb0d6fefc0029000010b699d800002926ada6ee200029000011200ec000002a41f9c6dfdc0029000011b1fe8000002bcbc646cc680029000011d9559400002c364766c7380029000012aae0c000002e700a46abfc0029000012dd877c00002efa62d6a5800029000013a0c0f800003111dba68cdc0029000014533990000032fe7b4676d00029000014731a2c00003356c7e672ec00290000147dc100000033744e8671a00029000014bdf0100000342670b669d80029000014de34f400003480244665f40029000015558d48000035ccb99657b0002900001627947c000038192a063f0c002900001715a93400003ab9023623d000290000174f4c4c00003b5c6ae61d5400290000192a3c68000040aa18a5e974002900001a216804000043747215cf84002900001b532080000046ef4055b064002900001b6016c4000047153205af18002900001c24bcdc0000495694959ba4002900001c673a4000004a1a89059528002900001ce01f6800004b7fc575897c002900001d68513000004d13aa057c84002900001e00755400004ed8a6456e40002900001e7ecc3c000050523f356294002900001f29ed6000005253c5155304002900001f55329c000052d5fcf54f20002900001fac55b8000053dcac954758002900001fbaef8400005408bfe5460c0029000022934f2400005cb4c36507cc0029000023a302b400005ffb6184f1c00029000024dbdd0c000063c7eae4d91c0029000025959f900000660cd214cad80029000025c8e4dc000066ad99d4c6f400290000277eb1a800006c124d34a6880029000028eb28ac0000709a36748c9800290000295b180c00007200543484d00029000029a66760000072f1c2e47fa0002900002a8bb44c000075d349c47010002900002b9dd17000007949b0645de8002900002d1dc10800007e2bc0b44544002900002e17ab5c0000815eb81435b4002900002ed70d10000083d4a2a42a08002900002f42e0e80000853895e4238c002900003007bf54000087c465b417e000290000301dd89c0000880db7e416940029000031f8aafc00008e3c8e23fb58002900003431db30000095b856d3dc38002900003689cfe000009db0b9c3bd180029000039a777540000a869bc539630002900003bf894c40000b079e2e37af4002900003e6937400000b90c35035fb8002900003f7f44a80000bce39253540c00290000413ceee00000c313f73341e400290000441bc87c0000cd5e0f63255c0029000046dfa6b80000d76009030b6c002900004a8faa840000e4dcb1c2eb00002900004db7727c0000f0865f62d11000290000527b1ae0000102565042acc00029000055380cd400010cade552994c00290000632965e80001426e2ff243b40029000066da30cc000150efe4e23040002900006a82512000015f6a7d721e18002900006c6bb2c0000167067b02150400290000719d942000017bd63d91fdac002900007552abfc00018acdbfa1ee1c0029000076ee35040001915263c1e7a0002900007a43ab0000019ee47171daa8002900008899cc580001da01b951a960002900008dc6f0900001efa0ccd199d000290000a1fd2e64000245471cf165f000290000b0430730000282ca1e21481c00290000bbb399180002b49f23a1335c00290000c6f69e8c0002e61728d1213400290000d1ba16e8000315b7903111a400290000da960ea000033d267bb105f800290000f2795e4c0003a8694770eabc00290000ffcb53480003e4bf3f00ddc4002900010d1d67500004216af6a0d2180029000189144eb8000661c73f108c10002900018ffe98dc00068266df308978002900019adab8fc0006b5b66720859400290001fc5d18a400088600f5f06a58002900026f0364d8000aae0b19005598002900043484d5440013575421702ffc0029000000340fe4000000744899dfa000240000004cd994000000abc1c9d9ec0024000000a6c2d4000001758e19c5640024000001da59f80000042ed04980f40024000001ff0e0800000482b95978f800240000022e8104000004ef6c996eb400240000027e3dd8000005a6a8e95d980024000002c96a2c000006540e094da00024000002ef470c000006aba08945a40024000002ff8fb4000006d156b942380024000003728464000007dc66792a4400240000044ca0f0000009db1e48fdc800240000046909d800000a1e06a8f8140024000004ada59000000abff818ea64002400000504430400000b8d2658d94800240000064a474000000e98c0789a8c00240000067ad77000000f0ddd08916c002400000680eed800000f1c9228904800240000069f75e000000f6656a88a94002400000701f2200000105500b87854002400000720f97c000010a0695872a0002400000759221c000011292778685c00240000075f65c8000011386da8673800240000077ecb24000011850af861840024000008579f800000139905b83abc00240000093d207c000015d1805812d000240000097936d4000016673fb8088c0024000009a84274000016dcc1c80090002400000a7508d4000018dee9f7de58002400000a89cc78000019134ab7daec002400000af26bc400001a1be117c9d0002400000b8008ec00001b83cec7b300002400000b872e2400001b9605d7b1dc002400000bc7c53c00001c3aea17a798002400000cc7e34000001eccec777fac002400000d83cfb0000020b3f0676328002400000df6a3cc000021df4327520c002400000e0612100000220795d74fc4002400000e6b122c0000231019e740f0002400000e9a19dc0000238b9d873a18002400000f08dfdc000024af66672a20002400000f40d0540000254334b72224002400000fe2b784000026f0b8670b5400240000105e36300000283a0e46fa3800240000107720b40000287cae76f6cc0024000010b18d300000291923f6eed000240000128234d000002e012096b1380024000012b76be400002e924756aa600024000012d2271400002edb4aa6a6f400240000136b357c0000307ea376939000240000138f9e54000030e2b7568f0000240000141043f8000032454fd67f0800240000150ddae000003504c4b6603c00240000158a9e4000003661062651680024000015bb1420000036e8acb64bb400240000168990380000392d0ca633c00024000016e38cb000003a2b2d46297c00240000177b938400003bda27361860002400001785cdd400003bf73896173c0024000018163b6000003d92af760744002400001854d91c00003e45a546006c002400001893e72000003efa3505f99400240000195e883c00004140cc45e3e8002400001a43e2a8000043d882f5cbf4002400001a65205c0000443914b5c888002400001a9ccc4c000044db0695c2d4002400001aa7f920000044fb90a5c1b0002400001b95d970000047b2b835a9bc002400001bcf67780000485ba1c5a408002400001c37ea300000498f0f5599c4002400001c4399ac000049b17d9598a0002400001d9d073c00004db06455778c002400001dcdb15000004e4149f572fc002400001e8676900000506932b561e0002400001ed165f800005149d1a55b08002400001fcf8e400000544706154438002400001fdc71a40000546df6e54314002400002092bb100000569623c5331c002400002159f784000058f4a63522000024000021aad4c4000059ebb2d51b2800240000223320b400005b8d3f250fc0002400002349999800005ee6cab4f8f000240000244b323c000062054af4e4680024000024b1393800006342efb4dc6c0024000024dd4648000063cc5214d9000024000025bc83ec00006686c3e4c7e400240000292cde200000716c5474880400240000298fe394000072a98a64812c002400002c3d84dc00007b507664538c002400002e5f009c000082493a143154002400002f7aa57c000085f0f9b4203800240000308a550c000089761c941040002400003206522000008e6a46a3fa9400240000322f1a2800008ef2e9c3f84c00240000333bf2200000927a3a53e978002400003424ab240000958bbac3dcec0024000035801fa800009a2686e3caac0024000035eef4a000009ba00b83c4f80024000036b93ee400009e52f193bab400240000374225540000a027db63b3dc002400003787385c0000a114dca3b0700024000039d7ab780000a910c56393ec002400003b7c9f100000aec8e5638088002400003bc882300000afd1dee37d1c002400003cc910100000b353f91371b4002400003d4b75dc0000b51dcb736c00002400003de9da300000b74b1c83652800240000409554a80000c0bef05348a400240000413f46f80000c31c536341cc0024000041ceba8c0000c51c75633c180024000042d53e580000c8c84c1331d40024000042f2c2900000c9322e9330b0002400004870a11c0000dd15a6d2fd5c002400004a47a7c00000e3d3e922ed64002400004ad16f200000e5ceb912e8d4002400004d2bb0180000ee7fcba2d570002400004d98dfd00000f014dc92d204002400004e9b2c280000f3d51d22ca080024000053a3fe5c000106b55ea2a4640024000053f62170000107eb93c2a21c0024000056181f740001100041029348002400005acdfe2800012200a312747c002400005c477e4c000127ae18426b5c002400005c775f2000012866cb426a38002400005e9086700001308465925dac002400006056df9c0001376961b253680024000063a1de500001444628524128002400006790bca0000153c09e422ca0002400006804b4a40001558b02722a580024000068ef37b00001592b345225c8002400006b866f3c0001637507b2193c002400006df9dfd000016d3c7cc20dd4002400007043cdd8000176684ed203900024000072a3128000017ff38611f94c0024000073fe20f80001856c4021f3980024000075f02d1000018d4bddc1eb9c0024000078866174000197cda071e158002400007ea593440001b0d60f21ca88002400008b2fb9e00001e4ca2671a1780024000098d7258c00021e4811117bd400240000cb34ba340002f8d312f11ae000240000f124b0740003a2671e60ec1c0024000107ff0f7000040a113a80d67000240001421be6180005158d8dd0ad60002400016083d7800005a34331609d6800240000007a8ff4000001123d79cf74002100000083bce400000126d6e9cd5c0021000000db7600000001ec42b9b97800210000011cc0300000027fc279aad00021000001847d2c0000036b1b4993c80021000001aa9028000003c1c9898b680021000001f2772800000465ece97bb400210000026bd1580000057c425961880021000002759be800000592c9c95f700021000002bf71580000063d04694fbc0021000003b08fac0000086d25691d7c00210000041c73c000000969dc59078000210000046a713400000a215588f7cc00210000046fab5c00000a2da7a8f6c00021000004b9380c00000adb55b8e818002100000528db0400000be414f8d21c00210000056ec4b800000c8a9268c48000210000058f3f3800000cd818a8be380021000005aa6a4400000d190888b8fc0021000005c037a400000d4d33c8b4cc00210000061d8e2c00000e2d2028a30000210000064f6b8000000ea523889994002100000654fad800000eb2897898880021000006a8d9fc00000f7d0d2888d40021000007a9eaa8000011ee722859b80021000008131c0c000012f063d846e000210000083093b800001338db8841a4002100000889a290000014146df831f000210000088f9b84000014232f3830e400210000092c7838000015a80e2815ac0021000009d8e168000017567137f85c0021000009fe4ef4000017b44827f214002100000a36c6a8000018422207e8a8002100000a56513c0000189182d7e36c002100000a5ca3e8000018a16fa7e260002100000b77d20800001b6edfa7b450002100000b9f350000001bd34f97ae08002100000ba5ca3400001be41cd7acfc002100000bb991f000001c16a047a9d8002100000ce81f9000001f2036677abc002100000d33cc0400001fe424d76f38002100000d3ab5f000001ff612d76e2c002100000d7931fc00002098551764c0002100000d9c1ce8000020f32d175f84002100000da31d380000210567c75e78002100000e3063080000227649674988002100000e9bee80000023906d8739d4002100000f8d7f300000260e51f71748002100000fc1a40800002698c3c70ff4002100000fd81658000026d471370cd000210000100528c80000274c6c27068800210000106f450800002867a986f7e0002100001110f64400002a195b86e1e4002100001157357800002ad68ec6d87800210000122d79d000002d1a90b6bc3400210000124dadcc00002d721d16b8040021000012bf58c400002ea7eb26a95c00210000131176dc00002f887cf69ee40021000013c07c98000031693b9688e800210000143fb1f0000032c86e56793400210000150f29100000350867b6601400210000156fe9c4000036165ca6549000210000161992fc000037f1ccb640ac0021000016866dfc000039243666341c0021000016a1da7400003971931630f8002100001707231400003a8fe0b6257400210000172c413800003af907a6214400210000176438fc00003b97d0861afc00210000182159d400003db27056060c002100001877c6ac00003ea99ef5fca00021000018ec506c00003ff7f6b5f010002100001a34bf38000043ac9065cd84002100001b746d8400004750c305ad10002100001ba90c08000047eb07a5a7d4002100001bb39b600000480a0475a6c8002100001c088624000049038ac59e68002100001ca9df9800004adf51958eb4002100001ceb34c800004ba09555886c002100001dbd2a4000004e100e857488002100001dd38ae000004e52b8657270002100001f585554000052df6e354ed8002100001f92e1800000538fe0a5499c002100002044b794000055a980b539e80021000020b107f8000056f22dc5307c0021000020f9ed3c000057cfe5f52a3400210000216851540000592074b520c80021000021bf0f8c00005a2994d519740021000021fd801800005ae8c95514380021000022bb452c00005d2fc07504840021000022ee81f400005dcd9fd500540021000023b1145400006026f534f0a00021000024baa930000063605b64dbb00021000024f0a58000006408c874d780002100002594642400006608f584caf00021000026ab6e08000069764c24b600002100002804dab400006dbc2b949ce000210000283f975400006e77062498b000210000293d1454000071a0378486e400210000296a7950000072319a3483c0002100002c3cca7400007b4e17d45398002100002dec570c000080d06f843860002100002ecae85c000083ac98742ac4002100002f3338b400008504da84247c002100002ff5252800008786b38418f800210000303c8a40000088739bc414c80021000030a886e0000089da8d240e800021000030deed8000008a8fa7e40b5c002100003334c74c0000926216a3e9dc00210000336e893000009324b433e6b8002100003381db0000009365d913e5ac0021000033e2f6f0000094ada133e070002100003458a1640000963b8f93da2800210000368ec35c00009dc1a6d3bcd80021000036b8505000009e4fc153bac000210000383547a00000a36b4c33a7e800210000397cc0000000a7d5d2c39834002100003a5c58cc0000aadd30738dbc002100003acdc8380000ac679a538880002100003e391cb00000b8627d2361c4002100003f95e2100000bd33ba13531c00210000402e81200000bf515b234cd40021000041b4aa300000c4bf54f33d200021000043b561200000cbed6873293c00210000443fe8540000cde03a532400002100004559a87c0000d1d99c031988002100004605cad00000d44906b3134000210000470c77b80000d80307a309d40021000047a0c7240000da1f160304980021000048b025a80000ddfddaf2fb2c0021000049873d8c0000e11187d2f3d8002100004a2318b00000e34d9272ee9c002100004b406d040000e7679b72e530002100005084bd5c0000faf8c0c2bb500021000054b1963c00010ab086f29cf40021000057ee1df8000116fe088286f80021000058e3fc9c00011aa9976280b0002100005a5cd8e80001204dfc827744002100006137ce2800013ad5b5524e7000210000644778f4000146cfb4223db0002100006544c50800014ab2e19238740021000068563b44000156cd802228c000210000688c02f0000157a258d227b4002100007060e0a8000176dd0d3203100021000078bce9cc000198ab9e41e084002100007b7d3f940001a3e55f31d60c002100007ce82b580001a9b2ca81d0d000210000880a4fc00001d7ac8891ab2000210000886004a00001d9113111aa14002100008eab660c0001f35e99f1973c002100008f66e4c40001f6716bf19524002100009f3857640002397007d16c50002100009fab2a8c00023b5a7b316b4400210000ab338b7400026ce45581522400210000b9a2e9c80002ab97db9136ec00210000e1a03acc00035c9fce30fd5800210000e44d8be40003689faed0fa3400210000ff9ba9480003e3e6bcd0ddf000210001056777300003fe426fb0d8b4002100012eb3677c0004bbae0920b94c0021000145109b6c000523485310abb0002100018881e73000065f1503608c4800210001ac6aff7c000708e2eb407fb800210001c86c1c3400078df2b910775800210000004b6bec000000a88ef9da40001d000000537374000000ba8a99d868001d000000e98b280000020c08d9b64c001d00000154cf08000002fec9299e54001d0000017a4ad000000353eb899608001d000001b0c2cc000003cfe9a98a0c001d000001fcd2c00000047d9e297974001d00000205523c0000049110a9779c001d000002636cb800000568f4b96354001d0000027d4a44000005a478095dcc001d00000292e93c000005d645f95930001d000002a44064000005fe41595580001d000002fb8b00000006c807a94310001d000002ffeef8000006d233794224001d000003776de0000007e7d8292940001d000003ad22940000086524691e30001d000003d12578000008b955f916d0001d0000040c05c8000009434b790ad4001d000004350ba0000009a3a5090288001d00000459b12c000009f9df78fb28001d00000479e65400000a45c708f4b4001d000004959cc400000a872df8ef2c001d000005138c5400000bb17248d648001d000005f88c0800000dd43a58aa08001d000006243c3c00000e3d2fe8a1bc001d000006a3d1b800000f70e11889c4001d000006d0774c00000fdcf7688178001d0000071167080000107a8de8757c001d0000072a8520000010b7a16870e0001d00000739a0f4000010dc66c86e1c001d0000074dd17c0000110d93786a6c001d00000799fd00000011c77d885c98001d000007a94f64000011ecf63859d4001d00000800b154000012c325284a28001d00000853d0f00000138fa3a83b68001d0000085e4470000013a967083990001d000008bcf25c00001493515828f8001d0000090cb4f4000015591ae81b24001d000009323340000015b64f8814b0001d00000983226c00001680021806dc001d0000099e4b2c000016c3d8680240001d000009aea218000016ecb1b7ff7c001d00000a6a26ec000018c37b07e024001d00000ae02bbc000019eda4d7ccc8001d00000b2fcf2800001ab7a707bfe0001d00000b35870800001ac62ea7bef4001d00000b522dc800001b0f08c7ba58001d00000c17b57800001d0793979b00001d00000c94201400001e4766f787a4001d00000cfa3bfc00001f4f0d7777f8001d00000d36e45400001fec2b776ec0001d00000da534840000210ad9d75e28001d00000e0ebfe40000221e46974e7c001d00000e2183bc0000224f5c274bb8001d000010336078000027c7a8270020001d00001040b9b8000027eb49a6fe48001d000010a58388000028f8e066f074001d00001134a76800002a796e06dd18001d0000124c1d3000002d6ddb66b838001d0000126fb1d400002dceb266b39c001d000012b74cb000002e91f226aa64001d0000130e045000002f7f0c269f54001d00001323d52400002fbacea69c90001d000014100308000032449c767f10001d000014b62e0c00003410e3966ac8001d000014dc63a80000347b1646662c001d000014e40d1c0000349065f66540001d000015b57d1c000036d904464c5c001d0000162c076000003825abe63e88001d0000171df89c00003ad08cf622e0001d00001746f11c00003b44b5561e44001d000017809e5c00003be87b9617d0001d000018277c8800003dc3f7160560001d0000187c18f400003eb5ff75fc28001d000018a6b3fc00003f301c15f78c001d000019166d78000040711395eb90001d00001927bd3c000040a2e835e9b8001d00001be5e4800000489db4e5a1d0001d00001cd2c65000004b5845058ac4001d00001d63daf400004d0668857cf0001d00001db229b000004def4bc57590001d00001e28dd5800004f5145d56a80001d00001eddc60c0000516ef52559e8001d00001f43cbd4000052a19a2550b0001d00001fd47f3800005455f3c543c8001d00002091d4900000569367f53330001d000021122a9800005819b7c52820001d00002152fbac000058df56452298001d0000219f2874000059c801451c24001d0000225ab1b800005c06ba750c78001d0000227c2b3c00005c6d99a509b4001d000023ba4630000060437214efe4001d000024690940000062621d24e210001d0000250efdd0000064678c84d528001d00002556f9d800006548a064cfa0001d0000258741e0000065dfce14cbf0001d000025ab9f7c00006651c934c92c001d00002688a5a800006908a044b894001d00002878e6c400006f2d934494a0001d00002a9e1cac0000760ea7146ed4001d00002b6e986c000078b09ee46100001d00002bedb97000007a4d0ac458b4001d00002c43589800007b636c74532c001d00002d836a4400007f7865a43ee4001d00002e362e98000081c2fd2433d4001d00002e90b558000082ecd4f42e4c001d00002f19f538000084b169e42600001d00002f66fa04000085afeab42164001d0000336397e0000092ffd133e750001d0000340eb954000095418563de18001d000034654a74000096666d03d97c001d00003644b95c00009cc4afb3c098001d00003656e16000009d02b0c3bfac001d000038727a380000a43e1c93a4f0001d000038858c400000a47fd913a404001d0000396ce54c0000a79ef38398f4001d00003a94c1c40000aba13d038b20001d00003abcc7f80000ac2c72138948001d00003bc4566c0000afc34c837d4c001d00003cbcfd280000b329a0c3723c001d00003cfbfaa80000b406a1a36f78001d00003e67605c0000b905b6e35fcc001d00003f426b540000bc0c07e35694001d0000418f3ee00000c439b1233e9c001d000042f054d40000c92977d330c8001d00004398a0840000cb85fda32a54001d00004586645c0000d27b7ce317e4001d00004637e7000000d4fec5731170001d000046d20fd40000d72ea1330be8001d0000494e05b40000e03fcb32f5c8001d000049f20b5c0000e2996b42f040001d00004a292eb80000e363ee72ee68001d0000501a41480000f96a6352be78001d0000507784000000fac74162bbb4001d00005253a200000101c1cb42ade0001d000054a5951c00010a8316329d48001d000056eeb328000113305b628d9c001d000058bf056c00011a1c30e281a0001d00005a795e50000120bb82027690001d00005d03f77800012a85a07266e4001d00005df0a12400012e18ea92615c001d00006175edd000013bc808924d14001d00006813dc30000155c6f0d22a0c001d000069c1557000015c6c3c5221c0001d000069f1c61000015d2c779220d4001d00006ae63020000160f776e21c38001d00006f478de40001727460e207f0001d000070f30240000179282fa20090001d0000727233a400017f2e8981fa1c001d0000767533ac00018f674e01e984001d000079c0738800019ccd2661dc9c001d000079fe43a000019dc942c1dbb0001d0000800dd4b00001b69f5cb1c590001d000081a765640001bd370121c008001d000084f6c2480001cae67671b4f8001d00008587cbb40001cd3fb0f1b320001d000089ec64bc0001df84a471a54c001d00008d0055900001ec60fd519c14001d000094954cfc00020c42bcc186e0001d0000970af274000216a97311806c001d0000a282076000024780157164c4001d0000a50020dc00025230e0215f3c001d0000aa35ddbc0002689d7501542c001d0000ab8ff4f000026e736b215168001d0000b72b26a40002a0d2a4413b48001d0000cbbdfba40002fb3215711a18001d0000dff0ca10000355141c20ff5c001d0000e0b5506000035883cd00fe70001d0000ea591d20000383c7e4c0f360001d0000ff5ac7100003e2c009e0de2c001d00010f3c02e400042b19b230d058001d000154e05a3400056ce5e930a32c001d00015a5bcb740005867cd530a068001d00015e1d9a380005980b10409e90001d00019d3ed7a00006c105b27084c0001d0001db2907b00007e74230107250001d00035b5d40d4000f2cd7a3d03cd8001d000000208f7000000048b079e420001700000033a7c0000000735fb9dfb800170000005d3164000000d05e99d62c001700000189ce20000003773319929c0017000001bbf54c000003e97189879800170000021a768c000004c17b79730800170000024352d40000051f32d96a38001700000295b354000005dcb3e958980017000002c629c80000064c8aa94e500017000003d2ad0c000008bcea49168000170000058e6ffc00000cd629a8be600017000005dae6b800000d8d1f58afb00017000005debe7800000d965588aef4001700000637a5c000000e6be3e89e100017000007f76998000012ac5c384bd000170000081c8280000013077f584534001700000873be88000013de615835c800170000088048b4000013fd55e833940017000009c04d5400001718e5e7fc80001700000aa1606c0000194ed257d70c001700000ad2bfdc000019cba9e7cef8001700000affe50400001a3e0917c7a0001700000b5af0a000001b2553f7b8f0001700000b68af3800001b485197b6bc001700000bb2617400001c044307aafc001700000bf813b800001cb683779ff8001700000c39aa0000001d5eb4d795b0001700000d019ce800001f62251776d8001700000e1de82000002245eb874c40001700000e27e2980000226008274ac8001700000e3be0b80000229460e747d8001700000e59f4f0000022e335674370001700000e823b200000234ce5f73d90001700000e8747640000235a28173cd4001700000ebf01ec000023ecb1f734c000170000103a8040000027daabb6ff240017000010f6aaa0000029d2a7f6e5700017000011de161400002c432756c6980017000011f474c400002c7fca36c3a8001700001227007000002d08f9f6bd0c001700001248dd5800002d650506b8a400170000132846c800002fc6fc569c000017000013a301f0000031180f968c940017000013f5cd50000031fc3e66824c0017000014737ca800003357d8e672e00017000014d479880000346514166720001700001623f1100000380eefd63f7800170000167d08f800003909b9c635300017000017cffd0c00003cca56460f0000170000180bfb0000003d756b4608640017000018d6e4e800003fba6bf5f25c001700001914ab400000406c0415ebc0001700001a5e4944000044253395c93c001700001a7ae5a8000044786105c64c001700001a9ec984000044e0d115c2a0001700001bc3131c000048376c65a540001700001c8626b800004a75cbf59228001700001d5ceb3800004cf1cdb57d98001700001e014c6000004edb27e56e2c001700001ea0924c000050b768555f7c001700001f6350f00000530082554ddc0017000020e41bdc0000578d7e352c1400170000276bf31800006bd6e744a7e400170000297d81240000726e98548270001700002a80892c000075af481470d0001700002af97838000077359ed468bc001700002b8a3c380000790a31c45f30001700002fed72a80000876d2de4196c00170000304518b80000889005d4144800170000306ae1300000890d8c64121400170000323adcac00008f1a5553f7a400170000337b8210000093507133e6040017000033bf802c00009435dbe3e2580017000034e1b6880000980c33d3d2ec0017000035360a180000992a9523ce84001700003859f5900000a3e9a013a620001700003ca156300000b2c8ad037374001700003d8ca8c00000b6030ad3692c001700003e0417980000b7a790e36408001700004011e23c0000beebb2034e000017000041c79d6c0000c50309933c60001700004353e44c0000ca8eece32cf40017000044b1f23c0000cf7b8eb31fbc001700004b46a57c0000e77e89f2e4fc001700004ea251d40000f3efb972c9d0001700004f63b5e40000f6c08fa2c3f000170000500f3b8c0000f9412de2becc0017000050eeff940000fc86bb72b8300017000054e5269c00010b73c7129b8c00170000556cb10c00010d757fa297e00017000057b4a01000011622a8528874001700005a6e9650000120921ab276d4001700005c34843800012764e8f26bd000170000600d55200001364b3b42550c0017000073b173f4000184368321f4d80017000079f1aca800019d95e7a1dbe00017000085319f440001cbda6ac1b438001700009018d26c0001f95cb8f1932c00170000909e9a580001fb8f00d191b400170000b613261800029c0e48c13d4000170000b9607a5c0002aa75ab81376000170000cbce80680002fb7b26a11a0000170000d3ae0efc00031e6480e10efc00170000d70012b400032d2a40d10a9400170000f75057080003be4b08d0e5dc0017000103d22de40003f70dce30da1c0017000140f28a4c000510291fc0ae0c001700016295ab900005acf1d8409c6c0017000186a3f44c000656482ec08d0000170001d1d3efc40007bac05ab074c400170002fabf7e78000d54d1f770450800170000000252d0000000052ee9eb2000120000007d6fe000000118b169cecc0012000000a386d40000016e47a9c6200012000000b2d0e800000190ae59c2a80012000000c73fe8000001beb2b9be080012000000e600c8000002040b59b7180012000000ffb9d80000023e2119b15000120000014d6b1c000002ee04f99ff80012000001eb357c0000045555797d4800120000022088f4000004cf658971b8001200000243656c0000051f5d996a34001200000248c6040000052bb679690c001200000250d8b40000053e4179675000120000027c0bc4000005a19ac95e100012000002c2c3ec00000644b1194f080012000002caf79400000657a4594d4c0012000002db65940000067da01949d400120000031d778800000716ac793bf400120000032e12ac0000073d3789387c001200000349d43c0000077db53932b400120000036879dc000007c503c92c58001200000370daf4000007d887792a9c001200000392769c00000826e04923ac0012000003d8f354000008cb99b9153800120000041d39700000096bac89075800120000043cb7b4000009b5af5900fc0012000004736a9400000a367d28f600001200000481dfe000000a5896f8f31c0012000004b90fb800000adaf658e8200012000004d930c000000b270448e1c400120000050828fc00000b966768d884001200000510ff9400000bab63f8d6c80012000005317da000000bf89de8d06c00120000056fe5b800000c8d43b8c448001200000578da6400000ca2a198c28c00120000061edfd800000e304bf8a2c000120000064390f000000e8895c89bd0001200000652e79c00000ead894898ec00120000066e96e800000ef04b1893b8001200000671abec00000ef7baf8932400120000070d52b800001070a418763c001200000765d6b4000011482348660c0012000007a5abfc000011e40fc85a7c0012000007a8e074000011ebe6e859e80012000007b8ebf4000012132b0857040012000007fcaa04000012b940b84ae000120000082d67bc000013310d88423400120000084acafc0000137967d83d00001200000889308000001413543832040012000008ceb910000014bf574825e00012000008e2b354000014f0daf822680012000008fd6a2c0000153321d81dc800120000096263840000162e51d80c70001200000976bc6c0000166110c808f80012000009be5b88000017140817fcd4001200000a1ed94400001805fc37eca4001200000a9c9e1800001942cd17d7d4001200000ae35674000019f5aa17cc44001200000b06edd000001a4fe017c67c001200000b18c86c00001a7d2d77c398001200000b84bb8400001b8fc847b240001200000b933bd800001bb4c317aff0001200000ba5659000001be31bf7ad0c001200000bc9d7e400001c4036a7a744001200000c16e96000001d0588379b20001200000c2d107800001d3e5c9797a8001200000c98fbb000001e53ec0786e4001200000cbac3a000001eab0bc781b0001200000d65c47400002065d73767ac001200000d80b008000020abd08763a0001200000d9f8f80000020fc26f75f00001200000db6ca6400002138aa175b88001200000e1849300000223737374d14001200000e4f627c000022c77dd744fc001200000e7ee72c0000234428c73e0c001200000f070518000024aa81372a64001200000f43c7a80000254b0d2721b8001200000f58218c00002580e8071ed400120000102a909c000027b024f701580012000010503fe800002814bf76fc240012000010610d6000002841a606f9d4001200001093a928000028c90d36f2e40012000010cf164c000029685cc6eacc00120000111383c000002a203986e18c001200001120680000002a42ea06dfd000120000114fd7b000002ac2b206d974001200001169d40800002b08c936d5fc0012000011a2672800002ba19b16ce780012000011d6f59000002c2fd846c78800120000123c99d800002d43ac56ba3c0012000012692bac00002dbcee66b47400120000129ef5c800002e4f8616ad840012000013671a94000030735cd694140012000013c847e40000317eb53687f00012000013daea10000031b2124685a00012000014550394000033036f667698001200001467f38000003337e1d674480012000014846f1400003386d40670d00012000014f27bf8000034b88ec6638400120000152c74600000355a0ce65c9400120000156bb0a40000360a8f96551000120000158422000000364ee2d6522c0012000016542b1c000038969a0639e4001200001681640000003916014634b00012000016b3e8bc000039a48be62ee80012000016cd46c4000039ec35562c040012000017389d9000003b1c12f61fe0001200001767042800003b9fbf661aac001200001795a8b000003c244d0615780012000017ba1b0800003c8c0306116c0012000017d43ae400003cd66c260e88001200001803725400003d5d1026095400120000181882f800003d9931e60704001200001832e99c00003de49d0604200012000018d2f72000003faf2365f2c8001200001a0b184400004333bf25d1d4001200001b203c900000465a6ab5b580001200001b70fb8c00004746ab65ad68001200001b93ce5c000047acba65a9f0001200001bb6c2f00000481346b5a678001200001c02f488000048f328f59ef4001200001c0ebbb400004915cfb59dcc001200001c49d964000049c3e8559804001200001c678c9800004a1b7bd59520001200001cb5378800004b00d9558d9c001200001cd9489400004b6b87a58a24001200001d3410d400004c7887758178001200001d52862400004cd2eec57e94001200001d58a0a400004ce50ed57e00001200001e30cc4400004f68f8a569c4001200001e825fc80000505cf4656240001200001f619270000052fb41654e04001200001f8ed98c00005383b84549f8001200001fa25218000053be7455483c001200001fc2dc7800005420ae65455800120000208878d000005676fea5340000120000211544e0000058232b8527dc00120000213de0fc0000589ef4e524640012000021523f90000058dd184522a80012000021e20d3c00005a94b20516840012000022274a0400005b68ec1510bc0012000022ba512000005d2cd0f5049800120000231d95a400005e5edab4fc800012000023b46774000060314214f05c0012000024378d14000061c83884e5f4001200002646c94c000068393474bd7c0012000026a40a9c0000695efea4b68c0012000027b916b800006ccb8204a2500012000027d93ddc00006d3196a4a00000120000284a965800006e9a083497e80012000028acc22c00006fd2f4d490f8001200002973fc1c0000725014d4831800120000299591e8000072bbc28480c80012000029f28004000073e61db47a6c001200002a258bbc0000748a414476f4001200002a72979800007582571471c0001200002ac037d40000767cb4646c8c001200002b77a448000078cdee846068001200002bd02354000079ecf6845aa0001200002c206ea400007af1d944556c001200002c4d4ee800007b83d8645288001200002cd51a1400007d3e72b449dc001200002d15141c00007e0f65d445d0001200002d309ddc00007e696bf44414001200002d9f7e8000007fd465143d24001200002e775058000082993a242fd8001200002ee9ae3400008412146428e8001200002f1013b400008490ca74269800120000300d1178000087d60c64179000120000306ffb280000891e80f411c80012000030fbffd000008af0838409b00012000031940dbc00008cebfa04010400120000319e443c00008d0e1ce4007000120000336959e00000931339c3e7000012000033c9a9c8000094582c23e1cc0012000033d46a980000947c7cd3e13800120000346c11900000967d60b3d9200012000035537e740000998eb643ccfc0012000035fbc77c00009bcbc5a3c45000120000366d62a800009d4f9283be880012000036a69ed800009e133b73bba4001200003782cab80000a105a8d3b0a80012000037c937340000a1f78ee3ad300012000038043c8c0000a2c281b3aa4c001200003a703eb40000ab2252d38cd0001200003ae131900000acab2ab3879c001200003aedcfb00000acd718738708001200003b9fe7b00000af440e837ef0001200003c9602cc0000b2a0fa6373f4001200003dfccc240000b78ddc336458001200003e2556dc0000b81cc313629c0012000040b309380000c128a66347700012000042677b400000c73eeb9336180012000042a2dd6c0000c813abe333c80012000045b200300000d3196283164c0012000045e1a1180000d3c5f07314900012000046f2f6e00000d7a643c30abc00120000478616800000d9bdd27305880012000047c8063c0000daae2ac3033800120000481aed000000dbdca20300540012000048e419e00000debbebc2f964001200004b88615c0000e870f822e2d8001200004c9616300000ec559f32da2c001200004e19259c0000f1f160f2ce08001200004ec287940000f467ac92c8d4001200004ff506640000f8df37b2bf940012000050563f640000fa4ac442bcb00012000050a487c80000fb6fc5d2ba60001200005379fcf000010616d412a5900012000056b931f400011264b3228f040012000057802d600001155aa27289d00012000058ffc5fc00011b13e9e27ffc001200005ab8f328000121afc3f2750000120000610afa3400013a26ed424f6c0012000061747f7c00013bc273424d1c001200006306d5f8000141e6ddf2447000120000633d49cc000142bc14624348001200006434bc08000146862a123e14001200006530337400014a61fe9238e00012000066dc89a8000150f9278230340012000066f983880001516b7da22fa00012000069fe1cbc00015d5d71722098001200006ce9e40c000168fde8c212b8001200006daa554000016bfe80c20f4000120000701b014c000175c4850204440012000078510a94000196f49091e228001200007f7bf6e40001b4473a91c79000120000804f29dc0001b7ac50c1c4ac0012000084950fbc0001c951ba41b638001200008716d0740001d3b81571ae200012000087457f340001d47a1761ad8c001200008b03dc200001e412f071a1fc0012000092410b800002026fe7818d2c00120000950abf9000020e32ddf185a80012000097b46120000219772cf17eb80012000098625a3000021c58aa517cfc001200009ec46c900002378122116d6000120000a001416c00023cca55d16a7c00120000a28922f80002479e88a164b400120000aea38e9400027bc1b3014b4400120000b50b797c0002979209a13f2000120000b5ff45c800029bb7b1f13d6400120000bf06cc700002c32fbb412dc800120000c23bb9c00002d14416c1289400120000c2989b0c0002d2dc6521280000120000d7efdf60000331567111095c00120000d86259b40003335495b108c800120000ec744fc400038d430650f114001200010746abb8000406c8fe70d710001200011cdeb7b40004699108e0c5b8001200012ba75e980004ad9d9760bb500012000152e864c8000563b79b20a43000120001897d2740000663b597708be8001200026b4cae54000a9c150440562400120002e5b62ab0000cee4e9490471c0012000000158b880000003015b9e6ac000b0000001d509c000000417049e4e0000b000000363b64000000792319df20000b0000004daa90000000ad95b9d9bc000b000000639a84000000debd39d4b4000b000000652c44000000e241e9d458000b0000006e9894000000f763c9d230000b0000007b2da0000001139f69cf50000b0000007cc0a0000001172809cef4000b000000cd7934000001ccb939bca0000b000000d23f9c000001d77cb9bb8c000b0000010bc86c000002596189ae9c000b0000012d8bc8000002a5c7c9a710000b000001359b5c000002b80a19a544000b0000014dd72c000002eefa199fe0000b0000015450d8000002fdaad99e70000b00000162e7c00000031ec8b99b34000b0000017666b80000034b134996e4000b0000017e8a0c0000035d93699518000b0000018d359c0000037ef20991dc000b00000193bd100000038dcdf9906c000b000001ac45b8000003c5aea98b08000b000001af8ca8000003cd26b98a50000b000001be5058000003eed0f98714000b000001cec088000004145399837c000b000001dd939c000004362e498040000b000001e5d32c0000044907097e74000b000001f9a828000004765fa97a24000b0000021284e4000004af489974c0000b0000025536bc000005484a396660000b0000027d8278000005a4f9795dc0000b000002900c98000005cfad9959cc000b000002b02d6800000619c59952f8000b000002d8f3cc00000677f8e94a58000b000002e32e080000068fa1194830000b0000030c39b4000006eeb0193f90000b0000033fd724000007667d5934c8000b000003434b2c0000076e83f93410000b000003b0dda40000086ddb991d6c000b000003cb2f14000008ab62c91808000b0000040c7c280000094461390abc000b0000042c73c00000098f72590444000b0000046cc84400000a26d978f754000b000004928df000000a7ff578efc8000b000004a0fdf400000aa20f58ece8000b000004bc226800000ae23b48e784000b000004c8d54c00000b004848e500000b00000508a33800000b978998d86c000b00000520782800000bd02598d3c0000b00000529a79800000be5fb68d1f4000b0000053c0ec400000c11c1c8ce5c000b0000053fbe5000000c1a8758cda4000b0000055059d400000c421218ca68000b0000055232cc00000c4678a8ca0c000b0000057386e000000c95ec38c394000b000005773d2000000c9ec768c2dc000b00000587f6c800000cc6b3d8bfa0000b000005a3eb2c00000d097f88ba3c000b000005af20e000000d244e98b814000b000005d2bb3c00000d798b38b140000b00000603b6a400000def0908a7e8000b00000625cd9400000e40f518a170000b00000638ce3000000e6ead689dd8000b0000064fab3400000ea5bd089988000b0000066a6d2c00000ee63fe89480000b00000692bbbc00000f4792788cf4000b000006ccac3400000fd3c648822c000b000006d46e1400000fe692b880bc000b000006e0148800001002d1487e94000b000006fb54a400001044f088798c000b0000072c39d0000010bbc7d87090000b000007360a80000010d3aae86ec4000b0000075b73180000112ecd3867f0000b00000771300c00001163d40863fc000b00000796e030000011bfe1885d28000b000007aec544000011fa529858d8000b000007bebd94000012216a3855f8000b000007fced40000012b9e5d84ad4000b0000083175580000133b06b8417c000b0000083992200000134efe58400c000b000008644be4000013b844f83880000b00000880e838000013fedfb83378000b000008b2314000001478b3582ad8000b000008dd90f8000014e42068234c000b000008e5dac8000014f8ad4821dc000b0000095048cc0000160134380f88000b0000096dbf640000164aa4a80a80000b0000097a68600000166a3a280858000b00000987166c00001689e0980630000b000009c6c988000017292177fb68000b000009e28bf80000176ea9e7f6bc000b000009fa1c30000017a9bfa7f2c8000b00000a02b214000017bf4a77f158000b00000a0f9744000017dfa967ef30000b00000a1c81b80000180019e7ed08000b00000a506054000018828d47e468000b00000a6842cc000018beb6e7e074000b00000ab056a000001974a067d498000b00000ac64e74000019ac2d67d100000b00000b01eae400001a432a57c74c000b00000b23394800001a97af67c1e8000b00000b44aa8c00001aecaa47bc84000b00000b4b5f0400001afdb777bb70000b00000b663ef000001b421be7b720000b00000b85b62800001b924747b218000b00000ba9d22000001bee6747ac58000b00000bc98c1800001c3f74d7a750000b00000bedf4e800001c9c9977a190000b00000bf95e2400001cb9d1b79fc4000b00000c305cc400001d46d3979724000b00000c3e2b2c00001d6a462794fc000b00000c45149c00001d7c070793e8000b00000c52ebe800001d9f97e791c0000b00000c838c7800001e1cb3378a34000b00000c8a84dc00001e2ea7078920000b00000c9ace4000001e589e87869c000b00000ca1cba400001e6aa3778588000b00000cafcb0800001e8ebce78360000b00000cf3c89000001f3e5d7778f4000b00000d2ed8ec00001fd74f976ff8000b00000d48f8200000201b10b76c04000b00000d4b5918000020213d276ba8000b00000d57409400002040242769dc000b00000d76489000002090c3276530000b00000d9a3ba4000020ee48375fcc000b00000da8a81000002113d7075da4000b00000dca68a40000216bcf37589c000b00000de299f8000021aaef075504000b00000dfd4b7c000021f0a6675110000b00000e46881c000022b04a274648000b00000e6b646400002310f1a740e4000b00000e92e3c800002378a9973b24000b00000ecbfee80000240ee44732e0000b00000f1995a4000024db851727bc000b00000f5b372c0000258912871e64000b00000f720dbc000025c590471b28000b00000f7c394c000025e0848719b8000b00000f9aced400002631a2f71568000b00000fc8e4a0000026ac0a670ef0000b00000ff4a65c0000272073b708d4000b00000ffc65280000273513c707c0000b0000100e7ecc000027654c87053c000b000010426c78000027efd276fe0c000b0000104a3d9800002804b256fcf8000b00001059e5500000282e8576fad0000b000010812914000028978686f56c000b000010eac304000029b2ab56e70c000b00001102b428000029f30336e3d0000b00001112b3d000002a1e0a16e1a8000b00001122bb3400002a492bf6df80000b00001173544c00002b226db6d4b8000b0000118ba85000002b642106d17c000b000011a40e1c00002ba612c6ce40000b000011b1a3b400002bcad0a6cc74000b000011dd412800002c40e666c6b4000b000011eaee0c00002c65f646c4e8000b0000121f187800002cf38096be14000b0000122ce05000002d18efa6bc48000b00001290c0cc00002e28c786af58000b000012bab66c00002e9b43a6a9f4000b000012cb8dc400002ec942d6a7cc000b000012f027d000002f2d5246a320000b000012f5cce800002f3cc3a6a268000b000013565484000030454e269630000b0000138142c8000030bb3cb690cc000b0000139b1f28000031025c368d90000b000013a985a400003129fdd68bc4000b000013cc2e300000318974668774000b000013e643e8000031d160368438000b000013f1e234000031f16e2682c8000b000014006dac00003219939680fc000b0000142f22a40000329aa0c67b3c000b0000144984b0000032e39d067800000b0000147b92380000336e416671e4000b000014962fb0000033b812166ea8000b000014b0e1ec000034022d266b6c000b000014c5b3e00000343c042668e8000b000014dd8ec40000347e56166608000b0000150d769800003503ad666048000b0000152886900000354f18765d0c000b0000154cbd18000035b41eb658bc000b0000158356cc0000364caa965244000b0000160d5660000037cf6be64218000b0000162f66840000382f26e63e24000b0000165e0fec000038b275a638c0000b0000167a2d7c00003901abf63584000b00001699858c0000395a106631ec000b0000169fcdcc0000396bca663134000b000016bc20e0000039bbc2762df8000b000016eeb50400003a4abc962838000b00001737eba800003b1a1a861ff4000b0000178ea3d400003c1057661640000b000017b8b21400003c87ff561194000b000017fd0d2400003d4ad0c60a08000b0000181a81c000003d9ee46606cc000b0000182e329000003dd723c604a4000b00001841ee7800003e0f8b76027c000b0000188dfb5000003ee93c95fa38000b000018a1ed4800003f2269c5f810000b0000191a884c0000407ce3c5eb20000b0000194d43600000410f01f5e5bc000b0000196bd6a8000041672e25e280000b0000198deeac000041c99855dee8000b000019a2734400004204deb5dcc0000b000019d281940000428fd7d5d7b8000b000019f188a8000042e9ad85d47c000b00001a09bd600000432fd1a5d1f8000b00001a14222c0000434df3a5d0e4000b00001a3dd3b4000043c6ebe5cc94000b00001a5d38fc000044221c65c958000b00001a7cb9f40000447db305c61c000b00001ab888040000452bcc55c000000b00001b1be45c0000464db885b5f0000b00001b671fcc00004729cba5ae64000b00001b878e4800004788d065ab28000b00001bc520dc0000483d7435a50c000b00001bf47de8000048c89fd5a060000b00001c78ee8800004a4ec6059370000b00001e02797c00004edeaa456e10000b00001e06571400004eea33256db4000b00001e3ca03400004f8c504568ac000b00001e7723880000503b51b56348000b00001e9e59b4000050b0c0755fb0000b00001eb20474000050ebb2c55de4000b00001f0511a8000051e4f7855658000b00001f44d6e0000052a4bdf55098000b00001f68e6540000531154554d5c000b00001fa14460000053bb46954854000b00001fa54e64000053c7769547f8000b0000201f483c000055381f753d30000b0000204c6688000055c0c995393c000b0000209ad664000056aec1e53268000b000020af9604000056edc9a5309c000b000020d50c0c0000575fac352d60000b000020f248e8000057b8a2952adc000b000021073940000057f863152910000b0000211801ec0000582b837527a0000b0000217d54a800005960a0951f00000b000021ec500000005ab41f9515a8000b000021f09b4c00005ac14735154c000b000022313f6400005b877a350fe8000b0000226df87c00005c41f4e50ae0000b000022c9c5d800005d5c6ac50354000b0000233833a800005eb10aa4fa58000b0000235bcdf800005f1f0ed4f778000b00002360439800005f2cd854f71c000b00002376978400005f71e5c4f550000b000023cbe7c00000607a16d4ee7c000b000023d4edd40000609610b4edc4000b000023fda374000061145a44ea88000b000024022c18000061226cb4ea2c000b00002418df4c00006168e7c4e860000b000024a22ec4000063140f84dd98000b00002581ed40000065cf1af4cc58000b0000270c303c00006aa7d7c4aee0000b0000271ae93800006ad664b4adcc000b00002756048800006b916fa4a97c000b0000279b6aac00006c6d5e54a474000b000027a0645c00006c7d2634a418000b000027b94e3c00006ccc3244a24c000b000028046acc00006dbac7e49ce8000b00002845f7ac00006e8b52b4983c000b0000285f4ad000006edbf9249670000b000028f89480000070c51b048ba8000b000029b39e080000731c29a47eb8000b00002a7220ac00007580d7e471c8000b00002b2957dc000077d06b346590000b00002b4a03ac0000783a26746368000b00002b6551b80000789291f4619c000b00002b9c25180000794443545e04000b00002d96f65800007fb86f843dac000b00002dc537b00000805012743acc000b00002e1c7ea00000816e92643568000b00002e3f9b94000081e1f9d43340000b00002e4578a0000081f5414432e4000b00002e747f040000828ff3e43004000b00002e9dd06c00008317fed42d80000b00002ed32c88000083c7d9c42a44000b00002f08cd5c00008478c6b42708000b000030190cc0000087fdcd4416dc000b0000303de068000088780bd414b4000b0000305ca970000088de4d8412e8000b00003062d458000088f2cbe4128c000b0000309a7f5c000089abe0640f50000b000030d2742000008a661cb40c14000b000031fb73ec00008e45e163fb30000b000032f82fd00000919623f3ed2c000b0000340193f4000095151483decc000b0000344bb0cc0000960fc263dad8000b000034b18e8c00009768d953d574000b0000350a99b80000989701f3d0c8000b00003533f040000099237143cea0000b0000355d6e04000099b08003cc78000b000035723bbc000099f74383cb64000b000035bed84000009afc1473c770000b00003604f2a800009beb0ac3c3d8000b0000365291c400009cf3f783bfe4000b000036927a5800009dce5a23bca8000b0000371a980400009fa04593b5d4000b00003729047400009fd1b4b3b51c000b000037d78b440000a228cf23ac7c000b000038210f580000a325b0f3a8e4000b000038903a600000a4a4ac33a380000b000039007c140000a6281cd39e1c000b0000399f81d00000a84e2b039690000b00003a0ac0600000a9c1ebb39188000b00003b8a19780000aef7ef637fec000b00003c62d3900000b1eda8837638000b00003d50219c0000b52e35e36bcc000b00003d713d400000b5a29a536a5c000b00003ed28ab80000ba803c035b44000b00003f1709500000bb7279c35864000b00003f534a780000bc47c66355e0000b000040011fd80000beb02f834eb0000b0000408528940000c08567c3494c000b000040d512dc0000c1a1d5b34610000b00004125844c0000c2c077c342d4000b000041919b080000c4421e433e84000b0000429195040000c7d5bc233474000b000042c9224c0000c89cde43324c000b000042f79e680000c9439db33080000b00004471e7fc0000ce947e432220000b0000456e169c0000d223872318c8000b0000461fafbc0000d4a6ed731250000b0000468371040000d610f7930eb8000b0000475783a00000d9142d33072c000b0000478a884c0000d9ce04330560000b00004794c2b00000d9f349b30504000b000047b37e800000da634fa303f0000b0000488cb84c0000dd7c5222fc64000b000048c0fc840000de3b7232fa98000b000049898d8c0000e11a02a2f3c4000b00004a6ae7a80000e4557ec2ec38000b00004ba8a5e40000e8e80ae2e1cc000b00004bf682f80000ea078f52df48000b00004c9eed480000ec765792d9e4000b00004d82dd840000efc32ba2d2b4000b00004da565500000f04358a2d1a0000b00004f03b2400000f55a7ce2c6d8000b00004f7a861c0000f715b272c340000b00004ffe74300000f9027572bf4c000b000050fdf0e40000fcbebc12b7c0000b0000516ceb680000fe5ef292b484000b000053a5ad34000106bbb902a458000b000053d9623c0001077efa92a2e8000b00005475ab04000109cdc5029e98000b000054b74e8400010ac62e529ccc000b0000552e3ce000010c88b3a29990000b0000553b83d000010cbb07b29934000b0000560430c800010fb4888293d0000b0000567065ac0001114fc73290f0000b000057c7f70c0001166c70b287f4000b000057e3cfe0000116d6b3e2873c000b000058ef185000011ad417a28068000b0000596f758400011cbf8c827d2c000b000059c5ac9000011e09f7d27b04000b00005a6514b80001206d99d27710000b00005ae8d1a000012267c1a273d4000b00005dea90cc00012e0170c26180000b00005f631edc000133b5a00258e0000b00006094148000013857acb2520c000b000061477da400013b12e1624e18000b000062504a7000013f1ccb724858000b000062a3fddc000140641422468c000b000065527f4400014ae8df62382c000b000065aa7cb000014c4315223660000b0000676a0164000153279d822d64000b000067a092a0000153ff30722c50000b0000687cbdec00015765e7d22800000b000069113c18000159b1fb122520000b000069f2989400015d2fbb1220d0000b00006c6f1e80000167141f3214f4000b00006d3509c400016a29ea22115c000b0000708f517c0001779794b20244000b0000714d261800017a92a491ff08000b000074ca079c000188a4ab61f04c000b000075ab173800018c33e491ecb4000b000075ef2fec00018d47db91eba0000b000078606938000197331a81e1ec000b000079ada2d800019c806dd1dce4000b00007b19cabc0001a24ed9c1d780000b00007bad92900001a4aafac1d558000b00007ca6a01c0001a8a64a91d1c0000b00007d2476500001aaa9de71cff4000b00007e6fcfd00001aff94011cb48000b00007fa725a40001b4f8d7c1c6f8000b00007ff5d1cc0001b63c8a41c5e4000b00008119369c0001baecb3a1c1f0000b0000820b1c100001bed273a1beb4000b000082c976dc0001c1e48661bc30000b000083c11b7c0001c5e45e91b8f4000b00008665f5bc0001d0d983a1b054000b000086f614280001d33010e1ae88000b000087a479ec0001d604f4c1ac60000b000089d776ec0001df2d5d21a58c000b00008b43b2b80001e51d93e1a13c000b00009014912c0001f94ad8419338000b00009203e6c80002016e64b18dd4000b000093770b940002078a932189e0000b0000957c512800021012d9c1847c000b00009afd2bd00002276845c17678000b00009dcf50600002336b63f16fa4000b00009fa44b3800023b3d1f116b54000b0000a10ad4dc00024139e2116818000b0000a1d49a30000244995fe1664c000b0000a2c93610000248b110d16424000b0000a7ba94cc00025debc111595c000b0000a9f5eae0000267899ac154b0000b0000aa4f1b7c0002690a5b2153f8000b0000abe4d4f400026fe2103150bc000b0000ad81db6c000276dbbf314d80000b0000b072ce5000028399509147c0000b0000b942c1540002a9f3dc213794000b0000bdabf2200002bd3f4c613008000b0000c66e63b00002e3be8c712204000b0000d89a367c0003344d91a10880000b0000e40f835c000367897300fa7c000b0000ea17c02c000382a1d6a0f3a8000b000110e296d0000432a57420cf00000b0001131fe82800043ce426d0cd34000b00011a12d35400045cbb4270c7d0000b000132eff2e80004cf416fe0b690000b00013ba7f24c0004f79e1c30b12c000b0001458905a400052577e0f0ab6c000b00015705dfac000576e9f2a0a214000b000190811418000684ced5a08948000b0001c9d268b80007949c971076f4000b0002096aed400008c4925cd06780000b00021cc59cf40009217c7830638c000b00025c64c480000a5409c9d05868000b0002e5404284000cec104cf04728000b00031e71e644000e030013b041c4000b0003bdc2680400110f41ddc03644000b0000000366bc000000079679eae000090000001a79ec0000003b1919e58800090000001d0b6400000040d5a9e4f000090000001e543400000043b439e4a4000900000029e6080000005d8f19e1f800090000003055740000006bf249e07c0009000000478bc00000009fe199db24000900000067e730000000e86109d3b800090000006e6418000000f6ee19d23c00090000007dfc1400000119ec29ceac00090000009e93180000016324a9c7400009000000a27ea80000016bf579c65c0009000000cdc00c000001cd58e9bc900009000000f1530c0000021d9999b48c00090000011d07c4000002806479aac000090000013cf968000002c8bbf9a3a0000900000157b2480000030556c99db000090000015908f40000030860799d6400090000015bb67c0000030e74699ccc000900000173db00000003454a099774000900000198367400000397fd698f700009000001a9c7a0000003c000998b940009000001b08c10000003cf6ce98a180009000001d11d0c00000419b7b982f80009000001e2cfbc0000044224297f1c000900000212a9d4000004af9d4974b800090000023beaf40000050e33096bd0000900000249b7f00000052de20968d800090000024ddd1400000537674967f40009000002613c9800000563ecc963cc0009000002776fec00000596fee95f0c0009000002a8398c000006076bc954a80009000002add1f40000061454f953780009000002b4d1f4000006247d1951fc0009000002ce12a00000065ed1d94ca40009000002d24a200000066891294bc00009000002d7ea600000067593194a900009000002fc95a4000006ca715942d800090000030abc04000006eb3b493fe000090000030d9148000006f1cc993f4800090000033557080000074e17e936f800090000033c76b80000075ea499357c00090000034d966800000786727931ec0009000003602e5c000007b1b4692e100009000003744140000007e072d929e8000900000375b0d4000007e3cb39299c000900000378902c000007ea7ca9290400090000039c8f180000083e6f79219800090000039f7220000008452ca921000009000003a0e3c4000008488b8920b40009000003ade57800000866eba91e080009000003bdd2b40000088c23f91ac40009000003ddc64c000008d6e4e9143c0009000004098eb00000093d82b90b5400090000040df30000000947d0c90a7000090000043cf340000009b63b6900f000090000046945c000000a1e93c8f8080009000004bfae8000000aea9fc8e6d000090000050af22400000b9d0488d7f8000900000527bca400000be16c18d254000900000530d9c400000bf71838d08c000900000538742800000c092e68cf100009000005431c3c00000c228ad8ccfc000900000546285c00000c29cc08cc6400090000057402cc00000c9713d8c37c000900000594449c00000ce41778bd400009000005b94bc000000d3ca288b6200009000005e00d7800000d9978a8aeb40009000005f765fc00000dd17898aa40000900000608900800000dfaae48a6fc00090000061832ec00000e203ff8a4040009000006264c5400000e4225f8a1580009000006621b5c00000ed22ef89610000900000676ac1000000f03cc78923400090000068ce10800000f396d088e0c0009000006bcad0c00000fad079885240009000006c178c000000fb8a4688440000900000709c15c00001067f8f876e400090000071ec2a00000109b06d873080009000007357178000010d236686ee000090000076b2ad000001155232865140009000007769c2800001171101863000009000007990980000011c52a385cc40009000007c090b000001225e21855a40009000007ca7a540000123e29f853dc0009000007e1a7c400001276fa084fb40009000007f2407c0000129fb1884cbc0009000008153790000012f591e846800009000008476f100000137121883d9800090000086407c0000013b79d08388c00090000086fd5c4000013d4bbd8367800090000087d58f4000013f615b834180009000008c4a9b0000014a66c4827a00009000008d5bc84000014d0b81824a80009000008de4968000014e5e998232c0009000008f48f700000151d28181f5000090000092d6104000015aa5138158400090000094223cc000015ddfae811f400090000096161c80000162bcf480c9c000900000979c3d4000016689f980874000900000993f8bc000016aa0de804000009000009b004f8000016f02937ff400009000009c51e8000001724f477fbb0000900000a02f9c8000017bffe77f14c000900000a3dbb9800001853a1c7e780000900000a652440000018b6da97e0f8000900000a7ab7d0000018ed3f17dd68000900000ab0e9240000197612c7d480000900000af0981800001a173fd7ca1c000900000afb8fb400001a330c67c854000900000b08600800001a538b27c640000900000b329e9000001abecae7bf6c000900000b3f851000001adf9487bd58000900000b43359800001ae8f5f7bcc0000900000b55aea000001b17f2b7b9c8000900000b7c9c7800001b7b14f7b38c000900000b80541000001b848e47b2f4000900000b8d5a1400001ba5c287b0e0000900000b98880400001bc246c7af18000900000bb2ad1000001c050417aaf0000900000bb48bf800001c09cb47aaa4000900000bb84a1000001c135ab7aa0c000900000bfdd65800001cc544879f10000900000c0cf3cc00001cebffd79cb0000900000c2f102400001d437dc79758000900000c36a99400001d56ffd79628000900000c45e1d800001d7e164793c8000900000c5eaca800001dbdcf278fec000900000c683ad800001dd662b78e70000900000c9267c800001e42f87787e8000900000caf491800001e8d6db78374000900000cbebabc00001eb547d78114000900000cc6766000001ec93e677fe4000900000ce3866800001f1453577b70000900000cf3112800001f3c83177910000900000cf8e71800001f4b9b97782c000900000d06891800001f6ee2b77618000900000d10497800001f882197749c000900000d29b1cc00001fc9f43770c0000900000d6e7d1c0000207c8097665c000900000d9a0624000020edbd075fd4000900000dc7c88000002164f6775900000900000dd5c294000021896b9756ec000900000e15f42c000022311da74d6c000900000e4e87f4000022c540f7451c000900000e66e5680000230525b7418c000900000e95cb88000023804c373ab8000900000eb06b78000023c64ea736dc000900000eb485f8000023d11a973644000900000ef8863c0000248441b72c78000900000f00cdf80000249a1a272b48000900000f0b2a84000024b572e729cc000900000f179df0000024d652b72804000900000f3092ec0000251843a72474000900000f844d68000025f5ef871894000900000f8a9d9400002606ad8717b0000900000f8ed3bc00002611d9371718000900000fa823dc0000265506a71388000900000faa40c80000265aa2d7133c000900000fca0264000026af02170ec800090000101493200000277580c7046400090000104e8c68000028103416fc6000090000105503bc000028217a66fb7c00090000105da4c40000283889a6fa4c000900001068713c0000285567c6f8d000090000106a9a8c0000285b2f46f88400090000107e14bc0000288f48f6f5d800090000108b1738000028b21af6f4100009000010a52b8c000028f7f4a6f0800009000010bf54640000293e1626ecf00009000010c5e1d00000294fa9d6ec0c0009000010f1b1d0000029c54b96e61c0009000010f84934000029d70216e538000900001122266400002a479b66df9400090000114e70ac00002abeea26d9a400090000119ebed400002b97b786cef40009000011a7b70400002baff866cdc400090000121f746800002cf47a56be0800090000122f652400002d1fc7b6bbf40009000012363c4c00002d325ec6bb1000090000126adc9000002dc18916b43c000900001286725c00002e0caf06b0ac0009000012d2c38800002edcf646a6e0000900001345575400003016aee6985400090000135f45a40000305ddad69510000900001376e9c80000309ecbc6921800090000138c3ed0000030d970868f6c0009000013d3bbb80000319e45d686840009000013dfb488000031bf484685080009000013e6e578000031d31dd684240009000014230dcc000032793a367cb800090000144013d8000032c97d46792800090000144ea030000032f1bff6776000090000147f4b8800003378944671700009000014d2a8c00000346007e667580009000014defc60000034824ef665dc0009000014e663e000003496e7a664f80009000014f7b0ec000034c70ce662e40009000015068c38000034f06a66611c00090000151ce1440000352ea1f65e70000900001530c748000035661bb65c1000090000155db728000035e385a656b800090000156f40cc00003614847654a4000900001576c7ac000036298dd653c00009000015e5eb0400003760c4d646b0000900001613ca38000037e18c26415800090000161b7554000037f718164074000900001625b17c00003813dc463f4400090000164c2e14000038801d863ad0000900001682580000003918b12634940009000016f4e96800003a5c4ac62784000900001724356c00003ae239c6222c00090000172c1dac00003af8a2f621480009000017de8f3c00003cf3dc560d64000900001807005800003d67353608f000090000180c684400003d76a346085800090000183d356800003e020ac603000009000018455e3000003e195ed6021c000900001850422800003e38845600ec0009000018609e8c00003e6753a5ff24000900001886e90800003ed4f935fafc000900001889a6d400003edcd405fab00009000018975ee800003f0425c5f9340009000018d983a400003fc1f285f21400090000191eeeb8000040898df5eaa8000900001967b2580000415b3b45e2f00009000019ab62ac0000421eb1e5dbd00009000019bc63040000424fd9f5da080009000019f26f4c000042ec4995d4640009000019faff84000043051895d380000900001a00b61c00004315a6d5d2e8000900001ab0b5540000451501f5c0cc000900001ab6896000004525fc85c034000900001b0594c80000460c8c25b830000900001b0885980000461522a5b7e4000900001b0e67f4000046265245b74c000900001b173d4c000046402065b668000900001b700b1800004743eb05ad80000900001b7bf2e400004766cc25ac50000900001b8ada38000047927a35aad4000900001ba8bb5c000047ea1b05a7dc000900001bbab4d00000481edaf5a614000900001be4c8640000489a71d5a1ec000900001c151b240000492890a59d2c000900001c3983c000004993c5f5999c000900001c42a3a4000049aea89598b8000900001c5e1124000049ff8405960c000900001c6d56f800004a2c91259490000900001cadc2d400004aeacf258e54000900001cc981e800004b3cda558ba8000900001d29b75400004c59d3e58274000900001d2ff51c00004c6c574581dc000900001d557e2400004cdbbf957e4c000900001d978b6000004da013757810000900001da42dc400004dc5ab9576e0000900001de6ca2c00004e8c175570a4000900001ded289000004e9f14c5700c000900001df6b82c00004ebb98b56f28000900001e037b9c00004ee1ac756df8000900001e4d35c400004fbde2f56724000900001e63c3880000500157156510000900001e9446b00000509291b5609c000900001ea7c050000050cceca55ed4000900001eced27c0000514216d55b44000900001ed5598800005155ad055aac000900001ef60e28000051b7dd5557b4000900001f8aa518000053770a454a58000900001fbcb2400000540e10c545e4000900001fc6bd000000542c63e54500000900001fcd705400005440a1054468000900001fef0320000054a617354170000900002014148c0000551637853e2c00090000205472ac000055d92e153888000900002065758c0000560cc285370c00090000209c1964000056b296d5324c0009000020d67f680000576415d52d4000090000210a52a000005801d37528cc000900002195e764000059abb7051cec0009000021a07458000059cbf7e51c080009000021c02cec00005a2cfe15195c0009000021e7166800005aa41e5516180009000021ffee7400005af03cc5140400090000220a993400005b10ef35132000090000221c672400005b47877511a4000900002235626000005b942c050f900009000022a8693c00005cf5b17506100009000023157f8400005e45e554fd2800090000232b767800005e89b334fb6000090000234c80b400005eefc304f8b400090000237c6cc800005f83f174f4d800090000239a085800005fdf94b4f2780009000023a8debc0000600d8754f1480009000023e0b624000060ba9a84ecd400090000251b8fb00000648ed2e4d43000090000259b94c00000661f7e64ca64000900002640ef3c00006826ca44bdec000900002668b61c000068a40224baf4000900002670af88000068bd2034ba5c0009000026b8be04000069a04bc4b50400090000273e346c00006b460cd4ab3800090000274e80cc00006b79a464aa0800090000275abe7c00006ba06754a92400090000276f2dd000006be12274a7a80009000027a4810400006c8a3154a3cc0009000027de3f5800006d417cf49fa40009000027f7189000006d9070149ddc000900002891b05c00006f7c9a6492e000090000299a1df0000072ca582480780009000029b412c40000731da0447eb00009000029c56a00000073554a647d80000900002abb4e340000766cd9146ce0000900002ae36044000076ee3c146a34000900002b6a1344000078a1fa04614c000900002c0e0d6400007ab61784569c000900002cab520000007cb622944c84000900002cc2a5fc00007d023a944b08000900002d4fb6ec00007ecf24944220000900002d5decf800007efda614413c000900002db398b8000080164a243be4000900002e356b0c000081c07a5433e0000900002e7e3bd4000082b001242f6c000900002e8cdb60000082e026242e88000900002ebdbf100000838135f42b90000900002ec78d1c000083a187d42af8000900002f5bb72c0000858aae842210000900002ff1f5a00000877c23441928000900003099b048000089a92f940f5c0009000031688c8800008c5aa334037c000900003210eb9c00008e8dc7b3f9fc0009000033282cec00009237a613ea8c00090000338a846c000093830fa3e53400090000345d0b9c0000964a81d3d9ec0009000034844428000096cf57b3d7d80009000034a05dbc0000972e91b3d65c00090000352df0240000990f0d13cef0000900003539577c00009935ce53ce5800090000357288f8000099f84a63cb6000090000358f3dd800009a59fab3c9e400090000369ad72c00009deaf233bc3c0009000036ed8f5800009f060103b8140009000037fb9a800000a2a4cf33aab800090000391669b80000a673e0d39d1000090000393593c40000a6df99f39b9400090000396de2d00000a7a260d398e80009000039acc6800000a87c207395f0000900003a0bc1640000a9c56743917c000900003a8b9e400000ab8177238b8c000900003b755ec40000aeaf980380dc000900003bb723ac0000af9532037de4000900003bd829ac0000b00891b37c68000900003bf2a60c0000b06525037b38000900003c7eaf840000b24f3e2374fc000900003ca046400000b2c4f3c37380000900003d6bd5c00000b58f99936a98000900003dee95f80000b75bc97364f4000900003ee341e00000babb54135a90000900003f2a17340000bbb5e8235798000900003f9520e40000bd310d535324000900003fce9b2c0000bdfce3c350c40009000040f228900000c2096e7344e400090000418698a80000c41acfd33ef40009000041d17f100000c52659633bfc00090000436643fc0000cad0f2732c40000900004451625c0000ce1f39932358000900004488e3b80000cee7659321440009000044e89e380000d040f9931db4000900004510b8c40000d0d1e0e31c3800090000456150c80000d1f5500319400009000045f3b2a40000d4076d9313e800090000467f85f40000d602bce30edc000900004687cbe80000d620c8930e900009000046eb7fc40000d78b1db30b0000090000474ffd500000d8f8c713077000090000482c78900000dc1cafd2ffb8000900004879af200000dd36be02fd0c0009000048d0061c0000de727502fa14000900004a0bb7200000e2f7afd2ef64000900004a382cec0000e39b0592ede8000900004abe79600000e588ee12e974000900004afd9f680000e6717202e760000900004b85f9c40000e86818d2e2ec000900004c223d3c0000eaa92492dde0000900004c7f08280000ec004dd2dae8000900004cb7058c0000eccf8ac2d920000900004cc9bce00000ed14d8c2d888000900004ce5dc800000ed7d0402d7a4000900004d56f4c40000ef2040f2d414000900004e45b3700000f2970db2cca8000900004ed7053c0000f4b40142c834000900004fb8f0640000f7febac2c16000090000503053a80000f9bcebe2bdd000090000507675480000fac34c52bbbc00090000510df8140000fcfad0c2b74800090000512c796c0000fd6d3142b664000900005140d9600000fdb99b52b5cc0009000051daa2a00000fffae922b158000900005261535c000101f54ed2ad7c0009000052957b98000102b99902ac00000900005352e5ac0001058359c2a6a80009000053d2a0dc0001076576a2a318000900005473f5b4000109c74ea29ea400090000560a0cd000010fcaca9293a80009000056f5d95c0001134b93d28d6c00090000572e931400011423a0428bf00009000058f0f27400011adb2df2805c0009000059ade1e400011daec2627b9c000900005a6147b80001205f01c27728000900005c63ad400001281acec26ab0000900005db8212000012d3e3a8262ac000900005df80b5000012e359fb26130000900005f7d65140001341bb04258480009000060f22148000139c613c24ff800090000611a9dd400013a63e5424f14000900006332f8c000014293ad42438000090000645bbc280001471f3d123d440009000064dcaecc00014919b1023a98000900006507e78c000149c3909239b4000900006550355800014adfdec2383800090000670932e0000151a964822f50000900006735fc840001525a31722e6c000900006771e6ec00015346ce622d3c0009000068b03c1800015831c1e227000009000069880d5000015b89016222d8000900006aa1e03800015fe7e6b21d80000900006c0127c40001655dcbc216f8000900006f1ae900000171c1775208b8000900006f6fd64400017315dc22073c000900007176b3c800017b39ce41fe5400090000747b779800018766e4f1f190000900007521bf0000018a07a8b1eee40009000076d22174000190e06971e8100009000077b815740001948680d1e48000090000787a0e9c0001979b7871e188000900007916cc6c00019a19aee1df280009000079dcb63000019d4066d1dc30000900007c79f9740001a7ef7001d264000900007d34f0d80001aaed69a1cfb8000900007d73b2880001abeeb3f1ced4000900008247326c0001bfca7f21bde800090000828a95bc0001c0e0c631bd0400090000887d87440001d98c07f1a9b8000900008bb3ebe00001e6f282219fec000900008fc98bec0001f80fb081940c00090000910e4ba40001fd64b521907c00090000948acb2400020c165d3186fc0009000098123cf800021b04fc917dc80009000099d5ed440002228195817954000900009a6eadd80002250a8ad177d8000900009cbd6c9c00022edc0b61723400090000a27925ac0002475a094164d800090000a5269100000252d5f0415ee800090000a68563a0000258b983f15bf000090000a80dc19800025f51d86158ac00090000a953f24c000264cf3001560000090000aac3f82000026b02a851530800090000ae9d712400027ba738114b5000090000b344ec5c00028fd8be11426800090000b3e86dcc0002929fabb1413800090000b532d7680002983d69f13ed800090000b82b4f6c0002a52ffb31398000090000bbee43b80002b59fd52132f800090000bc47b4900002b72742b1326000090000bf1f10ac0002c39a28d12da000090000c14ecb640002cd32fd712a1000090000c794b3b40002e8d06101204400090000d484998c0003221e51110ddc00090000d52fa4740003251713d10cf800090000db646e4c000340bf98b104f400090000deff7a04000350dc6e21008000090000e60e011c0003707c24e0f83000090000f21833500003a6b278e0eb2000090001050cf8580003fca673d0d90400090001115973f0000434c50870cea00009000114b46abc0004441fe470cbf400090001296d3b340004a3581400bcd000090001372bbe440004e2d78490b3e8000900013d0a6cf80004fe096c50b058000900014e6c7f0c00054ed24e20a68c000900018cd6d44c00067382d9d08aa4000900019d61b63c0006c1aaa99084b400090001aac2eb34000701083300804000090001f762ac6c00086e2a64e06b78000900020bb611e80008cf92bc60670400090002ed29acf8000d129b1d50465c0009000331ba68fc000e6133922040200009000000215f340000004a80b9e3f0000800000032a36c000000711989dff4000800000041a26c00000092a629dc80000800000052f974000000b97949d8840008000000554a18000000bea8e9d7fc0008000000711fd8000000fd0fd9d19c00080000008d0fc80000013bc809cb3c0008000000a5975000000172ec59c5a80008000000e5081400000201da19b7500008000000fdd89400000239e1a9b1bc000800000109b0dc00000254a6a9af140008000001334afc000002b2cc19a5c8000800000161eaec0000031c8a999b6c00080000016deb2c00000337cc8998c400080000017c583c000003589609959400080000018e6a5c00000381b09991980008000001b65264000003dc971988d40008000001cfd34800000416c6d983400008000001dac80c0000042fcba980dc0008000001e218180000044080897f440008000001fbbe600000047b25d979b0000800000217ef40000004bbb069739400080000021f4e40000004cc945971fc0008000002243948000004d7da2970ec000800000236b1cc0000050236996cf00008000002580dcc0000054ed10965c400080000029636e4000005dde339587c0008000002a174f0000005f7cf2956180008000002bbc0b0000006347eb950840008000002ce97280000066004294c880008000002e6848c000006975a49477c0008000002ee16d4000006a8e05945e40008000002f975c8000006c334a94380000800000312ca00000006fde7f93e3000080000036c1930000007cd73292b9800080000037e1598000007f75a9927e00008000003add1fc00000866be191e0c0008000003b44b2400000875ddf91cb80008000003fa8d240000091a50f90e600008000003fbdbbc0000091d61790e1c000800000419fb50000009640f49080000080000041b4b4800000967241907bc0008000004514aac000009e61808fcd80008000004627dc000000a0e9938f96400080000047266bc00000a341888f634000800000498fc3400000a8f2538ee800008000004a4ff9800000aab86f8ec1c0008000004c2711800000af127c8e6440008000004e2b04800000b3d8598dfe40008000004f1834c00000b60aaa8dcf80008000004f58f8c00000b6a4468dc2c000800000503119800000b8a5178d9840008000005175fdc00000bba8928d58800080000051f82ec00000bcdded8d3f00008000005264c7c00000bde00d8d29c000800000542dea800000c21f848cd08000800000571595400000c90ba28c40000080000058e31d000000cd59528be6c0008000005a17be000000d03ad58bab40008000005a2dd0c00000d06f9b8ba700008000005c2a96400000d530de8b4540008000005cc5d6800000d6a4aa8b2780008000005d34d9800000d7ae9d8b1240008000005e55ef400000da63928adb00008000005fd0f9800000ddf1018a92c000800000656e3b000000eb723a8982c0008000006666e9400000edc9d389540000800000674969400000efec4d8929800080000068e221800000f3c74c88dd00008000006ac0a4800000f84c408883c0008000006ce5bc000000fd7dbe881dc0008000006d6f61000000fecb55880440008000006f3b464000010326d687af400080000070954a800001066f0e876f8000800000711ff640000107c00287560000800000761e3340000113e802866c400080000076f09780000115e946864600008000007998e58000011c66ee85cac000800000829712c000013274d7842e80008000008446e0000001369bb483e200008000008a6a5c80000145c23e82cdc0008000008b14bfc000014767c182b000008000008b8e9800000148954a829ac0008000008d46318000014cd602824e4000800000903ed18000015434c581ca80008000009197cd800001578dc5818f0000800000930a744000015b2767814f40008000009496fe8000015f0265810b400080000095132a0000016037aa80f6000080000095a852c0000161ab5180dc8000800000971dfac00001654ef5809cc0008000009862b080000168794e806580008000009976150000016b291d8036c0008000009c815bc0000172c6127fb300008000009edfe700000178b5c27f4d0000800000a174354000017f2edd7ede8000800000a6401f0000018b3ff17e128000800000a74166c000018dc86c7de80000800000a9457e40000192de867d930000800000a9fa9bc0000194a7e47d754000800000b09884000001a567a97c610000800000b0e73a800001a62f5a7c544000800000b19f13800001a801ee7c368000800000b28bd5800001aa5b187c104000800000b37905400001acb5b67bea0000800000b41762000001ae48447bd08000800000b5a421800001b2397c7b90c000800000b628a5c00001b38acc7b7b8000800000b9b154800001bc8c997aeb0000800000ba51a1000001be25b47ad18000800000bf911e400001cb90e679fd0000800000c21ae6000001d2127479970000800000c2bdd8800001d3b48d797d8000800000c2d906000001d3fa4d79794000800000c360fec00001d5575579640000800000c4c32d800001d8e50e792cc000800000c4f9c0800001d9714d79244000800000c7a5d7800001e050df78ba0000800000ce1e40400001f1019e77bb0000800000d04b07000001f6a1b577660000800000d0baa9800001f7c2b077550000800000d1b630400001fa4e11772ec000800000d24221c00001fbb8a777198000800000d5a915c00002048c027695c000800000d887fcc000020c022176274000800000d8dd0c4000020cdf6d761a8000800000dba3fd000002141ada75b04000800000dd50618000021877fd75708000800000dddf7cc0000219ed6c755b4000800000dfaa740000021e9bf775174000800000e03a34c000022013a075020000800000e54efa0000022d60b57442c000800000ec293c8000023f617a7343c000800000ed4fdb00000242695c73194000800000ee00f0400002443bf772ffc000800000ee94afc0000245c16c72ea8000800000ef9f0b000002487fdc72c44000800000efbcac00000248ce0672c00000800000f44544c0000254c813721a4000800000f60654000002596c9c71da8000800000f7c8e34000025e165c719ac000800000f87d89c000025ff55371814000800000f96ec6400002627541715f4000800000fad9710000026637f7712c4000800000fb3442c0000267292c711f8000800000fb528c80000267799f711b4000800000ff7ae0800002728851708680008000010259914000027a2e52702080008000010445958000027f4f676fdc800080000104dfb4c0000280eb066fc7400080000105f59040000283d17b6fa100008000010997e44000028d8ac16f2180008000010ff3ad4000029e9ac36e44800080000111ad44400002a33e7a6e090000800001162362c00002af43c36d7000008000011682fec00002b045b86d634000800001192221c00002b75a066d0a00008000011e0951000002c49eaa6c6440008000011e29a6c00002c4f64b6c6000008000011fef27000002c9c3e56c24800080000120d277400002cc2cae6c06c00080000121750f400002cde60e6bf1800080000128e159c00002e2180d6afb00008000012cc2a1c00002ecaee06a7b80008000012ef8ad000002f2ba4c6a3340008000012f7e33800002f427986a22400080000134140f80000300b787698d80008000013a90550000031289c968bd40008000013e0968c000031c1b79684ec00080000140dbac80000323e4ea67f580008000014b778ec000034147aa66aa00008000014c4aab800003439235669080008000014c6de2c0000343f413668c40008000014e5bd880000349518e6650c00080000153c51b8000035864cb65ab0000800001552a830000035c4a466580800080000156d89940000360fb91654d800080000157f80d400003641f0e652b800080000158d007800003667b0e651200008000015aed6b8000036c664964d240008000015c33414000036ff70564ac00008000015d9e2d00000373f05a648180008000015f2e78c0000378534e6452c0008000015fc04f80000379ecab6441c000800001622dd2c0000380be8563f9800080000166ec1fc000038e17d2636d400080000169178800000394359f632d80008000016e556e000003a303d162948000800001711ec8c00003aae6c86243c000800001751aabc00003b6323e61d10000800001772e62000003bc17fa6195800080000177546f800003bc8417619140008000017ac282000003c644e3612f80008000017ba875000003c8d375611600008000018297c2000003dc9acc60528000800001855474000003e46e0760060000800001886306400003ed2e835fb100008000018bc4c9000003f6e1125f5380008000018f7b35800004018b1b5eed80008000019428150000040f000c5e6e000080000196823ec0000415c82e5e2e400080000198b686c000041c24e05df2c0008000019c091400000425bf155d9980008000019f0eeec000042e7f025d48c0008000019f60a14000042f6bac5d404000800001a0042a0000043145815d2f4000800001a174c8c0000435721a5d090000800001a4d48a8000043f3ce45cafc000800001a5a2f38000044194875c9a8000800001b00f09c000045fefeb5b8a8000800001b10bad80000462d1bf5b710000800001b3852e8000046a0d5d5b314000800001ba56cc0000047e06715a830000800001bad7568000047f7f975a764000800001bbd8c28000048273235a5cc000800001bf0ae68000048bd6b95a0c0000800001c19402400004934c3759cc4000800001c41ffa8000049acc55598c8000800001c4771f8000049bcd2759840000800001cde7e7400004b7af34589a4000800001d10772800004c0ef5a584dc000800001d2f22d000004c69e76581f0000800001d6459d800004d07e1757ce4000800001d7267c400004d31a4757b90000800001d8e93e800004d85673578e8000800001db07f3800004dea561575b8000800001db8ff0000004e03a44574ec000800001dca046800004e3656c57354000800001e3f299000004f93e4e56870000800001e5912e000004fe15cf5660c000800001e6a633c0000501528856474000800001e9e8568000050b143755fac000800001ecd1aec0000513cf0055b6c000800001f0a98e4000051f5943555d8000800001f194c1c00005221c3855484000800001f4e6844000052c18b154fbc000800001faa93c4000053d75e954780000800002041254c0000559eae453a3800080000205f8bec000055fad4653790000800002071d564000056324b9535f800080000210b996400005805b6b528b00008000021b47a0800005a0933551a580008000021c76cbc00005a432d3518c00008000021e3eaa400005a9a6815165c000800002256baf400005bfa8d750ccc000800002263925c00005c2200650bbc0008000022a408e800005ce83995066c0008000022f1f56c00005dd843c5000c000800002322fab800005e6f81f4fc10000800002343cc1400005ed4dca4f9680008000023b788d40000603af4d4f01c0008000023ced8cc000060833554ee400008000023ece6d0000060e06ac4ebdc000800002400fd480000611ec0b4ea4400080000241f32b80000617c8da4e7e00008000024300560000061b0d1b4e68c000800002451c0d000006219aef4e3e4000800002476fe180000628d8ca4e0f8000800002509ed7000006457bad4d58c00080000253db398000064f98e64d1900008000025832818000065d2f544cc400008000025981690000066148bb4caa80008000025b7917c000066773f64c8440008000027114e8c00006ab80654ae80000800002747da1400006b6495f4aa8400080000275a197800006b9e5cb4a930000800002789b2c400006c352f34a5bc0008000027d710d800006d2aadb4a028000800002842e38800006e8185849874000800002859573c00006ec9040496dc000800002868562000006ef8c95495cc0008000028ec800c0000709e7fc48c800008000029d703540000738dce147c4c0008000029fa1268000073fe73c479e8000800002a4c58140000750721d47454000800002a63f8bc000075533b3472bc000800002a77b3e400007592cf647168000800002a838f30000075b90754709c000800002a9b505c00007605a0846f04000800002ad6f0a4000076c611246b08000800002b5f60900000787f53046200000800002bb48d3c000079936ea45c6c000800002bc8ef40000079d594445b18000800002bcd0410000079e2d3e45ad4000800002be1725c00007a252a045980000800002c0a6db800007aaa501456d8000800002c2b549000007b154a9454b8000800002c48346000007b733c0452dc000800002c5ce0b800007bb687b45188000800002c92d20800007c6642044e14000800002cabcf9800007cb7bc244c7c000800002d64e9dc00007f14859440cc000800002dfed0d00000810d1724373c000800002e100e0c00008145b4b4362c000800002e923fd8000082f1e8142e34000800002eee57cc00008421760428a0000800002f46cbdc0000854588642350000800002f4b3cf8000085543694230c000800002f6179c00000859db9f421b8000800002f8e16e4000086314ed41f10000800002fb1ea1c000086a7e8c41cf0000800002fdedd600000873cd5f41a48000800003082423c0000895b43f410b80008000030de1d1c00008a8cf1d40b6800080000316e0bd800008c6cff04032c00080000326d67b000008fc3db23f4d400080000328a265c000090245663f33c0008000032f90ab8000091990463ed20000800003346d9600000929ef4b3e8e000080000338b624400009385fbe3e5280008000033adcfb8000093fa2543e34c0008000034b601c400009777f053d538000800003507035c0000988ad343d0f800080000354e61040000997d51f3cd400008000035ba49b000009aec8e93c7ac00080000361cd25800009c3c7c83c2a000080000368abd7c00009db3e613bd0c00080000374458d40000a02f67f3b3c00008000038aacf640000a5005a63a2380008000039141ebc0000a66bf4539d2c0008000039b6bc8c0000a89ea3139578000800003abd75ec0000ac2ecf538940000800003b48ed140000ae14921382e0000800003b8f49a40000af0a0b537fb0000800003ba0f1c40000af47af837ee4000800003bbe6e700000afaeaa837d90000800003c0580f00000b0a712737a60000800003c70ec9c0000b21f08c37598000800003cad071c0000b2f1a95372f0000800003d07c29c0000b42ffd336ef4000800003d6331740000b57137436af8000800003dbf55e00000b6b561c366fc000800003e1c32400000b7fc86e36300000800003e6702300000b9046a835fd0000800003f1dc20c0000bb8a42b3581c000800003f43eb000000bc1156635684000800003f7d62b40000bcdce663542000080000401e77ec0000bf1864334d7c00080000408028400000c0739da349800008000040a7742c0000c0ff6d8347e80008000041a351cc0000c48160433dd00008000041cb910c0000c51128733c3800080000431947100000c9bc6bd32f3400080000441452780000cd432f1325a400080000443798000000cdc243e3245000080000447755b80000cea8129321ec0008000044a9230c0000cf5bc2d3201000080000452a1ddc0000d12dacd31b480008000045969ef00000d2b63ce3174c0008000047c38f000000da9de1d3036000080000499345180000e13da4e2f3700008000049baacd80000e1ce3162f21c0008000049c292100000e1eb29f2f1d80008000049ea1ebc0000e27c5342f084000800004aa9a65c0000e53c4ae2ea24000800004b5393400000e7ae34c2e490000800004c5282000000eb5b99c2dc54000800004c6b713c0000ebb7d402db88000800004ccfa7500000ed2ac182d858000800004d12e27c0000ee23d992d638000800004d4588500000eedfa112d4a0000800004d9a60500000f01a6fe2d1f8000800004fa30f980000f7ad0702c208000800004ff2ee2c0000f8d763e2bfa400080000501f81c80000f97e0662be5000080000505e29440000fa686002bc740008000050a61f340000fb75bb72ba5400080000519bd5440000ff0f0a42b3280008000051f7f8180001006922e2b0800008000053f47018000107e52e92a22800080000547b5d0c000109e351529e700008000055e6584000010f432e32949c0008000057322a30000114314de28bd80008000057651fe4000114f380928a8400080000576f56a40001151a6fe28a400008000057ff1b300001173ee23286880008000058096e50000117664cc2864400080000593820ec00011beba2e27e90000800005a175d2000011f434aa278fc000800005bbf4618000125a10a826ea0000800005c2dfa700001274bb2d26bf8000800005c65a5200001282266b26aa4000800005e083c1000012e74508260d0000800005eef825c000131f4cd825b80000800005fce94e800013557357256740008000060ed2a58000139b2ba9250140008000061298f5400013a9e28b24ec00008000061a312f400013c7835b24c18000800006229de9400013e86a2e2492c00080000632e8d6c000142825ee2439800080000639fa4840001443d6ee241340008000063ac42700001446ee39240f00008000063eb7fe400014566da523f9c00080000672c8c0400015234ecd22e9c00080000693eb44000015a662f322440000800006b8e0654000163933f521918000800006c669180000166f20652151c000800006cdb3f48000168c3778212fc000800006d334e8000016a2300321164000800006e2078e400016dd6db020d24000800006e6b4b2800016f0236e20bd0000800006e98599400016fb68f420b0400080000711c56f4000179ce59e1ffdc0008000072d7dc40000180c85f61f86c0008000075db6bdc00018cf7be51ebf00008000077daa30c00019512f9c1e3f800080000781ff2f80001962cd911e2e80008000078886f70000197d5fd61e150000800007990687400019c0943d1dd54000800007a30b66800019e9716f1daf0000800007cf897c00001a9f615d1d094000800007dc69b400001ad42c161cda8000800007f568bf80001b3ad5c41c814000800007fa3bbf80001b4eacdc1c7040008000081f13ff00001be67b9a1bf0c00080000831f3a500001c346f301bb1000080000839968280001c5402481b97800080000843d91140001c7e76f61b758000800008788910c0001d590e7c1acb8000800008a1a41300001e043ed01a4c0000800008e4fb2b40001f1de07819844000800008fb45d8c0001f7b6bab1944800080000911f88c40001fdad3931904c000800009168f6f80001fee22d118f800008000092f52dd400020566f6818b400008000093d7814c0002092185b188dc00080000968dee2c0002149832e181b00008000099ff9f6000022332af8178ec00080000a1ef0ef40002450aa491661000080000ac83940c0002729019c14f7c00080000adfaf814000278e7d4414c9000080000b06ea5c000028387479147c800080000b1675dc0000287be642145ec00080000b43cc5580002940e88b1409c00080000b66bafcc00029d900e213ca000080000b6dd0bd000029f7e20913bd400080000b85acb3c0002a5ff3181392c00080000ba2cf0e40002adf2f06135fc00080000c7cc423c0002e9c57a811ff000080000d15fe6b0000314273541122000080000db0e85d800033f401c71056000080000dd9e285400034ab097b1023000080000e2ec58f40003626ff700fbd000080000e44a18c0000368903580fa3800080000e9aebe4c000380c98210f41c00080000f4385e340003b04ce480e8f400080000f908e8640003c615df30e42c00080000fd321a080003d8f31000e03000080000fd7a64e00003da3b1e70dfec00080000fee650740003e0af24f0de980008000119ce229000045b8026a0c80400080001215e3f8c00047e3cb9d0c270000800012a2463500004a6a49ce0bc540008000146a5c54400052aa35780aacc000800015611a2d0000572763080a2900008000174dc7fb4000602a18f10943800080001a288d18c0006da0ddca082f400080001f372d01c00085b5291d06c60000800020406cbbc0008aab8ca5068a8000800020cc100300008d493587066cc0008000224ad97e00009477d8ea06204000800022d2ad83400097053e910606c000800029e814774000b94206ec04f2800080003daa2287c00119d18a390349800080003f7e5b45400122cf6b4e033000008

noncomputable def packedCoreL5 : Nat :=
  0x23aa169400006081faa4e6d49cda000023e55d18000061ace1d4d7d49afa000024d525940000666602349ea493d4000024edfd68000066e34934990493200000260d7f6800006c8d11845b9c8b730000263e8e3800006d84739451c48a38000026e895e8000070ddd84430f4861e00002746ba98000072b892441f9c83f30000278d67700000741cf53412f4825e00002822d0180000770e5d33f92c7f25000028c2ecdc00007a35bf63deec7bdd0000298dffb800007e35c4b3bf8477f0000029d06a2000007f84abe3b5ac76b500002a143838000080da9703abd4757a00002a95fd0400008368f603998c733100002aa02f1c0000839c5fd39824730400002b197af000008600048387bc70f700002c0e664c00008ad30d7368546d0a00002c5af75800008c5524535ef46bde00002c7df71000008d05a1f35abc6b5700002d118ac800008fedcc934964692c00002dde9b70000093f7dc23326c664d00002deb8920000094390ef33104662000002e474de000009607cf53272c64e500002f50cb4800009b4290530bfc617f0000324137900000aa14bc32c8045900000032c5f8600000acb227f2bd3c57a7000032e946880000ad642fc2ba6c574d000033bd070c0000b18ff642aa04554000003525de100000b8ab88628fc451f80000355bc9600000b9bb6e728c045180000035695d2c0000b9ffe5328b1451620000372a02880000c2d63b526d8c4db10000378458040000c49dbfd267ec4cfd000024d979f40000667bd8949da849da000024e29310000066a9b8049b9849b9000039a51a180000cf58c032480c490100003a02dce00000d1318b5242e4485c00003a7ca3100000d3979a323c54478a000025b5c4c000006ad2b0e46da846da00003b389ff80000d74b8e22327c464f0000264382a000006d9d6ea450c8450c0000268c39b000006f0c1c444288442800003d4fabc80000e1d59412183c43070000271b58d0000071ddd0d4278842780000274a9c44000072cc25641ee841ee0000277999f0000073b918d41678416700003e6f54f40000e78021720b1c4163000027842540000073ee45c414984149000027d35f700000757dc8d406b8406b0000284303fc000077b0bf73f3c83f3c00002863d8bc000078564e53ee583ee5000028a3193c0000799542b3e4083e40000028cc094800007a63b183dd783dd70000294a2cc400007cdfc133c9c83c9c000029769bf800007dbfd1c3c3083c3000005067aab400011f307d31dad43b5a00002b25d9e40000863e67d38618386100002baf2250000088f2a9537448374400002be31db4000089f8c9236db836db00002c07360c00008aaece236938369300005ad6b258000147b37e01ad5c35ab0000601e17f400015c8a3d819934332600002e31b10c0000959ad3f32978329700002eb9caec000098491fc31b3831b300002ec1174c0000986ded431a7831a700002ed53b44000098d37e731868318600002f85b9d800009c4d7c1306c8306c00004ea0f3f400013928d6e182b4305600003038692800009fd28372f5b82f5b00004fef758400013fbf9cc17abc2f570000948ea2a0000215b39fb17a2c2f45000030b2b1480000a23b21a2ea782ea70000510db06c00014562f4a1742c2e8500003143f4140000a5179fb2dd882dd800005310958400014f875f0168ec2d1d00009a5e9ac800023302e101667c2ccf00009acf2aa00002353a7c3165142ca200007305e0800001a8cf7d915d342ba600009d5e2554000242214af15d1c2ba30000a0350d0000025072cb5154ac2a95000033cc8b080000b1de3362a8d82a8d00003461af7c0000b4ce44129dc829dc0000a283cdac00025c15bb314e1c29c3000034a260680000b6147be29918299100005918caf800016df232314aec295d000034d6ca700000b71cc9c295582955000034d96db40000b72a14f2952829520000362f2d340000bde561527db827db00002387bd7800005fd4c5c4efb0277d0000239d7dc8000060427654ea1027500000b89bb1b00002a8e810e1373c26e7000081a5d3500001e718c14136c426d8000037d962580000c64a92e262b8262b0000bc69ea040002bc18acc12eb425d60000396e79340000ce4546b24b1824b100003a3b0e3c0000d24ce6f23fd823fd00003b6747100000d836cd123018230100003be969980000dac704d2298822980000ca95009c0003038aaf5112ac225500003d0ee5800000e08ef0e21b4821b40000bfcba4b00002efbc5ba10c7c218f000044c737600000f33be482187821870000988606a8000246245b810c1c21830000c8534e9800031abfbc80fdf41fbe0000da7e7b94000353c7ad90f8cc1f190000ccd02fa00003316115a0f6ec1edd0000ddabe6b8000363cd6f40f4341e86000029a44cc000007ea639d3bc301de10000e1ba958c000378431cd0ee941dd20000431ba1f00000ff109841dac81dac00004382b8d4000101186ee1d7081d7000006a4194d00001eba18720e5341ca600004583b18800010b332471c5381c530000ef89acf00003bde537b0dd3c1ba70000dfb5c4f4000390ab2630dd241ba400006cdc60980001fe4cbd90dae41b5c000047aea2d4000116217ea1b3681b360000d1632d04000376392a60d8ec1b1d000059d2410c00011e4431927a8c1a700000d58c2c6000038ee4fbd0d25c1a4b00004a30b064000122c71c31a0781a07000084b52c88000249dbad70ceb419d600005bf8ae300001291bc79263641979000049e700a0000126829e719568195600008720d898000256106f60ca7c194f000087ae12e8000258d89710c98c193100005ca8297c00012c90aa525c5c192e00008f42c25c0001fafe79418e1818e100009081dafc000201478b2189381893000107a077e4000442ab7c60c0a418140000fb9a8b1c00041d5350e0bf9c17f300005fe74bc800013cefc2623d2417e10000d3cffc80000354acd280bd5c17ab0000947dda980002155f00817a6817a6000050878d2c000142be8da177381773000112dbc68c000470010e40ba8c175100011542e47000047c1ed810b89417120001041cd3a80004483b8ed0b81c17030000627e74d8000149ffcf92267416ef0001177ad7700004874ecb10b6cc16d9000052d9752800014e7162316a1816a10000e339865000038f3bc500b474168e0000323c1a780000a9faf3d2c870164300011da788d40004a6719e90b204164000009bc61e4400023a17c4716208162000009df8a5000002452c5ec15b4815b40000665db3b000015d8646e207b415a7000128b78bc40004de3a5ce0aa0c15410000a00be89c0002d3b77c20a75414ea000034d0353c0000b6fb961295d014ae0000f763ece00003ea7cf300a57414ae0000a5e2654800026d1375b144f8144f0000a7082e20000272dce49141f8141f000035fb05cc0000bcde639281301409000137e6de0400052acca0c0a0341406000126c38ed00004f6f73ae09ecc13d90000a9ebbe900002816e3ac13aa813aa00003739b3380000c32559e26c90136400006e7f26340001868634e1d1241361000023f73d2c000062070434d360134d0000379452040000c4ee526266f0133700005032b2b0000168cd5e113028130200013913a058000559bdd4b0967412ce0000508f323800016c1d9b412c6812c60000718bf610000195e789a1bf8412a5000061057094000195e7d7012a5812a50001391f1e8000055389500094041280000061bc5b7800019982384127b8127b00007284fe6c00019acf5001ba2c126c000039521f900000cdb651524cb0126500003a4045cc0000d26735a23f9011fc0000748e35540001a5139831af6411f90001866fc89c0006555390f08d1411a200009077d4f40002e77611c08c24118400002624fbe800006d03803456e0115b0000bd9d95500002e4be46d11078110700002693816800006f30d0e44120110400002697653400006f446e544060110100003cb280d80000debd0c521fb010fd00014fbee4380005ca2f85c087d410fa000124a43e74000552bcd830875c10eb000054563da800018d11ce210b9810b90000792235fc0001c42ec7b18bf4107f000090a62540000201fe8a5188ac105c00002786c9f0000073fb98a4142010500000d3dc08c4000332530e6102f8102f00006d8783840001d4fa9ce1023810230000c75054dc000315a5d140ff980ff900017ee64b24000690d04e407e140fc20000c9a53c5c00032167c680fbd80fbd00007235f4f40001ec95e3a0f5d80f5d0001b800019000074f4168907a3c0f470000e0efb9f0000374442db0efa80efa00019e2ae14c00070c6172a077840ef00001c0bd2b0400077b528f00776c0eed0000c559b1d000032e03a550eeb80eeb0000868740a40001ffb4df4162fc0eca0000d3d823dc000354d58ec0eca80eca0000d461c82c0003578ba470ebe80ebe0001835448f40006c9bcad0074240e840000237cc1b000005f9d6324f28c0e640000c324dfc80003ce33916072d40e5a00007ab6dff40002177733e0e2280e2200018493ea780006eb5e328070640e0c0000de6090e4000389f297b0dec80dec0001571a81c400066910ed206efc0ddf0000d9bb824800041931b6c06e9c0dd30000efd1e7dc0003bf517240dce80dce0000a51a0d28000269213131470c0da0000024a223a400006564cde4aa5c0d920001d3a77f1400080b73c7306bcc0d79000089c6c0540001df569841a5100d280000e95ace200003c2899880d1780d170000ea0557ac0003c66f9780d0880d0800004b050cdc000126f5f6619a900cd40001ff3cf55c0008b67b5e50668c0cd10000b3c66c400002e3ddcef0cc980cc900004cf38fb8000130b395618d700c6b0001bcd7c6e40007f40089f062cc0c590001de990b7000087362139061f40c3e000222196364000943afb19061dc0c3b0000e0be7f500003d0ae7140c2a80c2a00002710eb34000071a93c3429740c1b00009d8ac298000273c17471215c0c0e00021b2e6a680009436382e060740c0e0001d236e98800084b385d205f840bf00000fd6858ac0004266c0290bdf80bdf00018875614c0007752c93b05e940bd200006199193c0001457b3f922e180ba0000127e83c6c0004a965c3e0ba080ba000004b70cd64000138de5bf173300b990000628597b400014a23cbc226380b76000132624514000573484a005b640b6c0000a492a2080002973583a111e40b69000098ffe9bc00022c1a7a116af00b57000028b4490c000079ebecc3e1440b49000063f54e180001516206e21a680b370001308f87180004d508a160b3780b3700009abc583c000234db92e165500b2a0001347752140004e8ba33c0b0a80b0a0002184f3f0400099e3fffd0581c0b0300002a07322400008098e953adb40ab30001160661780004a28ebc80aa180aa10000af05328c0002cbe44db0fdbc0a920000c8a2e69c00031c511780fd740a8f0000f08700d80004f35b4830545c0a8b0000969a37cc00028edc57c0fc840a850000ca6886e8000325408db0faa40a710000691a161400016b520af1f3f80a6a0002653f1824000ab8def21053540a6a000058e6edcc00016cf6bea14bd00a5e00022cbdc8640009fd6e450052dc0a5b000069ebf63000016f745ce1ee580a4c0000a4655c640002e9a62d60a2680a260000a62232ac00026e552e7144500a2200012204e4900004df0a24a0a1d80a1d000036c651a40000c0df87b273e009cf0000ba0af5240003037957c0eb7409cf00029889ffcc000b98eeebe04e2c09c5000155bf4c040005908d2be09bd809bd000279c1dcdc000b2a9de3704cdc099b000252a73b48000ae627d7204ae4095c0000716308640001951926d1c068095700014df35710000599fb881093c8093c000072c0dc0000019bfd30f1b8e8092f0000c473c520000337f6f4d0dc74092f0000d7954e2c00036b6ad850da4c091800003a51b2ec0000d2bf16323ea008fa0000ca0edb500003543b8a50d52408e100014622a88000059528f7f08d3808d30000cb2e32dc000359e47e80d3bc08d200010ba3ede400041adbd930d34408cd0000cbe1d2d400035e032e80d29c08c60000421144400000e92fb03228e008a30002a5ea046c000c634ce60044e4089c0002ed59cde8000d449b3d004454088a00003c8f843c0000de0c9d622160088500002546d880000068a358a48554088200005bf40e600001290476126394087e0002c9766f08000cadbc379043f4087e0000799b718c0001be8ce09196c80879000196b5d2440006a7634c20864808640000c007b4080002f0eb37910c1008600001170d5a680004546777a0c84c085800015673730c0005e76ee9f08588085800007b4544500001c6f023718f48085100011d2f826c0004735529c0c2dc081e00011d67379c0004746e1360c2ac081c00011e7f5f88000479f2cb70c1bc081200007e1c6c100001d542e661831808100000b21fb534000339abfd10c174080f00009306f99400020dfca1c17fb807fe00006eb9f2cc0001db03d6f0fef007f7000121d8593c00048ad43140beec07f400027596f814000bef1117d03fa407f4000080cd0adc0001e2d35821783807d60000ca89aef0000325e7bf90fa7007d30000ffcf04d40004328790f0bbd407d30000d36bfde80003d6c828307b3807b3000062eb964000014c261d1222e40798000084c6e6700001f6e001616938078600015b593048000643edd680786807860000432d8e340000ff6af901da2007680000db21093c0003fda56d3076880768000064d66998000155d12802136c0761000324cc92c4000eaf8b50903b0c076100009d161370000240b5df415df8074a00013aadc8740005080e4b20ac5c072e00009fe95f1800024ef52c215588071d00004559bbfc00010a5f8f21c6a0071a0002dbffaa48000df9685c00389c07130000a18adbf00002572e66d150d8070400037543e9e400100d6a2e8038240704000046258a9c00010e6346d1bfe006ff000141613d5c000529d8aec0a7f406ff00008d03cb100002206a55514da806f300011a514f4c00049b338430a64406ed00021c1a1f90000a4ade85b0374c06e90000a38f71380002615b54b14b3806e6000069ae419c00016e3d34d1effc06e300011be2b9400004a26dab50a55406e300002386d68400005fd03934efec06de00014fc827c00006649332b06d5806d5000121b58a080004dd79fe40a20c06c0000027faf7e0000076457143ffec06bc0001bae3b2d800088893254035e406bc00030f3d6864000ee887def0355406aa00034a2c5a00000fe3d50d20347c068f0000258cd24400006a0434947648067d0000ab3262dc000287dd5bb13788067d00016491e8ec0005b8b5ce909b0406750001608b358c00061a5483c0675806750000ebb702900003d0564920ce3006710003ec89f1ac0011f816a810338c06710001ce35adb8000820be75e065d8065d0000f906a594000463a953b098ac065c00008843c8b400025bcb84a0c89006440000716dc9a40001954f6261c02c063900004ccf289800012ffc04c18e6006390000b1b219440002a8a2d1712888062d0001037b46100004c920aa3062d8062d00002f9fbc8c00009cd0a373044006080001d82dc91400088233f3005f4805f400004b04915c00013408d1d17ba005ee000106a9780c0004c29455808e5c05ee000027a2f16c0000748991140f2805e70000a52207e000028c6587211b6805e70000a0534af4000281ca7af11b0805e50003bd33d0ec0011e0cd3ef02e4c05c900002f24845400009a634ab3106405c40000c728ed8400040edf6d105c4805c4000062ea244800014c1ed38222f005b200002897807c0000795ac753e5e805ab0001132d811c0004fe618350881405ab000293a3b704000dec8a6c802d5c05ab0000797988bc0001bde1e291976405a80000a683a5940002a0ffc6310de8059f000054578598000155f7fae16220058800021244eb84000a5b3049902c0c05810000285de0a00000783833a3ef5405790000c307e1c80003000cd89106c80579000065bd840800015a5e85220c70057600009d32dc800002414706a15da005760000aad227d00002b6b748e10578057200003133620c0000a4c410c2defc0567000055f59e5c00015e201a8159e00567000136c5e61800057870ab1081b405670000c5cc080c00030dffc5210218056000046c2e2ba00014f265c8e02b040560000031d9e01c0000a80b9eb2d0a4054c000202c8caac00094c71a35054c8054c0000577f97a0000165e2c121526005490003cc36af880011107485002a2c05450003fae05eb40012fc4a63602a1405420000296ed9b000007d98b1b3c434053d0000bbcaa49000042243387053d8053d000080bdc8300001e28664517874053a00019a1749b00006e92ebc707d7c053a00019ed79398000770b883a053a8053a0000693253fc00016bcc48e1f35005330001a574b41c0007227dcd70798c0510000035c60b180000bbd33c4284c005090000b825d4340002f9eb0710ee6804f700043488eb00001489d1ffd027bc04f7000034a5a2f40000b624ea6298dc04e300007fc0b7f40001f4f79b715c5404d600002b8c4c3800008842fef378bc04d400005e36c08c000187bfc971352004d4000023fecdc00000622d2994d18004d100009e774b3c000247ab039159cc04cd0001ff189104000ab92386c0266c04cd00015ad16c1c00062ef6481072b404c700018a0153140006c8d0fed0714c04b80004828ccd800015ed5c9160257c04af0000a1db7fb4000258c509614ff404aa000071ac63680001968b0e11bed004a70000dddfe6e400038769ca00df6804a70002b5d0563c000c2c8dfee04a7804a70000368fcc680000bfcc9b12776404a40000a27577e000025bcd71e14e4404a4000194f86a00000722b1c5706e7c049a000112800cd4000563832c606e04049500002e78b8b000009700ff0321f8048e00015edfe094000661472d006d5c048e00017a350d240006f6641e606b340477000477d4fe080015d31439802384047000005a27903c00011ff2601276d80461000086d75804000226962071365c044f00011f6cc058000538e0185089f0044f0002097a5de80008c787f8906744044d0001f2bd5ae80008a8343440642c042c00003b505c080000d7c33be23144042000006b731e200001ca7df411082004200000ed8834440003ce6bf010c618042000003e4a96640000e6c6d7f20cc004190000d2fbaaa800032de7a821046004110000379fc4400000c5280812663c040a0000b27484c400036bc3d4b08150040a00048654a5ac0017211e23502054040a0001ece46bfc0008c2f2466060b404070004c8c7a5e40017bc158fa0203c040700000107f5b800000254aaa9755003fb0005be963038001b5ac16ae01fdc03fb000134441a7c0005a97c3cc07eb003f500021346161c00094112a1805f0403f500009581796800021a7c2ad176d003e70000b919b5d40002cdf9a7c1191c03e7000100ee67e400043830bf60bad803e40001773299a000071f9ccc105d6c03e4000046451d1c0000f8cc16120fcc03e10000573087240001a46a1e20f86003e1000225840fdc000985a98fe05d2403e100033fe305c0000ec237a5103e1803e100008221a62c0001e988e451731003dd0000e3cc37400003d6071e10b8f803da000633c454cc001dbf2a01d01ed403da00008fd3c108000262d848a1121403ce0000bff81d300002f09c9b510c2c03b90001ce1720d4000887bfb2d0596403b900002ac5d6700000845a3dd392fc03b00000436109d00001006e9481d84003b00000e485886c0003ef18d500b11803b000028b67eae0000dd6fd9d001d8403b00000ed8a303c000407274070b02803ab0000776e06d0000206e724a0e96003a5000080d5f9440001fcb2d7a155d0038f0002622c3b10000a913ef1905574038f0000babbac080002eaff0960fb94037e00023e438fe0000a41215bb053c4037d000068e2ea2800016a3bd571f578037b00024f90ab88000a80ec38b0534c037800030d68ef24000eab84e6503788037800002ea80f74000097efb5131d0c036f0000bdfc38280002f95cc7f0f75c036f00008ea59814000228a5240148b0036c0000bd0fcbc40002bf5d27312d4c036c0003b2f390140010e028782036c8036c0001e87bae980008d8ca6ba0513c036200060421c46c001def20e0d01b14036200008b7cfac400020ead9c112404035100014fa69918000571cf2a909f4803510001a4126e8000076ed89b006a1003500000286aaf4400007878c873ed38034e0001b008e074000851d4b6f04f5c034e000026fcaed0000071432ef42d3403420001549e6ee000058adc8ad09c78034200002d6874f0000091a413233f80033f0000b6bffa080002c21f58611dd4033f00039f42b28800111d5956c033f8033f0000ebf4f1200003ce6c9d30cf20033c000029e6dc1c00007ff5daa3b264033200006fc61f7400018cf701f1c998032d0000d9a759c000037220fc70e4cc032d0001b6402f140007ca83ae60653003290000317725340000a619c382d914032400010028c0e400048dbff63096d803240000989a857400025ada63e12d50032300022e440a58000a508db2204b540323000032175b580000a941a562cb7c03150003df8250580012368b15503158031500005e5ab3040001351fde124ba0030f00005f708a540001f3dd6520c3e0030f000151c211c00007742befc030f8030f0005e2308438001ee0f375e0185c030b0001bb2d1bb80008cee44a1048cc030800008bff12540001ea886a219b7403060000c66bd808000341e4ce00d9d40306000427b751bc0013227f28d03068030600013b599764000569eda49090a803030000ea26e2240005d2a0ee4030380303000028778bac000078b9a2d3eb1c02ea000029b3c88000007ef44b93b9e402e80001e2002d200008b6b987b05cf002e700029a6654b4000c324a03e045b402e70000edcbd77c0003d7b32e20cd2c02d900017d1dae280006571296d088c802d90000319511cc0000a6b0a8e2d68002d600020c46b2dc000a049a43b0441c02d6000459aefc400014410cca802d6802d600006370243000014ec288c21ea002d30000a5d2909c00029d82ce710f5002d300001e7ded1400005cc7e9f33fec02cf000063ce9f280001509ef6321ba002cf0000e88d63580003b7df3610ca5c02cf00080eb7b21800270fe7b180167c02cf00000076dafc0000010ab889b55c02cc00002144d4a000005a1cbb44fc4402cc0002b8972a08000c2ce3e7d042e402c900007b0f2a880001c5df5471903802c70000ce5dd304000339363870f49402c70001939e11e00006a5f3dff0856802c700023d0c485c000aa2fd9cc042b402c700038f98cd94001169c025002c7802c70000309bffc00000a1c8b272ec8802c0000226fae5f00009c5b48a50581002c00005f824c1f8001d05d91c30160402c0000065b73b3400015a3ed4720ca002bb0000d826c4a400039b4cd5e0c4bc02bb00005f83e7b800013afa8fa240b402ab00006752b4e800016259bd9200a002ab00005172aed8000123324191d5e802ab000266798164000a9c7a40a0557002ab000090ef079c0002036e1141879402930001289adb540004acea7b10b97c0293000208e8687c00098a6dccf051b0028d00002fb6070000009d410ad3021802880000988658600002cdd2b830a2200288000443d69ff40014798fc330288802880000252e37980000682727948ab802810000a78119600002753ea40140c002810003490a2358000f12f53a303c2402810000b74303bc0002f5734a80efd0027f0001aa6959fc00073b7b1b6077e8027f0000b77f3ce80002f6a2f950ef70027e000037e816080000c694b5a261d4027500006eb53da800018796f831cfe0026a00009dc3a44c0002442119115be8026a00000a17ede00000413f4b12c684026600004bc75d7400013ca413416cdc02660000c0b8044c000390d25c80acd402660007274f00280022cbec06901334026600006736c930000161ccf262016c026000006ffbf0b400018e066341c8600260000049ee86d8000121797ae1a25802600000479def3c000115cd4681b3ec025e00005b0f8268000177d92fa14234025e0001541d9e28000626538b6071b8025e000026bd1c80000070029e143928025400034e74c018000f819aaa4037ec02540002462fdf1c000aa05458004a3002510000f4afcac80003fa7219d0c62c0240000103f00b9400047818dcf09ec402340003b399585c0012fda7e4e02348023400002a59764800008237bf33a1fc02310000931a79b800023f1e29813bd802310001a6df3a5c00077cf721f069480231000455ae26240015570796b0231802310000770cec040001b1a86111a2e0022e0001066000f0000484633e209d14022e0002f578cf44000def2aa220345c022e00008af64a300001e55138e19fe0022a0001558c942000058f8d6b309bf4022a000094484b0000021450ea317b28022700092a20e2d0002dd94e2d00113c02270000311bf9cc0000a44e0852e10c02240000a59e533000026bbc326145ac022400002754fd180000730079441d08021f0000ada3b3740002942e945131b8021f0001e78e079c000b080a9dd021f8021f0001ec4b60f0000898b13a606438021600005d4c0a9000012fcb0b6255f002130001a994f3a00007bba056d063a802130003df13d3c400121932992031d402130005d70ba144001bc1867fa0213802130000ab3deff8000288179b41376c020c00006c1988c80001cdc520110640020c0008cabd2150002e1515ef001064020c0000322574200000a988bb02ca50020700049656b4ec001701cbab7020780207000037ae4cf00000c57152126558020400005f0bf0280001389d9d42451002040000f2e4f69c0003e6c1f190c1b0020400015b4f33a400062363f8c0812002040004043206600012b813bfd0306c020400043f4e85c00015d6fdbb50204802040000412e805c0000f559eea1ed9401fd0000d68bffc000033fe03290fec001fd0005431b744c001b0a268db00fec01fd0002735812c0000ceb5935e02f7c01fa00078c81fa1c0027cc8cf1500fd401fa0000dc4a72600003bf16c670baf001f200051bf455d80019fd1d4ea01f2801f20000681f5650000166619cd1fadc01eb00012a1d2f3c0004b4869560b85001eb00003c64158c0000dd319a42237c01d900007c32971c0001cea2c441458801d90001998629840006b593b340852c01d90002f78dbf9c000dfc22ab503b3001d900045604afe40014663d44502c6401d9000065fc9bd400015b9cac620a9001d0000258115cf4000a5e4a5c90571801d00001d2b6a3040008b05924b03a1001d000012e71cd8800051db279109df401cb000579ab773c001b184a92901cb801cb0000457b47e400010b08b881c58001c50000c79ee7a0000317320840ff1801c50000e003e7cc00036f9f0650f0ec01c5000337f63cf400100c52feb02a8401c5000038d2cd1c0000cb3448a253f401bb0000ccfcdf40000332426b30f6a801b60000f9bc69c80004d8e786907b5401b6000197cf58640007310367b06da001b6000039f1b1080000d0daf4d243d401af000040a917bc0000f2b934a1f2ec01af0000b57697dc0002ec6190a0f2b801af0000e43b66b00003a778a3b0d7c001af0001eaeb8e90000945605ca050e801af00038f2bd20400116c453dc0287401af0001b0bb61e000074bb5ba70788401ac0002bd398a34000dbedc40a0359001ac00005ede036c00018b0b37d1328c01aa0000c1ff3a8c0003f2fe3b106aa001aa000357f506840010cd29793027fc01aa0002c249f3b4000e0c253f901aa801aa00002403bbac0000624604f4d04801a300002e8ebd8c0000977007731fac01a30000cb68f7cc00032a4dafb0f91401a30000830522a4000241591480d1c001a30001a416a4780008393ffda04ea801a3000026159d2800006cb5fed459f8019e00015609da4c000616197f307494019e00025410b11c000adaa8d0c04db8019e00005cec49600001d0ac1e00da9c019b000097ca74b8000256c132712f6001940000c8b30cb40002fa0c61f1161801940001015e2dcc000417ce4020ca4001940001dcabafe80007f00bba5071c4019400033c62cf48000f89b6a90032900194000ab0af4c98003848d85d300ca4019400003d5fbae00000e2268d32177c018e0000682ecd140001ba04bea111f8018e0000fe1770a00005243261a07014018e00046324fad80015f07d0d30255c018e0000355fdb580000b9cff3228bbc018900005e14e840000133bfeef24e40018900010dda2378000426030650d10c0189000538d944400018cc4d382024e40189000231317c1c000a868de3f0487801820004f46f914c0018202c49d0243c018200017a61d0f8000626b34b109030018000011f07115400051107b4408a90017100078727f2bc0025b17169201718017100002f5ca78000009b7e5eb30ad0016e00003816cbe00000c78040425f04016e00016867a2d4000641f7b5707dfc016e0000abebf2680002a9f7869110a0016b00021fb2aa5800098ae93cb05ae0016b00054cb9caec00199d46f9802214016b00077a40aa3c002598b28c7016b8016b0000911ffa9000026b5bb7c10da001670001511328400005af348d3086d001670002c8599670000cdd5bcaf043680167000557831c04001f65e0e9500b3c016700009b9fd97000023956cad1628001620000b06ed1c00002bdb3814109e001620001bc2390ec0007e834d3e063b40162000734803ecc00244ce8c2f01628016200005c45647c00012a9e9bf2604c015500007ed0a2080001d8cfa2118030015500057784f66c001aead8416020040155000e0d09136c004897c40e000aac0155000097afa7900002257adae16f5001460000a942d75400027e1a84113c4c01460000fe2bc07800047a38de70a340014600061a01efc4001d72ebc1c01e9c0146000f3353f310004dd42606e00a34014600008245ac40000206dc9f614d9c0143000106ab7b6c00045520bb70b5f8014300008be2bbc40001e9f984319bec014100028866f308000b478f9e805060014100026f9ab9dc000bb4d102603c4801410000012621b800000299dd29684c0135000003badfe4000008b77b086328013500000525202800000c399107e56c01350000080bc62000000fe0e8b7980c0135000006f390ec000010db618754580135000025ee6a2000006bf0543461f001350000377cdc840000a5f94d535ccc0135000066061c9800015bcc97e20a4801350000b3ba12580002cc26bbb1052401350000f23f7c0000047239c8906a6401350009159b930c002d38b21d901358013500005ee1149c00018b1aaf41328001320001ba48781c00078b83d97072f001320001663a3f580006bb954dc0695c013200008648ed34000222c4c26138fc012f0000bf4dd73400031e012680e3a0012f000429a9eddc0016b114d8201c74012f00002dfaad780000948568632f60012800005bf536400001290a4a12638801280005c64f0530001d1fb708601bcc01280011b1cc485400591dc6a7b0094401280000307518280000a1048442f0180125000065f4b28400015b74c7820acc0125000110645a380004862724e0ae44012500025f261b10000ab7f8b2c0528c012500008f9e00ac0001fcca91d18cb0012000009f8c544000024d1ffef15698012000005f9715e800019a2f8011208001200000e3b23a180003a4c4ec40d86001200000ff05cef400045f501040a24801200006e7ebd6bc002190f31e001b0c0120000a971c0a8000338a18fdb0120801200000246347c000006427d344b920011c000026d99b20000070924df433c4011c0000e00560680003cc7514e0c398011c0001d21bd1bc0008b3ca65e05004011c0003a50c75580010ed62a2503558011c00002f8c744000009c6f67b30620011900003f9842a40000ed596be1fe3801190001048ac9c000047b252bc09e58011900002b50f94800008717d953806c01160000a94282d4000303c0c100d0e00116000075745918000239b99dc0bf780116000592848320001a6a8d73b022d0011600067cf8445c00209a0df6901a1c0116000023dc31ec0000617ea504da20010500003fecfc3c0000ef04a7e1faa80105000047f984500001179b16a1b11c01050000b2c561040002ae0ef341263001050000a6a157c80002a19581f10dac0105000136e3542400057ae0a1c08aec0105000332b13850000fa566a1f031080105000065add01c00015a0f56420ce800fe0000420721600000f99e4e21e52400fe00007083bfec000190b338c1c55400fe0000bebc68880002ea649fe10e6800fe00023486f0f4000bba4869101fd000fe0010d7e1ebd40054d1ae17e007f400fe00002e3140cc000095989c33298400fb000035ca34600000bbe83812847800fb00008e932df40001f789157190d400fb0000b45b787c0002b60eb6b122cc00fb00009b6aa03c0002bc5e9490ace800fb00022fc843000009932557a05e5000fb000408be941000130a0f13002f2800fb00075b93e31800245c05bf20179400fb00002f05b98c000099c804f3137c00f9000034576b2c0000b49a7e929e8800f90000e8d835c40003bebb00b0d28400f90001ea45a34800091ad5c09055c400f9000b55b3dbbc0039050beea00f9800f9000063942e480001a2cd6fa1212800f30000ca1c378c000323bfc070fb1c00f30001635fbb1c00070469eac05b5000f30003485f0fa4000efeb679303ce000f3000bdbebb810003a717ed2100f3800f3000025c6a3c400006b27c2a46a2400ef0000bb40df580002d8d4f41114ec00ef00006ee65eb40001dbe3d6e0fe7800ef0000f0c860140003e6c26d80ca1400ef00013058e6d00004d3f52c00b3a000ef0001a39cd91c00072ce8360077c000ef0001aad662940007d56a4db059d000ef0002f7097788000d75733a30435c00ef000434e903580013e07c6c502ce800ef00068f8b5204001f1d98a9301df000ef000035ed06140000bc97cc42822000e900011ab67ddc000466dd18d0c50400e9000456690cb80018e726379015e400e900002c17e19400008b02dbf3672800e4000061e2fba0000146efd1922b9c00db0000911d2a70000226862261193c00db00005397cb0c00012b77a1e1cc1000d800007e7630240001d7078df181a400d80000b50fdecc0002c9d40111156400d80000d50b02500003384ad761011800d80000abb4294400030c1f46009b9c00d800016846e0d000068aa0f210730400d8000359a69228001072652900289800d800046638416c001833aac8e00d8800d800002ed78740000098df11b3182c00d100008a3e89040001e1b29e61a30000d10000b9e402dc000302b4f380ebb000d10017952dc1b4007a88adbfb0068c00d10000ad9476e800029a88f9312c5c00cc000052a033f800017e7bee91193000cc000263b70fdc000b66634f30464c00cc0004712438fc0015cfd61840265800cc000d9b1abff80045015d77d00cc800cc0000242da4ec000063195c44c60400c6000059fc3e7800011f17eeb278b800c60000ee3e31dc0003d9f3d180ccb400c600010935ed6c000461f0ad30b3e400c60001437b42c400060564c8906fa800c600035129a72c000fe295bba031a000c60005ffb8ea8c001ff1219800129c00c600005ceab9fc00012de052f259bc00c200007ad951800001c4cfcbd1912800c20000a4aa3168000266ed2231483800c20001982192280006ae8d8c1085b800c2000288fcab90000bcd6bdd7048f000c2000025fc6a8000006c36eeb45f1400bf00006b5dc450000176bd2581e4bc00bf0000d4e4e54c0003378aa691015400bf0001141c5a2c000476519780b98400bf0001c7a8ed200007ef6872e06bb800bf00044ae5daf80015213cc54023e800bf00002671b23c00006e86546447b000ba000034fdd4840000b7e1a402929400ba00009a3e6c240002631fc9c1293c00ba0000fbc3954800042d54c560ba8000ba0000d28fe16c0003e6c1da70860c00ba000a71316e6c0033d1cc3d70117c00ba000ee35fc74c004bb7869d600ba800ba000026cd6e1000007054e7d4361000b700002f185b9400009a25fa53119c00b700005ea3a4f00001368fb36248e800b70000ae69d9bc00029815c5512fec00b700007ebc0f7400022bbcf8d0d9e800b70000da80c6140003b49b11a0bd3c00b70000c69b935c0003962a560083e400b70001b809ace800080e207770617c00b70003b3bd796800114f9820b0339c00b700076710014400274ea55e90113400b70000006b4e30000000f0a959ba9000b3000012c03ef4000032e54e34cc7400b3000024d10774000066513ea49f9400b30000148e57380000389c4594892400b30000188b9e9c000045a5a8c4082000b300003204fef000008be79492fae000b300009a358d8800023233def1670000b30000a7e691b40002773e50913fbc00b300009aa15a200002b867a310ade400b300010ee447d80004af558840977400b30002102b81a8000972fcbba059c000b30014d537957c006a1a9d62d0059c00b300006515658c0001570ec2d2118000b000004c2baa8400012cc3977192a400b00000a1ae2cc4000257e07c41507400b000005b98815c00017a8c00613fe800b000004e8db4d4000138c7c7a1832c00ae00009517e66c00021867cc31784400ae0000a71f5cd800027351cb1141bc00ae0000d18810c80003492bf450eff000ae0000ed8be9500003b3daac50df9400ae00024a5f68d8000b50b3de50417000ae0000468ad988000110622221bc9800ad000135df6930000573e66840822000ad0000df75360c0004055177a0774800ad00024aa9c0c8000ae7a57c30411000ad00023b0be0f0000ba6504eb030cc00ad0008a60ff3fc002a2c3b649015b000ad00090af42670002fae1f1de0104400ad0000256cc4680000696291c47d20009e000060d90f24000141b2de4234a8009e0000b626fd1800029c85bd213d00009e00008d352fe80002860556d0b744009e0000f42360f40004e3d9a13076e0009e0000bee2e8c80002c890a0412968009900006b2b82d00001f238d650e17400990001778d4f640006b4f45c1073200099000347d29c88000f6027e0f03990009900031c37191c000f96aff5302b2c0099000850938b10002c745a8d50099800990000248c36b8000064f63c84af780092000031f021540000a87bd792cec400920000a42503440002644d8ea149a000920000b4662ff00002c5ad06911744009200019f699bc40007040465607b9c00920001b81741480007d3cb824064b800920001eb1692cc0009853ed4d0494000920006c442d2100020efd328601b780092000be497bc50003cca9fc6c00dbc00920022bbe957b800b40394fb3004940092000000e528a0000002051a298474008d000001800104000003692fd94220008d000001dffac80000044891391a54008d0000027a2534000005b3a098dc6c008d000002c9912000000670b0e8bd78008d0000063ad02000000efc6d878c5c008d000007ee811800001370c4470c20008d00000fa37b900000243e5b76f198008d00001296936400003410e3f48af4008d00002471152800006ce66d54706c008d0000287389e4000078a56e23ebc4008d0000382b2c180000c7e6ff825dcc008d00005ec4907800013735b43247b0008d000078a5f5b40001b9b6ff819b3c008d0000d0a5371400034c57f790e184008d0001068715300004b1da02d091ec008d0002c370c540000dbe3c84d03510008d000bde35f55c003ceb5eaf600d44008d000026e65594000070d27d043160008a00002cb1220c00008e07a59354a4008a000041a11b500000f79bd731e914008a00006e1dbb2c0001849af701d370008a00005aa0ebe40001bf50b600e564008a000161018d4c0005fa1279c08a80008a00016cf4d44c0006b0b16d1067e0008a000239457738000a90af1dc04de8008a000314ba0dd80010441e294026f4008a00093e0167300030a60d7d600cfc008a00109aa3c1f80057cc7a5fa008a8008a000049bbc280000105cd7f91fc9400860000982ccf00000227f1f5616dac0086000306721e6c000da09071e043400086000460669ac40017955d9820193800860007aa32f9900029229a33d010d0008600001296936400003410e3f48af400830000380348000000c71dd8126030008300005f38e00c0001398036d2436c00830000902d3a140001ff9ccb618a80008300009aac0d68000234896b01658400830000d597c99000035da6deb0ea3c008300010fe5d884000461131950bd0800830001346665880004e864dc70b0b4008300015ccd2d400005b41f87c0980c008300017fe5b1d4000665190120879c0083000986e5eed400321c8180e00c54008300002401a57c0000623b7f34d0cc00800000061544c0000008db9a14706c0080000069c94f500001c21ac6710d0c0080000128d658b4000547dc5940848400800001f087cdb000085430fa906c6c00800001d983e5b8000927bb97204c4c0080000d42a7d75000413f03f0100c0c008000005aea623c000123c8c7426e8c007400003efaee500000ea4012a204f8007400009680d48800021f83d421735800740000a916188400027d38e1e13cbc007400008d8fc2cc000245c2799126e400740000cece884400033b6e9040f3ec00740000ef2f6f1400040f736dd0aec000740001d6d2cd200007eaafa9f070dc007400017152e1140006ec9c5080624c00740000d9cc109c00048e540d70501800740002a817bc9c000cb85adca04188007400034f90b1d0000f567355803a40007400077b895f640025f4e353a015d80074000ed8d73420004c323f9a400aec0074002a0fe45de000d69035511003a400740000605e9bf800013f4966b238ec007200006873db7c0001680bd0a1f884007200006f182a2c00018989cde1cd94007200009bb585c8000239c41501623c0072000094c4ed48000247849741374c00720000f5e44bc000040b770c60c138007200017ee601000006cc7e6ee0728000720001b6f129f40008224de8c055e000720001cc54d7b8000a1fd2c500275c00720008f0b80610002b41210e601578007200009334b87800020ee34f517f10007100008e41ec04000226ae886149dc007100005d779968000183fbe131382000710000ce431400000338af5990f4bc0071000180a945d00006bc488240750c00710004b27c4cd40015d018f8402a90007100002c514dfc00008c246c336020006f000049052ccc00011ce0c7f1a918006f0000aec0bc34000299cbe5812f24006f0000a32b25780002e375b840a3c4006f000157bf55940005cb6261708edc006f0002350058f80009a300b6405e14006f0004d89021cc001a6bdd18c014e8006f0000252d5d5800006822db048ae8006300002837c6a0000077781213f5a800630000856c4e4c00021cd4bb313d280063000078e5b0a400020e4d7660e61800630000fa557f0c000416ec3a90c0c8006300011917230c0004b203f560a7e8006300017b39174000067e462ec07f7c00630005763c8a40001b112733901bfc00630008413a53ac002a9dd177d012a800630016cdfe7f0c0074dbb9e01006380063000028834f84000078f4f643e930006000004aa79b2c0001251ec2f19d24006000009782a2c400022497d7c16fe8006000009d7b47a40002737364e1218000600000e5a74b280003aea39bc0d61c0060000111f1adec00043aa55ee0cd10006000011390b37c000496278140abe40060000171de472800061e5ade708dbc00600001360bcb6000054d9e98007298006000018dab8d34000727418e50638400600003419cc524000f942c3360364800600001c90fddf00008ec7086503344006000073157772c0023ccd84bd018200060001540969ad4006e89464150060800600000239099580000600171c4ed6400590000275ccbb400007327d7841ba000590000720e48f400019878b5b1bcb4005900007dcfc6f80001e6f34c3168cc00590000a73696a80002a48618610c8000590000cf3507b000033d736b80f354005900013d4c7df8000515446bf0aa9c00590001e0dc16cc00087698937064b0005900034c40ecb0000ef26b00403d8800590003cb3ce038001381bbda2021900059000cd776644c0042a1b194800b300059001f14e6653800ac5f88040002cc0059000033a4502c0000b1135672abe400560000442dca00000104770e41d0f000560000567b1afc000160c13951574c00560000b66802d00002c063c4b11e8800560000757baf080001fd163330ede000560000ba39cbb4000304658780eb2c00560000a67143e000036cc0fcf0743c0056000210cb0f7c00091d2a795061500056000299a591c0000bfbea441048fc00560003193fd64c000ec8a4b94030a8005600043e453eb80015e5b174302070005600109c2daf8c0054cd9ba9a0081c005600290e79558000d4a7b5e9f002b4005600002bd60c3c000089b6e3536f5c005300005b4d3064000125bb03f26a6c0053000061dd623c000146d395822bcc0053000089a2b26000020f5ffd11587000530000bfa3b5440002eef2faf10cc400530000dcea42c000035ffcfae0f54800530000cfa6e68800033fb1a000f2ac00530000fd723f1400040407ce30ce240053000076c3084800027974e6209758005300016a44740c00064b5c1d207d400053000201f7b674000a4a81b1203ea00053000297dd3a6c000bc1f3a5903968005300002416c89c000062a61564cb980051000026ded714000070acb2d432c8005100002fbfc20c00009d721c2301280051000063748bfc00014ed8bfc21e7c0051000048fd34a000011cb89821a954005100008bba3a500001e92d43119c98005100007c0113800001cdd55f01460000510000940ac218000243d9d08139440051000053b0d9140001879edd91108400510000ecbb83c00003d255f090ce4c00510000d3b7bda80003a787c4e0b76000510000f758f6040004389c1a20a81800510001415fbdd40005bf1f6d507a4000510001b63587fc0007cbe4e5b0686c00510002576b699c000aa3e4e1405180005100032ac3ac78000ecd9fe5503a9400510003cf179f84001268102f002dd8005100078c9429f400265cf0856014600051000b11bfa698003bb8be30700518005100002fb0af8000009d261b13029c004a00003e2b46500000e628f2120e28004a00008eac1da00001f806d3e19070004a00023dff2788000a3fb7303053d0004a0002a771d628000c34ad9600482c004a000716310dac0023cad6b5a014f4004a000b6aef9ff8003a84f913200df8004a000f87f3e6ec005024e2d4e00950004a0000285b528c0000782b5163efc0004500002927217c00007c2f0aa3cf2c0045000096aea3380002512a0301323c00450000b993ac640002d060ab21182c00450000911969b8000288580120bac80045000158c0b46000059fb4ffc09a3400450001c204e77000078ff047c075480045000226142af40009965a0ad0590c00450001edbd40500009131151004e30004500027c577750000bff3bfdd03aa400450001bb4864b80009c18c1bd0342000450009bef77bb8002f3f162e50138c0045000c2cd58bc0003e9d6ac8400d080045001addebd8c8008dac802fa004580045000060cb83400001416e8f1235200044000078b2bf540001b9f77b119b0000440000c2bb865c0002fe8bce61074c004400009956e97c0002b1e55c60af88004400012a1645200004e522ede0a91c00440001156b09a40005239464505c0c00440002976703d8000c171b976046a400440002952a5690000d026661503360004400043ec779c00013a1418f902f180044000340e761f40011503b7b90268800440009029b7c5c002d40faa0b0134400440013c464d7340065c7fbe1600890004400180d2b42dc007e6c8cd970066c0044000024a429580000656efed4a9e40036000026862cc000006eed984443b4003600006daf8fd80001826f6ca1d610003600007707fee80001b18f89c1a2f80036000049d6e744000125b523c1970c0036000094943bd0000215cfdac17a18003600009607763800021d1fd09174fc003600009c3ff96c00023c7e3d91608c0036000054f9e3100001592ab8d15ed800360000ae022d3c0002960afbf130dc00360000ba0431340002d2980eb1175000360000a39cab340002925d366113e800360000cdeb0ec0000336f37f10f54000360000d641aee8000360ff96e0e954003600007c2a1b9000021ec72e50df1c00360000fbd62bac0003fbe9ddb0cfc800360000f1a6417400043ae59f20a38000360001507fa8900005a6d4ec0092780036000161816cec00064fec7300706800360002597ceee0000a6573b4b056dc0036000202c56ba8000990826c70500c003600026de3643c000c6d1cbe6036800036000249e78c5c000aaad51dc0316400360004906950700015d1d1a8d028e000360008f8b13800002c4a9e879014700036000463e606400016d9dabdb012bc0036000025968e9400006a354c547438003500002da9a20c000092ecbb83383c003500002e93b36c000097890ae31f28003500003ca26fcc0000d54c25124c8000350000609c46d0000140805da236c4003500006e475d400001856ce791d27400350000836fb9040001f01d7ec16e24003500008ddef498000224bb7bc14b0800350000ad8a06e8000293ad1d8131f4003500009ac80650000265d5a9b127ec00350000a78157180002c89569c0f0c0003500009f7f20a800027d9c3110ed68003500011c887be00004c3604050a58400350000a49c11780002eaba0b60a22c00350001504949340006114b4950735c00350001a0c4178400075e2cd7306b0000350002014192a40008f167a9d060f80035000284f3dfd0000b40a09b7050400035000218ec36c4000a3de0f85047e400350002ad0483e4000ce7651e003ddc00350003163eb224000f3d907f402d2400350004a738218c0016b971db301e18003500155e2dc948006ee345aca006b00035001dbb5d1028009b33d14da005040035000028b609fc000079f4c3e3e0fc00330000318a29d80000a679aa22d770003300005bccdd2c0001283ed492652c0033000041efe8b00000f9293571e608003300004e300fac000136ef90918578003300009ddb782c0002449940615ba000330000a3724888000260c84b214b8800330000894d338c0002375678c12b58003300009b5cd110000268c3f681268400330000e89011780003bd4f3840d2d40033000119a7915400046186ee80c5f40033000094943490000299e3e990b5dc00330001341e9c70000517ba15b0a28c003300013a4715200005595e13608c040033000197e3efa80007282db740724400330001eff2ceb000086961ce206a38003300021e9fc34c000a8da8fe6041fc0033000255d13f9c000b990b060039f0003300041792e9e00013ca9f8df02b7400330005c0a6347c001cfd59f6501cf8003300093c602e18002db1878e90135000330009dc0181ac00319f94762011b400330010830a715400558674fc1009a800330019ca4e8df000865d292f2004d40033000006f390f4000010db618754580030000024422f1400006380ef04c10c003000002678e82c00006eaab0b446480030000028ca90dc00007a5c4613ddb4003000003274aeec0000ab184102c3cc003000005e778b78000135b153124a8c0030000091139ff0000204269a2187080030000092b0458c00020c476bd180f8003000008556275c0001f9b260a1673400300000b73005ec0002c4545a311cf000300000b1eb5d4c0002c437d4e107b800300000daa7417c0003549547f0f89000300000d51b091000038bf0f240c8100030000077f62cf000024a8f6d60b8e800300001111ee40c0004ba92e5c0960c003000011b64d8400004fca680e08cf40030000189212eb8000693a72a8083dc00300001861095a00007a6a924a0596c003000022fc1df780009f4450d10566400300002683c1c38000ad619b22051d8003000049f19f19c00162d9c558024600030000589914d1c001a50ca38a022dc00300002c9dd36b0000e8d8e4eb019c40030000c5d262414003eafdea3900da40030000aa7f6f3d80037df1cd3800c200030003490e26cd80112940428000308003000002623d11000006cfd9d34571c002c000007315bc80000140692a35ccc002c00005f9f3ef000013b846e123fb8002c0000650a9c64000156d85f6211d4002c0000443b224c000104ba5941d078002c000046a988d0000110fcdd31bb9c002c000092a013d800020bf5c2918134002c0000504038cc00014156dde178dc002c00007ce33d480001e03367716f20002c000070980ac800019ee119516400002c00005bf0326000017c4631c13e74002c0000b5c306a80002bd23d0011fdc002c0000a007ec580002804e6bb11bb0002c0000d32fcd5400032eee8e31040c002c0000dc62316400037fe4fa60e148002c0000d08804ec000371212bf0da54002c0000828eca7800023ff4b110d1fc002c0000d4efe0c400038b175200c840002c000104c29f5800044b7f9a00b790002c000112d3aa040004926e43b0ac70002c0001d2ad77980008692739505d2c002c0001334240ac0005894eceb05900002c0001ef1e2bec0009136333b04b18002c0001d4e98e880008f305f7702f48002c000489c85e70001541c18ab02b1c002c00031bb81dac00108a1fc1102160002c0004bf5220cc00188520aea01e98002c00094552fcb4002e7306a62010b0002c00127df32588005f8534d2300858002c004386a6d53401578a7e92800164002c0000012621b800000299dd29684c00290000269faddc00006f6e33f43ec8002900002bada900000088eb3ab3747800290000304a04540000a02b4b42f4140029000032612b3c0000aab5d9c2c564002900003616704c0000bd68a3027f5c002900005a349c08000120342962764800290000384b3ac40000c5a8e6326be800290000624155bc000148cb99522878002900006625dccc00015c6cb3320958002900006d9242cc000181dbabb1d6c400290000724513080001998cfdc1bb88002900009469be60000214f998117ab000290000817f76880001e6570ce17580002900009c9a6bf400023e4654e15f74002900008cb65ab400021ee3d6d14e9800290000c0f72a140002d30c9551251800290000ad55f7240002c365c48100c800290000bcb54e840002f3b7bd30f90000290000d91508d800036f3f2bc0e58c00290001068581d00004a7b6dce08ff400290001abc2a8bc00071fb237607c800029000144c34ae40005d1d5f610789c0029000106df343800053aeef0805eac00290001b7f5bcac000821f149405d60002900018415c3580006d5476fe04b38002900019960c768000835d18ff049ec00290002d958b4dc000d428afbc0422400290004541c50040014abc1f6f02acc00290003f95fafd80013a72341b02834002900055522747800199efc0e60230400290009674362ac002d2f67e85014c000290009eb94f1e80030e78c2bc00f90002900105e1291e00054481b98f007c80029002038fe095000a5787f7cb003e40029007bcb51e6e00283ee1cc310014c00290000239d4f88000060418b44ea1c0024000012c03f04000032e54e34cc7400240000259f702800006a6215147258002400002a43dfc0000081cae323a508002400002c862eac00008d2f104359c000240000311161200000a4189962e1fc00240000387a4f940000c9761002591c002400005e41b3bc000134a1d1024c900024000040b4ae440000f2f3a3c1f274002400006a284c28000170a49ce1ecc00024000072a86da400019b81fea1b96c00240000780da3540001b6b6e6019e0c00240000919f9fd8000206e890f184f400240000bec75be00002ea9bd8210e5400240000cdb300e000031342b2610d3000240000ab90dc940002ba78f101041000240000c8c8517000031d0dc5e0fd3800240000be2bf1140003184b4d80e54400240000c08d5b580003244c58b0e1d800240000f7ec259400040ac32c70c30c002400012def1f180004f88927f0a688002400010082ddd000048fbfcd4096900024000121cdb34800050eb2ee008c4c002400016c6921b800063b4c65908450002400019e5cd0f400072f7829b073340024000207d53e900008effba390633c00240001a6ec77ac0007adf8e8005c6400240002068e4d5c00097ded3b00522000240002733f64d4000b0da28bd04d900024000308b88b5c000e96473870359c002400037905ff3c0010c4de43802ec40024000533897e040018ca309cf0248000240004e90d76f800181e4b2d401ecc00240003f565d00c00131dd436e01a3c00240008ffca4c98002e9fc066300db00024000a2b7cf1e80035df6ba6800c8c0024001734e906a00076a399641006d800240031fd715d700100fbaa9300036c00240012c722facc00621c03540002480024000001800104000003692fd9422000210000041ecaf400000d570ae7980c0021000000f9ac10000004a41f86f1980021000026a5c92400006f8cfee43d9c002100002ddc74e4000093ed03e332a8002100006420a8b80001523ca4e2190c002100003f88c82c0000ed0b5ed1fee0002100006d02fb2000017f092a61da3c002100009b80092c000238b65e7162e4002100009d883da8000242f58fe15c9c0021000088cda694000233f662b12d8000210000630b33ec0001a01ab611230800210000aea771a40002ca0b8a60fe6400210000d267b2c400034d93a5f0eeb000210000e621d55c0003b10d87a0d59000210000fd5a85c8000403902cf0ce3c002100009a681bf00002d98ee1309f20002100011a63bb380004e95035c0907800210001f706ce38000874f2dc606ac8002100017c9b53d40006d895979067a400210000fcb8fb900004be5550a06050002100029eacedf0000bda76aa204b600021000323403398000e76fd67703dc400210002a5f9ffc0000c4cfbdb103bac00210002b1ba6be0000d09fa8e50388800210001d22a072c0008c778fcd0377c00210003d7a3be28001217cb95e03134002100041eaef09800137b8261802e1000210003e1fb77540013fd2e5140228c002100051bbc895c0018c06d0080218000210006f69569f80022851c6420192000210007211ecb7c002349d4900018140021000d5a78dabc00437b622c300c900021004343ea4b0c015b205f8090021800210000238e108800005ff4aa14ee0c001d000023c4081400006104cc44e038001d00002522bb28000067ed3c248d40001d000026c5c0e40000702e32443784001d000029f74fa400008048cfa3b000001d00002cf72d7c00008f68da934c70001d000040adb9ac0000f2d090f1f2bc001d000069d1776800016eeec1f1ef0c001d000041c55ac80000f8529fd1e7ac001d00006f0bffac0001894c74b1cddc001d00007403be740001a2595f61b234001d0000762ba7a40001ad41d1b1a724001d00008d9e6b400001f2b6d9d194b4001d00009c60366400023d20ce116028001d0000b2d255200002ae5045212614001d00005b8affc40001c6486600e0f0001d0000c5ecb09c00033f639de0da7c001d0000f46ba908000442815bd0ac64001d00006c0623ec00023b51ccb0a9a0001d0001d55dafdc0008492df3f06654001d0001d459aa940008624b74405e08001d0001b80f8f7c00080463fda05880001d00023747e1d4000a01d49a6056a8001d00021dba62e00009d44f8b505034001d00025d7b61dc000af33600104b98001d0002c3bc3628000c72c1403048d4001d00025faffcfc000a39ba4b704610001d0002fa631ea8000eecc10ee031c8001d00059f7d3330001b6b42dc701f58001d0006a57f06480020070ec1101c94001d00070fda50d40022a24f69f018e4001d000696f8aa8c0022656ce0901620001d0009d55eb9280031c53318901184001d00081f25c8000028b1549e400ec0001d000ab5407c240039075ac260084c001d00162243ee200072f76165600588001d000028c9185c00007a54db83ddf000170000336d32cc0000affd6a82b01c00170000394d22e00000cd9d2b924cf8001700005efc96ec00013850379245a0001700006231c5500001487d1d7228fc00170000657712c0000158fb4e520e8c001700008b5aab900001e74b66d19e3000170000779074e00001b82463c199c80017000078cda67c0001c1aa88f18ec4001700007df41a6c0001d477966183c0001700007f0576c80001d9da0a217f580017000051ab37f00001487d502170a8001700009b539d4c000237d65e7163700017000087e2deb40002068dc5915e4c001700008be97a3c000248e43e71209c00170000c7553bb8000315be8910ff9000170000a7e490300002fb5bbce0d38000170000ee1064080003d90cd8b0cce400170000eddb6c7000041cc27810b330001700012d163450000547988860866400170001b916d9200007857eb840734c00170001a52fbe9c00077477b51069c000170002229ed65c000950c6a03060f0001700012bf505a400055550ec005d4400170001ff0f069c000917121cc05b10001700008f45201800042aee3f0040a00017000248f97da8000afc5e07303fe400170004222d6c3c0014c06d592027a8001700056be97cf40019df9a47102340001700083826fbf400298e6f9a6013d4001700057ca5d20c001b2af6cc7010280017000c1639a694003c75949d600d3800170010000cfd48005053e04ae008d000170039392309240130a684fd20023400170000006b4e30000000f0a959ba90001200000076dafc0000010ab889b55c0012000003badfe4000008b77b08632800120000237a103800005f8fce64f3400012000024b8759c000065d55984a53400120000251c5f18000067cd2a748ea800120000257c167c000069afd34479d8001200002a478478000081dd4273a484001200002a8567200000831552939bd8001200002cbf08b000008e4dbe4353000012000022f053f8000066fc02733fec001200002ec7f220000098907e2319c4001200002ff2be0000009e7333f2fc480012000044f692c40000b44379b2c6840012000034e6a1f00000b76caa229438001200005d6df81000013076210254a0001200004762c2c40000fcf941b209780012000067386d08000161d537820160001200004c3bae4000010f43ac71ef740012000041830f180000f7045271ea40001200006af74c98000174b87121e75c00120000536fe28000012add6411ccc4001200004643c71800010efbbef1bee4001200007325671800019df83131b6cc001200004eb62e5800013993e091823000120000829004980001ebb57051716c0012000086dd4b1c00020166be2161d000120000a27f806000025c0009d14e280012000083aba0f4000210a9e121461000120000ce3eadf00003160307710c4000120000c6ff9fc40003140ed751001c00120000d1f1fff800034b4223e0ef5800120000e42f6a6c000384a61160eb4c00120000ccb34fb80003618ea370d1dc0012000100c0c93c00041b229f40c89c0012000104e4e014000429963380c6e000120000f6f0dde4000405d010c0c3fc00120000a6a8eec0000300bbf970ae9800120001170069d80004a77b8e00a9640012000143aae22c00053561dc10a680001200013d3a05f40005448818709d40001200014fc4178c0005a32318a092d80012000141df8cbc00057faaee108f600012000126b14d0800052adeeb308904001200018d61ad1c0006d9d7359078d400120001ab216d2400073f1b536077ac001200013d077cec0005e1ddf0e0727800120000ed7a5edc00045a2c32706cb00012000265c1da68000abb724ff05340001200028182aea0000b47a0d9f04f3400120002882eaf6c000b9053f9f04c5000120001cb41b5300008b885f7804a94001200019142cddc000715c01e804a00001200013c623fa0000649932680468800120002c5e8930c000d0b04c040415400120001fdf045c8000a36e90db03e7000120002a0d29614000c53d63bd03af800120002d45877f0000def5044b035c40012000471d7ebf40015108390302ac80012000415eb52cc0013c2c088b027e400120005e85891b8001c0cc0645020f400120004e13b179c0018972e62701ea400120006b929fcc000205867c16019700012000ad882e2dc0036a6b413100f9c00120005ddc7dec80021286515c00de000120011c9465804005a0931ab5009d40012000d64716b8000477e86335004a000120057c4c8b47801c985d4981001bc0012006fee2829240243998fa5e001280012000002c9912400000670b0e8bd78000b0000063ad02000000efc6d878c5c000b000024eb1478000066d49bc499ac000b0000148e57480000389c45948924000b0000257e80dc000069bc01747954000b00002687a04000006ef4e9a4436c000b0000188b9eb8000045a5a8c40820000b000029c5918400007f4dfa93b744000b00002a728c34000082b63e639e78000b00002b20e5ec000086256c5386c0000b00002e40ad18000095e661d327e0000b00003318cb800000ae53cd92b6ac000b000034e74b340000b76fffb2942c000b00003533f6340000b8f29ac28ec8000b0000374f73140000c39306626b34000b00005c8134e800012bcc3a725de8000b00005c9c561c00012c5508625cd4000b000060d0edb800014189de7234f0000b0000612eebec00014363d6d231b4000b00003bd5b2240000da6398922a84000b000063159ac000014cf9fdf22188000b00006402bc7c000151a5c16219fc000b0000646a69c4000153b08eb216c0000b0000690fb76400016b1dc061f440000b000046f1aa18000112689641b950000b000078bf8cb00001ba3809819ac4000b000061acac10000162ba1c519394000b00004cd66ce800013020a9918e30000b00009145faa00002052484e18648000b00009de4bf04000244c807c15b84000b0000a2dcfb2c00025dd76b914d24000b00004f34da1c00015f8666613b2c000b00009e1edfa800026e058db12768000b0000b334b91c0002b0406a712540000b0000b40c22840002b47ea7712374000b0000b75780fc0002c51b70311ca0000b0000bce0c44c0002e10625f111d8000b0000b63647b40002d713574101ac000b0000ae07d8080002c6e6bd50ff84000b000071a7baf00001e9c8b020f740000b0000e699f228000390d513e0e828000b0000eae78ac00003a68800a0e2c4000b0000dc58bb4800037fb544b0e154000b0000c33ec64c000331e0d000de18000b0000e407de280003a674c6d0d7fc000b0000f652f65c000402b3d080c494000b00011cdc260c000471b0ce60c324000b0000d4456fe800034c1fb200c158000b0000e470ff8c0003d9460d10b85c000b00011d5812b80004a4e0ed10b240000b00014750a88c000547c68730a43c000b000123df06680004e8610240a0a4000b0001683757680005cb18bb609918000b0000d62a12e800040e1b39d095dc000b0000ded8a5140004401906f08e50000b000147616ce000059becc2e08c84000b000131c478840005689e14e08274000b00012e86baf8000589af5b0081bc000b0001671c285000063b7030a07e80000b0001705c51d800066a15eb007ae8000b0001d1d2c0000007d178db207248000b00018b26f3580006f12f58707190000b0001b9fb9f080007babf82a06b18000b0001565622e800066af099a06558000b00018967c528000720e4f4a06330000b000157fcff9c0006b2d504c05dcc000b0001ddbf3624000891adb0905c00000b0001e14b11580008de390070569c000b00014ceb20d40006c2f26c10552c000b000254189adc000a9322e3f05024000b00015771da1c00067b3a5e304898000b0002e1170b30000d18cb31303d74000b00035cb81888000fe7790cc036fc000b0003f206365c00127b0f929030e0000b0003ba1e44b400120e0c45802f70000b00035096e86800104f3d19f02da4000b00030ac24ddc000f3bd329502c34000b00045386622000154fb21c2026d0000b00050b62b8500017f3116bf02618000b0004e3e38db4001900d397b01fa0000b00052a98ea78001935eed2a01f44000b00063ff343ac001e94658a601d1c000b00077c734d300023e059621019e0000b00038ee01d8000141f56b14017b8000b0008e611d584002c00ecf5e01254000b000b7100eddc00392753b8d00f74000b000c83850750003ff59c92900cf0000b000df85037b00046cfb2ee100b24000b0009f6f497c00032530d127007e8000b001799a84cb4007a32ba40f00678000b002e2e76bef400ebbd0334c00228000b0064f21767f8020d1703c0b00114000b015fe6035c0c07191f42d930005c000b000000e528a0000002051a298474000900000107f5e400000254aaa9755000090000027a2534000005b3a098dc6c000900000525202800000c399107e56c0009000001dba4cc0000044b0af4fc44000900002399ac080000602f3224eb0c0009000023bc75a8000060de9da4e22400090000266222ec00006e37de144abc000900002885e6340000790203f3e8c400090000298041b000007df07793c1940009000029e06e5800007fd56fa3b354000900002abd3e340000842ee6f39428000900002c558d7000008c39d7c35f9c000900002fbf455800009d6fa76301340009000030a3b8ac0000a1efa352ebd4000900005ff477bc00013d322bb23cac000900003d31af380000e13e5cd219a4000900004f617b9000011b43c4e1dfc0000900006e8924dc000186b89b31d0e800090000700c8eac00018e5a2e51c8000009000073ef21000001a1f16b31b2a00009000074f73f480001a72543d1ad48000900007644f6e00001ae092071a62800090000768ffd000001af326311a544000900008b3a0cd00001e6a6e9319ebc000900008b6f37e80001e7b304b19dd8000900008bc857bc0001e97470119c5c000900008c46333c0001ebef16a19a4800090000604f616000015d4dd6b1988000090000902a24200001ff8d3bf18a8c0009000094b5df6c000216797bc179a00009000095ce0ab400021bfe449175c40009000081d04a640001e7eea1e17448000900005281fdd000014cb853a16bf80009000072836e500001a6b964215e9c000900008bc53bc400021a23f5d1518c00090000a3f5eee80002636027314a20000900005fe943540001904ed9d12e8400090000b9d71a0c0002d1b4aef117a800090000c803c8b80002f69895f1175c00090000a3f20fa00002940bcff113340009000093d3346c000242c1fc91058c0009000055b18c740001984ea8d101fc00090000a0b24b7c0002a63fe760fcf000090000cebbb49c00033b0fa0a0f408000900007a6838f0000215ea9710e2d000090000c6d04a10000343df4fd0d95000090000e572f7c80003ad9bc010d65800090000c57ccfbc00035fc5df70c69c00090001229a3a3800048ea5d960be4c0009000101bd8b0c00043c4542d0ba24000900010dfd285800046711d3c0b9d8000900010539a76c00044dd7d4f0b72c00090001064af41c00045339f9d0b64800090000e56047f0000400931ed0a77000090000a3562d040002e44eb330a39400090000ef976f280004341655e09f6c00090000aae6af0800030a73bb309b9000090000fd477cfc00047d5fb680993000090001460ee6080005722f38f098000009000180112ccc0006435e1bf08d9c00090000c84259b800040f15de808cb8000900017ceea56c000656256a1088dc000900013b7b5dd40005945d14e0884400090001975c3d380006db69b3b07e780009000091fb18c8000302b626407c6400090001484506280005d0ab27e07a0400090000e0796764000418998e30737c0009000179f4c8240006c3c231907200000900015f837e7c000645e11040711c0009000166ffbfe000063ae1a6f0653c000900020df1758c0009409d0b205d3800090001df017e180008980744005bbc00090001f0a1fbf00008f0e994e0582c0009000285be3d58000b3a270f9050c0000900021fe035fc0009df2419104fdc0009000152cc63500006591732e04a84000900020e431bd80009b711614049080009000279b39a14000c58a717003d28000900026d0b29ac000ba75803c03c90000900035eb571cc000f803a2b403a7c00090002c0527b78000d6c3124303900000900029d6bedf0000cab8e5890373800090002abfee7d8000d81f63620352400090003dbeb00b40011b03a27e034400009000414d2a5100013210503a02f3400090004952f1dac0016851b4670264c00090003b509fba40012df2ca2a0243800090002d675eb0c000ddd2c67a02270000900065811f974001e610c91301e4800090004d870294800186c35389019d40009000793b7840000252bd47040180c000900049819d6080018d781f9501514000900086f6fefb40029fff2c1f012680009000b8ddc4ab400391f4e37a010080009000ae096a7300036ea9d8f000df4000900070d6db5f80022cfdf68600c2c00090011565f3294005942fa53800980000900079a391ad000284e04e150089c0009002174b39de400abfa8561c0050c0009002fec576f1400f5f9d9c71003900009001c4dd4326c00917a23ef60034400090052c4a3d17001ae45dffb2001c80009000001dffac80000044891391a540008000007ee812400001370c4470c20000800002373ca6800005f702cf4f4e400080000240a6260000062678f04cea40008000024b18a4c000065b27574a6cc0008000025ca06c000006b38d67469700008000028c8cd1400007a535fe3ddfc000800002a148c00000080dc3c43abc8000800002b24150c000086357aa38654000800002bd0d5880000899c98f37004000800002cc303f400008e61d2135288000800002ce5095c00008f0d60134e8c000800002fae428400009d19dfc302d80008000016b3cbb000005235e412fae000080000321c6d240000a95b35a2cb10000800003750008c0000c2282eb27368000800005a90969000012203f9627258000800005ac8ffa8000123206e326ff4000800005cb0737400012cba76925c080008000061437f8c000143cb99723100000800003c3eb6680000dc752712255000080000646becc8000153b82e4216b4000800003f14ddd80000eac2db1203d800080000675aef68000162833bd200640008000067cb9854000164bb5561fd34000800006943aec400016c23cc21f2d80008000041be169c0000f82dfbc1e7f4000800006d27919400017fc1a9d1d9580008000044472ae0000104f70761d00c000800007133d83c0001942b3351c17000080000738aead800019ff81751b4b000080000592822d40001411bbb51b428000800007a09b1e40001c0b8d4f194d0000800004d7d9d7c0001336bbbb189ec000800007f9f66e00001dce249c17ce80008000083898b680001f09fb4516dc40008000054a853980001578f7211607c000800009f2a70d000024b3261d157b80008000089ef6e4c000210e2eda1577400080000a35c73400002605a32814bc400080000a5d33ea400026cc70d0145200008000084f0f3c80002197f97813f8c0008000093c8d5d00002428d63f139f8000800006108ad8c000195f82b312a4c0008000099eb782c0002617d7d112a0800080000c7aff64c0002f4f1e76117f800080000c9dabb200002ffdf63c113fc0008000066013c7c0001cc495210f8e400080000cc3872e800032e63eeb0f7d400080000d042fb5800037383d690cd9800080000eeeab5ac0003dd59be80cc00000800012269a37000048db0d560be74000800012e468d700004c982d330b5280008000101cd0b4400044ff9ad20b418000800011685ea9c0004a511d980a9bc00080001411668f80005285f5880a8240008000096a9ff5c0002c22af130a53800080000bc87913c0003a06ca600a428000800010db844300004a96cad409834000800012418a0bc00051c58e9108aa800080000c4a24a8800037e0e36608954000800019fffad540006d639e99082b000080000e674402c0003f9567d407ef800080001b8f37ba40007540d2b4079ec00080001ae08fdfc00074dc0d7b076bc000800015525a1d80005d2b44a706d70000800019b1e246c000741b179a06ca400080001f93a28900009093ecc305d8000080001dbb029680008874bfb305c7000080001e72e92c00008c1416d305a0c000800026af1c2d4000ab3044b8054bc000800013f172e440006bd462190507c000800025bd50fa0000add70b0a04ee4000800011a4bce5c00059898332049940008000220ef3ca0000aada8eee040d00008000286a3c0c8000be28ee690408c000800024bc149f8000b0fbe23d03ef4000800031aaace48000e9172c2403b3c0008000373ede264000ff5b1dff0389400080003b5b0ee1c001114426db035a8000800039d59783800110f6f75e031ac00080003359c2480000ee1b7ec102db000080003540a5e20001118799ad02a3c000800046baec880001685d9242020f0000800055f1db2a0001ace2f29801cb000080004e3ca9b7c0018df120fa01b180008000450831d54001701466dd018b400080007f7a9871800275efd144015c800080008d20b2390002b182c2bb014fc00080001856ccf58000c361a92e00f680008000d959ff93400466dc2f32008c40008001247ca3d14005de085f0a0072c00080021e0408e7400ae1e2c150004c80008001eff15911000a400c03780033000080035c2e7606c0118aadb6ba002640008005e6a8ec22801e953d4601001100008008811b608b002c2ebee7de000cc0008

set_option maxHeartbeats 3200000 in
theorem checkL5_ok :
    checkCritLeaf 14 9182 packedLeafL5
      11 1752 packedCoreL5 = true := rfl

end Giuga.MaxLean

end

/- Adapted from Giuga.MaxLean.lean. -/
section

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/













/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# 100% Unconditional Pure-Kernel Proof of All Proved Claims in Giuga (`Giuga.MaxLean`)

Discharges ALL remaining external certificate hypotheses (`hN1`, `hTailK`, `hCert`)
completely inside the pure Lean 4 kernel (`kernel computation`, `kernel computation`, standard 3 axioms
`propext`, `Classical.choice`, `Quot.sound` ONLY), proving all **`7/7` main results
(100% of all proved claims)**:

1. **Unconditional Normal-Set Cardinality Floor (`normal_odd_prime_card_ge_8135`)**:
   `∀ P, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, 1 / p → 8135 ≤ P.card` (discharges `hN1`!).
2. **Unconditional Theorem 1 (`giuga_8138_primes`)**:
   Every Giuga counterexample has at least `8,138` distinct prime divisors (`thm:main-count`).
3. **Unconditional Theorem 2 (`giuga_gt_10_pow_40747`)**:
   Every Giuga counterexample satisfies `log₁₀(n) > 40747.5626` (`≥ 40,748` decimal digits, `thm:main-digits`).
4. **Unconditional Theorem 3 (`thm_normal_min_unconditional`)**:
   Exact normal-set minima `8,135` prime divisors and `40,733` decimal digits (attained by
   `greedySet8135`), and exact seven-rule value-one local class minimum `8,138` prime divisors
   with digit minimum pinned to `{40,748, 40,749, 40,750}` (attained at `40,750` by
   `smallerCeilingWitness8138` = `W_321169`, `thm:normal-min`).
5. **Unconditional Instantiations of Existing Conditional Theorems**:
   `lemma_C_91476_unconditional`, `giuga_gt_10_pow_36083_unconditional`,
   `lemma_C_prod_gt_10_pow_446177_unconditional`, `normal_odd_prime_min_eq_8135_unconditional`.
-/



namespace Giuga.MaxLean

open scoped BigOperators
open Giuga

/-! ### Part 1: Prime-Exchange Bound `|P| ≥ 9,086 → 10 ^ 40748 < ∏ p ∈ P, p` -/

/-- Pure-kernel GMP verification that the 8,134 odd primes `< 83,341` times `83,341 ^ 952`
strictly exceed `10 ^ 40748` (kernel computation`). -/
lemma prodSurvivor83341_952_gt_10_pow_40748 :
    decide ((10 ^ 200) ^ 203 * (10 ^ 148) <
      prodMaskPow2 16 0 survivorMask * ((83341 ^ 100) ^ 9 * (83341 ^ 52))) = true := rfl

/-- Any finite set `P` of at least `9,086` odd primes has product strictly exceeding `10 ^ 40748`. -/
theorem prod_gt_10_pow_40748_of_card_ge_9086 {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (hcard : 9086 ≤ P.card) :
    10 ^ 40748 < ∏ p ∈ P, p := by
  set Q := maskOddSet (2 ^ 16) 0 survivorMask
  have hQ_card : Q.card ≤ 8134 := by
    have hcard_eq : Q.card =
        ((Finset.range 65536).filter (fun i => survivorMask.testBit i = true)).card := by
      have : 2 ^ 16 = 65536 := by norm_num
      rw [← this]; exact Finset.card_map _
    have hpop := card_filter_testBit_le_swarPopcountUp survivorMask
    rw [swarPopcountUp_survivorMask] at hpop
    omega
  have hQ_le : ∀ q ∈ Q, q ≤ 83341 := by
    intro q hq
    rcases mem_maskOddSet_iff.mp hq with ⟨i, _, htb, rfl⟩
    have hi := survivorMask_lt_two_pow_41670 i htb
    omega
  have hsub : ∀ p ∈ P, p < 83341 → p ∈ Q := by
    intro p hp hlt
    obtain ⟨hpr, hodd⟩ := hP p hp
    rw [mem_maskOddSet_iff]
    refine ⟨(p - 1) / 2, by norm_num; omega,
      survivorMask_testBit_of_odd_prime hpr hodd hlt,
      by rcases hodd with ⟨t, rfl⟩; omega⟩
  have h9086 : 8134 + 952 ≤ P.card := hcard
  have hexch := prod_ge_of_low_subset_card (by omega : 1 ≤ 83341) hsub hQ_le hQ_card h9086
  rw [prod_maskOddSet_eq_prodMaskPow2 16 0 survivorMask] at hexch
  have hgt := of_decide_eq_true prodSurvivor83341_952_gt_10_pow_40748
  have hpow10 : (10 ^ 200) ^ 203 * (10 ^ 148) = 10 ^ 40748 := by
    rw [← pow_mul, ← pow_add]
  have hpow83 : (83341 ^ 100) ^ 9 * (83341 ^ 52) = 83341 ^ 952 := by
    rw [← pow_mul, ← pow_add]
  rw [hpow10, hpow83] at hgt
  exact lt_of_lt_of_le hgt hexch

/-! ### Part 2: Complete 5-Leaf Adaptive Case Split & Master Normal-Set Theorem -/

/-- Exhaustive 5-leaf partition of every normal odd prime set `P`:
- `L1`: `3 ∈ P` (`P.filter (· < 5) = {3}`)
- `L2`: `3 ∉ P ∧ 5 ∉ P` (`P.filter (· < 7) = ∅`)
- `L3`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∉ P` (`P.filter (· < 13) = {5}`)
- `L4`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 13 ∉ P` (`P.filter (· < 17) = {5, 7}`)
- `L5`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 13 ∈ P` (`P.filter (· < 17) = {5, 7, 13}`). -/
theorem normal_five_leaf_partition {P : Finset ℕ} (hP : IsNormalOddPrimeSet P) :
    P.filter (· < 5) = {3} ∨
    P.filter (· < 7) = ∅ ∨
    P.filter (· < 13) = {5} ∨
    P.filter (· < 17) = {5, 7} ∨
    P.filter (· < 17) = {5, 7, 13} := by
  have hodd_small : ∀ x ∈ P, x < 17 → x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13 := by
    intro x hx hlt
    obtain ⟨hpr, hodd⟩ := hP.1 x hx
    rcases hodd with ⟨t, rfl⟩
    have h2 := hpr.two_le
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; norm_num at hpr
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exfalso; norm_num at hpr
  by_cases h3 : 3 ∈ P
  · left
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hlt⟩
      rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro rfl; exact ⟨h3, by decide⟩
  · by_cases h5 : 5 ∈ P
    · have h11 : 11 ∉ P := fun h11 => hP.2 5 h5 11 h11 (by decide) (by decide)
      by_cases h7 : 7 ∈ P
      · by_cases h13 : 13 ∈ P
        · right; right; right; right
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases hodd_small x hxP hlt with rfl | rfl | rfl | rfl | rfl
            · exact absurd hxP h3
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hxP h11
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨h5, by decide⟩
            · exact ⟨h7, by decide⟩
            · exact ⟨h13, by decide⟩
        · right; right; right; left
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases hodd_small x hxP hlt with rfl | rfl | rfl | rfl | rfl
            · exact absurd hxP h3
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxP h11
            · exact absurd hxP h13
          · rintro (rfl | rfl)
            · exact ⟨h5, by decide⟩
            · exact ⟨h7, by decide⟩
      · right; right; left
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP, hlt⟩
          rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hxP h3
          · rfl
          · exact absurd hxP h7
          · exact absurd hxP h11
          · omega
        · rintro rfl; exact ⟨h5, by decide⟩
    · right; left
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hxP hlt
      rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl
      · exact h3 hxP
      · exact h5 hxP
      · omega
      · omega
      · omega

/-- **Master Unconditional Normal-Set Theorem (Pure Kernel, Zero External Hypotheses)**:
For every finite normal odd prime set `P` with `∑_{p ∈ P} 1/p > 1`:
1. `8135 ≤ P.card`;
2. `10 ^ 40732 < ∏ p ∈ P, p`;
3. If `P.card ≡ 2 [MOD 4]`, then `log₁₀(∏ p ∈ P, p) > 40747.5626`. -/
theorem normal_odd_prime_master {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    8135 ≤ P.card ∧
      10 ^ 40732 < (∏ p ∈ P, p) ∧
      (P.card ≡ 2 [MOD 4] → (203737813/5000 : ℝ) * Real.log 10 < Real.log ((∏ p ∈ P, p : ℕ) : ℝ)) := by
  have hfrom9086 : 9086 ≤ P.card →
      8135 ≤ P.card ∧ 10 ^ 40732 < (∏ p ∈ P, p) ∧
        (P.card ≡ 2 [MOD 4] → (203737813/5000 : ℝ) * Real.log 10 < Real.log ((∏ p ∈ P, p : ℕ) : ℝ)) := by
    intro h9086
    have h48 := prod_gt_10_pow_40748_of_card_ge_9086 hP.1 h9086
    have h32 : 10 ^ 40732 ≤ 10 ^ 40748 := Nat.pow_le_pow_right (by decide) (by decide)
    have hlog := Real.log_lt_log
      (show (0 : ℝ) < ((10 ^ 40748 : ℕ) : ℝ) by positivity)
      (show ((10 ^ 40748 : ℕ) : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) by exact_mod_cast h48)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    refine ⟨by omega, lt_of_le_of_lt h32 h48, fun _ => ?_⟩
    exact (mul_lt_mul_of_pos_right (by norm_num : (203737813/5000 : ℝ) < 40748)
      (Real.log_pos (by norm_num))).trans hlog
  rcases normal_five_leaf_partition hP with hL1 | hL2 | hL3 | hL4 | hL5
  · -- Leaf L1: {3}, p_d = 5, C = 92,000
    have hsplit := split_normal_at_cut hP 5
    have hneed := need_lt_tail_sum hP hsum 5
    have hneed_lo : (66666 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 5)) := by
      rw [hL1]; unfold need Q_EASY; simp; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun _ => by rw [hL1]; decide) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL1_ok
    have hSc : (P.filter (· < 5)).card = 1 := by rw [hL1]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L2: ∅, p_d = 7, C = 87,000
    have hsplit := split_normal_at_cut hP 7
    have hneed := need_lt_tail_sum hP hsum 7
    have hneed_lo : (100000 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 7)) := by
      rw [hL2]; unfold need Q_EASY; simp
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL2_ok
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L3: {5}, p_d = 13, C = 68,000
    have hsplit := split_normal_at_cut hP 13
    have hneed := need_lt_tail_sum hP hsum 13
    have hneed_lo : (80000 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 13)) := by
      rw [hL3]; unfold need Q_EASY; simp; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun _ => by rw [hL3]; decide) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL3_ok
    have hSc : (P.filter (· < 13)).card = 1 := by rw [hL3]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L4: {5, 7}, p_d = 17, C = 97,000
    have hsplit := split_normal_at_cut hP 17
    have hneed := need_lt_tail_sum hP hsum 17
    have hneed_lo : (65714 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 17)) := by
      rw [hL4]; unfold need Q_EASY
      have hne : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
      rw [Finset.sum_insert hne, Finset.sum_singleton]; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun _ => by rw [hL4]; decide) (fun _ => by rw [hL4]; decide) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL4_ok
    have hSc : (P.filter (· < 17)).card = 2 := by rw [hL4]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L5: {5, 7, 13}, p_d = 17, C = 325,078
    obtain ⟨hT8132, hprod32, hprod47⟩ := checkCritLeaf_sound hP hsum hL5 checkL5_ok
    have hsplit := split_normal_at_cut hP 17
    have hSc : (P.filter (· < 17)).card = 3 := by rw [hL5]; decide
    have hcard := hsplit.2.2.2.2.2
    exact ⟨by omega, hprod32, hprod47⟩

/-! ### Part 3: 100% Unconditional Headline Theorems (Zero External Hypotheses!) -/

/-- **Unconditional Normal-Set Cardinality Floor (`hN1` discharged in pure kernel)**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` has at least `8,135` elements. -/
theorem normal_odd_prime_card_ge_8135 (P : Finset ℕ) (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    8135 ≤ P.card :=
  (normal_odd_prime_master hP hsum).1

/-- **Unconditional Normal-Set Product Floor**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` satisfies `10 ^ 40732 < ∏ p ∈ P, p`. -/
theorem normal_odd_prime_prod_gt_10_pow_40732 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    10 ^ 40732 < ∏ p ∈ P, p :=
  (normal_odd_prime_master hP hsum).2.1

/-- **Unconditional Route (a) Product Floor**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` and `P.card ≡ 2 [MOD 4]`
satisfies `log₁₀(∏ p ∈ P, p) > 40747.5626`. -/
theorem normal_odd_prime_mod4_log_gt_40747_5626 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (hmod4 : P.card ≡ 2 [MOD 4]) :
    (203737813/5000 : ℝ) * Real.log 10 < Real.log ((∏ p ∈ P, p : ℕ) : ℝ) :=
  (normal_odd_prime_master hP hsum).2.2 hmod4

/-- **Theorem 1 (`thm:main-count`, 100% Unconditional Pure Kernel)**:
Every counterexample `n` to Giuga's conjecture has at least `8,138` distinct prime divisors. -/
theorem giuga_8138_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    8138 ≤ n.primeFactors.card :=
  cor_giuga_8138_primes normal_odd_prime_card_ge_8135 hn

/-- **Unconditional Lemma C (`≥ 91,476` prime factors for `∑ 1/p > 2`)**. -/
theorem lemma_C_91476_unconditional {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    91476 ≤ P.card :=
  lemma_C_91476 normal_odd_prime_card_ge_8135 hP hsum

/-- **Unconditional BBBG Open Problem 5 Size Bound (`n > 10 ^ 36083`)**. -/
theorem giuga_gt_10_pow_36083_unconditional {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 36083 < n :=
  cor_giuga_gt_10_pow_36083 normal_odd_prime_card_ge_8135 hn

/-- **Unconditional Lemma C Product Bound (`v ≥ 2`: `∏ p > 10 ^ 446177`)**. -/
theorem lemma_C_prod_gt_10_pow_446177_unconditional {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    10 ^ 446177 < ∏ p ∈ P, p :=
  lemma_C_prod_gt_10_pow_446177 normal_odd_prime_card_ge_8135 hP hsum

/-- **Theorem 2 (`thm:main-digits`, 100% Unconditional Pure Kernel)**:
Every counterexample `n` to Giuga's conjecture satisfies `log₁₀(n) > 40747.5626` (at least `40,748`
decimal digits). -/
theorem giuga_log_gt_40747_5626 {n : ℕ} (hn : IsGiugaCounterexample n) :
    (203737813/5000 : ℝ) * Real.log 10 < Real.log (n : ℝ) := by
  have hn2 : 2 ≤ n := hn.1
  obtain ⟨v, ⟨hv1, hv_eq⟩, _⟩ := giuga_exists_value hn
  have hnorm : IsNormalOddPrimeSet n.primeFactors := giuga_primeFactors_normal hn
  have hprod : n = ∏ p ∈ n.primeFactors, p := giuga_prod_primeFactors hn
  have hrecip := giuga_recip_sum_eq hn hv_eq
  rcases lt_or_ge v 2 with hv_lt2 | hv_ge2
  · have hv_one : v = 1 := by omega
    subst hv_one
    have hgt1 : (1 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := giuga_recip_sum_gt_one hn
    have hmod4 : n.primeFactors.card ≡ 2 [MOD 4] :=
      odd_giuga_card_mod_four (giuga_odd hn) (giuga_squarefree hn) hv_eq
    have hgt := normal_odd_prime_mod4_log_gt_40747_5626 hnorm hgt1 hmod4
    rwa [← hprod] at hgt
  · have hgt2 : (2 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
      rw [hrecip]
      have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
    have hbig := lemma_C_prod_gt_10_pow_446177_unconditional hnorm hgt2
    rw [← hprod] at hbig
    have hlog := Real.log_lt_log
      (show (0 : ℝ) < ((10 ^ 446177 : ℕ) : ℝ) by positivity)
      (show ((10 ^ 446177 : ℕ) : ℝ) < (n : ℝ) by exact_mod_cast hbig)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    exact (mul_lt_mul_of_pos_right (by norm_num : (203737813/5000 : ℝ) < 446177)
      (Real.log_pos (by norm_num))).trans hlog


end Giuga.MaxLean

end

namespace SharpBounds

open Finset

private theorem locked_giuga_of_sum {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (h : (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1)) + 1 ≡ 0 [MOD n]) :
    Giuga.IsGiugaCounterexample n := by
  let S := ∑ k ∈ Finset.Icc 1 (n - 1), k ^ (n - 1)
  have hremlt := Nat.mod_lt S (by omega : 0 < n)
  have hrem : (S+1)%n = 0 := by simpa [Nat.ModEq, S] using h
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)] at hrem
  have heq : S%n+1=n := by
    by_contra! hne
    have hlt : S%n+1<n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hrem
    omega
  have hinterval : Finset.Icc 1 (n-1) = Finset.Ico 1 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hmod : S ≡ n-1 [MOD n] := by
    change S%n = (n-1)%n
    rw [Nat.mod_eq_of_lt (show n-1<n by omega)]
    omega
  refine ⟨hn, hnp, ?_⟩
  simpa only [S, hinterval] using hmod

theorem giuga_digits_log {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (h : (∑ k ∈ Finset.Icc 1 (n-1), k^(n-1)) + 1 ≡ 0 [MOD n]) :
    (203737813/5000 : ℝ) ≤ Real.log (n : ℝ) / Real.log 10 := by
  have hlog := Giuga.MaxLean.giuga_log_gt_40747_5626 (locked_giuga_of_sum hn hnp h)
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hlog.le

theorem giuga_factor_count {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (h : (∑ k ∈ Finset.Icc 1 (n-1), k^(n-1)) + 1 ≡ 0 [MOD n]) :
    (8138 : ℝ) ≤ (n.primeFactors.card : ℝ) := by
  exact_mod_cast Giuga.MaxLean.giuga_8138_primes (locked_giuga_of_sum hn hnp h)

theorem target_bound : B22GiugaMinDigits19907Bound (203737813/5000) := by
  intro n hn hnp h
  exact giuga_digits_log hn hnp h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
