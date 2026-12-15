import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Positivity
/-
Michael Piscitelli, Erdos672.NoFourSquaresInAP, Apache-2.0.
https://github.com/herakles-dev/erdos672-four-squares-lean/tree/be8bcb6ddb9f8c3dc43e3535a34b0d4f3075c6ed
Trimmed after the four-squares theorem, ported its dependencies to Mathlib v4.36,
and added a four-block counting adapter.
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

   Copyright 2026 D. Michael Piscitelli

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

namespace Erdos672

/-- **Euler's theorem, `d = 1` case.** Four consecutive positive integers starting at `n`
never have a product that is a perfect square.

Proof idea: `n(n+1)(n+2)(n+3) + 1 = (n² + 3n + 1)²` (a pure `ring` identity, no subtraction
needed since `d⁴ = 1`). Writing `x := n² + 3n + 1`, the product `P` satisfies `P + 1 = x²`, i.e.
`P = x² - 1`. Since `n ≥ 1` forces `x ≥ 5 > 1`, `P` lies strictly between the consecutive squares
`(x-1)²` and `x²`, hence cannot itself be a perfect square. -/
theorem ap4_prod_ne_sq_d_eq_one (n q : ℕ) (hn : 0 < n) :
    n * (n + 1) * (n + 1 + 1) * (n + 1 + 1 + 1) ≠ q ^ 2 := by
  intro heq
  set x := n ^ 2 + 3 * n + 1 with hx_def
  have hkey : n * (n + 1) * (n + 1 + 1) * (n + 1 + 1 + 1) + 1 = x ^ 2 := by
    rw [hx_def]; ring
  have hxq : q ^ 2 + 1 = x ^ 2 := by rw [← heq]; exact hkey
  have hx5 : 5 ≤ x := by rw [hx_def]; nlinarith
  have hqx : q < x := by
    by_contra h
    have hle : x ≤ q := by omega
    have : x ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hqx' : q + 1 ≤ x := by omega
  have hstep : (q + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hqx' 2
  nlinarith [hxq, hx5, hstep]

/-! ## Reduction lemmas for the `d ≥ 2` crux (Euler's infinite descent)

These are leaves in the `proof-strategist` decomposition of `ap4_prod_ne_sq_d_ge_two`. Given
the anchor `x := n² + 3nd + d²` with `P + d⁴ = x²`, `gcd(x,d) = 1`, and `q² + d⁴ = x²`, set
`a := x - q`, `b := x + q` (so `a*b = d⁴` in `ℤ`). The lemmas below establish: `gcd(x,q) = 1`
(sg-coprime), `1 ≤ a ≤ d² - 1` (sg5), `gcd(a,b) ∣ 2` (sg7a), the odd-branch 4th-power
extraction `a = e⁴, b = f⁴, e*f = d` (sg7b), the algebra bridge to `(f²-e²)² = 2n(n+3d)`
(sg7c), and the two summit lemmas — the descent core (sg7d) and the even-`d` branch (sg7e) —
now both fully proved (they reduce to `concordant_forms_core` / `no_four_squares_in_ap`). -/

/-- **sg-coprime.** If `q² + d⁴ = x²` and `gcd(x,d) = 1`, then `gcd(x,q) = 1`.
Proof: `g := gcd(x,q)` divides `x² - q² = d⁴`; since `g ∣ x` and `Coprime x d`, `Coprime g d`,
hence `Coprime g (d⁴)`; combined with `g ∣ d⁴` this forces `g = 1`. -/
theorem coprime_of_sq_sub_sq_eq_pow4 (x q d : ℕ) (hxq : q ^ 2 + d ^ 4 = x ^ 2)
    (hcop : Nat.Coprime x d) : Nat.Coprime x q := by
  set g := Nat.gcd x q with hg_def
  have hgx : g ∣ x := Nat.gcd_dvd_left x q
  have hgq : g ∣ q := Nat.gcd_dvd_right x q
  have hgx2 : g ∣ x ^ 2 := dvd_pow hgx two_ne_zero
  have hgq2 : g ∣ q ^ 2 := dvd_pow hgq two_ne_zero
  have hgd4 : g ∣ d ^ 4 := by
    have hsub : g ∣ x ^ 2 - q ^ 2 := Nat.dvd_sub hgx2 hgq2
    have heqsub : x ^ 2 - q ^ 2 = d ^ 4 := by omega
    rwa [heqsub] at hsub
  have hcop_gd : Nat.Coprime g d := hcop.coprime_dvd_left hgx
  have hcop_gd4 : Nat.Coprime g (d ^ 4) := hcop_gd.pow_right 4
  have hg1 : g = 1 := by
    have := hcop_gd4
    unfold Nat.Coprime at this
    rwa [Nat.gcd_eq_left hgd4] at this
  show Nat.gcd x q = 1
  rw [← hg_def, hg1]

/-- **sg7a.** If `x` and `q` are coprime integers, then `Int.gcd (x - q) (x + q) ∣ 2`.
Proof: any common divisor `g` of `a := x - q`, `b := x + q` divides `a + b = 2x` and
`b - a = 2q`; Bézout on `gcd x q = 1` gives `1 = x·A + q·B` (`Int.gcd_eq_gcd_ab`), so
`g ∣ 2 = 2x·A + 2q·B`. -/
theorem gcd_sub_add_dvd_two_of_coprime (x q : ℤ) (hcop : Int.gcd x q = 1) :
    Int.gcd (x - q) (x + q) ∣ 2 := by
  have hga : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ (x - q) := Int.gcd_dvd_left (x - q) (x + q)
  have hgb : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ (x + q) := Int.gcd_dvd_right (x - q) (x + q)
  have hg2x : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ 2 * x := by
    have hsum : (x - q) + (x + q) = 2 * x := by ring
    rw [← hsum]; exact dvd_add hga hgb
  have hg2q : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ 2 * q := by
    have hdiff : (x + q) - (x - q) = 2 * q := by ring
    rw [← hdiff]; exact dvd_sub hgb hga
  have hbez : (1 : ℤ) = x * Int.gcdA x q + q * Int.gcdB x q := by
    have := Int.gcd_eq_gcd_ab x q
    rwa [hcop, Nat.cast_one] at this
  have h2 : (2 : ℤ) = (2 * x) * Int.gcdA x q + (2 * q) * Int.gcdB x q := by
    linear_combination 2 * hbez
  have hgdvd2 : (↑(Int.gcd (x - q) (x + q)) : ℤ) ∣ (2 : ℤ) := by
    rw [h2]
    exact dvd_add (hg2x.mul_right _) (hg2q.mul_right _)
  exact_mod_cast hgdvd2

/-- Even powers only see the absolute value: `y ^ 4 = (|y|.toNat) ^ 4` cast to `ℤ`. -/
private theorem pow_four_natAbs (y : ℤ) : y ^ 4 = ((y.natAbs : ℤ)) ^ 4 := by
  have h1 : (|y| : ℤ) ^ 2 = y ^ 2 := sq_abs y
  have h2 : (y.natAbs : ℤ) = |y| := (Int.abs_eq_natAbs y).symm
  calc y ^ 4 = (y ^ 2) ^ 2 := by ring
    _ = ((|y| : ℤ) ^ 2) ^ 2 := by rw [h1]
    _ = (|y| : ℤ) ^ 4 := by ring
    _ = ((y.natAbs : ℤ)) ^ 4 := by rw [h2]

/-- The companion fact in `|y|` form: `|y| ^ 4 = y ^ 4`. -/
private theorem abs_pow_four (y : ℤ) : (|y| : ℤ) ^ 4 = y ^ 4 := by
  rw [pow_four_natAbs y, Int.abs_eq_natAbs]

/-- **sg7b (odd branch).** If `a * b = d ^ 4` with `Int.gcd a b = 1` and `a, b > 0`, then `a, b`
are each a positive integer's 4th power, with the two roots multiplying to `d`.
Proof: `exists_associated_pow_of_mul_eq_pow` applied to `a*b = d^4` (and, by symmetry, to
`b*a = d^4`) gives `d1, d2` with `a` associated to `d1^4` and `b` associated to `d2^4`; since
`d1^4, d2^4 ≥ 0` and `a, b > 0`, the associating unit must be `1` (not `-1`) in each case, so
`a = d1^4, b = d2^4`; take `e := |d1|, f := |d2|` (even powers ignore sign) and recover
`e * f = d` from `(e*f)^4 = a*b = d^4` by injectivity of `(·)^4` on `ℕ`. -/
theorem sg7b_odd_branch (d : ℕ) (a b : ℤ) (hab : a * b = (d : ℤ) ^ 4)
    (hgcd1 : Int.gcd a b = 1) (ha_pos : 0 < a) (hb_pos : 0 < b) :
    ∃ e f : ℕ, a = (e : ℤ) ^ 4 ∧ b = (f : ℤ) ^ 4 ∧ e * f = d := by
  have hunit_ab : IsUnit (GCDMonoid.gcd a b) := by
    rw [← Int.coe_gcd, hgcd1, Nat.cast_one]; exact isUnit_one
  obtain ⟨d1, hd1⟩ := exists_associated_pow_of_mul_eq_pow hunit_ab hab
  have hunit_ba : IsUnit (GCDMonoid.gcd b a) := (gcd_comm' a b).isUnit_iff.mp hunit_ab
  have hab' : b * a = (d : ℤ) ^ 4 := by rw [mul_comm]; exact hab
  obtain ⟨d2, hd2⟩ := exists_associated_pow_of_mul_eq_pow hunit_ba hab'
  obtain ⟨u1, hu1⟩ := hd1
  obtain ⟨u2, hu2⟩ := hd2
  have hd1_nonneg : (0 : ℤ) ≤ d1 ^ 4 := by positivity
  have hd2_nonneg : (0 : ℤ) ≤ d2 ^ 4 := by positivity
  have hu1_one : u1 = 1 := by
    rcases Int.units_eq_one_or u1 with h | h
    · exact h
    · exfalso; rw [h] at hu1; simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hu1
      omega
  have hu2_one : u2 = 1 := by
    rcases Int.units_eq_one_or u2 with h | h
    · exact h
    · exfalso; rw [h] at hu2; simp only [Units.val_neg, Units.val_one, mul_neg, mul_one] at hu2
      omega
  rw [hu1_one, Units.val_one, mul_one] at hu1
  rw [hu2_one, Units.val_one, mul_one] at hu2
  refine ⟨d1.natAbs, d2.natAbs, ?_, ?_, ?_⟩
  · rw [← hu1]; exact pow_four_natAbs d1
  · rw [← hu2]; exact pow_four_natAbs d2
  · have hz : ((d1.natAbs * d2.natAbs : ℕ) : ℤ) ^ 4 = (d : ℤ) ^ 4 := by
      push_cast
      rw [mul_pow, abs_pow_four d1, abs_pow_four d2, hu1, hu2, hab]
    have hz' : (d1.natAbs * d2.natAbs) ^ 4 = d ^ 4 := by exact_mod_cast hz
    exact Nat.pow_left_injective (by norm_num) hz'

/-- **sg7c.** The algebra bridge: if `e * f = d` and `e⁴ + f⁴ = 2*(n² + 3nd + d²)`
(the latter being `a + b = 2x` once `a = e⁴, b = f⁴`), then `(f² - e²)² = 2n(n + 3d)`. -/
theorem sg7c_bridge (n d e f : ℕ) (hef : e * f = d)
    (hsum : (e : ℤ) ^ 4 + (f : ℤ) ^ 4 = 2 * ((n : ℤ) ^ 2 + 3 * n * d + d ^ 2)) :
    ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) ^ 2 = 2 * (n : ℤ) * ((n : ℤ) + 3 * d) := by
  have hefz : (e : ℤ) * (f : ℤ) = (d : ℤ) := by exact_mod_cast hef
  linear_combination hsum - 2 * ((d : ℤ) + (e : ℤ) * (f : ℤ)) * hefz

/-- A perfect square is `0` or `1` mod `4`. -/
private theorem sq_mod_four (m : ℕ) : m ^ 2 % 4 = 0 ∨ m ^ 2 % 4 = 1 := by
  have h : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hpm : m ^ 2 % 4 = (m % 4) ^ 2 % 4 := by rw [Nat.pow_mod]
  rw [hpm]
  interval_cases (m % 4) <;> decide

/-- Odd squares are `1` mod `8`: for `m` odd, `m² % 8 = 1`.
Proof: `m = 2k+1`, so `m² = 4·k(k+1) + 1`; `k(k+1)` is even (`Nat.even_mul_succ_self`), say
`= j + j`, giving `m² = 8j + 1`. -/
private theorem odd_sq_mod_eight (m : ℕ) (hm : Odd m) : m ^ 2 % 8 = 1 := by
  obtain ⟨k, hk⟩ := hm
  subst hk
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have heq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [hj] at heq
  omega

/-- **Auxiliary (√2 irrationality, ℕ form).** No positive `b` satisfies `a² = 2·b²`.
Proof: infinite descent on `b` — `a² = 2b²` forces `a` even, `a = 2k`, hence `b² = 2k²` with
`k < b`, so the strong induction hypothesis gives `k = 0`, whence `b = 0`. -/
private theorem eq_zero_of_sq_eq_two_mul_sq_nat :
    ∀ b : ℕ, ∀ a : ℕ, a ^ 2 = 2 * b ^ 2 → b = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hab
    rcases Nat.eq_zero_or_pos b with hb | hb
    · exact hb
    · exfalso
      rcases Nat.even_or_odd a with hae | hao
      · obtain ⟨k, hk⟩ := hae
        have hb2 : b ^ 2 = 2 * k ^ 2 := by subst hk; nlinarith
        have hkb : k < b := by nlinarith [hb2, sq_nonneg k, hb]
        have hk0 := ih k hkb b hb2
        subst hk0; simp at hb2; omega
      · obtain ⟨k, hk⟩ := hao
        subst hk
        have hexp : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
        rw [hexp] at hab; omega

/-- **Auxiliary (√2 irrationality, ℤ form).** `a² = 2·b²` over `ℤ` forces `b = 0`. -/
private theorem eq_zero_of_sq_eq_two_mul_sq (a b : ℤ) (h : a ^ 2 = 2 * b ^ 2) : b = 0 := by
  have hnat : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
    have h1 : (a.natAbs : ℤ) ^ 2 = 2 * (b.natAbs : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact h
    exact_mod_cast h1
  have := eq_zero_of_sq_eq_two_mul_sq_nat b.natAbs a.natAbs hnat
  simpa using this

/-! ## The Fermat descent for the primitive case

The primitive configuration is shown to be **contradictory** (so the descent step holds
vacuously — a strictly stronger conclusion than producing a smaller AP). The route:
1. primitivity ⇒ `r, s, t, u` odd and `gcd r t = gcd s u = 1`;
2. halving, `t = P + Q`, `r = P − Q`, `u = P' + Q'`, `s = P' − Q'`, turns the two relations into
   two Pythagorean triples `(P, Q, s)`, `(P', Q', t)` of **equal area** `P Q = P' Q'`;
3. the four-way factorisation `P = g p, Q = h q, P' = g q, Q' = h p` gives
   `2 g h p q = (g² − h²)(q² − p²)`, whose cofactors multiply to `2`, yielding a coprime pair
   `(X, Y)` with `X² + Y²` and `X² + 4Y²` both squares (Euler's concordant form `(1, 4)`);
4. that concordant form has no nontrivial solution — an infinite descent on `|X|·|Y|` via two
   applications of `PythagoreanTriple.coprime_classification'` and one more four-way
   factorisation, with the residual cofactor `k ∣ 3` killed by squares mod `3`. -/

/-- Squares mod 3 are `0,1`, so `3 ∣ a² + b²` forces `3 ∣ a` and `3 ∣ b`. -/
private theorem fsap_three_dvd_of_sq_add_sq (a b : ℤ) (h : (3 : ℤ) ∣ a ^ 2 + b ^ 2) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have hz : ((a ^ 2 + b ^ 2 : ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h
  push_cast at hz
  obtain ⟨ha, hb⟩ := key _ _ hz
  constructor
  · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
  · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp hb

/-- Descent core for the concordant form `(1,4)`: from `x² − y² = a² − b²`, `x y = 2 a b`
(coprime pairs, `y` even) extract a smaller concordant pair. -/
private theorem fsap_descent_core (x y a b : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : IsCoprime x y) (hab : IsCoprime a b) (hy2 : 2 ∣ y)
    (h1 : x ^ 2 - y ^ 2 = a ^ 2 - b ^ 2) (h2 : x * y = 2 * (a * b)) :
    ∃ X Y : ℤ, X ≠ 0 ∧ Y ≠ 0 ∧ IsCoprime X Y ∧ (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) ∧
      (∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) ∧ X.natAbs * Y.natAbs * 2 ≤ x.natAbs * y.natAbs := by
  obtain ⟨y', rfl⟩ := hy2
  have hy' : y' ≠ 0 := by rintro rfl; simp at hy
  have h2' : x * y' = a * b := by
    have : 2 * (x * y') = 2 * (a * b) := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hxab : x ∣ a * b := Dvd.intro y' h2'
  obtain ⟨x₁, x₂, hx₁a, hx₂b, hx12⟩ := exists_dvd_and_dvd_of_dvd_mul hxab
  obtain ⟨y₁, hy₁⟩ := hx₁a
  obtain ⟨y₂, hy₂⟩ := hx₂b
  have hx₁ : x₁ ≠ 0 := by rintro rfl; simp at hx12; exact hx hx12
  have hx₂ : x₂ ≠ 0 := by rintro rfl; simp at hx12; exact hx hx12
  have hy12 : y' = y₁ * y₂ := by
    have : x₁ * x₂ * y' = x₁ * x₂ * (y₁ * y₂) := by
      rw [← hx12, h2', hy₁, hy₂, hx12]; ring
    exact mul_left_cancel₀ (mul_ne_zero hx₁ hx₂) this
  have hy₁ne : y₁ ≠ 0 := by rintro rfl; simp at hy12; exact hy' hy12
  have hy₂ne : y₂ ≠ 0 := by rintro rfl; simp at hy12; exact hy' hy12
  subst hx12 hy₁ hy₂ hy12
  have hkey : x₂ ^ 2 * (x₁ ^ 2 + y₂ ^ 2) = y₁ ^ 2 * (x₁ ^ 2 + 4 * y₂ ^ 2) := by
    linear_combination h1
  have hc21 : IsCoprime x₂ y₁ :=
    hxy.mono ⟨x₁, by ring⟩ ⟨2 * y₂, by ring⟩
  have hc12 : IsCoprime x₁ y₂ :=
    hab.mono ⟨y₁, by ring⟩ ⟨x₂, by ring⟩
  have hdvd : y₁ ^ 2 ∣ x₁ ^ 2 + y₂ ^ 2 :=
    (hc21.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left (Dvd.intro _ hkey.symm)
  obtain ⟨k, hk⟩ := hdvd
  have hk' : x₁ ^ 2 + 4 * y₂ ^ 2 = x₂ ^ 2 * k := by
    have : y₁ ^ 2 * (x₁ ^ 2 + 4 * y₂ ^ 2) = y₁ ^ 2 * (x₂ ^ 2 * k) := by
      rw [← hkey, hk]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hy₁ne) this
  have hkpos : 0 < k := by
    have h1pos : 0 < x₁ ^ 2 + y₂ ^ 2 := by positivity
    by_contra hneg
    have : y₁ ^ 2 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.mp hneg)
    linarith
  have hk3 : k ∣ 3 := by
    obtain ⟨u, v, huv⟩ := hc12.pow (m := 2) (n := 2)
    exact ⟨u * (4 * y₁ ^ 2 - x₂ ^ 2) + v * (x₂ ^ 2 - y₁ ^ 2), by
      linear_combination (-3) * huv + (4 * u - v) * hk + (v - u) * hk'⟩
  have hkle : k ≤ 3 := Int.le_of_dvd (by norm_num) hk3
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · refine ⟨x₁, y₂, hx₁, hy₂ne, hc12, ⟨y₁, by rw [hk]; ring⟩, ⟨x₂, by rw [hk']; ring⟩, ?_⟩
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
    have h2n : (2 : ℤ).natAbs = 2 := rfl
    rw [h2n]
    have hx₂p : 0 < x₂.natAbs := Int.natAbs_pos.mpr hx₂
    have hy₁p : 0 < y₁.natAbs := Int.natAbs_pos.mpr hy₁ne
    have e : x₁.natAbs * x₂.natAbs * (2 * (y₁.natAbs * y₂.natAbs)) =
        x₁.natAbs * y₂.natAbs * 2 * (x₂.natAbs * y₁.natAbs) := by ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hx₂p hy₁p)
  · exact absurd hk3 (by norm_num)
  · exfalso
    have h3 : (3 : ℤ) ∣ x₁ ^ 2 + y₂ ^ 2 := ⟨y₁ ^ 2, by rw [hk]; ring⟩
    obtain ⟨h3a, h3b⟩ := fsap_three_dvd_of_sq_add_sq x₁ y₂ h3
    have hu := hc12.isUnit_of_dvd' h3a h3b
    rw [Int.isUnit_iff] at hu
    omega

/-- One descent step for the concordant form `(1,4)` when `X` is odd. -/
private theorem fsap_concordant_descent_odd (X Y : ℤ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y) (hXodd : X % 2 = 1)
    (hZ : ∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) (hW : ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) :
    ∃ X' Y' : ℤ, X' ≠ 0 ∧ Y' ≠ 0 ∧ IsCoprime X' Y' ∧ (∃ Z, X' ^ 2 + Y' ^ 2 = Z ^ 2) ∧
      (∃ W, X' ^ 2 + 4 * Y' ^ 2 = W ^ 2) ∧ X'.natAbs * Y'.natAbs < X.natAbs * Y.natAbs := by
  obtain ⟨Z, hZ⟩ := hZ
  obtain ⟨W, hW⟩ := hW
  have hX2 : 0 < X ^ 2 := by positivity
  have hZpos : 0 < |Z| := by
    rw [abs_pos]; rintro rfl; nlinarith [sq_nonneg Y]
  have hPT1 : PythagoreanTriple X Y |Z| := by
    show X * X + Y * Y = |Z| * |Z|
    have : |Z| * |Z| = Z ^ 2 := by rw [← sq, sq_abs]
    rw [this, ← hZ]; ring
  obtain ⟨m, n, hXmn, hYmn, hZmn, hmn, hpar, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hPT1 (Int.isCoprime_iff_gcd_eq_one.mp hXY) hXodd hZpos
  have hm : m ≠ 0 := by rintro rfl; simp at hYmn; exact hY hYmn
  have hn : n ≠ 0 := by rintro rfl; simp at hYmn; exact hY hYmn
  have hcmn : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hWpos : 0 < |W| := by
    rw [abs_pos]; rintro rfl; nlinarith [sq_nonneg Y]
  have hPT2 : PythagoreanTriple (m ^ 2 - n ^ 2) (4 * m * n) |W| := by
    show (m ^ 2 - n ^ 2) * (m ^ 2 - n ^ 2) + (4 * m * n) * (4 * m * n) = |W| * |W|
    have : |W| * |W| = W ^ 2 := by rw [← sq, sq_abs]
    rw [this, ← hW, hXmn, hYmn]; ring
  have hX2' : IsCoprime X 2 := by
    obtain ⟨k, hk⟩ := Int.odd_iff.mpr hXodd
    exact ⟨1, -k, by rw [hk]; ring⟩
  have hcop2 : Int.gcd (m ^ 2 - n ^ 2) (4 * m * n) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have hc4 : IsCoprime (m ^ 2 - n ^ 2) 4 := by
      rw [← hXmn]
      have := hX2'.pow_right (n := 2)
      norm_num at this
      exact this
    have hc1 : IsCoprime (m ^ 2 - n ^ 2) m := by
      have e : m ^ 2 - n ^ 2 = -n ^ 2 + m * m := by ring
      rw [e]; exact (hcmn.symm.pow_left (m := 2)).neg_left.add_mul_left_left m
    have hc2 : IsCoprime (m ^ 2 - n ^ 2) n := by
      have e : m ^ 2 - n ^ 2 = m ^ 2 + n * (-n) := by ring
      rw [e]; exact (hcmn.pow_left (m := 2)).add_mul_left_left (-n)
    exact (hc4.mul_right hc1).mul_right hc2
  have hpar2 : (m ^ 2 - n ^ 2) % 2 = 1 := by rw [← hXmn]; exact hXodd
  obtain ⟨a, b, hab1, hab2, hWab, hgab, hpar', ha0⟩ :=
    PythagoreanTriple.coprime_classification' hPT2 hcop2 hpar2 hWpos
  have hab : a * b = 2 * (m * n) := by linarith
  have hcab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hgab
  have hmn0 : m * n ≠ 0 := mul_ne_zero hm hn
  have hab0 : a * b ≠ 0 := by rw [hab]; exact mul_ne_zero two_ne_zero hmn0
  have ha : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb : b ≠ 0 := right_ne_zero_of_mul hab0
  have hcore : ∃ X' Y' : ℤ, X' ≠ 0 ∧ Y' ≠ 0 ∧ IsCoprime X' Y' ∧ (∃ Z, X' ^ 2 + Y' ^ 2 = Z ^ 2) ∧
      (∃ W, X' ^ 2 + 4 * Y' ^ 2 = W ^ 2) ∧ X'.natAbs * Y'.natAbs * 2 ≤ a.natAbs * b.natAbs := by
    rcases hpar' with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ := fsap_descent_core b a n m hb ha hcab.symm
        hcmn.symm (Int.dvd_of_emod_eq_zero ha2) (by linear_combination hab1)
        (by linear_combination hab)
      exact ⟨X', Y', h1, h2, h3, h4, h5, by rw [mul_comm a.natAbs]; exact h6⟩
    · exact fsap_descent_core a b m n ha hb hcab hcmn (Int.dvd_of_emod_eq_zero hb2) hab1.symm hab
  obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ := hcore
  refine ⟨X', Y', h1, h2, h3, h4, h5, ?_⟩
  have habn : a.natAbs * b.natAbs = 2 * (m.natAbs * n.natAbs) := by
    have := congrArg Int.natAbs hab
    simpa [Int.natAbs_mul] using this
  have hYn : Y.natAbs = 2 * (m.natAbs * n.natAbs) := by
    rw [hYmn, Int.natAbs_mul, Int.natAbs_mul, mul_assoc]; rfl
  have hXpos : 0 < X.natAbs := Int.natAbs_pos.mpr hX
  have hmnpos : 0 < m.natAbs * n.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr hm) (Int.natAbs_pos.mpr hn)
  rw [hYn]
  have : 2 * (m.natAbs * n.natAbs) ≤ X.natAbs * (2 * (m.natAbs * n.natAbs)) :=
    Nat.le_mul_of_pos_left _ hXpos
  omega

/-- One descent step for the concordant form `(1,4)` (general parity). -/
private theorem fsap_concordant_descent (X Y : ℤ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hXY : IsCoprime X Y)
    (hZ : ∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) (hW : ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) :
    ∃ X' Y' : ℤ, X' ≠ 0 ∧ Y' ≠ 0 ∧ IsCoprime X' Y' ∧ (∃ Z, X' ^ 2 + Y' ^ 2 = Z ^ 2) ∧
      (∃ W, X' ^ 2 + 4 * Y' ^ 2 = W ^ 2) ∧ X'.natAbs * Y'.natAbs < X.natAbs * Y.natAbs := by
  rcases Int.even_or_odd X with hXe | hXo
  · obtain ⟨X₀, hX₀⟩ := hXe
    obtain ⟨Z, hZ⟩ := hZ
    obtain ⟨W, hW⟩ := hW
    have hX₀ne : X₀ ≠ 0 := by rintro rfl; simp at hX₀; exact hX hX₀
    have h2X : (2 : ℤ) ∣ X := ⟨X₀, by rw [hX₀]; ring⟩
    have hYo : Y % 2 = 1 := by
      rcases Int.even_or_odd Y with hYe | hYo
      · exfalso
        have hu := hXY.isUnit_of_dvd' h2X hYe.two_dvd
        rw [Int.isUnit_iff] at hu
        omega
      · exact Int.odd_iff.mp hYo
    have hWe : Even W := by
      have : Even (W ^ 2) := ⟨2 * X₀ ^ 2 + 2 * Y ^ 2, by rw [← hW, hX₀]; ring⟩
      exact (Int.even_pow' two_ne_zero).mp this
    obtain ⟨W₀, hW₀⟩ := hWe
    have hcop : IsCoprime Y X₀ := hXY.symm.of_isCoprime_of_dvd_right ⟨2, by rw [hX₀]; ring⟩
    have hZ' : ∃ Z, Y ^ 2 + X₀ ^ 2 = Z ^ 2 := by
      refine ⟨W₀, ?_⟩
      have h4 : 4 * (Y ^ 2 + X₀ ^ 2) = 4 * W₀ ^ 2 := by
        rw [hX₀, hW₀] at hW; linear_combination hW
      exact mul_left_cancel₀ (by norm_num) h4
    have hW' : ∃ W, Y ^ 2 + 4 * X₀ ^ 2 = W ^ 2 := ⟨Z, by rw [hX₀] at hZ; linear_combination hZ⟩
    obtain ⟨X', Y', h1, h2, h3, h4, h5, h6⟩ :=
      fsap_concordant_descent_odd Y X₀ hY hX₀ne hcop hYo hZ' hW'
    refine ⟨X', Y', h1, h2, h3, h4, h5, ?_⟩
    have hXn : X.natAbs = 2 * X₀.natAbs := by rw [hX₀]; omega
    rw [hXn]
    have e : 2 * X₀.natAbs * Y.natAbs = 2 * (Y.natAbs * X₀.natAbs) := by ring
    rw [e]; omega
  · exact fsap_concordant_descent_odd X Y hX hY hXY (Int.odd_iff.mp hXo) hZ hW

/-- **No nontrivial solution of Euler's concordant form `(1,4)`:** there is no coprime pair of
nonzero integers `X, Y` with both `X² + Y²` and `X² + 4Y²` perfect squares (infinite descent on
`|X|·|Y|`). -/
private theorem fsap_no_concordant_pair : ∀ N : ℕ, ∀ X Y : ℤ, X.natAbs * Y.natAbs = N →
    X ≠ 0 → Y ≠ 0 → IsCoprime X Y → (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) →
    (∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2) → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X Y hN hX hY hXY hZ hW
    obtain ⟨X', Y', hX', hY', hXY', hZ', hW', hlt⟩ := fsap_concordant_descent X Y hX hY hXY hZ hW
    exact ih _ (hN ▸ hlt) X' Y' rfl hX' hY' hXY' hZ' hW'

/-- Parity bookkeeping: a primitive 4-term AP of squares has all four roots odd. -/
private theorem fsap_four_ap_all_odd (r s t u : ℤ) (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2)
    (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) (hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1) :
    Odd r ∧ Odd s ∧ Odd t ∧ Odd u := by
  have hro : Odd r := by
    by_contra hre
    rw [Int.not_odd_iff_even] at hre
    obtain ⟨k, hk⟩ := hre
    have hr4 : r ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    have ht2 : t ^ 2 % 2 = 0 := by omega
    have hte : Even t := (Int.even_pow' two_ne_zero).mp (Int.even_iff.mpr ht2)
    obtain ⟨l, hl⟩ := hte
    have ht4 : t ^ 2 = 4 * l ^ 2 := by rw [hl]; ring
    have hs2 : s ^ 2 % 2 = 0 := by omega
    have hse : Even s := (Int.even_pow' two_ne_zero).mp (Int.even_iff.mpr hs2)
    obtain ⟨j, hj⟩ := hse
    have hs4 : s ^ 2 = 4 * j ^ 2 := by rw [hj]; ring
    have hu2 : u ^ 2 % 2 = 0 := by omega
    have hue : Even u := (Int.even_pow' two_ne_zero).mp (Int.even_iff.mpr hu2)
    have h2r : (2 : ℤ) ∣ r := ⟨k, by rw [hk]; ring⟩
    have h2t : (2 : ℤ) ∣ t := ⟨l, by rw [hl]; ring⟩
    have h2s : (2 : ℤ) ∣ s := ⟨j, by rw [hj]; ring⟩
    have h2u : (2 : ℤ) ∣ u := hue.two_dvd
    have hg1 : (2 : ℕ) ∣ Int.gcd r s := Int.dvd_gcd (by exact_mod_cast h2r) (by exact_mod_cast h2s)
    have hg2 : (2 : ℕ) ∣ Int.gcd t u := Int.dvd_gcd (by exact_mod_cast h2t) (by exact_mod_cast h2u)
    have hg : (2 : ℕ) ∣ Int.gcd (Int.gcd r s : ℤ) (Int.gcd t u : ℤ) :=
      Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hg1) (Int.natCast_dvd_natCast.mpr hg2)
    rw [hprim] at hg
    omega
  have hr2 : r ^ 2 % 2 = 1 := Int.odd_iff.mp hro.pow
  have hto : Odd t := by
    have : t ^ 2 % 2 = 1 := by omega
    exact (Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr this)
  have hr4 : r ^ 2 % 4 = 1 := Int.sq_emod_four_eq_one_of_odd hro
  have ht4 : t ^ 2 % 4 = 1 := Int.sq_emod_four_eq_one_of_odd hto
  have hso : Odd s := by
    have : s ^ 2 % 2 = 1 := by omega
    exact (Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr this)
  have hs2 : s ^ 2 % 2 = 1 := Int.odd_iff.mp hso.pow
  have huo : Odd u := by
    have : u ^ 2 % 2 = 1 := by omega
    exact (Int.odd_pow' two_ne_zero).mp (Int.odd_iff.mpr this)
  exact ⟨hro, hso, hto, huo⟩

/-- In a primitive 4-term AP of squares (`r` odd), the outer roots of the first sub-AP are
coprime: `gcd r t = 1` (a common divisor propagates to `s`, then `u`, then to the whole gcd). -/
private theorem fsap_four_ap_coprime (r s t u : ℤ) (hro : Odd r) (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2)
    (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) (hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1) :
    IsCoprime r t := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  set d := Int.gcd r t with hd
  have hdr : (d : ℤ) ∣ r := Int.gcd_dvd_left r t
  have hdt : (d : ℤ) ∣ t := Int.gcd_dvd_right r t
  have hdo : Odd (d : ℤ) := by
    by_contra hde
    rw [Int.not_odd_iff_even] at hde
    have : Even r := even_iff_two_dvd.mpr (hde.two_dvd.trans hdr)
    exact (Int.not_even_iff_odd.mpr hro) this
  have hd2 : IsCoprime ((d : ℤ) ^ 2) 2 := by
    obtain ⟨k, hk⟩ := hdo
    have hd1 : IsCoprime (d : ℤ) 2 := ⟨1, -k, by rw [hk]; ring⟩
    exact hd1.pow_left
  have hd_s : (d : ℤ) ∣ s := by
    have h2s : (d : ℤ) ^ 2 ∣ 2 * s ^ 2 := by
      rw [← h1]; exact dvd_add (pow_dvd_pow_of_dvd hdr 2) (pow_dvd_pow_of_dvd hdt 2)
    have : (d : ℤ) ^ 2 ∣ s ^ 2 := hd2.dvd_of_dvd_mul_left h2s
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  have hd_u : (d : ℤ) ∣ u := by
    have hu2 : u ^ 2 = 2 * t ^ 2 - s ^ 2 := by linarith
    have : (d : ℤ) ^ 2 ∣ u ^ 2 := by
      rw [hu2]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdt 2) 2) (pow_dvd_pow_of_dvd hd_s 2)
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  have hg1 : d ∣ Int.gcd r s := Int.dvd_gcd hdr hd_s
  have hg2 : d ∣ Int.gcd t u := Int.dvd_gcd hdt hd_u
  have hg : d ∣ Int.gcd (Int.gcd r s : ℤ) (Int.gcd t u : ℤ) :=
    Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hg1) (Int.natCast_dvd_natCast.mpr hg2)
  rw [hprim] at hg
  exact Nat.dvd_one.mp hg

/-- Four-way factorisation of `P Q = P' Q'` with `gcd P Q = gcd P' Q' = 1`:
`P = g p, Q = h q, P' = g q, Q' = h p` with `g, h, p, q` pairwise coprime. -/
private theorem fsap_four_way_factor (P Q P' Q' : ℤ) (hP : P ≠ 0)
    (hPQ : IsCoprime P Q) (hP'Q' : IsCoprime P' Q') (h : P * Q = P' * Q') :
    ∃ g h p q : ℤ, P = g * p ∧ Q = h * q ∧ P' = g * q ∧ Q' = h * p ∧
      IsCoprime g h ∧ IsCoprime p q ∧ IsCoprime g p ∧ IsCoprime g q ∧
      IsCoprime h p ∧ IsCoprime h q := by
  have hdvd : P ∣ P' * Q' := Dvd.intro Q h
  obtain ⟨g, p, hgP', hpQ', hPgp⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨q, hq⟩ := hgP'
  obtain ⟨h', hh'⟩ := hpQ'
  have hg : g ≠ 0 := by rintro rfl; simp at hPgp; exact hP hPgp
  have hp : p ≠ 0 := by rintro rfl; simp at hPgp; exact hP hPgp
  have hQ' : Q = h' * q := by
    have : g * p * Q = g * p * (h' * q) := by rw [← hPgp, h, hq, hh', hPgp]; ring
    exact mul_left_cancel₀ (mul_ne_zero hg hp) this
  subst hPgp hq hh' hQ'
  refine ⟨g, h', p, q, rfl, rfl, rfl, by ring, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPQ.of_mul_left_left.of_mul_right_left
  · exact hPQ.of_mul_left_right.of_mul_right_right
  · exact hP'Q'.of_mul_left_left.of_mul_right_left
  · exact hPQ.of_mul_left_left.of_mul_right_right
  · exact hPQ.of_mul_left_right.of_mul_right_left.symm
  · exact hP'Q'.of_mul_left_right.of_mul_right_right.symm

/-- Assemble a concordant pair from squared data: `X² = (gh)²`, `Y² = (pq)²`,
`(q²−p²)² = X²`, `(g²−h²)² = 4Y²` with `g² − h²` even. -/
private theorem fsap_concordant_of_params (X Y p q g h : ℤ) (hXsq : X ^ 2 = (g * h) ^ 2)
    (hYsq : Y ^ 2 = (p * q) ^ 2) (hA : (q ^ 2 - p ^ 2) ^ 2 = X ^ 2)
    (hB : (g ^ 2 - h ^ 2) ^ 2 = 4 * Y ^ 2) (heven : Even (g ^ 2 - h ^ 2)) :
    (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) ∧ ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2 := by
  obtain ⟨c, hc⟩ := heven
  have hZ : g ^ 2 + h ^ 2 = 2 * (c + h ^ 2) := by linarith
  refine ⟨⟨c + h ^ 2, ?_⟩, ⟨q ^ 2 + p ^ 2, ?_⟩⟩
  · have h4 : 4 * (X ^ 2 + Y ^ 2) = 4 * (c + h ^ 2) ^ 2 := by
      linear_combination 4 * hXsq - hB + (g ^ 2 + h ^ 2 + 2 * (c + h ^ 2)) * hZ
    exact mul_left_cancel₀ (by norm_num) h4
  · linear_combination -hA + 4 * hYsq

/-- From pairwise-coprime `g h p q` with `2ghpq = (g²−h²)(q²−p²)` produce a nontrivial
concordant pair `(X, Y)`: `X² + Y²` and `X² + 4Y²` both squares. -/
private theorem fsap_concordant_of_four_params (g h p q : ℤ) (hg : g ≠ 0) (hh : h ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hgh : IsCoprime g h) (hpq : IsCoprime p q) (hgp : IsCoprime g p) (hgq : IsCoprime g q)
    (hhp : IsCoprime h p) (hhq : IsCoprime h q)
    (key : 2 * (g * h * p * q) = (g ^ 2 - h ^ 2) * (q ^ 2 - p ^ 2)) :
    ∃ X Y : ℤ, X ≠ 0 ∧ Y ≠ 0 ∧ IsCoprime X Y ∧ (∃ Z, X ^ 2 + Y ^ 2 = Z ^ 2) ∧
      ∃ W, X ^ 2 + 4 * Y ^ 2 = W ^ 2 := by
  have hc1 : IsCoprime (g * h) (g ^ 2 - h ^ 2) := by
    have e : g ^ 2 - h ^ 2 = -h ^ 2 + g * g := by ring
    have e' : g ^ 2 - h ^ 2 = g ^ 2 + h * (-h) := by ring
    apply IsCoprime.mul_left
    · rw [e]; exact (hgh.pow_right (n := 2)).neg_right.add_mul_left_right g
    · rw [e']; exact (hgh.symm.pow_right (n := 2)).add_mul_left_right (-h)
  have hc2 : IsCoprime (p * q) (q ^ 2 - p ^ 2) := by
    have e : q ^ 2 - p ^ 2 = q ^ 2 + p * (-p) := by ring
    have e' : q ^ 2 - p ^ 2 = -p ^ 2 + q * q := by ring
    apply IsCoprime.mul_left
    · rw [e]; exact (hpq.pow_right (n := 2)).add_mul_left_right (-p)
    · rw [e']; exact (hpq.symm.pow_right (n := 2)).neg_right.add_mul_left_right q
  have hd1 : g * h ∣ q ^ 2 - p ^ 2 :=
    hc1.dvd_of_dvd_mul_left (Dvd.intro (2 * (p * q)) (by linear_combination key))
  have hd2 : p * q ∣ g ^ 2 - h ^ 2 :=
    hc2.dvd_of_dvd_mul_left (Dvd.intro (2 * (g * h)) (by linear_combination key))
  obtain ⟨A, hA⟩ := hd1
  obtain ⟨B, hB⟩ := hd2
  have hne : g * h * p * q ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hg hh) hp) hq
  have hAB : A * B = 2 := by
    have : g * h * p * q * (A * B) = g * h * p * q * 2 := by
      rw [hA, hB] at key; linear_combination -key
    exact mul_left_cancel₀ hne this
  have hABn : A.natAbs * B.natAbs = 2 := by
    have := congrArg Int.natAbs hAB
    rwa [Int.natAbs_mul] at this
  have hAn : A.natAbs = 1 ∨ A.natAbs = 2 := by
    have hdv : A.natAbs ∣ 2 := Dvd.intro _ hABn
    have h2 := Nat.le_of_dvd (by norm_num) hdv
    have h0 : A.natAbs ≠ 0 := by intro h0; rw [h0] at hABn; simp at hABn
    omega
  have hA2 : A ^ 2 = (A.natAbs : ℤ) ^ 2 := (Int.natAbs_sq A).symm
  have hB2 : B ^ 2 = (B.natAbs : ℤ) ^ 2 := (Int.natAbs_sq B).symm
  have hXY : IsCoprime (g * h) (p * q) := (hgp.mul_right hgq).mul_left (hhp.mul_right hhq)
  rcases hAn with hA1 | hA1
  · have hB1 : B.natAbs = 2 := by rw [hA1] at hABn; omega
    have hA2' : A ^ 2 = 1 := by rw [hA2, hA1]; norm_num
    have hB2' : B ^ 2 = 4 := by rw [hB2, hB1]; norm_num
    have hBeven : Even (g ^ 2 - h ^ 2) := by
      have : B = 2 ∨ B = -2 := by omega
      rcases this with rfl | rfl
      · exact ⟨p * q, by rw [hB]; ring⟩
      · exact ⟨-(p * q), by rw [hB]; ring⟩
    refine ⟨g * h, p * q, mul_ne_zero hg hh, mul_ne_zero hp hq, hXY, ?_⟩
    exact fsap_concordant_of_params (g * h) (p * q) p q g h rfl rfl
      (by rw [hA]; linear_combination (g * h) ^ 2 * hA2')
      (by rw [hB]; linear_combination (p * q) ^ 2 * hB2') hBeven
  · have hB1 : B.natAbs = 1 := by rw [hA1] at hABn; omega
    have hA2' : A ^ 2 = 4 := by rw [hA2, hA1]; norm_num
    have hB2' : B ^ 2 = 1 := by rw [hB2, hB1]; norm_num
    have hAeven : Even (q ^ 2 - p ^ 2) := by
      have : A = 2 ∨ A = -2 := by omega
      rcases this with rfl | rfl
      · exact ⟨g * h, by rw [hA]; ring⟩
      · exact ⟨-(g * h), by rw [hA]; ring⟩
    refine ⟨p * q, g * h, mul_ne_zero hp hq, mul_ne_zero hg hh, hXY.symm, ?_⟩
    exact fsap_concordant_of_params (p * q) (g * h) h g q p (by ring) (by ring)
      (by rw [hB]; linear_combination (p * q) ^ 2 * hB2')
      (by rw [hA]; linear_combination (g * h) ^ 2 * hA2') hAeven

/-- **Primitive descent step** — the genuine irreducible Fermat infinite-descent kernel.
`four_squares_ap_descent_step` under the extra hypothesis that the configuration is *primitive*
(`gcd (gcd r s) (gcd t u) = 1`). The non-primitive case is handled by the homogeneous
gcd-reduction in `four_squares_ap_descent_step` below.

**Proved** (no `sorry`): the primitive hypotheses are shown to be *contradictory* — strictly
stronger than the stated conclusion, which then follows by `exfalso`. The argument is the
Fermat descent laid out in the section header above: `fsap_four_ap_all_odd` and
`fsap_four_ap_coprime` (parity + coprimality from primitivity), the halving
`t = P + Q, r = P − Q, u = P' + Q', s = P' − Q'` giving equal-area Pythagorean triples
`P Q = P' Q'`, `fsap_four_way_factor`, `fsap_concordant_of_four_params` (the cofactor
`A·B = 2` split producing the concordant pair `X² + Y² = □`, `X² + 4Y² = □`), and finally
`fsap_no_concordant_pair` (strong induction on `|X|·|Y|` through `fsap_concordant_descent`).

Mathlib exposes **no** anchor (no four-squares-in-AP, no `x⁴−y⁴=z²`, no congruent-number theorem;
`not_fermat_42` is the parallel `+`-descent, not a reduction), so the descent is built here from
`PythagoreanTriple.coprime_classification'` alone. -/
private theorem four_squares_ap_descent_step_primitive (r s t u : ℤ)
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2) (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2)
    (hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1) :
    ∃ r' s' t' u' : ℤ, 0 < r' ∧ r' < s' ∧ s' < t' ∧ t' < u' ∧
      r' ^ 2 + t' ^ 2 = 2 * s' ^ 2 ∧ s' ^ 2 + u' ^ 2 = 2 * t' ^ 2 ∧
      u'.natAbs < u.natAbs := by
  exfalso
  obtain ⟨hro, hso, hto, huo⟩ := fsap_four_ap_all_odd r s t u h1 h2 hprim
  have hcrt : IsCoprime r t := fsap_four_ap_coprime r s t u hro h1 h2 hprim
  have hcsu : IsCoprime s u := by
    have hprim' : Int.gcd (Int.gcd u t) (Int.gcd s r) = 1 := by
      rw [Int.gcd_comm u t, Int.gcd_comm s r, Int.gcd_comm]; exact hprim
    exact (fsap_four_ap_coprime u t s r huo (by linear_combination h2) (by linear_combination h1)
      hprim').symm
  obtain ⟨P, hP⟩ : Even (t + r) := hto.add_odd hro
  obtain ⟨Q, hQ⟩ : Even (t - r) := hto.sub_odd hro
  obtain ⟨P', hP'⟩ : Even (u + s) := huo.add_odd hso
  obtain ⟨Q', hQ'⟩ : Even (u - s) := huo.sub_odd hso
  have ht : t = P + Q := by linarith
  have hrPQ : r = P - Q := by linarith
  have hu : u = P' + Q' := by linarith
  have hs : s = P' - Q' := by linarith
  subst ht hrPQ hu hs
  have hPpos : 0 < P := by linarith
  have hQpos : 0 < Q := by linarith
  have hP'pos : 0 < P' := by linarith
  have hQ'pos : 0 < Q' := by linarith
  have hcPQ : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := hcrt
    exact ⟨a + b, b - a, by linear_combination hab⟩
  have hcP'Q' : IsCoprime P' Q' := by
    obtain ⟨a, b, hab⟩ := hcsu
    exact ⟨a + b, b - a, by linear_combination hab⟩
  have hprod : P * Q = P' * Q' := by
    have : 4 * (P * Q) = 4 * (P' * Q') := by linear_combination -h1 - h2
    exact mul_left_cancel₀ (by norm_num) this
  obtain ⟨g, h, p, q, hPg, hQh, hP'g, hQ'h, hgh, hpq, hgp, hgq, hhp, hhq⟩ :=
    fsap_four_way_factor P Q P' Q' hPpos.ne' hcPQ hcP'Q' hprod
  have hg : g ≠ 0 := by rintro rfl; simp at hPg; exact hPpos.ne' hPg
  have hp : p ≠ 0 := by rintro rfl; simp at hPg; exact hPpos.ne' hPg
  have hh : h ≠ 0 := by rintro rfl; simp at hQh; exact hQpos.ne' hQh
  have hq : q ≠ 0 := by rintro rfl; simp at hQh; exact hQpos.ne' hQh
  have key : 2 * (g * h * p * q) = (g ^ 2 - h ^ 2) * (q ^ 2 - p ^ 2) := by
    subst hPg hQh hP'g hQ'h
    have : 2 * (2 * (g * h * p * q)) = 2 * ((g ^ 2 - h ^ 2) * (q ^ 2 - p ^ 2)) := by
      linear_combination -h2
    exact mul_left_cancel₀ two_ne_zero this
  obtain ⟨X, Y, hX, hY, hXY, hZ, hW⟩ :=
    fsap_concordant_of_four_params g h p q hg hh hp hq hgh hpq hgp hgq hhp hhq key
  exact fsap_no_concordant_pair _ X Y rfl hX hY hXY hZ hW

/-- **Descent step** — the pure Fermat infinite-descent core. From a strictly increasing positive
4-term AP of squares (`0<r<s<t<u`, `r²+t²=2s²`, `s²+u²=2t²`) produce a *strictly smaller* one, with
smaller largest root (`u'.natAbs < u.natAbs`). Wrapping this in strong induction on `u.natAbs`
closes `four_squares_ap_descent` (done, below).

Attack (strategist DAG): if `Int.gcd (Int.gcd r s) (Int.gcd t u) > 1`, divide it out → smaller AP.
Otherwise primitive: the two overlapping sub-APs `r²,s²,t²` and `s²,t²,u²` are Pythagorean triples
(`x²+y²=2z² ⟺ ((x+y)/2)²+((x−y)/2)²=z²`); `PythagoreanTriple.coprime_classification'` parametrises
each as `(m²−n², 2mn, m²+n²)`. Now **proved**: the non-primitive case divides out the common gcd;
the primitive case is `four_squares_ap_descent_step_primitive`, an Euler concordant-forms descent
(equal-area triangles → four-number factorisation → `(1,4)` concordant form → descent on `|X|·|Y|`),
mirroring `Mathlib.NumberTheory.FLT.Four.Fermat42.not_minimal`. -/
private theorem four_squares_ap_descent_step (r s t u : ℤ)
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2) (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) :
    ∃ r' s' t' u' : ℤ, 0 < r' ∧ r' < s' ∧ s' < t' ∧ t' < u' ∧
      r' ^ 2 + t' ^ 2 = 2 * s' ^ 2 ∧ s' ^ 2 + u' ^ 2 = 2 * t' ^ 2 ∧
      u'.natAbs < u.natAbs := by
  by_cases hprim : Int.gcd (Int.gcd r s) (Int.gcd t u) = 1
  · -- Primitive configuration: the genuine Fermat descent.
    exact four_squares_ap_descent_step_primitive r s t u hr hrs hst htu h1 h2 hprim
  · -- Non-primitive: divide out `g := gcd (gcd r s) (gcd t u) ≥ 2`. The two relations are
    -- homogeneous of degree 2, so they persist; ordering and positivity persist; and the largest
    -- root strictly shrinks.
    have hrs_ne : Int.gcd r s ≠ 0 := by
      intro h; rw [Int.gcd_eq_zero_iff] at h; exact (ne_of_gt hr) h.1
    have hg_ne : Int.gcd (Int.gcd r s) (Int.gcd t u) ≠ 0 := by
      intro h; rw [Int.gcd_eq_zero_iff] at h; exact hrs_ne (by exact_mod_cast h.1)
    have hg_ge2 : 2 ≤ Int.gcd (Int.gcd r s) (Int.gcd t u) := by omega
    have hgz_pos : (0 : ℤ) < (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) := by
      exact_mod_cast (by omega : 0 < Int.gcd (Int.gcd r s) (Int.gcd t u))
    have hgz_ge2 : (2 : ℤ) ≤ (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) := by exact_mod_cast hg_ge2
    -- Divisibility of all four by `g`.
    have hdvd_r : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ r :=
      (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left r s)
    have hdvd_s : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ s :=
      (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right r s)
    have hdvd_t : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ t :=
      (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left t u)
    have hdvd_u : (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) ∣ u :=
      (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right t u)
    obtain ⟨r0, hr0⟩ := hdvd_r
    obtain ⟨s0, hs0⟩ := hdvd_s
    obtain ⟨t0, ht0⟩ := hdvd_t
    obtain ⟨u0, hu0⟩ := hdvd_u
    set g : ℤ := (Int.gcd (Int.gcd r s) (Int.gcd t u) : ℤ) with hg_def
    -- Positivity of the reduced roots.
    have hr0pos : 0 < r0 := by
      rcases mul_pos_iff.mp (hr0 ▸ hr : 0 < g * r0) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (not_lt.mpr (le_of_lt hgz_pos))
    -- Ordering of the reduced roots.
    have hr0s0 : r0 < s0 :=
      lt_of_mul_lt_mul_left (by rw [← hr0, ← hs0]; exact hrs) (le_of_lt hgz_pos)
    have hs0t0 : s0 < t0 :=
      lt_of_mul_lt_mul_left (by rw [← hs0, ← ht0]; exact hst) (le_of_lt hgz_pos)
    have ht0u0 : t0 < u0 :=
      lt_of_mul_lt_mul_left (by rw [← ht0, ← hu0]; exact htu) (le_of_lt hgz_pos)
    -- The two relations persist (cancel `g²`).
    have hgsq_ne : g ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hgz_pos)
    have h1' : r0 ^ 2 + t0 ^ 2 = 2 * s0 ^ 2 := by
      have hsub : (g * r0) ^ 2 + (g * t0) ^ 2 = 2 * (g * s0) ^ 2 := by
        rw [← hr0, ← ht0, ← hs0]; exact h1
      have hg2 : g ^ 2 * (r0 ^ 2 + t0 ^ 2) = g ^ 2 * (2 * s0 ^ 2) := by linear_combination hsub
      exact mul_left_cancel₀ hgsq_ne hg2
    have h2' : s0 ^ 2 + u0 ^ 2 = 2 * t0 ^ 2 := by
      have hsub : (g * s0) ^ 2 + (g * u0) ^ 2 = 2 * (g * t0) ^ 2 := by
        rw [← hs0, ← hu0, ← ht0]; exact h2
      have hg2 : g ^ 2 * (s0 ^ 2 + u0 ^ 2) = g ^ 2 * (2 * t0 ^ 2) := by linear_combination hsub
      exact mul_left_cancel₀ hgsq_ne hg2
    -- The largest root strictly shrinks.
    have hu0pos : 0 < u0 := lt_trans hr0pos (lt_trans hr0s0 (lt_trans hs0t0 ht0u0))
    have hu0_lt_u : u0 < u := by
      rw [hu0]; nlinarith [hgz_ge2, hu0pos, mul_le_mul_of_nonneg_right hgz_ge2 (le_of_lt hu0pos)]
    have hshrink : u0.natAbs < u.natAbs := by
      rw [Int.natAbs_lt_iff_sq_lt]; nlinarith [hu0pos, hu0_lt_u]
    exact ⟨r0, s0, t0, u0, hr0pos, hr0s0, hs0t0, ht0u0, h1', h2', hshrink⟩

/-- **Descent kernel for four squares in AP** — the isolated Fermat infinite-descent residual.
For strictly increasing *positive* integers `r < s < t < u` whose squares satisfy the two
concordant relations `r² + t² = 2s²` and `s² + u² = 2t²` (equivalently: `r², s², t², u²` is a
nonconstant 4-term arithmetic progression of squares), we have a contradiction.

This is Fermat's "no four squares in arithmetic progression" reduced (certified, see
`no_four_squares_in_ap`) to the clean positive, strictly-ordered case — exactly the state from
which a Pythagorean-classification descent proceeds (cf.
`Mathlib.NumberTheory.FLT.Four.Fermat42.not_minimal`, which mirrors this shape for `a⁴+b⁴=c²`).
Mathlib exposes **no** direct anchor: no four-squares-in-AP, no `x⁴−y⁴=z²` right-triangle theorem,
no congruent-number theorem; `not_fermat_42` is the parallel `+`-descent and does **not** reduce to
this one in finitely many steps (each primitive-Pythagorean split reproduces its own equation).
Now **proved** by strong induction on `u.natAbs` via the descent step
`four_squares_ap_descent_step` (now itself fully proved). -/
theorem four_squares_ap_descent (r s t u : ℤ)
    (hr : 0 < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (h1 : r ^ 2 + t ^ 2 = 2 * s ^ 2) (h2 : s ^ 2 + u ^ 2 = 2 * t ^ 2) : False := by
  suffices H : ∀ N : ℕ, ∀ r s t u : ℤ, u.natAbs = N →
      0 < r → r < s → s < t → t < u →
      r ^ 2 + t ^ 2 = 2 * s ^ 2 → s ^ 2 + u ^ 2 = 2 * t ^ 2 → False by
    exact H u.natAbs r s t u rfl hr hrs hst htu h1 h2
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro r s t u hN hr hrs hst htu h1 h2
    obtain ⟨r', s', t', u', hr', hrs', hst', htu', h1', h2', hlt⟩ :=
      four_squares_ap_descent_step r s t u hr hrs hst htu h1 h2
    exact ih u'.natAbs (hN ▸ hlt) r' s' t' u' rfl hr' hrs' hst' htu' h1' h2'

/-- **Positive-common-difference case of `no_four_squares_in_ap`.** With `D > 0` the four squares
are strictly increasing, so passing to absolute values yields strictly increasing roots `R<S<T<U`;
the smallest is nonzero (else `t² = 2s²`, impossible by `eq_zero_of_sq_eq_two_mul_sq`), reducing to
`four_squares_ap_descent`. -/
private theorem no_four_squares_in_ap_pos (r s t u D : ℤ) (hD : 0 < D)
    (h1 : s ^ 2 = r ^ 2 + D) (h2 : t ^ 2 = s ^ 2 + D) (h3 : u ^ 2 = t ^ 2 + D) : False := by
  have c1 : r ^ 2 + t ^ 2 = 2 * s ^ 2 := by linarith
  have c2 : s ^ 2 + u ^ 2 = 2 * t ^ 2 := by linarith
  have hsq_rs : r ^ 2 < s ^ 2 := by linarith
  have hsq_st : s ^ 2 < t ^ 2 := by linarith
  have hsq_tu : t ^ 2 < u ^ 2 := by linarith
  set R := (r.natAbs : ℤ) with hRdef
  set S := (s.natAbs : ℤ) with hSdef
  set T := (t.natAbs : ℤ) with hTdef
  set U := (u.natAbs : ℤ) with hUdef
  have hRsq : R ^ 2 = r ^ 2 := by rw [hRdef, Int.natAbs_sq]
  have hSsq : S ^ 2 = s ^ 2 := by rw [hSdef, Int.natAbs_sq]
  have hTsq : T ^ 2 = t ^ 2 := by rw [hTdef, Int.natAbs_sq]
  have hUsq : U ^ 2 = u ^ 2 := by rw [hUdef, Int.natAbs_sq]
  have hRnn : 0 ≤ R := by positivity
  have hSnn : 0 ≤ S := by positivity
  have hTnn : 0 ≤ T := by positivity
  have hUnn : 0 ≤ U := by positivity
  have hRS : R < S := by nlinarith [hRsq, hSsq, hsq_rs, hRnn, hSnn]
  have hST : S < T := by nlinarith [hSsq, hTsq, hsq_st, hSnn, hTnn]
  have hTU : T < U := by nlinarith [hTsq, hUsq, hsq_tu, hTnn, hUnn]
  have hRpos : 0 < R := by
    rcases lt_or_eq_of_le hRnn with h | h
    · exact h
    · exfalso
      have hr0 : r ^ 2 = 0 := by rw [← hRsq, ← h]; ring
      have hs2 : s ^ 2 = D := by linarith
      have ht2 : t ^ 2 = 2 * s ^ 2 := by linarith
      have hs0 := eq_zero_of_sq_eq_two_mul_sq t s ht2
      rw [hs0] at hs2; simp at hs2; omega
  have c1' : R ^ 2 + T ^ 2 = 2 * S ^ 2 := by rw [hRsq, hTsq, hSsq]; exact c1
  have c2' : S ^ 2 + U ^ 2 = 2 * T ^ 2 := by rw [hSsq, hUsq, hTsq]; exact c2
  exact four_squares_ap_descent R S T U hRpos hRS hST hTU c1' c2'

/-- **No four squares in a nonconstant arithmetic progression** (Fermat, 1640).
Four perfect squares `r², s², t², u²` cannot form an arithmetic progression with nonzero common
difference `D`.

This is the genuine irreducible descent kernel. It admits **no** congruence / local obstruction
(so the mod-4 / mod-8 arguments used elsewhere in this file provably cannot touch it): it is a
*global* fact of the exact same difficulty class as `not_fermat_42` (`a⁴+b⁴ ≠ c²`,
`Mathlib.NumberTheory.FLT.Four`). The classical proof is a Fermat infinite descent, realised by
parametrising the two overlapping three-term sub-APs (`r²,s²,t²` and `s²,t²,u²`) as Pythagorean
triples and producing a strictly smaller four-square AP (Dickson, *History of the Theory of
Numbers* II, ch. XIV; Mordell, *Diophantine Equations* ch. 4).

Mathlib (checked) exposes **no** four-squares-in-AP, Fermat right-triangle (`x⁴ - y⁴ ≠ z²`), or
congruent-number theorem, and `not_fermat_42` is reachable only through a birational/descent map,
not a short algebraic identity.

**This pass:** the statement is **certified-reduced** to the clean positive, strictly-ordered case
`four_squares_ap_descent` — normalize the sign of `D` (trichotomy; `D < 0` reverses the progression),
pass to absolute values, derive the two concordant relations, and rule out a zero smallest root via
`eq_zero_of_sq_eq_two_mul_sq`. `four_squares_ap_descent` is then proved by strong induction on
`u.natAbs` via the descent step (non-primitive gcd-reduction + the primitive Euler concordant-forms
descent core) — fully `sorry`-free. -/
theorem no_four_squares_in_ap (r s t u D : ℤ) (hD : D ≠ 0)
    (h1 : s ^ 2 = r ^ 2 + D) (h2 : t ^ 2 = s ^ 2 + D) (h3 : u ^ 2 = t ^ 2 + D) : False := by
  rcases lt_trichotomy D 0 with hneg | hzero | hpos
  · -- `D < 0`: `u², t², s², r²` is an AP with positive common difference `-D`.
    exact no_four_squares_in_ap_pos u t s r (-D) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact hD hzero
  · exact no_four_squares_in_ap_pos r s t u D hpos h1 h2 h3

end Erdos672

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SquaresInApLinearDensityCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SquaresInApLinearDensityCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sq/squares-in-ap-linear-density-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Squares in Arithmetic Progression 4-Block Linear Density Ceiling (Q(4K; q, a) ≤ C · (4K) for Coprime Non-Zero Step) (`squares-in-ap-linear-density-cap`):
    Universal density bound C on perfect squares across 4K consecutive terms of any non-constant integer arithmetic progression. -/
def SquaresInApLinearDensityCapBound (C : ℝ) : Prop :=
  ∀ (K : ℕ) (a q : ℤ),
    1 ≤ K → 1 ≤ q →
    (((Finset.range (4 * K)).filter (fun k : ℕ => ∃ m : ℤ, a + ((k + 1 : ℕ) : ℤ) * q = m ^ 2)).card : ℝ) ≤
      C * ((4 * K : ℕ) : ℝ)

theorem target_bound : SquaresInApLinearDensityCapBound (3/4) := by
  classical
  intro K a q hK hq
  let square (k : ℕ) : Prop := ∃ m : ℤ, a + ((k + 1 : ℕ) : ℤ) * q = m^2
  let S := (Finset.range (4*K)).filter square
  have hmaps : (↑S : Set ℕ).MapsTo (fun k => k/4) (↑(Finset.range K) : Set ℕ) := by
    intro k hk
    have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    apply Finset.mem_range.mpr
    change k/4 < K
    omega
  have hblock (i : ℕ) : (S.filter fun k => k/4 = i).card ≤ 3 := by
    have hmissing : ∃ j ∈ Finset.range 4, 4*i+j ∉ S := by
      by_contra hn
      have hall (j : ℕ) (hj : j < 4) : square (4*i+j) := by
        have he : 4*i+j ∈ S := by
          by_contra hh
          exact hn ⟨j,Finset.mem_range.mpr hj,hh⟩
        exact (Finset.mem_filter.mp he).2
      obtain ⟨r,hr⟩ := hall 0 (by decide)
      obtain ⟨s,hs⟩ := hall 1 (by decide)
      obtain ⟨t,ht⟩ := hall 2 (by decide)
      obtain ⟨u,hu⟩ := hall 3 (by decide)
      push_cast at hr hs ht hu
      exact Erdos672.no_four_squares_in_ap r s t u q (by omega)
        (by linarith only [hr,hs]) (by linarith only [hs,ht]) (by linarith only [ht,hu])
    obtain ⟨j,hj,hmissing⟩ := hmissing
    calc
      _ ≤ ((Finset.range 4).erase j).card := by
        apply Finset.card_le_card_of_injOn (fun k => k%4)
        · intro k hk
          obtain ⟨hk, hdiv⟩ := Finset.mem_filter.mp hk
          change k%4 ∈ (Finset.range 4).erase j
          apply Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩
          intro he
          have : k = 4*i+j := by omega
          exact hmissing (this ▸ hk)
        · intro k hk l hl he
          have hk' := (Finset.mem_filter.mp hk).2
          have hl' := (Finset.mem_filter.mp hl).2
          change k % 4 = l % 4 at he
          omega
      _ = 3 := by rw [Finset.card_erase_of_mem hj, Finset.card_range]
  have hcard : S.card ≤ 3*K := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      _ ≤ ∑ _ ∈ Finset.range K, 3 := Finset.sum_le_sum fun i _ => hblock i
      _ = _ := by simp [Nat.mul_comm]
  have hreal : (S.card : ℝ) ≤ (3 : ℝ) * (K : ℝ) := by exact_mod_cast hcard
  change (S.card : ℝ) ≤ (3/4 : ℝ) * ((4*K : ℕ) : ℝ)
  push_cast
  linarith only [hreal]

end SharpBounds

#print axioms SharpBounds.target_bound
